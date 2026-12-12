/-
Orthogonal decompositions of dg categories split the two-sided bar construction at chain level
and on bigraded cohomology (Paper X, Proposition 5.4, l. 3033–3038; blueprint item C19).
-/
module

public import ExoticS4.Lib.Homological.DGCat
public import ExoticS4.Lib.Homological.DGCat.BarMap
public import ExoticS4.Lib.Homological.Cohomology
public import Mathlib.Algebra.DirectSum.Module

/-!
# Orthogonal splitting of the two-sided bar construction

If a bigraded dg category `C` admits an orthogonal partition `C = ⨁ᵢ Cᵢ` into full blocks with
no nonzero morphisms between distinct blocks, then every bar string with a step across blocks
vanishes identically (`barTerm_eq_zero_of_mixed_block`). Consequently, for any right `C`-module
`M` and left `C`-module `L`, the two-sided bar construction splits at chain level as a direct sum
of the block bar constructions (`barTensorOrthogonalEquiv`), preserving the total bar
differential, the length grading, and the bidegree `(h, q)`.

Specializing to `ι = Bool` (or a predicate `p : C.Obj → Prop`) gives the binary splitting
`barTensorBinaryEquiv`, and taking cohomology yields the bigraded cohomology isomorphisms
`barTensorOrthogonalCohomologyEquiv` and `barTensorOrthogonalHdegEquiv`.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.OrthogonalSplitting

open TensorProduct DirectSum
open ExoticS4.DGCat

variable {k : Type} [CommRing k]

/-! ### Chain isomorphisms and strict dg functors -/

/-- A chain isomorphism of bigraded complexes: mutually inverse bidegree-`(0, 0)` chain maps. -/
structure ChainIso (A B : GComplex k) where
  /-- The forward chain map. -/
  toHom : GComplex.Hom A B
  /-- The inverse chain map. -/
  invHom : GComplex.Hom B A
  left_inv : ∀ x, invHom.f (toHom.f x) = x
  right_inv : ∀ y, toHom.f (invHom.f y) = y

namespace ChainIso

variable {A B D : GComplex k}

/-- Underlying linear equivalence of a chain isomorphism. -/
def toLinearEquiv (e : ChainIso A B) : A.V ≃ₗ[k] B.V :=
  LinearEquiv.ofLinearMap e.toHom.f e.invHom.f (LinearMap.ext e.right_inv)
    (LinearMap.ext e.left_inv)

/-- Symmetry of chain isomorphisms. -/
def symm (e : ChainIso A B) : ChainIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of chain isomorphisms. -/
def trans (e₁ : ChainIso A B) (e₂ : ChainIso B D) : ChainIso A D where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv x := by
    change e₁.invHom.f (e₂.invHom.f (e₂.toHom.f (e₁.toHom.f x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv y := by
    change e₂.toHom.f (e₁.toHom.f (e₁.invHom.f (e₂.invHom.f y))) = y
    rw [e₁.right_inv, e₂.right_inv]

theorem mapH_left_inv (e : ChainIso A B) (ξ : A.H) : e.invHom.mapH (e.toHom.mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id A) e.left_inv, GComplex.Hom.mapH_id]

theorem mapH_right_inv (e : ChainIso A B) (η : B.H) : e.toHom.mapH (e.invHom.mapH η) = η := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id B) e.right_inv, GComplex.Hom.mapH_id]

/-- Induced linear isomorphism on total cohomology. -/
def mapHEquiv (e : ChainIso A B) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofLinearMap e.toHom.mapH e.invHom.mapH
    (LinearMap.ext e.mapH_right_inv) (LinearMap.ext e.mapH_left_inv)

theorem toHom_quasiIso (e : ChainIso A B) : e.toHom.QuasiIso :=
  ⟨Function.LeftInverse.injective e.mapH_left_inv,
    Function.RightInverse.surjective e.mapH_right_inv⟩

/-- Induced linear isomorphism on each bidegree `(h, q)` cohomology submodule. -/
def mapHdegEquiv (e : ChainIso A B) (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofLinearMap
    (e.toHom.mapH.restrict fun _ hξ => e.toHom.mapH_mem_Hdeg hξ)
    (e.invHom.mapH.restrict fun _ hη => e.invHom.mapH_mem_Hdeg hη)
    (LinearMap.ext fun η => Subtype.ext (e.mapH_right_inv η.val))
    (LinearMap.ext fun ξ => Subtype.ext (e.mapH_left_inv ξ.val))

end ChainIso

/-- A strict dg functor between bigraded dg categories. -/
structure StrictFunctor (C D : DGCat k) where
  /-- Action on objects. -/
  obj : C.Obj → D.Obj
  /-- Action on morphism complexes. -/
  map : ∀ a b, GComplex.Hom (C.Hom a b) (D.Hom (obj a) (obj b))
  map_id : ∀ a, (map a a).f (C.id a) = D.id (obj a)
  map_comp : ∀ a b c (g : (C.Hom b c).V) (f : (C.Hom a b).V),
    (map a c).f (C.compL a b c g f) =
      D.compL (obj a) (obj b) (obj c) ((map b c).f g) ((map a b).f f)

/-! ### Orthogonal partitions and block subcategories -/

/-- An orthogonal partition of a bigraded dg category `C` indexed by `ι`: objects are partitioned
by `block`, and morphism complexes between distinct blocks vanish identically. -/
structure OrthogonalPartition (C : DGCat k) (ι : Type) where
  /-- The block containing each object. -/
  block : C.Obj → ι
  /-- Morphisms between distinct blocks are zero. -/
  orthog : ∀ a b, block a ≠ block b → Subsingleton (C.Hom a b).V

namespace OrthogonalPartition

variable {C : DGCat k} {ι : Type} (P : OrthogonalPartition C ι)

/-- Every morphism between objects in distinct blocks is zero. -/
theorem hom_eq_zero_of_ne_block {a b : C.Obj} (h : P.block a ≠ P.block b)
    (f : (C.Hom a b).V) : f = 0 :=
  @Subsingleton.elim _ (P.orthog a b h) f 0

/-- The full block dg subcategory on objects in block `i`. -/
@[reducible] def blockCat (i : ι) : DGCat k where
  Obj := { c : C.Obj // P.block c = i }
  Hom a b := C.Hom a.val b.val
  comp a b c := C.comp a.val b.val c.val
  id a := C.id a.val
  id_deg a := C.id_deg a.val
  id_closed a := C.id_closed a.val
  id_comp a b f := C.id_comp a.val b.val f
  comp_id a b f := C.comp_id a.val b.val f
  assoc a b c e f g h := C.assoc a.val b.val c.val e.val f g h

/-- The full inclusion dg functor `blockCat i → C`. -/
def blockIncl (i : ι) : StrictFunctor (P.blockCat i) C where
  obj a := a.val
  map a b := GComplex.Hom.id (C.Hom a.val b.val)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

/-- Restriction of a right `C`-module to `blockCat i`. -/
@[reducible] def restrictRight (i : ι) (M : C.RightModule) : (P.blockCat i).RightModule where
  obj a := M.obj a.val
  act a b := M.act a.val b.val
  act_id a x := M.act_id a.val x
  act_act a b c f g x := M.act_act a.val b.val c.val f g x

/-- Restriction of a left `C`-module to `blockCat i`. -/
@[reducible] def restrictLeft (i : ι) (L : C.LeftModule) : (P.blockCat i).LeftModule where
  obj a := L.obj a.val
  act a b := L.act a.val b.val
  id_act a x := L.id_act a.val x
  act_act a b c f g x := L.act_act a.val b.val c.val f g x

/-- Binary orthogonal partition induced by a predicate on objects. -/
def ofPred (p : C.Obj → Prop)
    (h_lr : ∀ a b, p a → ¬ p b → Subsingleton (C.Hom a b).V)
    (h_rl : ∀ a b, ¬ p a → p b → Subsingleton (C.Hom a b).V) :
    OrthogonalPartition C Bool where
  block a := @decide (p a) (Classical.propDecidable _)
  orthog a b hne := by
    by_cases ha : p a <;> by_cases hb : p b
    · exact False.elim (hne (by simp [ha, hb]))
    · exact h_lr a b ha hb
    · exact h_rl a b ha hb
    · exact False.elim (hne (by simp [ha, hb]))

/-! ### Vanishing of mixed-block bar terms -/

/-- A one-step bar generator vanishes when its source and target lie in distinct blocks. -/
theorem barGen_eq_zero_of_ne_block (W : C.Obj → GComplex k) {c c' : C.Obj}
    (h : P.block c' ≠ P.block c) (a : (C.Hom c' c).V) (t : (W c').V) :
    barGen C W c c' a t = 0 := by
  rw [P.hom_eq_zero_of_ne_block h a, map_zero, LinearMap.zero_apply]

/-- Elementary bar string of length `s` inside `barT L s (c 0)`. -/
def barTString (L : C.LeftModule) :
    ∀ (s : ℕ) (c : Fin (s + 1) → C.Obj),
      (∀ j : Fin s, (C.Hom (c j.succ) (c j.castSucc)).V) →
      (L.obj (c (Fin.last s))).V → (barT L s (c 0)).V
  | 0, _, _, x => x
  | s + 1, c, a, x =>
    barGen C (barT L s) (c 0) (c (0 : Fin (s + 1)).succ) (a 0)
      (barTString L s (fun j => c j.succ) (fun j => a j.succ) x)

/-- Elementary bar chain term of length `s` in `barTensor M L`. -/
def barTerm (M : C.RightModule) (L : C.LeftModule) (s : ℕ) (c : Fin (s + 1) → C.Obj)
    (m : (M.obj (c 0)).V) (a : ∀ j : Fin s, (C.Hom (c j.succ) (c j.castSucc)).V)
    (x : (L.obj (c (Fin.last s))).V) : (barTensor M L).V :=
  barLayerIncl M L s (layerGen M (barT L s) (c 0) m (barTString L s c a x))

theorem barTString_eq_zero_of_mixed_block (L : C.LeftModule) :
    ∀ (s : ℕ) (c : Fin (s + 1) → C.Obj)
      (a : ∀ j : Fin s, (C.Hom (c j.succ) (c j.castSucc)).V)
      (x : (L.obj (c (Fin.last s))).V),
      (∃ j : Fin s, P.block (c j.succ) ≠ P.block (c j.castSucc)) →
      barTString L s c a x = 0
  | 0, _, _, _, ⟨j, _⟩ => Fin.elim0 j
  | s + 1, c, a, x, ⟨j, hj⟩ => by
    refine Fin.cases ?_ ?_ j hj
    · intro h0
      exact P.barGen_eq_zero_of_ne_block (barT L s) h0 (a 0) _
    · intro j' hj'
      have hsub :=
        barTString_eq_zero_of_mixed_block L s (fun i => c i.succ) (fun i => a i.succ) x ⟨j', hj'⟩
      exact (congrArg (barGen C (barT L s) (c 0) (c (0 : Fin (s + 1)).succ) (a 0)) hsub).trans
        (map_zero _)

/-- Every bar chain term with adjacent vertices in distinct blocks vanishes identically. -/
theorem barTerm_eq_zero_of_mixed_block (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (c : Fin (s + 1) → C.Obj) (m : (M.obj (c 0)).V)
    (a : ∀ j : Fin s, (C.Hom (c j.succ) (c j.castSucc)).V) (x : (L.obj (c (Fin.last s))).V)
    (h : ∃ j : Fin s, P.block (c j.succ) ≠ P.block (c j.castSucc)) :
    barTerm M L s c m a x = 0 := by
  have h0 : layerGen M (barT L s) (c 0) m (barTString L s c a x) = 0 := by
    rw [P.barTString_eq_zero_of_mixed_block L s c a x h, map_zero]
  exact (congrArg (barLayerIncl M L s) h0).trans (map_zero _)

/-- Every bar chain term whose vertices do not all lie in a single block vanishes identically. -/
theorem barTerm_eq_zero_of_ne_block (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (c : Fin (s + 1) → C.Obj) (m : (M.obj (c 0)).V)
    (a : ∀ j : Fin s, (C.Hom (c j.succ) (c j.castSucc)).V) (x : (L.obj (c (Fin.last s))).V)
    (h : ∃ j₁ j₂ : Fin (s + 1), P.block (c j₁) ≠ P.block (c j₂)) :
    barTerm M L s c m a x = 0 := by
  refine P.barTerm_eq_zero_of_mixed_block M L s c m a x ?_
  by_contra hall
  push Not at hall
  have hconst : ∀ (n : ℕ) (hn : n < s + 1), P.block (c ⟨n, hn⟩) = P.block (c 0) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      exact (hall ⟨n, Nat.lt_of_succ_lt_succ hn⟩).trans (ih (Nat.lt_of_succ_lt hn))
  rcases h with ⟨j₁, j₂, hne⟩
  exact hne ((hconst j₁.val j₁.isLt).trans (hconst j₂.val j₂.isLt).symm)

/-! ### One bar step: inclusion and projection between a block and `C` -/

open Classical in
/-- One-step inclusion `barStep (blockCat i) W c → barStep C W' c.val`. -/
def stepIncl (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (c : (P.blockCat i).Obj) :
    (barStep (P.blockCat i) W c).V →ₗ[k] (barStep C W' c.val).V :=
  show BarStepV (P.blockCat i) W c →ₗ[k] BarStepV C W' c.val from
    DirectSum.toModule k (P.blockCat i).Obj _ fun c' =>
      TensorProduct.lift (barGen C W' c.val c'.val) ∘ₗ TensorProduct.map LinearMap.id (g c')

open Classical in
/-- One-step projection `barStep C W' c.val → barStep (blockCat i) W c`. -/
def stepProj (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W' c.val).V →ₗ[k] (W c).V) (c : (P.blockCat i).Obj) :
    (barStep C W' c.val).V →ₗ[k] (barStep (P.blockCat i) W c).V :=
  show BarStepV C W' c.val →ₗ[k] BarStepV (P.blockCat i) W c from
    DirectSum.toModule k C.Obj _ fun c' =>
      if h : P.block c' = i then
        TensorProduct.lift (barGen (P.blockCat i) W c ⟨c', h⟩) ∘ₗ
          TensorProduct.map LinearMap.id (g ⟨c', h⟩)
      else 0

theorem stepIncl_gen (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (c c' : (P.blockCat i).Obj)
    (a : (C.Hom c'.val c.val).V) (t : (W c').V) :
    P.stepIncl i g c (barGen (P.blockCat i) W c c' a t) = barGen C W' c.val c'.val a (g c' t) := by
  classical
  unfold stepIncl
  erw [DirectSum.toModule_lof]
  rfl

theorem stepProj_gen_eq (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W' c.val).V →ₗ[k] (W c).V) (c : (P.blockCat i).Obj) {c' : C.Obj}
    (h : P.block c' = i) (a : (C.Hom c' c.val).V) (t : (W' c').V) :
    P.stepProj i g c (barGen C W' c.val c' a t) =
      barGen (P.blockCat i) W c ⟨c', h⟩ a (g ⟨c', h⟩ t) := by
  classical
  unfold stepProj
  erw [DirectSum.toModule_lof]
  rw [dite_eq_left h]
  rfl

theorem stepProj_gen_ne (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W' c.val).V →ₗ[k] (W c).V) (c : (P.blockCat i).Obj) {c' : C.Obj}
    (h : P.block c' ≠ i) (a : (C.Hom c' c.val).V) (t : (W' c').V) :
    P.stepProj i g c (barGen C W' c.val c' a t) = 0 := by
  classical
  unfold stepProj
  erw [DirectSum.toModule_lof]
  rw [dite_eq_right h]
  rfl

theorem stepProj_stepIncl (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (p : ∀ c, (W' c.val).V →ₗ[k] (W c).V)
    (hp : ∀ c t, p c (g c t) = t) (c : (P.blockCat i).Obj) (t : (barStep (P.blockCat i) W c).V) :
    P.stepProj i p c (P.stepIncl i g c t) = t := by
  suffices h : P.stepProj i p c ∘ₗ P.stepIncl i g c = LinearMap.id from LinearMap.congr_fun h t
  refine barStep_ext fun c' a y => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, P.stepIncl_gen,
    P.stepProj_gen_eq i p c c'.property, hp]

theorem stepIncl_stepProj (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (p : ∀ c, (W' c.val).V →ₗ[k] (W c).V)
    (hp : ∀ c t, g c (p c t) = t) (c : (P.blockCat i).Obj) (t : (barStep C W' c.val).V) :
    P.stepIncl i g c (P.stepProj i p c t) = t := by
  suffices h : P.stepIncl i g c ∘ₗ P.stepProj i p c = LinearMap.id from LinearMap.congr_fun h t
  refine barStep_ext fun c' a y => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  by_cases h' : P.block c' = i
  · rw [P.stepProj_gen_eq i p c h', P.stepIncl_gen, hp]
  · rw [P.stepProj_gen_ne i p c h', map_zero]
    exact (P.barGen_eq_zero_of_ne_block W' (by rw [c.property]; exact h') a y).symm

theorem stepIncl_d (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (hd : ∀ c t, g c ((W c).d t) = (W' c.val).d (g c t))
    (c : (P.blockCat i).Obj) (t : (barStep (P.blockCat i) W c).V) :
    P.stepIncl i g c ((barStep (P.blockCat i) W c).d t) =
      (barStep C W' c.val).d (P.stepIncl i g c t) := by
  suffices h : P.stepIncl i g c ∘ₗ (barStep (P.blockCat i) W c).d =
      (barStep C W' c.val).d ∘ₗ P.stepIncl i g c from LinearMap.congr_fun h t
  refine barStep_ext fun c' a y => ?_
  simp only [LinearMap.comp_apply, barStep_d_gen, map_sub, map_neg, P.stepIncl_gen, hd]

theorem stepIncl_face (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V)
    (b : ∀ c, (barStep (P.blockCat i) W c).V →ₗ[k] (W c).V)
    (b' : ∀ c, (barStep C W' c).V →ₗ[k] (W' c).V)
    (hb : ∀ c t, g c (b c t) = b' c.val (P.stepIncl i g c t))
    (c : (P.blockCat i).Obj) (t : (barStep (P.blockCat i) (barStep (P.blockCat i) W) c).V) :
    P.stepIncl i g c (barFaceStep (P.blockCat i) W b c t) =
      barFaceStep C W' b' c.val (P.stepIncl i (P.stepIncl i g) c t) := by
  suffices h : P.stepIncl i g c ∘ₗ barFaceStep (P.blockCat i) W b c =
      barFaceStep C W' b' c.val ∘ₗ P.stepIncl i (P.stepIncl i g) c from LinearMap.congr_fun h t
  refine barStep_ext₂ fun c' c'' a b₁ y => ?_
  simp only [LinearMap.comp_apply, barFaceStep_gen, barMulL_gen, map_sub, P.stepIncl_gen, hb]
  rfl

theorem stepIncl_deg (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c.val).deg h q)
    (c : (P.blockCat i).Obj) (h q : ℤ) (t : (barStep (P.blockCat i) W c).V)
    (ht : t ∈ (barStep (P.blockCat i) W c).deg h q) :
    P.stepIncl i g c t ∈ (barStep C W' c.val).deg h q := by
  refine barStep_deg_le (S := ((barStep C W' c.val).deg h q).comap (P.stepIncl i g c))
    (fun c' h₁ q₁ a y ha hy => ?_) ht
  rw [Submodule.mem_comap, P.stepIncl_gen]
  exact barGen_mem W' c.val c'.val ha (hg c' _ _ y hy) (by omega) (by omega)

theorem stepProj_deg (i : ι) {W : (P.blockCat i).Obj → GComplex k} {W' : C.Obj → GComplex k}
    (g : ∀ c, (W' c.val).V →ₗ[k] (W c).V)
    (hg : ∀ (c : (P.blockCat i).Obj) (h q : ℤ) (t : (W' c.val).V),
      t ∈ (W' c.val).deg h q → g c t ∈ (W c).deg h q)
    (c : (P.blockCat i).Obj) (h q : ℤ) (t : (barStep C W' c.val).V)
    (ht : t ∈ (barStep C W' c.val).deg h q) :
    P.stepProj i g c t ∈ (barStep (P.blockCat i) W c).deg h q := by
  refine barStep_deg_le (S := ((barStep (P.blockCat i) W c).deg h q).comap (P.stepProj i g c))
    (fun c' h₁ q₁ a y ha hy => ?_) ht
  rw [Submodule.mem_comap]
  by_cases h' : P.block c' = i
  · rw [P.stepProj_gen_eq i g c h']
    exact barGen_mem W c ⟨c', h'⟩ ha (hg ⟨c', h'⟩ _ _ y hy) (by omega) (by omega)
  · rw [P.stepProj_gen_ne i g c h']
    exact zero_mem _

/-! ### Iterated bar steps `barT` and layers `layerW` / `barLayer` -/

/-- Inclusion `barT (restrictLeft i L) s c → barT L s c.val` by induction on length `s`. -/
def barTIncl (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj),
      (barT (P.restrictLeft i L) s c).V →ₗ[k] (barT L s c.val).V
  | 0, _ => LinearMap.id
  | s + 1, c => P.stepIncl i (barTIncl L i s) c

/-- Projection `barT L s c.val → barT (restrictLeft i L) s c` by induction on length `s`. -/
def barTProj (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj),
      (barT L s c.val).V →ₗ[k] (barT (P.restrictLeft i L) s c).V
  | 0, _ => LinearMap.id
  | s + 1, c => P.stepProj i (barTProj L i s) c

theorem barTProj_barTIncl (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (t : (barT (P.restrictLeft i L) s c).V),
      P.barTProj L i s c (P.barTIncl L i s c t) = t
  | 0, _, _ => rfl
  | s + 1, c, t => P.stepProj_stepIncl i (P.barTIncl L i s) (P.barTProj L i s)
      (barTProj_barTIncl L i s) c t

theorem barTIncl_barTProj (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (t : (barT L s c.val).V),
      P.barTIncl L i s c (P.barTProj L i s c t) = t
  | 0, _, _ => rfl
  | s + 1, c, t => P.stepIncl_stepProj i (P.barTIncl L i s) (P.barTProj L i s)
      (barTIncl_barTProj L i s) c t

theorem barTIncl_d (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (t : (barT (P.restrictLeft i L) s c).V),
      P.barTIncl L i s c ((barT (P.restrictLeft i L) s c).d t) =
        (barT L s c.val).d (P.barTIncl L i s c t)
  | 0, _, _ => rfl
  | s + 1, c, t => P.stepIncl_d i (P.barTIncl L i s) (barTIncl_d L i s) c t

theorem barTIncl_face (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (t : (barT (P.restrictLeft i L) (s + 1) c).V),
      P.barTIncl L i s c (barFace (P.restrictLeft i L) s c t) =
        barFace L s c.val (P.barTIncl L i (s + 1) c t)
  | 0, c, t => by
    suffices h : barFaceZero (P.restrictLeft i L) c =
        barFaceZero L c.val ∘ₗ P.stepIncl i (fun _ => LinearMap.id) c from LinearMap.congr_fun h t
    refine barStep_ext fun c' a x => ?_
    rw [LinearMap.comp_apply, P.stepIncl_gen, barFaceZero_gen, barFaceZero_gen]
    rfl
  | s + 1, c, t => P.stepIncl_face i (P.barTIncl L i s) (barFace (P.restrictLeft i L) s)
      (barFace L s) (barTIncl_face L i s) c t

theorem barTIncl_deg (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (h q : ℤ) (t : (barT (P.restrictLeft i L) s c).V),
      t ∈ (barT (P.restrictLeft i L) s c).deg h q →
      P.barTIncl L i s c t ∈ (barT L s c.val).deg h q
  | 0, _, _, _, _, ht => ht
  | s + 1, c, h, q, t, ht => P.stepIncl_deg i (P.barTIncl L i s) (barTIncl_deg L i s) c h q t ht

theorem barTProj_deg (L : C.LeftModule) (i : ι) :
    ∀ (s : ℕ) (c : (P.blockCat i).Obj) (h q : ℤ) (t : (barT L s c.val).V),
      t ∈ (barT L s c.val).deg h q →
      P.barTProj L i s c t ∈ (barT (P.restrictLeft i L) s c).deg h q
  | 0, _, _, _, _, ht => ht
  | s + 1, c, h, q, t, ht => P.stepProj_deg i (P.barTProj L i s) (barTProj_deg L i s) c h q t ht

open Classical in
/-- Inclusion on a general layer `layerW (restrictRight i M) W → layerW M W'`. -/
def layerWIncl (M : C.RightModule) (i : ι) {W : (P.blockCat i).Obj → GComplex k}
    {W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) :
    (layerW (P.restrictRight i M) W).V →ₗ[k] (layerW M W').V :=
  show BarLayerV (P.restrictRight i M) W →ₗ[k] BarLayerV M W' from
    DirectSum.toModule k (P.blockCat i).Obj _ fun c =>
      TensorProduct.lift (layerGen M W' c.val) ∘ₗ TensorProduct.map LinearMap.id (g c)

theorem layerWIncl_gen (M : C.RightModule) (i : ι) {W : (P.blockCat i).Obj → GComplex k}
    {W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V) (c : (P.blockCat i).Obj)
    (m : (M.obj c.val).V) (t : (W c).V) :
    P.layerWIncl M i g (layerGen (P.restrictRight i M) W c m t) =
      layerGen M W' c.val m (g c t) := by
  classical
  unfold layerWIncl
  erw [DirectSum.toModule_lof]
  rfl

theorem layerWIncl_d (M : C.RightModule) (i : ι) {W : (P.blockCat i).Obj → GComplex k}
    {W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V)
    (hd : ∀ c t, g c ((W c).d t) = (W' c.val).d (g c t))
    (x : (layerW (P.restrictRight i M) W).V) :
    P.layerWIncl M i g ((layerW (P.restrictRight i M) W).d x) =
      (layerW M W').d (P.layerWIncl M i g x) := by
  suffices h : P.layerWIncl M i g ∘ₗ (layerW (P.restrictRight i M) W).d =
      (layerW M W').d ∘ₗ P.layerWIncl M i g from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, layerW_d_gen, map_add, P.layerWIncl_gen, hd]

theorem layerWIncl_outer (M : C.RightModule) (i : ι) {W : (P.blockCat i).Obj → GComplex k}
    {W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V)
    (b : ∀ c, (barStep (P.blockCat i) W c).V →ₗ[k] (W c).V)
    (b' : ∀ c, (barStep C W' c).V →ₗ[k] (W' c).V)
    (hb : ∀ c t, g c (b c t) = b' c.val (P.stepIncl i g c t))
    (x : (layerW (P.restrictRight i M) (barStep (P.blockCat i) W)).V) :
    P.layerWIncl M i g (barOuterW (P.restrictRight i M) W b x) =
      barOuterW M W' b' (P.layerWIncl M i (P.stepIncl i g) x) := by
  suffices h : P.layerWIncl M i g ∘ₗ barOuterW (P.restrictRight i M) W b =
      barOuterW M W' b' ∘ₗ P.layerWIncl M i (P.stepIncl i g) from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m a t => ?_
  simp only [LinearMap.comp_apply, barOuterW_gen, barActRightL_gen, map_sub, P.layerWIncl_gen,
    P.stepIncl_gen, hb]
  rfl

theorem layerWIncl_deg (M : C.RightModule) (i : ι) {W : (P.blockCat i).Obj → GComplex k}
    {W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c.val).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c.val).deg h q)
    (h q : ℤ) (x : (layerW (P.restrictRight i M) W).V)
    (hx : x ∈ (layerW (P.restrictRight i M) W).deg h q) :
    P.layerWIncl M i g x ∈ (layerW M W').deg h q := by
  refine layerW_deg_le (S := ((layerW M W').deg h q).comap (P.layerWIncl M i g))
    (fun c h₁ q₁ m t hm ht => ?_) hx
  rw [Submodule.mem_comap, P.layerWIncl_gen]
  exact layerGen_mem M W' c.val hm (hg c _ _ t ht) (by omega) (by omega)

/-- Inclusion of the length-`s` layer of block `i` into the length-`s` layer of `C`. -/
def barLayerInclBlock (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ) :
    (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V →ₗ[k] (barLayer M L s).V :=
  P.layerWIncl M i (P.barTIncl L i s)

theorem barLayerInclBlock_d (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V) :
    P.barLayerInclBlock M L i s
        ((barLayer (P.restrictRight i M) (P.restrictLeft i L) s).d x) =
      (barLayer M L s).d (P.barLayerInclBlock M L i s x) :=
  P.layerWIncl_d M i (P.barTIncl L i s) (P.barTIncl_d L i s) x

theorem barLayerInclBlock_outer (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) (s + 1)).V) :
    P.barLayerInclBlock M L i s
        (barOuter (P.restrictRight i M) (P.restrictLeft i L) s x) =
      barOuter M L s (P.barLayerInclBlock M L i (s + 1) x) :=
  P.layerWIncl_outer M i (P.barTIncl L i s) (barFace (P.restrictLeft i L) s) (barFace L s)
    (P.barTIncl_face L i s) x

theorem barLayerInclBlock_deg (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (h q : ℤ) (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V)
    (hx : x ∈ (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).deg h q) :
    P.barLayerInclBlock M L i s x ∈ (barLayer M L s).deg h q :=
  P.layerWIncl_deg M i (P.barTIncl L i s) (P.barTIncl_deg L i s) h q x hx

/-! ### Chain-level orthogonal splitting of `barTensor` -/

/-- Underlying linear map of the block-`i` inclusion into `barTensor M L`. -/
def barBlockInclV (M : C.RightModule) (L : C.LeftModule) (i : ι) :
    (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V →ₗ[k] (barTensor M L).V :=
  show (⨁ s : ℕ, (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V) →ₗ[k]
      (⨁ s : ℕ, (barLayer M L s).V) from
    DirectSum.lmap fun s => P.barLayerInclBlock M L i s

theorem barBlockInclV_layer (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V) :
    P.barBlockInclV M L i (barLayerIncl _ _ s x) =
      barLayerIncl M L s (P.barLayerInclBlock M L i s x) :=
  DirectSum.lmap_lof (fun s => P.barLayerInclBlock M L i s) s x

/-- The chain-level inclusion of the block-`i` bar complex into `barTensor M L`. -/
def barBlockIncl (M : C.RightModule) (L : C.LeftModule) (i : ι) :
    GComplex.Hom (barTensor (P.restrictRight i M) (P.restrictLeft i L)) (barTensor M L) where
  f := P.barBlockInclV M L i
  comm := by
    refine barTensor_ext fun s x => ?_
    rcases s with _ | s
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_zero,
        P.barBlockInclV_layer, P.barBlockInclV_layer, barTensor_d_layerIncl_zero,
        P.barLayerInclBlock_d]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add,
        P.barBlockInclV_layer, P.barBlockInclV_layer, P.barBlockInclV_layer,
        barTensor_d_layerIncl_succ, P.barLayerInclBlock_d, P.barLayerInclBlock_outer]
  deg_le h q := by
    refine barTensor_deg_le fun s x hx => ?_
    change P.barBlockInclV M L i (barLayerIncl _ _ s x) ∈ (barTensor M L).deg h q
    rw [P.barBlockInclV_layer]
    exact barLayerIncl_mem M L s (P.barLayerInclBlock_deg M L i s h q x hx)

theorem barBlockIncl_layer (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V) :
    (P.barBlockIncl M L i).f (barLayerIncl _ _ s x) =
      barLayerIncl M L s (P.barLayerInclBlock M L i s x) :=
  P.barBlockInclV_layer M L i s x

open Classical in
/-- Underlying linear map `⨁ᵢ (M|ᵢ ⊗^L_{Cᵢ} L|ᵢ) → M ⊗^L_C L`. -/
def barBlockSumToTotalV (M : C.RightModule) (L : C.LeftModule) :
    (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)).V →ₗ[k]
      (barTensor M L).V :=
  show (⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) →ₗ[k]
      (barTensor M L).V from
    DirectSum.toModule k ι _ fun i => (P.barBlockIncl M L i).f

theorem barBlockSumToTotalV_incl (M : C.RightModule) (L : C.LeftModule) (i : ι)
    (x : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    P.barBlockSumToTotalV M L
        (GComplex.sumIncl
          (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i x) =
      (P.barBlockIncl M L i).f x := by
  classical
  unfold barBlockSumToTotalV
  erw [DirectSum.toModule_lof]

/-- The chain map `⨁ᵢ (M|ᵢ ⊗^L_{Cᵢ} L|ᵢ) → M ⊗^L_C L`. -/
def barBlockSumToTotal (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L))
      (barTensor M L) where
  f := P.barBlockSumToTotalV M L
  comm := by
    refine GComplex.sum_ext fun i x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GComplex.sum_d_incl,
      P.barBlockSumToTotalV_incl, P.barBlockSumToTotalV_incl, (P.barBlockIncl M L i).comm_apply]
  deg_le h q := by
    refine GComplex.sum_deg_le fun i x hx => ?_
    change P.barBlockSumToTotalV M L (GComplex.sumIncl _ i x) ∈ (barTensor M L).deg h q
    rw [P.barBlockSumToTotalV_incl]
    exact (P.barBlockIncl M L i).deg_le h q hx

theorem barBlockSumToTotal_incl (M : C.RightModule) (L : C.LeftModule) (i : ι)
    (x : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    (P.barBlockSumToTotal M L).f
        (GComplex.sumIncl
          (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i x) =
      (P.barBlockIncl M L i).f x :=
  P.barBlockSumToTotalV_incl M L i x

open Classical in
/-- Map from the length-`s` layer `layerW M (barT L s)` into the block direct sum. -/
def layerWToSum (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    (layerW M (barT L s)).V →ₗ[k]
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)).V :=
  show BarLayerV M (barT L s) →ₗ[k] _ from
    DirectSum.toModule k C.Obj _ fun c =>
      GComplex.sumIncl
        (fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)) (P.block c) ∘ₗ
        barLayerIncl (P.restrictRight (P.block c) M) (P.restrictLeft (P.block c) L) s ∘ₗ
          TensorProduct.lift
            (layerGen (P.restrictRight (P.block c) M)
              (barT (P.restrictLeft (P.block c) L) s) ⟨c, rfl⟩) ∘ₗ
            TensorProduct.map LinearMap.id (P.barTProj L (P.block c) s ⟨c, rfl⟩)

theorem layerWToSum_gen (M : C.RightModule) (L : C.LeftModule) (s : ℕ) (c : C.Obj)
    (m : (M.obj c).V) (t : (barT L s c).V) :
    P.layerWToSum M L s (layerGen M (barT L s) c m t) =
      GComplex.sumIncl
        (fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)) (P.block c)
        (barLayerIncl (P.restrictRight (P.block c) M) (P.restrictLeft (P.block c) L) s
          (layerGen (P.restrictRight (P.block c) M)
            (barT (P.restrictLeft (P.block c) L) s) ⟨c, rfl⟩ m
            (P.barTProj L (P.block c) s ⟨c, rfl⟩ t))) := by
  classical
  unfold layerWToSum
  erw [DirectSum.toModule_lof]
  rfl

/-- Underlying linear map `M ⊗^L_C L → ⨁ᵢ (M|ᵢ ⊗^L_{Cᵢ} L|ᵢ)`. -/
def barTotalToSumV (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k]
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)).V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] _ from
    DirectSum.toModule k ℕ _ fun s => P.layerWToSum M L s

theorem barTotalToSumV_layer (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L s).V) :
    P.barTotalToSumV M L (barLayerIncl M L s x) = P.layerWToSum M L s x := by
  unfold barTotalToSumV
  erw [DirectSum.toModule_lof]
  rfl

theorem layerWToSum_layerWIncl (M : C.RightModule) (L : C.LeftModule) (i : ι) (s : ℕ)
    (x : (layerW (P.restrictRight i M) (barT (P.restrictLeft i L) s)).V) :
    P.layerWToSum M L s (P.layerWIncl M i (P.barTIncl L i s) x) =
      GComplex.sumIncl
        (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i
        (barLayerIncl (P.restrictRight i M) (P.restrictLeft i L) s x) := by
  suffices h :
      P.layerWToSum M L s ∘ₗ P.layerWIncl M i (P.barTIncl L i s) =
        GComplex.sumIncl (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i ∘ₗ
          (barLayerIncl (P.restrictRight i M) (P.restrictLeft i L) s :
            (layerW (P.restrictRight i M) (barT (P.restrictLeft i L) s)).V →ₗ[k] _) from
    LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  rcases c with ⟨c₀, rfl⟩
  simp only [LinearMap.comp_apply, P.layerWIncl_gen, P.layerWToSum_gen, P.barTProj_barTIncl]
  rfl

theorem barBlockSumToTotal_layerWToSum (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (layerW M (barT L s)).V) :
    (P.barBlockSumToTotal M L).f (P.layerWToSum M L s x) = barLayerIncl M L s x := by
  suffices h :
      (P.barBlockSumToTotal M L).f ∘ₗ P.layerWToSum M L s =
        (barLayerIncl M L s : (layerW M (barT L s)).V →ₗ[k] (barTensor M L).V) from
    LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  rw [LinearMap.comp_apply, P.layerWToSum_gen, P.barBlockSumToTotal_incl]
  exact (P.barBlockIncl_layer M L (P.block c) s _).trans
    (congrArg (barLayerIncl M L s)
      ((P.layerWIncl_gen M (P.block c) (P.barTIncl L (P.block c) s) ⟨c, rfl⟩ m _).trans
        (congrArg (layerGen M (barT L s) c m) (P.barTIncl_barTProj L (P.block c) s ⟨c, rfl⟩ t))))

theorem barTotalToSumV_barBlockSumToTotal (M : C.RightModule) (L : C.LeftModule)
    (y : (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    P.barTotalToSumV M L ((P.barBlockSumToTotal M L).f y) = y := by
  suffices h : P.barTotalToSumV M L ∘ₗ (P.barBlockSumToTotal M L).f = LinearMap.id from
    LinearMap.congr_fun h y
  refine GComplex.sum_ext fun i x => ?_
  have h1 :
      P.barTotalToSumV M L ∘ₗ (P.barBlockIncl M L i).f =
        GComplex.sumIncl (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i := by
    refine barTensor_ext fun s z => ?_
    rw [LinearMap.comp_apply, P.barBlockIncl_layer, P.barTotalToSumV_layer]
    exact P.layerWToSum_layerWIncl M L i s z
  rw [LinearMap.comp_apply, LinearMap.id_apply, P.barBlockSumToTotal_incl]
  exact LinearMap.congr_fun h1 x

theorem barBlockSumToTotal_barTotalToSumV (M : C.RightModule) (L : C.LeftModule)
    (x : (barTensor M L).V) :
    (P.barBlockSumToTotal M L).f (P.barTotalToSumV M L x) = x := by
  suffices h : (P.barBlockSumToTotal M L).f ∘ₗ P.barTotalToSumV M L = LinearMap.id from
    LinearMap.congr_fun h x
  refine barTensor_ext fun s z => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, P.barTotalToSumV_layer]
  exact P.barBlockSumToTotal_layerWToSum M L s z

theorem layerWToSum_deg (M : C.RightModule) (L : C.LeftModule) (s : ℕ) (h q : ℤ)
    (z : (layerW M (barT L s)).V) (hz : z ∈ (layerW M (barT L s)).deg h q) :
    P.layerWToSum M L s z ∈
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)).deg h q := by
  refine layerW_deg_le
    (S := ((GComplex.sum ι fun i =>
      barTensor (P.restrictRight i M) (P.restrictLeft i L)).deg h q).comap (P.layerWToSum M L s))
    (fun c h₁ q₁ m t hm ht => ?_) hz
  rw [Submodule.mem_comap, P.layerWToSum_gen]
  exact GComplex.sumIncl_mem _ (P.block c)
    (barLayerIncl_mem _ _ s
      (layerGen_mem (P.restrictRight (P.block c) M) (barT (P.restrictLeft (P.block c) L) s)
        ⟨c, rfl⟩ hm (P.barTProj_deg L (P.block c) s ⟨c, rfl⟩ _ _ t ht) (by omega) (by omega)))

/-- The chain map `M ⊗^L_C L → ⨁ᵢ (M|ᵢ ⊗^L_{Cᵢ} L|ᵢ)`. -/
def barTotalToSum (M : C.RightModule) (L : C.LeftModule) :
    GComplex.Hom (barTensor M L)
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)) where
  f := P.barTotalToSumV M L
  comm := by
    refine LinearMap.ext fun x => ?_
    change P.barTotalToSumV M L ((barTensor M L).d x) =
      (GComplex.sum ι _).d (P.barTotalToSumV M L x)
    calc
      P.barTotalToSumV M L ((barTensor M L).d x)
          = P.barTotalToSumV M L
              ((barTensor M L).d ((P.barBlockSumToTotal M L).f (P.barTotalToSumV M L x))) := by
            rw [P.barBlockSumToTotal_barTotalToSumV]
      _ = P.barTotalToSumV M L
            ((P.barBlockSumToTotal M L).f ((GComplex.sum ι _).d (P.barTotalToSumV M L x))) := by
            rw [(P.barBlockSumToTotal M L).comm_apply]
      _ = (GComplex.sum ι _).d (P.barTotalToSumV M L x) :=
            P.barTotalToSumV_barBlockSumToTotal M L _
  deg_le h q := by
    refine barTensor_deg_le fun s z hz => ?_
    change P.barTotalToSumV M L (barLayerIncl M L s z) ∈ (GComplex.sum ι _).deg h q
    rw [P.barTotalToSumV_layer]
    exact P.layerWToSum_deg M L s h q z hz

/-- **Chain-level orthogonal splitting of the two-sided bar construction** (Paper X, Prop. 5.4,
l. 3033–3038; blueprint item C19): `M ⊗^L_C L ≃ ⨁ᵢ (M|ᵢ ⊗^L_{Cᵢ} L|ᵢ)` as bigraded chain
complexes, commuting with the total bar differential, bidegrees, and bar length. -/
def barTensorOrthogonalEquiv (M : C.RightModule) (L : C.LeftModule) :
    ChainIso (barTensor M L)
      (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L)) where
  toHom := P.barTotalToSum M L
  invHom := P.barBlockSumToTotal M L
  left_inv := P.barBlockSumToTotal_barTotalToSumV M L
  right_inv := P.barTotalToSumV_barBlockSumToTotal M L

/-- Compatibility of `barTensorOrthogonalEquiv` with the bar length grading. -/
theorem barTensorOrthogonalEquiv_inv_layer (M : C.RightModule) (L : C.LeftModule) (i : ι)
    (s : ℕ) (x : (barLayer (P.restrictRight i M) (P.restrictLeft i L) s).V) :
    (P.barTensorOrthogonalEquiv M L).invHom.f
        (GComplex.sumIncl
          (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i
          (barLayerIncl _ _ s x)) =
      barLayerIncl M L s (P.barLayerInclBlock M L i s x) :=
  (P.barBlockSumToTotal_incl M L i _).trans (P.barBlockIncl_layer M L i s x)

end OrthogonalPartition

/-! ### Direct sum projections, inclusions, and binary orthogonal splitting -/

open Classical in
/-- Underlying linear map of the summand projection of a direct sum of complexes. -/
def sumProjV {J : Type} (A : J → GComplex k) (j : J) : (GComplex.sum J A).V →ₗ[k] (A j).V :=
  show (⨁ i : J, (A i).V) →ₗ[k] (A j).V from DirectSum.component k J (fun i => (A i).V) j

open Classical in
theorem sumProjV_incl_self {J : Type} (A : J → GComplex k) (j : J) (x : (A j).V) :
    sumProjV A j (GComplex.sumIncl A j x) = x :=
  DirectSum.component.lof_self k (M := fun i => (A i).V) j x

open Classical in
theorem sumProjV_incl_ne {J : Type} (A : J → GComplex k) {i j : J} (h : i ≠ j) (x : (A i).V) :
    sumProjV A j (GComplex.sumIncl A i x) = 0 :=
  (DirectSum.component.of k (M := fun l => (A l).V) j i x).trans (dite_eq_right h)

/-- Summand projection of a direct sum of bigraded complexes, as a chain map. -/
def sumProjHom {J : Type} (A : J → GComplex k) (j : J) :
    GComplex.Hom (GComplex.sum J A) (A j) where
  f := sumProjV A j
  comm := by
    refine GComplex.sum_ext fun i x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GComplex.sum_d_incl]
    rcases eq_or_ne i j with rfl | hij
    · rw [sumProjV_incl_self, sumProjV_incl_self]
    · rw [sumProjV_incl_ne A hij, sumProjV_incl_ne A hij, map_zero]
  deg_le h q := by
    refine GComplex.sum_deg_le fun i x hx => ?_
    change sumProjV A j (GComplex.sumIncl A i x) ∈ (A j).deg h q
    rcases eq_or_ne i j with rfl | hij
    · rw [sumProjV_incl_self]; exact hx
    · rw [sumProjV_incl_ne A hij]; exact zero_mem _

/-- Summand inclusion of a direct sum of bigraded complexes, as a chain map. -/
def sumInclHom {J : Type} (A : J → GComplex k) (j : J) :
    GComplex.Hom (A j) (GComplex.sum J A) where
  f := GComplex.sumIncl A j
  comm := LinearMap.ext fun x => (GComplex.sum_d_incl A j x).symm
  deg_le _ _ _ hx := GComplex.sumIncl_mem A j hx

open Classical in
theorem sum_ext_proj {J : Type} {A : J → GComplex k} {x y : (GComplex.sum J A).V}
    (h : ∀ j, (sumProjHom A j).f x = (sumProjHom A j).f y) : x = y :=
  DirectSum.ext_component k h

/-- The chain-level projection from `barTensor M L` onto the `i`-th block bar complex. -/
def OrthogonalPartition.barBlockProj {C : DGCat k} {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) (i : ι) :
    GComplex.Hom (barTensor M L) (barTensor (P.restrictRight i M) (P.restrictLeft i L)) :=
  (sumProjHom (fun j => barTensor (P.restrictRight j M) (P.restrictLeft j L)) i).comp
    (P.barTensorOrthogonalEquiv M L).toHom

theorem OrthogonalPartition.barBlockProj_comp_incl_self {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) (i : ι)
    (x : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    (P.barBlockProj M L i).f ((P.barBlockIncl M L i).f x) = x := by
  change sumProjV _ i (P.barTotalToSumV M L ((P.barBlockIncl M L i).f x)) = x
  rw [← P.barBlockSumToTotal_incl, P.barTotalToSumV_barBlockSumToTotal, sumProjV_incl_self]

theorem OrthogonalPartition.barBlockProj_comp_incl_ne {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) {i j : ι} (h : j ≠ i)
    (x : (barTensor (P.restrictRight j M) (P.restrictLeft j L)).V) :
    (P.barBlockProj M L i).f ((P.barBlockIncl M L j).f x) = 0 := by
  change sumProjV _ i (P.barTotalToSumV M L ((P.barBlockIncl M L j).f x)) = 0
  rw [← P.barBlockSumToTotal_incl, P.barTotalToSumV_barBlockSumToTotal, sumProjV_incl_ne _ h]

/-- Internal bigrading of the binary direct sum `A ⊕ B`. -/
theorem binarySum_isInternal (A B : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => (A.deg p.1 p.2).prod (B.deg p.1 p.2)) := by
  refine GComplex.isInternal_of_proj _ (fun _ : ℤ × ℤ => A.V × B.V) (fun p => p)
    (fun p => LinearMap.prodMap (A.proj p) (B.proj p)) ?_ ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have ha : (a, (0 : B.V)) ∈ ⨆ p : ℤ × ℤ, (A.deg p.1 p.2).prod (B.deg p.1 p.2) :=
      A.mem_of_deg_le
        ((⨆ p : ℤ × ℤ, (A.deg p.1 p.2).prod (B.deg p.1 p.2)).comap (LinearMap.inl k A.V B.V))
        (fun h q z hz => Submodule.mem_iSup_of_mem (h, q) ⟨hz, zero_mem _⟩) a
    have hb : ((0 : A.V), b) ∈ ⨆ p : ℤ × ℤ, (A.deg p.1 p.2).prod (B.deg p.1 p.2) :=
      B.mem_of_deg_le
        ((⨆ p : ℤ × ℤ, (A.deg p.1 p.2).prod (B.deg p.1 p.2)).comap (LinearMap.inr k A.V B.V))
        (fun h q z hz => Submodule.mem_iSup_of_mem (h, q) ⟨zero_mem _, hz⟩) b
    simpa using add_mem ha hb
  · rintro i p hne ⟨a, b⟩ ⟨ha, hb⟩
    have h1 : A.proj p a = 0 := A.proj_of_mem_ne (r := i) (fun h => hne h.symm) ha
    have h2 : B.proj p b = 0 := B.proj_of_mem_ne (r := i) (fun h => hne h.symm) hb
    simp [h1, h2]
  · rintro ⟨a, b⟩ hx
    have ha : a = 0 := A.eq_zero_of_proj a fun p => by simpa using congrArg Prod.fst (hx p)
    have hb : b = 0 := B.eq_zero_of_proj b fun p => by simpa using congrArg Prod.snd (hx p)
    simp [ha, hb]

/-- The binary direct sum `A ⊕ B` of two bigraded complexes, with carrier `A.V × B.V`. -/
@[reducible] def binarySum (A B : GComplex k) : GComplex k where
  V := A.V × B.V
  deg h q := (A.deg h q).prod (B.deg h q)
  d := LinearMap.prodMap A.d B.d
  sgn := LinearMap.prodMap A.sgn B.sgn
  isInternal := binarySum_isInternal A B
  d_sq := LinearMap.ext fun ⟨a, b⟩ => by simp
  d_deg _ _ _ hx := ⟨A.d_deg _ _ _ hx.1, B.d_deg _ _ _ hx.2⟩
  sgn_deg _ _ _ hx := Prod.ext (A.sgn_deg _ _ _ hx.1) (B.sgn_deg _ _ _ hx.2)

/-- Chain isomorphism `GComplex.sum Bool F ≃ binarySum (F true) (F false)`. -/
def sumBoolEquiv (F : Bool → GComplex k) :
    ChainIso (GComplex.sum Bool F) (binarySum (F true) (F false)) where
  toHom :=
    { f := LinearMap.prod (sumProjHom F true).f (sumProjHom F false).f
      comm := LinearMap.ext fun x =>
        Prod.ext ((sumProjHom F true).comm_apply x) ((sumProjHom F false).comm_apply x)
      deg_le := fun h q _ hx =>
        ⟨(sumProjHom F true).deg_le h q hx, (sumProjHom F false).deg_le h q hx⟩ }
  invHom :=
    { f := LinearMap.coprod (GComplex.sumIncl F true) (GComplex.sumIncl F false)
      comm := LinearMap.ext fun ⟨a, b⟩ => by simp [GComplex.sum_d_incl]
      deg_le := fun h q ⟨a, b⟩ ⟨ha, hb⟩ =>
        add_mem (GComplex.sumIncl_mem F true ha) (GComplex.sumIncl_mem F false hb) }
  left_inv x := by
    refine sum_ext_proj fun b => ?_
    change sumProjV F b
      (GComplex.sumIncl F true (sumProjV F true x) +
        GComplex.sumIncl F false (sumProjV F false x)) = sumProjV F b x
    rw [map_add]
    cases b
    · rw [sumProjV_incl_ne F (by decide), sumProjV_incl_self, zero_add]
    · rw [sumProjV_incl_self, sumProjV_incl_ne F (by decide), add_zero]
  right_inv := fun ⟨a, b⟩ => by
    refine Prod.ext ?_ ?_
    · change sumProjV F true (GComplex.sumIncl F true a + GComplex.sumIncl F false b) = a
      rw [map_add, sumProjV_incl_self, sumProjV_incl_ne F (by decide), add_zero]
    · change sumProjV F false (GComplex.sumIncl F true a + GComplex.sumIncl F false b) = b
      rw [map_add, sumProjV_incl_ne F (by decide), sumProjV_incl_self, zero_add]

/-- **Binary orthogonal bar splitting** (Paper X, Prop. 5.4): for `C = C₁ ⊕ C₂` indexed by
`Bool`, `M ⊗^L_C L ≃ (M|₁ ⊗^L_{C₁} L|₁) ⊕ (M|₂ ⊗^L_{C₂} L|₂)` as bigraded chain complexes. -/
def barTensorBinaryEquiv {C : DGCat k} (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) :
    ChainIso (barTensor M L)
      (binarySum
        (barTensor (P.restrictRight true M) (P.restrictLeft true L))
        (barTensor (P.restrictRight false M) (P.restrictLeft false L))) :=
  (P.barTensorOrthogonalEquiv M L).trans (sumBoolEquiv _)

/-! ### Induced bigraded cohomology isomorphisms -/

open Classical in
theorem sumCohomologyMap_proj {J : Type} (A : J → GComplex k) (j : J) :
    (sumProjHom A j).mapH ∘ₗ
        DirectSum.toModule k J (GComplex.sum J A).H (fun i => (sumInclHom A i).mapH) =
      DirectSum.component k J (fun i => (A i).H) j := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  simp only [LinearMap.comp_apply, DirectSum.toModule_lof, GComplex.Hom.mapH_cls]
  rcases eq_or_ne i j with rfl | hij
  · rw [DirectSum.component.lof_self]
    exact GComplex.cls_congr _ _ _ (sumProjV_incl_self A i x)
  · have hp : DirectSum.component k J (fun i => (A i).H) j
        (DirectSum.lof k J (fun i => (A i).H) i ((A i).cls x hx)) = 0 := by
      simp only [DirectSum.component.of, hij, dite_false]
    rw [hp, GComplex.cls_eq_zero_iff_exists]
    exact ⟨0, (map_zero _).trans (sumProjV_incl_ne A hij x).symm⟩

open Classical in
/-- Cohomology commutes with arbitrary direct sums of bigraded complexes. -/
def sumCohomologyEquiv {J : Type} (A : J → GComplex k) :
    (GComplex.sum J A).H ≃ₗ[k] ⨁ j : J, (A j).H :=
  (LinearEquiv.ofBijective
    (DirectSum.toModule k J (GComplex.sum J A).H fun i => (sumInclHom A i).mapH)
    (by
      constructor
      · intro x y h
        refine DirectSum.ext_component k fun j => ?_
        exact (LinearMap.congr_fun (sumCohomologyMap_proj A j) x).symm.trans
          ((congrArg (sumProjHom A j).mapH h).trans
            (LinearMap.congr_fun (sumCohomologyMap_proj A j) y))
      · intro ξ
        obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
        let z (j : J) := (sumProjHom A j).f x
        let hz (j : J) := (sumProjHom A j).map_closed hx
        refine ⟨∑ j ∈ x.support,
          DirectSum.lof k J (fun i => (A i).H) j ((A j).cls (z j) (hz j)), ?_⟩
        simp only [map_sum, DirectSum.toModule_lof]
        change (∑ j ∈ x.support,
          (Submodule.mkQ _ : (GComplex.sum J A).cocycles →ₗ[k] _)
            ⟨GComplex.sumIncl A j (z j), _⟩) = _
        rw [← map_sum]
        refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
        rw [Submodule.coe_sum]
        exact DirectSum.sum_support_of x)).symm

open Classical in
theorem sumCohomologyEquiv_component {J : Type} (A : J → GComplex k) (j : J)
    (ξ : (GComplex.sum J A).H) :
    DirectSum.component k J (fun i => (A i).H) j (sumCohomologyEquiv A ξ) =
      (sumProjHom A j).mapH ξ := by
  have h := LinearMap.congr_fun (sumCohomologyMap_proj A j) (sumCohomologyEquiv A ξ)
  simpa [sumCohomologyEquiv] using h.symm

open Classical in
/-- Each bidegree `(h, q)` cohomology of a direct sum splits as the direct sum of the `(h, q)`
cohomologies of the summands. -/
def sumHdegEquiv {J : Type} (A : J → GComplex k) (h q : ℤ) :
    (GComplex.sum J A).Hdeg h q ≃ₗ[k] ⨁ j : J, (A j).Hdeg h q :=
  (LinearEquiv.ofBijective
    (DirectSum.toModule k J ((GComplex.sum J A).Hdeg h q) fun i =>
      (sumInclHom A i).mapH.restrict fun _ hξ => (sumInclHom A i).mapH_mem_Hdeg hξ)
    (by
      constructor
      · intro x y hxy
        have hl :
            (DirectSum.toModule k J (GComplex.sum J A).H fun i => (sumInclHom A i).mapH) ∘ₗ
              DirectSum.lmap (fun i => ((A i).Hdeg h q).subtype) =
            ((GComplex.sum J A).Hdeg h q).subtype ∘ₗ
              DirectSum.toModule k J ((GComplex.sum J A).Hdeg h q) (fun i =>
                (sumInclHom A i).mapH.restrict fun _ hξ => (sumInclHom A i).mapH_mem_Hdeg hξ) := by
          refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun v => ?_
          simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof,
            Submodule.subtype_apply, LinearMap.restrict_apply]
        have hcomp_lmap (j : J) :
            DirectSum.component k J (fun i => (A i).H) j ∘ₗ
              DirectSum.lmap (fun i => ((A i).Hdeg h q).subtype) =
            ((A j).Hdeg h q).subtype ∘ₗ
              DirectSum.component k J (fun i => (A i).Hdeg h q) j := by
          refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun v => ?_
          simp only [LinearMap.comp_apply, DirectSum.lmap_lof, Submodule.subtype_apply]
          rcases eq_or_ne i j with rfl | hij
          · simp [DirectSum.component.lof_self]
          · simp [DirectSum.component.of, hij]
        have hcoe :
            (DirectSum.toModule k J (GComplex.sum J A).H fun i => (sumInclHom A i).mapH)
              (DirectSum.lmap (fun i => ((A i).Hdeg h q).subtype) x) =
            (DirectSum.toModule k J (GComplex.sum J A).H fun i => (sumInclHom A i).mapH)
              (DirectSum.lmap (fun i => ((A i).Hdeg h q).subtype) y) := by
          have hx := LinearMap.congr_fun hl x
          have hy := LinearMap.congr_fun hl y
          simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hx hy
          rw [hx, hy, hxy]
        refine DirectSum.ext_component k fun j => Subtype.ext ?_
        have h1 := (LinearMap.congr_fun (sumCohomologyMap_proj A j) _).symm.trans
          ((congrArg (sumProjHom A j).mapH hcoe).trans
            (LinearMap.congr_fun (sumCohomologyMap_proj A j) _))
        have hx := LinearMap.congr_fun (hcomp_lmap j) x
        have hy := LinearMap.congr_fun (hcomp_lmap j) y
        simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hx hy
        rw [← hx, ← hy]
        exact h1
      · rintro ⟨ξ, hξ⟩
        let u := sumCohomologyEquiv A ξ
        have hu (j : J) : DirectSum.component k J (fun i => (A i).H) j u ∈ (A j).Hdeg h q := by
          rw [sumCohomologyEquiv_component]
          exact (sumProjHom A j).mapH_mem_Hdeg hξ
        refine ⟨∑ j ∈ u.support,
          DirectSum.lof k J (fun i => (A i).Hdeg h q) j
            ⟨DirectSum.component k J (fun i => (A i).H) j u, hu j⟩, ?_⟩
        refine Subtype.ext ?_
        have hsum : (∑ j ∈ u.support,
            (sumInclHom A j).mapH (DirectSum.component k J (fun i => (A i).H) j u)) = ξ := by
          have hinv := (sumCohomologyEquiv A).symm_apply_apply ξ
          conv_rhs => rw [← hinv]
          have hsupp : u = ∑ j ∈ u.support,
              DirectSum.lof k J (fun i => (A i).H) j
                (DirectSum.component k J (fun i => (A i).H) j u) :=
            (DirectSum.sum_support_of u).symm
          change (∑ j ∈ u.support, (sumInclHom A j).mapH
              (DirectSum.component k J (fun i => (A i).H) j u)) =
            DirectSum.toModule k J (GComplex.sum J A).H (fun i => (sumInclHom A i).mapH) u
          conv_rhs => rw [hsupp]
          simp only [map_sum, DirectSum.toModule_lof]
        simpa [map_sum] using hsum)).symm

/-- **Total cohomology orthogonal splitting** (Paper X, Prop. 5.4; blueprint C19):
`H(M ⊗^L_C L) ≃ ⨁ᵢ H(M|ᵢ ⊗^L_{Cᵢ} L|ᵢ)`. -/
def barTensorOrthogonalCohomologyEquiv {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).H ≃ₗ[k]
      ⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).H :=
  (P.barTensorOrthogonalEquiv M L).mapHEquiv.trans (sumCohomologyEquiv _)

/-- **Bigraded cohomology orthogonal splitting** in each bidegree `(h, q)`:
`H^{h,q}(M ⊗^L_C L) ≃ ⨁ᵢ H^{h,q}(M|ᵢ ⊗^L_{Cᵢ} L|ᵢ)`. -/
def barTensorOrthogonalHdegEquiv {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) (h q : ℤ) :
    (barTensor M L).Hdeg h q ≃ₗ[k]
      ⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Hdeg h q :=
  ((P.barTensorOrthogonalEquiv M L).mapHdegEquiv h q).trans (sumHdegEquiv _ h q)

open Classical in
/-- Each coordinate of `barTensorOrthogonalCohomologyEquiv` is induced by `barBlockProj`. -/
theorem barTensorOrthogonalCohomologyEquiv_component {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) (i : ι)
    (ξ : (barTensor M L).H) :
    DirectSum.component k ι
       (fun j => (barTensor (P.restrictRight j M) (P.restrictLeft j L)).H) i
       (barTensorOrthogonalCohomologyEquiv P M L ξ) =
      (P.barBlockProj M L i).mapH ξ :=
  (sumCohomologyEquiv_component _ i _).trans ((GComplex.Hom.mapH_comp _ _ ξ).symm)

/-- Binary direct sum equivalence `(⨁ b : Bool, M b) ≃ M true × M false`. -/
def directSumBoolEquiv (M : Bool → Type) [∀ b, AddCommGroup (M b)]
    [∀ b, Module k (M b)] : (⨁ b : Bool, M b) ≃ₗ[k] M true × M false :=
  LinearEquiv.ofLinearMap
    (LinearMap.prod (DirectSum.component k Bool M true) (DirectSum.component k Bool M false))
    (LinearMap.coprod (DirectSum.lof k Bool M true) (DirectSum.lof k Bool M false))
    (LinearMap.ext fun ⟨a, b⟩ => Prod.ext (by simp [DirectSum.component.of])
      (by simp [DirectSum.component.of]))
    (DirectSum.linearMap_ext k fun b => LinearMap.ext fun x => by
      refine DirectSum.ext_component k fun b' => ?_
      cases b <;> cases b' <;> simp [DirectSum.component.of])

/-- Binary cohomology splitting in `JointlyQuasiIso` form. -/
theorem barTensorBinary_jointlyQuasiIso {C : DGCat k} (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) :
    GComplex.JointlyQuasiIso (P.barBlockProj M L true) (P.barBlockProj M L false) := by
  have heq :
      (fun ξ : (barTensor M L).H =>
        ((P.barBlockProj M L true).mapH ξ, (P.barBlockProj M L false).mapH ξ)) =
      (directSumBoolEquiv (k := k)
        (fun b => (barTensor (P.restrictRight b M) (P.restrictLeft b L)).H)).toFun ∘
        (barTensorOrthogonalCohomologyEquiv P M L) := by
    funext ξ
    simp [directSumBoolEquiv, barTensorOrthogonalCohomologyEquiv_component]
  rw [GComplex.JointlyQuasiIso, heq]
  exact (directSumBoolEquiv (k := k) _).bijective.comp
    (barTensorOrthogonalCohomologyEquiv P M L).bijective

/-- Binary total cohomology equivalence:
`H(M ⊗^L_{C₁ ⊕ C₂} L) ≃ H(M|₁ ⊗^L_{C₁} L|₁) × H(M|₂ ⊗^L_{C₂} L|₂)`. -/
def barTensorBinaryCohomologyEquiv {C : DGCat k} (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).H ≃ₗ[k]
      (barTensor (P.restrictRight true M) (P.restrictLeft true L)).H ×
        (barTensor (P.restrictRight false M) (P.restrictLeft false L)).H :=
  (barTensorOrthogonalCohomologyEquiv P M L).trans (directSumBoolEquiv (k := k) _)

/-- Binary bidegree-`(h, q)` cohomology equivalence. -/
def barTensorBinaryHdegEquiv {C : DGCat k} (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) (h q : ℤ) :
    (barTensor M L).Hdeg h q ≃ₗ[k]
      (barTensor (P.restrictRight true M) (P.restrictLeft true L)).Hdeg h q ×
        (barTensor (P.restrictRight false M) (P.restrictLeft false L)).Hdeg h q :=
  (barTensorOrthogonalHdegEquiv P M L h q).trans (directSumBoolEquiv (k := k) _)

open Classical in
/-- Diagonal cohomology lower bounds split across orthogonal blocks:
`H_δ^{<n}(M ⊗^L_C L) = 0` iff every block has `H_δ^{<n}(M|ᵢ ⊗^L_{Cᵢ} L|ᵢ) = 0`. -/
theorem barTensorOrthogonal_cohGE_iff {C : DGCat k} {ι : Type}
    (P : OrthogonalPartition C ι) (M : C.RightModule) (L : C.LeftModule) (n : ℤ) :
    (barTensor M L).CohGE n ↔
      ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).CohGE n := by
  constructor
  · intro hC i
    refine GComplex.CohGE.of_injective (P.barBlockIncl M L i) (fun ξ₁ ξ₂ h => ?_) hC
    have hproj := congrArg (P.barBlockProj M L i).mapH h
    have hinv (ξ : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).H) :
        (P.barBlockProj M L i).mapH ((P.barBlockIncl M L i).mapH ξ) = ξ := by
      rw [← GComplex.Hom.mapH_comp,
        GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (P.barBlockProj_comp_incl_self M L i),
        GComplex.Hom.mapH_id]
    rwa [hinv, hinv] at hproj
  · intro hblocks m hm
    rw [eq_bot_iff]
    intro ξ hξ
    apply (barTensorOrthogonalCohomologyEquiv P M L).injective
    rw [map_zero]
    refine DirectSum.ext_component k fun i => ?_
    rw [map_zero, barTensorOrthogonalCohomologyEquiv_component]
    have hmem := (P.barBlockProj M L i).mapH_mem_Hδ hξ
    rw [hblocks i m hm] at hmem
    simpa using hmem

end ExoticS4.DGCat.OrthogonalSplitting
