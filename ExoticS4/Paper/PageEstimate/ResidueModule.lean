/-
Residue fields of the bidegree `(0, 0)` ring as right test modules (X l.6753–6757, 6877–6881).
-/
module

public import ExoticS4.Paper.PageEstimate.UpperTruncation
public import ExoticS4.Lib.Homological.DGCat.RegularModule

/-! # Residue modules of a dg category with a nonpositive model

Theorem X:11.1 is stated for "any right `R'_o`-module" (X l.6753). The simplest module that is
not flat is a residue field of the ring `H^{0,0}(R'_o)`. This file builds it.

* An *augmentation* is a dg functor `ε : C → κ` to a `k`-algebra `κ` placed in bidegree
  `(0, 0)`. Restricting the regular module of `κ` gives the right module
  `ε.residueModule`, equal to `κ` at every object. It is concentrated in bidegree `(0, 0)`,
  so it has no cohomology in negative `δ` (`DGFunctor.residueModule_cohGE`), and its unit
  class is nonzero when `κ` is nontrivial.
* `LeftModule.residue_pair_ne_zero`: if the cofibre of `Hom(a, -) → L`, `f ↦ f • x`, tensored
  with `ε.residueModule` has no cohomology in negative `δ`, then `1 ⊗ x` is a nonzero class of
  the derived fibre `κ ⊗^L_C L`.
* Augmentations come from the two bounds of X l.6877–6881. If `C` has no chains in positive
  homological degree (`NonpositiveHomological`, "`R'_o` admits a dg model concentrated in
  `h ≤ 0`") and `H^{0,q}` of every Hom vanishes for `q < 0`, then every chain has a class in
  `H^{0,0}`, the class of its component of bidegree `(0, 0)` (`GComplex.topClass`), and this
  is compatible with composition. A multiplicative family of functionals on cohomology
  (`HCharacter`: a character of the category `H^{0,0}(C)`; for one object, a `k`-algebra map
  `H^{0,0}(End) → κ`) therefore gives an augmentation, `HCharacter.toFunctor`.

Both bounds are needed for multiplicativity: a product of chains of bidegrees `(0, q)` and
`(0, -q)` has bidegree `(0, 0)`, and it is a coboundary because the factor with negative
quantum degree is one.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k]

/-- A module placed in bidegree `(0, 0)` has no cohomology in other bidegrees. -/
theorem ofModule_Hdeg_eq_bot (W : Type) [AddCommGroup W] [Module k W] {h q : ℤ}
    (hne : ¬(h = 0 ∧ q = 0)) : (ofModule (k := k) W).Hdeg h q = ⊥ := by
  have hdeg : (ofModule (k := k) W).deg h q = ⊥ :=
    eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).mpr (eq_zero_of_mem_ofModule_deg W hne hx)
  unfold Hdeg
  rw [hdeg, Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot]

/-- A module placed in bidegree `(0, 0)` has no cohomology in negative `δ`. -/
theorem ofModule_cohGE (W : Type) [AddCommGroup W] [Module k W] :
    (ofModule (k := k) W).CohGE 0 :=
  fun n hn => iSup_eq_bot.mpr fun h => ofModule_Hdeg_eq_bot W (by omega)

/-- The class of an element of a module placed in bidegree `(0, 0)` vanishes only if the
element does. -/
theorem ofModule_cls_eq_zero_iff (W : Type) [AddCommGroup W] [Module k W]
    (x : (ofModule (k := k) W).V) : (ofModule (k := k) W).cls x rfl = 0 ↔ x = 0 :=
  (cls_eq_zero_iff_exists (ofModule (k := k) W) x rfl).trans
    ⟨fun ⟨_, hy⟩ => hy.symm, fun h => ⟨0, h.symm⟩⟩

variable (A : GComplex k)

/-- In a complex with no chains in homological degree one, chains of degree zero are closed. -/
theorem closed_of_deg_zero (hA : ∀ q, A.deg 1 q = ⊥) {q : ℤ} {x : A.V} (hx : x ∈ A.deg 0 q) :
    A.d x = 0 := by
  have h := A.d_deg 0 q x hx
  rwa [zero_add, hA q, Submodule.mem_bot] at h

/-- **The class of the component of bidegree `(0, 0)`**, for a complex with no chains in
homological degree one (the truncation `C → H^{0}(C)` of a nonpositive dg model followed by
the projection to quantum degree zero, X l.6877–6881). -/
def topClass (hA : ∀ q, A.deg 1 q = ⊥) : A.V →ₗ[k] A.H :=
  (Submodule.mkQ _) ∘ₗ (A.proj (0, 0)).codRestrict A.cocycles
    (fun x => A.closed_of_deg_zero hA (A.proj_mem (0, 0) x))

theorem topClass_apply (hA : ∀ q, A.deg 1 q = ⊥) (x : A.V) :
    A.topClass hA x = A.cls (A.proj (0, 0) x)
      (A.closed_of_deg_zero hA (A.proj_mem (0, 0) x)) := rfl

/-- The class of a chain of bidegree `(0, 0)` is its cohomology class. -/
theorem topClass_of_mem (hA : ∀ q, A.deg 1 q = ⊥) {x : A.V} (hx : x ∈ A.deg 0 0) :
    A.topClass hA x = A.cls x (A.closed_of_deg_zero hA hx) := by
  rw [topClass_apply]
  exact A.cls_congr _ _ (A.proj_of_mem (0, 0) hx)

/-- Homogeneous chains of other bidegrees have class zero. -/
theorem topClass_of_mem_ne (hA : ∀ q, A.deg 1 q = ⊥) {h q : ℤ} (hne : ¬(h = 0 ∧ q = 0))
    {x : A.V} (hx : x ∈ A.deg h q) : A.topClass hA x = 0 := by
  rw [topClass_apply, cls_eq_zero_iff_exists]
  refine ⟨0, ?_⟩
  rw [map_zero, A.proj_of_mem_ne (p := (0, 0)) (r := (h, q)) (fun e => hne ?_) hx]
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- Coboundaries have class zero. -/
theorem topClass_d (hA : ∀ q, A.deg 1 q = ⊥) (x : A.V) : A.topClass hA (A.d x) = 0 := by
  rw [topClass_apply, cls_eq_zero_iff_exists]
  refine ⟨A.proj (-1, 0) x, ?_⟩
  rw [A.d_proj_shift]
  norm_num

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]

/-- A composite of closed morphisms is closed. -/
theorem compL_closed (C : DGCat k) (a b c : C.Obj) {g : (C.Hom b c).V} {f : (C.Hom a b).V}
    (hg : (C.Hom b c).d g = 0) (hf : (C.Hom a b).d f = 0) :
    (C.Hom a c).d (C.compL a b c g f) = 0 := by
  rw [C.d_compL, hg, hf, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-! ### The right module of an augmentation -/

/-- **The residue module of an augmentation** `ε : C → κ`: the regular module of `κ`
restricted along `ε`. It is `κ` in bidegree `(0, 0)` at every object, and a morphism acts
through `ε`. For `κ` a residue field of `H^{0,0}(C)` this is the test module (T-res) of
`blueprint/spikes/X-empty-filling-of-O.md`. -/
def DGFunctor.residueModule (ε : DGFunctor C (ofAlgebra κ)) : C.RightModule :=
  ε.restrictRight ((ofAlgebra κ).coyoneda ())

/-- The unit of `κ` in the residue module at an object. -/
def DGFunctor.residueOne (ε : DGFunctor C (ofAlgebra κ)) (a : C.Obj) :
    (ε.residueModule.obj a).V :=
  (1 : κ)

theorem DGFunctor.residueOne_closed (ε : DGFunctor C (ofAlgebra κ)) (a : C.Obj) :
    (ε.residueModule.obj a).d (ε.residueOne a) = 0 := rfl

/-- A residue module has no cohomology in negative `δ`: it is an admissible test module for
a relative bound. -/
theorem DGFunctor.residueModule_cohGE (ε : DGFunctor C (ofAlgebra κ)) :
    ε.residueModule.CohGE 0 :=
  fun _ => GComplex.ofModule_cohGE κ

/-- The unit class of a residue module lies in `H_δ^0`. -/
theorem DGFunctor.residueOne_mem (ε : DGFunctor C (ofAlgebra κ)) (a : C.Obj) :
    (ε.residueModule.obj a).cls (ε.residueOne a) (ε.residueOne_closed a) ∈
      (ε.residueModule.obj a).Hδ 0 :=
  GComplex.Hdeg_le_Hδ _ (add_zero 0)
    (GComplex.cls_mem_Hdeg _ (ε.residueOne_closed a) (GComplex.mem_ofModule_deg_zero κ (1 : κ)))

/-- The unit class of a residue module is nonzero when `κ` is nontrivial. -/
theorem DGFunctor.residueOne_ne_zero (ε : DGFunctor C (ofAlgebra κ)) (a : C.Obj)
    (h1 : (1 : κ) ≠ 0) :
    (ε.residueModule.obj a).cls (ε.residueOne a) (ε.residueOne_closed a) ≠ 0 :=
  fun h => h1 ((GComplex.ofModule_cls_eq_zero_iff κ (1 : κ)).mp h)

/-- **The derived fibre at an augmentation contains `x`** (X l.6753–6757 with `N = κ`). If
the cofibre of `Hom(a, -) → L`, `f ↦ f • x`, tensored with the residue module of `ε` has no
cohomology in negative `δ`, then `1 ⊗ x` is a nonzero class of `κ ⊗^L_C L`. -/
theorem LeftModule.residue_pair_ne_zero (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (ε : DGFunctor C (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0)
    (hcof : (barTensor ε.residueModule
      (LeftModule.cone (L.ofElement a x hx hdeg))).CohGE 0) :
    barClass ε.residueModule L a (ε.residueOne a) x (ε.residueOne_closed a) hx hdeg ≠ 0 :=
  fun h => ε.residueOne_ne_zero a h1
    (L.pair_injective_of_cofiber_cohGE a x hx hdeg ε.residueModule hcof _
      (ε.residueOne_mem a) h)

/-- The same from a relative bound on the cofibre. In particular `x` is not a coboundary. -/
theorem LeftModule.residue_pair_ne_zero_of_bound (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (ε : DGFunctor C (ofAlgebra κ)) (h1 : (1 : κ) ≠ 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0) :
    barClass ε.residueModule L a (ε.residueOne a) x (ε.residueOne_closed a) hx hdeg ≠ 0 :=
  L.residue_pair_ne_zero a x hx hdeg ε h1 (hcof _ ε.residueModule_cohGE)

/-! ### Augmentations from characters of `H^{0,0}` -/

/-- **A character of the bidegree `(0, 0)` cohomology category**: linear functionals on the
cohomology of the Hom complexes, multiplicative on classes of bidegree `(0, 0)` and unital.
For a dg algebra this is a `k`-algebra map `H^{0,0} → κ`, for instance the residue field of
a point of `Spec H^{0,0}`. -/
structure HCharacter (C : DGCat k) (κ : Type) [Ring κ] [Algebra k κ] where
  /-- The functional on the cohomology of each Hom complex. -/
  χ : ∀ a b, (C.Hom a b).H →ₗ[k] κ
  map_id : ∀ a, χ a a ((C.Hom a a).cls (C.id a) (C.id_closed a)) = 1
  map_comp : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V) (hf : (C.Hom a b).d f = 0)
    (hg : (C.Hom b c).d g = 0), f ∈ (C.Hom a b).deg 0 0 → g ∈ (C.Hom b c).deg 0 0 →
    χ a c ((C.Hom a c).cls (C.compL a b c g f) (C.compL_closed a b c hg hf)) =
      χ b c ((C.Hom b c).cls g hg) * χ a b ((C.Hom a b).cls f hf)

namespace HCharacter

variable (X : HCharacter C κ) (hC : C.NonpositiveHomological)

/-- The value of a character on a chain: the character of the class of its component of
bidegree `(0, 0)`. -/
def val (a b : C.Obj) : (C.Hom a b).V →ₗ[k] κ :=
  X.χ a b ∘ₗ (C.Hom a b).topClass (fun q => hC a b 1 q one_pos)

include hC in
/-- Multiplicativity on homogeneous chains. A product of bidegree `(0, 0)` whose factors
are not of bidegree `(0, 0)` has a factor in `H^{0,q}`, `q < 0`, which is a coboundary. -/
theorem val_comp_of_mem (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) (a b c : C.Obj)
    {g : (C.Hom b c).V} {f : (C.Hom a b).V} {h₁ q₁ h₂ q₂ : ℤ}
    (hg : g ∈ (C.Hom b c).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂) :
    X.val hC a c (C.compL a b c g f) = X.val hC b c g * X.val hC a b f := by
  have top (a b : C.Obj) : ∀ q, (C.Hom a b).deg 1 q = ⊥ := fun q => hC a b 1 q one_pos
  by_cases hh₁ : 0 < h₁
  · rw [hC b c h₁ q₁ hh₁, Submodule.mem_bot] at hg
    rw [hg, map_zero, map_zero, LinearMap.zero_apply, map_zero, zero_mul]
  by_cases hh₂ : 0 < h₂
  · rw [hC a b h₂ q₂ hh₂, Submodule.mem_bot] at hf
    rw [hf, map_zero, map_zero, map_zero, mul_zero]
  have hgf := C.compL_mem a b c hg hf rfl rfl
  by_cases h0 : (h₁ = 0 ∧ q₁ = 0) ∧ (h₂ = 0 ∧ q₂ = 0)
  · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h0
    change X.χ a c ((C.Hom a c).topClass (top a c) _) =
      X.χ b c ((C.Hom b c).topClass (top b c) g) * X.χ a b ((C.Hom a b).topClass (top a b) f)
    rw [(C.Hom b c).topClass_of_mem (top b c) hg, (C.Hom a b).topClass_of_mem (top a b) hf,
      (C.Hom a c).topClass_of_mem (top a c) (by simpa using hgf)]
    exact X.map_comp a b c f g _ _ hf hg
  have hr : X.val hC b c g * X.val hC a b f = 0 := by
    by_cases hg0 : h₁ = 0 ∧ q₁ = 0
    · have hf0 : ¬(h₂ = 0 ∧ q₂ = 0) := fun h => h0 ⟨hg0, h⟩
      change _ * X.χ a b ((C.Hom a b).topClass (top a b) f) = 0
      rw [(C.Hom a b).topClass_of_mem_ne (top a b) hf0 hf, map_zero, mul_zero]
    · change X.χ b c ((C.Hom b c).topClass (top b c) g) * _ = 0
      rw [(C.Hom b c).topClass_of_mem_ne (top b c) hg0 hg, map_zero, zero_mul]
  rw [hr]
  change X.χ a c ((C.Hom a c).topClass (top a c) _) = 0
  by_cases hs : h₁ + h₂ = 0 ∧ q₁ + q₂ = 0
  · obtain ⟨hs₁, hs₂⟩ := hs
    obtain rfl : h₁ = 0 := by omega
    obtain rfl : h₂ = 0 := by omega
    have hgc := (C.Hom b c).closed_of_deg_zero (top b c) hg
    have hfc := (C.Hom a b).closed_of_deg_zero (top a b) hf
    rw [(C.Hom a c).topClass_of_mem (top a c) (by simpa [hs₂] using hgf)]
    have hz : (C.Hom a c).cls (C.compL a b c g f) (C.compL_closed a b c hgc hfc) = 0 := by
      rw [GComplex.cls_eq_zero_iff_exists]
      rcases lt_or_gt_of_ne (show q₁ ≠ 0 by omega) with hneg | hpos
      · have hcls := GComplex.cls_mem_Hdeg _ hgc hg
        rw [hq b c q₁ hneg, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hcls
        obtain ⟨w, hw⟩ := hcls
        refine ⟨C.compL a b c w f, ?_⟩
        rw [C.d_compL, hw, hfc, map_zero, add_zero]
      · have hcls := GComplex.cls_mem_Hdeg _ hfc hf
        rw [hq a b q₂ (by omega), Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hcls
        obtain ⟨w, hw⟩ := hcls
        refine ⟨C.compL a b c g w, ?_⟩
        rw [C.d_compL, hgc, hw, map_zero, LinearMap.zero_apply, zero_add,
          (C.Hom b c).sgn_deg 0 q₁ g hg]
        simp
    exact (congrArg (X.χ a c) hz).trans (map_zero _)
  · rw [(C.Hom a c).topClass_of_mem_ne (top a c) hs hgf, map_zero]

include hC in
/-- **Multiplicativity on all chains.** -/
theorem val_comp (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) (a b c : C.Obj)
    (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    X.val hC a c (C.compL a b c g f) = X.val hC b c g * X.val hC a b f := by
  let B₁ : (C.Hom b c).V →ₗ[k] (C.Hom a b).V →ₗ[k] κ :=
    (C.compL a b c).compr₂ (X.val hC a c)
  let B₂ : (C.Hom b c).V →ₗ[k] (C.Hom a b).V →ₗ[k] κ :=
    (LinearMap.mul k κ).compl₁₂ (X.val hC b c) (X.val hC a b)
  have hg : g ∈ LinearMap.ker (B₁ - B₂) := by
    refine (C.Hom b c).mem_of_deg_le _ (fun h₁ q₁ g hg => ?_) g
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun f => ?_
    have hf : f ∈ LinearMap.ker ((B₁ - B₂) g) := by
      refine (C.Hom a b).mem_of_deg_le _ (fun h₂ q₂ f hf => ?_) f
      rw [LinearMap.mem_ker]
      change X.val hC a c (C.compL a b c g f) - X.val hC b c g * X.val hC a b f = 0
      rw [X.val_comp_of_mem hC hq a b c hg hf, sub_self]
    exact hf
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hg) f
  change X.val hC a c (C.compL a b c g f) - X.val hC b c g * X.val hC a b f = 0 at h
  exact sub_eq_zero.mp h

/-- **The augmentation of a character** (X l.6877–6881). Over a dg category with no chains
in positive homological degree and with `H^{0,q} = 0` for `q < 0`, a character of `H^{0,0}`
is a dg functor to `κ`: a chain goes to the character of the class of its component of
bidegree `(0, 0)`. -/
def toFunctor (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) :
    DGFunctor C (ofAlgebra κ) where
  obj _ := ()
  map a b :=
    { f := X.val hC a b
      comm := LinearMap.ext fun x =>
        (congrArg (X.χ a b) ((C.Hom a b).topClass_d (fun q => hC a b 1 q one_pos) x)).trans
          (map_zero _)
      deg_le := fun h q x hx => by
        by_cases h0 : h = 0 ∧ q = 0
        · obtain ⟨rfl, rfl⟩ := h0
          exact GComplex.mem_ofModule_deg_zero (k := k) κ (X.val hC a b x)
        · change X.χ a b ((C.Hom a b).topClass (fun q => hC a b 1 q one_pos) x) ∈
            (GComplex.ofModule (k := k) κ).deg h q
          rw [(C.Hom a b).topClass_of_mem_ne _ h0 hx, map_zero]
          exact zero_mem _ }
  map_id a := by
    change X.χ a a ((C.Hom a a).topClass (fun q => hC a a 1 q one_pos) (C.id a)) = 1
    rw [(C.Hom a a).topClass_of_mem _ (C.id_deg a)]
    exact X.map_id a
  map_comp a b c f g := by
    change X.val hC a c (C.compL a b c g f) =
      LinearMap.mul' k κ (X.val hC b c g ⊗ₜ[k] X.val hC a b f)
    rw [LinearMap.mul'_apply]
    exact X.val_comp hC hq a b c g f

/-- On a closed chain of bidegree `(0, 0)` the augmentation is the character of its class. -/
theorem toFunctor_map (hq : ∀ a b q, q < 0 → (C.Hom a b).Hdeg 0 q = ⊥) (a b : C.Obj)
    {f : (C.Hom a b).V} (hf : (C.Hom a b).d f = 0) (hdeg : f ∈ (C.Hom a b).deg 0 0) :
    ((X.toFunctor hC hq).map a b).f f = X.χ a b ((C.Hom a b).cls f hf) := by
  change X.χ a b ((C.Hom a b).topClass (fun q => hC a b 1 q one_pos) f) = _
  rw [(C.Hom a b).topClass_of_mem _ hdeg]

end HCharacter

/-- The nonpositive model of a dg category whose Hom complexes have no cohomology in negative
`δ` has `H^{0,q} = 0` for `q < 0` ("`q ≥ 0` at `h = 0`"). -/
theorem nonpositiveModel_Hdeg_eq_bot {K : Type} [Field K] (D : DGCat K)
    (hD : ∀ a b, (D.Hom a b).CohGE 0) (a b : D.Obj) (q : ℤ) (hq : q < 0) :
    (D.nonpositiveModel.Hom a b).Hdeg 0 q = ⊥ :=
  eq_bot_iff.mpr ((GComplex.Hdeg_le_Hδ _ (zero_add q)).trans_eq
    ((D.Hom a b).upperTruncation_cohGE 0 0 (hD a b) q hq))

end ExoticS4.DGCat
