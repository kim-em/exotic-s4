/-
Cyclic Alexander–Whitney chain map, strict section identity, and Eilenberg–Zilber
deformation retract for strict dg bimodule Hochschild chains.
Route S K.9; F l.254–266, 562–576; X l.4115–4127.
-/
module

public import ExoticS4.Lib.Homological.KoszulComplex
public import ExoticS4.Lib.Strict.SimplicialGComplex

/-!
# Cyclic Alexander–Whitney and the Eilenberg–Zilber deformation retract

We realize the raw cyclic Hochschild complex `Trace.rawComplex P` via décalage as
the total complex of an unsuspended cyclic simplicial `GComplex` `cyclicSimplicial P`.
Under the canonical diagonal-product isomorphism
`diagProd (cyclicSimplicial P) (cyclicSimplicial Q) ≅ cyclicSimplicial (P.boxtimes Q)`,
the universal Eilenberg–Zilber shuffle coincides strictly with `Trace.rawShuffle P Q`.

Transporting the universal Alexander–Whitney chain map `SimplicialGComplex.awHom`
and contracting homotopy `SimplicialGComplex.ezHomotopy` along décalage and
descending modulo the scalar-identity normalization kernel (over any commutative ring
`k`, without choosing splittings) produces:
- `Trace.alexanderWhitney P Q : Hom (complex (P.boxtimes Q)) ((complex P).tensor (complex Q))`;
- the strict section identity `Trace.alexanderWhitney_comp_shuffle`;
- an explicit contracting homotopy `Trace.ezHomotopy P Q` of bidegree `(-1, 0)` with
  `d h + h d = id - shuffle ∘ alexanderWhitney`;
- `Trace.ezDeformationRetract P Q`, `Trace.alexanderWhitney_quasiIso`,
  `Trace.shuffle_quasiIso`, and `Trace.alexanderWhitney_insertZero`.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: `DeformationRetract` combinators -/

namespace ExoticS4.GComplex.DeformationRetract

open TensorProduct

variable {k : Type} [CommRing k]

/-- The inclusion of a deformation retract induces an isomorphism on cohomology. -/
theorem embed_quasiIso {A B : GComplex k} (r : DeformationRetract A B) : r.embed.QuasiIso := by
  have he (ξ : A.H) : r.embed.mapH (r.project.mapH ξ) = ξ := by
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    rw [r.project.mapH_cls, r.embed.mapH_cls]
    symm
    apply A.cls_eq_of_sub_eq_d hx _ (r.homotopy x)
    simpa only [hx, map_zero, add_zero] using r.contract x
  have hp (ξ : B.H) : r.project.mapH (r.embed.mapH ξ) = ξ := by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id B) r.project_include ξ).trans (Hom.mapH_id B ξ)
  exact ⟨Function.LeftInverse.injective hp, Function.RightInverse.surjective he⟩

/-- Composition of two deformation retracts. -/
def comp {A B C : GComplex k} (r₂ : DeformationRetract B C) (r₁ : DeformationRetract A B) :
    DeformationRetract A C where
  project := r₂.project.comp r₁.project
  embed := r₁.embed.comp r₂.embed
  homotopy := r₁.homotopy + r₁.embed.f ∘ₗ r₂.homotopy ∘ₗ r₁.project.f
  homotopy_deg hx := add_mem (r₁.homotopy_deg hx)
    (r₁.embed.deg_le _ _ (r₂.homotopy_deg (r₁.project.deg_le _ _ hx)))
  project_include x := by
    change r₂.project.f (r₁.project.f (r₁.embed.f (r₂.embed.f x))) = x
    rw [r₁.project_include, r₂.project_include]
  contract x := by
    change A.d (r₁.homotopy x + r₁.embed.f (r₂.homotopy (r₁.project.f x))) +
        (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (r₁.project.f (A.d x)))) =
      x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))
    rw [map_add, ← r₁.embed.comm_apply, r₁.project.comm_apply]
    have h1 := r₁.contract x
    have h2 := congrArg r₁.embed.f (r₂.contract (r₁.project.f x))
    rw [map_add, map_sub] at h2
    calc
      A.d (r₁.homotopy x) + r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
          (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x))))
        = (A.d (r₁.homotopy x) + r₁.homotopy (A.d x)) +
            (r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
              r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x)))) := by abel
      _ = (x - r₁.embed.f (r₁.project.f x)) +
            (r₁.embed.f (r₁.project.f x) -
              r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))) := by rw [h1, h2]
      _ = x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x))) := by abel

/-- A list of pairwise deformation retracts. -/
inductive RetractList : List (GComplex k) → List (GComplex k) → Type 1
  | nil : RetractList [] []
  | cons {A B : GComplex k} {As Bs : List (GComplex k)} :
      DeformationRetract A B → RetractList As Bs → RetractList (A :: As) (B :: Bs)

/-- Iterated tensor product of a list of deformation retracts (matching `foldr GComplex.tensor`). -/
def tensorList : ∀ {As Bs : List (GComplex k)}, RetractList As Bs →
    DeformationRetract (As.foldr GComplex.tensor (GComplex.unit k))
      (Bs.foldr GComplex.tensor (GComplex.unit k))
  | _, _, .nil => id (GComplex.unit k)
  | _, _, .cons r rs => r.tensor (tensorList rs)

end ExoticS4.GComplex.DeformationRetract

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum DGCat GComplex BarShuffle
open _root_.ExoticS4.Strict.Simplicial
open _root_.ExoticS4.Strict.Simplicial.SimplicialGComplex

variable {k : Type} [CommRing k]

private theorem zsmul_tmul' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (z : ℤ) (x : M) (y : N) :
    (z • x) ⊗ₜ[k] y = z • (x ⊗ₜ[k] y) := by
  rw [← Int.cast_smul_eq_zsmul k, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]

private theorem tmul_zsmul' {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (x : M) (z : ℤ) (y : N) :
    x ⊗ₜ[k] (z • y) = z • (x ⊗ₜ[k] y) := by
  rw [← Int.cast_smul_eq_zsmul k, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

/-! ### Direct shift-tensor comparison `A.shift ⊗ shiftN B n ≅ shiftN (A ⊗ B) (n + 1)` -/

/-- Direct chain isomorphism `A.shift ⊗ shiftN B n → shiftN (A ⊗ B) (n + 1)`. -/
def shiftTensor1Hom (A B : GComplex k) (n : ℕ) :
    GComplex.Hom ((A.shift).tensor (shiftN B n)) (shiftN (A.tensor B) (n + 1)) where
  f := TensorProduct.map (sgnPow A n) LinearMap.id
  comm := by
    refine GComplex.tensor_hom_ext A.shift (shiftN B n) fun hx qx hy qy x y hx_mem hy_mem => ?_
    let x' : A.V := x
    let y' : B.V := y
    change TensorProduct.map (sgnPow A n) LinearMap.id
        ((-A.d x') ⊗ₜ[k] y' + (-A.sgn x') ⊗ₜ[k] (((Int.negOnePow n : ℤ) : k) • B.d y')) =
      ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) •
        (A.d (sgnPow A n x') ⊗ₜ[k] y' + A.sgn (sgnPow A n x') ⊗ₜ[k] B.d y')
    have hpow : ((-(Int.negOnePow n : ℤ) : ℤ) : k) =
        ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) := by
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg]
    have h1 : sgnPow A n (-A.d x') =
        ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • A.d (sgnPow A n x') := by
      rw [map_neg, sgnPow_d, ← neg_smul, ← Int.cast_neg, hpow]
    have h2 : sgnPow A n (-A.sgn x') = -A.sgn (sgnPow A n x') := by
      rw [map_neg]; congr 1; dsimp [sgnPow]; split_ifs <;> rfl
    have h3 : (-A.sgn (sgnPow A n x')) ⊗ₜ[k] (((Int.negOnePow n : ℤ) : k) • B.d y') =
        ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • (A.sgn (sgnPow A n x') ⊗ₜ[k] B.d y') := by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_smul, ← neg_smul, ← Int.cast_neg, hpow]
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.id_apply, h1, h2, ← TensorProduct.smul_tmul', h3, smul_add]
  deg_le h q := GComplex.tensorDeg_le A.shift (shiftN B n) fun h₁ q₁ x y hx hy => by
    change (sgnPow A n x) ⊗ₜ[k] (y : B.V) ∈ (A.tensor B).deg (h + (n + 1 : ℕ)) q
    exact GComplex.tmul_mem_tensorDeg A B (sgnPow_mem A n hx) hy (by push_cast; ring) (by omega)

/-- Inverse direct chain isomorphism `shiftN (A ⊗ B) (n + 1) → A.shift ⊗ shiftN B n`. -/
def shiftTensor1HomInv (A B : GComplex k) (n : ℕ) :
    GComplex.Hom (shiftN (A.tensor B) (n + 1)) ((A.shift).tensor (shiftN B n)) where
  f := TensorProduct.map (sgnPow A n) LinearMap.id
  comm := by
    have hinv : ∀ z : A.V ⊗[k] B.V,
        TensorProduct.map (sgnPow A n) (LinearMap.id : B.V →ₗ[k] B.V)
          (TensorProduct.map (sgnPow A n) LinearMap.id z) = z := by
      intro z
      have h : TensorProduct.map (sgnPow A n) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
          TensorProduct.map (sgnPow A n) LinearMap.id = LinearMap.id := by
        rw [← TensorProduct.map_comp, sgnPow_comp_sgnPow, LinearMap.id_comp, TensorProduct.map_id]
      exact LinearMap.congr_fun h z
    refine LinearMap.ext fun z => ?_
    have hc := (shiftTensor1Hom A B n).comm_apply
      (TensorProduct.map (sgnPow A n) LinearMap.id z)
    change TensorProduct.map (sgnPow A n) LinearMap.id
        (((A.shift).tensor (shiftN B n)).d (TensorProduct.map (sgnPow A n) LinearMap.id z)) =
      (shiftN (A.tensor B) (n + 1)).d
        (TensorProduct.map (sgnPow A n) LinearMap.id
          (TensorProduct.map (sgnPow A n) LinearMap.id z)) at hc
    rw [hinv z] at hc
    have hc' := congrArg (TensorProduct.map (sgnPow A n) (LinearMap.id : B.V →ₗ[k] B.V)) hc
    exact hc'.symm.trans (hinv _)
  deg_le h q := GComplex.tensorDeg_le A B (h := h + (n + 1 : ℕ)) (q := q) fun h₁ q₁ x y hx hy => by
    change (sgnPow A n x) ⊗ₜ[k] y ∈ ((A.shift).tensor (shiftN B n)).deg h q
    have hx' : sgnPow A n x ∈ A.shift.deg (h₁ - 1) q₁ := by
      change sgnPow A n x ∈ A.deg (h₁ - 1 + 1) q₁
      rw [sub_add_cancel]; exact sgnPow_mem A n hx
    have hy' : y ∈ (shiftN B n).deg (h + (n + 1 : ℕ) - h₁ - n) (q - q₁) := by
      change y ∈ B.deg (h + (n + 1 : ℕ) - h₁ - n + n) (q - q₁)
      rwa [sub_add_cancel]
    exact GComplex.tmul_mem_tensorDeg A.shift (shiftN B n) hx' hy' (by push_cast; ring) (by omega)

theorem shiftTensor1Hom_tmul (A B : GComplex k) (n : ℕ) (x : A.V) (y : B.V) :
    (shiftTensor1Hom A B n).f (x ⊗ₜ[k] y) = (sgnPow A n x) ⊗ₜ[k] y :=
  TensorProduct.map_tmul (sgnPow A n) LinearMap.id x y

theorem shiftTensor1HomInv_tmul (A B : GComplex k) (n : ℕ) (x : A.V) (y : B.V) :
    (shiftTensor1HomInv A B n).f (x ⊗ₜ[k] y) = (sgnPow A n x) ⊗ₜ[k] y :=
  TensorProduct.map_tmul (sgnPow A n) LinearMap.id x y

/-! ### Section 2: Unsuspended cyclic simplicial complex `cyclicSimplicial P` -/

section UnsuspendedCyclic

variable {C : DGCat k}

theorem barGen_eq_sumIncl (W : C.Obj → GComplex k) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (W b).V) :
    barGen C W c b f t =
      GComplex.sumIncl (fun d => ((C.Hom d c).shift).tensor (W d)) b (f ⊗ₜ[k] t) := by
  classical
  exact lof_dec_irrel (N := fun d => (C.Hom d c).V ⊗[k] (W d).V) _ _ b (f ⊗ₜ[k] t)

/-- Unsuspended open bar tail `⨁_{b_1,...,b_n} C(b_1, c) ⊗ ... ⊗ L(b_n)`. -/
def unsuspBarT (L : C.LeftModule) : ℕ → C.Obj → GComplex k
  | 0, c => L.obj c
  | n + 1, c => GComplex.sum C.Obj fun b => (C.Hom b c).tensor (unsuspBarT L n b)

/-- Generator of a positive-length unsuspended open bar tail. -/
def unsuspGen (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) : (unsuspBarT L (n + 1) c).V :=
  GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b (f ⊗ₜ[k] t)

theorem unsuspGen_add_left (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f₁ f₂ : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    unsuspGen L n c b (f₁ + f₂) t = unsuspGen L n c b f₁ t + unsuspGen L n c b f₂ t := by
  dsimp only [unsuspGen]; rw [TensorProduct.add_tmul, map_add]

theorem unsuspGen_add_right (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t₁ t₂ : (unsuspBarT L n b).V) :
    unsuspGen L n c b f (t₁ + t₂) = unsuspGen L n c b f t₁ + unsuspGen L n c b f t₂ := by
  dsimp only [unsuspGen]; rw [TensorProduct.tmul_add, map_add]

theorem unsuspGen_zsmul_left (L : C.LeftModule) (n : ℕ) (c b : C.Obj) (z : ℤ)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    unsuspGen L n c b (z • f) t = z • unsuspGen L n c b f t := by
  dsimp only [unsuspGen]
  exact (congrArg (GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b)
    (zsmul_tmul' z f t)).trans (map_zsmul _ z _)

theorem unsuspGen_zsmul_right (L : C.LeftModule) (n : ℕ) (c b : C.Obj) (z : ℤ)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    unsuspGen L n c b f (z • t) = z • unsuspGen L n c b f t := by
  dsimp only [unsuspGen]
  exact (congrArg (GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b)
    (tmul_zsmul' f z t)).trans (map_zsmul _ z _)

theorem unsuspGen_mem (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    {f : (C.Hom b c).V} {t : (unsuspBarT L n b).V} {hf qf ht qt h q : ℤ}
    (hf_mem : f ∈ (C.Hom b c).deg hf qf) (ht_mem : t ∈ (unsuspBarT L n b).deg ht qt)
    (hh : hf + ht = h) (hq : qf + qt = q) :
    unsuspGen L n c b f t ∈ (unsuspBarT L (n + 1) c).deg h q :=
  GComplex.sumIncl_mem (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
    (GComplex.tmul_mem_tensorDeg _ _ hf_mem ht_mem hh hq)

theorem unsuspBarT_ext {L : C.LeftModule} {n : ℕ} {c : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {φ ψ : (unsuspBarT L (n + 1) c).V →ₗ[k] W}
    (h : ∀ b f t, φ (unsuspGen L n c b f t) = ψ (unsuspGen L n c b f t)) : φ = ψ := by
  refine GComplex.sum_ext (A := fun b => (C.Hom b c).tensor (unsuspBarT L n b)) fun b z => ?_
  let f' : (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V →ₗ[k] W :=
    φ ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
  let g' : (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V →ₗ[k] W :=
    ψ ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
  have heq : f' = g' := TensorProduct.ext' (h b)
  exact LinearMap.congr_fun heq z

theorem unsuspBarT_hom_ext {L : C.LeftModule} {n : ℕ} {c : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {φ ψ : (unsuspBarT L (n + 1) c).V →ₗ[k] W}
    (h : ∀ b hf qf ht qt f t, f ∈ (C.Hom b c).deg hf qf →
      t ∈ (unsuspBarT L n b).deg ht qt →
      φ (unsuspGen L n c b f t) = ψ (unsuspGen L n c b f t)) : φ = ψ := by
  refine GComplex.sum_ext (A := fun b => (C.Hom b c).tensor (unsuspBarT L n b)) fun b z => ?_
  let f' : (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V →ₗ[k] W :=
    φ ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
  let g' : (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V →ₗ[k] W :=
    ψ ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
  have heq : f' = g' := GComplex.tensor_hom_ext (C.Hom b c) (unsuspBarT L n b) (h b)
  exact LinearMap.congr_fun heq z

/-- Unsuspended cyclic layer of bar length `n`. -/
abbrev unsuspLayer (P : Bimodule C C) (n : ℕ) : GComplex k :=
  GComplex.sum C.Obj fun a => unsuspBarT (P.left a) n a

/-- Right coefficient action lifted to an unsuspended open bar tail (pure degree-0 chain map). -/
def unsuspRightTailHom (P : Bimodule C C) (a b : C.Obj) :
    (n : ℕ) → (c : C.Obj) →
      GComplex.Hom ((unsuspBarT (P.left b) n c).tensor (C.Hom a b))
        (unsuspBarT (P.left a) n c)
  | 0, c => (P.right c).act a b
  | n + 1, c =>
    (GComplex.sumLiftHom fun d =>
      (GComplex.sumInclHom (fun d' => (C.Hom d' c).tensor (unsuspBarT (P.left a) n d')) d).comp
        (((GComplex.Hom.id (C.Hom d c)).tensorMap (unsuspRightTailHom P a b n d)).comp
          (GComplex.tensorAssoc (C.Hom d c) (unsuspBarT (P.left b) n d) (C.Hom a b)))).comp
      (GComplex.tensorSumLeftHom
        (fun d => (C.Hom d c).tensor (unsuspBarT (P.left b) n d)) (C.Hom a b))

theorem unsuspRightTailHom_zero (P : Bimodule C C) (a b c : C.Obj)
    (x : (P.obj b c).V) (g : (C.Hom a b).V) :
    (unsuspRightTailHom P a b 0 c).f (x ⊗ₜ[k] g) = ((P.right c).act a b).f (x ⊗ₜ[k] g) := rfl

theorem unsuspRightTailHom_succ (P : Bimodule C C) (a b : C.Obj) (n : ℕ) (c d : C.Obj)
    (f : (C.Hom d c).V) (t : (unsuspBarT (P.left b) n d).V) (g : (C.Hom a b).V) :
    (unsuspRightTailHom P a b (n + 1) c).f (unsuspGen (P.left b) n c d f t ⊗ₜ[k] g) =
      unsuspGen (P.left a) n c d f ((unsuspRightTailHom P a b n d).f (t ⊗ₜ[k] g)) := by
  let U e := (C.Hom e c).tensor (unsuspBarT (P.left b) n e)
  let V e := (C.Hom e c).tensor (unsuspBarT (P.left a) n e)
  let F e := (GComplex.sumInclHom V e).comp
    (((GComplex.Hom.id (C.Hom e c)).tensorMap (unsuspRightTailHom P a b n e)).comp
      (GComplex.tensorAssoc (C.Hom e c) (unsuspBarT (P.left b) n e) (C.Hom a b)))
  change (GComplex.sumLiftHom F).f
      (GComplex.tensorSumLeft U (C.Hom a b) (GComplex.sumIncl U d (f ⊗ₜ[k] t) ⊗ₜ[k] g)) = _
  rw [GComplex.tensorSumLeft_incl_tmul, GComplex.sumLiftHom_incl]
  change GComplex.sumIncl V d
      (TensorProduct.map LinearMap.id (unsuspRightTailHom P a b n d).f
        (f ⊗ₜ[k] (t ⊗ₜ[k] g))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem unsuspRightTailHom_id (P : Bimodule C C) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (t : (unsuspBarT (P.left a) n c).V),
      (unsuspRightTailHom P a a n c).f (t ⊗ₜ[k] C.id a) = t
  | 0, c, x => (P.right c).act_id a x
  | n + 1, c, t => by
    let φ := (unsuspRightTailHom P a a (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip (C.id a)
    suffices h : φ = LinearMap.id from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f u => ?_
    change (unsuspRightTailHom P a a (n + 1) c).f
      (unsuspGen (P.left a) n c d f u ⊗ₜ[k] C.id a) = unsuspGen (P.left a) n c d f u
    rw [unsuspRightTailHom_succ, unsuspRightTailHom_id P a n d u]

theorem unsuspRightTailHom_act_act (P : Bimodule C C) (a b e : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (t : (unsuspBarT (P.left e) n c).V)
      (g : (C.Hom b e).V) (f : (C.Hom a b).V),
      (unsuspRightTailHom P a b n c).f ((unsuspRightTailHom P b e n c).f (t ⊗ₜ[k] g) ⊗ₜ[k] f) =
        (unsuspRightTailHom P a e n c).f (t ⊗ₜ[k] (C.comp a b e).f (g ⊗ₜ[k] f))
  | 0, c, x, g, f => (P.right c).act_act a b e f g x
  | n + 1, c, t, g, f => by
    let lhs := (unsuspRightTailHom P a b (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip f ∘ₗ
      (unsuspRightTailHom P b e (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip g
    let rhs := (unsuspRightTailHom P a e (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip ((C.comp a b e).f (g ⊗ₜ[k] f))
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d u t' => ?_
    change (unsuspRightTailHom P a b (n + 1) c).f
        ((unsuspRightTailHom P b e (n + 1) c).f
          (unsuspGen (P.left e) n c d u t' ⊗ₜ[k] g) ⊗ₜ[k] f) =
      (unsuspRightTailHom P a e (n + 1) c).f
        (unsuspGen (P.left e) n c d u t' ⊗ₜ[k] (C.comp a b e).f (g ⊗ₜ[k] f))
    rw [unsuspRightTailHom_succ, unsuspRightTailHom_succ, unsuspRightTailHom_succ,
      unsuspRightTailHom_act_act P a b e n d t' g f]

/-- Noncyclic simplicial faces `∂_{idx+1} : unsuspBarT L (n+1) c → unsuspBarT L n c`. -/
def barFaceUnsusp (L : C.LeftModule) :
    (n : ℕ) → Fin (n + 1) → (c : C.Obj) →
      GComplex.Hom (unsuspBarT L (n + 1) c) (unsuspBarT L n c)
  | 0, _, c => GComplex.sumLiftHom fun b => L.act b c
  | n + 1, ⟨0, _⟩, c =>
    GComplex.sumLiftHom fun b =>
      (GComplex.sumLiftHom fun b' =>
        (GComplex.sumInclHom (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b').comp
          (((C.comp b' b c).tensorMap (GComplex.Hom.id (unsuspBarT L n b'))).comp
            (GComplex.tensorAssocInv (C.Hom b c) (C.Hom b' b) (unsuspBarT L n b')))).comp
        (GComplex.tensorSumRightHom (C.Hom b c)
          (fun b' => (C.Hom b' b).tensor (unsuspBarT L n b')))
  | n + 1, ⟨m + 1, hm⟩, c =>
    GComplex.sumLiftHom fun b =>
      (GComplex.sumInclHom (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b).comp
        ((GComplex.Hom.id (C.Hom b c)).tensorMap
          (barFaceUnsusp L n ⟨m, by omega⟩ b))

theorem barFaceUnsusp_zero (L : C.LeftModule) (c b : C.Obj)
    (f : (C.Hom b c).V) (x : (L.obj b).V) :
    (barFaceUnsusp L 0 0 c).f (unsuspGen L 0 c b f x) = (L.act b c).f (f ⊗ₜ[k] x) := by
  change (GComplex.sumLiftHom fun d => L.act d c).f
    (GComplex.sumIncl (fun d => (C.Hom d c).tensor (L.obj d)) b (f ⊗ₜ[k] x)) = _
  exact GComplex.sumLiftHom_incl (fun d => L.act d c) b (f ⊗ₜ[k] x)

theorem barFaceUnsusp_succ_zero (L : C.LeftModule) (n : ℕ) (c b b' : C.Obj)
    (f : (C.Hom b c).V) (g : (C.Hom b' b).V) (t : (unsuspBarT L n b').V) :
    (barFaceUnsusp L (n + 1) 0 c).f (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g t)) =
      unsuspGen L n c b' ((C.comp b' b c).f (f ⊗ₜ[k] g)) t := by
  let part (d : C.Obj) :
      GComplex.Hom ((C.Hom d c).tensor (unsuspBarT L (n + 1) d)) (unsuspBarT L (n + 1) c) :=
    (GComplex.sumLiftHom fun d' =>
      (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d').comp
        (((C.comp d' d c).tensorMap (GComplex.Hom.id (unsuspBarT L n d'))).comp
          (GComplex.tensorAssocInv (C.Hom d c) (C.Hom d' d) (unsuspBarT L n d')))).comp
      (GComplex.tensorSumRightHom (C.Hom d c)
        (fun d' => (C.Hom d' d).tensor (unsuspBarT L n d')))
  have h1 : (barFaceUnsusp L (n + 1) 0 c).f
      (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g t)) =
      (part b).f (f ⊗ₜ[k] unsuspGen L n b b' g t) :=
    GComplex.sumLiftHom_incl part b (f ⊗ₜ[k] unsuspGen L n b b' g t)
  rw [h1]
  dsimp only [part]
  change (GComplex.sumLiftHom fun d' =>
      (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d').comp
        (((C.comp d' b c).tensorMap (GComplex.Hom.id (unsuspBarT L n d'))).comp
          (GComplex.tensorAssocInv (C.Hom b c) (C.Hom d' b) (unsuspBarT L n d')))).f
    (GComplex.tensorSumRight (C.Hom b c) (fun d' => (C.Hom d' b).tensor (unsuspBarT L n d'))
      (f ⊗ₜ[k] GComplex.sumIncl (fun d' => (C.Hom d' b).tensor (unsuspBarT L n d')) b'
        (g ⊗ₜ[k] t))) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]
  change GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) b'
    (TensorProduct.map (C.comp b' b c).f LinearMap.id ((f ⊗ₜ[k] g) ⊗ₜ[k] t)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem barFaceUnsusp_succ_succ (L : C.LeftModule) (n : ℕ) (idx : Fin (n + 1)) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L (n + 1) b).V) :
    (barFaceUnsusp L (n + 1) idx.succ c).f (unsuspGen L (n + 1) c b f t) =
      unsuspGen L n c b f ((barFaceUnsusp L n idx b).f t) := by
  let part d :=
    (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d).comp
      ((GComplex.Hom.id (C.Hom d c)).tensorMap (barFaceUnsusp L n idx d))
  have h1 : (barFaceUnsusp L (n + 1) idx.succ c).f (unsuspGen L (n + 1) c b f t) =
      (part b).f (f ⊗ₜ[k] t) :=
    GComplex.sumLiftHom_incl part b (f ⊗ₜ[k] t)
  rw [h1]
  change GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) b
    (TensorProduct.map LinearMap.id (barFaceUnsusp L n idx b).f (f ⊗ₜ[k] t)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

/-- Prepend `C.id c` as a degree-0 chain map `A → C.Hom c c ⊗ A`. -/
def prependIdHom (C : DGCat k) (c : C.Obj) (A : GComplex k) :
    GComplex.Hom A ((C.Hom c c).tensor A) where
  f := TensorProduct.mk k (C.Hom c c).V A.V (C.id c)
  comm := LinearMap.ext fun x => by
    change C.id c ⊗ₜ[k] A.d x =
      (TensorProduct.map (C.Hom c c).d LinearMap.id +
        TensorProduct.map (C.Hom c c).sgn A.d :
          (C.Hom c c).V ⊗[k] A.V →ₗ[k] (C.Hom c c).V ⊗[k] A.V) (C.id c ⊗ₜ[k] x)
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, C.id_closed, C.sgn_id, TensorProduct.zero_tmul, zero_add]
  deg_le h q x hx :=
    GComplex.tmul_mem_tensorDeg (C.Hom c c) A (C.id_deg c) hx (zero_add h) (zero_add q)

/-- Simplicial degeneracies `s_j : unsuspBarT L n c → unsuspBarT L (n+1) c` inserting `C.id`. -/
def barDegenUnsusp (L : C.LeftModule) :
    (n : ℕ) → Fin (n + 1) → (c : C.Obj) →
      GComplex.Hom (unsuspBarT L n c) (unsuspBarT L (n + 1) c)
  | n, ⟨0, _⟩, c =>
    (GComplex.sumInclHom (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) c).comp
      (prependIdHom C c (unsuspBarT L n c))
  | n + 1, ⟨j + 1, hj⟩, c =>
    GComplex.sumLiftHom fun b =>
      (GComplex.sumInclHom (fun d => (C.Hom d c).tensor (unsuspBarT L (n + 1) d)) b).comp
        ((GComplex.Hom.id (C.Hom b c)).tensorMap
          (barDegenUnsusp L n ⟨j, by omega⟩ b))

theorem barDegenUnsusp_zero (L : C.LeftModule) (n : ℕ) (c : C.Obj)
    (t : (unsuspBarT L n c).V) :
    (barDegenUnsusp L n 0 c).f t = unsuspGen L n c c (C.id c) t := by
  cases n <;> rfl

theorem barDegenUnsusp_succ (L : C.LeftModule) (n : ℕ) (j : Fin (n + 1)) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    (barDegenUnsusp L (n + 1) j.succ c).f (unsuspGen L n c b f t) =
      unsuspGen L (n + 1) c b f ((barDegenUnsusp L n j b).f t) := by
  let part d :=
    (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L (n + 1) e)) d).comp
      ((GComplex.Hom.id (C.Hom d c)).tensorMap (barDegenUnsusp L n j d))
  have h1 : (barDegenUnsusp L (n + 1) j.succ c).f (unsuspGen L n c b f t) =
      (part b).f (f ⊗ₜ[k] t) :=
    GComplex.sumLiftHom_incl part b (f ⊗ₜ[k] t)
  rw [h1]
  change GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L (n + 1) e)) b
    (TensorProduct.map LinearMap.id (barDegenUnsusp L n j b).f (f ⊗ₜ[k] t)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

/-- `unsuspRightTailHom` commutes with `barFaceUnsusp`. -/
theorem barFaceUnsusp_rightTail (P : Bimodule C C) (a b : C.Obj) :
    ∀ (n : ℕ) (idx : Fin (n + 1)) (c : C.Obj)
      (t : (unsuspBarT (P.left b) (n + 1) c).V) (g : (C.Hom a b).V),
      (barFaceUnsusp (P.left a) n idx c).f ((unsuspRightTailHom P a b (n + 1) c).f (t ⊗ₜ[k] g)) =
        (unsuspRightTailHom P a b n c).f ((barFaceUnsusp (P.left b) n idx c).f t ⊗ₜ[k] g)
  | 0, ⟨0, _⟩, c, t, g => by
    let lhs := (barFaceUnsusp (P.left a) 0 0 c).f ∘ₗ
      (unsuspRightTailHom P a b 1 c).f ∘ₗ (TensorProduct.mk k _ _).flip g
    let rhs := (unsuspRightTailHom P a b 0 c).f ∘ₗ
      (TensorProduct.mk k _ _).flip g ∘ₗ (barFaceUnsusp (P.left b) 0 0 c).f
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f x => ?_
    change (barFaceUnsusp (P.left a) 0 0 c).f
        ((unsuspRightTailHom P a b 1 c).f (unsuspGen (P.left b) 0 c d f x ⊗ₜ[k] g)) =
      (unsuspRightTailHom P a b 0 c).f
        ((barFaceUnsusp (P.left b) 0 0 c).f (unsuspGen (P.left b) 0 c d f x) ⊗ₜ[k] g)
    rw [unsuspRightTailHom_succ, barFaceUnsusp_zero, barFaceUnsusp_zero,
      unsuspRightTailHom_zero, unsuspRightTailHom_zero]
    exact P.commute a b d c f x g
  | n + 1, ⟨0, _⟩, c, t, g => by
    let lhs := (barFaceUnsusp (P.left a) (n + 1) 0 c).f ∘ₗ
      (unsuspRightTailHom P a b (n + 2) c).f ∘ₗ (TensorProduct.mk k _ _).flip g
    let rhs := (unsuspRightTailHom P a b (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip g ∘ₗ (barFaceUnsusp (P.left b) (n + 1) 0 c).f
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f t' => ?_
    let lhs' := lhs ∘ₗ (GComplex.sumIncl _ d ∘ₗ TensorProduct.mk k _ _ f)
    let rhs' := rhs ∘ₗ (GComplex.sumIncl _ d ∘ₗ TensorProduct.mk k _ _ f)
    suffices h' : lhs' = rhs' from LinearMap.congr_fun h' t'
    refine unsuspBarT_ext fun d' f' t'' => ?_
    change (barFaceUnsusp (P.left a) (n + 1) 0 c).f
        ((unsuspRightTailHom P a b (n + 2) c).f
          (unsuspGen (P.left b) (n + 1) c d f (unsuspGen (P.left b) n d d' f' t'') ⊗ₜ[k] g)) =
      (unsuspRightTailHom P a b (n + 1) c).f
        ((barFaceUnsusp (P.left b) (n + 1) 0 c).f
          (unsuspGen (P.left b) (n + 1) c d f (unsuspGen (P.left b) n d d' f' t'')) ⊗ₜ[k] g)
    rw [unsuspRightTailHom_succ, unsuspRightTailHom_succ, barFaceUnsusp_succ_zero,
      barFaceUnsusp_succ_zero, unsuspRightTailHom_succ]
  | n + 1, ⟨m + 1, hm⟩, c, t, g => by
    let m' : Fin (n + 1) := ⟨m, by omega⟩
    let lhs := (barFaceUnsusp (P.left a) (n + 1) m'.succ c).f ∘ₗ
      (unsuspRightTailHom P a b (n + 2) c).f ∘ₗ (TensorProduct.mk k _ _).flip g
    let rhs := (unsuspRightTailHom P a b (n + 1) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip g ∘ₗ (barFaceUnsusp (P.left b) (n + 1) m'.succ c).f
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f t' => ?_
    change (barFaceUnsusp (P.left a) (n + 1) m'.succ c).f
        ((unsuspRightTailHom P a b (n + 2) c).f
          (unsuspGen (P.left b) (n + 1) c d f t' ⊗ₜ[k] g)) =
      (unsuspRightTailHom P a b (n + 1) c).f
        ((barFaceUnsusp (P.left b) (n + 1) m'.succ c).f
          (unsuspGen (P.left b) (n + 1) c d f t') ⊗ₜ[k] g)
    rw [unsuspRightTailHom_succ, barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ,
      unsuspRightTailHom_succ, barFaceUnsusp_rightTail P a b n m' d t' g]

/-- `unsuspRightTailHom` commutes with `barDegenUnsusp`. -/
theorem barDegenUnsusp_rightTail (P : Bimodule C C) (a b : C.Obj) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (c : C.Obj)
      (t : (unsuspBarT (P.left b) n c).V) (g : (C.Hom a b).V),
      (barDegenUnsusp (P.left a) n j c).f ((unsuspRightTailHom P a b n c).f (t ⊗ₜ[k] g)) =
        (unsuspRightTailHom P a b (n + 1) c).f ((barDegenUnsusp (P.left b) n j c).f t ⊗ₜ[k] g)
  | n, ⟨0, _⟩, c, t, g => by
    rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, barDegenUnsusp_zero, barDegenUnsusp_zero,
      unsuspRightTailHom_succ]
  | n + 1, ⟨j + 1, hj⟩, c, t, g => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    let lhs := (barDegenUnsusp (P.left a) (n + 1) j'.succ c).f ∘ₗ
      (unsuspRightTailHom P a b (n + 1) c).f ∘ₗ (TensorProduct.mk k _ _).flip g
    let rhs := (unsuspRightTailHom P a b (n + 2) c).f ∘ₗ
      (TensorProduct.mk k _ _).flip g ∘ₗ (barDegenUnsusp (P.left b) (n + 1) j'.succ c).f
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f t' => ?_
    change (barDegenUnsusp (P.left a) (n + 1) j'.succ c).f
        ((unsuspRightTailHom P a b (n + 1) c).f
          (unsuspGen (P.left b) n c d f t' ⊗ₜ[k] g)) =
      (unsuspRightTailHom P a b (n + 2) c).f
        ((barDegenUnsusp (P.left b) (n + 1) j'.succ c).f
          (unsuspGen (P.left b) n c d f t') ⊗ₜ[k] g)
    rw [unsuspRightTailHom_succ, barDegenUnsusp_succ, barDegenUnsusp_succ,
      unsuspRightTailHom_succ, barDegenUnsusp_rightTail P a b n j' d t' g]

/-! ### Simplicial identities for `barFaceUnsusp` and `barDegenUnsusp` -/

theorem barFaceUnsusp_face (L : C.LeftModule) :
    ∀ {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≤ j) (c : C.Obj),
      (barFaceUnsusp L n i c).comp (barFaceUnsusp L (n + 1) j.succ c) =
        (barFaceUnsusp L n j c).comp (barFaceUnsusp L (n + 1) i.castSucc c)
  | 0, ⟨0, _⟩, ⟨0, _⟩, _, c => by
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    let lhs := (barFaceUnsusp L 0 0 c).f ∘ₗ (barFaceUnsusp L 1 1 c).f ∘ₗ
      (GComplex.sumIncl _ b ∘ₗ TensorProduct.mk k _ _ f)
    let rhs := (barFaceUnsusp L 0 0 c).f ∘ₗ (barFaceUnsusp L 1 0 c).f ∘ₗ
      (GComplex.sumIncl _ b ∘ₗ TensorProduct.mk k _ _ f)
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun b' g x => ?_
    change (barFaceUnsusp L 0 0 c).f
        ((barFaceUnsusp L 1 (0 : Fin 1).succ c).f
          (unsuspGen L 1 c b f (unsuspGen L 0 b b' g x))) =
      (barFaceUnsusp L 0 0 c).f
        ((barFaceUnsusp L 1 0 c).f (unsuspGen L 1 c b f (unsuspGen L 0 b b' g x)))
    rw [barFaceUnsusp_succ_succ, barFaceUnsusp_zero, barFaceUnsusp_zero,
      barFaceUnsusp_succ_zero, barFaceUnsusp_zero]
    exact L.act_act b' b c g f x
  | n + 1, ⟨0, _⟩, ⟨0, _⟩, _, c => by
    refine GComplex.Hom.ext (unsuspBarT_ext fun b₁ f₁ t₁ => ?_)
    let lhs₁ := (barFaceUnsusp L (n + 1) 0 c).f ∘ₗ
      (barFaceUnsusp L (n + 2) (0 : Fin (n + 2)).succ c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    let rhs₁ := (barFaceUnsusp L (n + 1) 0 c).f ∘ₗ
      (barFaceUnsusp L (n + 2) 0 c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    suffices h₁ : lhs₁ = rhs₁ from LinearMap.congr_fun h₁ t₁
    refine unsuspBarT_ext fun b₂ f₂ t₂ => ?_
    let lhs₂ := lhs₁ ∘ₗ (GComplex.sumIncl _ b₂ ∘ₗ TensorProduct.mk k _ _ f₂)
    let rhs₂ := rhs₁ ∘ₗ (GComplex.sumIncl _ b₂ ∘ₗ TensorProduct.mk k _ _ f₂)
    suffices h₂ : lhs₂ = rhs₂ from LinearMap.congr_fun h₂ t₂
    refine unsuspBarT_ext fun b₃ f₃ t₃ => ?_
    change (barFaceUnsusp L (n + 1) 0 c).f
        ((barFaceUnsusp L (n + 2) (0 : Fin (n + 2)).succ c).f
          (unsuspGen L (n + 2) c b₁ f₁
            (unsuspGen L (n + 1) b₁ b₂ f₂ (unsuspGen L n b₂ b₃ f₃ t₃)))) =
      (barFaceUnsusp L (n + 1) 0 c).f
        ((barFaceUnsusp L (n + 2) 0 c).f
          (unsuspGen L (n + 2) c b₁ f₁
            (unsuspGen L (n + 1) b₁ b₂ f₂ (unsuspGen L n b₂ b₃ f₃ t₃))))
    rw [barFaceUnsusp_succ_succ, barFaceUnsusp_succ_zero, barFaceUnsusp_succ_zero,
      barFaceUnsusp_succ_zero, barFaceUnsusp_succ_zero, C.assoc b₃ b₂ b₁ c f₃ f₂ f₁]
  | n + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _, c => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    refine GComplex.Hom.ext (unsuspBarT_ext fun b₁ f₁ t₁ => ?_)
    let lhs := (barFaceUnsusp L (n + 1) 0 c).f ∘ₗ
      (barFaceUnsusp L (n + 2) j'.succ.succ c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    let rhs := (barFaceUnsusp L (n + 1) j'.succ c).f ∘ₗ
      (barFaceUnsusp L (n + 2) 0 c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    suffices h : lhs = rhs from LinearMap.congr_fun h t₁
    refine unsuspBarT_ext fun b₂ f₂ t₂ => ?_
    change (barFaceUnsusp L (n + 1) 0 c).f
        ((barFaceUnsusp L (n + 2) j'.succ.succ c).f
          (unsuspGen L (n + 2) c b₁ f₁ (unsuspGen L (n + 1) b₁ b₂ f₂ t₂))) =
      (barFaceUnsusp L (n + 1) j'.succ c).f
        ((barFaceUnsusp L (n + 2) 0 c).f
          (unsuspGen L (n + 2) c b₁ f₁ (unsuspGen L (n + 1) b₁ b₂ f₂ t₂)))
    rw [barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ, barFaceUnsusp_succ_zero,
      barFaceUnsusp_succ_zero, barFaceUnsusp_succ_succ]
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, c => by
    let i' : Fin (n + 1) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    have hij' : i' ≤ j' := Fin.le_iff_val_le_val.2 (by
      have h := Fin.le_iff_val_le_val.1 hij; dsimp [i', j'] at *; omega)
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 1) i'.succ c).f
        ((barFaceUnsusp L (n + 2) j'.succ.succ c).f (unsuspGen L (n + 2) c b f t)) =
      (barFaceUnsusp L (n + 1) j'.succ c).f
        ((barFaceUnsusp L (n + 2) i'.castSucc.succ c).f (unsuspGen L (n + 2) c b f t))
    rw [barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ,
      barFaceUnsusp_succ_succ]
    have hrec := barFaceUnsusp_face L hij' b
    exact congrArg (unsuspGen L n c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

theorem barFaceUnsusp_degen_self (L : C.LeftModule) :
    ∀ {n : ℕ} (j : Fin (n + 1)) (c : C.Obj),
      (barFaceUnsusp L n j c).comp (barDegenUnsusp L n j c) =
        GComplex.Hom.id (unsuspBarT L n c)
  | 0, ⟨0, _⟩, c => by
    refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
    change (barFaceUnsusp L 0 0 c).f ((barDegenUnsusp L 0 0 c).f x) = x
    rw [barDegenUnsusp_zero, barFaceUnsusp_zero, L.id_act]
  | n + 1, ⟨0, _⟩, c => by
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 1) 0 c).f
        ((barDegenUnsusp L (n + 1) 0 c).f (unsuspGen L n c b f t)) =
      unsuspGen L n c b f t
    rw [barDegenUnsusp_zero, barFaceUnsusp_succ_zero, C.id_comp]
  | n + 1, ⟨j + 1, hj⟩, c => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 1) j'.succ c).f
        ((barDegenUnsusp L (n + 1) j'.succ c).f (unsuspGen L n c b f t)) =
      unsuspGen L n c b f t
    rw [barDegenUnsusp_succ, barFaceUnsusp_succ_succ]
    have hrec := barFaceUnsusp_degen_self L j' b
    exact congrArg (unsuspGen L n c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

theorem barFaceUnsusp_degen_pred (L : C.LeftModule) :
    ∀ {n : ℕ} (j : Fin n) (c : C.Obj),
      (barFaceUnsusp L n j.castSucc c).comp (barDegenUnsusp L n j.succ c) =
        GComplex.Hom.id (unsuspBarT L n c)
  | n + 1, ⟨0, _⟩, c => by
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 1) 0 c).f
        ((barDegenUnsusp L (n + 1) (0 : Fin (n + 1)).succ c).f (unsuspGen L n c b f t)) =
      unsuspGen L n c b f t
    rw [barDegenUnsusp_succ, barDegenUnsusp_zero, barFaceUnsusp_succ_zero, C.comp_id]
  | n + 1, ⟨j + 1, hj⟩, c => by
    let j' : Fin n := ⟨j, by omega⟩
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 1) j'.castSucc.succ c).f
        ((barDegenUnsusp L (n + 1) j'.succ.succ c).f (unsuspGen L n c b f t)) =
      unsuspGen L n c b f t
    rw [barDegenUnsusp_succ, barFaceUnsusp_succ_succ]
    have hrec := barFaceUnsusp_degen_pred L j' b
    exact congrArg (unsuspGen L n c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

theorem barFaceUnsusp_degen_le (L : C.LeftModule) :
    ∀ {n : ℕ} {i : Fin (n + 1)} {j : Fin (n + 1)} (_hij : i < j) (c : C.Obj),
      (barFaceUnsusp L (n + 1) i.castSucc c).comp (barDegenUnsusp L (n + 1) j.succ c) =
        (barDegenUnsusp L n j c).comp (barFaceUnsusp L n i c)
  | 0, ⟨0, _⟩, ⟨0, _⟩, hij, _ => absurd hij (lt_irrefl _)
  | n + 1, ⟨0, _⟩, ⟨0, _⟩, hij, _ => absurd hij (lt_irrefl _)
  | n + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, _, c => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    refine GComplex.Hom.ext (unsuspBarT_ext fun b₁ f₁ t₁ => ?_)
    let lhs := (barFaceUnsusp L (n + 2) 0 c).f ∘ₗ
      (barDegenUnsusp L (n + 2) j'.succ.succ c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    let rhs := (barDegenUnsusp L (n + 1) j'.succ c).f ∘ₗ
      (barFaceUnsusp L (n + 1) 0 c).f ∘ₗ
      (GComplex.sumIncl _ b₁ ∘ₗ TensorProduct.mk k _ _ f₁)
    suffices h : lhs = rhs from LinearMap.congr_fun h t₁
    refine unsuspBarT_ext fun b₂ f₂ t₂ => ?_
    change (barFaceUnsusp L (n + 2) 0 c).f
        ((barDegenUnsusp L (n + 2) j'.succ.succ c).f
          (unsuspGen L (n + 1) c b₁ f₁ (unsuspGen L n b₁ b₂ f₂ t₂))) =
      (barDegenUnsusp L (n + 1) j'.succ c).f
        ((barFaceUnsusp L (n + 1) 0 c).f
          (unsuspGen L (n + 1) c b₁ f₁ (unsuspGen L n b₁ b₂ f₂ t₂)))
    rw [barDegenUnsusp_succ, barDegenUnsusp_succ, barFaceUnsusp_succ_zero,
      barFaceUnsusp_succ_zero, barDegenUnsusp_succ]
  | n + 1, ⟨i + 1, hi⟩, ⟨0, _⟩, hij, _ => by
    have h := Fin.lt_def.1 hij; dsimp at h; omega
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, c => by
    let i' : Fin (n + 1) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    have hij' : i' < j' := Fin.lt_def.2 (by
      have h := Fin.lt_def.1 hij; dsimp [i', j'] at *; omega)
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 2) i'.castSucc.succ c).f
        ((barDegenUnsusp L (n + 2) j'.succ.succ c).f (unsuspGen L (n + 1) c b f t)) =
      (barDegenUnsusp L (n + 1) j'.succ c).f
        ((barFaceUnsusp L (n + 1) i'.succ c).f (unsuspGen L (n + 1) c b f t))
    rw [barDegenUnsusp_succ, barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ,
      barDegenUnsusp_succ]
    have hrec := barFaceUnsusp_degen_le L hij' b
    exact congrArg (unsuspGen L (n + 1) c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

theorem barFaceUnsusp_degen_gt (L : C.LeftModule) :
    ∀ {n : ℕ} {i j : Fin (n + 1)} (_hji : j ≤ i) (c : C.Obj),
      (barFaceUnsusp L (n + 1) i.succ c).comp (barDegenUnsusp L (n + 1) j.castSucc c) =
        (barDegenUnsusp L n j c).comp (barFaceUnsusp L n i c)
  | n, i, ⟨0, _⟩, _, c => by
    refine GComplex.Hom.ext (LinearMap.ext fun t => ?_)
    change (barFaceUnsusp L (n + 1) i.succ c).f ((barDegenUnsusp L (n + 1) 0 c).f t) =
      (barDegenUnsusp L n 0 c).f ((barFaceUnsusp L n i c).f t)
    rw [barDegenUnsusp_zero, barFaceUnsusp_succ_succ, barDegenUnsusp_zero]
  | n + 1, ⟨0, _⟩, ⟨j + 1, hj⟩, hji, _ => by
    have h := Fin.le_iff_val_le_val.1 hji; dsimp at h; omega
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hji, c => by
    let i' : Fin (n + 1) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    have hji' : j' ≤ i' := Fin.le_iff_val_le_val.2 (by
      have h := Fin.le_iff_val_le_val.1 hji; dsimp [i', j'] at *; omega)
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barFaceUnsusp L (n + 2) i'.succ.succ c).f
        ((barDegenUnsusp L (n + 2) j'.castSucc.succ c).f (unsuspGen L (n + 1) c b f t)) =
      (barDegenUnsusp L (n + 1) j'.succ c).f
        ((barFaceUnsusp L (n + 1) i'.succ c).f (unsuspGen L (n + 1) c b f t))
    rw [barDegenUnsusp_succ, barFaceUnsusp_succ_succ, barFaceUnsusp_succ_succ,
      barDegenUnsusp_succ]
    have hrec := barFaceUnsusp_degen_gt L hji' b
    exact congrArg (unsuspGen L (n + 1) c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

theorem barDegenUnsusp_degen (L : C.LeftModule) :
    ∀ {n : ℕ} {i j : Fin (n + 1)} (_hij : i ≤ j) (c : C.Obj),
      (barDegenUnsusp L (n + 1) j.succ c).comp (barDegenUnsusp L n i c) =
        (barDegenUnsusp L (n + 1) i.castSucc c).comp (barDegenUnsusp L n j c)
  | n, ⟨0, _⟩, j, _, c => by
    refine GComplex.Hom.ext (LinearMap.ext fun t => ?_)
    change (barDegenUnsusp L (n + 1) j.succ c).f ((barDegenUnsusp L n 0 c).f t) =
      (barDegenUnsusp L (n + 1) 0 c).f ((barDegenUnsusp L n j c).f t)
    rw [barDegenUnsusp_zero, barDegenUnsusp_succ, barDegenUnsusp_zero]
  | n + 1, ⟨i + 1, hi⟩, ⟨0, _⟩, hij, _ => by
    have h := Fin.le_iff_val_le_val.1 hij; dsimp at h; omega
  | n + 1, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij, c => by
    let i' : Fin (n + 1) := ⟨i, by omega⟩
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    have hij' : i' ≤ j' := Fin.le_iff_val_le_val.2 (by
      have h := Fin.le_iff_val_le_val.1 hij; dsimp [i', j'] at *; omega)
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    change (barDegenUnsusp L (n + 2) j'.succ.succ c).f
        ((barDegenUnsusp L (n + 1) i'.succ c).f (unsuspGen L n c b f t)) =
      (barDegenUnsusp L (n + 2) i'.castSucc.succ c).f
        ((barDegenUnsusp L (n + 1) j'.succ c).f (unsuspGen L n c b f t))
    rw [barDegenUnsusp_succ, barDegenUnsusp_succ, barDegenUnsusp_succ, barDegenUnsusp_succ]
    have hrec := barDegenUnsusp_degen L hij' b
    exact congrArg (unsuspGen L (n + 2) c b f)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

/-! ### Cyclic face `∂_0` and full `cyclicSimplicialData P` -/

/-- Cyclic rotation chain map `C(b, a) ⊗ unsuspBarT (P.left a) n b → unsuspBarT (P.left b) n b`. -/
def unsuspRotateHom (P : Bimodule C C) (n : ℕ) (a b : C.Obj) :
    GComplex.Hom ((C.Hom b a).tensor (unsuspBarT (P.left a) n b))
      (unsuspBarT (P.left b) n b) :=
  (unsuspRightTailHom P b a n b).comp
    (GComplex.koszulHom (C.Hom b a) (unsuspBarT (P.left a) n b))

theorem unsuspRotateHom_tmul (P : Bimodule C C) (n : ℕ) (a b : C.Obj)
    {f : (C.Hom b a).V} {t : (unsuspBarT (P.left a) n b).V} {hf qf ht qt : ℤ}
    (hf_mem : f ∈ (C.Hom b a).deg hf qf) (ht_mem : t ∈ (unsuspBarT (P.left a) n b).deg ht qt) :
    (unsuspRotateHom P n a b).f (f ⊗ₜ[k] t) =
      (Int.negOnePow (hf * ht) : ℤ) • (unsuspRightTailHom P b a n b).f (t ⊗ₜ[k] f) := by
  change (unsuspRightTailHom P b a n b).f (GComplex.koszul _ _ (f ⊗ₜ[k] t)) = _
  rw [GComplex.koszul_tmul _ _ hf_mem ht_mem, map_zsmul]

/-- Cyclic face `∂_0 : unsuspLayer P (n + 1) → unsuspLayer P n`. -/
def cyclicFaceZero (P : Bimodule C C) (n : ℕ) :
    GComplex.Hom (unsuspLayer P (n + 1)) (unsuspLayer P n) :=
  GComplex.sumLiftHom fun a =>
    GComplex.sumLiftHom fun b =>
      (GComplex.sumInclHom (fun d => unsuspBarT (P.left d) n d) b).comp
        (unsuspRotateHom P n a b)

theorem cyclicFaceZero_gen (P : Bimodule C C) (n : ℕ) (a b : C.Obj)
    (f : (C.Hom b a).V) (t : (unsuspBarT (P.left a) n b).V) :
    (cyclicFaceZero P n).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
          (unsuspGen (P.left a) n a b f t)) =
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) b
        ((unsuspRotateHom P n a b).f (f ⊗ₜ[k] t)) := by
  let outer c : GComplex.Hom (unsuspBarT (P.left c) (n + 1) c) (unsuspLayer P n) :=
    GComplex.sumLiftHom fun d =>
      (GComplex.sumInclHom (fun e => unsuspBarT (P.left e) n e) d).comp
        (unsuspRotateHom P n c d)
  let inner d :
      GComplex.Hom ((C.Hom d a).tensor (unsuspBarT (P.left a) n d)) (unsuspLayer P n) :=
    (GComplex.sumInclHom (fun e => unsuspBarT (P.left e) n e) d).comp
      (unsuspRotateHom P n a d)
  refine (GComplex.sumLiftHom_incl outer a (unsuspGen (P.left a) n a b f t)).trans ?_
  exact GComplex.sumLiftHom_incl inner b (f ⊗ₜ[k] t)

/-- Simplicial faces of the unsuspended cyclic object. -/
def cyclicFace (P : Bimodule C C) (n : ℕ) :
    Fin (n + 2) → GComplex.Hom (unsuspLayer P (n + 1)) (unsuspLayer P n)
  | ⟨0, _⟩ => cyclicFaceZero P n
  | ⟨m + 1, hm⟩ =>
    GComplex.sumLiftHom fun a =>
      (GComplex.sumInclHom (fun d => unsuspBarT (P.left d) n d) a).comp
        (barFaceUnsusp (P.left a) n ⟨m, by omega⟩ a)

/-- Simplicial degeneracies of the unsuspended cyclic object. -/
def cyclicDegen (P : Bimodule C C) (n : ℕ) (j : Fin (n + 1)) :
    GComplex.Hom (unsuspLayer P n) (unsuspLayer P (n + 1)) :=
  GComplex.sumLiftHom fun a =>
    (GComplex.sumInclHom (fun d => unsuspBarT (P.left d) (n + 1) d) a).comp
      (barDegenUnsusp (P.left a) n j a)

theorem cyclicFace_zero (P : Bimodule C C) (n : ℕ) :
    cyclicFace P n 0 = cyclicFaceZero P n := rfl

theorem cyclicFace_succ_incl (P : Bimodule C C) (n : ℕ) (idx : Fin (n + 1)) (a : C.Obj)
    (t : (unsuspBarT (P.left a) (n + 1) a).V) :
    (cyclicFace P n idx.succ).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a t) =
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a
        ((barFaceUnsusp (P.left a) n idx a).f t) := by
  let part d : GComplex.Hom (unsuspBarT (P.left d) (n + 1) d) (unsuspLayer P n) :=
    (GComplex.sumInclHom (fun e => unsuspBarT (P.left e) n e) d).comp
      (barFaceUnsusp (P.left d) n idx d)
  exact GComplex.sumLiftHom_incl part a t

theorem cyclicDegen_incl (P : Bimodule C C) (n : ℕ) (j : Fin (n + 1)) (a : C.Obj)
    (t : (unsuspBarT (P.left a) n a).V) :
    (cyclicDegen P n j).f (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t) =
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
        ((barDegenUnsusp (P.left a) n j a).f t) := by
  let part d : GComplex.Hom (unsuspBarT (P.left d) n d) (unsuspLayer P (n + 1)) :=
    (GComplex.sumInclHom (fun e => unsuspBarT (P.left e) (n + 1) e) d).comp
      (barDegenUnsusp (P.left d) n j d)
  exact GComplex.sumLiftHom_incl part a t

private theorem cyclicFace_zero_zero (P : Bimodule C C) (n : ℕ) :
    (cyclicFace P n 0).comp (cyclicFace P (n + 1) 1) =
      (cyclicFace P n 0).comp (cyclicFace P (n + 1) 0) := by
  refine GComplex.Hom.ext (GComplex.sum_ext
    (A := fun d => unsuspBarT (P.left d) (n + 2) d) fun a z => ?_)
  let L := ((cyclicFace P n 0).comp (cyclicFace P (n + 1) 1)).f ∘ₗ
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
  let R := ((cyclicFace P n 0).comp (cyclicFace P (n + 1) 0)).f ∘ₗ
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
  suffices h : L = R from LinearMap.congr_fun h z
  refine unsuspBarT_hom_ext fun b hf qf ht qt f t hf_mem ht_mem => ?_
  let L' := L ∘ₗ (GComplex.sumIncl (fun d => (C.Hom d a).tensor (unsuspBarT (P.left a) (n + 1) d)) b
    ∘ₗ TensorProduct.mk k _ _ f)
  let R' := R ∘ₗ (GComplex.sumIncl (fun d => (C.Hom d a).tensor (unsuspBarT (P.left a) (n + 1) d)) b
    ∘ₗ TensorProduct.mk k _ _ f)
  suffices h' : L' = R' from LinearMap.congr_fun h' t
  refine unsuspBarT_hom_ext fun b' hg qg hu qu g u hg_mem hu_mem => ?_
  have hgt : unsuspGen (P.left a) n b b' g u ∈ (unsuspBarT (P.left a) (n + 1) b).deg
      (hg + hu) (qg + qu) := unsuspGen_mem _ _ _ _ hg_mem hu_mem rfl rfl
  have hfg : (C.comp b' b a).f (f ⊗ₜ[k] g) ∈ (C.Hom b' a).deg (hf + hg) (qf + qg) :=
    (C.comp b' b a).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hf_mem hg_mem rfl rfl)
  have huf : (unsuspRightTailHom P b a n b').f (u ⊗ₜ[k] f) ∈
      (unsuspBarT (P.left b) n b').deg (hu + hf) (qu + qf) :=
    (unsuspRightTailHom P b a n b').deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hu_mem hf_mem rfl rfl)
  change (cyclicFaceZero P n).f ((cyclicFace P (n + 1) (0 : Fin (n + 2)).succ).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
        (unsuspGen (P.left a) (n + 1) a b f (unsuspGen (P.left a) n b b' g u)))) =
    (cyclicFaceZero P n).f ((cyclicFaceZero P (n + 1)).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
        (unsuspGen (P.left a) (n + 1) a b f (unsuspGen (P.left a) n b b' g u))))
  rw [cyclicFace_succ_incl, barFaceUnsusp_succ_zero, cyclicFaceZero_gen,
    unsuspRotateHom_tmul P n a b' hfg hu_mem, map_zsmul,
    cyclicFaceZero_gen, unsuspRotateHom_tmul P (n + 1) a b hf_mem hgt,
    unsuspRightTailHom_succ, map_zsmul, map_zsmul, cyclicFaceZero_gen,
    unsuspRotateHom_tmul P n b b' hg_mem huf,
    unsuspRightTailHom_act_act P b' b a n b' u f g,
    map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have hexp : (hf + hg) * hu = hf * (hg + hu) + hg * (hu + hf) + 2 * (-(hf * hg)) := by ring
  rw [negOnePow_congr_even' _ _ _ hexp]

private theorem cyclicFace_zero_succ (P : Bimodule C C) (n : ℕ) (idx : Fin (n + 1)) :
    (cyclicFace P n 0).comp (cyclicFace P (n + 1) idx.succ.succ) =
      (cyclicFace P n idx.succ).comp (cyclicFace P (n + 1) 0) := by
  refine GComplex.Hom.ext (GComplex.sum_ext
    (A := fun d => unsuspBarT (P.left d) (n + 2) d) fun a z => ?_)
  let L := ((cyclicFace P n 0).comp (cyclicFace P (n + 1) idx.succ.succ)).f ∘ₗ
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
  let R := ((cyclicFace P n idx.succ).comp (cyclicFace P (n + 1) 0)).f ∘ₗ
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
  suffices h : L = R from LinearMap.congr_fun h z
  refine unsuspBarT_hom_ext fun b hf qf ht qt f t hf_mem ht_mem => ?_
  have hdt : (barFaceUnsusp (P.left a) n idx b).f t ∈ (unsuspBarT (P.left a) n b).deg ht qt :=
    (barFaceUnsusp (P.left a) n idx b).deg_le ht qt ht_mem
  change (cyclicFaceZero P n).f ((cyclicFace P (n + 1) idx.succ.succ).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
        (unsuspGen (P.left a) (n + 1) a b f t))) =
    (cyclicFace P n idx.succ).f ((cyclicFaceZero P (n + 1)).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a
        (unsuspGen (P.left a) (n + 1) a b f t)))
  rw [cyclicFace_succ_incl, barFaceUnsusp_succ_succ, cyclicFaceZero_gen,
    unsuspRotateHom_tmul P n a b hf_mem hdt, map_zsmul,
    cyclicFaceZero_gen, unsuspRotateHom_tmul P (n + 1) a b hf_mem ht_mem,
    map_zsmul, map_zsmul, cyclicFace_succ_incl,
    barFaceUnsusp_rightTail P b a n idx b t f]

/-- `SimplicialData` for the unsuspended cyclic Hochschild complex of `P`. -/
def cyclicSimplicialData (P : Bimodule C C) : SimplicialData k where
  obj := unsuspLayer P
  face := cyclicFace P
  degen := cyclicDegen P
  face_face {n i j} hij := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact cyclicFace_zero_zero P n
      | succ m => exact cyclicFace_zero_succ P n ⟨m, by omega⟩
    | succ i' =>
      cases j with
      | zero =>
        have h := Fin.le_iff_val_le_val.1 hij; dsimp at h; omega
      | succ j' =>
        let fi : Fin (n + 1) := ⟨i', by omega⟩
        let fj : Fin (n + 1) := ⟨j', by omega⟩
        have hfij : fi ≤ fj := Fin.le_iff_val_le_val.2 (by
          have h := Fin.le_iff_val_le_val.1 hij; dsimp [fi, fj] at *; omega)
        refine GComplex.Hom.ext (GComplex.sum_ext
          (A := fun d => unsuspBarT (P.left d) (n + 2) d) fun a t => ?_)
        change (cyclicFace P n fi.succ).f ((cyclicFace P (n + 1) fj.succ.succ).f
            (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a t)) =
          (cyclicFace P n fj.succ).f ((cyclicFace P (n + 1) fi.castSucc.succ).f
            (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a t))
        rw [cyclicFace_succ_incl, cyclicFace_succ_incl, cyclicFace_succ_incl, cyclicFace_succ_incl]
        have hrec := barFaceUnsusp_face (P.left a) hfij a
        exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a)
          (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)
  face_degen_le {n i j} hij := by
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      refine GComplex.Hom.ext (GComplex.sum_ext
        (A := fun d => unsuspBarT (P.left d) (n + 1) d) fun a z => ?_)
      let L := ((cyclicFace P (n + 1) 0).comp (cyclicDegen P (n + 1) j.succ)).f ∘ₗ
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
      let R := ((cyclicDegen P n j).comp (cyclicFace P n 0)).f ∘ₗ
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
      suffices h : L = R from LinearMap.congr_fun h z
      refine unsuspBarT_hom_ext fun b hf qf ht qt f t hf_mem ht_mem => ?_
      have hdt : (barDegenUnsusp (P.left a) n j b).f t ∈
          (unsuspBarT (P.left a) (n + 1) b).deg ht qt :=
        (barDegenUnsusp (P.left a) n j b).deg_le ht qt ht_mem
      change (cyclicFaceZero P (n + 1)).f ((cyclicDegen P (n + 1) j.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
            (unsuspGen (P.left a) n a b f t))) =
        (cyclicDegen P n j).f ((cyclicFaceZero P n).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
            (unsuspGen (P.left a) n a b f t)))
      rw [cyclicDegen_incl, barDegenUnsusp_succ, cyclicFaceZero_gen,
        unsuspRotateHom_tmul P (n + 1) a b hf_mem hdt, map_zsmul,
        cyclicFaceZero_gen, unsuspRotateHom_tmul P n a b hf_mem ht_mem,
        map_zsmul, map_zsmul, cyclicDegen_incl,
        barDegenUnsusp_rightTail P b a n j b t f]
    | succ i' =>
      let fi : Fin (n + 1) := ⟨i', by omega⟩
      have hlt : fi < j := Fin.lt_def.2 (by
        have h := Fin.le_iff_val_le_val.1 hij; dsimp [fi] at *; omega)
      refine GComplex.Hom.ext (GComplex.sum_ext
        (A := fun d => unsuspBarT (P.left d) (n + 1) d) fun a t => ?_)
      change (cyclicFace P (n + 1) fi.castSucc.succ).f ((cyclicDegen P (n + 1) j.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a t)) =
        (cyclicDegen P n j).f ((cyclicFace P n fi.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a t))
      rw [cyclicDegen_incl, cyclicFace_succ_incl, cyclicFace_succ_incl, cyclicDegen_incl]
      have hrec := barFaceUnsusp_degen_le (P.left a) hlt a
      exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a)
        (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)
  face_degen_self {n} j := by
    rcases j with ⟨j, hj⟩
    cases j with
    | zero =>
      refine GComplex.Hom.ext (GComplex.sum_ext
        (A := fun d => unsuspBarT (P.left d) n d) fun a t => ?_)
      let L := ((cyclicFace P n 0).comp (cyclicDegen P n 0)).f ∘ₗ
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a
      let R := GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a
      suffices h : L = R from LinearMap.congr_fun h t
      refine (unsuspBarT (P.left a) n a).hom_ext fun ht qt u hu => ?_
      change (cyclicFaceZero P n).f ((cyclicDegen P n 0).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a u)) =
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a u
      rw [cyclicDegen_incl, barDegenUnsusp_zero, cyclicFaceZero_gen,
        unsuspRotateHom_tmul P n a a (C.id_deg a) hu, zero_mul, Int.negOnePow_zero,
        Units.val_one, one_smul, unsuspRightTailHom_id]
    | succ j' =>
      let fj : Fin n := ⟨j', by omega⟩
      refine GComplex.Hom.ext (GComplex.sum_ext
        (A := fun d => unsuspBarT (P.left d) n d) fun a t => ?_)
      change (cyclicFace P n fj.castSucc.succ).f ((cyclicDegen P n fj.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t)) =
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t
      rw [cyclicDegen_incl, cyclicFace_succ_incl]
      have hrec := barFaceUnsusp_degen_pred (P.left a) fj a
      exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a)
        (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)
  face_degen_succ {n} j := by
    refine GComplex.Hom.ext (GComplex.sum_ext
      (A := fun d => unsuspBarT (P.left d) n d) fun a t => ?_)
    change (cyclicFace P n j.succ).f ((cyclicDegen P n j).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t)) =
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t
    rw [cyclicDegen_incl, cyclicFace_succ_incl]
    have hrec := barFaceUnsusp_degen_self (P.left a) j a
    exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)
  face_degen_gt {n i j} hji := by
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      have h := Fin.lt_def.1 hji; dsimp at h; omega
    | succ i' =>
      let fi : Fin (n + 1) := ⟨i', by omega⟩
      have hle : j ≤ fi := Fin.le_iff_val_le_val.2 (by
        have h := Fin.lt_def.1 hji; dsimp [fi] at *; omega)
      refine GComplex.Hom.ext (GComplex.sum_ext
        (A := fun d => unsuspBarT (P.left d) (n + 1) d) fun a t => ?_)
      change (cyclicFace P (n + 1) fi.succ.succ).f ((cyclicDegen P (n + 1) j.castSucc).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a t)) =
        (cyclicDegen P n j).f ((cyclicFace P n fi.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a t))
      rw [cyclicDegen_incl, cyclicFace_succ_incl, cyclicFace_succ_incl, cyclicDegen_incl]
      have hrec := barFaceUnsusp_degen_gt (P.left a) hle a
      exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a)
        (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)
  degen_degen {n i j} hij := by
    refine GComplex.Hom.ext (GComplex.sum_ext
      (A := fun d => unsuspBarT (P.left d) n d) fun a t => ?_)
    change (cyclicDegen P (n + 1) j.succ).f ((cyclicDegen P n i).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t)) =
      (cyclicDegen P (n + 1) i.castSucc).f ((cyclicDegen P n j).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t))
    rw [cyclicDegen_incl, cyclicDegen_incl, cyclicDegen_incl, cyclicDegen_incl]
    have hrec := barDegenUnsusp_degen (P.left a) hij a
    exact congrArg (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 2) d) a)
      (LinearMap.congr_fun (congrArg GComplex.Hom.f hrec) t)

/-- The unsuspended cyclic simplicial `GComplex` of a strict dg bimodule `P`. -/
def cyclicSimplicial (P : Bimodule C C) : SimplicialGComplex k :=
  (cyclicSimplicialData P).toSimplicialGComplex

theorem cyclicSimplicial_coface (P : Bimodule C C) (n : ℕ) (i : Fin (n + 2)) :
    (cyclicSimplicial P).map (SimplexHom.coface n i) = cyclicFace P n i :=
  (cyclicSimplicialData P).toSimplicialGComplex_coface n i

theorem cyclicSimplicial_codegen (P : Bimodule C C) (n : ℕ) (j : Fin (n + 1)) :
    (cyclicSimplicial P).map (SimplexHom.codegen n j) = cyclicDegen P n j :=
  (cyclicSimplicialData P).toSimplicialGComplex_codegen n j

/-! ### Section 3: Décalage isomorphism `(cyclicSimplicial P).tot ≅ rawComplex P` -/

/-- `shiftN` of a direct sum commutes with summand inclusion. -/
def shiftSumHom {I : Type} (A : I → GComplex k) (n : ℕ) :
    GComplex.Hom (shiftN (GComplex.sum I A) n) (GComplex.sum I fun i => shiftN (A i) n) where
  f := LinearMap.id
  comm := by
    refine GComplex.sum_ext (A := A) fun i x => ?_
    change ((Int.negOnePow n : ℤ) : k) • (GComplex.sum I A).d (GComplex.sumIncl A i x) =
      (GComplex.sum I fun j => shiftN (A j) n).d (GComplex.sumIncl A i x)
    rw [GComplex.sum_d_incl,
      show (GComplex.sumIncl A i x : (GComplex.sum I fun j => shiftN (A j) n).V) =
        GComplex.sumIncl (fun j => shiftN (A j) n) i x from rfl,
      GComplex.sum_d_incl]
    change ((Int.negOnePow n : ℤ) : k) • GComplex.sumIncl A i ((A i).d x) =
      GComplex.sumIncl A i (((Int.negOnePow n : ℤ) : k) • (A i).d x)
    rw [map_smul]
  deg_le _ _ _ hx := hx

/-- Inverse of `shiftSumHom`. -/
def shiftSumHomInv {I : Type} (A : I → GComplex k) (n : ℕ) :
    GComplex.Hom (GComplex.sum I fun i => shiftN (A i) n) (shiftN (GComplex.sum I A) n) where
  f := LinearMap.id
  comm := (shiftSumHom A n).comm.symm
  deg_le _ _ _ hx := hx

private theorem hom_comp_apply {A B E : GComplex k} (g : GComplex.Hom B E)
    (f : GComplex.Hom A B) (x : A.V) : (g.comp f).f x = g.f (f.f x) := rfl

/-- Underlying linear map of the décalage isomorphism `unsuspBarT L n c → barT L n c`. -/
def decTailMap (L : C.LeftModule) :
    (n : ℕ) → (c : C.Obj) → (unsuspBarT L n c).V →ₗ[k] (barT L n c).V
  | 0, _ => LinearMap.id
  | n + 1, c =>
    sumLinearMap (fun b => (C.Hom b c).tensor (unsuspBarT L n b)) fun b =>
      TensorProduct.lift (barGen C (barT L n) c b) ∘ₗ
        TensorProduct.map (sgnPow (C.Hom b c) n) (decTailMap L n b)

/-- Underlying linear map of the inverse décalage isomorphism `barT L n c → unsuspBarT L n c`. -/
def decTailInvMap (L : C.LeftModule) :
    (n : ℕ) → (c : C.Obj) → (barT L n c).V →ₗ[k] (unsuspBarT L n c).V
  | 0, _ => LinearMap.id
  | n + 1, c =>
    sumLinearMap (fun b => ((C.Hom b c).shift).tensor (barT L n b)) fun b =>
      GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b ∘ₗ
        TensorProduct.map (sgnPow (C.Hom b c) n) (decTailInvMap L n b)

theorem decTailMap_succ (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    decTailMap L (n + 1) c (unsuspGen L n c b f t) =
      barGen C (barT L n) c b (sgnPow (C.Hom b c) n f) (decTailMap L n b t) := by
  refine (sumLinearMap_incl (fun d => (C.Hom d c).tensor (unsuspBarT L n d))
    (fun d => TensorProduct.lift (barGen C (barT L n) c d) ∘ₗ
      TensorProduct.map (sgnPow (C.Hom d c) n) (decTailMap L n d)) b (f ⊗ₜ[k] t)).trans ?_
  exact (congrArg (TensorProduct.lift (barGen C (barT L n) c b))
    (TensorProduct.map_tmul (sgnPow (C.Hom b c) n) (decTailMap L n b) f t)).trans
    (TensorProduct.lift.tmul _ _)

theorem decTailInvMap_succ (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (barT L n b).V) :
    decTailInvMap L (n + 1) c (barGen C (barT L n) c b f t) =
      unsuspGen L n c b (sgnPow (C.Hom b c) n f) (decTailInvMap L n b t) := by
  rw [barGen_eq_sumIncl]
  refine (sumLinearMap_incl (fun d => ((C.Hom d c).shift).tensor (barT L n d))
    (fun d => GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d ∘ₗ
      TensorProduct.map (sgnPow (C.Hom d c) n) (decTailInvMap L n d)) b (f ⊗ₜ[k] t)).trans ?_
  exact congrArg (GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) b)
    (TensorProduct.map_tmul (sgnPow (C.Hom b c) n) (decTailInvMap L n b) f t)

private theorem decTailMap_comp_inv (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj), decTailMap L n c ∘ₗ decTailInvMap L n c = LinearMap.id
  | 0, _ => LinearMap.id_comp _
  | n + 1, c => by
    refine barStep_ext fun b f t => ?_
    change decTailMap L (n + 1) c (decTailInvMap L (n + 1) c (barGen C (barT L n) c b f t)) =
      barGen C (barT L n) c b f t
    rw [decTailInvMap_succ, decTailMap_succ,
      show sgnPow (C.Hom b c) n (sgnPow (C.Hom b c) n f) = f from
        LinearMap.congr_fun (sgnPow_comp_sgnPow (C.Hom b c) n) f,
      show decTailMap L n b (decTailInvMap L n b t) = t from
        LinearMap.congr_fun (decTailMap_comp_inv L n b) t]

private theorem decTailInvMap_comp (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj), decTailInvMap L n c ∘ₗ decTailMap L n c = LinearMap.id
  | 0, _ => LinearMap.id_comp _
  | n + 1, c => by
    refine unsuspBarT_ext fun b f t => ?_
    change decTailInvMap L (n + 1) c (decTailMap L (n + 1) c (unsuspGen L n c b f t)) =
      unsuspGen L n c b f t
    rw [decTailMap_succ, decTailInvMap_succ,
      show sgnPow (C.Hom b c) n (sgnPow (C.Hom b c) n f) = f from
        LinearMap.congr_fun (sgnPow_comp_sgnPow (C.Hom b c) n) f,
      show decTailInvMap L n b (decTailMap L n b t) = t from
        LinearMap.congr_fun (decTailInvMap_comp L n b) t]

theorem decTailMap_comm (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj),
      decTailMap L n c ∘ₗ (shiftN (unsuspBarT L n c) n).d = (barT L n c).d ∘ₗ decTailMap L n c
  | 0, c => by
    change LinearMap.id ∘ₗ (((Int.negOnePow 0 : ℤ) : k) • (L.obj c).d) =
      (L.obj c).d ∘ₗ LinearMap.id
    simp
  | n + 1, c => by
    refine unsuspBarT_ext fun b f t => ?_
    have ih : decTailMap L n b (((Int.negOnePow n : ℤ) : k) • (unsuspBarT L n b).d t) =
        (barT L n b).d (decTailMap L n b t) := LinearMap.congr_fun (decTailMap_comm L n b) t
    have htd : (TensorProduct.map (C.Hom b c).d LinearMap.id +
        TensorProduct.map (C.Hom b c).sgn (unsuspBarT L n b).d :
          (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V →ₗ[k]
            (C.Hom b c).V ⊗[k] (unsuspBarT L n b).V) (f ⊗ₜ[k] t) =
        ((C.Hom b c).d f) ⊗ₜ[k] t + ((C.Hom b c).sgn f) ⊗ₜ[k] ((unsuspBarT L n b).d t) := by
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    have hd_gen : (unsuspBarT L (n + 1) c).d (unsuspGen L n c b f t) =
        unsuspGen L n c b ((C.Hom b c).d f) t +
          unsuspGen L n c b ((C.Hom b c).sgn f) ((unsuspBarT L n b).d t) :=
      (GComplex.sum_d_incl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b
        (f ⊗ₜ[k] t)).trans
        ((congrArg (GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b) htd).trans
          (map_add _ _ _))
    have hpow : ((-(Int.negOnePow n : ℤ) : ℤ) : k) =
        ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) := by
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.val_neg]
    have h1 : ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • sgnPow (C.Hom b c) n ((C.Hom b c).d f) =
        -(C.Hom b c).d (sgnPow (C.Hom b c) n f) := by
      rw [sgnPow_d, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
        show ((n + 1 : ℕ) : ℤ) + (n : ℤ) = 1 + 2 * (n : ℤ) by push_cast; ring,
        Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul _), mul_one,
        Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]
    have h2 : sgnPow (C.Hom b c) n ((C.Hom b c).sgn f) =
        (C.Hom b c).sgn (sgnPow (C.Hom b c) n f) := by
      dsimp [sgnPow]; split_ifs <;> rfl
    have h3 : ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) • decTailMap L n b ((unsuspBarT L n b).d t) =
        -(barT L n b).d (decTailMap L n b t) := by
      rw [← ih, map_smul, ← neg_smul, ← Int.cast_neg, hpow]
    have hstep : (barT L (n + 1) c).d
        (barGen C (barT L n) c b (sgnPow (C.Hom b c) n f) (decTailMap L n b t)) =
        -barGen C (barT L n) c b ((C.Hom b c).d (sgnPow (C.Hom b c) n f)) (decTailMap L n b t) -
          barGen C (barT L n) c b ((C.Hom b c).sgn (sgnPow (C.Hom b c) n f))
            ((barT L n b).d (decTailMap L n b t)) :=
      barStep_d_gen (barT L n) c b (sgnPow (C.Hom b c) n f) (decTailMap L n b t)
    change decTailMap L (n + 1) c
        (((Int.negOnePow (n + 1 : ℕ) : ℤ) : k) •
          (unsuspBarT L (n + 1) c).d (unsuspGen L n c b f t)) =
      (barT L (n + 1) c).d (decTailMap L (n + 1) c (unsuspGen L n c b f t))
    rw [hd_gen, map_smul, map_add, decTailMap_succ, decTailMap_succ, decTailMap_succ, hstep]
    let cpow : k := ((Int.negOnePow (n + 1 : ℕ) : ℤ) : k)
    have hsm1 : cpow • barGen C (barT L n) c b (sgnPow (C.Hom b c) n ((C.Hom b c).d f))
        (decTailMap L n b t) =
        -barGen C (barT L n) c b ((C.Hom b c).d (sgnPow (C.Hom b c) n f))
          (decTailMap L n b t) := by
      rw [← LinearMap.smul_apply, ← map_smul (barGen C (barT L n) c b), h1, map_neg,
        LinearMap.neg_apply]
    have hsm2 : cpow • barGen C (barT L n) c b (sgnPow (C.Hom b c) n ((C.Hom b c).sgn f))
        (decTailMap L n b ((unsuspBarT L n b).d t)) =
        -barGen C (barT L n) c b ((C.Hom b c).sgn (sgnPow (C.Hom b c) n f))
          ((barT L n b).d (decTailMap L n b t)) := by
      rw [← map_smul (barGen C (barT L n) c b _), h2, h3, map_neg]
    exact (smul_add cpow _ _).trans ((congrArg₂ (· + ·) hsm1 hsm2).trans (sub_eq_add_neg _ _).symm)

theorem decTailMap_deg (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj) {h q : ℤ} {x : (unsuspBarT L n c).V},
      x ∈ (shiftN (unsuspBarT L n c) n).deg h q →
      decTailMap L n c x ∈ (barT L n c).deg h q
  | 0, c, h, q, x, hx => by
    have hx' : x ∈ (L.obj c).deg (h + (0 : ℕ)) q := hx
    rw [Nat.cast_zero, add_zero] at hx'
    exact hx'
  | n + 1, c, h, q, x, hx => by
    refine (GComplex.sum_deg_le (A := fun b => (C.Hom b c).tensor (unsuspBarT L n b))
      (S := ((barT L (n + 1) c).deg h q).comap (decTailMap L (n + 1) c)) fun b z hz => ?_) hx
    refine (GComplex.tensorDeg_le (C.Hom b c) (unsuspBarT L n b)
      (S := (((barT L (n + 1) c).deg h q).comap (decTailMap L (n + 1) c)).comap
        (GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L n d)) b))
      fun h₁ q₁ f t hf ht => ?_) hz
    change decTailMap L (n + 1) c (unsuspGen L n c b f t) ∈ (barT L (n + 1) c).deg h q
    rw [decTailMap_succ, barGen_eq_sumIncl]
    have hf' : sgnPow (C.Hom b c) n f ∈ (C.Hom b c).shift.deg (h₁ - 1) q₁ := by
      change sgnPow (C.Hom b c) n f ∈ (C.Hom b c).deg (h₁ - 1 + 1) q₁
      rw [sub_add_cancel]; exact sgnPow_mem (C.Hom b c) n hf
    have ht' : decTailMap L n b t ∈ (barT L n b).deg (h + (n + 1 : ℕ) - h₁ - n) (q - q₁) :=
      decTailMap_deg L n b (by
        change t ∈ (unsuspBarT L n b).deg (h + (n + 1 : ℕ) - h₁ - n + n) (q - q₁)
        rwa [sub_add_cancel])
    exact GComplex.sumIncl_mem (fun d => ((C.Hom d c).shift).tensor (barT L n d)) b
      (GComplex.tmul_mem_tensorDeg _ _ hf' ht' (by push_cast; ring) (by omega))

theorem decTailInvMap_deg (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj) {h q : ℤ} {x : (barT L n c).V},
      x ∈ (barT L n c).deg h q →
      decTailInvMap L n c x ∈ (shiftN (unsuspBarT L n c) n).deg h q
  | 0, c, h, q, x, hx => by
    change x ∈ (L.obj c).deg (h + (0 : ℕ)) q
    rw [Nat.cast_zero, add_zero]
    exact hx
  | n + 1, c, h, q, x, hx => by
    refine (barStep_deg_le (W := barT L n)
      (S := ((shiftN (unsuspBarT L (n + 1) c) (n + 1)).deg h q).comap (decTailInvMap L (n + 1) c))
      fun b h₁ q₁ f t hf ht => ?_) hx
    change decTailInvMap L (n + 1) c (barGen C (barT L n) c b f t) ∈
      (unsuspBarT L (n + 1) c).deg (h + (n + 1 : ℕ)) q
    rw [decTailInvMap_succ]
    have hf' : sgnPow (C.Hom b c) n f ∈ (C.Hom b c).deg (h₁ + 1) q₁ :=
      sgnPow_mem (C.Hom b c) n hf
    have ht' : decTailInvMap L n b t ∈ (unsuspBarT L n b).deg (h - h₁ + n) (q - q₁) :=
      decTailInvMap_deg L n b ht
    exact unsuspGen_mem L n c b hf' ht' (by push_cast; ring) (by omega)

/-- Décalage chain isomorphism `shiftN (unsuspBarT L n c) n → barT L n c`. -/
def decTail (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    GComplex.Hom (shiftN (unsuspBarT L n c) n) (barT L n c) where
  f := decTailMap L n c
  comm := decTailMap_comm L n c
  deg_le _ _ _ hx := decTailMap_deg L n c hx

/-- Inverse décalage chain isomorphism `barT L n c → shiftN (unsuspBarT L n c) n`. -/
def decTailInv (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    GComplex.Hom (barT L n c) (shiftN (unsuspBarT L n c) n) where
  f := decTailInvMap L n c
  comm := LinearMap.ext fun z => by
    have h1 : decTailMap L n c (decTailInvMap L n c z) = z :=
      LinearMap.congr_fun (decTailMap_comp_inv L n c) z
    have h2 : decTailMap L n c ((shiftN (unsuspBarT L n c) n).d (decTailInvMap L n c z)) =
        (barT L n c).d (decTailMap L n c (decTailInvMap L n c z)) :=
      LinearMap.congr_fun (decTailMap_comm L n c) (decTailInvMap L n c z)
    have h3 : decTailMap L n c ((shiftN (unsuspBarT L n c) n).d (decTailInvMap L n c z)) =
        (barT L n c).d z := h2.trans (congrArg (barT L n c).d h1)
    have h4 : decTailInvMap L n c ((barT L n c).d z) =
        decTailInvMap L n c
          (decTailMap L n c ((shiftN (unsuspBarT L n c) n).d (decTailInvMap L n c z))) :=
      (congrArg (decTailInvMap L n c) h3).symm
    exact h4.trans (LinearMap.congr_fun (decTailInvMap_comp L n c) _)
  deg_le _ _ _ hx := decTailInvMap_deg L n c hx

theorem decTail_zero (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V) :
    (decTail L 0 c).f x = x := rfl

theorem decTailInv_zero (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V) :
    (decTailInv L 0 c).f x = x := rfl

theorem decTail_succ (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    (decTail L (n + 1) c).f (unsuspGen L n c b f t) =
      barGen C (barT L n) c b (sgnPow (C.Hom b c) n f) ((decTail L n b).f t) :=
  decTailMap_succ L n c b f t

theorem decTailInv_succ (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (barT L n b).V) :
    (decTailInv L (n + 1) c).f (barGen C (barT L n) c b f t) =
      unsuspGen L n c b (sgnPow (C.Hom b c) n f) ((decTailInv L n b).f t) :=
  decTailInvMap_succ L n c b f t

theorem decTail_comp_inv (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    (decTail L n c).comp (decTailInv L n c) = GComplex.Hom.id _ :=
  GComplex.Hom.ext (decTailMap_comp_inv L n c)

theorem decTailInv_comp (L : C.LeftModule) (n : ℕ) (c : C.Obj) :
    (decTailInv L n c).comp (decTail L n c) = GComplex.Hom.id _ :=
  GComplex.Hom.ext (decTailInvMap_comp L n c)

/-- Décalage intertwines `unsuspRightTailHom` with `rawRightTail`. -/
theorem decTail_rightTail (P : Bimodule C C) (a b : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (t : (unsuspBarT (P.left b) n c).V) (g : (C.Hom a b).V),
      (decTail (P.left a) n c).f ((unsuspRightTailHom P a b n c).f (t ⊗ₜ[k] g)) =
        rawRightTail P a b n c ((decTail (P.left b) n c).f t) g
  | 0, c, x, g => rfl
  | n + 1, c, t, g => by
    let lhs := (decTail (P.left a) (n + 1) c).f ∘ₗ
      (unsuspRightTailHom P a b (n + 1) c).f ∘ₗ (TensorProduct.mk k _ _).flip g
    let rhs := (rawRightTail P a b (n + 1) c).flip g ∘ₗ (decTail (P.left b) (n + 1) c).f
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun d f t' => ?_
    change (decTail (P.left a) (n + 1) c).f
        ((unsuspRightTailHom P a b (n + 1) c).f (unsuspGen (P.left b) n c d f t' ⊗ₜ[k] g)) =
      rawRightTail P a b (n + 1) c
        ((decTail (P.left b) (n + 1) c).f (unsuspGen (P.left b) n c d f t')) g
    rw [unsuspRightTailHom_succ, decTail_succ, decTail_succ, rawRightTail_gen,
      decTail_rightTail P a b n d t' g]

/-- Décalage intertwines `barFace` with the alternating sum of `barFaceUnsusp`. -/
theorem barFace_decTail (L : C.LeftModule) (n : ℕ) :
    ∀ (c : C.Obj) (t : (unsuspBarT L (n + 1) c).V),
      barFace L n c (decTailMap L (n + 1) c t) =
        ∑ idx : Fin (n + 1), ((Int.negOnePow idx.val : ℤ) : k) •
          decTailMap L n c ((barFaceUnsusp L n idx c).f t) := by
  induction n with
  | zero =>
    intro c t
    let lhs : (unsuspBarT L 1 c).V →ₗ[k] (barT L 0 c).V := barFace L 0 c ∘ₗ decTailMap L 1 c
    let rhs : (unsuspBarT L 1 c).V →ₗ[k] (barT L 0 c).V :=
      decTailMap L 0 c ∘ₗ (barFaceUnsusp L 0 0 c).f
    have hsum : (∑ j : Fin 1, ((Int.negOnePow j.val : ℤ) : k) •
        decTailMap L 0 c ((barFaceUnsusp L 0 j c).f t)) = rhs t := by
      simp [rhs]
    rw [hsum]
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun b f x => ?_
    change barFace L 0 c (decTailMap L 1 c (unsuspGen L 0 c b f x)) =
      decTailMap L 0 c ((barFaceUnsusp L 0 0 c).f (unsuspGen L 0 c b f x))
    rw [decTailMap_succ, barFaceUnsusp_zero]
    exact barFaceZero_gen L c b f x
  | succ n ih =>
    intro c t
    let lhs : (unsuspBarT L (n + 2) c).V →ₗ[k] (barT L (n + 1) c).V :=
      barFace L (n + 1) c ∘ₗ decTailMap L (n + 2) c
    let rhs : (unsuspBarT L (n + 2) c).V →ₗ[k] (barT L (n + 1) c).V :=
      ∑ j : Fin (n + 2), ((Int.negOnePow j.val : ℤ) : k) •
        (decTailMap L (n + 1) c ∘ₗ (barFaceUnsusp L (n + 1) j c).f)
    have hrhs : ∀ z, rhs z = ∑ j : Fin (n + 2), ((Int.negOnePow j.val : ℤ) : k) •
        decTailMap L (n + 1) c ((barFaceUnsusp L (n + 1) j c).f z) := fun z => by
      dsimp only [rhs]; rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ => rfl
    rw [← hrhs t]
    suffices h : lhs = rhs from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun b f u => ?_
    let lhs' : (unsuspBarT L (n + 1) b).V →ₗ[k] (barT L (n + 1) c).V :=
      lhs ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L (n + 1) d)) b ∘ₗ
        TensorProduct.mk k (C.Hom b c).V (unsuspBarT L (n + 1) b).V f
    let rhs' : (unsuspBarT L (n + 1) b).V →ₗ[k] (barT L (n + 1) c).V :=
      rhs ∘ₗ GComplex.sumIncl (fun d => (C.Hom d c).tensor (unsuspBarT L (n + 1) d)) b ∘ₗ
        TensorProduct.mk k (C.Hom b c).V (unsuspBarT L (n + 1) b).V f
    suffices h' : lhs' = rhs' from LinearMap.congr_fun h' u
    refine unsuspBarT_ext fun b' g v => ?_
    change barFace L (n + 1) c (decTailMap L (n + 2) c
        (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g v))) =
      rhs (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g v))
    have hstep : barFace L (n + 1) c
        (barGen C (barT L (n + 1)) c b (sgnPow (C.Hom b c) (n + 1) f)
          (decTailMap L (n + 1) b (unsuspGen L n b b' g v))) =
        barMulL C (barT L n) c b (sgnPow (C.Hom b c) (n + 1) f)
          (decTailMap L (n + 1) b (unsuspGen L n b b' g v)) -
        barGen C (barT L n) c b ((C.Hom b c).sgn (sgnPow (C.Hom b c) (n + 1) f))
          (barFace L n b (decTailMap L (n + 1) b (unsuspGen L n b b' g v))) :=
      barFaceStep_gen (barT L n) (barFace L n) c b _ _
    rw [hrhs, decTailMap_succ, hstep]
    have hs1 : (C.Hom b c).sgn (sgnPow (C.Hom b c) (n + 1) f) = sgnPow (C.Hom b c) n f := by
      have h1 := LinearMap.congr_fun (sgnPow_succ_comp_sgn (C.Hom b c) n) f
      have h2 : (C.Hom b c).sgn (sgnPow (C.Hom b c) (n + 1) f) =
          sgnPow (C.Hom b c) (n + 1) ((C.Hom b c).sgn f) := by
        dsimp [sgnPow]; split_ifs <;> rfl
      exact h2.trans h1
    have h0 : barMulL C (barT L n) c b (sgnPow (C.Hom b c) (n + 1) f)
        (decTailMap L (n + 1) b (unsuspGen L n b b' g v)) =
        decTailMap L (n + 1) c
          ((barFaceUnsusp L (n + 1) 0 c).f
            (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g v))) := by
      rw [decTailMap_succ, barMulL_gen, barFaceUnsusp_succ_zero, decTailMap_succ, hs1]
      have hsc : C.compL b' b c (sgnPow (C.Hom b c) n f) (sgnPow (C.Hom b' b) n g) =
          sgnPow (C.Hom b' c) n ((C.comp b' b c).f (f ⊗ₜ[k] g)) := by
        dsimp [sgnPow]; split_ifs
        · rfl
        · exact (C.sgn_compL b' b c f g).symm
      rw [hsc]
    have htail : -barGen C (barT L n) c b ((C.Hom b c).sgn (sgnPow (C.Hom b c) (n + 1) f))
        (barFace L n b (decTailMap L (n + 1) b (unsuspGen L n b b' g v))) =
        ∑ j : Fin (n + 1), ((Int.negOnePow j.succ.val : ℤ) : k) •
          decTailMap L (n + 1) c ((barFaceUnsusp L (n + 1) j.succ c).f
            (unsuspGen L (n + 1) c b f (unsuspGen L n b b' g v))) := by
      rw [hs1, ih b (unsuspGen L n b b' g v), map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, barFaceUnsusp_succ_succ, decTailMap_succ, ← neg_smul]
      congr 1
      have : (j.succ.val : ℤ) = (j.val : ℤ) + 1 := by simp
      rw [this, Int.negOnePow_succ, Units.val_neg, Int.cast_neg]
    rw [Fin.sum_univ_succ, sub_eq_add_neg, h0, htail]
    simp

/-- Décalage layer isomorphism `shiftN (unsuspLayer P n) n → rawLayerComplex P n`. -/
def decLayer (P : Bimodule C C) (n : ℕ) :
    GComplex.Hom (shiftN (unsuspLayer P n) n) (rawLayerComplex P n) :=
  (GComplex.sumLiftHom fun a =>
    (GComplex.sumInclHom (fun d => barT (P.left d) n d) a).comp (decTail (P.left a) n a)).comp
    (shiftSumHom (fun a => unsuspBarT (P.left a) n a) n)

/-- Inverse décalage layer isomorphism `rawLayerComplex P n → shiftN (unsuspLayer P n) n`. -/
def decLayerInv (P : Bimodule C C) (n : ℕ) :
    GComplex.Hom (rawLayerComplex P n) (shiftN (unsuspLayer P n) n) :=
  (shiftSumHomInv (fun a => unsuspBarT (P.left a) n a) n).comp
    (GComplex.sumLiftHom fun a =>
      (GComplex.sumInclHom (fun d => shiftN (unsuspBarT (P.left d) n d) n) a).comp
        (decTailInv (P.left a) n a))

theorem decLayer_incl (P : Bimodule C C) (n : ℕ) (a : C.Obj)
    (t : (unsuspBarT (P.left a) n a).V) :
    (decLayer P n).f (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t) =
      GComplex.sumIncl (fun d => barT (P.left d) n d) a ((decTail (P.left a) n a).f t) := by
  let part d : GComplex.Hom (shiftN (unsuspBarT (P.left d) n d) n) (rawLayerComplex P n) :=
    (GComplex.sumInclHom (fun e => barT (P.left e) n e) d).comp (decTail (P.left d) n d)
  exact GComplex.sumLiftHom_incl part a t

theorem decLayerInv_incl (P : Bimodule C C) (n : ℕ) (a : C.Obj)
    (t : (barT (P.left a) n a).V) :
    (decLayerInv P n).f (GComplex.sumIncl (fun d => barT (P.left d) n d) a t) =
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a
        ((decTailInv (P.left a) n a).f t) := by
  let part d : GComplex.Hom (barT (P.left d) n d)
      (GComplex.sum C.Obj fun e => shiftN (unsuspBarT (P.left e) n e) n) :=
    (GComplex.sumInclHom (fun e => shiftN (unsuspBarT (P.left e) n e) n) d).comp
      (decTailInv (P.left d) n d)
  exact GComplex.sumLiftHom_incl part a t

theorem decLayer_comp_inv (P : Bimodule C C) (n : ℕ) :
    (decLayer P n).comp (decLayerInv P n) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := fun d => barT (P.left d) n d) fun a t => ?_)
  change (decLayer P n).f ((decLayerInv P n).f
      (GComplex.sumIncl (fun d => barT (P.left d) n d) a t)) =
    GComplex.sumIncl (fun d => barT (P.left d) n d) a t
  rw [decLayerInv_incl, decLayer_incl,
    show (decTail (P.left a) n a).f ((decTailInv (P.left a) n a).f t) = t from
      LinearMap.congr_fun (congrArg GComplex.Hom.f (decTail_comp_inv (P.left a) n a)) t]

theorem decLayerInv_comp (P : Bimodule C C) (n : ℕ) :
    (decLayerInv P n).comp (decLayer P n) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (GComplex.sum_ext
    (A := fun d => unsuspBarT (P.left d) n d) fun a t => ?_)
  change (decLayerInv P n).f ((decLayer P n).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t)) =
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t
  rw [decLayer_incl, decLayerInv_incl,
    show (decTailInv (P.left a) n a).f ((decTail (P.left a) n a).f t) = t from
      LinearMap.congr_fun (congrArg GComplex.Hom.f (decTailInv_comp (P.left a) n a)) t]

/-- Décalage intertwines the simplicial boundary `simplicialD` with `rawBoundaryLayer` on the
nose. -/
theorem rawBoundaryLayer_decLayer (P : Bimodule C C) (n : ℕ) :
    rawBoundaryLayer P n ∘ₗ (decLayer P (n + 1)).f =
      (decLayer P n).f ∘ₗ ((cyclicSimplicial P).simplicialD n).f := by
  refine GComplex.sum_ext (A := fun a => unsuspBarT (P.left a) (n + 1) a) fun a z => ?_
  let L : (unsuspBarT (P.left a) (n + 1) a).V →ₗ[k] (rawLayerComplex P n).V :=
    rawBoundaryLayer P n ∘ₗ (decLayer P (n + 1)).f ∘ₗ
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
  let R : (unsuspBarT (P.left a) (n + 1) a).V →ₗ[k] (rawLayerComplex P n).V :=
    (decLayer P n).f ∘ₗ ((cyclicSimplicial P).simplicialD n).f ∘ₗ
      GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
  suffices h : L = R from LinearMap.congr_fun h z
  refine unsuspBarT_hom_ext fun b hf qf ht qt f t hf_mem ht_mem => ?_
  change rawBoundaryLayer P n ((decLayer P (n + 1)).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
        (unsuspGen (P.left a) n a b f t))) =
    (decLayer P n).f (((cyclicSimplicial P).simplicialD n).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
        (unsuspGen (P.left a) n a b f t)))
  rw [SimplicialGComplex.simplicialD_apply, map_sum, Fin.sum_univ_succ]
  simp only [map_smul, cyclicSimplicial_coface]
  have hcyc : rawCyclic P n ((decLayer P (n + 1)).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
        (unsuspGen (P.left a) n a b f t))) =
      (-(Int.negOnePow (0 : Fin (n + 2)).val : ℤ) : k) •
        (decLayer P n).f ((cyclicFace P n 0).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
            (unsuspGen (P.left a) n a b f t))) := by
    rw [decLayer_incl, decTail_succ]
    change rawCyclic P n
        (rawGen P n a b (sgnPow (C.Hom b a) n f) ((decTail (P.left a) n b).f t)) = _
    have hdt : (decTail (P.left a) n b).f t ∈ (barT (P.left a) n b).deg (ht - n) qt :=
      (decTail (P.left a) n b).deg_le (ht - n) qt (by
        change t ∈ (unsuspBarT (P.left a) n b).deg (ht - n + n) qt
        rwa [sub_add_cancel])
    let dt : (barT (P.left a) n b).V := (decTail (P.left a) n b).f t
    have hrot : rawRotate P n a b (sgnPow (C.Hom b a) n f ⊗ₜ[k] dt) =
        (Int.negOnePow (hf * ht) : ℤ) • rawRightTail P b a n b dt f := by
      rw [sgnPow_deg _ n hf_mem, zsmul_tmul', map_zsmul, rawRotate_tmul P n a b hf_mem hdt,
        smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        show (n : ℤ) * hf + hf * (ht - n) = hf * ht by ring]
    rw [rawCyclic_gen, hrot, ← decTail_rightTail P b a n b t f, cyclicFace_zero,
      cyclicFaceZero_gen, unsuspRotateHom_tmul P n a b hf_mem ht_mem, map_zsmul,
      decLayer_incl, map_zsmul]
    simp
  have hnoncyc : rawNoncyclic P n ((decLayer P (n + 1)).f
      (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
        (unsuspGen (P.left a) n a b f t))) =
      ∑ j : Fin (n + 1), (-(Int.negOnePow j.succ.val : ℤ) : k) •
        (decLayer P n).f ((cyclicFace P n j.succ).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) (n + 1) d) a
            (unsuspGen (P.left a) n a b f t))) := by
    rw [decLayer_incl]
    have h1 : rawNoncyclic P n (GComplex.sumIncl (fun d => barT (P.left d) (n + 1) d) a
        ((decTail (P.left a) (n + 1) a).f (unsuspGen (P.left a) n a b f t))) =
        GComplex.sumIncl (fun d => barT (P.left d) n d) a
          (barFace (P.left a) n a ((decTail (P.left a) (n + 1) a).f
            (unsuspGen (P.left a) n a b f t))) := rawNoncyclic_incl P n a _
    rw [h1]
    change GComplex.sumIncl (fun d => barT (P.left d) n d) a
        (barFace (P.left a) n a
          (decTailMap (P.left a) (n + 1) a (unsuspGen (P.left a) n a b f t))) = _
    rw [barFace_decTail, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, cyclicFace_succ_incl, decLayer_incl]
    congr 1
    have : (j.succ.val : ℤ) = (j.val : ℤ) + 1 := by simp
    rw [this, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, neg_neg]
  change rawNoncyclic P n _ + rawCyclic P n _ = _
  rw [hnoncyc, hcyc, add_comm]
  rfl

/-- Décalage chain isomorphism `(cyclicSimplicial P).tot → rawComplex P`. -/
def decHom (P : Bimodule C C) :
    GComplex.Hom (cyclicSimplicial P).tot (rawComplex P) where
  f := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (rawLayerComplex P) n).comp (decLayer P n)).f
  comm := by
    let part n := (GComplex.sumInclHom (rawLayerComplex P) n).comp (decLayer P n)
    let φ := GComplex.sumLiftHom part
    refine GComplex.sum_ext (A := fun n => shiftN (unsuspLayer P n) n) fun n x => ?_
    change φ.f ((cyclicSimplicial P).tot.d (totIncl (cyclicSimplicial P) n x)) =
      (rawComplex P).d (φ.f (totIncl (cyclicSimplicial P) n x))
    have hφ : ∀ m (y : (unsuspLayer P m).V), φ.f (totIncl (cyclicSimplicial P) m y) =
        GComplex.sumIncl (rawLayerComplex P) m ((decLayer P m).f y) := fun m y =>
      GComplex.sumLiftHom_incl part m y
    cases n with
    | zero =>
      rw [SimplicialGComplex.tot_d_incl_zero, hφ 0, hφ 0]
      change GComplex.sumIncl (rawLayerComplex P) 0 ((decLayer P 0).f ((unsuspLayer P 0).d x)) =
        (rawInternalComplex P).d (GComplex.sumIncl (rawLayerComplex P) 0 ((decLayer P 0).f x)) +
          rawBoundary P (GComplex.sumIncl (rawLayerComplex P) 0 ((decLayer P 0).f x))
      rw [rawBoundary_incl_zero, add_zero, GComplex.sum_d_incl]
      have hd : (decLayer P 0).f ((unsuspLayer P 0).d x) =
          (rawLayerComplex P 0).d ((decLayer P 0).f x) := by
        simpa [shiftN] using (decLayer P 0).comm_apply x
      rw [hd]
    | succ n =>
      rw [SimplicialGComplex.tot_d_incl_succ, map_add, hφ (n + 1), hφ n, hφ (n + 1)]
      change GComplex.sumIncl (rawLayerComplex P) (n + 1)
            ((decLayer P (n + 1)).f ((shiftN (unsuspLayer P (n + 1)) (n + 1)).d x)) +
          GComplex.sumIncl (rawLayerComplex P) n
            ((decLayer P n).f (((cyclicSimplicial P).simplicialD n).f x)) =
        (rawInternalComplex P).d
            (GComplex.sumIncl (rawLayerComplex P) (n + 1) ((decLayer P (n + 1)).f x)) +
          rawBoundary P (GComplex.sumIncl (rawLayerComplex P) (n + 1) ((decLayer P (n + 1)).f x))
      rw [rawBoundary_incl_succ, GComplex.sum_d_incl, (decLayer P (n + 1)).comm_apply x]
      congr 2
      exact (LinearMap.congr_fun (rawBoundaryLayer_decLayer P n) x).symm
  deg_le h q := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (rawLayerComplex P) n).comp (decLayer P n)).deg_le h q

/-- Inverse décalage chain isomorphism `rawComplex P → (cyclicSimplicial P).tot`. -/
def decHomInv (P : Bimodule C C) :
    GComplex.Hom (rawComplex P) (cyclicSimplicial P).tot where
  f := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) n).comp (decLayerInv P n)).f
  comm := by
    let ψ := GComplex.sumLiftHom fun n =>
      (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) n).comp (decLayerInv P n)
    have hcomp : (decHom P).f ∘ₗ ψ.f = LinearMap.id := by
      refine GComplex.sum_ext (A := rawLayerComplex P) fun n x => ?_
      change (decHom P).f (ψ.f (GComplex.sumIncl (rawLayerComplex P) n x)) = _
      have h0 : ψ.f (GComplex.sumIncl (rawLayerComplex P) n x) =
          totIncl (cyclicSimplicial P) n ((decLayerInv P n).f x) :=
        GComplex.sumLiftHom_incl
          (fun r => (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) r).comp
            (decLayerInv P r)) n x
      have h1 : (decHom P).f (totIncl (cyclicSimplicial P) n ((decLayerInv P n).f x)) =
          GComplex.sumIncl (rawLayerComplex P) n ((decLayer P n).f ((decLayerInv P n).f x)) :=
        GComplex.sumLiftHom_incl
          (fun r => (GComplex.sumInclHom (rawLayerComplex P) r).comp (decLayer P r)) n _
      rw [h0, h1, show (decLayer P n).f ((decLayerInv P n).f x) = x from
        LinearMap.congr_fun (congrArg GComplex.Hom.f (decLayer_comp_inv P n)) x]
      rfl
    have hcomp' : ψ.f ∘ₗ (decHom P).f = LinearMap.id := by
      refine GComplex.sum_ext (A := fun n => shiftN (unsuspLayer P n) n) fun n x => ?_
      change ψ.f ((decHom P).f (totIncl (cyclicSimplicial P) n x)) = _
      have h0 : (decHom P).f (totIncl (cyclicSimplicial P) n x) =
          GComplex.sumIncl (rawLayerComplex P) n ((decLayer P n).f x) :=
        GComplex.sumLiftHom_incl
          (fun r => (GComplex.sumInclHom (rawLayerComplex P) r).comp (decLayer P r)) n x
      have h1 : ψ.f (GComplex.sumIncl (rawLayerComplex P) n ((decLayer P n).f x)) =
          totIncl (cyclicSimplicial P) n ((decLayerInv P n).f ((decLayer P n).f x)) :=
        GComplex.sumLiftHom_incl
          (fun r => (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) r).comp
            (decLayerInv P r)) n _
      rw [h0, h1, show (decLayerInv P n).f ((decLayer P n).f x) = x from
        LinearMap.congr_fun (congrArg GComplex.Hom.f (decLayerInv_comp P n)) x]
      rfl
    refine LinearMap.ext fun z => ?_
    have hc := (decHom P).comm_apply (ψ.f z)
    rw [show (decHom P).f (ψ.f z) = z from LinearMap.congr_fun hcomp z] at hc
    have hc' := congrArg ψ.f hc
    rw [show ψ.f ((decHom P).f ((cyclicSimplicial P).tot.d (ψ.f z))) =
        (cyclicSimplicial P).tot.d (ψ.f z) from LinearMap.congr_fun hcomp' _] at hc'
    exact hc'.symm
  deg_le h q := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) n).comp (decLayerInv P n)).deg_le h q

theorem decHom_incl (P : Bimodule C C) (n : ℕ) (x : (unsuspLayer P n).V) :
    (decHom P).f (totIncl (cyclicSimplicial P) n x) =
      GComplex.sumIncl (rawLayerComplex P) n ((decLayer P n).f x) :=
  GComplex.sumLiftHom_incl
    (fun r => (GComplex.sumInclHom (rawLayerComplex P) r).comp (decLayer P r)) n x

theorem decHomInv_incl (P : Bimodule C C) (n : ℕ) (x : RawLayer P n) :
    (decHomInv P).f (GComplex.sumIncl (rawLayerComplex P) n x) =
      totIncl (cyclicSimplicial P) n ((decLayerInv P n).f x) :=
  GComplex.sumLiftHom_incl
    (fun r => (GComplex.sumInclHom (fun m => shiftN (unsuspLayer P m) m) r).comp
      (decLayerInv P r)) n x

theorem decHom_comp_inv (P : Bimodule C C) :
    (decHom P).comp (decHomInv P) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (GComplex.sum_ext (A := rawLayerComplex P) fun n x => ?_)
  change (decHom P).f ((decHomInv P).f (GComplex.sumIncl (rawLayerComplex P) n x)) = _
  rw [decHomInv_incl, decHom_incl,
    show (decLayer P n).f ((decLayerInv P n).f x) = x from
      LinearMap.congr_fun (congrArg GComplex.Hom.f (decLayer_comp_inv P n)) x]
  rfl

theorem decHomInv_comp (P : Bimodule C C) :
    (decHomInv P).comp (decHom P) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext ?_
  let L : (cyclicSimplicial P).totInternal.V →ₗ[k] (cyclicSimplicial P).totInternal.V :=
    ((decHomInv P).comp (decHom P)).f
  suffices h : L = LinearMap.id from h
  refine GComplex.sum_ext (A := fun n => shiftN (unsuspLayer P n) n) fun n x => ?_
  change (decHomInv P).f ((decHom P).f (totIncl (cyclicSimplicial P) n x)) =
    totIncl (cyclicSimplicial P) n x
  rw [decHom_incl, decHomInv_incl,
    show (decLayerInv P n).f ((decLayer P n).f x) = x from
      LinearMap.congr_fun (congrArg GComplex.Hom.f (decLayerInv_comp P n)) x]

end UnsuspendedCyclic

/-! ### Section 4: Naturality of simplicial maps and diagonal product isomorphism -/

section DiagonalIso

variable {C D : DGCat k}

/-- A family of chain maps commuting with all faces and degeneracies commutes with every
`SimplexHom`. -/
theorem simplicial_natural_of_face_degen (X Y : SimplicialGComplex k)
    (φ : ∀ n, GComplex.Hom (X.obj n) (Y.obj n))
    (hface : ∀ n (i : Fin (n + 2)),
      (Y.map (SimplexHom.coface n i)).comp (φ (n + 1)) =
        (φ n).comp (X.map (SimplexHom.coface n i)))
    (hdegen : ∀ n (j : Fin (n + 1)),
      (Y.map (SimplexHom.codegen n j)).comp (φ n) =
        (φ (n + 1)).comp (X.map (SimplexHom.codegen n j))) :
    ∀ {m n : ℕ} (α : SimplexHom m n),
      (Y.map α).comp (φ n) = (φ m).comp (X.map α) := by
  have hmono : ∀ {a n : ℕ} (f : SimplexHom a n), Function.Injective f →
      (Y.map f).comp (φ n) = (φ a).comp (X.map f) := by
    intro a n
    induction n generalizing a with
    | zero =>
      intro f hf
      have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_injective f hf)
      subst ha
      have hf_id : f = SimplexHom.id 0 := SimplexHom.injective_eq_id f hf
      subst hf_id
      rw [X.map_id, Y.map_id]
      ext z; rfl
    | succ n ih =>
      intro f hf
      have hle : a ≤ n + 1 := SimplexHom.le_of_injective f hf
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hf_id : f = SimplexHom.id (n + 1) := SimplexHom.injective_eq_id f hf
        subst hf_id
        rw [X.map_id, Y.map_id]
        ext z; rfl
      · let i₀ := (SimplicialData.missingSet f).max' (SimplicialData.missingSet_nonempty f hlt)
        have hi₀ : ∀ x, f x ≠ i₀ :=
          (Finset.mem_filter.1
            (Finset.max'_mem _ (SimplicialData.missingSet_nonempty f hlt))).2
        let f' := SimplexHom.unface i₀ f hi₀
        have hf' : Function.Injective f' := SimplexHom.unface_injective i₀ f hi₀ hf
        have hfac : (SimplexHom.coface n i₀).comp f' = f :=
          SimplexHom.coface_comp_unface i₀ f hi₀
        rw [← hfac, Y.map_comp, X.map_comp]
        have h1 := hface n i₀
        have h2 := ih f' hf'
        ext z
        change (Y.map f').f ((Y.map (SimplexHom.coface n i₀)).f ((φ (n + 1)).f z)) =
          (φ a).f ((X.map f').f ((X.map (SimplexHom.coface n i₀)).f z))
        rw [show (Y.map (SimplexHom.coface n i₀)).f ((φ (n + 1)).f z) =
            (φ n).f ((X.map (SimplexHom.coface n i₀)).f z) from
          LinearMap.congr_fun (congrArg GComplex.Hom.f h1) z]
        exact LinearMap.congr_fun (congrArg GComplex.Hom.f h2) _
  have hepi : ∀ {m a : ℕ} (e : SimplexHom m a), Function.Surjective e →
      (Y.map e).comp (φ a) = (φ m).comp (X.map e) := by
    intro m a
    induction m generalizing a with
    | zero =>
      intro e he
      have ha : a = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_surjective e he)
      subst ha
      have he_id : e = SimplexHom.id 0 := SimplexHom.surjective_eq_id e he
      subst he_id
      rw [X.map_id, Y.map_id]
      ext z; rfl
    | succ m ih =>
      intro e he
      have hle : a ≤ m + 1 := SimplexHom.le_of_surjective e he
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have he_id : e = SimplexHom.id (m + 1) := SimplexHom.surjective_eq_id e he
        subst he_id
        rw [X.map_id, Y.map_id]
        ext z; rfl
      · let j₀ := (SimplicialData.repeatSet e).min' (SimplicialData.repeatSet_nonempty e hlt)
        have hj₀ : e j₀.castSucc = e j₀.succ :=
          (Finset.mem_filter.1
            (Finset.min'_mem _ (SimplicialData.repeatSet_nonempty e hlt))).2
        let e' := e.comp (SimplexHom.coface m j₀.castSucc)
        have he' : Function.Surjective e' := by
          intro y; obtain ⟨x, rfl⟩ := he y
          exact ⟨SimplexHom.codegen m j₀ x,
            congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen e j₀ hj₀)) x⟩
        have hfac : e'.comp (SimplexHom.codegen m j₀) = e :=
          SimplexHom.factor_codegen e j₀ hj₀
        rw [← hfac, Y.map_comp, X.map_comp]
        have h1 := ih e' he'
        have h2 := hdegen m j₀
        ext z
        change (Y.map (SimplexHom.codegen m j₀)).f ((Y.map e').f ((φ a).f z)) =
          (φ (m + 1)).f ((X.map (SimplexHom.codegen m j₀)).f ((X.map e').f z))
        rw [show (Y.map e').f ((φ a).f z) = (φ m).f ((X.map e').f z) from
          LinearMap.congr_fun (congrArg GComplex.Hom.f h1) z]
        exact LinearMap.congr_fun (congrArg GComplex.Hom.f h2) _
  intro m n α
  rw [← SimplexHom.monoPart_comp_epiPart α, Y.map_comp, X.map_comp]
  have h1 := hmono (SimplexHom.monoPart α) (SimplexHom.monoPart_injective α)
  have h2 := hepi (SimplexHom.epiPart α) (SimplexHom.epiPart_surjective α)
  ext z
  change (Y.map (SimplexHom.epiPart α)).f
      ((Y.map (SimplexHom.monoPart α)).f ((φ n).f z)) =
    (φ m).f ((X.map (SimplexHom.epiPart α)).f ((X.map (SimplexHom.monoPart α)).f z))
  rw [show (Y.map (SimplexHom.monoPart α)).f ((φ n).f z) =
      (φ _).f ((X.map (SimplexHom.monoPart α)).f z) from
    LinearMap.congr_fun (congrArg GComplex.Hom.f h1) z]
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f h2) _

/-- Total chain map induced by a natural transformation of `SimplicialGComplex`es. -/
def simplicialTotMap (X Y : SimplicialGComplex k)
    (φ : ∀ n, GComplex.Hom (X.obj n) (Y.obj n))
    (hnat : ∀ {m n} (α : SimplexHom m n), (Y.map α).comp (φ n) = (φ m).comp (X.map α)) :
    GComplex.Hom X.tot Y.tot where
  f := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => shiftN (Y.obj m) m) n).comp (shiftNMap n (φ n))).f
  comm := by
    let part n := (GComplex.sumInclHom (fun m => shiftN (Y.obj m) m) n).comp (shiftNMap n (φ n))
    let Φ := GComplex.sumLiftHom part
    refine GComplex.sum_ext (A := fun n => shiftN (X.obj n) n) fun n x => ?_
    let x' : (X.obj n).V := x
    have hΦ : ∀ m (y : (X.obj m).V), Φ.f (totIncl X m y) = totIncl Y m ((φ m).f y) := fun m y =>
      GComplex.sumLiftHom_incl part m y
    cases n with
    | zero =>
      change Φ.f (X.tot.d (totIncl X 0 x')) = Y.tot.d (Φ.f (totIncl X 0 x'))
      rw [SimplicialGComplex.tot_d_incl_zero, hΦ 0, hΦ 0, SimplicialGComplex.tot_d_incl_zero,
        (φ 0).comm_apply x']
    | succ n =>
      change Φ.f (X.tot.d (totIncl X (n + 1) x')) = Y.tot.d (Φ.f (totIncl X (n + 1) x'))
      rw [SimplicialGComplex.tot_d_incl_succ, map_add, hΦ (n + 1), hΦ n, hΦ (n + 1),
        SimplicialGComplex.tot_d_incl_succ, map_smul, (φ (n + 1)).comm_apply x']
      congr 2
      rw [SimplicialGComplex.simplicialD_apply, SimplicialGComplex.simplicialD_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      congr 1
      exact (LinearMap.congr_fun (congrArg GComplex.Hom.f (hnat (SimplexHom.coface n i))) x').symm
  deg_le h q := (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (fun m => shiftN (Y.obj m) m) n).comp (shiftNMap n (φ n))).deg_le h q

theorem simplicialTotMap_incl (X Y : SimplicialGComplex k)
    (φ : ∀ n, GComplex.Hom (X.obj n) (Y.obj n))
    (hnat : ∀ {m n} (α : SimplexHom m n), (Y.map α).comp (φ n) = (φ m).comp (X.map α))
    (n : ℕ) (x : (X.obj n).V) :
    (simplicialTotMap X Y φ hnat).f (totIncl X n x) = totIncl Y n ((φ n).f x) :=
  GComplex.sumLiftHom_incl
    (fun r => (GComplex.sumInclHom (fun m => shiftN (Y.obj m) m) r).comp (shiftNMap r (φ r))) n x

theorem simplicialTotMap_degen (X Y : SimplicialGComplex k)
    (φ : ∀ n, GComplex.Hom (X.obj n) (Y.obj n))
    (hnat : ∀ {m n} (α : SimplexHom m n), (Y.map α).comp (φ n) = (φ m).comp (X.map α)) :
    totDegenSubmodule X ≤ (totDegenSubmodule Y).comap (simplicialTotMap X Y φ hnat).f := by
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp [degenSubmodule]
  | succ m =>
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun j => ?_
    rintro _ ⟨y, rfl⟩
    change (simplicialTotMap X Y φ hnat).f
      (totIncl X (m + 1) ((X.map (SimplexHom.codegen m j)).f y)) ∈ totDegenSubmodule Y
    rw [simplicialTotMap_incl]
    have hc := LinearMap.congr_fun (congrArg GComplex.Hom.f (hnat (SimplexHom.codegen m j))) y
    change (Y.map (SimplexHom.codegen m j)).f ((φ m).f y) =
      (φ (m + 1)).f ((X.map (SimplexHom.codegen m j)).f y) at hc
    rw [← hc]
    exact Submodule.mem_iSup_of_mem (m + 1)
      (Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem j ⟨(φ m).f y, rfl⟩))

/-- Levelwise interleaving isomorphism on unsuspended open bar tails:
`unsuspBarT L n c ⊗ unsuspBarT K n d → unsuspBarT (L.boxtimes K) n (c, d)`. -/
def diagTailIso (L : C.LeftModule) (K : D.LeftModule) :
    (n : ℕ) → (c : C.Obj) → (d : D.Obj) →
      GComplex.Hom ((unsuspBarT L n c).tensor (unsuspBarT K n d))
        (unsuspBarT (L.boxtimes K) n (c, d))
  | 0, c, d => GComplex.Hom.id ((L.obj c).tensor (K.obj d))
  | n + 1, c, d =>
    GComplex.tensorSumLiftHom
      (fun c' => (C.Hom c' c).tensor (unsuspBarT L n c'))
      (fun d' => (D.Hom d' d).tensor (unsuspBarT K n d'))
      fun c' d' =>
        (GComplex.sumInclHom
          (fun p : (C.tensor D).Obj =>
            ((C.tensor D).Hom p (c, d)).tensor (unsuspBarT (L.boxtimes K) n p))
          ((c', d') : (C.tensor D).Obj)).comp
          (((GComplex.Hom.id ((C.Hom c' c).tensor (D.Hom d' d))).tensorMap
            (diagTailIso L K n c' d')).comp
            (GComplex.middleFour (C.Hom c' c) (unsuspBarT L n c')
              (D.Hom d' d) (unsuspBarT K n d')))

/-- Inverse levelwise interleaving isomorphism on unsuspended open bar tails. -/
def diagTailIsoInv (L : C.LeftModule) (K : D.LeftModule) :
    (n : ℕ) → (c : C.Obj) → (d : D.Obj) →
      GComplex.Hom (unsuspBarT (L.boxtimes K) n (c, d))
        ((unsuspBarT L n c).tensor (unsuspBarT K n d))
  | 0, c, d => GComplex.Hom.id ((L.obj c).tensor (K.obj d))
  | n + 1, c, d =>
    GComplex.sumLiftHom fun p : (C.tensor D).Obj =>
      (((GComplex.sumInclHom (fun c' => (C.Hom c' c).tensor (unsuspBarT L n c')) p.1).tensorMap
        (GComplex.sumInclHom (fun d' => (D.Hom d' d).tensor (unsuspBarT K n d')) p.2)).comp
        ((GComplex.middleFour (C.Hom p.1 c) (D.Hom p.2 d)
          (unsuspBarT L n p.1) (unsuspBarT K n p.2)).comp
          ((GComplex.Hom.id ((C.Hom p.1 c).tensor (D.Hom p.2 d))).tensorMap
            (diagTailIsoInv L K n p.1 p.2))))

theorem diagTailIso_zero (L : C.LeftModule) (K : D.LeftModule) (c : C.Obj) (d : D.Obj)
    (z : ((L.obj c).tensor (K.obj d)).V) :
    (diagTailIso L K 0 c d).f z = z := rfl

theorem diagTailIso_succ (L : C.LeftModule) (K : D.LeftModule) (n : ℕ)
    (c c' : C.Obj) (d d' : D.Obj)
    (f : (C.Hom c' c).V) {t : (unsuspBarT L n c').V} {g : (D.Hom d' d).V}
    (u : (unsuspBarT K n d').V) {ht qt hg qg : ℤ}
    (ht_mem : t ∈ (unsuspBarT L n c').deg ht qt) (hg_mem : g ∈ (D.Hom d' d).deg hg qg) :
    (diagTailIso L K (n + 1) c d).f
        (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u) =
      (Int.negOnePow (ht * hg) : ℤ) •
        unsuspGen (L.boxtimes K) n ((c, d) : (C.tensor D).Obj) ((c', d') : (C.tensor D).Obj)
          (f ⊗ₜ[k] g) ((diagTailIso L K n c' d').f (t ⊗ₜ[k] u)) := by
  let cd : (C.tensor D).Obj := (c, d)
  let cd' : (C.tensor D).Obj := (c', d')
  let U e := (C.Hom e c).tensor (unsuspBarT L n e)
  let V e := (D.Hom e d).tensor (unsuspBarT K n e)
  let F a b :=
    (GComplex.sumInclHom
      (fun p : (C.tensor D).Obj =>
        ((C.tensor D).Hom p cd).tensor (unsuspBarT (L.boxtimes K) n p))
      ((a, b) : (C.tensor D).Obj)).comp
      (((GComplex.Hom.id ((C.Hom a c).tensor (D.Hom b d))).tensorMap
        (diagTailIso L K n a b)).comp
        (GComplex.middleFour (C.Hom a c) (unsuspBarT L n a) (D.Hom b d) (unsuspBarT K n b)))
  have h1 : (diagTailIso L K (n + 1) c d).f
      (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u) =
      (F c' d').f ((f ⊗ₜ[k] t) ⊗ₜ[k] (g ⊗ₜ[k] u)) :=
    GComplex.tensorSumLiftHom_incl U V F c' d' (f ⊗ₜ[k] t) (g ⊗ₜ[k] u)
  rw [h1]
  dsimp only [F]
  rw [hom_comp_apply, hom_comp_apply, GComplex.middleFour_tmul _ _ _ _ f u ht_mem hg_mem,
    map_zsmul, map_zsmul]
  have htm : ((GComplex.Hom.id ((C.Hom c' c).tensor (D.Hom d' d))).tensorMap
      (diagTailIso L K n c' d')).f ((f ⊗ₜ[k] g) ⊗ₜ[k] (t ⊗ₜ[k] u)) =
      (f ⊗ₜ[k] g) ⊗ₜ[k] (diagTailIso L K n c' d').f (t ⊗ₜ[k] u) := by
    change TensorProduct.map LinearMap.id (diagTailIso L K n c' d').f
      ((f ⊗ₜ[k] g) ⊗ₜ[k] (t ⊗ₜ[k] u)) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg ((Int.negOnePow (ht * hg) : ℤ) • ·)
    (congrArg (GComplex.sumIncl (fun p : (C.tensor D).Obj =>
      ((C.tensor D).Hom p cd).tensor (unsuspBarT (L.boxtimes K) n p)) cd') htm)

theorem diagTailIsoInv_succ (L : C.LeftModule) (K : D.LeftModule) (n : ℕ)
    (c c' : C.Obj) (d d' : D.Obj)
    (f : (C.Hom c' c).V) {g : (D.Hom d' d).V} {t : (unsuspBarT L n c').V}
    (u : (unsuspBarT K n d').V) {hg qg ht qt : ℤ}
    (hg_mem : g ∈ (D.Hom d' d).deg hg qg) (ht_mem : t ∈ (unsuspBarT L n c').deg ht qt)
    (w : (unsuspBarT (L.boxtimes K) n ((c', d') : (C.tensor D).Obj)).V)
    (hw : (diagTailIsoInv L K n c' d').f w = t ⊗ₜ[k] u) :
    (diagTailIsoInv L K (n + 1) c d).f
        (unsuspGen (L.boxtimes K) n ((c, d) : (C.tensor D).Obj) ((c', d') : (C.tensor D).Obj)
          (f ⊗ₜ[k] g) w) =
      (Int.negOnePow (hg * ht) : ℤ) •
        (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u) := by
  let cd : (C.tensor D).Obj := (c, d)
  let cd' : (C.tensor D).Obj := (c', d')
  let part (p : (C.tensor D).Obj) :
      GComplex.Hom (((C.tensor D).Hom p cd).tensor (unsuspBarT (L.boxtimes K) n p))
        ((unsuspBarT L (n + 1) c).tensor (unsuspBarT K (n + 1) d)) :=
    (((GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) p.1).tensorMap
      (GComplex.sumInclHom (fun e => (D.Hom e d).tensor (unsuspBarT K n e)) p.2)).comp
      ((GComplex.middleFour (C.Hom p.1 c) (D.Hom p.2 d)
        (unsuspBarT L n p.1) (unsuspBarT K n p.2)).comp
        ((GComplex.Hom.id ((C.Hom p.1 c).tensor (D.Hom p.2 d))).tensorMap
          (diagTailIsoInv L K n p.1 p.2))))
  have h1 : (diagTailIsoInv L K (n + 1) c d).f (unsuspGen (L.boxtimes K) n cd cd' (f ⊗ₜ[k] g) w) =
      (part cd').f ((f ⊗ₜ[k] g) ⊗ₜ[k] w) :=
    GComplex.sumLiftHom_incl part cd' ((f ⊗ₜ[k] g) ⊗ₜ[k] w)
  rw [h1]
  let incl := TensorProduct.map
    (GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) c')
    (GComplex.sumIncl (fun e => (D.Hom e d).tensor (unsuspBarT K n e)) d')
  change incl ((GComplex.middleFour _ _ _ _).f
    (TensorProduct.map LinearMap.id (diagTailIsoInv L K n c' d').f
      ((f ⊗ₜ[k] g) ⊗ₜ[k] w))) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, hw,
    GComplex.middleFour_tmul _ _ _ _ f u hg_mem ht_mem, map_zsmul]
  dsimp only [incl]
  rw [TensorProduct.map_tmul]
  rfl

theorem diagTailIsoInv_comp (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj) (d : D.Obj),
      (diagTailIsoInv L K n c d).comp (diagTailIso L K n c d) = GComplex.Hom.id _
  | 0, _, _ => rfl
  | n + 1, c, d => by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((diagTailIsoInv L K (n + 1) c d).comp (diagTailIso L K (n + 1) c d)).f
    suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h1 x
    refine unsuspBarT_hom_ext fun c' hf qf ht qt f t _ ht_mem => ?_
    suffices h2 : l ∘ₗ TensorProduct.mk k _ _ (unsuspGen L n c c' f t) =
        TensorProduct.mk k _ _ (unsuspGen L n c c' f t) from LinearMap.congr_fun h2 y
    refine unsuspBarT_hom_ext fun d' hg qg hu qu g u hg_mem _ => ?_
    change (diagTailIsoInv L K (n + 1) c d).f ((diagTailIso L K (n + 1) c d).f
        (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u)) =
      unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u
    have hih : (diagTailIsoInv L K n c' d').f ((diagTailIso L K n c' d').f (t ⊗ₜ[k] u)) =
        t ⊗ₜ[k] u :=
      LinearMap.congr_fun (congrArg GComplex.Hom.f (diagTailIsoInv_comp L K n c' d')) (t ⊗ₜ[k] u)
    rw [diagTailIso_succ L K n c c' d d' f u ht_mem hg_mem, map_zsmul,
      diagTailIsoInv_succ L K n c c' d d' f u hg_mem ht_mem _ hih,
      smul_smul, mul_comm hg ht, ← Units.val_mul, ← Int.negOnePow_add,
      show ht * hg + ht * hg = 2 * (ht * hg) by ring,
      Int.negOnePow_even _ (even_two_mul _), Units.val_one, one_smul]

theorem diagTailIso_comp_inv (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj) (d : D.Obj),
      (diagTailIso L K n c d).comp (diagTailIsoInv L K n c d) = GComplex.Hom.id _
  | 0, _, _ => rfl
  | n + 1, c, d => by
    let cd : (C.tensor D).Obj := (c, d)
    refine GComplex.Hom.ext (unsuspBarT_ext fun p fg w => ?_)
    rcases p with ⟨c', d'⟩
    let p : (C.tensor D).Obj := (c', d')
    have hcomp_w : (diagTailIso L K n c' d').f ((diagTailIsoInv L K n c' d').f w) = w :=
      LinearMap.congr_fun (congrArg GComplex.Hom.f (diagTailIso_comp_inv L K n c' d')) w
    let v := (diagTailIsoInv L K n c' d').f w
    let inclP := GComplex.sumIncl (fun q : (C.tensor D).Obj =>
      ((C.tensor D).Hom q cd).tensor (unsuspBarT (L.boxtimes K) n q)) p
    let lhs := (diagTailIso L K (n + 1) c d).f ∘ₗ (diagTailIsoInv L K (n + 1) c d).f ∘ₗ inclP
    suffices hfg : lhs ∘ₗ (TensorProduct.mk k _ _).flip w =
        inclP ∘ₗ (TensorProduct.mk k _ _).flip w from LinearMap.congr_fun hfg fg
    refine GComplex.tensor_hom_ext (C.Hom c' c) (D.Hom d' d) fun hf qf hg qg f g _ hg_mem => ?_
    let F : ((unsuspBarT L n c').tensor (unsuspBarT K n d')).V →ₗ[k]
        (unsuspBarT (L.boxtimes K) (n + 1) cd).V :=
      (diagTailIso L K (n + 1) c d).f ∘ₗ
        TensorProduct.map
          (GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) c')
          (GComplex.sumIncl (fun e => (D.Hom e d).tensor (unsuspBarT K n e)) d') ∘ₗ
        (GComplex.middleFour (C.Hom c' c) (D.Hom d' d)
          (unsuspBarT L n c') (unsuspBarT K n d')).f ∘ₗ
        TensorProduct.mk k _ _ (f ⊗ₜ[k] g)
    let G : ((unsuspBarT L n c').tensor (unsuspBarT K n d')).V →ₗ[k]
        (unsuspBarT (L.boxtimes K) (n + 1) cd).V :=
      inclP ∘ₗ TensorProduct.mk k _ _ (f ⊗ₜ[k] g) ∘ₗ (diagTailIso L K n c' d').f
    have hFG : F = G := by
      refine GComplex.tensor_hom_ext _ _ fun ht qt hu qu t u ht_mem _ => ?_
      change (diagTailIso L K (n + 1) c d).f
          (TensorProduct.map _ _ ((GComplex.middleFour _ _ _ _).f
            ((f ⊗ₜ[k] g) ⊗ₜ[k] (t ⊗ₜ[k] u)))) =
        unsuspGen (L.boxtimes K) n cd p (f ⊗ₜ[k] g)
          ((diagTailIso L K n c' d').f (t ⊗ₜ[k] u))
      rw [GComplex.middleFour_tmul _ _ _ _ f u hg_mem ht_mem, map_zsmul, map_zsmul,
        TensorProduct.map_tmul]
      change (Int.negOnePow (hg * ht) : ℤ) • (diagTailIso L K (n + 1) c d).f
          (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u) = _
      rw [diagTailIso_succ L K n c c' d d' f u ht_mem hg_mem, smul_smul, mul_comm ht hg,
        ← Units.val_mul, ← Int.negOnePow_add,
        show hg * ht + hg * ht = 2 * (hg * ht) by ring,
        Int.negOnePow_even _ (even_two_mul _), Units.val_one, one_smul]
    let part (q : (C.tensor D).Obj) :
        GComplex.Hom (((C.tensor D).Hom q cd).tensor (unsuspBarT (L.boxtimes K) n q))
          ((unsuspBarT L (n + 1) c).tensor (unsuspBarT K (n + 1) d)) :=
      (((GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) q.1).tensorMap
        (GComplex.sumInclHom (fun e => (D.Hom e d).tensor (unsuspBarT K n e)) q.2)).comp
        ((GComplex.middleFour (C.Hom q.1 c) (D.Hom q.2 d)
          (unsuspBarT L n q.1) (unsuspBarT K n q.2)).comp
          ((GComplex.Hom.id ((C.Hom q.1 c).tensor (D.Hom q.2 d))).tensorMap
            (diagTailIsoInv L K n q.1 q.2))))
    have hL : lhs ((f ⊗ₜ[k] g) ⊗ₜ[k] w) = F v := by
      have h1 : (diagTailIsoInv L K (n + 1) c d).f (inclP ((f ⊗ₜ[k] g) ⊗ₜ[k] w)) =
          (part p).f ((f ⊗ₜ[k] g) ⊗ₜ[k] w) :=
        GComplex.sumLiftHom_incl part p ((f ⊗ₜ[k] g) ⊗ₜ[k] w)
      change (diagTailIso L K (n + 1) c d).f
          ((diagTailIsoInv L K (n + 1) c d).f (inclP ((f ⊗ₜ[k] g) ⊗ₜ[k] w))) = F v
      rw [h1]
      change (diagTailIso L K (n + 1) c d).f
          (TensorProduct.map _ _ ((GComplex.middleFour _ _ _ _).f
            (TensorProduct.map LinearMap.id (diagTailIsoInv L K n c' d').f
              ((f ⊗ₜ[k] g) ⊗ₜ[k] w)))) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    have hR : G v = inclP ((f ⊗ₜ[k] g) ⊗ₜ[k] w) := by
      dsimp only [G, v]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hcomp_w]
      rfl
    exact hL.trans ((LinearMap.congr_fun hFG v).trans hR)

/-- `diagTailIso` intertwines `unsuspRightTailHom`. -/
theorem diagTailIso_rightTail (P : Bimodule C C) (Q : Bimodule D D)
    (a₀ a₁ : C.Obj) (b₀ b₁ : D.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (d : D.Obj)
      {t : (unsuspBarT (P.left a₁) n c).V} {u : (unsuspBarT (Q.left b₁) n d).V}
      {f : (C.Hom a₀ a₁).V} {g : (D.Hom b₀ b₁).V} {hu qu hf qf : ℤ},
      u ∈ (unsuspBarT (Q.left b₁) n d).deg hu qu → f ∈ (C.Hom a₀ a₁).deg hf qf →
      (unsuspRightTailHom (P.boxtimes Q) (a₀, b₀) (a₁, b₁) n (c, d)).f
          ((diagTailIso (P.left a₁) (Q.left b₁) n c d).f (t ⊗ₜ[k] u) ⊗ₜ[k] (f ⊗ₜ[k] g)) =
        (Int.negOnePow (hu * hf) : ℤ) •
          (diagTailIso (P.left a₀) (Q.left b₀) n c d).f
            ((unsuspRightTailHom P a₀ a₁ n c).f (t ⊗ₜ[k] f) ⊗ₜ[k]
              (unsuspRightTailHom Q b₀ b₁ n d).f (u ⊗ₜ[k] g))
  | 0, c, d, x, y, f, g, hy, qy, hf, qf, hy_mem, hf_mem =>
    boxtimesRightActHom_tmul (P.right c) (Q.right d) (a₀, b₀) (a₁, b₁) x g hy_mem hf_mem
  | n + 1, c, d, t, u, f, g, hu, qu, hf, qf, hu_mem, hf_mem => by
    let lhs : (unsuspBarT (P.left a₁) (n + 1) c).V →ₗ[k]
        (unsuspBarT (Q.left b₁) (n + 1) d).V →ₗ[k]
        (unsuspBarT ((P.boxtimes Q).left (a₀, b₀)) (n + 1) (c, d)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((unsuspRightTailHom (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (n + 1) (c, d)).f ∘ₗ
          (TensorProduct.mk k _ _).flip (f ⊗ₜ[k] g) ∘ₗ
          (diagTailIso (P.left a₁) (Q.left b₁) (n + 1) c d).f)
    let rhs : (unsuspBarT (P.left a₁) (n + 1) c).V →ₗ[k]
        (unsuspBarT (Q.left b₁) (n + 1) d).V →ₗ[k]
        (unsuspBarT ((P.boxtimes Q).left (a₀, b₀)) (n + 1) (c, d)).V :=
      LinearMap.compr₂ (TensorProduct.mk k _ _)
        ((diagTailIso (P.left a₀) (Q.left b₀) (n + 1) c d).f ∘ₗ
          TensorProduct.map
            ((unsuspRightTailHom P a₀ a₁ (n + 1) c).f ∘ₗ (TensorProduct.mk k _ _).flip f)
            ((unsuspRightTailHom Q b₀ b₁ (n + 1) d).f ∘ₗ (TensorProduct.mk k _ _).flip g))
    suffices h : u ∈ LinearMap.eqLocus (lhs t) (((Int.negOnePow (hu * hf) : ℤ) : k) • rhs t) by
      exact h.trans (Int.cast_smul_eq_zsmul k _ _)
    refine (GComplex.sum_deg_le (A := fun d' => (D.Hom d' d).tensor (unsuspBarT (Q.left b₁) n d'))
      fun d' z hz => ?_) hu_mem
    refine (GComplex.tensorDeg_le (D.Hom d' d) (unsuspBarT (Q.left b₁) n d')
      (S := (LinearMap.eqLocus (lhs t) (((Int.negOnePow (hu * hf) : ℤ) : k) • rhs t)).comap
        (GComplex.sumIncl (fun e => (D.Hom e d).tensor (unsuspBarT (Q.left b₁) n e)) d'))
      fun hg₁ qg₁ g₁ u₁ hg₁_mem hu₁_mem => ?_) hz
    let lhs₁ := lhs.flip (unsuspGen (Q.left b₁) n d d' g₁ u₁)
    let rhs₁ := ((Int.negOnePow (hu * hf) : ℤ) : k) •
      rhs.flip (unsuspGen (Q.left b₁) n d d' g₁ u₁)
    suffices h1 : lhs₁ = rhs₁ from LinearMap.congr_fun h1 t
    refine unsuspBarT_hom_ext fun c' hf₁ qf₁ ht₁ qt₁ f₁ t₁ _ ht₁_mem => ?_
    have ht₁f : (unsuspRightTailHom P a₀ a₁ n c').f (t₁ ⊗ₜ[k] f) ∈
        (unsuspBarT (P.left a₀) n c').deg (ht₁ + hf) (qt₁ + qf) :=
      (unsuspRightTailHom P a₀ a₁ n c').deg_le _ _
        (GComplex.tmul_mem_tensorDeg _ _ ht₁_mem hf_mem rfl rfl)
    let a₀b₀ : (C.tensor D).Obj := (a₀, b₀)
    let a₁b₁ : (C.tensor D).Obj := (a₁, b₁)
    let cd : (C.tensor D).Obj := (c, d)
    let cd' : (C.tensor D).Obj := (c', d')
    change (unsuspRightTailHom (P.boxtimes Q) a₀b₀ a₁b₁ (n + 1) cd).f
        ((diagTailIso (P.left a₁) (Q.left b₁) (n + 1) c d).f
          (unsuspGen (P.left a₁) n c c' f₁ t₁ ⊗ₜ[k]
            unsuspGen (Q.left b₁) n d d' g₁ u₁) ⊗ₜ[k] (f ⊗ₜ[k] g)) =
      ((Int.negOnePow (hu * hf) : ℤ) : k) •
        (diagTailIso (P.left a₀) (Q.left b₀) (n + 1) c d).f
          ((unsuspRightTailHom P a₀ a₁ (n + 1) c).f
              (unsuspGen (P.left a₁) n c c' f₁ t₁ ⊗ₜ[k] f) ⊗ₜ[k]
            (unsuspRightTailHom Q b₀ b₁ (n + 1) d).f
              (unsuspGen (Q.left b₁) n d d' g₁ u₁ ⊗ₜ[k] g))
    rw [Int.cast_smul_eq_zsmul, diagTailIso_succ _ _ n c c' d d' f₁ u₁ ht₁_mem hg₁_mem,
      zsmul_tmul', map_zsmul]
    change (Int.negOnePow (ht₁ * hg₁) : ℤ) •
        (unsuspRightTailHom (P.boxtimes Q) a₀b₀ a₁b₁ (n + 1) cd).f
          (unsuspGen ((P.boxtimes Q).left a₁b₁) n cd cd' (f₁ ⊗ₜ[k] g₁)
            ((diagTailIso (P.left a₁) (Q.left b₁) n c' d').f (t₁ ⊗ₜ[k] u₁)) ⊗ₜ[k] (f ⊗ₜ[k] g)) = _
    rw [unsuspRightTailHom_succ, unsuspRightTailHom_succ, unsuspRightTailHom_succ,
      diagTailIso_succ _ _ n c c' d d' f₁ _ ht₁f hg₁_mem,
      diagTailIso_rightTail P Q a₀ a₁ b₀ b₁ n c' d' hu₁_mem hf_mem,
      unsuspGen_zsmul_right, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    have hexp : ht₁ * hg₁ + (hu - hg₁) * hf = hu * hf + (ht₁ + hf) * hg₁ + 2 * (-(hg₁ * hf)) := by
      ring
    rw [negOnePow_congr_even' _ _ _ hexp]
    rfl

/-- `diagTailIso` intertwines `barFaceUnsusp`. -/
theorem diagTailIso_barFace (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (n : ℕ) (idx : Fin (n + 1)) (c : C.Obj) (d : D.Obj),
      (barFaceUnsusp (L.boxtimes K) n idx (c, d)).comp (diagTailIso L K (n + 1) c d) =
        (diagTailIso L K n c d).comp
          ((barFaceUnsusp L n idx c).tensorMap (barFaceUnsusp K n idx d))
  | 0, ⟨0, _⟩, c, d => by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((barFaceUnsusp (L.boxtimes K) 0 0 (c, d)).comp (diagTailIso L K 1 c d)).f
    let r := ((diagTailIso L K 0 c d).comp
      ((barFaceUnsusp L 0 0 c).tensorMap (barFaceUnsusp K 0 0 d))).f
    suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = r ∘ₗ (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h1 x
    refine unsuspBarT_hom_ext fun c' hf qf hu qu f u _ hu_mem => ?_
    suffices h2 : l ∘ₗ TensorProduct.mk k _ _ (unsuspGen L 0 c c' f u) =
        r ∘ₗ TensorProduct.mk k _ _ (unsuspGen L 0 c c' f u) from LinearMap.congr_fun h2 y
    refine unsuspBarT_hom_ext fun d' hg qg hv qv g v hg_mem _ => ?_
    change (barFaceUnsusp (L.boxtimes K) 0 0 (c, d)).f ((diagTailIso L K 1 c d).f
        (unsuspGen L 0 c c' f u ⊗ₜ[k] unsuspGen K 0 d d' g v)) =
      TensorProduct.map (barFaceUnsusp L 0 0 c).f (barFaceUnsusp K 0 0 d).f
        (unsuspGen L 0 c c' f u ⊗ₜ[k] unsuspGen K 0 d d' g v)
    rw [diagTailIso_succ L K 0 c c' d d' f v hu_mem hg_mem, map_zsmul, barFaceUnsusp_zero,
      diagTailIso_zero, TensorProduct.map_tmul, barFaceUnsusp_zero, barFaceUnsusp_zero]
    change (Int.negOnePow (hu * hg) : ℤ) •
        (boxtimesActHom L K (c', d') (c, d)).f ((f ⊗ₜ[k] g) ⊗ₜ[k] (u ⊗ₜ[k] v)) = _
    rw [boxtimesActHom_tmul L K (c', d') (c, d) f v hg_mem hu_mem, smul_smul,
      mul_comm hg hu, ← Units.val_mul, ← Int.negOnePow_add,
      show hu * hg + hu * hg = 2 * (hu * hg) by ring,
      Int.negOnePow_even _ (even_two_mul _), Units.val_one, one_smul]
  | n + 1, ⟨0, _⟩, c, d => by
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((barFaceUnsusp (L.boxtimes K) (n + 1) 0 (c, d)).comp
      (diagTailIso L K (n + 2) c d)).f
    let r := ((diagTailIso L K (n + 1) c d).comp
      ((barFaceUnsusp L (n + 1) 0 c).tensorMap (barFaceUnsusp K (n + 1) 0 d))).f
    suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = r ∘ₗ (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h1 x
    refine unsuspBarT_ext fun c₁ f₁ t₁ => ?_
    let l1 := l ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ
      GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L (n + 1) e)) c₁ ∘ₗ
      TensorProduct.mk k _ _ f₁
    let r1 := r ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ
      GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L (n + 1) e)) c₁ ∘ₗ
      TensorProduct.mk k _ _ f₁
    suffices h2 : l1 = r1 from LinearMap.congr_fun h2 t₁
    refine unsuspBarT_hom_ext fun c₂ hf₂ qf₂ hu₁ qu₁ f₂ u₁ hf₂_mem hu₁_mem => ?_
    let lhs_u := unsuspGen L (n + 1) c c₁ f₁ (unsuspGen L n c₁ c₂ f₂ u₁)
    suffices h3 : l ∘ₗ TensorProduct.mk k _ _ lhs_u = r ∘ₗ TensorProduct.mk k _ _ lhs_u from
      LinearMap.congr_fun h3 y
    refine unsuspBarT_hom_ext fun d₁ hg₁ qg₁ ht₂ qt₂ g₁ t₂ hg₁_mem _ => ?_
    let l2 := l ∘ₗ TensorProduct.mk k _ _ lhs_u ∘ₗ
      GComplex.sumIncl (fun e => (D.Hom e d).tensor (unsuspBarT K (n + 1) e)) d₁ ∘ₗ
      TensorProduct.mk k _ _ g₁
    let r2 := r ∘ₗ TensorProduct.mk k _ _ lhs_u ∘ₗ
      GComplex.sumIncl (fun e => (D.Hom e d).tensor (unsuspBarT K (n + 1) e)) d₁ ∘ₗ
      TensorProduct.mk k _ _ g₁
    suffices h4 : l2 = r2 from LinearMap.congr_fun h4 t₂
    refine unsuspBarT_hom_ext fun d₂ hg₂ qg₂ hu₂ qu₂ g₂ u₂ hg₂_mem _ => ?_
    have hf₂u₁ : unsuspGen L n c₁ c₂ f₂ u₁ ∈
        (unsuspBarT L (n + 1) c₁).deg (hf₂ + hu₁) (qf₂ + qu₁) :=
      unsuspGen_mem _ _ _ _ hf₂_mem hu₁_mem rfl rfl
    have hg₁₂ : (D.comp d₂ d₁ d).f (g₁ ⊗ₜ[k] g₂) ∈ (D.Hom d₂ d).deg (hg₁ + hg₂) (qg₁ + qg₂) :=
      (D.comp d₂ d₁ d).deg_le _ _ (GComplex.tmul_mem_tensorDeg _ _ hg₁_mem hg₂_mem rfl rfl)
    change (barFaceUnsusp (L.boxtimes K) (n + 1) 0 (c, d)).f
        ((diagTailIso L K (n + 2) c d).f
          (unsuspGen L (n + 1) c c₁ f₁ (unsuspGen L n c₁ c₂ f₂ u₁) ⊗ₜ[k]
            unsuspGen K (n + 1) d d₁ g₁ (unsuspGen K n d₁ d₂ g₂ u₂))) =
      (diagTailIso L K (n + 1) c d).f
        (TensorProduct.map (barFaceUnsusp L (n + 1) 0 c).f (barFaceUnsusp K (n + 1) 0 d).f
          (unsuspGen L (n + 1) c c₁ f₁ (unsuspGen L n c₁ c₂ f₂ u₁) ⊗ₜ[k]
            unsuspGen K (n + 1) d d₁ g₁ (unsuspGen K n d₁ d₂ g₂ u₂)))
    rw [diagTailIso_succ L K (n + 1) c c₁ d d₁ f₁ _ hf₂u₁ hg₁_mem,
      diagTailIso_succ L K n c₁ c₂ d₁ d₂ f₂ u₂ hu₁_mem hg₂_mem,
      unsuspGen_zsmul_right, map_zsmul, map_zsmul, barFaceUnsusp_succ_zero,
      TensorProduct.map_tmul, barFaceUnsusp_succ_zero, barFaceUnsusp_succ_zero,
      diagTailIso_succ L K n c c₂ d d₂ _ u₂ hu₁_mem hg₁₂]
    change (Int.negOnePow ((hf₂ + hu₁) * hg₁) : ℤ) • (Int.negOnePow (hu₁ * hg₂) : ℤ) •
        unsuspGen (L.boxtimes K) n ((c, d) : (C.tensor D).Obj) ((c₂, d₂) : (C.tensor D).Obj)
          ((tensorCompHom C D (c₂, d₂) (c₁, d₁) (c, d)).f ((f₁ ⊗ₜ[k] g₁) ⊗ₜ[k] (f₂ ⊗ₜ[k] g₂)))
          ((diagTailIso L K n c₂ d₂).f (u₁ ⊗ₜ[k] u₂)) = _
    rw [tensorCompHom_tmul C D (c₂, d₂) (c₁, d₁) (c, d) f₁ g₂ hg₁_mem hf₂_mem,
      unsuspGen_zsmul_left, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    have hexp : (hf₂ + hu₁) * hg₁ + hu₁ * hg₂ + hg₁ * hf₂ =
        hu₁ * (hg₁ + hg₂) + 2 * (hg₁ * hf₂) := by ring
    rw [negOnePow_congr_even' _ _ _ hexp]
  | n + 1, ⟨m + 1, hm⟩, c, d => by
    let m' : Fin (n + 1) := ⟨m, by omega⟩
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((barFaceUnsusp (L.boxtimes K) (n + 1) m'.succ (c, d)).comp
      (diagTailIso L K (n + 2) c d)).f
    let r := ((diagTailIso L K (n + 1) c d).comp
      ((barFaceUnsusp L (n + 1) m'.succ c).tensorMap (barFaceUnsusp K (n + 1) m'.succ d))).f
    suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = r ∘ₗ (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h1 x
    refine unsuspBarT_hom_ext fun c' hf qf ht qt f t _ ht_mem => ?_
    suffices h2 : l ∘ₗ TensorProduct.mk k _ _ (unsuspGen L (n + 1) c c' f t) =
        r ∘ₗ TensorProduct.mk k _ _ (unsuspGen L (n + 1) c c' f t) from LinearMap.congr_fun h2 y
    refine unsuspBarT_hom_ext fun d' hg qg hu qu g u hg_mem _ => ?_
    have hdt : (barFaceUnsusp L n m' c').f t ∈ (unsuspBarT L n c').deg ht qt :=
      (barFaceUnsusp L n m' c').deg_le _ _ ht_mem
    change (barFaceUnsusp (L.boxtimes K) (n + 1) m'.succ (c, d)).f
        ((diagTailIso L K (n + 2) c d).f
          (unsuspGen L (n + 1) c c' f t ⊗ₜ[k] unsuspGen K (n + 1) d d' g u)) =
      (diagTailIso L K (n + 1) c d).f
        (TensorProduct.map (barFaceUnsusp L (n + 1) m'.succ c).f
          (barFaceUnsusp K (n + 1) m'.succ d).f
          (unsuspGen L (n + 1) c c' f t ⊗ₜ[k] unsuspGen K (n + 1) d d' g u))
    rw [diagTailIso_succ L K (n + 1) c c' d d' f u ht_mem hg_mem, map_zsmul,
      barFaceUnsusp_succ_succ, TensorProduct.map_tmul, barFaceUnsusp_succ_succ,
      barFaceUnsusp_succ_succ, diagTailIso_succ L K n c c' d d' f _ hdt hg_mem]
    have hrec := LinearMap.congr_fun
      (congrArg GComplex.Hom.f (diagTailIso_barFace L K n m' c' d')) (t ⊗ₜ[k] u)
    change (barFaceUnsusp (L.boxtimes K) n m' (c', d')).f
        ((diagTailIso L K (n + 1) c' d').f (t ⊗ₜ[k] u)) =
      (diagTailIso L K n c' d').f
        (TensorProduct.map (barFaceUnsusp L n m' c').f (barFaceUnsusp K n m' d').f
          (t ⊗ₜ[k] u)) at hrec
    rw [TensorProduct.map_tmul] at hrec
    rw [hrec]

/-- `diagTailIso` intertwines `barDegenUnsusp`. -/
theorem diagTailIso_barDegen (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (c : C.Obj) (d : D.Obj),
      (barDegenUnsusp (L.boxtimes K) n j (c, d)).comp (diagTailIso L K n c d) =
        (diagTailIso L K (n + 1) c d).comp
          ((barDegenUnsusp L n j c).tensorMap (barDegenUnsusp K n j d))
  | n, ⟨0, _⟩, c, d => by
    refine GComplex.Hom.ext (GComplex.tensor_hom_ext _ _ fun ht qt hu qu t u ht_mem _ => ?_)
    change (barDegenUnsusp (L.boxtimes K) n 0 (c, d)).f ((diagTailIso L K n c d).f (t ⊗ₜ[k] u)) =
      (diagTailIso L K (n + 1) c d).f
        (TensorProduct.map (barDegenUnsusp L n 0 c).f (barDegenUnsusp K n 0 d).f (t ⊗ₜ[k] u))
    rw [barDegenUnsusp_zero, TensorProduct.map_tmul, barDegenUnsusp_zero, barDegenUnsusp_zero,
      diagTailIso_succ L K n c c d d (C.id c) u ht_mem (D.id_deg d)]
    simp; rfl
  | n + 1, ⟨j + 1, hj⟩, c, d => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((barDegenUnsusp (L.boxtimes K) (n + 1) j'.succ (c, d)).comp
      (diagTailIso L K (n + 1) c d)).f
    let r := ((diagTailIso L K (n + 2) c d).comp
      ((barDegenUnsusp L (n + 1) j'.succ c).tensorMap
        (barDegenUnsusp K (n + 1) j'.succ d))).f
    suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = r ∘ₗ (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h1 x
    refine unsuspBarT_hom_ext fun c' hf qf ht qt f t _ ht_mem => ?_
    suffices h2 : l ∘ₗ TensorProduct.mk k _ _ (unsuspGen L n c c' f t) =
        r ∘ₗ TensorProduct.mk k _ _ (unsuspGen L n c c' f t) from LinearMap.congr_fun h2 y
    refine unsuspBarT_hom_ext fun d' hg qg hu qu g u hg_mem _ => ?_
    have hdt : (barDegenUnsusp L n j' c').f t ∈ (unsuspBarT L (n + 1) c').deg ht qt :=
      (barDegenUnsusp L n j' c').deg_le _ _ ht_mem
    change (barDegenUnsusp (L.boxtimes K) (n + 1) j'.succ (c, d)).f
        ((diagTailIso L K (n + 1) c d).f
          (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u)) =
      (diagTailIso L K (n + 2) c d).f
        (TensorProduct.map (barDegenUnsusp L (n + 1) j'.succ c).f
          (barDegenUnsusp K (n + 1) j'.succ d).f
          (unsuspGen L n c c' f t ⊗ₜ[k] unsuspGen K n d d' g u))
    rw [diagTailIso_succ L K n c c' d d' f u ht_mem hg_mem, map_zsmul,
      barDegenUnsusp_succ, TensorProduct.map_tmul, barDegenUnsusp_succ, barDegenUnsusp_succ,
      diagTailIso_succ L K (n + 1) c c' d d' f _ hdt hg_mem]
    have hrec := LinearMap.congr_fun
      (congrArg GComplex.Hom.f (diagTailIso_barDegen L K n j' c' d')) (t ⊗ₜ[k] u)
    change (barDegenUnsusp (L.boxtimes K) n j' (c', d')).f
        ((diagTailIso L K n c' d').f (t ⊗ₜ[k] u)) =
      (diagTailIso L K (n + 1) c' d').f
        (TensorProduct.map (barDegenUnsusp L n j' c').f (barDegenUnsusp K n j' d').f
          (t ⊗ₜ[k] u)) at hrec
    rw [TensorProduct.map_tmul] at hrec
    rw [hrec]

/-- Levelwise diagonal-product isomorphism on cyclic layers. -/
def diagLayerIso (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ) :
    GComplex.Hom ((unsuspLayer P n).tensor (unsuspLayer Q n))
      (unsuspLayer (P.boxtimes Q) n) :=
  GComplex.tensorSumLiftHom
    (fun a => unsuspBarT (P.left a) n a)
    (fun b => unsuspBarT (Q.left b) n b)
    fun a b =>
      (GComplex.sumInclHom
        (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) n p)
        ((a, b) : (C.tensor D).Obj)).comp
        (diagTailIso (P.left a) (Q.left b) n a b)

/-- Inverse levelwise diagonal-product isomorphism on cyclic layers. -/
def diagLayerIsoInv (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ) :
    GComplex.Hom (unsuspLayer (P.boxtimes Q) n)
      ((unsuspLayer P n).tensor (unsuspLayer Q n)) :=
  GComplex.sumLiftHom fun p : (C.tensor D).Obj =>
    ((GComplex.sumInclHom (fun a => unsuspBarT (P.left a) n a) p.1).tensorMap
      (GComplex.sumInclHom (fun b => unsuspBarT (Q.left b) n b) p.2)).comp
      (diagTailIsoInv (P.left p.1) (Q.left p.2) n p.1 p.2)

theorem diagLayerIso_incl (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ)
    (a : C.Obj) (b : D.Obj)
    (t : (unsuspBarT (P.left a) n a).V) (u : (unsuspBarT (Q.left b) n b).V) :
    (diagLayerIso P Q n).f
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a t ⊗ₜ[k]
          GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b u) =
      GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) n p)
        ((a, b) : (C.tensor D).Obj)
        ((diagTailIso (P.left a) (Q.left b) n a b).f (t ⊗ₜ[k] u)) :=
  GComplex.tensorSumLiftHom_incl
    (fun c => unsuspBarT (P.left c) n c) (fun d => unsuspBarT (Q.left d) n d)
    (fun c d =>
      (GComplex.sumInclHom
        (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) n p)
        ((c, d) : (C.tensor D).Obj)).comp
        (diagTailIso (P.left c) (Q.left d) n c d)) a b t u

theorem diagLayerIsoInv_incl (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ)
    (p : (C.tensor D).Obj) (w : (unsuspBarT ((P.boxtimes Q).left p) n p).V) :
    (diagLayerIsoInv P Q n).f
        (GComplex.sumIncl (fun q : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left q) n q)
          p w) =
      TensorProduct.map
        (GComplex.sumIncl (fun a => unsuspBarT (P.left a) n a) p.1)
        (GComplex.sumIncl (fun b => unsuspBarT (Q.left b) n b) p.2)
        ((diagTailIsoInv (P.left p.1) (Q.left p.2) n p.1 p.2).f w) :=
  GComplex.sumLiftHom_incl
    (fun q : (C.tensor D).Obj =>
      ((GComplex.sumInclHom (fun a => unsuspBarT (P.left a) n a) q.1).tensorMap
        (GComplex.sumInclHom (fun b => unsuspBarT (Q.left b) n b) q.2)).comp
        (diagTailIsoInv (P.left q.1) (Q.left q.2) n q.1 q.2)) p w

theorem diagLayerIso_comp_inv (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ) :
    (diagLayerIso P Q n).comp (diagLayerIsoInv P Q n) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (GComplex.sum_ext
    (A := fun q : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left q) n q) fun p w => ?_)
  rcases p with ⟨a, b⟩
  let p : (C.tensor D).Obj := (a, b)
  change (diagLayerIso P Q n).f ((diagLayerIsoInv P Q n).f
      (GComplex.sumIncl (fun q : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left q) n q)
        p w)) = _
  rw [diagLayerIsoInv_incl]
  let z := (diagTailIsoInv (P.left a) (Q.left b) n a b).f w
  have hmap : (diagLayerIso P Q n).f (TensorProduct.map
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a)
      (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b) z) =
      GComplex.sumIncl (fun q : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left q) n q) p
        ((diagTailIso (P.left a) (Q.left b) n a b).f z) := by
    let F := (diagLayerIso P Q n).f ∘ₗ TensorProduct.map
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a)
      (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b)
    let G := GComplex.sumIncl (fun q : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left q) n q) p
      ∘ₗ (diagTailIso (P.left a) (Q.left b) n a b).f
    suffices h : F = G from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun t u => ?_
    change (diagLayerIso P Q n).f
      (TensorProduct.map
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a)
        (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b) (t ⊗ₜ[k] u)) = _
    rw [TensorProduct.map_tmul]
    exact diagLayerIso_incl P Q n a b t u
  rw [hmap]
  dsimp only [z]
  rw [show (diagTailIso (P.left a) (Q.left b) n a b).f
      ((diagTailIsoInv (P.left a) (Q.left b) n a b).f w) = w from
    LinearMap.congr_fun (congrArg GComplex.Hom.f
      (diagTailIso_comp_inv (P.left a) (Q.left b) n a b)) w]
  rfl

theorem diagLayerIsoInv_comp (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ) :
    (diagLayerIsoInv P Q n).comp (diagLayerIso P Q n) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  let l := ((diagLayerIsoInv P Q n).comp (diagLayerIso P Q n)).f
  suffices h : l ∘ₗ (TensorProduct.mk k _ _).flip y = (TensorProduct.mk k _ _).flip y from
    LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun c => unsuspBarT (P.left c) n c) fun a t => ?_
  let inclA : (unsuspLayer P n).V := GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a t
  suffices h' : l ∘ₗ TensorProduct.mk k _ _ inclA = TensorProduct.mk k _ _ inclA from
    LinearMap.congr_fun h' y
  refine GComplex.sum_ext (A := fun d => unsuspBarT (Q.left d) n d) fun b u => ?_
  change (diagLayerIsoInv P Q n).f ((diagLayerIso P Q n).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a t ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b u)) =
    GComplex.sumIncl (fun c => unsuspBarT (P.left c) n c) a t ⊗ₜ[k]
      GComplex.sumIncl (fun d => unsuspBarT (Q.left d) n d) b u
  rw [diagLayerIso_incl, diagLayerIsoInv_incl,
    show (diagTailIsoInv (P.left a) (Q.left b) n a b).f
        ((diagTailIso (P.left a) (Q.left b) n a b).f (t ⊗ₜ[k] u)) = t ⊗ₜ[k] u from
      LinearMap.congr_fun (congrArg GComplex.Hom.f
        (diagTailIsoInv_comp (P.left a) (Q.left b) n a b)) (t ⊗ₜ[k] u),
    TensorProduct.map_tmul]

/-- `diagLayerIso` commutes with the cyclic face `∂_0`. -/
private theorem diagLayerIso_faceZero (P : Bimodule C C) (Q : Bimodule D D) (n : ℕ) :
    (cyclicFace (P.boxtimes Q) n 0).comp (diagLayerIso P Q (n + 1)) =
      (diagLayerIso P Q n).comp ((cyclicFace P n 0).tensorMap (cyclicFace Q n 0)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
  let l := ((cyclicFace (P.boxtimes Q) n 0).comp (diagLayerIso P Q (n + 1))).f
  let r := ((diagLayerIso P Q n).comp ((cyclicFace P n 0).tensorMap (cyclicFace Q n 0))).f
  suffices h1 : l ∘ₗ (TensorProduct.mk k _ _).flip y = r ∘ₗ (TensorProduct.mk k _ _).flip y from
    LinearMap.congr_fun h1 x
  refine GComplex.sum_ext (A := fun c => unsuspBarT (P.left c) (n + 1) c) fun a z₁ => ?_
  suffices h2 : l ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ
        GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a =
      r ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ
        GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a from
    LinearMap.congr_fun h2 z₁
  refine unsuspBarT_hom_ext fun a' hf qf ht qt f t hf_mem ht_mem => ?_
  let lhs_x : (unsuspLayer P (n + 1)).V :=
    GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a
      (unsuspGen (P.left a) n a a' f t)
  suffices h3 : l ∘ₗ TensorProduct.mk k _ _ lhs_x = r ∘ₗ TensorProduct.mk k _ _ lhs_x from
    LinearMap.congr_fun h3 y
  refine GComplex.sum_ext (A := fun d => unsuspBarT (Q.left d) (n + 1) d) fun b z₂ => ?_
  suffices h4 : l ∘ₗ TensorProduct.mk k _ _ lhs_x ∘ₗ
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b =
      r ∘ₗ TensorProduct.mk k _ _ lhs_x ∘ₗ
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b from
    LinearMap.congr_fun h4 z₂
  refine unsuspBarT_hom_ext fun b' hg qg hu qu g u hg_mem hu_mem => ?_
  have hfg : f ⊗ₜ[k] g ∈ ((C.tensor D).Hom (a', b') (a, b)).deg (hf + hg) (qf + qg) :=
    GComplex.tmul_mem_tensorDeg _ _ hf_mem hg_mem rfl rfl
  have htu : (diagTailIso (P.left a) (Q.left b) n a' b').f (t ⊗ₜ[k] u) ∈
      (unsuspBarT ((P.boxtimes Q).left (a, b)) n (a', b')).deg (ht + hu) (qt + qu) :=
    (diagTailIso (P.left a) (Q.left b) n a' b').deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ ht_mem hu_mem rfl rfl)
  change (cyclicFaceZero (P.boxtimes Q) n).f ((diagLayerIso P Q (n + 1)).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a
          (unsuspGen (P.left a) n a a' f t) ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b
          (unsuspGen (Q.left b) n b b' g u))) =
    (diagLayerIso P Q n).f (TensorProduct.map (cyclicFaceZero P n).f (cyclicFaceZero Q n).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a
          (unsuspGen (P.left a) n a a' f t) ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b
          (unsuspGen (Q.left b) n b b' g u)))
  let ab : (C.tensor D).Obj := (a, b)
  let ab' : (C.tensor D).Obj := (a', b')
  have hL : (cyclicFaceZero (P.boxtimes Q) n).f ((diagLayerIso P Q (n + 1)).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a
          (unsuspGen (P.left a) n a a' f t) ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b
          (unsuspGen (Q.left b) n b b' g u))) =
      (Int.negOnePow (ht * hg + (hf + hg) * (ht + hu) + hu * hf) : ℤ) •
        GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) n p) ab'
          ((diagTailIso (P.left a') (Q.left b') n a' b').f
            ((unsuspRightTailHom P a' a n a').f (t ⊗ₜ[k] f) ⊗ₜ[k]
              (unsuspRightTailHom Q b' b n b').f (u ⊗ₜ[k] g))) := by
    rw [diagLayerIso_incl, diagTailIso_succ _ _ n a a' b b' f u ht_mem hg_mem,
      map_zsmul, map_zsmul]
    change (Int.negOnePow (ht * hg) : ℤ) • (cyclicFaceZero (P.boxtimes Q) n).f
        (GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) (n + 1) p)
          ab (unsuspGen ((P.boxtimes Q).left ab) n ab ab' (f ⊗ₜ[k] g)
            ((diagTailIso (P.left a) (Q.left b) n a' b').f (t ⊗ₜ[k] u)))) = _
    rw [cyclicFaceZero_gen, unsuspRotateHom_tmul (P.boxtimes Q) n ab ab' hfg htu,
      diagTailIso_rightTail P Q a' a b' b n a' b' hu_mem hf_mem,
      map_zsmul, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hR : (diagLayerIso P Q n).f (TensorProduct.map (cyclicFaceZero P n).f (cyclicFaceZero Q n).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (n + 1) c) a
          (unsuspGen (P.left a) n a a' f t) ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (n + 1) d) b
          (unsuspGen (Q.left b) n b b' g u))) =
      (Int.negOnePow (hf * ht + hg * hu) : ℤ) •
        GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) n p) ab'
          ((diagTailIso (P.left a') (Q.left b') n a' b').f
            ((unsuspRightTailHom P a' a n a').f (t ⊗ₜ[k] f) ⊗ₜ[k]
              (unsuspRightTailHom Q b' b n b').f (u ⊗ₜ[k] g))) := by
    rw [TensorProduct.map_tmul, cyclicFaceZero_gen, cyclicFaceZero_gen,
      unsuspRotateHom_tmul P n a a' hf_mem ht_mem,
      unsuspRotateHom_tmul Q n b b' hg_mem hu_mem,
      map_zsmul, map_zsmul, zsmul_tmul', tmul_zsmul',
      map_zsmul, map_zsmul, diagLayerIso_incl, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [hL, hR]
  have hexp : ht * hg + (hf + hg) * (ht + hu) + hu * hf =
      hf * ht + hg * hu + 2 * (hg * ht + hf * hu) := by ring
  rw [negOnePow_congr_even' _ _ _ hexp]

/-- `diagLayerIso` is natural in all simplex morphisms `α : SimplexHom m n`. -/
theorem diagLayerIso_natural (P : Bimodule C C) (Q : Bimodule D D) {m n : ℕ}
    (α : SimplexHom m n) :
    ((cyclicSimplicial (P.boxtimes Q)).map α).comp (diagLayerIso P Q n) =
      (diagLayerIso P Q m).comp
        ((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).map α) := by
  refine simplicial_natural_of_face_degen
    (diagProd (cyclicSimplicial P) (cyclicSimplicial Q))
    (cyclicSimplicial (P.boxtimes Q)) (diagLayerIso P Q) ?_ ?_ α
  · intro r i
    change ((cyclicSimplicial (P.boxtimes Q)).map (SimplexHom.coface r i)).comp
        (diagLayerIso P Q (r + 1)) =
      (diagLayerIso P Q r).comp
        (((cyclicSimplicial P).map (SimplexHom.coface r i)).tensorMap
          ((cyclicSimplicial Q).map (SimplexHom.coface r i)))
    rw [cyclicSimplicial_coface, cyclicSimplicial_coface, cyclicSimplicial_coface]
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact diagLayerIso_faceZero P Q r
    | succ idx =>
      let fk : Fin (r + 1) := ⟨idx, by omega⟩
      refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
      let l := ((cyclicFace (P.boxtimes Q) r fk.succ).comp (diagLayerIso P Q (r + 1))).f
      let rh := ((diagLayerIso P Q r).comp
        ((cyclicFace P r fk.succ).tensorMap (cyclicFace Q r fk.succ))).f
      suffices h : l ∘ₗ (TensorProduct.mk k _ _).flip y = rh ∘ₗ (TensorProduct.mk k _ _).flip y from
        LinearMap.congr_fun h x
      refine GComplex.sum_ext (A := fun a => unsuspBarT (P.left a) (r + 1) a) fun a t => ?_
      let inclA : (unsuspLayer P (r + 1)).V :=
        GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + 1) c) a t
      suffices h' : l ∘ₗ TensorProduct.mk k _ _ inclA = rh ∘ₗ TensorProduct.mk k _ _ inclA from
        LinearMap.congr_fun h' y
      refine GComplex.sum_ext (A := fun b => unsuspBarT (Q.left b) (r + 1) b) fun b u => ?_
      change (cyclicFace (P.boxtimes Q) r fk.succ).f ((diagLayerIso P Q (r + 1)).f
          (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + 1) c) a t ⊗ₜ[k]
            GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + 1) d) b u)) =
        (diagLayerIso P Q r).f (TensorProduct.map
          (cyclicFace P r fk.succ).f (cyclicFace Q r fk.succ).f
          (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + 1) c) a t ⊗ₜ[k]
            GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + 1) d) b u))
      rw [diagLayerIso_incl, cyclicFace_succ_incl, TensorProduct.map_tmul,
        cyclicFace_succ_incl, cyclicFace_succ_incl, diagLayerIso_incl]
      have hrec := LinearMap.congr_fun
        (congrArg GComplex.Hom.f (diagTailIso_barFace (P.left a) (Q.left b) r fk a b))
        (t ⊗ₜ[k] u)
      change (barFaceUnsusp ((P.boxtimes Q).left (a, b)) r fk (a, b)).f
          ((diagTailIso (P.left a) (Q.left b) (r + 1) a b).f (t ⊗ₜ[k] u)) =
        (diagTailIso (P.left a) (Q.left b) r a b).f
          (TensorProduct.map (barFaceUnsusp (P.left a) r fk a).f
            (barFaceUnsusp (Q.left b) r fk b).f (t ⊗ₜ[k] u)) at hrec
      rw [TensorProduct.map_tmul] at hrec
      rw [hrec]
  · intro r j
    change ((cyclicSimplicial (P.boxtimes Q)).map (SimplexHom.codegen r j)).comp
        (diagLayerIso P Q r) =
      (diagLayerIso P Q (r + 1)).comp
        (((cyclicSimplicial P).map (SimplexHom.codegen r j)).tensorMap
          ((cyclicSimplicial Q).map (SimplexHom.codegen r j)))
    rw [cyclicSimplicial_codegen, cyclicSimplicial_codegen, cyclicSimplicial_codegen]
    refine GComplex.Hom.ext (TensorProduct.ext' fun x y => ?_)
    let l := ((cyclicDegen (P.boxtimes Q) r j).comp (diagLayerIso P Q r)).f
    let rh := ((diagLayerIso P Q (r + 1)).comp
      ((cyclicDegen P r j).tensorMap (cyclicDegen Q r j))).f
    suffices h : l ∘ₗ (TensorProduct.mk k _ _).flip y = rh ∘ₗ (TensorProduct.mk k _ _).flip y from
      LinearMap.congr_fun h x
    refine GComplex.sum_ext (A := fun a => unsuspBarT (P.left a) r a) fun a t => ?_
    let inclA : (unsuspLayer P r).V :=
      GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a t
    suffices h' : l ∘ₗ TensorProduct.mk k _ _ inclA = rh ∘ₗ TensorProduct.mk k _ _ inclA from
      LinearMap.congr_fun h' y
    refine GComplex.sum_ext (A := fun b => unsuspBarT (Q.left b) r b) fun b u => ?_
    change (cyclicDegen (P.boxtimes Q) r j).f ((diagLayerIso P Q r).f
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a t ⊗ₜ[k]
          GComplex.sumIncl (fun d => unsuspBarT (Q.left d) r d) b u)) =
      (diagLayerIso P Q (r + 1)).f (TensorProduct.map
        (cyclicDegen P r j).f (cyclicDegen Q r j).f
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a t ⊗ₜ[k]
          GComplex.sumIncl (fun d => unsuspBarT (Q.left d) r d) b u))
    rw [diagLayerIso_incl, cyclicDegen_incl, TensorProduct.map_tmul,
      cyclicDegen_incl, cyclicDegen_incl, diagLayerIso_incl]
    have hrec := LinearMap.congr_fun
      (congrArg GComplex.Hom.f (diagTailIso_barDegen (P.left a) (Q.left b) r j a b))
      (t ⊗ₜ[k] u)
    change (barDegenUnsusp ((P.boxtimes Q).left (a, b)) r j (a, b)).f
        ((diagTailIso (P.left a) (Q.left b) r a b).f (t ⊗ₜ[k] u)) =
      (diagTailIso (P.left a) (Q.left b) (r + 1) a b).f
        (TensorProduct.map (barDegenUnsusp (P.left a) r j a).f
          (barDegenUnsusp (Q.left b) r j b).f (t ⊗ₜ[k] u)) at hrec
    rw [TensorProduct.map_tmul] at hrec
    rw [hrec]

theorem diagLayerIsoInv_natural (P : Bimodule C C) (Q : Bimodule D D) {m n : ℕ}
    (α : SimplexHom m n) :
    ((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).map α).comp (diagLayerIsoInv P Q n) =
      (diagLayerIsoInv P Q m).comp ((cyclicSimplicial (P.boxtimes Q)).map α) := by
  refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
  have hnat := LinearMap.congr_fun
    (congrArg GComplex.Hom.f (diagLayerIso_natural P Q α)) ((diagLayerIsoInv P Q n).f z)
  have h1 : (diagLayerIso P Q n).f ((diagLayerIsoInv P Q n).f z) = z :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (diagLayerIso_comp_inv P Q n)) z
  change ((cyclicSimplicial (P.boxtimes Q)).map α).f
      ((diagLayerIso P Q n).f ((diagLayerIsoInv P Q n).f z)) =
    (diagLayerIso P Q m).f
      (((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).map α).f
        ((diagLayerIsoInv P Q n).f z)) at hnat
  rw [h1] at hnat
  have h2 := congrArg (diagLayerIsoInv P Q m).f hnat
  have h3 : (diagLayerIsoInv P Q m).f ((diagLayerIso P Q m).f
      (((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).map α).f
        ((diagLayerIsoInv P Q n).f z))) =
      ((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).map α).f
        ((diagLayerIsoInv P Q n).f z) :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (diagLayerIsoInv_comp P Q m)) _
  exact h3.symm.trans h2.symm

/-- Total diagonal-product isomorphism on total complexes. -/
def diagTotIso (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).tot
      (cyclicSimplicial (P.boxtimes Q)).tot :=
  simplicialTotMap _ _ (diagLayerIso P Q) (diagLayerIso_natural P Q)

/-- Inverse total diagonal-product isomorphism. -/
def diagTotIsoInv (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom (cyclicSimplicial (P.boxtimes Q)).tot
      (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).tot :=
  simplicialTotMap _ _ (diagLayerIsoInv P Q) (diagLayerIsoInv_natural P Q)

theorem diagTotIso_comp_inv (P : Bimodule C C) (Q : Bimodule D D) :
    (diagTotIso P Q).comp (diagTotIsoInv P Q) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext ?_
  let L : (cyclicSimplicial (P.boxtimes Q)).totInternal.V →ₗ[k]
      (cyclicSimplicial (P.boxtimes Q)).totInternal.V :=
    ((diagTotIso P Q).comp (diagTotIsoInv P Q)).f
  suffices h : L = LinearMap.id from h
  refine GComplex.sum_ext
    (A := fun n => shiftN (unsuspLayer (P.boxtimes Q) n) n) fun n x => ?_
  let x' : (unsuspLayer (P.boxtimes Q) n).V := x
  change (diagTotIso P Q).f
      ((diagTotIsoInv P Q).f (totIncl (cyclicSimplicial (P.boxtimes Q)) n x')) =
    totIncl (cyclicSimplicial (P.boxtimes Q)) n x'
  rw [diagTotIsoInv, simplicialTotMap_incl, diagTotIso, simplicialTotMap_incl]
  exact congrArg (totIncl (cyclicSimplicial (P.boxtimes Q)) n)
    (LinearMap.congr_fun (congrArg GComplex.Hom.f (diagLayerIso_comp_inv P Q n)) x')

theorem diagTotIsoInv_comp (P : Bimodule C C) (Q : Bimodule D D) :
    (diagTotIsoInv P Q).comp (diagTotIso P Q) = GComplex.Hom.id _ := by
  refine GComplex.Hom.ext ?_
  let L : (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).totInternal.V →ₗ[k]
      (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).totInternal.V :=
    ((diagTotIsoInv P Q).comp (diagTotIso P Q)).f
  suffices h : L = LinearMap.id from h
  refine GComplex.sum_ext
    (A := fun n => shiftN ((diagProd (cyclicSimplicial P) (cyclicSimplicial Q)).obj n) n)
    fun n x => ?_
  let x' : ((unsuspLayer P n).tensor (unsuspLayer Q n)).V := x
  change (diagTotIsoInv P Q).f
      ((diagTotIso P Q).f (totIncl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) n x')) =
    totIncl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) n x'
  rw [diagTotIso, simplicialTotMap_incl, diagTotIsoInv, simplicialTotMap_incl]
  exact congrArg (totIncl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) n)
    (LinearMap.congr_fun (congrArg GComplex.Hom.f (diagLayerIsoInv_comp P Q n)) x')

end DiagonalIso

/-! ### Section 5: Strict comparison with `Trace.rawShuffle` and raw AW/homotopy -/

section RawShuffleComparison

variable {C D : DGCat k}

theorem epi_zero {m n : ℕ} (α : SimplexHom m n) (hα : Function.Surjective α) :
    α 0 = 0 := by
  obtain ⟨x, hx⟩ := hα 0
  exact le_antisymm (hx ▸ α.monotone (Fin.zero_le x)) (Fin.zero_le _)

private theorem codegen_succ_comp_coface_zero (m : ℕ) (j : Fin (m + 1)) :
    (SimplexHom.codegen (m + 1) j.succ).comp (SimplexHom.coface (m + 1) 0) =
      (SimplexHom.coface m 0).comp (SimplexHom.codegen m j) := by
  ext x
  change (SimplexHom.codegen (m + 1) j.succ (SimplexHom.coface (m + 1) 0 x)).val =
    (SimplexHom.coface m 0 (SimplexHom.codegen m j x)).val
  simp only [SimplexHom.codegen_val, SimplexHom.coface_val, Fin.val_zero, Fin.val_succ]
  split_ifs <;> omega

/-- Strip the initial vertex `0 ↦ 0` from a surjection `α : [m + 1] → [n + 1]` with `α 0 ≠ α 1`. -/
def unlift0 {m n : ℕ} (α : SimplexHom (m + 1) (n + 1))
    (hα : Function.Surjective α) (h01 : α 0 ≠ α (0 : Fin (m + 1)).succ) :
    SimplexHom m n where
  toFun i :=
    ⟨(α i.succ).val - 1, by
      have hlt := (α i.succ).isLt
      have h0 : α 0 = 0 := epi_zero α hα
      have h1pos : 0 < (α (0 : Fin (m + 1)).succ).val := by
        by_contra h
        apply h01
        apply Fin.ext
        rw [h0]
        simp only [Fin.val_zero]
        omega
      have hle : (α (0 : Fin (m + 1)).succ).val ≤ (α i.succ).val :=
        α.monotone (Fin.succ_le_succ_iff.2 (Fin.zero_le i))
      omega⟩
  monotone' i j hij := by
    change (α i.succ).val - 1 ≤ (α j.succ).val - 1
    have hle : (α i.succ).val ≤ (α j.succ).val := α.monotone (Fin.succ_le_succ_iff.2 hij)
    omega

theorem unlift0_surjective {m n : ℕ} (α : SimplexHom (m + 1) (n + 1))
    (hα : Function.Surjective α) (h01 : α 0 ≠ α (0 : Fin (m + 1)).succ) :
    Function.Surjective (unlift0 α hα h01) := by
  intro y
  obtain ⟨x, hx⟩ := hα y.succ
  refine Fin.cases ?_ (fun i => ?_) x hx
  · intro h0
    have hz := epi_zero α hα
    rw [hz] at h0
    exact absurd (congrArg Fin.val h0) (by simp)
  · intro hi
    refine ⟨i, Fin.ext ?_⟩
    change (α i.succ).val - 1 = y.val
    rw [hi]
    simp

private theorem lift0_unlift0 {m n : ℕ} (α : SimplexHom (m + 1) (n + 1))
    (hα : Function.Surjective α) (h01 : α 0 ≠ α (0 : Fin (m + 1)).succ) :
    SimplexHom.lift0 (unlift0 α hα h01) = α := by
  ext x
  refine Fin.cases ?_ (fun i => ?_) x
  · rw [SimplexHom.lift0_apply_zero, epi_zero α hα]
  · rw [SimplexHom.lift0_apply_succ]
    change ((α i.succ).val - 1) + 1 = (α i.succ).val
    have h0 : α 0 = 0 := epi_zero α hα
    have h1pos : 0 < (α (0 : Fin (m + 1)).succ).val := by
      by_contra h
      apply h01
      apply Fin.ext
      rw [h0]; simp only [Fin.val_zero]; omega
    have hle : (α (0 : Fin (m + 1)).succ).val ≤ (α i.succ).val :=
      α.monotone (Fin.succ_le_succ_iff.2 (Fin.zero_le i))
    omega

private theorem lift0_surjective {m n : ℕ} (α : SimplexHom m n) (hα : Function.Surjective α) :
    Function.Surjective (SimplexHom.lift0 α) := by
  intro y
  refine Fin.cases ?_ (fun j => ?_) y
  · exact ⟨0, SimplexHom.lift0_apply_zero α⟩
  · obtain ⟨i, rfl⟩ := hα j
    exact ⟨i.succ, SimplexHom.lift0_apply_succ α i⟩

/-- Action of any surjective simplex morphism on an unsuspended open bar tail. -/
def barEpi (L : C.LeftModule) :
    ∀ {m n : ℕ} (α : SimplexHom m n), Function.Surjective α → (c : C.Obj) →
      GComplex.Hom (unsuspBarT L n c) (unsuspBarT L m c)
  | 0, n, α, hα, c => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_surjective α hα)
    subst hn
    exact GComplex.Hom.id (unsuspBarT L 0 c)
  | m + 1, n, α, hα, c =>
    if h01 : α 0 = α (0 : Fin (m + 1)).succ then
      have hsurj' : Function.Surjective (α.comp (SimplexHom.coface m 0)) := by
        intro y
        obtain ⟨x, rfl⟩ := hα y
        exact ⟨SimplexHom.codegen m 0 x,
          congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen α 0 h01)) x⟩
      (barDegenUnsusp L m 0 c).comp (barEpi L (α.comp (SimplexHom.coface m 0)) hsurj' c)
    else
      match n, α, hα, h01 with
      | 0, α, _, h01 => absurd (Fin.ext (by omega)) h01
      | n' + 1, α, hα, h01 =>
        GComplex.sumLiftHom fun b =>
          (GComplex.sumInclHom (fun d => (C.Hom d c).tensor (unsuspBarT L m d)) b).comp
            ((GComplex.Hom.id (C.Hom b c)).tensorMap
              (barEpi L (unlift0 α hα h01) (unlift0_surjective α hα h01) b))

private theorem barEpi_congr (L : C.LeftModule) {m n : ℕ} {α β : SimplexHom m n}
    (h : α = β) (hα : Function.Surjective α) (hβ : Function.Surjective β) (c : C.Obj) :
    barEpi L α hα c = barEpi L β hβ c := by
  subst h; rfl

private theorem barEpi_id (L : C.LeftModule) :
    ∀ (n : ℕ) (c : C.Obj),
      barEpi L (SimplexHom.id n) Function.surjective_id c = GComplex.Hom.id (unsuspBarT L n c)
  | 0, _ => by simp [barEpi]
  | n + 1, c => by
    have h01 : SimplexHom.id (n + 1) 0 ≠ SimplexHom.id (n + 1) (0 : Fin (n + 1)).succ := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    have hsid1 : Function.Surjective (SimplexHom.id (n + 1)) := Function.surjective_id
    have hsid0 : Function.Surjective (SimplexHom.id n) := Function.surjective_id
    have hunl : unlift0 (SimplexHom.id (n + 1)) hsid1 h01 = SimplexHom.id n := by
      ext i; simp [unlift0]
    refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
    have hstep : barEpi L (SimplexHom.id (n + 1)) hsid1 c =
        GComplex.sumLiftHom fun d =>
          (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d).comp
            ((GComplex.Hom.id (C.Hom d c)).tensorMap
              (barEpi L (unlift0 (SimplexHom.id (n + 1)) hsid1 h01)
                (unlift0_surjective _ hsid1 h01) d)) := by
      simp [barEpi]
    rw [hstep]
    let part d :
        GComplex.Hom ((C.Hom d c).tensor (unsuspBarT L n d))
          (GComplex.sum C.Obj fun e => (C.Hom e c).tensor (unsuspBarT L n e)) :=
      (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d).comp
        ((GComplex.Hom.id (C.Hom d c)).tensorMap (GComplex.Hom.id (unsuspBarT L n d)))
    have hpart : (fun d =>
        (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L n e)) d).comp
          ((GComplex.Hom.id (C.Hom d c)).tensorMap
            (barEpi L (unlift0 (SimplexHom.id (n + 1)) hsid1 h01)
              (unlift0_surjective _ hsid1 h01) d))) = part := by
      funext d
      rw [barEpi_congr L hunl _ hsid0 d, barEpi_id L n d]
    rw [hpart]
    have h1 : (GComplex.sumLiftHom part).f (unsuspGen L n c b f t) = (part b).f (f ⊗ₜ[k] t) :=
      GComplex.sumLiftHom_incl part b (f ⊗ₜ[k] t)
    change (GComplex.sumLiftHom part).f (unsuspGen L n c b f t) = unsuspGen L n c b f t
    rw [h1]
    dsimp only [part]
    rw [hom_comp_apply]
    have htm : ((GComplex.Hom.id (C.Hom b c)).tensorMap (GComplex.Hom.id (unsuspBarT L n b))).f
        (f ⊗ₜ[k] t) = f ⊗ₜ[k] t := by
      change TensorProduct.map LinearMap.id LinearMap.id (f ⊗ₜ[k] t) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
    rw [htm]
    rfl

private theorem barEpi_comp_codegen_zero (L : C.LeftModule) {m n : ℕ}
    (α : SimplexHom m n) (hα : Function.Surjective α) (c : C.Obj) :
    barEpi L (α.comp (SimplexHom.codegen m 0)) (hα.comp (SimplexHom.codegen_surjective m 0)) c =
      (barDegenUnsusp L m 0 c).comp (barEpi L α hα c) := by
  have h01 : (α.comp (SimplexHom.codegen m 0)) 0 =
      (α.comp (SimplexHom.codegen m 0)) (0 : Fin (m + 1)).succ := by
    change α (SimplexHom.codegen m 0 0) = α (SimplexHom.codegen m 0 (0 : Fin (m + 1)).succ)
    congr 1
  have hfac : (α.comp (SimplexHom.codegen m 0)).comp (SimplexHom.coface m 0) = α := by
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0, SimplexHom.comp_assoc, SimplexHom.codegen_comp_coface_self, SimplexHom.comp_id]
  simp only [barEpi, h01, ↓reduceDIte]
  rw [barEpi_congr L hfac _ hα c]

private theorem barEpi_lift0 (L : C.LeftModule) {m n : ℕ}
    (α : SimplexHom m n) (hα : Function.Surjective α) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    (barEpi L (SimplexHom.lift0 α) (lift0_surjective α hα) c).f (unsuspGen L n c b f t) =
      unsuspGen L m c b f ((barEpi L α hα b).f t) := by
  have h01 : SimplexHom.lift0 α 0 ≠ SimplexHom.lift0 α (0 : Fin (m + 1)).succ := by
    rw [SimplexHom.lift0_apply_zero, SimplexHom.lift0_apply_succ]
    intro h; exact absurd (congrArg Fin.val h) (by simp)
  have hunl : unlift0 (SimplexHom.lift0 α) (lift0_surjective α hα) h01 = α := by
    ext i; simp [unlift0, SimplexHom.lift0_apply_succ]
  have hstep : barEpi L (SimplexHom.lift0 α) (lift0_surjective α hα) c =
      GComplex.sumLiftHom fun d =>
        (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L m e)) d).comp
          ((GComplex.Hom.id (C.Hom d c)).tensorMap
            (barEpi L (unlift0 (SimplexHom.lift0 α) (lift0_surjective α hα) h01)
              (unlift0_surjective _ _ h01) d)) := by
    simp only [barEpi]
    split_ifs with h
    · exact absurd h h01
    · rfl
  rw [hstep]
  let part d :
      GComplex.Hom ((C.Hom d c).tensor (unsuspBarT L n d))
        (GComplex.sum C.Obj fun e => (C.Hom e c).tensor (unsuspBarT L m e)) :=
    (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L m e)) d).comp
      ((GComplex.Hom.id (C.Hom d c)).tensorMap (barEpi L α hα d))
  have hpart : (fun d =>
      (GComplex.sumInclHom (fun e => (C.Hom e c).tensor (unsuspBarT L m e)) d).comp
        ((GComplex.Hom.id (C.Hom d c)).tensorMap
          (barEpi L (unlift0 (SimplexHom.lift0 α) (lift0_surjective α hα) h01)
            (unlift0_surjective _ _ h01) d))) = part := by
    funext d; rw [barEpi_congr L hunl _ hα d]
  rw [hpart]
  have h1 : (GComplex.sumLiftHom part).f (unsuspGen L n c b f t) = (part b).f (f ⊗ₜ[k] t) :=
    GComplex.sumLiftHom_incl part b (f ⊗ₜ[k] t)
  change (GComplex.sumLiftHom part).f (unsuspGen L n c b f t) = _
  rw [h1]
  dsimp only [part]
  rw [hom_comp_apply]
  have htm : ((GComplex.Hom.id (C.Hom b c)).tensorMap (barEpi L α hα b)).f (f ⊗ₜ[k] t) =
      f ⊗ₜ[k] (barEpi L α hα b).f t := by
    change TensorProduct.map LinearMap.id (barEpi L α hα b).f (f ⊗ₜ[k] t) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [htm]
  rfl

private theorem barEpi_comp_codegen (L : C.LeftModule) :
    ∀ {m n : ℕ} (α : SimplexHom m n) (hα : Function.Surjective α) (j : Fin (m + 1)) (c : C.Obj),
      barEpi L (α.comp (SimplexHom.codegen m j)) (hα.comp (SimplexHom.codegen_surjective m j)) c =
        (barDegenUnsusp L m j c).comp (barEpi L α hα c)
  | m, n, α, hα, ⟨0, _⟩, c => barEpi_comp_codegen_zero L α hα c
  | 0, _, _, _, ⟨j + 1, hj⟩, _ => by omega
  | m + 1, n, α, hα, ⟨j + 1, hj⟩, c => by
    let j' : Fin (m + 1) := ⟨j, by omega⟩
    have hj_eq : (⟨j + 1, hj⟩ : Fin (m + 2)) = j'.succ := rfl
    rw [hj_eq]
    by_cases h01 : α 0 = α (0 : Fin (m + 1)).succ
    · have h01' : (α.comp (SimplexHom.codegen (m + 1) j'.succ)) 0 =
          (α.comp (SimplexHom.codegen (m + 1) j'.succ)) (0 : Fin (m + 2)).succ := by
        have hc0 : SimplexHom.codegen (m + 1) j'.succ 0 = 0 := by
          apply Fin.ext; simp [SimplexHom.codegen_val]
        have hc1 : SimplexHom.codegen (m + 1) j'.succ (0 : Fin (m + 2)).succ =
            (0 : Fin (m + 1)).succ := by
          apply Fin.ext; simp [SimplexHom.codegen_val]
        change α (SimplexHom.codegen (m + 1) j'.succ 0) =
          α (SimplexHom.codegen (m + 1) j'.succ (0 : Fin (m + 2)).succ)
        rw [hc0, hc1, h01]
      have hsurj0 : Function.Surjective (α.comp (SimplexHom.coface m 0)) := by
        intro y; obtain ⟨x, rfl⟩ := hα y
        exact ⟨SimplexHom.codegen m 0 x,
          congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen α 0 h01)) x⟩
      have hfac : (α.comp (SimplexHom.codegen (m + 1) j'.succ)).comp
          (SimplexHom.coface (m + 1) 0) =
          (α.comp (SimplexHom.coface m 0)).comp (SimplexHom.codegen m j') := by
        rw [SimplexHom.comp_assoc, codegen_succ_comp_coface_zero, ← SimplexHom.comp_assoc]
      have hL : barEpi L (α.comp (SimplexHom.codegen (m + 1) j'.succ))
          (hα.comp (SimplexHom.codegen_surjective (m + 1) j'.succ)) c =
          (barDegenUnsusp L (m + 1) 0 c).comp
            (barEpi L ((α.comp (SimplexHom.coface m 0)).comp (SimplexHom.codegen m j'))
              (hsurj0.comp (SimplexHom.codegen_surjective m j')) c) := by
        simp only [barEpi, h01', ↓reduceDIte]
        congr 1
        exact barEpi_congr L hfac _ _ c
      have hR : barEpi L α hα c =
          (barDegenUnsusp L m 0 c).comp (barEpi L (α.comp (SimplexHom.coface m 0)) hsurj0 c) := by
        simp only [barEpi, h01, ↓reduceDIte]
      rw [hL, barEpi_comp_codegen L (α.comp (SimplexHom.coface m 0)) hsurj0 j' c, hR]
      refine GComplex.Hom.ext (LinearMap.ext fun z => ?_)
      have hdd := barDegenUnsusp_degen L (Fin.zero_le j') c
      change (barDegenUnsusp L (m + 1) 0 c).f ((barDegenUnsusp L m j' c).f
          ((barEpi L (α.comp (SimplexHom.coface m 0)) hsurj0 c).f z)) =
        (barDegenUnsusp L (m + 1) j'.succ c).f ((barDegenUnsusp L m 0 c).f
          ((barEpi L (α.comp (SimplexHom.coface m 0)) hsurj0 c).f z))
      exact (LinearMap.congr_fun (congrArg GComplex.Hom.f hdd) _).symm
    · cases n with
      | zero => exact absurd (Fin.ext (by omega)) h01
      | succ n' =>
        let α' := unlift0 α hα h01
        have hα' : Function.Surjective α' := unlift0_surjective α hα h01
        have hlift : SimplexHom.lift0 α' = α := lift0_unlift0 α hα h01
        have hcomp : α.comp (SimplexHom.codegen (m + 1) j'.succ) =
            SimplexHom.lift0 (α'.comp (SimplexHom.codegen m j')) := by
          rw [← hlift, ← SimplexHom.lift0_codegen j', SimplexHom.lift0_comp]
        rw [barEpi_congr L hcomp _
            (lift0_surjective _ (hα'.comp (SimplexHom.codegen_surjective m j'))),
          barEpi_congr L hlift.symm hα (lift0_surjective α' hα')]
        refine GComplex.Hom.ext (unsuspBarT_ext fun b f t => ?_)
        change (barEpi L (SimplexHom.lift0 (α'.comp (SimplexHom.codegen m j'))) _ c).f
            (unsuspGen L n' c b f t) =
          (barDegenUnsusp L (m + 1) j'.succ c).f
            ((barEpi L (SimplexHom.lift0 α') _ c).f (unsuspGen L n' c b f t))
        have hsurj : Function.Surjective (α'.comp (SimplexHom.codegen m j')) :=
          hα'.comp (SimplexHom.codegen_surjective m j')
        rw [barEpi_lift0 L _ hsurj, barEpi_lift0 L α' hα', barDegenUnsusp_succ,
          barEpi_comp_codegen L α' hα' j' b]
        rfl

/-- Totalized wrapper for `barEpi` (zero on non-surjective simplex morphisms). -/
def barEpiTotal (L : C.LeftModule) {m n : ℕ} (α : SimplexHom m n) (c : C.Obj) :
    GComplex.Hom (unsuspBarT L n c) (unsuspBarT L m c) :=
  if h : Function.Surjective α then barEpi L α h c else homZero _ _

theorem barEpiTotal_of_surj (L : C.LeftModule) {m n : ℕ} (α : SimplexHom m n)
    (hα : Function.Surjective α) (c : C.Obj) :
    barEpiTotal L α c = barEpi L α hα c := by simp [barEpiTotal, hα]

/-- On surjective simplex morphisms, `(cyclicSimplicial P).map α` agrees with `barEpi` on each
base-object summand. -/
theorem cyclicSimplicial_map_epi (P : Bimodule C C) :
    ∀ {m n : ℕ} (α : SimplexHom m n) (hα : Function.Surjective α) (a : C.Obj)
      (t : (unsuspBarT (P.left a) n a).V),
      ((cyclicSimplicial P).map α).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) n d) a t) =
        GComplex.sumIncl (fun d => unsuspBarT (P.left d) m d) a
          ((barEpi (P.left a) α hα a).f t)
  | 0, n, α, hα, a, t => by
    have hn : n = 0 := Nat.eq_zero_of_le_zero (SimplexHom.le_of_surjective α hα)
    subst hn
    have hid : α = SimplexHom.id 0 := SimplexHom.surjective_eq_id α hα
    subst hid
    rw [(cyclicSimplicial P).map_id, barEpi_id]
    rfl
  | m + 1, n, α, hα, a, t => by
    have hle : n ≤ m + 1 := SimplexHom.le_of_surjective α hα
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hid : α = SimplexHom.id (m + 1) := SimplexHom.surjective_eq_id α hα
      subst hid
      rw [(cyclicSimplicial P).map_id, barEpi_id]
      rfl
    · let j₀ := (SimplicialData.repeatSet α).min' (SimplicialData.repeatSet_nonempty α hlt)
      have hj₀ : α j₀.castSucc = α j₀.succ :=
        (Finset.mem_filter.1
          (Finset.min'_mem _ (SimplicialData.repeatSet_nonempty α hlt))).2
      let α' := α.comp (SimplexHom.coface m j₀.castSucc)
      have hα' : Function.Surjective α' := by
        intro y; obtain ⟨x, rfl⟩ := hα y
        exact ⟨SimplexHom.codegen m j₀ x,
          congrFun (congrArg DFunLike.coe (SimplexHom.factor_codegen α j₀ hj₀)) x⟩
      have hfac : α'.comp (SimplexHom.codegen m j₀) = α := SimplexHom.factor_codegen α j₀ hj₀
      have hmap : (cyclicSimplicial P).map α =
          ((cyclicSimplicial P).map (SimplexHom.codegen m j₀)).comp
            ((cyclicSimplicial P).map α') := by
        rw [← (cyclicSimplicial P).map_comp, hfac]
      rw [barEpi_congr (P.left a) hfac.symm hα
          (hα'.comp (SimplexHom.codegen_surjective m j₀)) a,
        hmap, hom_comp_apply, cyclicSimplicial_map_epi P α' hα' a t,
        cyclicSimplicial_codegen]
      change (cyclicDegen P m j₀).f
          (GComplex.sumIncl (fun d => unsuspBarT (P.left d) m d) a
            ((barEpi (P.left a) α' hα' a).f t)) = _
      rw [cyclicDegen_incl, barEpi_comp_codegen (P.left a) α' hα' j₀ a]
      rfl

/-- Evaluate a universal bipair operator on open unsuspended bar tails. -/
def evalBipairTail (L : C.LeftModule) (K : D.LeftModule) {m r s : ℕ}
    (u : UnivBipair m m r s) (c : C.Obj) (d : D.Obj) :
    GComplex.Hom ((unsuspBarT L r c).tensor (unsuspBarT K s d))
      ((unsuspBarT L m c).tensor (unsuspBarT K m d)) :=
  homSum u.support fun p =>
    homZsmul (u p) ((barEpiTotal L p.1 c).tensorMap (barEpiTotal K p.2 d))

private theorem evalBipairTail_apply (L : C.LeftModule) (K : D.LeftModule) {m r s : ℕ}
    (u : UnivBipair m m r s) (c : C.Obj) (d : D.Obj)
    (z : ((unsuspBarT L r c).tensor (unsuspBarT K s d)).V) :
    (evalBipairTail L K u c d).f z =
      u.sum fun p coeff =>
        (coeff : k) • ((barEpiTotal L p.1 c).tensorMap (barEpiTotal K p.2 d)).f z := by
  unfold evalBipairTail homSum homZsmul
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.sum]

private theorem evalBipairTail_single (L : C.LeftModule) (K : D.LeftModule) {m r s : ℕ}
    (p : SimplexHom m r × SimplexHom m s) (coeff : ℤ) (c : C.Obj) (d : D.Obj)
    (z : ((unsuspBarT L r c).tensor (unsuspBarT K s d)).V) :
    (evalBipairTail L K (Finsupp.single p coeff) c d).f z =
      (coeff : k) • ((barEpiTotal L p.1 c).tensorMap (barEpiTotal K p.2 d)).f z := by
  rw [evalBipairTail_apply, Finsupp.sum_single_index (by simp)]

private theorem evalBipairTail_add (L : C.LeftModule) (K : D.LeftModule) {m r s : ℕ}
    (u v : UnivBipair m m r s) (c : C.Obj) (d : D.Obj)
    (z : ((unsuspBarT L r c).tensor (unsuspBarT K s d)).V) :
    (evalBipairTail L K (u + v) c d).f z =
      (evalBipairTail L K u c d).f z + (evalBipairTail L K v c d).f z := by
  rw [evalBipairTail_apply, evalBipairTail_apply, evalBipairTail_apply,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [Int.cast_add, add_smul])]

private theorem evalBipairTail_zsmul (L : C.LeftModule) (K : D.LeftModule) {m r s : ℕ}
    (a : ℤ) (u : UnivBipair m m r s) (c : C.Obj) (d : D.Obj)
    (z : ((unsuspBarT L r c).tensor (unsuspBarT K s d)).V) :
    (evalBipairTail L K (a • u) c d).f z = a • (evalBipairTail L K u c d).f z := by
  rw [evalBipairTail_apply, evalBipairTail_apply,
    Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum,
    ← Int.cast_smul_eq_zsmul k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, ← Int.cast_mul]; rfl

private theorem evalBipairTail_castDom (L : C.LeftModule) (K : D.LeftModule) {m m' r s : ℕ}
    (h : m = m') (u : UnivBipair m m r s) (c : C.Obj) (d : D.Obj) :
    evalBipairTail L K (Univ.castDom h u) c d = h ▸ evalBipairTail L K u c d := by
  subst h; rw [Univ.castDom_refl]

private theorem mem_support_mapPairs {α β : Type*} (f : α → β) (u : α →₀ ℤ) {q : β}
    (hq : q ∈ (Univ.mapPairs f u).support) : ∃ p ∈ u.support, f p = q := by
  classical
  rw [Finsupp.mem_support_iff, Univ.mapPairs, Finsupp.sum_apply] at hq
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine ⟨p, hp, ?_⟩
  by_contra hne'
  exact hne (Finsupp.single_eq_of_ne (Ne.symm hne'))

private theorem sum_mapPairs_index {α β M : Type*} [AddCommMonoid M] (f : α → β) (u : α →₀ ℤ)
    (g : β → ℤ → M) (hg0 : ∀ b, g b 0 = 0) (hgadd : ∀ b x y, g b (x + y) = g b x + g b y) :
    (Univ.mapPairs f u).sum g = u.sum fun p c => g (f p) c := by
  rw [Univ.mapPairs, Finsupp.sum_sum_index hg0 hgadd]
  exact Finset.sum_congr rfl fun p _ => Finsupp.sum_single_index (hg0 (f p))

private theorem univEZ_surjective :
    ∀ (r s : ℕ), ∀ p ∈ (Univ.univEZ r s).support,
      Function.Surjective p.1 ∧ Function.Surjective p.2
  | 0, 0, p, hp => by
    rw [Univ.univEZ] at hp
    have hpeq := Finsupp.support_single_subset hp
    rw [Finset.mem_singleton] at hpeq
    subst hpeq
    exact ⟨Function.surjective_id, Function.surjective_id⟩
  | r + 1, 0, p, hp => by
    rw [Univ.univEZ] at hp
    have hcast : ∀ {a b} (h : a = b) (u : UnivBipair a a (r + 1) 0),
        (∀ q ∈ u.support, Function.Surjective q.1 ∧ Function.Surjective q.2) →
        ∀ q ∈ (Univ.castDom h u).support, Function.Surjective q.1 ∧ Function.Surjective q.2 := by
      intro a b h u hu; subst h; simpa [Univ.castDom_refl] using hu
    refine hcast _ _ (fun q hq => ?_) p hp
    obtain ⟨q', hq', rfl⟩ := mem_support_mapPairs _ _ hq
    have ⟨h1, h2⟩ := univEZ_surjective r 0 q' hq'
    exact ⟨lift0_surjective q'.1 h1, h2.comp (SimplexHom.codegen_surjective _ 0)⟩
  | 0, s + 1, p, hp => by
    rw [Univ.univEZ] at hp
    have hcast : ∀ {a b} (h : a = b) (u : UnivBipair a a 0 (s + 1)),
        (∀ q ∈ u.support, Function.Surjective q.1 ∧ Function.Surjective q.2) →
        ∀ q ∈ (Univ.castDom h u).support, Function.Surjective q.1 ∧ Function.Surjective q.2 := by
      intro a b h u hu; subst h; simpa [Univ.castDom_refl] using hu
    refine hcast _ _ (fun q hq => ?_) p hp
    obtain ⟨q', hq', rfl⟩ := mem_support_mapPairs _ _ hq
    have ⟨h1, h2⟩ := univEZ_surjective 0 s q' hq'
    exact ⟨h1.comp (SimplexHom.codegen_surjective _ 0), lift0_surjective q'.2 h2⟩
  | r + 1, s + 1, p, hp => by
    rw [Univ.univEZ] at hp
    rcases Finset.mem_union.1 (Finsupp.support_add hp) with hL | hR
    · have hcast : ∀ {a b} (h : a = b) (u : UnivBipair a a (r + 1) (s + 1)),
          (∀ q ∈ u.support, Function.Surjective q.1 ∧ Function.Surjective q.2) →
          ∀ q ∈ (Univ.castDom h u).support, Function.Surjective q.1 ∧ Function.Surjective q.2 := by
        intro a b h u hu; subst h; simpa [Univ.castDom_refl] using hu
      refine hcast _ _ (fun q hq => ?_) p hL
      obtain ⟨q', hq', rfl⟩ := mem_support_mapPairs _ _ hq
      have ⟨h1, h2⟩ := univEZ_surjective r (s + 1) q' hq'
      exact ⟨lift0_surjective q'.1 h1, h2.comp (SimplexHom.codegen_surjective _ 0)⟩
    · have hR' := Finsupp.support_smul hR
      obtain ⟨q', hq', rfl⟩ := mem_support_mapPairs _ _ hR'
      have ⟨h1, h2⟩ := univEZ_surjective (r + 1) s q' hq'
      exact ⟨h1.comp (SimplexHom.codegen_surjective _ 0), lift0_surjective q'.2 h2⟩

private theorem diagTail_evalBipairTail_ezLeftStep (L : C.LeftModule) (K : D.LeftModule)
    {m r s : ℕ} (u : UnivBipair m m r s)
    (hu : ∀ p ∈ u.support, Function.Surjective p.1 ∧ Function.Surjective p.2)
    (c c' : C.Obj) (d : D.Obj) (f : (C.Hom c' c).V)
    (t : (unsuspBarT L r c').V) (y : (unsuspBarT K s d).V) :
    (diagTailIso L K (m + 1) c d).f
        ((evalBipairTail L K (Univ.ezLeftStep u) c d).f (unsuspGen L r c c' f t ⊗ₜ[k] y)) =
      unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj) ((c', d) : (C.tensor D).Obj)
        (f ⊗ₜ[k] D.id d)
        ((diagTailIso L K m c' d).f ((evalBipairTail L K u c' d).f (t ⊗ₜ[k] y))) := by
  let stepFn : SimplexHom m r × SimplexHom m s →
      SimplexHom (m + 1) (r + 1) × SimplexHom (m + 1) s :=
    fun p => (SimplexHom.lift0 p.1, p.2.comp (SimplexHom.codegen m 0))
  have hsum : (evalBipairTail L K (Univ.ezLeftStep u) c d).f (unsuspGen L r c c' f t ⊗ₜ[k] y) =
      u.sum fun p coeff =>
        (coeff : k) •
          (((barEpiTotal L (stepFn p).1 c).tensorMap (barEpiTotal K (stepFn p).2 d)).f
            (unsuspGen L r c c' f t ⊗ₜ[k] y)) := by
    rw [evalBipairTail_apply, Univ.ezLeftStep, sum_mapPairs_index _ _ _
      (fun _ => by simp) (fun _ _ _ => by rw [Int.cast_add, add_smul])]
  rw [hsum, evalBipairTail_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  have hgen_sum : ∀ (S : Finset (SimplexHom m r × SimplexHom m s))
      (F : SimplexHom m r × SimplexHom m s → (unsuspBarT (L.boxtimes K) m (c', d)).V),
      unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj) ((c', d) : (C.tensor D).Obj)
          (f ⊗ₜ[k] D.id d) (∑ p ∈ S, F p) =
        ∑ p ∈ S, unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
          ((c', d) : (C.tensor D).Obj) (f ⊗ₜ[k] D.id d) (F p) := by
    intro S F
    dsimp only [unsuspGen]
    rw [TensorProduct.tmul_sum, map_sum]
  rw [hgen_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := hu p hp
  have hs1 : Function.Surjective (stepFn p).1 := lift0_surjective p.1 h1
  have hs2 : Function.Surjective (stepFn p).2 := h2.comp (SimplexHom.codegen_surjective m 0)
  rw [map_smul, map_smul, barEpiTotal_of_surj L p.1 h1, barEpiTotal_of_surj K p.2 h2,
    barEpiTotal_of_surj L (stepFn p).1 hs1, barEpiTotal_of_surj K (stepFn p).2 hs2]
  have htm1 : ((barEpi L (stepFn p).1 hs1 c).tensorMap (barEpi K (stepFn p).2 hs2 d)).f
      (unsuspGen L r c c' f t ⊗ₜ[k] y) =
      unsuspGen L m c c' f ((barEpi L p.1 h1 c').f t) ⊗ₜ[k]
        unsuspGen K m d d (D.id d) ((barEpi K p.2 h2 d).f y) := by
    change TensorProduct.map (barEpi L (stepFn p).1 hs1 c).f (barEpi K (stepFn p).2 hs2 d).f
      (unsuspGen L r c c' f t ⊗ₜ[k] y) = _
    rw [TensorProduct.map_tmul]
    dsimp only [stepFn]
    rw [barEpi_lift0, barEpi_comp_codegen_zero, hom_comp_apply, barDegenUnsusp_zero]
  have htm2 : ((barEpi L p.1 h1 c').tensorMap (barEpi K p.2 h2 d)).f (t ⊗ₜ[k] y) =
      (barEpi L p.1 h1 c').f t ⊗ₜ[k] (barEpi K p.2 h2 d).f y :=
    TensorProduct.map_tmul _ _ t y
  rw [htm1, htm2]
  have hgen_smul : unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
      ((c', d) : (C.tensor D).Obj) (f ⊗ₜ[k] D.id d)
      ((u p : k) • (diagTailIso L K m c' d).f ((barEpi L p.1 h1 c').f t ⊗ₜ[k]
        (barEpi K p.2 h2 d).f y)) =
      (u p : k) • unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
        ((c', d) : (C.tensor D).Obj) (f ⊗ₜ[k] D.id d)
        ((diagTailIso L K m c' d).f ((barEpi L p.1 h1 c').f t ⊗ₜ[k]
          (barEpi K p.2 h2 d).f y)) := by
    dsimp only [unsuspGen]; rw [TensorProduct.tmul_smul, map_smul]
  rw [hgen_smul]
  congr 1
  let lhsM : (unsuspBarT L m c').V →ₗ[k] (unsuspBarT (L.boxtimes K) (m + 1) (c, d)).V :=
    (diagTailIso L K (m + 1) c d).f ∘ₗ
      (TensorProduct.mk k _ _).flip (unsuspGen K m d d (D.id d) ((barEpi K p.2 h2 d).f y)) ∘ₗ
      GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L m e)) c' ∘ₗ
      TensorProduct.mk k _ _ f
  let rhsM : (unsuspBarT L m c').V →ₗ[k] (unsuspBarT (L.boxtimes K) (m + 1) (c, d)).V :=
    GComplex.sumIncl (fun q : (C.tensor D).Obj =>
      ((C.tensor D).Hom q (c, d)).tensor (unsuspBarT (L.boxtimes K) m q))
      ((c', d) : (C.tensor D).Obj) ∘ₗ
      TensorProduct.mk k _ _ (f ⊗ₜ[k] D.id d) ∘ₗ
      (diagTailIso L K m c' d).f ∘ₗ
      (TensorProduct.mk k _ _).flip ((barEpi K p.2 h2 d).f y)
  suffices hlr : lhsM = rhsM from LinearMap.congr_fun hlr ((barEpi L p.1 h1 c').f t)
  refine (unsuspBarT L m c').hom_ext fun hx qx x hx_mem => ?_
  change (diagTailIso L K (m + 1) c d).f
      (unsuspGen L m c c' f x ⊗ₜ[k] unsuspGen K m d d (D.id d) ((barEpi K p.2 h2 d).f y)) =
    unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj) ((c', d) : (C.tensor D).Obj)
      (f ⊗ₜ[k] D.id d) ((diagTailIso L K m c' d).f (x ⊗ₜ[k] (barEpi K p.2 h2 d).f y))
  rw [diagTailIso_succ L K m c c' d d f _ hx_mem (D.id_deg d)]
  simp

private theorem diagTail_evalBipairTail_ezRightStep (L : C.LeftModule) (K : D.LeftModule)
    {m r s : ℕ} (u : UnivBipair m m r s)
    (hu : ∀ p ∈ u.support, Function.Surjective p.1 ∧ Function.Surjective p.2)
    (c : C.Obj) (d d' : D.Obj) {x : (unsuspBarT L r c).V} {g : (D.Hom d' d).V}
    (w : (unsuspBarT K s d').V) {hx qx hg qg : ℤ}
    (hx_mem : x ∈ (unsuspBarT L r c).deg hx qx) (hg_mem : g ∈ (D.Hom d' d).deg hg qg) :
    (diagTailIso L K (m + 1) c d).f
        ((evalBipairTail L K (Univ.ezRightStep u) c d).f (x ⊗ₜ[k] unsuspGen K s d d' g w)) =
      (Int.negOnePow (hx * hg) : ℤ) •
        unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj) ((c, d') : (C.tensor D).Obj)
          (C.id c ⊗ₜ[k] g)
          ((diagTailIso L K m c d').f ((evalBipairTail L K u c d').f (x ⊗ₜ[k] w))) := by
  let stepFn : SimplexHom m r × SimplexHom m s →
      SimplexHom (m + 1) r × SimplexHom (m + 1) (s + 1) :=
    fun p => (p.1.comp (SimplexHom.codegen m 0), SimplexHom.lift0 p.2)
  have hsum : (evalBipairTail L K (Univ.ezRightStep u) c d).f (x ⊗ₜ[k] unsuspGen K s d d' g w) =
      u.sum fun p coeff =>
        (coeff : k) •
          (((barEpiTotal L (stepFn p).1 c).tensorMap (barEpiTotal K (stepFn p).2 d)).f
            (x ⊗ₜ[k] unsuspGen K s d d' g w)) := by
    rw [evalBipairTail_apply, Univ.ezRightStep, sum_mapPairs_index _ _ _
      (fun _ => by simp) (fun _ _ _ => by rw [Int.cast_add, add_smul])]
  rw [hsum, evalBipairTail_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  have hgen_sum : ∀ (S : Finset (SimplexHom m r × SimplexHom m s))
      (F : SimplexHom m r × SimplexHom m s → (unsuspBarT (L.boxtimes K) m (c, d')).V),
      unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj) ((c, d') : (C.tensor D).Obj)
          (C.id c ⊗ₜ[k] g) (∑ p ∈ S, F p) =
        ∑ p ∈ S, unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
          ((c, d') : (C.tensor D).Obj) (C.id c ⊗ₜ[k] g) (F p) := by
    intro S F
    dsimp only [unsuspGen]
    rw [TensorProduct.tmul_sum, map_sum]
  rw [hgen_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := hu p hp
  have hs1 : Function.Surjective (stepFn p).1 := h1.comp (SimplexHom.codegen_surjective m 0)
  have hs2 : Function.Surjective (stepFn p).2 := lift0_surjective p.2 h2
  rw [map_smul, map_smul, barEpiTotal_of_surj L p.1 h1, barEpiTotal_of_surj K p.2 h2,
    barEpiTotal_of_surj L (stepFn p).1 hs1, barEpiTotal_of_surj K (stepFn p).2 hs2]
  have htm1 : ((barEpi L (stepFn p).1 hs1 c).tensorMap (barEpi K (stepFn p).2 hs2 d)).f
      (x ⊗ₜ[k] unsuspGen K s d d' g w) =
      unsuspGen L m c c (C.id c) ((barEpi L p.1 h1 c).f x) ⊗ₜ[k]
        unsuspGen K m d d' g ((barEpi K p.2 h2 d').f w) := by
    change TensorProduct.map (barEpi L (stepFn p).1 hs1 c).f (barEpi K (stepFn p).2 hs2 d).f
      (x ⊗ₜ[k] unsuspGen K s d d' g w) = _
    rw [TensorProduct.map_tmul]
    dsimp only [stepFn]
    rw [barEpi_comp_codegen_zero, hom_comp_apply, barDegenUnsusp_zero, barEpi_lift0]
  have htm2 : ((barEpi L p.1 h1 c).tensorMap (barEpi K p.2 h2 d')).f (x ⊗ₜ[k] w) =
      (barEpi L p.1 h1 c).f x ⊗ₜ[k] (barEpi K p.2 h2 d').f w :=
    TensorProduct.map_tmul _ _ x w
  rw [htm1, htm2]
  have hpx : (barEpi L p.1 h1 c).f x ∈ (unsuspBarT L m c).deg hx qx :=
    (barEpi L p.1 h1 c).deg_le hx qx hx_mem
  rw [diagTailIso_succ L K m c c d d' (C.id c) _ hpx hg_mem]
  have hgen_smul : unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
      ((c, d') : (C.tensor D).Obj) (C.id c ⊗ₜ[k] g)
      ((u p : k) • (diagTailIso L K m c d').f ((barEpi L p.1 h1 c).f x ⊗ₜ[k]
        (barEpi K p.2 h2 d').f w)) =
      (u p : k) • unsuspGen (L.boxtimes K) m ((c, d) : (C.tensor D).Obj)
        ((c, d') : (C.tensor D).Obj) (C.id c ⊗ₜ[k] g)
        ((diagTailIso L K m c d').f ((barEpi L p.1 h1 c).f x ⊗ₜ[k]
          (barEpi K p.2 h2 d').f w)) := by
    dsimp only [unsuspGen]; rw [TensorProduct.tmul_smul, map_smul]
  rw [hgen_smul, smul_comm]

private theorem tailPrepend_decTail (L : C.LeftModule) (n : ℕ) (c b : C.Obj)
    (f : (C.Hom b c).V) (t : (unsuspBarT L n b).V) :
    barTailIncl L c (n + 1) (decTailMap L (n + 1) c (unsuspGen L n c b f t)) =
      tailPrepend L c b (sgnPow (C.Hom b c) n f) (barTailIncl L b n (decTailMap L n b t)) := by
  rw [decTailMap_succ, tailPrepend_incl]

private theorem ezLeftStep_match (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ)
    (c : C.Obj) (d : D.Obj)
    (ih : ∀ c' (u : (barT L r c').V) (v : (barT K s d).V),
      barTailIncl (L.boxtimes K) (c', d) (r + s)
        (decTailMap (L.boxtimes K) (r + s) (c', d)
          ((diagTailIso L K (r + s) c' d).f
            ((evalBipairTail L K (Univ.univEZ r s) c' d).f
              (sgnPow (unsuspBarT L r c') s (decTailInvMap L r c' u) ⊗ₜ[k]
                decTailInvMap K s d v)))) =
        (ezInternalHom L K r s c' d).f (u ⊗ₜ[k] v))
    (x : (barT L (r + 1) c).V) (y : (barT K s d).V) :
    barTailIncl (L.boxtimes K) (c, d) (r + s + 1)
      (decTailMap (L.boxtimes K) (r + s + 1) (c, d)
        ((diagTailIso L K (r + s + 1) c d).f
          ((evalBipairTail L K (Univ.ezLeftStep (Univ.univEZ r s)) c d).f
            (sgnPow (unsuspBarT L (r + 1) c) s (decTailInvMap L (r + 1) c x) ⊗ₜ[k]
              decTailInvMap K s d y)))) =
      (ezStepL L K r s c d (fun c' => ezInternalHom L K r s c' d)).f (x ⊗ₜ[k] y) := by
  let lhs : (barT L (r + 1) c).V →ₗ[k] (barTailInternal (L.boxtimes K) (c, d)).V :=
    barTailIncl (L.boxtimes K) (c, d) (r + s + 1) ∘ₗ
      decTailMap (L.boxtimes K) (r + s + 1) (c, d) ∘ₗ
      (diagTailIso L K (r + s + 1) c d).f ∘ₗ
      (evalBipairTail L K (Univ.ezLeftStep (Univ.univEZ r s)) c d).f ∘ₗ
      (TensorProduct.mk k _ _).flip (decTailInvMap K s d y) ∘ₗ
      sgnPow (unsuspBarT L (r + 1) c) s ∘ₗ decTailInvMap L (r + 1) c
  let rhs : (barT L (r + 1) c).V →ₗ[k] (barTailInternal (L.boxtimes K) (c, d)).V :=
    (ezStepL L K r s c d (fun c' => ezInternalHom L K r s c' d)).f ∘ₗ
      (TensorProduct.mk k _ _).flip y
  suffices h : lhs = rhs from LinearMap.congr_fun h x
  refine barStep_ext fun c' f u => ?_
  have hsgn : sgnPow (unsuspBarT L (r + 1) c) s
      (unsuspGen L r c c' (sgnPow (C.Hom c' c) r f) (decTailInvMap L r c' u)) =
      unsuspGen L r c c' (sgnPow (C.Hom c' c) (r + s) f)
        (sgnPow (unsuspBarT L r c') s (decTailInvMap L r c' u)) := by
    have h1 : (unsuspBarT L (r + 1) c).sgn
        (unsuspGen L r c c' (sgnPow (C.Hom c' c) r f) (decTailInvMap L r c' u)) =
        unsuspGen L r c c' ((C.Hom c' c).sgn (sgnPow (C.Hom c' c) r f))
          ((unsuspBarT L r c').sgn (decTailInvMap L r c' u)) := by
      refine (GComplex.sum_sgn_incl (fun e => (C.Hom e c).tensor (unsuspBarT L r e)) c' _).trans ?_
      exact congrArg (GComplex.sumIncl (fun e => (C.Hom e c).tensor (unsuspBarT L r e)) c')
        (TensorProduct.map_tmul (C.Hom c' c).sgn (unsuspBarT L r c').sgn _ _)
    by_cases hs : s % 2 = 0
    · have hrs : (r + s) % 2 = r % 2 := by omega
      simp only [sgnPow, hs, hrs, ↓reduceIte, LinearMap.id_apply]
    · have hs_eq : sgnPow (unsuspBarT L (r + 1) c) s = (unsuspBarT L (r + 1) c).sgn := by
        simp [sgnPow, hs]
      have hs_eq' : sgnPow (unsuspBarT L r c') s = (unsuspBarT L r c').sgn := by
        simp [sgnPow, hs]
      rw [hs_eq, hs_eq', h1]
      congr 1
      have hsr : (C.Hom c' c).sgn (sgnPow (C.Hom c' c) r f) =
          sgnPow (C.Hom c' c) (r + 1) f := by
        have := LinearMap.congr_fun (sgnPow_comp_sgn (C.Hom c' c) r) f
        have hcomm : (C.Hom c' c).sgn (sgnPow (C.Hom c' c) r f) =
            sgnPow (C.Hom c' c) r ((C.Hom c' c).sgn f) := by
          dsimp [sgnPow]; split_ifs <;> rfl
        exact hcomm.trans this
      rw [hsr]
      have hrs : (r + s) % 2 = (r + 1) % 2 := by omega
      simp only [sgnPow, hrs]
  have hsp_id : sgnPow ((C.tensor D).Hom (c', d) (c, d)) (r + s)
      (sgnPow (C.Hom c' c) (r + s) f ⊗ₜ[k] D.id d) = f ⊗ₜ[k] D.id d := by
    dsimp only [sgnPow]
    split_ifs
    · rfl
    · change TensorProduct.map (C.Hom c' c).sgn (D.Hom d d).sgn
        ((C.Hom c' c).sgn f ⊗ₜ[k] D.id d) = _
      rw [TensorProduct.map_tmul, D.sgn_id,
        show (C.Hom c' c).sgn ((C.Hom c' c).sgn f) = f from
          LinearMap.congr_fun (C.Hom c' c).sgn_comp_sgn f]
  change barTailIncl (L.boxtimes K) (c, d) (r + s + 1)
      (decTailMap (L.boxtimes K) (r + s + 1) (c, d)
        ((diagTailIso L K (r + s + 1) c d).f
          ((evalBipairTail L K (Univ.ezLeftStep (Univ.univEZ r s)) c d).f
            (sgnPow (unsuspBarT L (r + 1) c) s
              (decTailInvMap L (r + 1) c (barGen C (barT L r) c c' f u)) ⊗ₜ[k]
              decTailInvMap K s d y)))) =
    (ezStepL L K r s c d (fun c' => ezInternalHom L K r s c' d)).f
      (barGen C (barT L r) c c' f u ⊗ₜ[k] y)
  rw [decTailInvMap_succ, hsgn,
    diagTail_evalBipairTail_ezLeftStep L K (Univ.univEZ r s) (univEZ_surjective r s) c c' d,
    tailPrepend_decTail, hsp_id, ih c' u y, ezStepL_tmul]

private theorem ezRightStep_match (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ)
    (c : C.Obj) (d : D.Obj)
    (ih : ∀ d' (u : (barT L r c).V) (v : (barT K s d').V),
      barTailIncl (L.boxtimes K) (c, d') (r + s)
        (decTailMap (L.boxtimes K) (r + s) (c, d')
          ((diagTailIso L K (r + s) c d').f
            ((evalBipairTail L K (Univ.univEZ r s) c d').f
              (sgnPow (unsuspBarT L r c) s (decTailInvMap L r c u) ⊗ₜ[k]
                decTailInvMap K s d' v)))) =
        (ezInternalHom L K r s c d').f (u ⊗ₜ[k] v))
    (x : (barT L r c).V) (y : (barT K (s + 1) d).V) :
    (Int.negOnePow (r : ℤ) : ℤ) •
      barTailIncl (L.boxtimes K) (c, d) (r + s + 1)
        (decTailMap (L.boxtimes K) (r + s + 1) (c, d)
          ((diagTailIso L K (r + s + 1) c d).f
            ((evalBipairTail L K (Univ.ezRightStep (Univ.univEZ r s)) c d).f
              (sgnPow (unsuspBarT L r c) (s + 1) (decTailInvMap L r c x) ⊗ₜ[k]
                decTailInvMap K (s + 1) d y)))) =
      (ezStepR L K r s c d (fun d' => ezInternalHom L K r s c d')).f (x ⊗ₜ[k] y) := by
  let lhs : ((barT L r c).tensor (barT K (s + 1) d)).V →ₗ[k]
      (barTailInternal (L.boxtimes K) (c, d)).V :=
    ((Int.negOnePow (r : ℤ) : ℤ) : k) •
      (barTailIncl (L.boxtimes K) (c, d) (r + s + 1) ∘ₗ
        decTailMap (L.boxtimes K) (r + s + 1) (c, d) ∘ₗ
        (diagTailIso L K (r + s + 1) c d).f ∘ₗ
        (evalBipairTail L K (Univ.ezRightStep (Univ.univEZ r s)) c d).f ∘ₗ
        TensorProduct.map (sgnPow (unsuspBarT L r c) (s + 1) ∘ₗ decTailInvMap L r c)
          (decTailInvMap K (s + 1) d))
  let rhs : ((barT L r c).tensor (barT K (s + 1) d)).V →ₗ[k]
      (barTailInternal (L.boxtimes K) (c, d)).V :=
    (ezStepR L K r s c d (fun d' => ezInternalHom L K r s c d')).f
  suffices h : lhs = rhs by
    have hxy := LinearMap.congr_fun h (x ⊗ₜ[k] y)
    dsimp only [lhs, rhs] at hxy
    rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hxy
    have htm : TensorProduct.map (sgnPow (unsuspBarT L r c) (s + 1) ∘ₗ decTailInvMap L r c)
        (decTailInvMap K (s + 1) d) (x ⊗ₜ[k] y) =
        sgnPow (unsuspBarT L r c) (s + 1) (decTailInvMap L r c x) ⊗ₜ[k]
          decTailInvMap K (s + 1) d y := by
      rw [TensorProduct.map_tmul, LinearMap.comp_apply]
    rw [← htm]
    exact hxy
  refine GComplex.tensor_hom_ext (barT L r c) (barT K (s + 1) d)
    fun hx qx hy qy u v hu_mem hv_mem => ?_
  refine (barStep_deg_le (W := barT K s)
    (S := LinearMap.eqLocus (lhs ∘ₗ TensorProduct.mk k _ _ u)
      (rhs ∘ₗ TensorProduct.mk k _ _ u))
    fun d' hg qg g w hg_mem _ => ?_) hv_mem
  have hg' : g ∈ (D.Hom d' d).deg (hg + 1) qg := hg_mem
  have hu' : decTailInvMap L r c u ∈ (unsuspBarT L r c).deg (hx + r) qx :=
    decTailInvMap_deg L r c hu_mem
  have hsu : sgnPow (unsuspBarT L r c) (s + 1) (decTailInvMap L r c u) =
      (Int.negOnePow (hx + r) : ℤ) • sgnPow (unsuspBarT L r c) s (decTailInvMap L r c u) := by
    have h1 := LinearMap.congr_fun (sgnPow_comp_sgn (unsuspBarT L r c) s) (decTailInvMap L r c u)
    rw [← h1, LinearMap.comp_apply, (unsuspBarT L r c).sgn_deg (hx + r) qx _ hu', map_zsmul]
  have hsu_mem : sgnPow (unsuspBarT L r c) s (decTailInvMap L r c u) ∈
      (unsuspBarT L r c).deg (hx + r) qx := sgnPow_mem _ s hu'
  have hsg_mem : sgnPow (D.Hom d' d) s g ∈ (D.Hom d' d).deg (hg + 1) qg :=
    sgnPow_mem _ s hg'
  have hsp_g : sgnPow ((C.tensor D).Hom (c, d') (c, d)) (r + s)
      (C.id c ⊗ₜ[k] sgnPow (D.Hom d' d) s g) =
      (Int.negOnePow ((r : ℤ) * (hg + 1)) : ℤ) • (C.id c ⊗ₜ[k] g) := by
    have hgid : C.id c ⊗ₜ[k] sgnPow (D.Hom d' d) s g ∈
        ((C.tensor D).Hom (c, d') (c, d)).deg (hg + 1) qg :=
      GComplex.tmul_mem_tensorDeg _ _ (C.id_deg c) hsg_mem (zero_add _) (zero_add _)
    rw [sgnPow_deg _ (r + s) hgid, sgnPow_deg _ s hg', tmul_zsmul', smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    have hexp : ((r + s : ℕ) : ℤ) * (hg + 1) + (s : ℤ) * (hg + 1) =
        (r : ℤ) * (hg + 1) + 2 * ((s : ℤ) * (hg + 1)) := by push_cast; ring
    rw [negOnePow_congr_even' _ _ _ hexp]
  change ((Int.negOnePow (r : ℤ) : ℤ) : k) •
      barTailIncl (L.boxtimes K) (c, d) (r + s + 1)
        (decTailMap (L.boxtimes K) (r + s + 1) (c, d)
          ((diagTailIso L K (r + s + 1) c d).f
            ((evalBipairTail L K (Univ.ezRightStep (Univ.univEZ r s)) c d).f
              (TensorProduct.map (sgnPow (unsuspBarT L r c) (s + 1) ∘ₗ decTailInvMap L r c)
                (decTailInvMap K (s + 1) d) (u ⊗ₜ[k] barGen D (barT K s) d d' g w))))) =
    (ezStepR L K r s c d (fun d' => ezInternalHom L K r s c d')).f
      (u ⊗ₜ[k] barGen D (barT K s) d d' g w)
  rw [Int.cast_smul_eq_zsmul, TensorProduct.map_tmul, LinearMap.comp_apply,
    decTailInvMap_succ, hsu, zsmul_tmul', map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    diagTail_evalBipairTail_ezRightStep L K (Univ.univEZ r s) (univEZ_surjective r s)
      c d d' (decTailInvMap K s d' w) hsu_mem hsg_mem,
    map_zsmul, map_zsmul, tailPrepend_decTail, hsp_g, ih d' u w,
    map_zsmul (tailPrepend (L.boxtimes K) (c, d) (c, d')), LinearMap.smul_apply,
    ezStepR_tmul L K r s c d d' _ w hu_mem hg',
    smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hexp : (r : ℤ) + (hx + (r : ℤ)) + (hx + (r : ℤ)) * (hg + 1) + (r : ℤ) * (hg + 1) =
      hx * (hg + 1 - 1) + 2 * ((r : ℤ) + (r : ℤ) * (hg + 1) + hx) := by ring
  rw [negOnePow_congr_even' _ _ _ hexp]

/-- Strict tail-level identity between universal `univEZ` and `BarShuffle.ezInternalHom`. -/
theorem decTail_diagTail_evalBipairTail_univEZ (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (r s : ℕ) (c : C.Obj) (d : D.Obj) (x : (barT L r c).V) (y : (barT K s d).V),
      barTailIncl (L.boxtimes K) (c, d) (r + s)
        (decTailMap (L.boxtimes K) (r + s) (c, d)
          ((diagTailIso L K (r + s) c d).f
            ((evalBipairTail L K (Univ.univEZ r s) c d).f
              (sgnPow (unsuspBarT L r c) s (decTailInvMap L r c x) ⊗ₜ[k]
                decTailInvMap K s d y)))) =
        (ezInternalHom L K r s c d).f (x ⊗ₜ[k] y)
  | 0, 0, c, d, x, y => by
    rw [Univ.univEZ, evalBipairTail_single, Int.cast_one, one_smul,
      barEpiTotal_of_surj L _ Function.surjective_id,
      barEpiTotal_of_surj K _ Function.surjective_id,
      barEpi_id, barEpi_id]
    have htm : ((GComplex.Hom.id (unsuspBarT L 0 c)).tensorMap
        (GComplex.Hom.id (unsuspBarT K 0 d))).f (x ⊗ₜ[k] y) = x ⊗ₜ[k] y := by
      change TensorProduct.map LinearMap.id LinearMap.id (x ⊗ₜ[k] y) = _
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
    change barTailIncl (L.boxtimes K) (c, d) 0
      (((GComplex.Hom.id (unsuspBarT L 0 c)).tensorMap
        (GComplex.Hom.id (unsuspBarT K 0 d))).f (x ⊗ₜ[k] y)) = _
    rw [htm, ezInternalHom]
    exact lof_dec_irrel (N := fun n => (barT (L.boxtimes K) n (c, d)).V) _ _ 0 (x ⊗ₜ[k] y)
  | r + 1, 0, c, d, x, y => by
    rw [Univ.univEZ, ezInternalHom]
    have hcast : ∀ {m m' : ℕ} (h : m = m') (u : UnivBipair m m (r + 1) 0) z,
        barTailIncl (L.boxtimes K) (c, d) m'
          (decTailMap (L.boxtimes K) m' (c, d)
            ((diagTailIso L K m' c d).f
              ((evalBipairTail L K (Univ.castDom h u) c d).f z))) =
          barTailIncl (L.boxtimes K) (c, d) m
            (decTailMap (L.boxtimes K) m (c, d)
              ((diagTailIso L K m c d).f ((evalBipairTail L K u c d).f z))) := by
      intro m m' h u z; subst h; rw [Univ.castDom_refl]
    rw [hcast]
    exact ezLeftStep_match L K r 0 c d
      (fun c' => decTail_diagTail_evalBipairTail_univEZ L K r 0 c' d) x y
  | 0, s + 1, c, d, x, y => by
    rw [Univ.univEZ, ezInternalHom]
    have hcast : ∀ {m m' : ℕ} (h : m = m') (u : UnivBipair m m 0 (s + 1)) z,
        barTailIncl (L.boxtimes K) (c, d) m'
          (decTailMap (L.boxtimes K) m' (c, d)
            ((diagTailIso L K m' c d).f
              ((evalBipairTail L K (Univ.castDom h u) c d).f z))) =
          barTailIncl (L.boxtimes K) (c, d) m
            (decTailMap (L.boxtimes K) m (c, d)
              ((diagTailIso L K m c d).f ((evalBipairTail L K u c d).f z))) := by
      intro m m' h u z; subst h; rw [Univ.castDom_refl]
    rw [hcast]
    have h0 := ezRightStep_match L K 0 s c d
      (fun d' => decTail_diagTail_evalBipairTail_univEZ L K 0 s c d') x y
    simpa only [Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul] using h0
  | r + 1, s + 1, c, d, x, y => by
    rw [Univ.univEZ, evalBipairTail_add, evalBipairTail_zsmul, map_add, map_zsmul,
      map_add, map_zsmul, map_add, map_zsmul, ezInternalHom]
    have hcast : ∀ {m m' : ℕ} (h : m = m') (u : UnivBipair m m (r + 1) (s + 1)) z,
        barTailIncl (L.boxtimes K) (c, d) m'
          (decTailMap (L.boxtimes K) m' (c, d)
            ((diagTailIso L K m' c d).f
              ((evalBipairTail L K (Univ.castDom h u) c d).f z))) =
          barTailIncl (L.boxtimes K) (c, d) m
            (decTailMap (L.boxtimes K) m (c, d)
              ((diagTailIso L K m c d).f ((evalBipairTail L K u c d).f z))) := by
      intro m m' h u z; subst h; rw [Univ.castDom_refl]
    rw [hcast]
    have hL := ezLeftStep_match L K r (s + 1) c d
      (fun c' => decTail_diagTail_evalBipairTail_univEZ L K r (s + 1) c' d) x y
    have hR := ezRightStep_match L K (r + 1) s c d
      (fun d' => decTail_diagTail_evalBipairTail_univEZ L K (r + 1) s c d') x y
    exact congrArg₂ (· + ·) hL hR

/-- Under décalage and the diagonal isomorphism, the universal Eilenberg–Zilber shuffle coincides
strictly with `Trace.rawShuffle P Q`. -/
theorem decHom_diagTotIso_ezHom (P : Bimodule C C) (Q : Bimodule D D) :
    (decHom (P.boxtimes Q)).f ∘ₗ (diagTotIso P Q).f ∘ₗ
        (SimplicialGComplex.ezHom (cyclicSimplicial P) (cyclicSimplicial Q)).f ∘ₗ
        TensorProduct.map (decHomInv P).f (decHomInv Q).f =
      (Trace.rawShuffle P Q).f := by
  let L := (decHom (P.boxtimes Q)).f ∘ₗ (diagTotIso P Q).f ∘ₗ
    (SimplicialGComplex.ezHom (cyclicSimplicial P) (cyclicSimplicial Q)).f ∘ₗ
    TensorProduct.map (decHomInv P).f (decHomInv Q).f
  let R := (Trace.rawShuffle P Q).f
  refine TensorProduct.ext' fun x y => ?_
  suffices h1 : L ∘ₗ (TensorProduct.mk k _ _).flip y = R ∘ₗ (TensorProduct.mk k _ _).flip y from
    LinearMap.congr_fun h1 x
  refine GComplex.sum_ext (A := rawLayerComplex P) fun r x' => ?_
  suffices h2 : L ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ GComplex.sumIncl (rawLayerComplex P) r =
      R ∘ₗ (TensorProduct.mk k _ _).flip y ∘ₗ GComplex.sumIncl (rawLayerComplex P) r from
    LinearMap.congr_fun h2 x'
  refine GComplex.sum_ext (A := fun a => barT (P.left a) r a) fun a u => ?_
  let u₀ : RawChains P := GComplex.sumIncl (rawLayerComplex P) r
    (GComplex.sumIncl (fun c => barT (P.left c) r c) a u)
  suffices h3 : L ∘ₗ TensorProduct.mk k _ _ u₀ = R ∘ₗ TensorProduct.mk k _ _ u₀ from
    LinearMap.congr_fun h3 y
  refine GComplex.sum_ext (A := rawLayerComplex Q) fun s y' => ?_
  suffices h4 : L ∘ₗ TensorProduct.mk k _ _ u₀ ∘ₗ GComplex.sumIncl (rawLayerComplex Q) s =
      R ∘ₗ TensorProduct.mk k _ _ u₀ ∘ₗ GComplex.sumIncl (rawLayerComplex Q) s from
    LinearMap.congr_fun h4 y'
  refine GComplex.sum_ext (A := fun b => barT (Q.left b) s b) fun b v => ?_
  let v₀ : RawChains Q := GComplex.sumIncl (rawLayerComplex Q) s
    (GComplex.sumIncl (fun d => barT (Q.left d) s d) b v)
  have hsgn_incl : sgnPow (unsuspLayer P r) s
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a (decTailInvMap (P.left a) r a u)) =
      GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a
        (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u)) := by
    dsimp only [sgnPow]
    split_ifs
    · rfl
    · exact GComplex.sum_sgn_incl (fun c => unsuspBarT (P.left c) r c) a _
  have heval : (evalBipair (cyclicSimplicial P) (cyclicSimplicial Q) (Univ.univEZ r s)).f
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a
          (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u)) ⊗ₜ[k]
        GComplex.sumIncl (fun d => unsuspBarT (Q.left d) s d) b (decTailInvMap (Q.left b) s b v)) =
      TensorProduct.map
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
        (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b)
        ((evalBipairTail (P.left a) (Q.left b) (Univ.univEZ r s) a b).f
          (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u) ⊗ₜ[k]
            decTailInvMap (Q.left b) s b v)) := by
    rw [evalBipair_f, evalBipairTail_apply, Finsupp.sum, Finsupp.sum,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := univEZ_surjective r s p hp
    rw [LinearMap.smul_apply, map_smul, barEpiTotal_of_surj (P.left a) p.1 h1,
      barEpiTotal_of_surj (Q.left b) p.2 h2]
    congr 1
    change TensorProduct.map ((cyclicSimplicial P).map p.1).f ((cyclicSimplicial Q).map p.2).f _ =
      TensorProduct.map _ _ (TensorProduct.map (barEpi (P.left a) p.1 h1 a).f
        (barEpi (Q.left b) p.2 h2 b).f _)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      cyclicSimplicial_map_epi P p.1 h1 a, cyclicSimplicial_map_epi Q p.2 h2 b]
    rfl
  have hdiag : ∀ w : ((unsuspBarT (P.left a) (r + s) a).tensor
      (unsuspBarT (Q.left b) (r + s) b)).V,
      (diagLayerIso P Q (r + s)).f (TensorProduct.map
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
        (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b) w) =
      GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) (r + s) p)
        ((a, b) : (C.tensor D).Obj) ((diagTailIso (P.left a) (Q.left b) (r + s) a b).f w) := by
    intro w
    let F := (diagLayerIso P Q (r + s)).f ∘ₗ TensorProduct.map
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
      (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b)
    let G := GComplex.sumIncl (fun p : (C.tensor D).Obj =>
        unsuspBarT ((P.boxtimes Q).left p) (r + s) p) ((a, b) : (C.tensor D).Obj) ∘ₗ
      (diagTailIso (P.left a) (Q.left b) (r + s) a b).f
    suffices hFG : F = G from LinearMap.congr_fun hFG w
    refine TensorProduct.ext' fun t₁ t₂ => ?_
    dsimp only [F, G, LinearMap.comp_apply]
    have htm : TensorProduct.map
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
        (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b) (t₁ ⊗ₜ[k] t₂) =
        GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a t₁ ⊗ₜ[k]
          GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b t₂ :=
      TensorProduct.map_tmul _ _ t₁ t₂
    exact (congrArg (diagLayerIso P Q (r + s)).f htm).trans
      (diagLayerIso_incl P Q (r + s) a b t₁ t₂)
  change (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
      ((SimplicialGComplex.ezHom (cyclicSimplicial P) (cyclicSimplicial Q)).f
        (TensorProduct.map (decHomInv P).f (decHomInv Q).f (u₀ ⊗ₜ[k] v₀)))) =
    (rawShuffleInternal P Q).f (u₀ ⊗ₜ[k] v₀)
  rw [TensorProduct.map_tmul, decHomInv_incl, decHomInv_incl, decLayerInv_incl, decLayerInv_incl]
  let u₁ : ((cyclicSimplicial P).obj r).V :=
    GComplex.sumIncl (fun d => unsuspBarT (P.left d) r d) a (decTailInvMap (P.left a) r a u)
  let v₁ : ((cyclicSimplicial Q).obj s).V :=
    GComplex.sumIncl (fun d => unsuspBarT (Q.left d) s d) b (decTailInvMap (Q.left b) s b v)
  have hez := SimplicialGComplex.ezInternal_incl (cyclicSimplicial P) (cyclicSimplicial Q) r s u₁ v₁
  have hinner :
      ((cyclicSimplicial P).evalBipair (cyclicSimplicial Q) (Univ.univEZ r s)).f
        (sgnPow ((cyclicSimplicial P).obj r) s u₁ ⊗ₜ[k] v₁) =
      TensorProduct.map
        (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
        (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b)
        ((evalBipairTail (P.left a) (Q.left b) (Univ.univEZ r s) a b).f
          (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u) ⊗ₜ[k]
            decTailInvMap (Q.left b) s b v)) := by
    have hs1 : sgnPow ((cyclicSimplicial P).obj r) s u₁ =
        GComplex.sumIncl (fun c => unsuspBarT (P.left c) r c) a
          (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u)) := hsgn_incl
    exact (congrArg
      (fun t => ((cyclicSimplicial P).evalBipair (cyclicSimplicial Q) (Univ.univEZ r s)).f
        (t ⊗ₜ[k] v₁)) hs1).trans heval
  let z₀ : (((cyclicSimplicial P).diagProd (cyclicSimplicial Q)).obj (r + s)).V :=
    TensorProduct.map
      (GComplex.sumIncl (fun c => unsuspBarT (P.left c) (r + s) c) a)
      (GComplex.sumIncl (fun d => unsuspBarT (Q.left d) (r + s) d) b)
      ((evalBipairTail (P.left a) (Q.left b) (Univ.univEZ r s) a b).f
        (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u) ⊗ₜ[k]
          decTailInvMap (Q.left b) s b v))
  have hdiag_tot : (diagTotIso P Q).f
      (totIncl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) (r + s) z₀) =
      totIncl (cyclicSimplicial (P.boxtimes Q)) (r + s) ((diagLayerIso P Q (r + s)).f z₀) :=
    simplicialTotMap_incl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q))
      (cyclicSimplicial (P.boxtimes Q)) (diagLayerIso P Q) (diagLayerIso_natural P Q) (r + s) z₀
  have hd1 : (diagLayerIso P Q (r + s)).f z₀ =
      GComplex.sumIncl (fun p : (C.tensor D).Obj => unsuspBarT ((P.boxtimes Q).left p) (r + s) p)
        ((a, b) : (C.tensor D).Obj)
        ((diagTailIso (P.left a) (Q.left b) (r + s) a b).f
          ((evalBipairTail (P.left a) (Q.left b) (Univ.univEZ r s) a b).f
            (sgnPow (unsuspBarT (P.left a) r a) s (decTailInvMap (P.left a) r a u) ⊗ₜ[k]
              decTailInvMap (Q.left b) s b v))) := hdiag _
  refine (congrArg (fun w => (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f w)) hez).trans ?_
  refine (congrArg (fun t => (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
    (totIncl (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) (r + s) t))) hinner).trans ?_
  refine (congrArg (decHom (P.boxtimes Q)).f hdiag_tot).trans ?_
  refine (congrArg (fun t => (decHom (P.boxtimes Q)).f
    (totIncl (cyclicSimplicial (P.boxtimes Q)) (r + s) t)) hd1).trans ?_
  rw [decHom_incl, decLayer_incl, rawShuffleInternal_incl,
    ← decTail_diagTail_evalBipairTail_univEZ (P.left a) (Q.left b) r s a b u v]
  exact (rawBaseHom_incl (P.boxtimes Q) ((a, b) : (C.tensor D).Obj) (r + s) _).symm

/-- Raw cyclic Alexander–Whitney chain map `rawComplex (P ⊠ Q) → rawComplex P ⊗ rawComplex Q`. -/
def rawAlexanderWhitney (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom (rawComplex (P.boxtimes Q)) ((rawComplex P).tensor (rawComplex Q)) :=
  ((decHom P).tensorMap (decHom Q)).comp
    ((SimplicialGComplex.awHom (cyclicSimplicial P) (cyclicSimplicial Q)).comp
      ((diagTotIsoInv P Q).comp (decHomInv (P.boxtimes Q))))

/-- Raw contracting homotopy on `rawComplex (P ⊠ Q)` of bidegree `(-1, 0)`. -/
def rawEzHomotopy (P : Bimodule C C) (Q : Bimodule D D) :
    (rawComplex (P.boxtimes Q)).V →ₗ[k] (rawComplex (P.boxtimes Q)).V :=
  (decHom (P.boxtimes Q)).f ∘ₗ (diagTotIso P Q).f ∘ₗ
    SimplicialGComplex.ezHomotopy (cyclicSimplicial P) (cyclicSimplicial Q) ∘ₗ
    (diagTotIsoInv P Q).f ∘ₗ (decHomInv (P.boxtimes Q)).f

theorem rawEzHomotopy_deg (P : Bimodule C C) (Q : Bimodule D D)
    {h q : ℤ} {x : (rawComplex (P.boxtimes Q)).V} (hx : x ∈ (rawComplex (P.boxtimes Q)).deg h q) :
    rawEzHomotopy P Q x ∈ (rawComplex (P.boxtimes Q)).deg (h - 1) q :=
  (decHom (P.boxtimes Q)).deg_le _ _
    ((diagTotIso P Q).deg_le _ _
      (SimplicialGComplex.ezHomotopy_deg (cyclicSimplicial P) (cyclicSimplicial Q)
        ((diagTotIsoInv P Q).deg_le _ _ ((decHomInv (P.boxtimes Q)).deg_le _ _ hx))))

theorem rawEzHomotopy_contract (P : Bimodule C C) (Q : Bimodule D D)
    (x : (rawComplex (P.boxtimes Q)).V) :
    (rawComplex (P.boxtimes Q)).d (rawEzHomotopy P Q x) +
        rawEzHomotopy P Q ((rawComplex (P.boxtimes Q)).d x) =
      x - (rawShuffle P Q).f ((rawAlexanderWhitney P Q).f x) := by
  let X := cyclicSimplicial P
  let Y := cyclicSimplicial Q
  let z := (diagTotIsoInv P Q).f ((decHomInv (P.boxtimes Q)).f x)
  have h1 : (rawComplex (P.boxtimes Q)).d (rawEzHomotopy P Q x) =
      (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
        ((diagProd X Y).tot.d (SimplicialGComplex.ezHomotopy X Y z))) := by
    dsimp only [rawEzHomotopy, LinearMap.comp_apply, z]
    rw [← (decHom (P.boxtimes Q)).comm_apply, ← (diagTotIso P Q).comm_apply]
  have h2 : rawEzHomotopy P Q ((rawComplex (P.boxtimes Q)).d x) =
      (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
        (SimplicialGComplex.ezHomotopy X Y ((diagProd X Y).tot.d z))) := by
    dsimp only [rawEzHomotopy, LinearMap.comp_apply, z]
    rw [(decHomInv (P.boxtimes Q)).comm_apply, (diagTotIsoInv P Q).comm_apply]
  have h3 : (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f z) = x := by
    dsimp only [z]
    rw [show (diagTotIso P Q).f ((diagTotIsoInv P Q).f ((decHomInv (P.boxtimes Q)).f x)) =
        (decHomInv (P.boxtimes Q)).f x from
      LinearMap.congr_fun (congrArg GComplex.Hom.f (diagTotIso_comp_inv P Q)) _,
      show (decHom (P.boxtimes Q)).f ((decHomInv (P.boxtimes Q)).f x) = x from
        LinearMap.congr_fun (congrArg GComplex.Hom.f (decHom_comp_inv (P.boxtimes Q))) x]
  have h4 : (rawShuffle P Q).f ((rawAlexanderWhitney P Q).f x) =
      (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
        ((SimplicialGComplex.ezHom X Y).f ((SimplicialGComplex.awHom X Y).f z))) := by
    let y : (rawComplex P).V ⊗[k] (rawComplex Q).V := (rawAlexanderWhitney P Q).f x
    have hdec := LinearMap.congr_fun (decHom_diagTotIso_ezHom P Q) y
    refine hdec.symm.trans ?_
    simp only [LinearMap.comp_apply]
    congr 3
    have hcomp : TensorProduct.map (decHomInv P).f (decHomInv Q).f ∘ₗ
        TensorProduct.map (decHom P).f (decHom Q).f = LinearMap.id := by
      rw [← TensorProduct.map_comp,
        show (decHomInv P).f ∘ₗ (decHom P).f = LinearMap.id from
          congrArg GComplex.Hom.f (decHomInv_comp P),
        show (decHomInv Q).f ∘ₗ (decHom Q).f = LinearMap.id from
          congrArg GComplex.Hom.f (decHomInv_comp Q),
        TensorProduct.map_id]
    exact LinearMap.congr_fun hcomp ((SimplicialGComplex.awHom X Y).f z)
  rw [h1, h2, ← map_add, ← map_add, SimplicialGComplex.ezHomotopy_contract X Y z,
    map_sub, map_sub, h3, h4]

end RawShuffleComparison

/-! ### Section 6: Normalization factoring, cyclic Alexander–Whitney, and deformation retract -/

section NormalizedAW

variable {C D : DGCat k}

/-! #### Degenerate cyclic chains lie in `ker (normalize P)` -/

theorem normalizeTail_decTail_barDegen (P : Bimodule C C) (a : C.Obj) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (c : C.Obj) (t : (unsuspBarT (P.left a) n c).V),
      normalizeTail P a (n + 1) c (decTailMap (P.left a) (n + 1) c
        ((barDegenUnsusp (P.left a) n j c).f t)) = 0
  | n, ⟨0, _⟩, c, t => by
    change normalizeTail P a (n + 1) c
      (decTailMap (P.left a) (n + 1) c ((barDegenUnsusp (P.left a) n 0 c).f t)) = 0
    have hsid : sgnPow (C.Hom c c) n (C.id c) = C.id c := by
      dsimp [sgnPow]; split_ifs
      · rfl
      · exact C.sgn_id c
    rw [barDegenUnsusp_zero, decTailMap_succ, hsid, normalizeTail_gen, prepend_id]
  | n + 1, ⟨j + 1, hj⟩, c, t => by
    let j' : Fin (n + 1) := ⟨j, by omega⟩
    let φ : (unsuspBarT (P.left a) (n + 1) c).V →ₗ[k] Tail P a (n + 2) c :=
      normalizeTail P a (n + 2) c ∘ₗ decTailMap (P.left a) (n + 2) c ∘ₗ
        (barDegenUnsusp (P.left a) (n + 1) j'.succ c).f
    suffices h : φ = 0 from LinearMap.congr_fun h t
    refine unsuspBarT_ext fun b f u => ?_
    change normalizeTail P a (n + 2) c (decTailMap (P.left a) (n + 2) c
      ((barDegenUnsusp (P.left a) (n + 1) j'.succ c).f (unsuspGen (P.left a) n c b f u))) = 0
    rw [barDegenUnsusp_succ, decTailMap_succ, normalizeTail_gen,
      normalizeTail_decTail_barDegen P a n j' b u]
    dsimp only [prepend]
    rw [TensorProduct.tmul_zero, map_zero]

theorem normalize_decHom_mem_degen (P : Bimodule C C) {x : (cyclicSimplicial P).tot.V}
    (hx : x ∈ totDegenSubmodule (cyclicSimplicial P)) :
    normalize P ((decHom P).f x) = 0 := by
  classical
  have hle : totDegenSubmodule (cyclicSimplicial P) ≤
      LinearMap.ker (normalize P ∘ₗ (decHom P).f) := by
    refine iSup_le fun n => ?_
    cases n with
    | zero => simp [degenSubmodule]
    | succ m =>
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun j => ?_
      rintro _ ⟨y, rfl⟩
      change normalize P ((decHom P).f (totIncl (cyclicSimplicial P) (m + 1)
        (((cyclicSimplicial P).map (SimplexHom.codegen m j)).f y))) = 0
      rw [cyclicSimplicial_codegen]
      let φ : (unsuspLayer P m).V →ₗ[k] Chains P :=
        normalize P ∘ₗ (decHom P).f ∘ₗ totIncl (cyclicSimplicial P) (m + 1) ∘ₗ
          (cyclicDegen P m j).f
      suffices h0 : φ = 0 from LinearMap.congr_fun h0 y
      refine GComplex.sum_ext (A := fun a => unsuspBarT (P.left a) m a) fun a t => ?_
      change normalize P ((decHom P).f (totIncl (cyclicSimplicial P) (m + 1)
        ((cyclicDegen P m j).f (GComplex.sumIncl (fun d => unsuspBarT (P.left d) m d) a t)))) = 0
      rw [cyclicDegen_incl, decHom_incl, normalize_incl, decLayer_incl, normalizeLayer_incl]
      change GComplex.sumIncl (layerComplex P) (m + 1)
        (DirectSum.lof k C.Obj (fun a => Tail P a (m + 1) a) a
          (normalizeTail P a (m + 1) a
            (decTailMap (P.left a) (m + 1) a ((barDegenUnsusp (P.left a) m j a).f t)))) = 0
      rw [normalizeTail_decTail_barDegen P a m j a t, map_zero, map_zero]
  exact hle hx

theorem normalize_tensor_decHom_mem_degen (P : Bimodule C C) (Q : Bimodule D D)
    {z : ((cyclicSimplicial P).tot.tensor (cyclicSimplicial Q).tot).V}
    (hz : z ∈ tensorDegenSubmodule (cyclicSimplicial P) (cyclicSimplicial Q)) :
    ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
      (((decHom P).tensorMap (decHom Q)).f z) = 0 := by
  let Φ : ((cyclicSimplicial P).tot.tensor (cyclicSimplicial Q).tot).V →ₗ[k]
      ((complex P).tensor (complex Q)).V :=
    ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f ∘ₗ
      ((decHom P).tensorMap (decHom Q)).f
  have hle : tensorDegenSubmodule (cyclicSimplicial P) (cyclicSimplicial Q) ≤ LinearMap.ker Φ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨w, rfl⟩
      refine TensorProduct.inductionOn w (fun x y => ?_) (fun a b ha hb => by
        rw [LinearMap.mem_ker] at ha hb ⊢; rw [map_add, map_add, ha, hb, add_zero])
      rw [LinearMap.mem_ker]
      change ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
        (((decHom P).tensorMap (decHom Q)).f (x.val ⊗ₜ[k] y)) = 0
      have h1 : ((decHom P).tensorMap (decHom Q)).f (x.val ⊗ₜ[k] y) =
          (decHom P).f x.val ⊗ₜ[k] (decHom Q).f y := TensorProduct.map_tmul _ _ _ _
      have h2 : ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
          ((decHom P).f x.val ⊗ₜ[k] (decHom Q).f y) =
          (normalizeChainHom P).f ((decHom P).f x.val) ⊗ₜ[k]
            (normalizeChainHom Q).f ((decHom Q).f y) := TensorProduct.map_tmul _ _ _ _
      rw [h1, h2]
      have hx0 : (normalizeChainHom P).f ((decHom P).f x.val) = 0 :=
        normalize_decHom_mem_degen P x.property
      rw [hx0, TensorProduct.zero_tmul]
    · rintro _ ⟨w, rfl⟩
      refine TensorProduct.inductionOn w (fun x y => ?_) (fun a b ha hb => by
        rw [LinearMap.mem_ker] at ha hb ⊢; rw [map_add, map_add, ha, hb, add_zero])
      rw [LinearMap.mem_ker]
      change ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
        (((decHom P).tensorMap (decHom Q)).f (x ⊗ₜ[k] y.val)) = 0
      have h1 : ((decHom P).tensorMap (decHom Q)).f (x ⊗ₜ[k] y.val) =
          (decHom P).f x ⊗ₜ[k] (decHom Q).f y.val := TensorProduct.map_tmul _ _ _ _
      have h2 : ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
          ((decHom P).f x ⊗ₜ[k] (decHom Q).f y.val) =
          (normalizeChainHom P).f ((decHom P).f x) ⊗ₜ[k]
            (normalizeChainHom Q).f ((decHom Q).f y.val) := TensorProduct.map_tmul _ _ _ _
      rw [h1, h2]
      have hy0 : (normalizeChainHom Q).f ((decHom Q).f y.val) = 0 :=
        normalize_decHom_mem_degen Q y.property
      rw [hy0, TensorProduct.tmul_zero]
  exact hle hz

/-! #### Factoring through `normalize P` over any commutative ring `k` -/

private theorem directSum_lmap_ker_le {I : Type} [DecidableEq I]
    {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    {W : Type} [AddCommGroup W] [Module k W]
    (F : ∀ i, M i →ₗ[k] N i) (φ : (⨁ i, M i) →ₗ[k] W)
    (h : ∀ i, LinearMap.ker (F i) ≤ LinearMap.ker (φ ∘ₗ DirectSum.lof k I M i)) :
    LinearMap.ker (DirectSum.lmap F) ≤ LinearMap.ker φ := by
  classical
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← DirectSum.sum_support_of z, map_sum]
  have hsum : ∑ j ∈ z.support, DirectSum.of N j (F j (z j)) = 0 := by
    calc ∑ j ∈ z.support, DirectSum.of N j (F j (z j))
        = ∑ j ∈ z.support, DirectSum.lmap F (DirectSum.lof k I M j (z j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (DirectSum.lmap_lof F j (z j)).symm
      _ = DirectSum.lmap F (∑ j ∈ z.support, DirectSum.of M j (z j)) := (map_sum _ _ _).symm
      _ = DirectSum.lmap F z := by rw [DirectSum.sum_support_of z]
      _ = 0 := hz
  refine Finset.sum_eq_zero fun i hi_mem => ?_
  have hi : F i (z i) = 0 := by
    have hev := congrArg (DirectSum.component k I N i) hsum
    rw [map_sum, map_zero] at hev
    have hterm : ∀ j ∈ z.support,
        DirectSum.component k I N i (DirectSum.of N j (F j (z j))) =
          if j = i then F i (z i) else 0 := by
      intro j _
      change (DirectSum.of N j (F j (z j))) i = _
      split_ifs with hji
      · subst hji; exact DirectSum.of_eq_same j (F j (z j))
      · exact DirectSum.of_eq_of_ne j i (F j (z j)) (Ne.symm hji)
    rw [Finset.sum_congr rfl hterm] at hev
    simp only [Finset.sum_ite_eq', hi_mem, ↓reduceIte] at hev
    exact hev
  exact h i hi

private theorem ker_normalizeTail_le (P : Bimodule C C) (a : C.Obj)
    {W : Type} [AddCommGroup W] [Module k W] :
    ∀ (n : ℕ) (c : C.Obj) (ψ : (barT (P.left a) n c).V →ₗ[k] W),
      (∀ (m : ℕ) (hm : n = m + 1) (j : Fin (m + 1)) (t : (unsuspBarT (P.left a) m c).V),
        ψ (hm ▸ decTailMap (P.left a) (m + 1) c ((barDegenUnsusp (P.left a) m j c).f t)) = 0) →
      LinearMap.ker (normalizeTail P a n c) ≤ LinearMap.ker ψ
  | 0, _, _, _ => by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change x = 0 at hx
    rw [hx, map_zero]
  | n + 1, c, ψ, hψ => by
    classical
    refine directSum_lmap_ker_le
      (fun b => TensorProduct.map (reduce C b c) (normalizeTail P a n b)) ψ fun b => ?_
    let ψb : (C.Hom b c).V ⊗[k] (barT (P.left a) n b).V →ₗ[k] W :=
      ψ ∘ₗ DirectSum.lof k C.Obj (fun d => (C.Hom d c).V ⊗[k] (barT (P.left a) n d).V) b
    have hker_right : ∀ (f : (C.Hom b c).V),
        LinearMap.ker (normalizeTail P a n b) ≤
          LinearMap.ker (ψb ∘ₗ TensorProduct.mk k (C.Hom b c).V (barT (P.left a) n b).V f) := by
      intro f
      refine ker_normalizeTail_le P a n b _ fun m hm j t => ?_
      subst hm
      have hf' : sgnPow (C.Hom b c) (m + 1) (sgnPow (C.Hom b c) (m + 1) f) = f :=
        LinearMap.congr_fun (sgnPow_comp_sgnPow (C.Hom b c) (m + 1)) f
      have h0 := hψ (m + 1) rfl j.succ
        (unsuspGen (P.left a) m c b (sgnPow (C.Hom b c) (m + 1) f) t)
      rw [barDegenUnsusp_succ, decTailMap_succ, hf'] at h0
      exact h0
    let eT :=
      LinearMap.quotKerEquivOfSurjective (normalizeTail P a n b) (normalizeTail_surjective P a n b)
    let Φ₁_fun (f : (C.Hom b c).V) : Tail P a n b →ₗ[k] W :=
      (LinearMap.ker (normalizeTail P a n b)).liftQ
        (ψb ∘ₗ TensorProduct.mk k (C.Hom b c).V (barT (P.left a) n b).V f) (hker_right f) ∘ₗ
        eT.symm.toLinearMap
    have hΦ₁_apply : ∀ f y, Φ₁_fun f (normalizeTail P a n b y) = ψb (f ⊗ₜ[k] y) := by
      intro f y
      dsimp only [Φ₁_fun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hq : eT.symm (normalizeTail P a n b y) =
          (LinearMap.ker (normalizeTail P a n b)).mkQ y :=
        eT.symm_apply_apply ((LinearMap.ker (normalizeTail P a n b)).mkQ y)
      rw [hq]
      rfl
    let Φ₁ : (C.Hom b c).V →ₗ[k] (Tail P a n b →ₗ[k] W) :=
      { toFun := Φ₁_fun
        map_add' := fun f₁ f₂ =>
          LinearMap.ext ((normalizeTail_surjective P a n b).forall.2 fun y => by
            rw [LinearMap.add_apply, hΦ₁_apply, hΦ₁_apply, hΦ₁_apply, TensorProduct.add_tmul,
              map_add])
        map_smul' := fun r f =>
          LinearMap.ext ((normalizeTail_surjective P a n b).forall.2 fun y => by
            rw [RingHom.id_apply, LinearMap.smul_apply, hΦ₁_apply, hΦ₁_apply,
              ← TensorProduct.smul_tmul', map_smul]) }
    have hid_ker : identities C b c ≤ LinearMap.ker Φ₁ := by
      refine Submodule.span_le.2 fun u hu => ?_
      rcases hu with ⟨rfl, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine LinearMap.ext ((normalizeTail_surjective P a n b).forall.2 fun y => ?_)
      change Φ₁_fun (C.id b) (normalizeTail P a n b y) = 0
      rw [hΦ₁_apply]
      have h0 := hψ n rfl 0 (decTailInvMap (P.left a) n b y)
      have hsid : sgnPow (C.Hom b b) n (C.id b) = C.id b := by
        dsimp [sgnPow]; split_ifs
        · rfl
        · exact C.sgn_id b
      rw [barDegenUnsusp_zero, decTailMap_succ, hsid,
        show decTailMap (P.left a) n b (decTailInvMap (P.left a) n b y) = y from
          LinearMap.congr_fun (decTailMap_comp_inv (P.left a) n b) y] at h0
      exact h0
    let Φ₂ : Reduced C b c →ₗ[k] (Tail P a n b →ₗ[k] W) :=
      (identities C b c).liftQ Φ₁ hid_ker
    have hfac : TensorProduct.lift Φ₂ ∘ₗ
        TensorProduct.map (reduce C b c) (normalizeTail P a n b) = ψb := by
      refine TensorProduct.ext' fun f y => ?_
      rw [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
      exact hΦ₁_apply f y
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    change ψb z = 0
    rw [← LinearMap.congr_fun hfac z, LinearMap.comp_apply, hz, map_zero]

/-- Any linear map out of `rawComplex P` vanishing on degenerate cyclic chains vanishes on
`ker (normalizeChainHom P).f` (valid over any commutative ring `k`, with no splitting). -/
theorem ker_normalize_le_of_degen (P : Bimodule C C) {W : Type} [AddCommGroup W] [Module k W]
    (φ : (rawComplex P).V →ₗ[k] W)
    (h : ∀ x ∈ totDegenSubmodule (cyclicSimplicial P), φ ((decHom P).f x) = 0) :
    LinearMap.ker (normalizeChainHom P).f ≤ LinearMap.ker φ := by
  classical
  let φ' : RawChains P →ₗ[k] W := φ
  change LinearMap.ker (normalize P) ≤ LinearMap.ker φ'
  refine directSum_lmap_ker_le (fun n => normalizeLayer P n) φ' fun n => ?_
  refine directSum_lmap_ker_le (fun a => normalizeTail P a n a)
    (φ' ∘ₗ DirectSum.lof k ℕ (fun m => RawLayer P m) n) fun a => ?_
  refine ker_normalizeTail_le P a n a _ fun m hm j t => ?_
  subst hm
  have hmem : totIncl (cyclicSimplicial P) (m + 1)
      (((cyclicSimplicial P).map (SimplexHom.codegen m j)).f
        (GComplex.sumIncl (fun d => unsuspBarT (P.left d) m d) a t)) ∈
      totDegenSubmodule (cyclicSimplicial P) :=
    Submodule.mem_iSup_of_mem (m + 1)
      (Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem j ⟨_, rfl⟩))
  have h0 := h _ hmem
  rw [cyclicSimplicial_codegen] at h0
  change φ ((decHom P).f (totIncl (cyclicSimplicial P) (m + 1)
    ((cyclicDegen P m j).f (GComplex.sumIncl (fun d => unsuspBarT (P.left d) m d) a t)))) = 0 at h0
  rw [cyclicDegen_incl, decHom_incl, decLayer_incl] at h0
  have hlof : GComplex.sumIncl (rawLayerComplex P) (m + 1)
      (GComplex.sumIncl (fun d => barT (P.left d) (m + 1) d) a
        ((decTail (P.left a) (m + 1) a).f ((barDegenUnsusp (P.left a) m j a).f t))) =
      DirectSum.lof k ℕ (fun r => RawLayer P r) (m + 1)
        (DirectSum.lof k C.Obj (fun d => (barT (P.left d) (m + 1) d).V) a
          (decTailMap (P.left a) (m + 1) a ((barDegenUnsusp (P.left a) m j a).f t))) := by
    refine (lof_dec_irrel (N := fun r => RawLayer P r) _ inferInstance (m + 1) _).trans ?_
    exact congrArg (DirectSum.lof k ℕ (fun r => RawLayer P r) (m + 1))
      (lof_dec_irrel (N := fun d => (barT (P.left d) (m + 1) d).V) _ inferInstance a _)
  rw [hlof] at h0
  exact h0

/-- Descend a linear map out of `rawComplex P` vanishing on degenerate chains to `complex P`. -/
def factorThroughNormalize (P : Bimodule C C) {W : Type} [AddCommGroup W] [Module k W]
    (φ : (rawComplex P).V →ₗ[k] W)
    (h : ∀ x ∈ totDegenSubmodule (cyclicSimplicial P), φ ((decHom P).f x) = 0) :
    (complex P).V →ₗ[k] W :=
  (LinearMap.ker (normalizeChainHom P).f).liftQ φ (ker_normalize_le_of_degen P φ h) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective (normalizeChainHom P).f
      (normalize_surjective P)).symm.toLinearMap

theorem factorThroughNormalize_apply (P : Bimodule C C) {W : Type} [AddCommGroup W] [Module k W]
    (φ : (rawComplex P).V →ₗ[k] W)
    (h : ∀ x ∈ totDegenSubmodule (cyclicSimplicial P), φ ((decHom P).f x) = 0)
    (z : (rawComplex P).V) :
    factorThroughNormalize P φ h ((normalizeChainHom P).f z) = φ z := by
  dsimp only [factorThroughNormalize, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hq : (LinearMap.quotKerEquivOfSurjective (normalizeChainHom P).f
        (normalize_surjective P)).symm ((normalizeChainHom P).f z) =
      (LinearMap.ker (normalizeChainHom P).f).mkQ z :=
    (LinearMap.quotKerEquivOfSurjective (normalizeChainHom P).f
      (normalize_surjective P)).symm_apply_apply ((LinearMap.ker (normalizeChainHom P).f).mkQ z)
  rw [hq]
  rfl

/-! #### Cyclic Alexander–Whitney chain map and Eilenberg–Zilber deformation retract -/

theorem rawAW_vanishes_on_degen (P : Bimodule C C) (Q : Bimodule D D)
    (x : (cyclicSimplicial (P.boxtimes Q)).tot.V)
    (hx : x ∈ totDegenSubmodule (cyclicSimplicial (P.boxtimes Q))) :
    (((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f ∘ₗ
      (rawAlexanderWhitney P Q).f) ((decHom (P.boxtimes Q)).f x) = 0 := by
  rw [LinearMap.comp_apply]
  have hinv : (decHomInv (P.boxtimes Q)).f ((decHom (P.boxtimes Q)).f x) = x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (decHomInv_comp (P.boxtimes Q))) x
  have hraw : (rawAlexanderWhitney P Q).f ((decHom (P.boxtimes Q)).f x) =
      ((decHom P).tensorMap (decHom Q)).f
        ((SimplicialGComplex.awHom (cyclicSimplicial P) (cyclicSimplicial Q)).f
          ((diagTotIsoInv P Q).f x)) := by
    dsimp only [rawAlexanderWhitney, GComplex.Hom.comp, LinearMap.comp_apply]
    rw [hinv]
  rw [hraw]
  have hdiag : (diagTotIsoInv P Q).f x ∈
      totDegenSubmodule (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) :=
    simplicialTotMap_degen (cyclicSimplicial (P.boxtimes Q))
      (diagProd (cyclicSimplicial P) (cyclicSimplicial Q))
      (diagLayerIsoInv P Q) (diagLayerIsoInv_natural P Q) hx
  exact normalize_tensor_decHom_mem_degen P Q
    (SimplicialGComplex.awHom_maps_degen (cyclicSimplicial P) (cyclicSimplicial Q) hdiag)

/-- Underlying linear map of the normalized cyclic Alexander–Whitney map. -/
def alexanderWhitneyMap (P : Bimodule C C) (Q : Bimodule D D) :
    (complex (P.boxtimes Q)).V →ₗ[k] ((complex P).tensor (complex Q)).V :=
  factorThroughNormalize (P.boxtimes Q)
    (((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f ∘ₗ (rawAlexanderWhitney P Q).f)
    (rawAW_vanishes_on_degen P Q)

/-- Normalized cyclic Alexander–Whitney chain map
`Trace.complex (P.boxtimes Q) → (Trace.complex P).tensor (Trace.complex Q)`
(Route S K.9; X l.4119–4127). -/
def alexanderWhitney (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.Hom (complex (P.boxtimes Q)) ((complex P).tensor (complex Q)) where
  f := alexanderWhitneyMap P Q
  comm := LinearMap.ext ((normalize_surjective (P.boxtimes Q)).forall.2 fun z => by
    let N := normalizeChainHom (P.boxtimes Q)
    let N2 := (normalizeChainHom P).tensorMap (normalizeChainHom Q)
    have hnorm : ∀ w, alexanderWhitneyMap P Q (N.f w) = N2.f ((rawAlexanderWhitney P Q).f w) :=
      fun w => factorThroughNormalize_apply (P.boxtimes Q) _ _ w
    change alexanderWhitneyMap P Q ((complex (P.boxtimes Q)).d (N.f z)) =
      ((complex P).tensor (complex Q)).d (alexanderWhitneyMap P Q (N.f z))
    rw [← N.comm_apply z, hnorm, (rawAlexanderWhitney P Q).comm_apply z, N2.comm_apply, hnorm])
  deg_le h q y hy := by
    obtain ⟨z, hz, rfl⟩ := (normalizeChainHom (P.boxtimes Q)).surjective_deg
      (normalize_surjective (P.boxtimes Q)) hy
    have hnorm : alexanderWhitneyMap P Q ((normalizeChainHom (P.boxtimes Q)).f z) =
        ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
          ((rawAlexanderWhitney P Q).f z) :=
      factorThroughNormalize_apply (P.boxtimes Q) _ _ z
    change alexanderWhitneyMap P Q ((normalizeChainHom (P.boxtimes Q)).f z) ∈
      ((complex P).tensor (complex Q)).deg h q
    rw [hnorm]
    exact ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).deg_le h q
      ((rawAlexanderWhitney P Q).deg_le h q hz)

/-- `alexanderWhitney` intertwines `rawAlexanderWhitney` along `normalize`. -/
theorem alexanderWhitney_normalize (P : Bimodule C C) (Q : Bimodule D D)
    (z : (rawComplex (P.boxtimes Q)).V) :
    (alexanderWhitney P Q).f ((normalizeChainHom (P.boxtimes Q)).f z) =
      ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
        ((rawAlexanderWhitney P Q).f z) :=
  factorThroughNormalize_apply (P.boxtimes Q) _ (rawAW_vanishes_on_degen P Q) z

/-- Strict section identity: `alexanderWhitney ∘ shuffle = id` on normalized cyclic chains. -/
theorem alexanderWhitney_comp_shuffle (P : Bimodule C C) (Q : Bimodule D D)
    (z : ((complex P).tensor (complex Q)).V) :
    (alexanderWhitney P Q).f ((shuffle P Q).f z) = z := by
  refine TensorProduct.inductionOn z (fun x y => ?_) (fun a b ha hb => by
    rw [map_add, map_add, ha, hb])
  obtain ⟨u, rfl⟩ := normalize_surjective P x
  obtain ⟨v, rfl⟩ := normalize_surjective Q y
  let u' : (rawComplex P).V := u
  let v' : (rawComplex Q).V := v
  have hsh : (shuffle P Q).f (normalize P u ⊗ₜ[k] normalize Q v) =
      (normalizeChainHom (P.boxtimes Q)).f ((rawShuffle P Q).f (u' ⊗ₜ[k] v')) :=
    shuffleInternal_normalize P Q u v
  rw [hsh, alexanderWhitney_normalize P Q]
  let X := cyclicSimplicial P
  let Y := cyclicSimplicial Q
  let w : (X.tot.tensor Y.tot).V :=
    TensorProduct.map (decHomInv P).f (decHomInv Q).f (u' ⊗ₜ[k] v')
  have hraw : (rawAlexanderWhitney P Q).f ((rawShuffle P Q).f (u' ⊗ₜ[k] v')) =
      ((decHom P).tensorMap (decHom Q)).f
        ((SimplicialGComplex.awHom X Y).f ((SimplicialGComplex.ezHom X Y).f w)) := by
    have hdec := LinearMap.congr_fun (decHom_diagTotIso_ezHom P Q) (u' ⊗ₜ[k] v')
    refine (congrArg (rawAlexanderWhitney P Q).f hdec.symm).trans ?_
    change ((decHom P).tensorMap (decHom Q)).f
        ((SimplicialGComplex.awHom X Y).f ((diagTotIsoInv P Q).f
          ((decHomInv (P.boxtimes Q)).f ((decHom (P.boxtimes Q)).f
            ((diagTotIso P Q).f ((SimplicialGComplex.ezHom X Y).f w)))))) = _
    rw [show (decHomInv (P.boxtimes Q)).f ((decHom (P.boxtimes Q)).f
          ((diagTotIso P Q).f ((SimplicialGComplex.ezHom X Y).f w))) =
          (diagTotIso P Q).f ((SimplicialGComplex.ezHom X Y).f w) from
        LinearMap.congr_fun (congrArg GComplex.Hom.f (decHomInv_comp (P.boxtimes Q))) _,
      show (diagTotIsoInv P Q).f ((diagTotIso P Q).f ((SimplicialGComplex.ezHom X Y).f w)) =
          (SimplicialGComplex.ezHom X Y).f w from
        LinearMap.congr_fun (congrArg GComplex.Hom.f (diagTotIsoInv_comp P Q)) _]
  have hdec : ((decHom P).tensorMap (decHom Q)).f w = u' ⊗ₜ[k] v' := by
    dsimp only [w]
    have hcomp : TensorProduct.map (decHom P).f (decHom Q).f ∘ₗ
        TensorProduct.map (decHomInv P).f (decHomInv Q).f = LinearMap.id := by
      rw [← TensorProduct.map_comp,
        show (decHom P).f ∘ₗ (decHomInv P).f = LinearMap.id from
          congrArg GComplex.Hom.f (decHom_comp_inv P),
        show (decHom Q).f ∘ₗ (decHomInv Q).f = LinearMap.id from
          congrArg GComplex.Hom.f (decHom_comp_inv Q),
        TensorProduct.map_id]
    exact LinearMap.congr_fun hcomp (u' ⊗ₜ[k] v')
  have hdiff : ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f
      (((decHom P).tensorMap (decHom Q)).f
        ((SimplicialGComplex.awHom X Y).f ((SimplicialGComplex.ezHom X Y).f w) - w)) = 0 :=
    normalize_tensor_decHom_mem_degen P Q
      (SimplicialGComplex.awHom_comp_ezHom_sub_id_mem_degen X Y w)
  rw [map_sub, map_sub, sub_eq_zero, hdec] at hdiff
  rw [hraw, hdiff]
  exact TensorProduct.map_tmul (normalizeChainHom P).f (normalizeChainHom Q).f u' v'

theorem rawEzHomotopy_vanishes_on_degen (P : Bimodule C C) (Q : Bimodule D D)
    (x : (cyclicSimplicial (P.boxtimes Q)).tot.V)
    (hx : x ∈ totDegenSubmodule (cyclicSimplicial (P.boxtimes Q))) :
    ((normalizeChainHom (P.boxtimes Q)).f ∘ₗ rawEzHomotopy P Q)
      ((decHom (P.boxtimes Q)).f x) = 0 := by
  rw [LinearMap.comp_apply]
  have hinv : (decHomInv (P.boxtimes Q)).f ((decHom (P.boxtimes Q)).f x) = x :=
    LinearMap.congr_fun (congrArg GComplex.Hom.f (decHomInv_comp (P.boxtimes Q))) x
  have hraw : rawEzHomotopy P Q ((decHom (P.boxtimes Q)).f x) =
      (decHom (P.boxtimes Q)).f ((diagTotIso P Q).f
        (SimplicialGComplex.ezHomotopy (cyclicSimplicial P) (cyclicSimplicial Q)
          ((diagTotIsoInv P Q).f x))) := by
    dsimp only [rawEzHomotopy, LinearMap.comp_apply]
    rw [hinv]
  rw [hraw]
  have hdiag : (diagTotIsoInv P Q).f x ∈
      totDegenSubmodule (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) :=
    simplicialTotMap_degen (cyclicSimplicial (P.boxtimes Q))
      (diagProd (cyclicSimplicial P) (cyclicSimplicial Q))
      (diagLayerIsoInv P Q) (diagLayerIsoInv_natural P Q) hx
  have hhot : SimplicialGComplex.ezHomotopy (cyclicSimplicial P) (cyclicSimplicial Q)
      ((diagTotIsoInv P Q).f x) ∈
      totDegenSubmodule (diagProd (cyclicSimplicial P) (cyclicSimplicial Q)) :=
    SimplicialGComplex.ezHomotopy_maps_degen (cyclicSimplicial P) (cyclicSimplicial Q) hdiag
  have hback : (diagTotIso P Q).f
      (SimplicialGComplex.ezHomotopy (cyclicSimplicial P) (cyclicSimplicial Q)
        ((diagTotIsoInv P Q).f x)) ∈
      totDegenSubmodule (cyclicSimplicial (P.boxtimes Q)) :=
    simplicialTotMap_degen (diagProd (cyclicSimplicial P) (cyclicSimplicial Q))
      (cyclicSimplicial (P.boxtimes Q)) (diagLayerIso P Q) (diagLayerIso_natural P Q) hhot
  exact normalize_decHom_mem_degen (P.boxtimes Q) hback

/-- Contracting homotopy on normalized cyclic chains of bidegree `(-1, 0)`. -/
def ezHomotopy (P : Bimodule C C) (Q : Bimodule D D) :
    (complex (P.boxtimes Q)).V →ₗ[k] (complex (P.boxtimes Q)).V :=
  factorThroughNormalize (P.boxtimes Q)
    ((normalizeChainHom (P.boxtimes Q)).f ∘ₗ rawEzHomotopy P Q)
    (rawEzHomotopy_vanishes_on_degen P Q)

theorem ezHomotopy_normalize (P : Bimodule C C) (Q : Bimodule D D)
    (z : (rawComplex (P.boxtimes Q)).V) :
    ezHomotopy P Q ((normalizeChainHom (P.boxtimes Q)).f z) =
      (normalizeChainHom (P.boxtimes Q)).f (rawEzHomotopy P Q z) :=
  factorThroughNormalize_apply (P.boxtimes Q) _ _ z

/-- `ezHomotopy` lowers homological degree by 1 and preserves quantum degree. -/
theorem ezHomotopy_deg (P : Bimodule C C) (Q : Bimodule D D)
    {h q : ℤ} {x : (complex (P.boxtimes Q)).V} (hx : x ∈ (complex (P.boxtimes Q)).deg h q) :
    ezHomotopy P Q x ∈ (complex (P.boxtimes Q)).deg (h - 1) q := by
  obtain ⟨z, hz, rfl⟩ := (normalizeChainHom (P.boxtimes Q)).surjective_deg
    (normalize_surjective (P.boxtimes Q)) hx
  rw [ezHomotopy_normalize P Q z]
  exact (normalizeChainHom (P.boxtimes Q)).deg_le (h - 1) q (rawEzHomotopy_deg P Q hz)

/-- Contracting homotopy identity `d h + h d = id - shuffle ∘ alexanderWhitney`. -/
theorem ezHomotopy_contract (P : Bimodule C C) (Q : Bimodule D D)
    (x : (complex (P.boxtimes Q)).V) :
    (complex (P.boxtimes Q)).d (ezHomotopy P Q x) +
        ezHomotopy P Q ((complex (P.boxtimes Q)).d x) =
      x - (shuffle P Q).f ((alexanderWhitney P Q).f x) := by
  obtain ⟨z, rfl⟩ := normalize_surjective (P.boxtimes Q) x
  let N := normalizeChainHom (P.boxtimes Q)
  have hsh : (shuffle P Q).f ((alexanderWhitney P Q).f (N.f z)) =
      N.f ((rawShuffle P Q).f ((rawAlexanderWhitney P Q).f z)) := by
    rw [alexanderWhitney_normalize P Q z]
    have hf : (shuffle P Q).f ∘ₗ ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f =
        N.f ∘ₗ (rawShuffle P Q).f :=
      TensorProduct.ext' fun u v => by
        change (shuffleInternal P Q).f
          (((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f (u ⊗ₜ[k] v)) =
          N.f ((rawShuffleInternal P Q).f (u ⊗ₜ[k] v))
        rw [show ((normalizeChainHom P).tensorMap (normalizeChainHom Q)).f (u ⊗ₜ[k] v) =
          (normalizeChainHom P).f u ⊗ₜ[k] (normalizeChainHom Q).f v from
            TensorProduct.map_tmul _ _ u v]
        exact shuffleInternal_normalize P Q u v
    exact LinearMap.congr_fun hf ((rawAlexanderWhitney P Q).f z)
  change (complex (P.boxtimes Q)).d (ezHomotopy P Q (N.f z)) +
      ezHomotopy P Q ((complex (P.boxtimes Q)).d (N.f z)) =
    N.f z - (shuffle P Q).f ((alexanderWhitney P Q).f (N.f z))
  rw [ezHomotopy_normalize P Q z, ← N.comm_apply z, ezHomotopy_normalize P Q _,
    ← N.comm_apply (rawEzHomotopy P Q z), ← map_add, rawEzHomotopy_contract P Q z,
    map_sub, hsh]

/-- Full bigraded Eilenberg–Zilber deformation retract for normalized cyclic Hochschild chains
(Route S K.9; F l.254–266, 562–576; X l.4115–4127). -/
def ezDeformationRetract (P : Bimodule C C) (Q : Bimodule D D) :
    GComplex.DeformationRetract (complex (P.boxtimes Q)) ((complex P).tensor (complex Q)) where
  project := alexanderWhitney P Q
  embed := shuffle P Q
  homotopy := ezHomotopy P Q
  homotopy_deg := ezHomotopy_deg P Q
  project_include := alexanderWhitney_comp_shuffle P Q
  contract := ezHomotopy_contract P Q

/-- The cyclic Alexander–Whitney chain map is a quasi-isomorphism over any commutative ring `k`. -/
theorem alexanderWhitney_quasiIso (P : Bimodule C C) (Q : Bimodule D D) :
    (alexanderWhitney P Q).QuasiIso :=
  (ezDeformationRetract P Q).project_quasiIso

/-- The cyclic Eilenberg–Zilber shuffle is a quasi-isomorphism over any commutative ring `k`. -/
theorem shuffle_quasiIso (P : Bimodule C C) (Q : Bimodule D D) :
    (shuffle P Q).QuasiIso :=
  (ezDeformationRetract P Q).embed_quasiIso

/-- On length-zero coefficients, `alexanderWhitney` sends `x ⊗ y` to
`insertZero x ⊗ insertZero y`. -/
theorem alexanderWhitney_insertZero (P : Bimodule C C) (Q : Bimodule D D)
    (a : C.Obj) (b : D.Obj) (x : (P.obj a a).V) (y : (Q.obj b b).V) :
    (alexanderWhitney P Q).f (insertZero (P.boxtimes Q) (a, b) (x ⊗ₜ[k] y)) =
      insertZero P a x ⊗ₜ[k] insertZero Q b y := by
  rw [← shuffle_insertZero P Q a b x y, alexanderWhitney_comp_shuffle]

end NormalizedAW

end ExoticS4.Strict.Trace
