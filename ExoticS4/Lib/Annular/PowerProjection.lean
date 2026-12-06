module

public import ExoticS4.Lib.Homological.Koszul
public import ExoticS4.Lib.Homological.RelativeBound
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Quantum-weight-zero projection on a coherent power cut

On normalized power Homs with chains in `h ≤ 0` and `h + q ≥ 0`, quantum
weight zero consists only of bidegree `(0,0)`. Its projector preserves
composition on the entire cut dg category (X 3934–3938, 3976–3984).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Chain support of the normalized power cut, before adjoining shifts or cones. -/
def PowerCutSupport (C : DGCat k) : Prop :=
  ∀ a b h q, 0 < h ∨ h + q < 0 → (C.Hom a b).deg h q = ⊥

variable (support : PowerCutSupport C)

include support in
private theorem support_of_ne {a b : C.Obj} {h q : ℤ} {x : (C.Hom a b).V}
    (hx : x ∈ (C.Hom a b).deg h q) (hne : x ≠ 0) : h ≤ 0 ∧ 0 ≤ h + q :=
  ⟨le_of_not_gt fun hpos => hne ((support a b h q (Or.inl hpos)).le hx),
    le_of_not_gt fun hneg => hne ((support a b h q (Or.inr hneg)).le hx)⟩

/-- Weight-zero projection on one normalized power Hom. -/
def powerProjectionMap (support : PowerCutSupport C) (a b : C.Obj) :
    GComplex.Hom (C.Hom a b) (C.Hom a b) where
  f := (C.Hom a b).proj (0, 0)
  comm := by
    let A := C.Hom a b
    have prev (x : A.V) : A.proj (-1, 0) x = 0 :=
      (support a b (-1) 0 (Or.inr (by decide))).le (A.proj_mem (-1, 0) x)
    have next (x : A.V) : A.d (A.proj (0, 0) x) = 0 :=
      (support a b 1 0 (Or.inl (by decide))).le (A.d_deg 0 0 _ (A.proj_mem (0, 0) x))
    exact LinearMap.ext fun x => calc
      A.proj (0, 0) (A.d x) = A.d (A.proj (-1, 0) x) := by
        simpa using (A.d_proj_shift (-1, 0) x).symm
      _ = A.d (A.proj (0, 0) x) := (congrArg A.d (prev x)).trans ((map_zero _).trans (next x).symm)
  deg_le h q x hx := by
    change (C.Hom a b).proj (0, 0) x ∈ (C.Hom a b).deg h q
    by_cases hp : (h, q) = ((0, 0) : ℤ × ℤ)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact (C.Hom a b).proj_mem (0, 0) x
    · exact (C.Hom a b).proj_of_mem_ne hp hx ▸ zero_mem _

include support in
private theorem projected_comp {a b c : C.Obj} {h q t r : ℤ}
    {x : (C.Hom b c).V} {y : (C.Hom a b).V}
    (hx : x ∈ (C.Hom b c).deg h q) (hy : y ∈ (C.Hom a b).deg t r) :
    (C.Hom a c).proj (0, 0) (C.compL a b c x y) =
      C.compL a b c ((C.Hom b c).proj (0, 0) x) ((C.Hom a b).proj (0, 0) y) := by
  by_cases h0 : x = 0
  · simp [h0]
  by_cases t0 : y = 0
  · simp [t0]
  have hx' := support_of_ne support hx h0
  have hy' := support_of_ne support hy t0
  have hxy := C.compL_mem a b c hx hy rfl rfl
  by_cases sum : (h + t, q + r) = ((0, 0) : ℤ × ℤ)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : h = 0 ∧ q = 0 ∧ t = 0 ∧ r = 0 := by
      simp only [Prod.mk.injEq] at sum
      omega
    rw [(C.Hom a c).proj_of_mem _ hxy, (C.Hom b c).proj_of_mem _ hx, (C.Hom a b).proj_of_mem _ hy]
  · rw [(C.Hom a c).proj_of_mem_ne sum hxy]
    by_cases ha : (h, q) = ((0, 0) : ℤ × ℤ)
    · have hb : (t, r) ≠ ((0, 0) : ℤ × ℤ) := fun hb => sum (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        rfl)
      simp [(C.Hom a b).proj_of_mem_ne hb hy]
    · simp [(C.Hom b c).proj_of_mem_ne ha hx]

/-- The strict unital dg projector on the coherent model of the unshifted powers. -/
def powerProjection : DGFunctor C C where
  obj := id
  map := powerProjectionMap support
  map_id a := (C.Hom a a).proj_of_mem _ (C.id_deg a)
  map_comp a b c f g := by
    let p := fun a b => (C.Hom a b).proj (0, 0)
    have h : p a c ∘ₗ (C.comp a b c).f =
        (C.comp a b c).f ∘ₗ TensorProduct.map (p b c) (p a b) :=
      GComplex.tensor_hom_ext _ _ fun _ _ _ _ _ _ hx hy => projected_comp support hx hy
    exact LinearMap.congr_fun h (g ⊗ₜ[k] f)

/-- Applying the projection twice changes no arrow a second time. -/
theorem powerProjection_idempotent (a b : C.Obj) (x : (C.Hom a b).V) :
    ((powerProjection support).map a b).f (((powerProjection support).map a b).f x) =
      ((powerProjection support).map a b).f x :=
  (C.Hom a b).proj_of_mem _ ((C.Hom a b).proj_mem _ x)

/-- The ordinary action on the weight-zero matching spaces. These are linear
maps of the underlying tensor powers (and dual powers) of the constant group.
No positive-weight or derived action is an input (X 3934–3938, 3962–3964). -/
structure WeightZeroAction (C : DGCat k) where
  /-- Underlying module of the ordinary representation at the given object. -/
  space : C.Obj → ModuleCat k
  /-- Linear action of the bidegree-zero intertwiners. -/
  act : ∀ a b, ↥((C.Hom a b).deg 0 0) →ₗ[k] space a →ₗ[k] space b
  unit : ∀ a (x : space a), act a a ⟨C.id a, C.id_deg a⟩ x = x
  comp : ∀ a b c (f : (C.Hom a b).deg 0 0) (g : (C.Hom b c).deg 0 0) (x : space a),
    act b c g (act a b f x) =
      act a c ⟨C.compL a b c g f, C.compL_mem a b c g.property f.property rfl rfl⟩ x

variable (ρ : WeightZeroAction C)

/-- The map to the ordinary representation uses only the projected component. -/
def WeightZeroAction.onArrow (a b : C.Obj) :
    (C.Hom a b).V →ₗ[k] ρ.space a →ₗ[k] ρ.space b :=
  (ρ.act a b).comp (((C.Hom a b).proj (0, 0)).codRestrict _ ((C.Hom a b).proj_mem (0, 0)))

/-- The matching action extends to a left dg coefficient on the power cut. -/
def WeightZeroAction.coefficient : C.LeftModule where
  obj a := GComplex.ofModule (ρ.space a)
  act a b :=
    { f := TensorProduct.lift (ρ.onArrow a b)
      comm := by
        refine TensorProduct.ext' fun f (x : ρ.space a) => ?_
        have hz : (C.Hom a b).d (((C.Hom a b).proj (0, 0)) f) = 0 :=
          (support a b 1 0 (Or.inl (by decide))).le
            ((C.Hom a b).d_deg 0 0 _ ((C.Hom a b).proj_mem (0, 0) f))
        have hp : (C.Hom a b).proj (0, 0) ((C.Hom a b).d f) = 0 :=
          ((powerProjectionMap support a b).comm_apply f).trans hz
        have ha : ρ.onArrow a b ((C.Hom a b).d f) = 0 :=
          (congrArg (ρ.act a b) (Subtype.ext hp)).trans (map_zero _)
        change TensorProduct.lift (ρ.onArrow a b)
          ((C.Hom a b).d f ⊗ₜ[k] x + (C.Hom a b).sgn f ⊗ₜ[k] (0 : ρ.space a)) = 0
        simp only [tmul_zero, add_zero, lift.tmul, ha, LinearMap.zero_apply]
      deg_le h q := GComplex.tensorDeg_le _ _ fun t r f x hf hx => by
        change ρ.space a at x
        change TensorProduct.lift (ρ.onArrow a b) (f ⊗ₜ[k] x) ∈ (GComplex.ofModule _).deg h q
        erw [TensorProduct.lift.tmul]
        by_cases hf0 : (t, r) = ((0, 0) : ℤ × ℤ)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf0
          by_cases hx0 : h = 0 ∧ q = 0
          · obtain ⟨rfl, rfl⟩ := hx0
            exact GComplex.mem_ofModule_deg_zero _ _
          · change x ∈ (if h - 0 = 0 ∧ q - 0 = 0 then ⊤ else ⊥ : Submodule k (ρ.space a)) at hx
            have h0 : x = 0 := by
              simpa only [sub_zero, ite_eq_right hx0, Submodule.mem_bot] using hx
            rw [h0, map_zero]
            exact zero_mem _
        · have h0 : ρ.onArrow a b f = 0 :=
            (congrArg (ρ.act a b) (Subtype.ext ((C.Hom a b).proj_of_mem_ne hf0 hf))).trans
              (map_zero _)
          rw [h0, LinearMap.zero_apply]
          exact zero_mem _ }
  id_act a x := by
    change TensorProduct.lift (ρ.onArrow a a) (C.id a ⊗ₜ[k] (x : ρ.space a)) = x
    erw [TensorProduct.lift.tmul]
    exact (congrArg (fun z => ρ.act a a z x)
      (Subtype.ext ((powerProjection support).map_id a))).trans (ρ.unit a x)
  act_act a b c f g x := by
    change TensorProduct.lift (ρ.onArrow b c)
        (g ⊗ₜ[k] TensorProduct.lift (ρ.onArrow a b) (f ⊗ₜ[k] (x : ρ.space a))) =
      TensorProduct.lift (ρ.onArrow a c) (C.compL a b c g f ⊗ₜ[k] x)
    erw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact (ρ.comp a b c _ _ x).trans (congrArg (fun z => ρ.act a c z x)
      (Subtype.ext ((powerProjection support).map_comp a b c f g).symm))

end ExoticS4.Annular
