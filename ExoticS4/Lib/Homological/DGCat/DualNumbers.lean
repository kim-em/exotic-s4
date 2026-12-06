module

public import ExoticS4.Lib.Homological.DGCat.BarProduct
public import ExoticS4.Lib.Homological.DGCat.BarBalance

/-!
# The split dual-number extension of a dg category

The coefficient `η` has bidegree `(2, -2)` (X l.5074–5075).
We retain both coordinates when extending Homs, functors, and module
actions in the diagram of X l.7737–7745 and l.7997–8014.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

namespace GComplex

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- Multiply the bidegrees by the formal coefficient `η` in the sense of
placing the same vectors in bidegrees shifted by `(2, -2)`. -/
@[reducible] def etaShift (A : GComplex k) : GComplex k where
  V := A.V
  deg h q := A.deg (h - 2) (q + 2)
  d := A.d
  sgn := A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 - 2, p.2 + 2), fun p => (p.1 + 2, p.2 - 2),
      fun p => by simp, fun p => by simp⟩
  d_sq := A.d_sq
  d_deg h q x hx := by
    convert A.d_deg (h - 2) (q + 2) x hx using 2; omega
  sgn_deg h q x hx := by
    simpa only [Int.negOnePow_sub, Int.negOnePow_even 2 ⟨1, rfl⟩, inv_one, mul_one]
      using A.sgn_deg (h - 2) (q + 2) x hx

/-- The split scalar extension, viewed over the original coefficient ring. -/
@[reducible] def dualNumbers (A : GComplex k) : GComplex k :=
  A.prod A.etaShift

/-- Apply the same chain map to the constant and infinitesimal coordinates. -/
def Hom.dualNumbers (f : Hom A B) : Hom A.dualNumbers B.dualNumbers :=
  (f.comp (Hom.fst _ _)).prodMk
    ((show Hom A.etaShift B.etaShift from ⟨f.f, f.comm,
      fun h q => f.deg_le (h - 2) (q + 2)⟩).comp (Hom.snd _ _))

@[simp] theorem Hom.dualNumbers_apply (f : Hom A B) (x : A.dualNumbers.V) :
    f.dualNumbers.f x = (f.f x.1, f.f x.2) := rfl

/-- The underlying linear map of a bilinear operation extended by `η² = 0`. -/
def dualNumbers₂Linear (μ : Hom (A.tensor B) D) :
    (A.V × A.V) ⊗[k] (B.V × B.V) →ₗ[k] D.V × D.V :=
  LinearMap.prod (μ.f ∘ₗ TensorProduct.map (LinearMap.fst k A.V A.V)
      (LinearMap.fst k B.V B.V))
    ((μ.f ∘ₗ TensorProduct.map (LinearMap.fst k A.V A.V) (LinearMap.snd k B.V B.V)) +
      (μ.f ∘ₗ TensorProduct.map (LinearMap.snd k A.V A.V) (LinearMap.fst k B.V B.V)))

private theorem dualNumbers₂Linear_tmul (μ : Hom (A.tensor B) D)
    (x : A.V × A.V) (y : B.V × B.V) :
    dualNumbers₂Linear μ (x ⊗ₜ[k] y) =
      (μ.f (x.1 ⊗ₜ[k] y.1), μ.f (x.1 ⊗ₜ[k] y.2) + μ.f (x.2 ⊗ₜ[k] y.1)) := by
  change (μ.f (TensorProduct.map (LinearMap.fst k A.V A.V) (LinearMap.fst k B.V B.V)
        (x ⊗ₜ[k] y)),
      μ.f (TensorProduct.map (LinearMap.fst k A.V A.V) (LinearMap.snd k B.V B.V)
        (x ⊗ₜ[k] y)) +
      μ.f (TensorProduct.map (LinearMap.snd k A.V A.V) (LinearMap.fst k B.V B.V)
        (x ⊗ₜ[k] y))) = _
  simp only [TensorProduct.map_tmul, LinearMap.fst_apply, LinearMap.snd_apply]

/-- Extend a bilinear operation by `η² = 0`. This is used for compositions,
both actions, and both pairings in a balancing comparison. -/
def Hom.dualNumbers₂ (μ : Hom (A.tensor B) D) :
    Hom (A.dualNumbers.tensor B.dualNumbers) D.dualNumbers where
  f := dualNumbers₂Linear μ
  comm := by
    apply TensorProduct.ext'
    intro x y
    change dualNumbers₂Linear μ ((A.dualNumbers.tensor B.dualNumbers).d (x ⊗ₜ[k] y)) =
      LinearMap.prodMap D.d D.d (dualNumbers₂Linear μ (x ⊗ₜ[k] y))
    rw [tensor_d_tmul, map_add]
    change dualNumbers₂Linear μ ((A.d x.1, A.d x.2) ⊗ₜ[k] y) +
      dualNumbers₂Linear μ ((A.sgn x.1, A.sgn x.2) ⊗ₜ[k] (B.d y.1, B.d y.2)) =
      LinearMap.prodMap D.d D.d (dualNumbers₂Linear μ (x ⊗ₜ[k] y))
    rw [dualNumbers₂Linear_tmul, dualNumbers₂Linear_tmul, dualNumbers₂Linear_tmul]
    apply Prod.ext
    · exact (congrArg μ.f (tensor_d_tmul A B x.1 y.1)).symm.trans
        (μ.comm_apply (x.1 ⊗ₜ[k] y.1))
        |> fun h => (μ.f.map_add _ _).symm.trans h
    · change (_ + _) + (_ + _) = D.d (_ + _)
      rw [D.d.map_add, ← μ.comm_apply (x.1 ⊗ₜ[k] y.2), ← μ.comm_apply (x.2 ⊗ₜ[k] y.1)]
      have h (x : A.V) (y : B.V) : μ.f ((A.tensor B).d (x ⊗ₜ[k] y)) =
          μ.f (A.d x ⊗ₜ[k] y) + μ.f (A.sgn x ⊗ₜ[k] B.d y) :=
        (congrArg μ.f (tensor_d_tmul A B x y)).trans (μ.f.map_add _ _)
      exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (h x.1 y.2).symm (h x.2 y.1).symm)
  deg_le h q := tensorDeg_le _ _ fun a b x y hx hy => by
    change dualNumbers₂Linear μ (x ⊗ₜ[k] y) ∈ (D.deg h q).prod (D.deg (h - 2) (q + 2))
    rw [dualNumbers₂Linear_tmul]
    exact ⟨μ.deg_le h q (tmul_mem_tensorDeg A B hx.1 hy.1 (by omega) (by omega)),
      add_mem (μ.deg_le (h - 2) (q + 2)
        (tmul_mem_tensorDeg A B hx.1 hy.2 (by omega) (by omega)))
      (μ.deg_le (h - 2) (q + 2) (tmul_mem_tensorDeg A B hx.2 hy.1 (by omega) (by omega)))⟩

/-- The infinitesimal coefficient uses one infinitesimal input at a time. -/
@[simp] theorem Hom.dualNumbers₂_tmul (μ : Hom (A.tensor B) D)
    (x : A.dualNumbers.V) (y : B.dualNumbers.V) :
    μ.dualNumbers₂.f (x ⊗ₜ[k] y) =
      (μ.f (x.1 ⊗ₜ[k] y.1), μ.f (x.1 ⊗ₜ[k] y.2) + μ.f (x.2 ⊗ₜ[k] y.1)) :=
  dualNumbers₂Linear_tmul μ x y

/-- Scalar extension preserves a square intertwining a bilinear operation
(X l.7837–7842, 7997–8001). -/
theorem Hom.dualNumbers₂_natural {A' B' D' : GComplex k}
    (μ : Hom (A.tensor B) D) (μ' : Hom (A'.tensor B') D')
    (f : Hom A A') (g : Hom B B') (h : Hom D D')
    (hn : ∀ x y, h.f (μ.f (x ⊗ₜ[k] y)) = μ'.f (f.f x ⊗ₜ[k] g.f y))
    (x : A.dualNumbers.V) (y : B.dualNumbers.V) :
    h.dualNumbers.f (μ.dualNumbers₂.f (x ⊗ₜ[k] y)) =
      μ'.dualNumbers₂.f (f.dualNumbers.f x ⊗ₜ[k] g.dualNumbers.f y) := by
  rw [Hom.dualNumbers₂_tmul, Hom.dualNumbers_apply, Hom.dualNumbers_apply,
    Hom.dualNumbers_apply, Hom.dualNumbers₂_tmul]
  exact Prod.ext (hn x.1 y.1)
    ((h.f.map_add _ _).trans (congrArg₂ (· + ·) (hn x.1 y.2) (hn x.2 y.1)))

/-- Split scalar extension commutes with cohomology, with the shifted
infinitesimal coordinate (X l.7737–7739). -/
noncomputable def dualNumbersCohomology (A : GComplex k) :
    A.dualNumbers.H ≃ₗ[k] A.H × A.etaShift.H :=
  LinearEquiv.ofBijective (LinearMap.prod (Hom.fst A A.etaShift).mapH
    (Hom.snd A A.etaShift).mapH) (prod_jointlyQuasiIso A A.etaShift)

/-- A class reducing to zero has a representative in the infinitesimal
coordinate of the split model (X l.7737–7739, 8086–8087). -/
theorem exists_cls_infinitesimal {z : A.dualNumbers.H}
    (hz : (Hom.fst A A.etaShift).mapH z = 0) :
    ∃ (x : A.V) (hx : A.d x = 0),
      z = A.dualNumbers.cls (0, x) (Prod.ext A.d.map_zero hx) := by
  obtain ⟨⟨x₀, x₁⟩, h, rfl⟩ := exists_cls z
  have h₀ : A.d x₀ = 0 := congrArg Prod.fst h
  have h₁ : A.d x₁ = 0 := congrArg Prod.snd h
  obtain ⟨w, hw⟩ := (A.cls_eq_zero_iff_exists x₀ h₀).mp hz
  refine ⟨x₁, h₁, A.dualNumbers.cls_eq_of_sub_eq_d _ _ (w, 0) ?_⟩
  exact Prod.ext (hw.trans (sub_zero x₀).symm) (A.d.map_zero.trans (sub_self x₁).symm)

/-- Products of two cohomology classes in the reduction kernel vanish,
including each composition or action in the extended diagram
(X l.8012–8014, 8086–8087). -/
theorem Hom.dualNumbers₂_mapH₂_eq_zero (μ : Hom (A.tensor B) D)
    {x : A.dualNumbers.H} {y : B.dualNumbers.H}
    (hx : (Hom.fst A A.etaShift).mapH x = 0)
    (hy : (Hom.fst B B.etaShift).mapH y = 0) :
    μ.dualNumbers₂.mapH₂ x y = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_cls_infinitesimal hx
  obtain ⟨y, hy, rfl⟩ := exists_cls_infinitesimal hy
  rw [Hom.mapH₂_cls]
  apply (D.dualNumbers.cls_eq_zero_iff_exists _ _).mpr
  refine ⟨0, ?_⟩
  rw [D.dualNumbers.d.map_zero, Hom.dualNumbers₂_tmul]
  let f : A.V ⊗[k] B.V →ₗ[k] D.V := μ.f
  change (0, 0) = (f (0 ⊗ₜ[k] 0), f (0 ⊗ₜ[k] y) + f (x ⊗ₜ[k] 0))
  rw [zero_tmul, zero_tmul, tmul_zero, map_zero, add_zero]


end GComplex

namespace DGCat

open GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The dual-number category on the constant objects, with composition
extended by the even coefficient `η` (X l.7737–7745). -/
@[reducible] def dualNumbers (C : DGCat k) : DGCat k where
  Obj := C.Obj
  Hom a b := (C.Hom a b).dualNumbers
  comp a b c := (C.comp a b c).dualNumbers₂
  id a := (C.id a, 0)
  id_deg a := ⟨C.id_deg a, zero_mem _⟩
  id_closed a := Prod.ext (C.id_closed a) ((C.Hom a a).d.map_zero)
  id_comp a b f := by
    rw [Hom.dualNumbers₂_tmul]
    exact Prod.ext (C.id_comp a b f.1)
      (by
        change C.compL a b b (C.id b) f.2 + C.compL a b b 0 f.1 = _
        rw [LinearMap.map_zero₂, add_zero, C.id_compL])
  comp_id a b f := by
    rw [Hom.dualNumbers₂_tmul]
    exact Prod.ext (C.comp_id a b f.1)
      (by
        change C.compL a a b f.1 0 + C.compL a a b f.2 (C.id a) = _
        rw [map_zero, zero_add, C.compL_id])
  assoc a b c e f g t := by
    rw [Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul,
      Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul]
    exact Prod.ext (C.assoc a b c e f.1 g.1 t.1)
      (by
        change C.compL a b e (C.compL b c e t.1 g.1) f.2 +
          C.compL a b e (C.compL b c e t.1 g.2 + C.compL b c e t.2 g.1) f.1 =
          C.compL a c e t.1 (C.compL a b c g.1 f.2 + C.compL a b c g.2 f.1) +
          C.compL a c e t.2 (C.compL a b c g.1 f.1)
        rw [LinearMap.map_add₂, map_add, C.compL_assoc, C.compL_assoc, C.compL_assoc, add_assoc])

/-- Inclusion of the original diagram as constant coefficients. -/
def dualNumbersIncl (C : DGCat k) : DGFunctor C C.dualNumbers where
  obj := fun a => a
  map _ _ := Hom.inl _ _
  map_id _ := rfl
  map_comp a b c f g := by
    change ((C.comp a b c).f (g ⊗ₜ[k] f), 0) =
      (C.comp a b c).dualNumbers₂.f ((g, 0) ⊗ₜ[k] (f, 0))
    rw [Hom.dualNumbers₂_tmul]
    refine Prod.ext rfl ?_
    change 0 = C.compL a b c g 0 + C.compL a b c 0 f
    rw [map_zero, LinearMap.map_zero₂, add_zero]

/-- Reduction on the same objects and Homs. -/
def dualNumbersReduce (C : DGCat k) : DGFunctor C.dualNumbers C where
  obj := fun a => a
  map _ _ := Hom.fst _ _
  map_id _ := rfl
  map_comp a b c f g := by
    change Prod.fst ((C.comp a b c).dualNumbers₂.f (g ⊗ₜ[k] f)) = _
    rw [Hom.dualNumbers₂_tmul]
    rfl

/-- Extend a placement or a sewing arrow, keeping its maps on objects
and using the same coefficient extension on every Hom (X l.7997–8001). -/
def DGFunctor.dualNumbers (F : DGFunctor C D) : DGFunctor C.dualNumbers D.dualNumbers where
  obj := F.obj
  map a b := (F.map a b).dualNumbers
  map_id a := by
    change ((F.map a a).f (C.id a), (F.map a a).f 0) = (D.id (F.obj a), 0)
    rw [F.map_id, map_zero]
  map_comp a b c f g :=
    Hom.dualNumbers₂_natural _ _ (F.map b c) (F.map a b) (F.map a c)
      (fun y x => F.map_comp a b c x y) g f


/-- Extend the left endpoint of the same sewn diagram (X l.7837–7842, 7997–8001). -/
def LeftModule.dualNumbers (L : C.LeftModule) : C.dualNumbers.LeftModule where
  obj a := (L.obj a).dualNumbers
  act a b := (L.act a b).dualNumbers₂
  id_act a x := by
    rw [Hom.dualNumbers₂_tmul]
    refine Prod.ext (L.id_act a x.1) ?_
    change L.actL a a (C.id a) x.2 + L.actL a a 0 x.1 = x.2
    rw [LinearMap.map_zero₂, add_zero, L.id_actL]
  act_act a b c f g x := by
    rw [Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul,
      Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul]
    refine Prod.ext (L.act_act a b c f.1 g.1 x.1) ?_
    change L.actL b c g.1 (L.actL a b f.1 x.2 + L.actL a b f.2 x.1) +
      L.actL b c g.2 (L.actL a b f.1 x.1) =
      L.actL a c (C.compL a b c g.1 f.1) x.2 +
      L.actL a c (C.compL a b c g.1 f.2 + C.compL a b c g.2 f.1) x.1
    rw [map_add, LinearMap.map_add₂, L.actL_actL, L.actL_actL, L.actL_actL, add_assoc]

/-- Extend the right endpoint with the original action on each mixed
coordinate (X l.7837–7842, 7997–8001). -/
def RightModule.dualNumbers (M : C.RightModule) : C.dualNumbers.RightModule where
  obj a := (M.obj a).dualNumbers
  act a b := (M.act a b).dualNumbers₂
  act_id a x := by
    rw [Hom.dualNumbers₂_tmul]
    refine Prod.ext (M.act_id a x.1) ?_
    change M.actR a a x.1 0 + M.actR a a x.2 (C.id a) = x.2
    rw [map_zero, zero_add, M.actR_id]
  act_act a b c f g x := by
    rw [Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul,
      Hom.dualNumbers₂_tmul, Hom.dualNumbers₂_tmul]
    refine Prod.ext (M.act_act a b c f.1 g.1 x.1) ?_
    change M.actR a b (M.actR b c x.1 g.1) f.2 +
      M.actR a b (M.actR b c x.1 g.2 + M.actR b c x.2 g.1) f.1 =
      M.actR a c x.1 (C.compL a b c g.1 f.2 + C.compL a b c g.2 f.1) +
      M.actR a c x.2 (C.compL a b c g.1 f.1)
    rw [LinearMap.map_add₂, map_add, M.actR_actR, M.actR_actR, M.actR_actR, add_assoc]

/-- Extend a comparison of placed left modules along with their actions. -/
def LeftModule.Hom.dualNumbers {L L' : C.LeftModule} (φ : L.Hom L') :
    L.dualNumbers.Hom L'.dualNumbers where
  app a := (φ.app a).dualNumbers
  natural a b f x :=
    Hom.dualNumbers₂_natural _ _ (Hom.id _) (φ.app a) (φ.app b) (φ.natural a b) f x

/-- Extend a comparison of placed right modules along with their actions. -/
def RightModule.Hom.dualNumbers {M M' : C.RightModule} (φ : M.Hom M') :
    M.dualNumbers.Hom M'.dualNumbers where
  app a := (φ.app a).dualNumbers
  natural a b f x :=
    Hom.dualNumbers₂_natural _ _ (φ.app b) (Hom.id _) (φ.app a) (fun z g => φ.natural a b g z) x f


end DGCat
end ExoticS4
