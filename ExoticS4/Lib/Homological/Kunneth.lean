/- Cohomology of signed tensor products over a field (MWW Proposition 4.15, lines 947–969). -/
module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Homological.Koszul
public import ExoticS4.Lib.Homological.RelativeBound

/-! # The Künneth map over a field -/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [Field k]

/-- A section of the differential on boundaries, lifted to the whole complex. -/
private structure DifferentialSection (A : GComplex k) where
  lift : A.V →ₗ[k] A.V
  section_on_boundaries : ∀ x, A.d (lift (A.d x)) = A.d x
  odd : ∀ x, lift (A.sgn x) = -A.sgn (lift x)

private theorem oddPart_section (A : GComplex k) {g : A.V →ₗ[k] A.V}
    (hg : ∀ x, A.d (g (A.d x)) = A.d x) (x : A.V) :
    A.d (A.oddPart g (A.d x)) = A.d x := by
  have he : A.evenPart (A.d x) = A.d (x - A.evenPart x) := by
    rw [map_sub, A.d_evenPart, sub_sub_cancel]
  have hz : A.evenPart (A.d (A.evenPart x)) = 0 := by
    rw [A.d_evenPart x, map_sub, A.evenPart_evenPart, sub_self]
  change A.d (A.evenPart (g (A.d x - A.evenPart (A.d x))) +
    (g (A.evenPart (A.d x)) - A.evenPart (g (A.evenPart (A.d x))))) = A.d x
  rw [← A.d_evenPart x, he, map_add, map_sub,
    A.d_evenPart (g (A.d (A.evenPart x))), A.d_evenPart (g (A.d (x - A.evenPart x))), hg, hg]
  rw [hz, ← he, A.evenPart_evenPart, A.d_evenPart x]
  abel

private theorem nonempty_differentialSection (A : GComplex k) :
    Nonempty (DifferentialSection A) := by
  obtain ⟨r, hr⟩ := A.d.rangeRestrict.exists_rightInverse_of_surjective A.d.range_rangeRestrict
  obtain ⟨p, hp⟩ := A.d.range.subtype.exists_leftInverse_of_injective A.d.range.ker_subtype
  have hp' (x : A.V) : p (A.d x) = A.d.rangeRestrict x :=
    LinearMap.congr_fun hp (A.d.rangeRestrict x)
  have hr' (x : A.d.range) : A.d (r x) = x :=
    congrArg Subtype.val (LinearMap.congr_fun hr x)
  have hg (x : A.V) : A.d ((r ∘ₗ p) (A.d x)) = A.d x :=
    (congrArg (A.d ∘ r) (hp' x)).trans (hr' _)
  exact ⟨⟨A.oddPart (r ∘ₗ p), oddPart_section A hg, A.oddPart_sgn _⟩⟩

namespace DifferentialSection

variable {A : GComplex k}

private def reduce (s : DifferentialSection A) : A.V →ₗ[k] A.V :=
  LinearMap.id - A.d ∘ₗ s.lift - s.lift ∘ₗ A.d

private theorem reduce_apply (s : DifferentialSection A) (x : A.V) :
    s.reduce x = x - A.d (s.lift x) - s.lift (A.d x) := rfl

private theorem reduce_closed (s : DifferentialSection A) (x : A.V) : A.d (s.reduce x) = 0 := by
  simp only [reduce_apply, map_sub, A.d_d, s.section_on_boundaries, sub_zero, sub_self]

private theorem reduce_boundary (s : DifferentialSection A) (x : A.V) : s.reduce (A.d x) = 0 := by
  simp only [reduce_apply, A.d_d, map_zero, s.section_on_boundaries, sub_self]

private def project (s : DifferentialSection A) : A.V →ₗ[k] A.cocycles :=
  s.reduce.codRestrict _ s.reduce_closed

private def classOf (s : DifferentialSection A) : A.V →ₗ[k] A.H := (Submodule.mkQ _) ∘ₗ s.project

private theorem classOf_boundary (s : DifferentialSection A) (x : A.V) : s.classOf (A.d x) = 0 :=
  (congrArg (Submodule.mkQ _) (Subtype.ext (s.reduce_boundary x))).trans (map_zero _)

private theorem classOf_cycle (s : DifferentialSection A) (x : A.V) (hx : A.d x = 0) :
    s.classOf x = A.cls x hx := by
  change A.cls (s.reduce x) (s.reduce_closed x) = A.cls x hx
  refine A.cls_eq_of_sub_eq_d _ _ (-s.lift x) ?_
  simp only [reduce_apply, hx, map_zero, sub_zero, map_neg, sub_sub_cancel_left]

end DifferentialSection

/-- The canonical signed tensor product on cohomology (MWW Proposition 4.15, lines 947–969). -/
def kunnethMap (A B : GComplex k) : A.H ⊗[k] B.H →ₗ[k] (A.tensor B).H :=
  TensorProduct.lift (tensorClass A B)

/-- The comparison is represented by the tensor of two cocycles. -/
theorem kunnethMap_cls (A B : GComplex k) {x : A.V} {y : B.V} (hx : A.d x = 0) (hy : B.d y = 0) :
    kunnethMap A B (A.cls x hx ⊗ₜ[k] B.cls y hy) =
      (A.tensor B).cls (x ⊗ₜ[k] y) (tensor_closed hx hy) :=
  (lift.tmul _ _).trans (tensorClass_cls A B hx hy)

section

variable {A B : GComplex k}

private theorem tensor_reduce_left (s : DifferentialSection A) :
    let lift : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map s.lift LinearMap.id
    (A.tensor B).d ∘ₗ lift + lift ∘ₗ (A.tensor B).d =
      LinearMap.id - (TensorProduct.map s.reduce LinearMap.id : (A.tensor B).V →ₗ[k] _) := by
  refine TensorProduct.ext' fun (x : A.V) (y : B.V) => ?_
  change (show A.V ⊗[k] B.V from (A.tensor B).d
    (TensorProduct.map s.lift LinearMap.id (x ⊗ₜ[k] y))) +
    TensorProduct.map s.lift LinearMap.id ((A.tensor B).d (x ⊗ₜ[k] y)) =
    x ⊗ₜ[k] y - TensorProduct.map s.reduce LinearMap.id (x ⊗ₜ[k] y)
  simp only [TensorProduct.map_tmul, tensor_d_tmul, map_add, LinearMap.id_apply, s.odd, neg_tmul,
    s.reduce_apply, sub_tmul]
  abel

private theorem tensor_reduce_right (t : DifferentialSection B) :
    let lift : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map A.sgn t.lift
    (A.tensor B).d ∘ₗ lift + lift ∘ₗ (A.tensor B).d =
      LinearMap.id - (TensorProduct.map LinearMap.id t.reduce : (A.tensor B).V →ₗ[k] _) := by
  refine TensorProduct.ext' fun (x : A.V) (y : B.V) => ?_
  change (show A.V ⊗[k] B.V from (A.tensor B).d
    (TensorProduct.map A.sgn t.lift (x ⊗ₜ[k] y))) +
    TensorProduct.map A.sgn t.lift ((A.tensor B).d (x ⊗ₜ[k] y)) =
    x ⊗ₜ[k] y - TensorProduct.map LinearMap.id t.reduce (x ⊗ₜ[k] y)
  simp only [TensorProduct.map_tmul, tensor_d_tmul, map_add, LinearMap.id_apply, d_sgn, sgn_sgn,
    neg_tmul, t.reduce_apply, tmul_sub]
  abel

private theorem closed_tensor_reduction (s : DifferentialSection A) (t : DifferentialSection B) :
    (A.tensor B).d ∘ₗ TensorProduct.map s.reduce t.reduce = 0 := by
  apply TensorProduct.ext'
  intro x y
  exact tensor_closed (s.reduce_closed x) (t.reduce_closed y)

private def projectTensor (s : DifferentialSection A) (t : DifferentialSection B) :
    (A.tensor B).V →ₗ[k] (A.tensor B).cocycles :=
  (TensorProduct.map s.reduce t.reduce).codRestrict _
    (fun z => LinearMap.congr_fun (closed_tensor_reduction s t) z)

private theorem tensor_classes_kill_boundary (s : DifferentialSection A)
    (t : DifferentialSection B) : TensorProduct.map s.classOf t.classOf ∘ₗ (A.tensor B).d = 0 := by
  refine TensorProduct.ext' fun (x : A.V) (y : B.V) => ?_
  change TensorProduct.map s.classOf t.classOf ((A.tensor B).d (x ⊗ₜ[k] y)) = 0
  simp only [tensor_d_tmul, map_add, TensorProduct.map_tmul, s.classOf_boundary, t.classOf_boundary,
    tmul_zero, zero_tmul, add_zero]

private def kunnethInverse (s : DifferentialSection A) (t : DifferentialSection B) :
    (A.tensor B).H →ₗ[k] A.H ⊗[k] B.H :=
  Submodule.liftQ _ ((TensorProduct.map s.classOf t.classOf) ∘ₗ (A.tensor B).cocycles.subtype)
    (fun ⟨_, _⟩ ⟨v, hv⟩ => by
      change TensorProduct.map s.classOf t.classOf _ = 0
      exact hv ▸ LinearMap.congr_fun (tensor_classes_kill_boundary s t) v)

private theorem kunnethInverse_cls (s : DifferentialSection A) (t : DifferentialSection B)
    (z : (A.tensor B).V) (hz : (A.tensor B).d z = 0) :
    kunnethInverse s t ((A.tensor B).cls z hz) = TensorProduct.map s.classOf t.classOf z := rfl

private theorem kunneth_left_inv (s : DifferentialSection A) (t : DifferentialSection B) :
    kunnethInverse s t ∘ₗ kunnethMap A B = LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨a, ha, rfl⟩ := A.exists_cls x
  obtain ⟨b, hb, rfl⟩ := B.exists_cls y
  change kunnethInverse s t (kunnethMap A B (A.cls a ha ⊗ₜ[k] B.cls b hb)) =
    A.cls a ha ⊗ₜ[k] B.cls b hb
  calc
    _ = kunnethInverse s t ((A.tensor B).cls (a ⊗ₜ[k] b) (tensor_closed ha hb)) :=
      congrArg (kunnethInverse s t) (kunnethMap_cls A B ha hb)
    _ = TensorProduct.map s.classOf t.classOf (a ⊗ₜ[k] b) :=
      kunnethInverse_cls s t _ _
    _ = _ := by rw [TensorProduct.map_tmul, s.classOf_cycle a ha, t.classOf_cycle b hb]

private theorem kunneth_project (s : DifferentialSection A) (t : DifferentialSection B) :
    kunnethMap A B ∘ₗ TensorProduct.map s.classOf t.classOf =
      (Submodule.mkQ _) ∘ₗ projectTensor s t := by
  refine TensorProduct.ext' fun (x : A.V) (y : B.V) => ?_
  change kunnethMap A B (TensorProduct.map s.classOf t.classOf (x ⊗ₜ[k] y)) =
    (A.tensor B).cls (TensorProduct.map s.reduce t.reduce (x ⊗ₜ[k] y)) _
  calc
    _ = kunnethMap A B (s.classOf x ⊗ₜ[k] t.classOf y) :=
      congrArg (kunnethMap A B) (TensorProduct.map_tmul s.classOf t.classOf x y)
    _ = (A.tensor B).cls (s.reduce x ⊗ₜ[k] t.reduce y)
        (tensor_closed (s.reduce_closed x) (t.reduce_closed y)) :=
      kunnethMap_cls A B (s.reduce_closed x) (t.reduce_closed y)
    _ = _ := (A.tensor B).cls_congr _ _ (TensorProduct.map_tmul s.reduce t.reduce x y).symm

private theorem projectTensor_cls (s : DifferentialSection A) (t : DifferentialSection B)
    (z : (A.tensor B).V) (hz : (A.tensor B).d z = 0) :
    (A.tensor B).cls z hz = (Submodule.mkQ _) (projectTensor s t z) := by
  let left : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map s.reduce LinearMap.id
  let right : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map LinearMap.id t.reduce
  let leftHomotopy : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map s.lift LinearMap.id
  let rightHomotopy : (A.tensor B).V →ₗ[k] (A.tensor B).V := TensorProduct.map A.sgn t.lift
  let u := leftHomotopy z
  let v := rightHomotopy (left z)
  have hu : (A.tensor B).d u = z - left z := by
    have h := LinearMap.congr_fun (tensor_reduce_left (B := B) s) z
    change (A.tensor B).d u + leftHomotopy ((A.tensor B).d z) = z - left z at h
    simpa only [hz, map_zero, add_zero] using h
  have hleft : (A.tensor B).d (left z) = 0 := by
    have he : left z = z - (A.tensor B).d u := by rw [hu, sub_sub_cancel]
    rw [he, map_sub, hz, (A.tensor B).d_d, sub_zero]
  have hv : (A.tensor B).d v = left z - right (left z) := by
    have h := LinearMap.congr_fun (tensor_reduce_right (A := A) t) (left z)
    change (A.tensor B).d v + rightHomotopy ((A.tensor B).d (left z)) = left z - right (left z) at h
    simpa only [hleft, map_zero, add_zero] using h
  have he : right (left z) = (projectTensor s t z).val := by
    change TensorProduct.map LinearMap.id t.reduce (TensorProduct.map s.reduce LinearMap.id z) =
      TensorProduct.map s.reduce t.reduce z
    simpa only [LinearMap.id_comp, LinearMap.comp_id] using
      TensorProduct.map_map LinearMap.id t.reduce s.reduce LinearMap.id (z : A.V ⊗[k] B.V)
  refine (A.tensor B).cls_eq_of_sub_eq_d hz (projectTensor s t z).property (u + v) ?_
  rw [map_add, hu, hv, he]
  abel

private theorem kunneth_right_inv (s : DifferentialSection A) (t : DifferentialSection B) :
    kunnethMap A B ∘ₗ kunnethInverse s t = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, hz, rfl⟩ := (A.tensor B).exists_cls x
  change kunnethMap A B (kunnethInverse s t ((A.tensor B).cls z hz)) = _
  rw [kunnethInverse_cls]
  exact (LinearMap.congr_fun (kunneth_project s t) z).trans (projectTensor_cls s t z hz).symm

end

/-- The signed tensor map on cohomology is bijective over a field
(MWW Proposition 4.15, lines 947–969). -/
theorem kunnethMap_bijective (A B : GComplex k) : Function.Bijective (kunnethMap A B) := by
  let s := Classical.choice (nonempty_differentialSection A)
  let t := Classical.choice (nonempty_differentialSection B)
  have hl : Function.LeftInverse (kunnethInverse s t) (kunnethMap A B) :=
    LinearMap.congr_fun (kunneth_left_inv s t)
  have hr : Function.RightInverse (kunnethInverse s t) (kunnethMap A B) :=
    LinearMap.congr_fun (kunneth_right_inv s t)
  exact ⟨hl.injective, hr.surjective⟩

/-- The canonical Künneth isomorphism over a field (MWW lines 947–969). -/
def kunneth (A B : GComplex k) : A.H ⊗[k] B.H ≃ₗ[k] (A.tensor B).H :=
  LinearEquiv.ofBijective (kunnethMap A B) (kunnethMap_bijective A B)

@[simp] theorem kunneth_apply (A B : GComplex k) (z : A.H ⊗[k] B.H) :
    kunneth A B z = kunnethMap A B z := rfl

/-- An actual split chain comparison supplies the Künneth coordinates on homology
(MWW Proposition 4.15, lines 951–969). -/
def Hom.splitKunneth {A B C : GComplex k} (φ : Hom (A.tensor B) C) (hφ : φ.QuasiIso) :
    A.H ⊗[k] B.H ≃ₗ[k] C.H :=
  (kunneth A B).trans (LinearEquiv.ofBijective φ.mapH hφ)

/-- The comparison of a pure pair is the map of its tensor representatives. -/
theorem Hom.splitKunneth_tmul {A B C : GComplex k} (φ : Hom (A.tensor B) C) (hφ : φ.QuasiIso)
    (x : A.H) (y : B.H) : φ.splitKunneth hφ (x ⊗ₜ[k] y) = φ.mapH₂ x y := by
  obtain ⟨a, ha, rfl⟩ := A.exists_cls x
  obtain ⟨b, hb, rfl⟩ := B.exists_cls y
  change φ.mapH (kunneth A B (A.cls a ha ⊗ₜ[k] B.cls b hb)) = _
  rw [kunneth_apply]
  exact (congrArg φ.mapH (kunnethMap_cls A B ha hb)).trans
    ((φ.mapH_cls _ _).trans (φ.mapH₂_cls ha hb).symm)

/-- A split comparison adds the two homological and quantum degrees (F l.203–207). -/
theorem Hom.splitKunneth_mem_Hdeg {A B C : GComplex k} (φ : Hom (A.tensor B) C)
    (hφ : φ.QuasiIso) {h q h' q' : ℤ} {x : A.H} {y : B.H}
    (hx : x ∈ A.Hdeg h q) (hy : y ∈ B.Hdeg h' q') :
    φ.splitKunneth hφ (x ⊗ₜ[k] y) ∈ C.Hdeg (h + h') (q + q') :=
  (φ.splitKunneth_tmul hφ x y).symm ▸ φ.mapH₂_mem_Hdeg hx hy

/-- Künneth is natural in both chain maps (MWW Proposition 4.15, lines 951–969). -/
theorem kunnethMap_natural {A A' B B' : GComplex k} (φ : Hom A A') (ψ : Hom B B') :
    (φ.tensorMap ψ).mapH ∘ₗ kunnethMap A B =
      kunnethMap A' B' ∘ₗ TensorProduct.map φ.mapH ψ.mapH := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨a, ha, rfl⟩ := A.exists_cls x
  obtain ⟨b, hb, rfl⟩ := B.exists_cls y
  change (φ.tensorMap ψ).mapH (kunnethMap A B (A.cls a ha ⊗ₜ[k] B.cls b hb)) =
    kunnethMap A' B' (TensorProduct.map φ.mapH ψ.mapH (A.cls a ha ⊗ₜ[k] B.cls b hb))
  rw [TensorProduct.map_tmul, φ.mapH_cls, ψ.mapH_cls]
  calc
    _ = (φ.tensorMap ψ).mapH ((A.tensor B).cls (a ⊗ₜ[k] b) (tensor_closed ha hb)) :=
      congrArg (φ.tensorMap ψ).mapH (kunnethMap_cls A B ha hb)
    _ = (A'.tensor B').cls ((φ.tensorMap ψ).f (a ⊗ₜ[k] b))
        ((φ.tensorMap ψ).map_closed (tensor_closed ha hb)) :=
      (φ.tensorMap ψ).mapH_cls _ _
    _ = (A'.tensor B').cls (φ.f a ⊗ₜ[k] ψ.f b)
        (tensor_closed (φ.map_closed ha) (ψ.map_closed hb)) :=
      (A'.tensor B').cls_congr _ _ (φ.tensorMap_tmul ψ a b)
    _ = _ := (kunnethMap_cls A' B' (φ.map_closed ha) (ψ.map_closed hb)).symm

/-- Over a field tensor products preserve quasi-isomorphisms in both variables. -/
theorem Hom.tensorMap_quasiIso {A A' B B' : GComplex k} {φ : Hom A A'} {ψ : Hom B B'}
    (hφ : φ.QuasiIso) (hψ : ψ.QuasiIso) : (φ.tensorMap ψ).QuasiIso :=
  (Function.Bijective.of_comp_iff (φ.tensorMap ψ).mapH (kunnethMap_bijective A B)).mp
    (show Function.Bijective ((φ.tensorMap ψ).mapH ∘ₗ kunnethMap A B) from
      (kunnethMap_natural φ ψ).symm ▸
        (kunnethMap_bijective A' B').comp (TensorProduct.map_bijective hφ hψ))

/-- Swapping a homogeneous pair in the split comparison uses its Koszul sign
(F l.203–207, 1272–1283). -/
theorem kunnethMap_koszul {A B : GComplex k} {h q h' q' : ℤ} {x : A.H} {y : B.H}
    (hx : x ∈ A.Hdeg h q) (hy : y ∈ B.Hdeg h' q') :
    (koszulHom A B).mapH (kunnethMap A B (x ⊗ₜ[k] y)) =
      (Int.negOnePow (h * h') : ℤ) • kunnethMap B A (y ⊗ₜ[k] x) := by
  obtain ⟨a, ha, da, rfl⟩ := A.exists_cls_of_mem_Hdeg hx
  obtain ⟨b, hb, db, rfl⟩ := B.exists_cls_of_mem_Hdeg hy
  let ε : ℤ := Int.negOnePow (h * h')
  let z : (B.tensor A).cocycles := ⟨b ⊗ₜ[k] a, tensor_closed hb ha⟩
  calc
    _ = (koszulHom A B).mapH ((A.tensor B).cls (a ⊗ₜ[k] b) (tensor_closed ha hb)) :=
      congrArg (koszulHom A B).mapH (kunnethMap_cls A B ha hb)
    _ = (B.tensor A).cls ((koszulHom A B).f (a ⊗ₜ[k] b))
        ((koszulHom A B).map_closed (tensor_closed ha hb)) := (koszulHom A B).mapH_cls _ _
    _ = (Submodule.mkQ _) (ε • z) :=
      (B.tensor A).cls_congr _ _ (koszul_tmul A B da db)
    _ = ε • (B.tensor A).cls (b ⊗ₜ[k] a) (tensor_closed hb ha) :=
      map_zsmul (Submodule.mkQ _) ε z
    _ = _ := congrArg (ε • ·) (kunnethMap_cls B A hb ha).symm

end ExoticS4.GComplex
