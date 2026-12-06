module

public import ExoticS4.Lib.Homological.DGCat
public import ExoticS4.Lib.Homological.Cohomology

/-!
# The length-zero pairing of marked cap classes

F l.267–279, 692–706 pair cap values in cohomology at the actual seam object.
Both factors can have arbitrary degrees. The signed length-one word implements
the change of cut by a marked cylinder between two seam objects.
-/

public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace GComplex

/-- The tensor of two cycles is closed by the signed Leibniz rule (F l.203–217). -/
theorem tensor_closed {A B : GComplex k} {x : A.V} {y : B.V}
    (hx : A.d x = 0) (hy : B.d y = 0) : (A.tensor B).d (x ⊗ₜ[k] y) = 0 := by
  rw [tensor_d_tmul, hx, hy, zero_tmul, tmul_zero, add_zero]
  rfl

private noncomputable def tensorCycles (A B : GComplex k) :
    A.cocycles →ₗ[k] B.cocycles →ₗ[k] (A.tensor B).cocycles :=
  LinearMap.mk₂ k (fun x y => ⟨x.val ⊗ₜ[k] y.val, tensor_closed x.property y.property⟩)
    (fun x x' y => Subtype.ext (add_tmul x.val x'.val y.val))
    (fun r x y => Subtype.ext (smul_tmul' r x.val y.val))
    (fun x y y' => Subtype.ext (tmul_add x.val y.val y'.val))
    (fun r x y => Subtype.ext (tmul_smul r x.val y.val))

private noncomputable def tensorCyclesClass (A B : GComplex k) :
    A.cocycles →ₗ[k] B.cocycles →ₗ[k] (A.tensor B).H :=
  (tensorCycles A B).compr₂ (Submodule.mkQ _)

private theorem tensorCyclesClass_boundary_left {A B : GComplex k} (x : A.cocycles)
    (u : A.V) (hu : A.d u = x.val) (y : B.cocycles) : tensorCyclesClass A B x y = 0 :=
  ((A.tensor B).cls_eq_zero_iff_exists _ (tensor_closed x.property y.property)).2
    ⟨u ⊗ₜ[k] y.val, by
      rw [tensor_d_tmul, hu, show B.d y.val = 0 from y.property, tmul_zero, add_zero]⟩

private theorem tensorCyclesClass_boundary_right {A B : GComplex k} (x : A.cocycles)
    (y : B.cocycles) (v : B.V) (hv : B.d v = y.val) : tensorCyclesClass A B x y = 0 :=
  ((A.tensor B).cls_eq_zero_iff_exists _ (tensor_closed x.property y.property)).2
    ⟨A.sgn x.val ⊗ₜ[k] v, by
      simp only [tensor_d_tmul, d_sgn, show A.d x.val = 0 from x.property, map_zero, neg_zero,
        zero_tmul, sgn_sgn, hv, zero_add]
      rfl⟩

/-- The tensor of two total cohomology classes, bilinear in all bidegrees (F l.203–217).
In the second variable a boundary uses the parity operator on the first factor. -/
noncomputable def tensorClass (A B : GComplex k) : A.H →ₗ[k] B.H →ₗ[k] (A.tensor B).H :=
  (tensorCyclesClass A B).liftQ₂ _ _
    (fun x ⟨u, hu⟩ => LinearMap.ext fun y => tensorCyclesClass_boundary_left x u hu y)
    (fun y ⟨v, hv⟩ => LinearMap.ext fun x => tensorCyclesClass_boundary_right x y v hv)

/-- The bilinear map on cohomology induced by a chain map out of a tensor product.
This applies both to cap pairings and to cylinder actions (F l.578–581, 692–698). -/
noncomputable def Hom.mapH₂ {A B D : GComplex k} (φ : Hom (A.tensor B) D) :
    A.H →ₗ[k] B.H →ₗ[k] D.H :=
  (tensorClass A B).compr₂ φ.mapH

/-- On cycles the induced bilinear map uses the given tensor representatives. -/
theorem Hom.mapH₂_cls {A B D : GComplex k} (φ : Hom (A.tensor B) D) {x : A.V} {y : B.V}
    (hx : A.d x = 0) (hy : B.d y = 0) :
    φ.mapH₂ (A.cls x hx) (B.cls y hy) =
      D.cls (φ.f (x ⊗ₜ[k] y)) (φ.map_closed (tensor_closed hx hy)) :=
  φ.mapH_cls _ (tensor_closed hx hy)

/-- The tensor class is represented by the tensor of the given cocycles. -/
theorem tensorClass_cls (A B : GComplex k) {x : A.V} {y : B.V} (hx : A.d x = 0) (hy : B.d y = 0) :
    tensorClass A B (A.cls x hx) (B.cls y hy) =
      (A.tensor B).cls (x ⊗ₜ[k] y) (tensor_closed hx hy) :=
  (Hom.mapH_id _ _).symm.trans ((Hom.id (A.tensor B)).mapH₂_cls hx hy)

/-- The bidegrees of the two cap classes add before the common endpoint shift
of F l.267–275. -/
theorem Hom.mapH₂_mem_Hdeg {A B D : GComplex k} (φ : Hom (A.tensor B) D)
    {h₁ q₁ h₂ q₂ : ℤ} {x : A.H} {y : B.H} (hx : x ∈ A.Hdeg h₁ q₁)
    (hy : y ∈ B.Hdeg h₂ q₂) : φ.mapH₂ x y ∈ D.Hdeg (h₁ + h₂) (q₁ + q₂) := by
  obtain ⟨u, hu, du, rfl⟩ := A.exists_cls_of_mem_Hdeg hx
  obtain ⟨v, hv, dv, rfl⟩ := B.exists_cls_of_mem_Hdeg hy
  rw [φ.mapH₂_cls]
  exact D.cls_mem_Hdeg _ (φ.map_mem_deg (tmul_mem_tensorDeg A B du dv rfl rfl))

end GComplex

namespace DGCat

variable {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The signed length-one bar generator for moving the marked cylinder `f` from
one cap to the other (F l.214–217, 692–698). -/
@[expose] noncomputable def crossingWord {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) : (barTensor M L).V :=
  barLayerIncl M L 1 (layerGen M (barStep C L.obj) b ((M.obj b).sgn m)
    (barGen C L.obj b a f x))

/-- For closed inputs, the boundary of the crossing word is the difference of the
actual length-zero pairings, including their two object indices (F l.692–701). -/
theorem crossingWord_boundary {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V)
    (x : (L.obj a).V) (hm : (M.obj b).d m = 0) (hf : (C.Hom a b).d f = 0)
    (hx : (L.obj a).d x = 0) :
    (barTensor M L).d (crossingWord M L m f x) =
      (barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) -
        (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x) := by
  refine (barTensor_d_layerIncl_succ M L 0 _).trans ?_
  change barLayerIncl M L 1 ((layerW M (barStep C L.obj)).d _) +
    barLayerIncl M L 0 (barOuterW M L.obj (barFaceZero L) _) =
    barLayerIncl M L 0 (layerGen M L.obj b m (L.actL a b f x)) -
      barLayerIncl M L 0 (layerGen M L.obj a (M.actR a b m f) x)
  simp only [layerW_d_gen, GComplex.d_sgn, hm, map_zero, neg_zero, LinearMap.zero_apply,
    GComplex.sgn_sgn, barStep_d_gen, hf, hx, sub_self, add_zero, barOuterW_gen,
    barFaceZero_gen, barActRightL_gen]
  exact (congrArg₂ (· + ·) (map_zero (barLayerIncl M L 1)) (map_sub (barLayerIncl M L 0) _ _)).trans
    (zero_add _)

/-- In the coend, the two readings of a marked cylinder agree for arbitrary cap
classes and arbitrary cylinder classes (F l.692–701). Each occurrence of
`mapH₂` has already descended independently in both arguments. -/
theorem barPair_balance {a b : C.Obj} (m : (M.obj b).H) (f : (C.Hom a b).H)
    (x : (L.obj a).H) :
    (barPair M L b).mapH₂ m ((L.act a b).mapH₂ f x) =
      (barPair M L a).mapH₂ ((M.act a b).mapH₂ m f) x := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  simp only [GComplex.Hom.mapH₂_cls]
  exact (barTensor M L).cls_eq_of_sub_eq_d _ _ _ (crossingWord_boundary M L m f x hm hf hx)

/-- Pairing with the class of the degree-zero vacuum recovers the chain-level
specialization used for the torus classes (F l.267–279, X l.269–272). -/
theorem barPair_mapH₂_eq_barClass (c : C.Obj) {m : (M.obj c).V} {x : (L.obj c).V}
    (hm : (M.obj c).d m = 0) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) :
    (barPair M L c).mapH₂ ((M.obj c).cls m hm) ((L.obj c).cls x hx) =
      barClass M L c m x hm hx hdeg :=
  (barPair M L c).mapH₂_cls hm hx

end DGCat

end ExoticS4
