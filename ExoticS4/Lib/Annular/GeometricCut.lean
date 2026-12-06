module

public import ExoticS4.Lib.Annular.CutTriangles
public import ExoticS4.Lib.Annular.PowerProjection
public import ExoticS4.Lib.Annular.RepresentedLabels
public import ExoticS4.Lib.Annular.ShiftedCut

/-!
# The geometric input to the annular augmentation

The chain support is required only on the powers. Adjoin their summands or
tilting complexes in a second cut category before gluing. A comparison at
each unshifted label there suffices for all shifts in the geometric annulus
(X 3934–3938, 3962–3984, 4202–4222, 4294–4302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory DGCat

variable {k : Type} [Field k] {D : DGCat k}
  (core : List Bool → D.Obj) (pure : ℕ × ℤ → D.Obj)
  (irrep : ℕ × ℤ → ModuleCat k)

/-- A normalized meridional cut, with its ordinary weight-zero matching action.
The last comparison is on the cut side at an unshifted tilting representative.
No geometric fiber, triangle exactness, or shifted-label fiber is supplied. -/
structure GeometricLabelCut where
  /-- Normalized meridional cut of the unshifted powers. -/
  powers : DGCat k
  support : PowerCutSupport powers
  /-- Tensor powers with the ordinary action of degree-zero matching intertwiners. -/
  matching : WeightZeroAction powers
  /-- Cut model containing the powers and perfect representatives of the labels. -/
  labels : DGCat k
  /-- Inclusion of the powers into the enlarged cut model. -/
  extend : DGFunctor powers labels
  /-- Geometric gluing, with the units and compositions of the cut. -/
  glue : DGFunctor labels D
  /-- The cut object for a signed word in the positive and negative cores. -/
  power : List Bool → powers.Obj
  onPower : ∀ w, glue.obj (extend.obj (power w)) = core w
  extendPower : ∀ b w, (extend.map b (power w)).QuasiIso
  gluePower : ∀ b w, (glue.map b (extend.obj (power w))).QuasiIso
  /-- Cut representative of an unshifted irreducible in its prescribed winding. -/
  label : ℕ × ℤ → labels.Obj
  onLabel : ∀ a, glue.obj (label a) = pure a
  compare : ∀ b a, (glue.map b (label a)).QuasiIso
  /-- Evaluation of the matching coefficient on the cut representative. -/
  evaluate : ∀ a, GComplex.Hom
    ((extend.induceLeft (matching.coefficient support)).obj (label a))
    (GComplex.ofModule (k := k) (irrep a))
  evaluate_quasiIso : ∀ a, (evaluate a).QuasiIso

variable {core pure irrep} (cut : GeometricLabelCut core pure irrep)

/-- The left coefficient on the actual geometric annulus, obtained by two
derived inductions from the ordinary matching action. -/
def GeometricLabelCut.coefficient : D.LeftModule :=
  cut.glue.induceLeft (cut.extend.induceLeft (cut.matching.coefficient cut.support))

/-- The coefficient agrees with the ordinary matching representation on the
geometric powers, including every even internal translate. -/
def GeometricLabelCut.powerFiber (w : List Bool) (j n : ℤ) :
    (derivedCutFiber cut.coefficient n).obj (D.shiftedRepresentable (core w) j) ≅
      ModuleCat.of k ↥((GComplex.ofModule (k := k) (cut.matching.space (cut.power w))).Hδ n) := by
  rw [← cut.onPower w]
  let L := cut.matching.coefficient cut.support
  exact shiftedGeometricCutFiber cut.glue _ _ (fun b => cut.gluePower b w) j n ≪≫
    (perverseIso (barMapRight (cut.extend.coyonedaMap (cut.power w)) L)
      (barMapRight_quasiIso _ L (fun b => cut.extendPower b w)) n).symm ≪≫
    perverseIso (coyonedaAug L (cut.power w)) (coyonedaAug_quasiIso L (cut.power w)) n

/-- Fiber of the actual shifted geometric label in every perverse degree. -/
def GeometricLabelCut.labelFiber (s : ShiftedPureLabel) (n : ℤ) :
    (derivedCutFiber cut.coefficient n).obj (s.module pure) ≅
      ModuleCat.of k ↥((GComplex.ofModule (k := k)
        (irrep (s.highestWeight, s.determinantTwist))).Hδ n) := by
  let a := (s.highestWeight, s.determinantTwist)
  change (derivedCutFiber cut.coefficient n).obj (D.shiftedRepresentable (pure a) _) ≅ _
  rw [← cut.onLabel a]
  exact shiftedGeometricCutFiber cut.glue _ (cut.label a) (fun b => cut.compare b a) _ n ≪≫
    perverseIso (cut.evaluate a) (cut.evaluate_quasiIso a) n

/-- A vector as a perverse degree-zero class in its concentrated complex. -/
def ordinaryClass (W : ModuleCat k) :
    W →ₗ[k] ↥((GComplex.ofModule (k := k) W).Hδ 0) where
  toFun x := ⟨(GComplex.ofModule (k := k) W).cls x rfl,
    (GComplex.ofModule (k := k) W).Hdeg_le_Hδ (h := 0) (q := 0) rfl
      ((GComplex.ofModule (k := k) W).cls_mem_Hdeg rfl (GComplex.mem_ofModule_deg_zero W x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All classes of the concentrated complex have a unique vector representative. -/
theorem ordinaryClass_bijective (W : ModuleCat k) : Function.Bijective (ordinaryClass W) :=
  ⟨LinearMap.ker_eq_bot.mp (by
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    obtain ⟨_, h⟩ := ((GComplex.ofModule (k := k) W).cls_eq_zero_iff_exists x rfl).1
      (congrArg Subtype.val hx)
    exact h.symm), fun y => by
      obtain ⟨x, _, hx⟩ := GComplex.exists_cls y.val
      exact ⟨x, Subtype.ext hx⟩⟩

/-- Forgetting the grading sends a shifted geometric simple to its prescribed
ordinary irreducible vector space (X 4294–4298). -/
def GeometricLabelCut.labelFiberZero (s : ShiftedPureLabel) :
    (derivedCutFiber cut.coefficient 0).obj (s.module pure) ≅
      irrep (s.highestWeight, s.determinantTwist) :=
  cut.labelFiber s 0 ≪≫ (LinearEquiv.ofBijective (ordinaryClass _) (ordinaryClass_bijective _)
    ).toModuleIso.symm

/-- A module placed at bidegree zero has no other perverse cohomology (X 4294–4298). -/
theorem ofModule_perverse_isZero (W : ModuleCat k) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero (ModuleCat.of k ↥((GComplex.ofModule (k := k) W).Hδ n)) := by
  let A := GComplex.ofModule (k := k) W
  have hz : A.Hδ n = ⊥ := by
    apply iSup_eq_bot.2
    intro h
    apply eq_bot_iff.2
    rintro _ ⟨⟨x, hx⟩, hdeg, rfl⟩
    have he := GComplex.eq_zero_of_mem_ofModule_deg W
      (h := h) (q := n - h) (by omega) hdeg
    exact (A.cls_eq_zero_iff_exists x hx).2 ⟨0, (map_zero _).trans he.symm⟩
  have : Subsingleton ↥(A.Hδ n) := Submodule.subsingleton_iff_eq_bot.2 hz
  exact ModuleCat.isZero_of_subsingleton _

/-- Outside perverse degree zero, every shifted geometric label has zero fiber. -/
theorem GeometricLabelCut.labelFiber_vanishes (s : ShiftedPureLabel) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((derivedCutFiber cut.coefficient n).obj (s.module pure)) :=
  (ofModule_perverse_isZero (irrep (s.highestWeight, s.determinantTwist)) hn).of_iso
    (cut.labelFiber s n)

end ExoticS4.Annular
