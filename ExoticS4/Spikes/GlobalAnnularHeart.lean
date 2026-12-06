module

public import ExoticS4.Lib.Annular.GeometricCut
public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Lib.Strict.DGBicat
public import ExoticS4.Paper.PlanarHom.GradedTransfer
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The cut on the global annular heart and its boundary tests

Even translates preserve total diagonal Hom, while graded degree-zero
arrows retain the internal grading. Finite filtration also fails on the
Ind-heart (X 3868–3878, 4202–4220, 4294–4303).
-/

public section

namespace ExoticS4.Spikes.GlobalAnnularHeart

open CategoryTheory CategoryTheory.Limits Annular

open DGCat

private noncomputable def bigradedIso {k : Type} [Field k] {A B : GComplex k}
    (f : GComplex.Hom A B) (hf : f.QuasiIso) (h q : ℤ) :
    ModuleCat.of k ↥(A.Hdeg h q) ≅ ModuleCat.of k ↥(B.Hdeg h q) :=
  (hf.hdegEquiv h q).toModuleIso

private noncomputable def coefficientIso {k : Type} [Field k] {C D : DGCat k}
    (glue : DGFunctor C D) (L : C.LeftModule) (a : C.Obj)
    (compare : ∀ b, (glue.map b a).QuasiIso) (h q : ℤ) :
    ModuleCat.of k ↥(((glue.induceLeft L).obj (glue.obj a)).Hdeg h q) ≅
      ModuleCat.of k ↥((L.obj a).Hdeg h q) :=
  (bigradedIso (barMapRight (glue.coyonedaMap a) L)
    (barMapRight_quasiIso _ L compare) h q).symm ≪≫
  bigradedIso (coyonedaAug L a) (coyonedaAug_quasiIso L a) h q

private noncomputable def gradedShift {k : Type} [Field k] (A : GComplex k) (j h q : ℤ) :
    ModuleCat.of k ↥((A.evenShift j).Hdeg h q) ≅
      ModuleCat.of k ↥(A.Hdeg (h + 2 * j) (q - 2 * j)) :=
  (LinearEquiv.ofEq _ _ (A.Hdeg_evenShift j h q)).toModuleIso

private noncomputable def gradedShiftBar {k : Type} [Field k] {C : DGCat k}
    (M : C.RightModule) (L : C.LeftModule) (j h q : ℤ) :
    ModuleCat.of k ↥((barTensor (M.evenShift j) L).Hdeg h q) ≅
      ModuleCat.of k ↥((barTensor M L).Hdeg (h + 2 * j) (q - 2 * j)) :=
  (bigradedIso (evenShiftBar M L j)
    ((evenShiftBar M L j).quasiIso_of_bijective (evenShiftBar_bijective M L j)) h q).symm ≪≫
    gradedShift (barTensor M L) j h q

/-- Before forgetting the internal grading the induced geometric fiber moves
each class by `(-2 * j, 2 * j)`. This identifies the prescribed grading of a
shifted pure coefficient (X 3868–3878, 4295–4296). -/
noncomputable def gradedLabelFiber {k : Type} [Field k] {C D : DGCat k}
    (glue : DGFunctor C D) (L : C.LeftModule) (a : C.Obj)
    (compare : ∀ b, (glue.map b a).QuasiIso) (j h q : ℤ) :
    ModuleCat.of k ↥((barTensor ((D.coyoneda (glue.obj a)).evenShift j)
      (glue.induceLeft L)).Hdeg h q) ≅
        ModuleCat.of k ↥((L.obj a).Hdeg (h + 2 * j) (q - 2 * j)) := by
  let K := glue.induceLeft L
  exact gradedShiftBar (D.coyoneda (glue.obj a)) K j h q ≪≫
    bigradedIso (coyonedaAug K (glue.obj a)) (coyonedaAug_quasiIso K (glue.obj a))
      (h + 2 * j) (q - 2 * j) ≪≫ coefficientIso glue L a compare _ _

variable (k : Type) [Field k]

/-- Between the scalar line and its translate by two, the degree-preserving
degree-zero Hom vanishes, although diagonal degree zero contains the scalar. -/
theorem shifted_line :
    ((GComplex.unit k).evenShift 1).Hdeg 0 0 = ⊥ ∧
      ((GComplex.unit k).evenShift 1).Hδ 0 ≠ ⊥ := by
  let A := GComplex.unit k
  have hu : (1 : k) ∈ A.deg 0 0 := Submodule.mem_top
  have hc : A.cls (1 : k) rfl ∈ A.Hδ 0 :=
    A.Hdeg_le_Hδ (h := 0) (q := 0) rfl (A.cls_mem_Hdeg rfl hu)
  constructor
  · apply eq_bot_iff.2
    intro y hy
    obtain ⟨x, hx, hdeg, rfl⟩ := GComplex.mem_Hdeg.1 hy
    have h0 : x = 0 := (Submodule.mem_bot k).mp (show (x : k) ∈ (⊥ : Submodule k k) from hdeg)
    exact (GComplex.cls_eq_zero_iff_exists _ _ hx).2 ⟨0, (map_zero _).trans h0.symm⟩
  · rw [GComplex.Hδ_evenShift]
    intro h
    obtain ⟨v, hv⟩ := (A.cls_eq_zero_iff_exists (1 : k) rfl).1 (h.le hc)
    exact zero_ne_one (α := k) hv

/-- Agreement with the specified meridional gluing of the geometric theory,
tested on every cohomology class in every compatible signed sector. -/
structure MeridionalCutComparison {T : AnnularTheory k} {disk : Gl2DiskTheory k}
    (geometry : AnnularComparison disk T) {irrep : ℕ × ℤ → ModuleCat k}
    (cut : GeometricLabelCut T.core T.pure irrep) where
  /-- Read the geometric trace of the bent boundary in the normalized powers model. -/
  normalize : ∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
    coreWinding P = coreWinding Q → GComplex.Hom
      (Strict.Trace.complex (Strict.Bimodule.diagonal (disk.disk m)))
      (cut.powers.Hom (cut.power P) (cut.power Q))
  agrees : ∀ P Q m hm hw x, (geometry.glue P Q m hm hw).mapH x =
    (T.Ann.castHom (cut.onPower P) (cut.onPower Q)).mapH
      ((cut.glue.map _ _).mapH ((cut.extend.map _ _).mapH ((normalize P Q m hm hw).mapH x)))

private theorem castHom_injective {D : DGCat k} {a b c d : D.Obj}
    (ha : a = c) (hb : b = d) : Function.Injective (D.castHom ha hb).mapH := by
  subst c d
  exact fun x y h => (GComplex.Hom.mapH_id _ x).symm.trans (h.trans (GComplex.Hom.mapH_id _ y))

/-- The normalization is automatically a quasi-isomorphism if it gives the
original geometric gluing on cohomology (X 3982–3996). -/
theorem MeridionalCutComparison.normalize_quasiIso {T : AnnularTheory k} {disk : Gl2DiskTheory k}
    {geometry : AnnularComparison disk T} {irrep : ℕ × ℤ → ModuleCat k}
    {cut : GeometricLabelCut T.core T.pure irrep} (c : MeridionalCutComparison k geometry cut)
    (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) :
    (c.normalize P Q m hm hw).QuasiIso := by
  have hg := geometry.glue_quasiIso P Q m hm hw
  constructor
  · intro x y h
    exact hg.1 ((c.agrees P Q m hm hw x).trans (by rw [h, ← c.agrees]))
  · intro y
    let f := cut.extend.map (cut.power P) (cut.power Q)
    let u := cut.glue.map (cut.extend.obj (cut.power P)) (cut.extend.obj (cut.power Q))
    let t := T.Ann.castHom (cut.onPower P) (cut.onPower Q)
    obtain ⟨x, hx⟩ := hg.2 (t.mapH (u.mapH (f.mapH y)))
    exact ⟨x, (cut.extendPower _ Q).1 ((cut.gluePower _ Q).1
      (castHom_injective k _ _ ((c.agrees P Q m hm hw x).symm.trans hx)))⟩

/-- On the actual heart inclusion of an annular theory, the cut fiber of
every shifted simple recovers the prescribed underlying irreducible. -/
noncomputable def geometricHeartLabelFiber (T : AnnularTheory k) (irrep : ℕ × ℤ → ModuleCat k)
    (cut : GeometricLabelCut T.core T.pure irrep) (s : ShiftedPureLabel) :
    (T.heart.inclusion ⋙ derivedCutFiber cut.coefficient 0).obj (T.heartPure s) ≅
      irrep (s.highestWeight, s.determinantTwist) :=
  (derivedCutFiber cut.coefficient 0).mapIso (T.heartPureIso s) ≪≫ cut.labelFiberZero s

private theorem finite_of_tower {ι : Type*} (L : ι → ModuleCat k)
    (fin : ∀ a, Module.Finite k (L a)) {X : ModuleCat k} (h : LabelFiltration L X) :
    Module.Finite k X := by
  induction h with
  | zero hz =>
    have := ModuleCat.subsingleton_of_isZero hz
    infer_instance
  | step a i p w he _ ih =>
    have := fin a
    exact Module.Finite.of_basis (ModuleCat.Basis.ofShortExact he
      (Module.Free.chooseBasis k _) (Module.Free.chooseBasis k _))

/-- Even though the scalar generates its modules, a countable sum of scalar
lines in degree zero has no finite filtration by scalar lines (X 4214–4220). -/
theorem infinite_sum_not_filtered :
    ¬ LabelFiltration (fun _ : Unit => ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k)) :=
  fun h => Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
    (finite_of_tower k _ (fun _ => inferInstance) h)

end ExoticS4.Spikes.GlobalAnnularHeart
