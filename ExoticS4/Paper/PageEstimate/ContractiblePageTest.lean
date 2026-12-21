module

public import ExoticS4.Paper.PageEstimate.TestedShift
public import ExoticS4.Paper.PageEstimate.TestModel
public import ExoticS4.Paper.PageEstimate.PageDiskCircle

/-! # A contractible page circle and the label bound

Paper X uses essential multicurves (l.3922–3933) for its pure page labels
(l.6833–6839). The current label interface accepts the identity retract of a
framed presentation disjoint from the nodes. Delooping a contractible circle
has a summand shifted by `(0, -1)` (l.7006).
-/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat

namespace PageTestGeometry

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj} (G : PageTestGeometry R pt)

/-- The reflected vacuum instance of (11.3) with its ordinary source action
(X l.6837–6839, l.6857–6861). -/
abbrev vacuumTest : R.LeftModule :=
  vacuumHom G.vacuum (G.read (.empty G.Exterior) (FramedLift.empty G.thom rfl))

/-- The regular left vacuum module maps to the reflected vacuum test by Yoneda.
If the maps out of the source vacuum are quasi-isomorphisms, testing gives the
usual evaluation at that vacuum (X l.6857–6861). -/
theorem vacuum_test_Hδ_ne_bot (T : R.RightModule)
    (hVacuum : ∀ a, (G.vacuum.map pt a).QuasiIso) (hT : (T.obj pt).Hδ 0 ≠ ⊥) :
    (barTensor T G.vacuumTest).Hδ 0 ≠ ⊥ := by
  unfold vacuumTest
  rw [← G.vacuum_mark]
  intro hb
  apply hT
  apply iSup_eq_bot.mpr
  intro h
  have hVan := iSup_eq_bot.mp hb h
  exact ((yonedaAug_quasiIso T pt).Hdeg_eq_bot_iff _ _).mp
    ((barMap_quasiIso T (G.vacuum.yonedaMap pt) hVacuum).Hdeg_eq_bot_iff _ _ |>.mpr hVan)

/-- If the placed label has the negatively shifted vacuum as a module summand,
a nonzero vacuum class of diagonal degree zero gives a class of diagonal
degree minus one in the label test (X l.6837–6839, l.6871–6876, l.7006).
Only the negative summand of delooping is needed. -/
theorem Label.negative_cohomology_of_vacuum_summand {G : PageTestGeometry R pt}
    (l : G.Label) (T : R.RightModule)
    (i : (G.vacuumTest.bishift 0 (-1)).Hom (G.test l))
    (p : (G.test l).Hom (G.vacuumTest.bishift 0 (-1)))
    (split : ∀ a, ((p.comp i).app a).QuasiIso)
    (hV : (barTensor T G.vacuumTest).Hδ 0 ≠ ⊥) :
    ∃ h q, h + q = -1 ∧ (barTensor T (G.test l)).Hdeg h q ≠ ⊥ := by
  obtain ⟨h, hh⟩ : ∃ h, (barTensor T G.vacuumTest).Hdeg h (0 - h) ≠ ⊥ := by
    by_contra! hz
    exact hV (iSup_eq_bot.mpr hz)
  have hi : Function.Injective (barMap T i).mapH := by
    intro x y hxy
    apply (barMap_quasiIso T (p.comp i) split).1
    have he (ξ : (barTensor T (G.vacuumTest.bishift 0 (-1))).H) :
        (barMap T (p.comp i)).mapH ξ = (barMap T p).mapH ((barMap T i).mapH ξ) := by
      obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      exact GComplex.cls_congr _ _ _ (barMapV_comp false false T _ _ z).symm
    rw [he, he, hxy]
  refine ⟨h + 0, (0 - h) + (-1), by omega, ?_⟩
  intro hz
  exact (TestedShift.bishift T G.vacuumTest 0 (-1) _ _ hh)
    (eq_bot_iff.mpr fun ξ hξ => (Submodule.mem_bot k).mpr (hi (by
      have hm := (barMap T i).mapH_mem_Hdeg hξ
      rw [hz, Submodule.mem_bot] at hm
      exact hm.trans (map_zero _).symm)))

/-- A surviving unit gives the diagonal-degree-zero vacuum class for the
right regular module when the ordinary source compares to the representable
(X l.6857–6861). If the regular module is connective, this is the class of an
admissible right test (X l.6871–6885). -/
theorem vacuum_test_regular_Hδ_ne_bot
    (hVacuum : ∀ a, (G.vacuum.map pt a).QuasiIso)
    (hUnit : ¬ ∃ x, (R.Hom pt pt).d x = R.id pt) :
    (barTensor (R.coyoneda pt) G.vacuumTest).Hδ 0 ≠ ⊥ := by
  apply G.vacuum_test_Hδ_ne_bot _ hVacuum
  intro hb
  have hmem := GComplex.Hdeg_le_Hδ (R.Hom pt pt) (by norm_num : (0 : ℤ) + 0 = 0)
    (GComplex.cls_mem_Hdeg _ (R.id_closed pt) (R.id_deg pt))
  change _ ∈ ((R.coyoneda pt).obj pt).Hδ 0 at hmem
  rw [hb, Submodule.mem_bot] at hmem
  apply hUnit
  rwa [GComplex.cls_eq_zero_iff_exists] at hmem

end PageTestGeometry

namespace PageDiskCircle.ProductChart

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}
  [T2Space G.Exterior]

/-- Task 6 of the page estimate. The product-framed circle yields a width-zero
identity label. If its actual reflected reading has the negative vacuum summand
of delooping and a connective test sees that vacuum in diagonal degree zero,
the universal estimates required by the two cell resolutions are impossible
on this label type. Truncation detects the class at the original lift, where
the homological upper bound and small-intersection estimate already conflict
(X l.6833–6851, l.6866–6869, l.7006, l.7256–7274). -/
theorem no_pageTestModel (D : ProductChart G) (one : G.pages.collars.numColors = 1)
    {T : R.RightModule} (hT : T.CohGE 0)
    (i : (G.vacuumTest.bishift 0 (-1)).Hom (G.test (D.label one)))
    (p : (G.test (D.label one)).Hom (G.vacuumTest.bishift 0 (-1)))
    (split : ∀ a, ((p.comp i).app a).QuasiIso) (hV : (barTensor T G.vacuumTest).Hδ 0 ≠ ⊥) :
    IsEmpty (PageTestModel G) :=
  ⟨fun C => by
    let l := D.label one
    obtain ⟨h, q, hd, hq⟩ := l.negative_cohomology_of_vacuum_summand T i p split hV
    obtain ⟨n, hn⟩ := C.detect T hT l h q hq
    let S := C.geometry T hT n
    have hw : G.nodeInt l = (0, 0) := D.label_nodeInt one
    have hB : (G.nodeInt l).1 ≤ 2 := by simp [hw]
    have hC : (G.nodeInt l).2 ≤ 2 := by simp [hw]
    have hNonneg := nonnegative_of_raise _ (S.upper l) (S.bounded l) (S.small l hB hC)
      h q ⟨⟨l, rfl, rfl⟩, hn⟩
    omega⟩

end PageDiskCircle.ProductChart

end ExoticS4.PageCalculation
