/-
Paper X, proof of Theorem 1.2: what the final comparison consumes.
-/
module

public import ExoticS4.Paper.SeamVolumeCap

/-!
# The inputs of the final comparison, by name

`DetectionComparison.lean` bundles the comparison at the end of the proof of Theorem X:1.2
(X 8160–8173) in `FinalSewingComparison`, which extends `FinalCapMaps` (the pair of cap maps
over the final localization).

The only theorem that takes a `FinalSewingComparison` is `SeamVolume.final_cap_powers`
(X 8162–8173), and it uses

* `FinalCapMaps.fin_eq`: the final sewing map is, on cohomology, the push forward of the bar
  along the pair of cap maps;
* `FinalCapMaps.point`, `FinalCapMaps.left_unit`: the left cap map sends the ordinary empty
  filling to the final one (X 8160–8162);
* `FinalSewingComparison.right_at_point`: at the marked object the right cap map is the
  localization of the polygon module (X 8170–8172).

`final_cap_powers_of_capMaps` is the same statement from these alone.

The base changes of the caps (X 8002–8008), the square of the omitted seam (X 7986–8000) and
the tested page and cofiber comparisons (X 7962–7964) are not fields of the final
comparison: no theorem used them when they were (the former structure `FinalSewingTests`).
The passage of the page estimate across first-jet inversion is
`PageEstimateData.localizedBoundZero_of_boundZero` (`Heart/PageInputs.lean`), from the field
`markedLocalization`, and the changes of seam algebra are the strictness fields of
`PageEstimateData`.

The proof of Theorem X:1.2 itself (`DetectionSetup.torus_detection`) uses
`PolygonModule.fin_pair`, `loc_cap_pair`, `scalar_empty`, `scalar_pair`, which
`SeamVolume.GeometricModules.polygon` derives from `FinalCapMaps`, `CapPasting`,
`CylinderMarking` and `GeometricModules.empty`, and `PageEstimate.scalFin_injective`
(Theorem X:13.1).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open DGCat

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}

/-- **The cap calculation from the cap maps alone** (X 8162–8173): `final_cap_powers` uses
the pair of cap maps, their marked point and unit, and the value of the right map at the
point. It uses no base change and no omitted-seam test. -/
theorem final_cap_powers_of_capMaps {H : PolygonModule S} (F : FinalCapMaps H.toPolygonData)
    (right_at_point : ∀ x, HEq ((F.right.app S.pt).f x) (H.locN.f x))
    {sh : Sheets H.toPolygonData} (marks : Placement sh) (move : CapSlotMove sh) (j : ℕ) :
    H.fin.mapH (S.toClv (S.eval.torusClass (K.cap 0) j)) =
      (barPair H.Nf H.Kf H.ptf).mapH₂ (H.toPolygonData.scal (H.toPolygonData.t 0 ^ j))
        (vacuum H.toPolygonData) := by
  rw [F.fin_eq]
  apply sewn_cap_powers marks F.right F.left move
  · refine Eq.trans ?_ H.scalar_empty
    simp only [capImage, Survival.ProductCap.cls, GComplex.Hom.mapH_cls]
    exact marked_cls H.Nf.obj sh.finalPt_eq (right_at_point _)
  · simp only [vacuum, GComplex.Hom.mapH_cls]
    exact marked_cls H.Kf.obj sh.finalPt_eq ((heq_of_eq F.left_unit).trans
      (elemAt_heq H.Kf F.point H.kOf))

end ExoticS4.SeamVolume
