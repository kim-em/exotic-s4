module

public import ExoticS4.Paper.Handles.MatchedArcKoszul
public import ExoticS4.Paper.Handles.CleavedSkeleta
public import ExoticS4.Paper.Handles.MatchedCableScalars
public import ExoticS4.Paper.Handles.CableUnitLift
public import ExoticS4.Paper.Polygon
public import ExoticS4.Paper.DetectionComparison
public import ExoticS4.Lib.Homological.UpperBound
public import ExoticS4.Lib.Homological.DGCat.StrictRelativeBound
import all ExoticS4.Paper.Handles.MatchedArcKoszul
import all ExoticS4.Lib.Homological.KoszulComplex
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# C10 assembly: cleaved bar skeleta, matched-arc Koszul discreteness, and Theorem 10.6

This module connects the all-orders and localized bigraded Koszul discreteness of
`MatchedArcKoszul` with `MatchedCableScalars`, `CleavedSkeleta`, `CleavedCable`,
`CableUnitLift`, `PolygonData`, `PolygonSectorData`, `PolygonModule`, and
`PolygonTraceLocalization` (Paper X l.6076–6449):

1. **Universal arc & trace localization compatibility**:
   Constructs the universal formal arc `orderZeroUniversalArc : OrderZeroRing a tests →ₐ[k]
   PowerSeries (Ring a tests false)`, proves its universal property and exact agreement with
   `firstJetProduct`, `ringTrue_isLocalization`, and `toFinal_polygonCoeff`, and provides
   `PolygonTraceLocalization.ofMatchedArcs`.
2. **Matched-arc Koszul discreteness on `cableChart`**:
   Specializes `allOrdersKoszul` and `localizedAllOrdersKoszul` to `cableTests legTests tests`,
   producing chain-level quasi-isomorphisms into `cableScalarModule` (`false`/`true`), exact
   compatibility of the localization telescope with `toFinal`, `cablePoint`, and `cableScalarClass`,
   and the `IsDomain` transfer discharging `PolygonData.afDomain`.
3. **Cleaved relative skeleta & cable-unit bridges**:
   Transports `cleavedRelativeSkeleton` / `cleavedRelativeSkeletonIncl` across a
   `CleavedPolygonModel` comparison span via field formality (`cohomologyRetract`), derives
   `innerCable` connectivity from `CableCounit` (Proposition 9.3), discharges `word`,
   `word_cohGE`, `skel`, `skel_zero`, `skel_layer`, `v0_lowest`, and `N.CohGE 0`, and ties the
   Koszul cohomology model directly to `PolygonData.scal`.
4. **Bundled C10 `CleavedPolygonPackage`**:
   Assembles `PolygonData`, `PolygonSectorData`, `PolygonModule`, and `PolygonTraceLocalization`
   from the cleaved Koszul model, proving Corollary 8.4 and Theorem 10.6 (`thm_10_6_N`,
   `thm_10_6_Nf`, `thm_10_6_injective`, and Koszul-level injectivity `koszulScal_injective`).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial DirectSum
open scoped PowerSeries

variable {k : Type} [CommRing k]

/-! ### Universal arc of `OrderZeroRing` and `PolygonTraceLocalization` compatibility -/

/-- Pullback of ordinary tests along `cableTests` preserves membership in `ordinary`. -/
theorem mem_ordinary_cableTests {a : ActiveData k}
    {legTests : Set (MvPolynomial (Fin 2) k)} {tests : Set (MvPolynomial Coordinate k)}
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    exteriorMinorTest a ∈ ordinary (cableTests legTests tests) := by
  rcases htest with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

/-- The order-zero squared trace of polygon `j` inside `OrderZeroRing a tests`. -/
def orderZeroPolygon (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) :
    OrderZeroRing a tests :=
  ambientToOrderZero a tests (ambientZeroMap tests (polygon j))

/-- The universal coordinate power series of `MatchedArcs.Ring a tests false`. -/
def universalCoordSeries (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (v : Coordinate) : (Ring a tests false)⟦X⟧ :=
  PowerSeries.mk fun n => (presentation a tests false).read (X v) n

private theorem coeff_aeval_universalCoordSeries (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (f : MvPolynomial Coordinate k) (n : ℕ) :
    PowerSeries.coeff n (aeval (universalCoordSeries a tests) f) =
      (presentation a tests false).read f n := by
  let P := presentation a tests false
  let pt : P.Point (Ring a tests false) :=
    ArcPresentation.Point.ofHom P (AlgHom.id k (Ring a tests false))
  have hval : pt.val = universalCoordSeries a tests := by
    funext v
    exact PowerSeries.ext fun m => by
      simp [P, pt, universalCoordSeries, ArcPresentation.Point.ofHom, ArcPresentation.read,
        ArcPresentation.coeff, ArcPresentation.series]
  have heval := ArcPresentation.Point.eval_read P pt f n
  rw [ArcPresentation.Point.eval_ofHom, AlgHom.id_apply, hval] at heval
  exact heval.symm

/-- Every ordinary test evaluates to a unit in `(Ring a tests false)⟦X⟧`. -/
theorem isUnit_aeval_universalCoordSeries_ordinary (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (d : ordinary tests) :
    IsUnit (aeval (universalCoordSeries a tests) d.val) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_aeval_universalCoordSeries]
  exact (presentation a tests false).ordinary_unit d

/-- Auxiliary evaluation map on `MvPolynomial (OrdZeroVar tests) k` lifting
`universalCoordSeries` with inverses of ordinary tests. -/
def ambientZeroUniversalArcAux (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    MvPolynomial (OrdZeroVar tests) k →ₐ[k] (Ring a tests false)⟦X⟧ :=
  aeval (Sum.elim (universalCoordSeries a tests) fun d =>
    (((isUnit_aeval_universalCoordSeries_ordinary a tests d).unit⁻¹ :
      ((Ring a tests false)⟦X⟧)ˣ) : (Ring a tests false)⟦X⟧))

private theorem ambientZeroUniversalArcAux_rename (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (f : MvPolynomial Coordinate k) :
    ambientZeroUniversalArcAux a tests (rename Sum.inl f) =
      aeval (universalCoordSeries a tests) f := by
  unfold ambientZeroUniversalArcAux
  rw [aeval_rename]
  rfl

/-- Lift of the universal coordinate power series to `AmbientZero tests`. -/
def ambientZeroUniversalArc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    AmbientZero tests →ₐ[k] (Ring a tests false)⟦X⟧ :=
  Ideal.Quotient.liftₐ (Ideal.span (ordZeroLocRelations tests))
    (ambientZeroUniversalArcAux a tests) fun p hp => by
      have hker : Ideal.span (ordZeroLocRelations tests) ≤
          RingHom.ker (ambientZeroUniversalArcAux a tests).toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨d, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, map_mul, map_one, ambientZeroUniversalArcAux_rename]
        have h2 : ambientZeroUniversalArcAux a tests (X (.inr d)) =
            (((isUnit_aeval_universalCoordSeries_ordinary a tests d).unit⁻¹ :
              ((Ring a tests false)⟦X⟧)ˣ) : (Ring a tests false)⟦X⟧) := by
          unfold ambientZeroUniversalArcAux
          rw [aeval_X]
          rfl
        rw [h2]
        exact sub_eq_zero.mpr (IsUnit.mul_val_inv _)
      exact hker hp

theorem ambientZeroUniversalArc_map (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k) :
    ambientZeroUniversalArc a tests (ambientZeroMap tests f) =
      aeval (universalCoordSeries a tests) f := by
  rw [ambientZeroUniversalArc, ambientZeroMap, AlgHom.comp_apply, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp]
  exact ambientZeroUniversalArcAux_rename a tests f

/-- The universal formal arc on the order-zero matched chart `OrderZeroRing a tests`
taking values in `PowerSeries (Ring a tests false)` (X l.6090–6101, 6147–6163). -/
def orderZeroUniversalArc (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    OrderZeroRing a tests →ₐ[k] (Ring a tests false)⟦X⟧ :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (eqZero a tests)))
    (ambientZeroUniversalArc a tests) fun p hp => by
      have hker : Ideal.span (Set.range (eqZero a tests)) ≤
          RingHom.ker (ambientZeroUniversalArc a tests).toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change ambientZeroUniversalArc a tests (ambientZeroMap tests (equation a (pivotRow i))) = 0
        rw [ambientZeroUniversalArc_map]
        exact PowerSeries.ext fun n => by
          rw [coeff_aeval_universalCoordSeries, map_zero]
          exact (presentation a tests false).read_eq_zero
            ⟨equation a (pivotRow i), ⟨pivotRow i, rfl⟩⟩ n
      exact hker hp

theorem orderZeroUniversalArc_apply (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (f : MvPolynomial Coordinate k) :
    orderZeroUniversalArc a tests (ambientToOrderZero a tests (ambientZeroMap tests f)) =
      aeval (universalCoordSeries a tests) f :=
  ambientZeroUniversalArc_map a tests f

/-- Reading the `n`-th coefficient of the universal arc on `orderZeroPolygon` recovers
`polygonCoeff a tests false j n` (X l.6095–6098). -/
theorem coeff_orderZeroUniversalArc_polygon (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) (n : ℕ) :
    PowerSeries.coeff n (orderZeroUniversalArc a tests (orderZeroPolygon a tests j)) =
      polygonCoeff a tests false j n := by
  rw [orderZeroPolygon, orderZeroUniversalArc_apply, coeff_aeval_universalCoordSeries]
  rfl

/-- Universal property of `orderZeroUniversalArc`: formal arcs on `OrderZeroRing a tests`
with coefficients in `B` correspond uniquely to `k`-algebra maps `Ring a tests false →ₐ[k] B`
(matching `PolygonTraceLocalization.universal`, X l.6090–6101). -/
theorem orderZeroUniversalArc_universal (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (B : Type) [CommRing B] [Algebra k B]
    (f : OrderZeroRing a tests →ₐ[k] B⟦X⟧) :
    ∃! g : Ring a tests false →ₐ[k] B,
      ∀ x, PowerSeries.map g.toRingHom (orderZeroUniversalArc a tests x) = f x := by
  let P := presentation a tests false
  let φ : MvPolynomial Coordinate k →ₐ[k] B⟦X⟧ :=
    (f.comp (ambientToOrderZero a tests)).comp (ambientZeroMap tests)
  let val : Coordinate → B⟦X⟧ := fun v => φ (X v)
  have hφ_eq : φ = aeval val := by
    ext v : 1
    simp [val]
  let pt : P.Point B :=
    { val := val
      satisfies := fun eq => by
        rcases eq.property with ⟨i, hi⟩
        rw [← hi, ← hφ_eq]
        change f (ambientToOrderZero a tests (ambientZeroMap tests (equation a i))) = 0
        rw [ambientToOrderZero_equation, map_zero]
      ordinaryInv := fun d => PowerSeries.coeff 0
        (f (ambientToOrderZero a tests (ambientZeroInv tests d)))
      ordinary_inv := fun d => by
        let d' : ordinary tests := d
        have hmul : φ d'.val * f (ambientToOrderZero a tests (ambientZeroInv tests d')) = 1 := by
          change f (ambientToOrderZero a tests (ambientZeroMap tests d'.val)) *
              f (ambientToOrderZero a tests (ambientZeroInv tests d')) = 1
          rw [← map_mul, ← map_mul, ambientZeroMap_mul_inv tests d', map_one, map_one]
        have h0 := congrArg (PowerSeries.coeff 0) hmul
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_one,
          hφ_eq] at h0
        exact h0
      firstInv := fun d => False.elim d.property
      first_inv := fun d => False.elim d.property }
  refine ⟨pt.eval P, ?_, ?_⟩
  · intro x
    let mapG : (Ring a tests false)⟦X⟧ →ₐ[k] B⟦X⟧ := PowerSeries.mapAlgHom (pt.eval P)
    suffices h : mapG.comp (orderZeroUniversalArc a tests) = f from DFunLike.congr_fun h x
    apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    ext v : 1
    rcases v with c | d
    · simp only [AlgHom.comp_apply]
      have hXc : Ideal.Quotient.mkₐ k (Ideal.span (ordZeroLocRelations tests)) (X (.inl c)) =
          ambientZeroMap tests (X c) := by
        simp [ambientZeroMap]
      rw [hXc]
      change PowerSeries.map (pt.eval P).toRingHom
          (orderZeroUniversalArc a tests
            (ambientToOrderZero a tests (ambientZeroMap tests (X c)))) =
        f (ambientToOrderZero a tests (ambientZeroMap tests (X c)))
      rw [orderZeroUniversalArc_apply, aeval_X]
      exact PowerSeries.ext fun n => by
        rw [PowerSeries.coeff_map, universalCoordSeries, PowerSeries.coeff_mk]
        change (pt.eval P) (P.read (X c) n) = PowerSeries.coeff n (val c)
        rw [ArcPresentation.Point.eval_read, aeval_X]
    · have hleft : mapG (orderZeroUniversalArc a tests
          (ambientToOrderZero a tests (ambientZeroMap tests d.val))) *
          mapG (orderZeroUniversalArc a tests
            (ambientToOrderZero a tests (ambientZeroInv tests d))) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, ambientZeroMap_mul_inv, map_one, map_one, map_one]
      have hright : f (ambientToOrderZero a tests (ambientZeroMap tests d.val)) *
          f (ambientToOrderZero a tests (ambientZeroInv tests d)) = 1 := by
        rw [← map_mul, ← map_mul, ambientZeroMap_mul_inv, map_one, map_one]
      have hd : mapG (orderZeroUniversalArc a tests
          (ambientToOrderZero a tests (ambientZeroMap tests d.val))) =
          f (ambientToOrderZero a tests (ambientZeroMap tests d.val)) := by
        rw [orderZeroUniversalArc_apply]
        change PowerSeries.map (pt.eval P).toRingHom (aeval (universalCoordSeries a tests) d.val) =
          φ d.val
        rw [hφ_eq]
        exact PowerSeries.ext fun n => by
          rw [PowerSeries.coeff_map, coeff_aeval_universalCoordSeries]
          exact ArcPresentation.Point.eval_read P pt d.val n
      have hinv : mapG (orderZeroUniversalArc a tests
          (ambientToOrderZero a tests (ambientZeroInv tests d))) =
          f (ambientToOrderZero a tests (ambientZeroInv tests d)) := by
        calc mapG (orderZeroUniversalArc a tests
              (ambientToOrderZero a tests (ambientZeroInv tests d)))
            = mapG (orderZeroUniversalArc a tests
                (ambientToOrderZero a tests (ambientZeroInv tests d))) *
                (f (ambientToOrderZero a tests (ambientZeroMap tests d.val)) *
                  f (ambientToOrderZero a tests (ambientZeroInv tests d))) := by
              rw [hright, mul_one]
          _ = (mapG (orderZeroUniversalArc a tests
                (ambientToOrderZero a tests (ambientZeroMap tests d.val))) *
                mapG (orderZeroUniversalArc a tests
                  (ambientToOrderZero a tests (ambientZeroInv tests d)))) *
                f (ambientToOrderZero a tests (ambientZeroInv tests d)) := by
              rw [hd]; ring
          _ = f (ambientToOrderZero a tests (ambientZeroInv tests d)) := by
              rw [hleft, one_mul]
      exact hinv
  · intro g hg
    have heq : ArcPresentation.Point.ofHom P g = pt := by
      apply ArcPresentation.Point.ext_val
      funext c
      have hc := hg (ambientToOrderZero a tests (ambientZeroMap tests (X c)))
      rw [orderZeroUniversalArc_apply, aeval_X] at hc
      exact PowerSeries.ext fun n => by
        have hcn := congrArg (PowerSeries.coeff n) hc
        rw [PowerSeries.coeff_map, universalCoordSeries, PowerSeries.coeff_mk] at hcn
        simpa [ArcPresentation.Point.ofHom, ArcPresentation.read, ArcPresentation.coeff,
          ArcPresentation.series, pt, val, φ] using hcn
    rw [← ArcPresentation.Point.eval_ofHom P g, heq]

/-- `k → Ring a tests false → Ring a tests true` is a scalar tower for `ringTrueAlgebra`. -/
theorem ringTrue_isScalarTower (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    letI := ringTrueAlgebra a tests
    IsScalarTower k (Ring a tests false) (Ring a tests true) := by
  let _ := ringTrueAlgebra a tests
  exact IsScalarTower.of_algebraMap_eq fun r => ((toFinal a tests).commutes r).symm

/-- `Ring a tests true` is the away-localization of `Ring a tests false` at the product of the
four first-jet coefficients of `orderZeroUniversalArc` (matching
`PolygonTraceLocalization.localization`, X l.6049–6052, 6095–6098). -/
theorem ringTrue_isLocalization_universalArc (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    letI := ringTrueAlgebra a tests
    IsLocalization.Away
      (∏ j : Fin 4, PowerSeries.coeff 1
        (orderZeroUniversalArc a tests (orderZeroPolygon a tests j)))
      (Ring a tests true) := by
  let _ := ringTrueAlgebra a tests
  have hprod : (∏ j : Fin 4, PowerSeries.coeff 1
      (orderZeroUniversalArc a tests (orderZeroPolygon a tests j))) = firstJetProduct a tests :=
    Finset.prod_congr rfl fun j _ => coeff_orderZeroUniversalArc_polygon a tests j 1
  rw [hprod]
  exact ringTrue_isLocalization a tests

/-- The order-zero coefficient of `orderZeroUniversalArc` maps via `toFinal` to
`polygonCoeff a tests true j 0` (matching `PolygonTraceLocalization.trace_eq`). -/
theorem toFinal_coeff_zero_universalArc (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) :
    toFinal a tests
        (PowerSeries.coeff 0 (orderZeroUniversalArc a tests (orderZeroPolygon a tests j))) =
      polygonCoeff a tests true j 0 := by
  rw [coeff_orderZeroUniversalArc_polygon, toFinal_polygonCoeff]

/-- Final localization preserves the two ordered cable-leg coefficients. -/
theorem toFinal_cableCoeff (a : ActiveData k) (legTests : Set (MvPolynomial (Fin 2) k))
    (tests : Set (MvPolynomial Coordinate k)) (i : Fin 2) (n : ℕ) :
    toFinal a (cableTests legTests tests)
        (cableCoeff a (cableTests legTests tests) false i n) =
      cableCoeff a (cableTests legTests tests) true i n :=
  toFinal_polygonCoeff a (cableTests legTests tests) (![0, 2] i) n

/-- Final localization commutes with the cable-leg scalar substitution `cableToMatched`
(X l.6076–6089, 6426–6432). -/
theorem toFinal_comp_cableToMatched (a : ActiveData k) (legTests : Set (MvPolynomial (Fin 2) k))
    (tests : Set (MvPolynomial Coordinate k)) :
    (toFinal a (cableTests legTests tests)).comp (cableToMatched a legTests tests false) =
      cableToMatched a legTests tests true := by
  apply (CableLegs.presentation legTests).algHom_ext_read
  intro i n
  change toFinal a (cableTests legTests tests)
      (cableToMatched a legTests tests false (CableLegs.coeff legTests i n)) =
    cableToMatched a legTests tests true (CableLegs.coeff legTests i n)
  rw [cableToMatched_coeff, cableToMatched_coeff, toFinal_cableCoeff]

/-! ### All-orders & localized Koszul discreteness on `cableChart` and telescope compatibility -/

/-- Canonical stage-0 inclusion of `allOrdersKoszul` into the first-jet localization telescope
`localizedAllOrdersKoszul` (X l.6157–6163). -/
def allOrdersKoszulToLocalized (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    GComplex.Hom (allOrdersKoszul a tests) (localizedAllOrdersKoszul a tests) :=
  let T := GComplex.mulTelescope (allOrdersKoszul a tests) 4 (mulByFirstJetKoszul a tests)
  let e0 : GComplex.Hom (allOrdersKoszul a tests) ((allOrdersKoszul a tests).orderShift (-4 * 0)) :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ (allOrdersKoszul a tests).deg (h + 2 * (-4 * (0 : ℤ))) (q - 2 * (-4 * (0 : ℤ)))
        simpa using hx }
  (T.intoColimit 0).comp e0

private theorem mulTelescopeMap_intoColimit {A B : GComplex k} (m : ℤ)
    (μA : GComplex.Hom (A.orderShift m) A) (μB : GComplex.Hom (B.orderShift m) B)
    (φ : GComplex.Hom A B) (hμ : ∀ x, φ.f (μA.f x) = μB.f (φ.f x)) (r : ℕ) (x : A.V) :
    (GComplex.mulTelescopeMap m μA μB φ hμ).f
        (((GComplex.mulTelescope A m μA).intoColimit r).f x) =
      ((GComplex.mulTelescope B m μB).intoColimit r).f (φ.f x) :=
  GComplex.DirectedComplex.mapColimit_incl (GComplex.mulTelescope A m μA)
    (GComplex.mulTelescope B m μB) (fun n => φ.orderShift (-m * (n : ℤ))) _ r x

/-- Chain-level compatibility of the Koszul localization telescope with `toFinal`
(X l.6157–6163, 6421–6445). -/
theorem localizedAllOrdersKoszulToRingTrue_comp_toLocalized (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (z : (allOrdersKoszul a tests).V) :
    (localizedAllOrdersKoszulToRingTrue a tests htest).f
        ((allOrdersKoszulToLocalized a tests).f z) =
      toFinal a tests ((allOrdersKoszulToRingFalse a tests htest).f z) := by
  dsimp only [localizedAllOrdersKoszulToRingTrue, allOrdersKoszulToLocalized, GComplex.Hom.comp,
    LinearMap.comp_apply, LinearMap.id_apply]
  change (telescopeToRingTrue a tests).f
      ((GComplex.mulTelescopeMap 4 (mulByFirstJetKoszul a tests) (mulByFirstJetRingFalse a tests)
          (allOrdersKoszulToRingFalse a tests htest)
          (allOrdersKoszulToRingFalse_mulByFirstJet a tests htest)).f
        (((GComplex.mulTelescope (allOrdersKoszul a tests) 4
          (mulByFirstJetKoszul a tests)).intoColimit 0).f z)) = _
  rw [mulTelescopeMap_intoColimit 4 (mulByFirstJetKoszul a tests) (mulByFirstJetRingFalse a tests)
      (allOrdersKoszulToRingFalse a tests htest)
      (allOrdersKoszulToRingFalse_mulByFirstJet a tests htest) 0 z,
    telescopeToRingTrue_incl, pow_zero, mul_one]

/-- On cohomology, the Koszul localization telescope intertwines `allOrdersKoszulCohomologyEquiv`
and `localizedAllOrdersKoszulCohomologyEquiv` with `toFinal : Ring false → Ring true`. -/
theorem localizedAllOrdersKoszulCohomologyEquiv_toLocalized (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (ξ : (allOrdersKoszul a tests).H) :
    localizedAllOrdersKoszulCohomologyEquiv a tests htest
        ((allOrdersKoszulToLocalized a tests).mapH ξ) =
      toFinal a tests (allOrdersKoszulCohomologyEquiv a tests htest ξ) := by
  obtain ⟨z, hz, rfl⟩ := (allOrdersKoszul a tests).exists_cls ξ
  rw [GComplex.Hom.mapH_cls]
  change (GComplex.ofOrderGradingClassEquiv (presentation a tests true).homogeneousPart
      (presentation a tests true).homogeneousPart_isInternal).symm
      ((localizedAllOrdersKoszulToRingTrue a tests htest).mapH
        ((localizedAllOrdersKoszul a tests).cls ((allOrdersKoszulToLocalized a tests).f z) _)) =
    toFinal a tests
      ((GComplex.ofOrderGradingClassEquiv (presentation a tests false).homogeneousPart
        (presentation a tests false).homogeneousPart_isInternal).symm
        ((allOrdersKoszulToRingFalse a tests htest).mapH ((allOrdersKoszul a tests).cls z hz)))
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  have h1 : (ringTrueComplex a tests).cls
        ((localizedAllOrdersKoszulToRingTrue a tests htest).f
          ((allOrdersKoszulToLocalized a tests).f z)) rfl =
      GComplex.ofOrderGradingClassEquiv (presentation a tests true).homogeneousPart
        (presentation a tests true).homogeneousPart_isInternal
        (toFinal a tests ((allOrdersKoszulToRingFalse a tests htest).f z)) :=
    GComplex.cls_congr _ _ _ (localizedAllOrdersKoszulToRingTrue_comp_toLocalized a tests htest z)
  have h2 : (ringFalseComplex a tests).cls ((allOrdersKoszulToRingFalse a tests htest).f z) rfl =
      GComplex.ofOrderGradingClassEquiv (presentation a tests false).homogeneousPart
        (presentation a tests false).homogeneousPart_isInternal
        ((allOrdersKoszulToRingFalse a tests htest).f z) := rfl
  rw [h1, h2, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The all-orders bigraded Koszul complex specialized to `cableTests legTests tests`
(`MatchedCableScalars.cableChart`, X l.6076–6163). -/
abbrev cableAllOrdersKoszul (a : ActiveData k) (legTests : Set (MvPolynomial (Fin 2) k))
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  allOrdersKoszul a (cableTests legTests tests)

/-- The first-jet localized all-orders bigraded Koszul complex specialized to
`cableTests legTests tests` (`MatchedCableScalars.cableChart`, X l.6157–6163, 6421–6445). -/
abbrev cableLocalizedKoszul (a : ActiveData k) (legTests : Set (MvPolynomial (Fin 2) k))
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  localizedAllOrdersKoszul a (cableTests legTests tests)

/-- Chain-level quasi-isomorphism from `cableAllOrdersKoszul` to the ordinary `cableScalarModule`
at the vacuum object `()` (X l.6090–6163, 6426–6432). -/
def cableAllOrdersKoszulToScalarModule (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    GComplex.Hom (cableAllOrdersKoszul a legTests tests)
      ((cableScalarModule a legTests tests false).obj ()) :=
  allOrdersKoszulToRingFalse a (cableTests legTests tests) htest

theorem cableAllOrdersKoszulToScalarModule_quasiIso (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableAllOrdersKoszulToScalarModule a legTests tests htest).QuasiIso :=
  allOrdersKoszulToRingFalse_quasiIso a (cableTests legTests tests) htest

/-- Chain-level quasi-isomorphism from `cableLocalizedKoszul` to the final localized
`cableScalarModule` at the vacuum object `()` (X l.6157–6163, 6426–6445). -/
def cableLocalizedKoszulToScalarModule (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    GComplex.Hom (cableLocalizedKoszul a legTests tests)
      ((cableScalarModule a legTests tests true).obj ()) :=
  localizedAllOrdersKoszulToRingTrue a (cableTests legTests tests) htest

theorem cableLocalizedKoszulToScalarModule_quasiIso (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableLocalizedKoszulToScalarModule a legTests tests htest).QuasiIso :=
  localizedAllOrdersKoszulToRingTrue_quasiIso a (cableTests legTests tests) htest

/-- Nonzero diagonal cohomology of `cableAllOrdersKoszul` vanishes (X l.6147–6163). -/
theorem cableAllOrdersKoszul_Hδ_eq_bot (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests))
    {m : ℤ} (hm : m ≠ 0) : (cableAllOrdersKoszul a legTests tests).Hδ m = ⊥ :=
  allOrdersKoszul_Hδ_eq_bot a (cableTests legTests tests) htest hm

/-- Total cohomology of `cableAllOrdersKoszul` is concentrated in `δ = 0`. -/
theorem cableAllOrdersKoszul_Hδ_zero_eq_top (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableAllOrdersKoszul a legTests tests).Hδ 0 = ⊤ :=
  allOrdersKoszul_Hδ_zero_eq_top a (cableTests legTests tests) htest

/-- `cableAllOrdersKoszul` has diagonal lower bound `0`. -/
theorem cableAllOrdersKoszul_cohGE (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableAllOrdersKoszul a legTests tests).CohGE 0 :=
  allOrdersKoszul_cohGE a (cableTests legTests tests) htest

/-- Linear equivalence `H (cableAllOrdersKoszul) ≃ₗ[k] Ring a (cableTests legTests tests) false`. -/
def cableAllOrdersKoszulCohomologyEquiv (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableAllOrdersKoszul a legTests tests).H ≃ₗ[k]
      Ring a (cableTests legTests tests) false :=
  allOrdersKoszulCohomologyEquiv a (cableTests legTests tests) htest

/-- Nonzero diagonal cohomology of `cableLocalizedKoszul` vanishes (X l.6157–6163, 6421–6445). -/
theorem cableLocalizedKoszul_Hδ_eq_bot (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests))
    {m : ℤ} (hm : m ≠ 0) : (cableLocalizedKoszul a legTests tests).Hδ m = ⊥ :=
  localizedAllOrdersKoszul_Hδ_eq_bot a (cableTests legTests tests) htest hm

/-- Total cohomology of `cableLocalizedKoszul` is concentrated in `δ = 0`. -/
theorem cableLocalizedKoszul_Hδ_zero_eq_top (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableLocalizedKoszul a legTests tests).Hδ 0 = ⊤ :=
  localizedAllOrdersKoszul_Hδ_zero_eq_top a (cableTests legTests tests) htest

/-- `cableLocalizedKoszul` has diagonal lower bound `0`. -/
theorem cableLocalizedKoszul_cohGE (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableLocalizedKoszul a legTests tests).CohGE 0 :=
  localizedAllOrdersKoszul_cohGE a (cableTests legTests tests) htest

/-- Linear equivalence `H (cableLocalizedKoszul) ≃ₗ[k] Ring a (cableTests legTests tests) true`. -/
def cableLocalizedKoszulCohomologyEquiv (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    (cableLocalizedKoszul a legTests tests).H ≃ₗ[k]
      Ring a (cableTests legTests tests) true :=
  localizedAllOrdersKoszulCohomologyEquiv a (cableTests legTests tests) htest

/-- `cableScalarClass` composed with `cableAllOrdersKoszulCohomologyEquiv` equals the
cohomology map of `cableAllOrdersKoszulToScalarModule`. -/
theorem cableScalarClass_comp_allOrdersKoszulEquiv (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests))
    (ξ : (cableAllOrdersKoszul a legTests tests).H) :
    cableScalarClass a legTests tests false
        (cableAllOrdersKoszulCohomologyEquiv a legTests tests htest ξ) =
      (cableAllOrdersKoszulToScalarModule a legTests tests htest).mapH ξ :=
  (GComplex.ofOrderGradingClassEquiv (cableChart a legTests tests false).homogeneousPart
    (cableChart a legTests tests false).homogeneousPart_isInternal).apply_symm_apply _

/-- `cableScalarClass` composed with `cableLocalizedKoszulCohomologyEquiv` equals the
cohomology map of `cableLocalizedKoszulToScalarModule`. -/
theorem cableScalarClass_comp_localizedKoszulEquiv (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests))
    (ξ : (cableLocalizedKoszul a legTests tests).H) :
    cableScalarClass a legTests tests true
        (cableLocalizedKoszulCohomologyEquiv a legTests tests htest ξ) =
      (cableLocalizedKoszulToScalarModule a legTests tests htest).mapH ξ :=
  (GComplex.ofOrderGradingClassEquiv (cableChart a legTests tests true).homogeneousPart
    (cableChart a legTests tests true).homogeneousPart_isInternal).apply_symm_apply _

/-- The cable-leg scalar substitution `cableToMatched` commutes with the Koszul localization
telescope on cohomology (X l.6076–6089, 6157–6163). -/
theorem cableLocalizedKoszul_compat_cablePoint (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests))
    (y : CableLegs.Ring legTests) :
    cableLocalizedKoszulCohomologyEquiv a legTests tests htest
        ((allOrdersKoszulToLocalized a (cableTests legTests tests)).mapH
          ((cableAllOrdersKoszulCohomologyEquiv a legTests tests htest).symm
            (cableToMatched a legTests tests false y))) =
      cableToMatched a legTests tests true y := by
  rw [cableLocalizedKoszulCohomologyEquiv,
    localizedAllOrdersKoszulCohomologyEquiv_toLocalized,
    cableAllOrdersKoszulCohomologyEquiv, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (toFinal_comp_cableToMatched a legTests tests) y

/-- Ordinary matched scalar domain criterion on `cableChart`. -/
theorem cableRing_false_isDomain (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a (cableTests legTests tests))]
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    IsDomain (Ring a (cableTests legTests tests) false) :=
  ring_false_isDomain a (cableTests legTests tests) htest

/-- Final localized matched scalar domain criterion on `cableChart`, directly discharging
`PolygonData.afDomain` (X l.6090–6098, 6169–6177). -/
theorem cableRing_true_isDomain (a : ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial Coordinate k))
    [IsDomain (OrderZeroRing a (cableTests legTests tests))]
    (htest : exteriorMinorTest a ∈ ordinary (cableTests legTests tests)) :
    IsDomain (Ring a (cableTests legTests tests) true) :=
  ring_true_isDomain a (cableTests legTests tests) htest

end ExoticS4.Handles.MatchedArcs

/-! ### Chain-level filtration transport and cleaved relative skeleta bridges -/

namespace ExoticS4.GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- A chain map induces a zero-differential chain map on `quotientCohomologyComplex`. -/
def Hom.toQuotientCohomology (f : Hom A B) :
    Hom A.quotientCohomologyComplex B.quotientCohomologyComplex where
  f := f.mapH
  comm := by
    let g : A.quotientCohomologyComplex.V →ₗ[k] B.quotientCohomologyComplex.V := f.mapH
    change g ∘ₗ A.quotientCohomologyComplex.d = B.quotientCohomologyComplex.d ∘ₗ g
    rw [quotientCohomologyComplex_d, quotientCohomologyComplex_d, LinearMap.comp_zero,
      LinearMap.zero_comp]
  deg_le h q _ hx := f.mapH_mem_Hdeg hx

/-- The embedding of a deformation retract induces an isomorphism on cohomology. -/
private theorem deformationRetract_embed_quasiIso (r : DeformationRetract A B) :
    r.embed.QuasiIso := by
  have hpe (ξ : B.H) : r.project.mapH (r.embed.mapH ξ) = ξ := by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id B) r.project_include ξ).trans (Hom.mapH_id B ξ)
  refine ⟨Function.LeftInverse.injective hpe, fun η => ?_⟩
  obtain ⟨ξ, hξ⟩ := r.project_quasiIso.2 (r.project.mapH η)
  refine ⟨r.project.mapH η, r.project_quasiIso.1 ?_⟩
  exact hpe (r.project.mapH η)

/-- Explicit chain-level quasi-inverse of any quasi-isomorphism over a field, via
`cohomologyRetract` (bigraded formality over a field). -/
def Hom.quasiInverse (f : Hom A B) (hf : f.QuasiIso) : Hom B A :=
  ((cohomologyRetract A).embed.comp (f.toQuotientCohomology.inverse hf)).comp
    (cohomologyRetract B).project

theorem Hom.quasiInverse_quasiIso (f : Hom A B) (hf : f.QuasiIso) :
    (f.quasiInverse hf).QuasiIso := by
  have hInv : (f.toQuotientCohomology.inverse hf).QuasiIso :=
    Hom.quasiIso_of_bijective (f.toQuotientCohomology.inverse hf)
      (LinearEquiv.ofBijective f.toQuotientCohomology.f hf).symm.bijective
  exact Hom.QuasiIso.comp
    (Hom.QuasiIso.comp (deformationRetract_embed_quasiIso (cohomologyRetract A)) hInv)
    (cohomologyRetract B).project_quasiIso

/-- Over a field, any quasi-isomorphism span `QuasiIsomorphic A B` yields a direct chain-level
quasi-isomorphism `Hom A B`. -/
def QuasiIsomorphic.toHom (h : QuasiIsomorphic A B) : Hom A B :=
  h.choose_spec.choose_spec.choose.comp
    (h.choose_spec.choose.quasiInverse h.choose_spec.choose_spec.choose_spec.1)

theorem QuasiIsomorphic.toHom_quasiIso (h : QuasiIsomorphic A B) : h.toHom.QuasiIso :=
  Hom.QuasiIso.comp h.choose_spec.choose_spec.choose_spec.2
    (Hom.quasiInverse_quasiIso _ h.choose_spec.choose_spec.choose_spec.1)

/-- Transport an exhaustive filtration across a `QuasiIsomorphic` span over a field,
retaining the exact same stages and transition maps. -/
def Filtration.ofQuasiIsomorphic (F : Filtration A) (h : QuasiIsomorphic A B) : Filtration B :=
  F.postcompose h.toHom h.toHom_quasiIso

end ExoticS4.GComplex

namespace ExoticS4.Handles

open DGCat GComplex Strict

variable {k : Type} [Field k]

/-- Any left module over `CableLegs.category` with relative bound `0` has `CohGE 0` at `()`,
by testing against the connective regular right module `coyoneda ()` and applying
`coyonedaAug_quasiIso` (X l.5850–5855, 6003–6010). -/
theorem cableObj_cohGE_of_hasRelativeBound {legTests : Set (MvPolynomial (Fin 2) k)}
    (L : (CableLegs.category legTests).LeftModule) (hL : L.HasRelativeBound 0) :
    (L.obj ()).CohGE 0 := by
  have hCoy : ((CableLegs.category legTests).coyoneda ()).CohGE 0 := fun _ =>
    ofOrderGrading_cohGE (CableLegs.presentation legTests).homogeneousPart
      (CableLegs.presentation legTests).homogeneousPart_isInternal
  exact CohGE.of_surjective _ (coyonedaAug_quasiIso L ()).2 (hL _ hCoy)

/-- From `(cable.obj j).CohGE 0` and handle relative bound `0`, the inner cleaved module
`(innerCable handle cable).right j` has cohomology in `δ ≥ 0` (X l.6424–6439). -/
theorem innerCable_cohGE_of_cableObj {E J : DGCat k}
    (handle : Bimodule E (scalar k)) (cable : J.LeftModule) (j : J.Obj)
    (hObj : (cable.obj j).CohGE 0) (hHandle : ∀ e, (handle.left e).HasRelativeBound 0) :
    ((innerCable handle cable).right j).CohGE 0 := by
  intro e
  exact hHandle e ((Bimodule.ofLeftModule cable).right j) (fun _ => hObj)

/-- From `CableCounit` (Proposition 9.3) and handle relative bound `0`, the inner cleaved module
`(innerCable handle Rcab).right ()` has cohomology in `δ ≥ 0` (X l.6003–6010, 6424–6439). -/
theorem innerCable_cohGE_of_cableCounit {E : DGCat k} {legTests : Set (MvPolynomial (Fin 2) k)}
    (handle : Bimodule E (scalar k))
    (Rcab : (CableLegs.category legTests).LeftModule)
    {cabUnit : (Rcab.obj ()).V} (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0)
    (counit : CableCounit Rcab () cabUnit)
    (hHandle : ∀ e, (handle.left e).HasRelativeBound 0) :
    ((innerCable handle Rcab).right ()).CohGE 0 :=
  innerCable_cohGE_of_cableObj handle Rcab ()
    (cableObj_cohGE_of_hasRelativeBound Rcab (counit.resolution hc hd).bounds.1) hHandle

/-- When the cable vacuum unit is read through `cableUnitOfStrictCut` (k9's strict trace
comparison of `cableTracePoint`), `Rcab.ofElement () cabUnit` coincides with
`cableUnitOfStrictCut` as a left-module morphism (X l.5860–5861, 5990–5996). -/
theorem cableUnitOfStrictCut_eq_ofElement (D : StrictMonoidalDGCat k)
    (T : DGFunctor D.cat D.cat) {J : DGCat k} (cable : J.LeftModule) (j : J.Obj)
    (glue : GComplex.Hom (cableCutHom D T) (cable.obj j))
    (x : (strictCableArrow D T D.unitObj).V) (hx : (strictCableArrow D T D.unitObj).d x = 0)
    (hd : x ∈ (strictCableArrow D T D.unitObj).deg 0 0)
    {u : (cable.obj j).V} (hu : (cable.obj j).d u = 0) (hud : u ∈ (cable.obj j).deg 0 0)
    (hmark : glue.f ((DGBicat.twistedTraceInsert D.toDGBicat.tautologicalBimodule
      (cableSeamTwist D T) (cableVacuum D T) (cableVacuum D T) D.unitObj).f x) = u) :
    cableUnitOfStrictCut D T cable j glue x hx hd = cable.ofElement j u hu hud := by
  have hEq : (((cableUnitOfStrictCut D T cable j glue x hx hd).app j).f (J.id j)) = u :=
    (cableUnitOfStrictCut_id D T cable j glue x hx hd).trans hmark
  cases h : cableUnitOfStrictCut D T cable j glue x hx hd with
  | mk app nat =>
    have hEq' : (app j).f (J.id j) = u := by simpa [h] using hEq
    congr 1
    funext b
    apply GComplex.Hom.ext
    apply LinearMap.ext
    intro f
    have hnat := nat j b f (J.id j)
    change (app b).f (J.compL j j b f (J.id j)) = cable.actL j b f ((app j).f (J.id j)) at hnat
    rw [J.compL_id, hEq'] at hnat
    exact hnat

/-- Direct chain-level quasi-isomorphism from the cleaved double bar to the geometric module `N`,
obtained by inverting `C.toBar` over the field `k` via `cohomologyRetract`. -/
def cleavedModelCompare {R J : DGCat k} {N : R.RightModule} {cable : J.LeftModule}
    {legVac : J.Obj} (C : PageCalculation.CleavedPolygonModel N cable legVac) (r : R.Obj) :
    GComplex.Hom ((cleavedCable C.polygon C.handle cable).obj r legVac) (N.obj r) :=
  (C.toN.app r).comp ((C.toBar.app r).quasiInverse (C.toBar_quasiIso r))

theorem cleavedModelCompare_quasiIso {R J : DGCat k} {N : R.RightModule} {cable : J.LeftModule}
    {legVac : J.Obj} (C : PageCalculation.CleavedPolygonModel N cable legVac) (r : R.Obj) :
    (cleavedModelCompare C r).QuasiIso :=
  GComplex.Hom.QuasiIso.comp (C.toN_quasiIso r)
    (GComplex.Hom.quasiInverse_quasiIso (C.toBar.app r) (C.toBar_quasiIso r))

/-- The exhaustive relative skeletal filtration on `N.obj r` induced by `cleavedRelativeSkeleton`
and `cleavedRelativeSkeletonIncl` via `C : CleavedPolygonModel` (X l.6421–6449). -/
def cleavedRelativeFiltration {R J A : DGCat k} {N : R.RightModule} {cable : J.LeftModule}
    {legVac : J.Obj} (C : PageCalculation.CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (r : R.Obj) :
    GComplex.Filtration (N.obj r) :=
  (F.relativeSkeletonFiltration ((innerCable C.handle cable).right legVac)
    (C.polygon.left r) hsurj).postcompose (cleavedModelCompare C r)
    (cleavedModelCompare_quasiIso C r)

/-- Stage `n` of `cleavedRelativeFiltration` is literally `cleavedRelativeSkeleton`. -/
theorem cleavedRelativeFiltration_stage {R J A : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj}
    (C : PageCalculation.CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (r : R.Obj) (n : ℕ) :
    (cleavedRelativeFiltration C F hsurj r).stage n =
      cleavedRelativeSkeleton F C.polygon C.handle cable r legVac n := rfl

/-- The inclusion of stage `n` in `cleavedRelativeFiltration` factors through
`cleavedRelativeSkeletonIncl`. -/
theorem cleavedRelativeFiltration_incl {R J A : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj}
    (C : PageCalculation.CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (r : R.Obj) (n : ℕ) :
    (cleavedRelativeFiltration C F hsurj r).incl n =
      (cleavedModelCompare C r).comp
        (cleavedRelativeSkeletonIncl F C.polygon C.handle cable r legVac n) := rfl

/-- Stage 0 of `cleavedRelativeFiltration` is quasi-isomorphic to the length-0 tested induced
word (discharging `PolygonData.skel_zero`, X l.6424–6429, 6448–6451). -/
theorem cleavedRelativeFiltration_zero {R J A : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj}
    (C : PageCalculation.CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (r : R.Obj) :
    QuasiIsomorphic
      (F.relativeTestedInduction ((innerCable C.handle cable).right legVac) (C.polygon.left r) 0)
      ((cleavedRelativeFiltration C F hsurj r).stage 0) :=
  F.relativeSkeleton_zero ((innerCable C.handle cable).right legVac) (C.polygon.left r)

/-- Each successive cone of `cleavedRelativeFiltration` is quasi-isomorphic to the next tested
induced word (discharging `PolygonData.skel_layer`, X l.6424–6449). -/
theorem cleavedRelativeFiltration_layer {R J A : DGCat k} {N : R.RightModule}
    {cable : J.LeftModule} {legVac : J.Obj}
    (C : PageCalculation.CleavedPolygonModel N cable legVac)
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (r : R.Obj) (s : ℕ) :
    QuasiIsomorphic
      (F.relativeTestedInduction ((innerCable C.handle cable).right legVac)
        (C.polygon.left r) (s + 1))
      (GComplex.cone ((cleavedRelativeFiltration C F hsurj r).next s)) :=
  F.relativeSkeleton_layer ((innerCable C.handle cable).right legVac) (C.polygon.left r) s

/-- Every shifted word of the cleaved relative bar has `CohGE 0`, discharged from strictness of
`F` (iterated via `RelativeRemainderBound`), `CableCounit` (Proposition 9.3), and the handle
and polygon relative bounds (discharging `PolygonData.word_cohGE`, X l.6424–6445). -/
theorem cleavedRelativeWord_cohGE {R A : DGCat k} {legTests : Set (MvPolynomial (Fin 2) k)}
    {N : R.RightModule} {Rcab : (CableLegs.category legTests).LeftModule}
    {cabUnit : (Rcab.obj ()).V} (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) (counit : CableCounit Rcab () cabUnit)
    (C : PageCalculation.CleavedPolygonModel N Rcab ())
    (F : DGFunctor A C.matchAlg) (hF : F.IsStrict)
    (hHandle : ∀ e, (C.handle.left e).HasRelativeBound 0)
    (hPoly : ∀ r, (F.restrictLeft (C.polygon.left r)).HasRelativeBound 0)
    (r : R.Obj) (s : ℕ) :
    (F.relativeTestedInduction ((innerCable C.handle Rcab).right ())
      (C.polygon.left r) s).CohGE 0 :=
  C.testedInduction_cohGE F hF r
    (innerCable_cohGE_of_cableCounit C.handle Rcab hc hd counit hHandle) (hPoly r) s

/-- The cleaved polygon module `N` has `CohGE 0`, discharged from `CleavedSkeleta`,
`RelativeRemainderBound`, and `CableCounit` (discharging `PolygonData.thm_10_6_N` and
`PolygonData.thm_10_6_Nf`, X l.6380, 6436–6449). -/
theorem cleavedModel_cohGE_of_counit {R A : DGCat k} {legTests : Set (MvPolynomial (Fin 2) k)}
    {N : R.RightModule} {Rcab : (CableLegs.category legTests).LeftModule}
    {cabUnit : (Rcab.obj ()).V} (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) (counit : CableCounit Rcab () cabUnit)
    (C : PageCalculation.CleavedPolygonModel N Rcab ())
    (F : DGFunctor A C.matchAlg) (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (hHandle : ∀ e, (C.handle.left e).HasRelativeBound 0)
    (hPoly : ∀ r, (F.restrictLeft (C.polygon.left r)).HasRelativeBound 0) :
    N.CohGE 0 :=
  (C.toCleavedBarBound F hsurj hF
    (innerCable_cohGE_of_cableCounit C.handle Rcab hc hd counit hHandle) hPoly).cohGE

/-- Any chain map `v0` whose cofiber has diagonal lower bound `0` is injective on `H_δ^0`
(discharging `PolygonData.v0_lowest`, X l.6439–6444). -/
theorem v0_lowest_of_cone_cohGE {V0 S0 : GComplex k} (v0 : GComplex.Hom V0 S0)
    (hcone : (GComplex.cone v0).CohGE 0) :
    ∀ η ∈ V0.Hδ 0, v0.mapH η = 0 → η = 0 :=
  fun η hη hz => GComplex.injective_of_cone_cohGE v0 hcone η hη hz

/-- Factoring `v0 = handleStep ∘ polyStep` through a polygon-unit comparison of cofiber bound
`≥ 1` and a positive handle comparison of cofiber bound `≥ 1` (or `≥ 0`) yields `(cone v0).CohGE 0`
and hence `v0_lowest` (X l.6439–6444). -/
theorem cone_comp_cohGE_zero_of_factors {V0 Mid S0 : GComplex k}
    (polyStep : GComplex.Hom V0 Mid) (handleStep : GComplex.Hom Mid S0)
    (hPoly : (GComplex.cone polyStep).CohGE 1) (hHandle : (GComplex.cone handleStep).CohGE 0) :
    (GComplex.cone (handleStep.comp polyStep)).CohGE 0 :=
  polyStep.cone_comp_cohGE handleStep (hPoly.mono (by decide)) hHandle

/-- Pairing the localized all-orders Koszul complex with the cable vacuum unit `cabUnit` inside
`barTensor (cableScalarModule ... true) Rcab` (X l.6426–6451). -/
def koszulCableScal (a : MatchedArcs.ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial MatchedArcs.Coordinate k))
    (htest : MatchedArcs.exteriorMinorTest a ∈
      MatchedArcs.ordinary (MatchedArcs.cableTests legTests tests))
    (Rcab : (CableLegs.category legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) :
    (MatchedArcs.cableLocalizedKoszul a legTests tests).H →ₗ[k]
      (DGCat.barTensor
        (MatchedArcs.cableScalarModule a legTests tests true) Rcab).H :=
  (DGCat.barPairWith (MatchedArcs.cableScalarModule a legTests tests true) Rcab ()
      cabUnit hc hd).mapH ∘ₗ
    (MatchedArcs.cableLocalizedKoszulToScalarModule a legTests tests htest).mapH

/-- `koszulCableScal` agrees with pairing `cableScalarClass` via
`cableLocalizedKoszulCohomologyEquiv`. -/
theorem koszulCableScal_eq_pair (a : MatchedArcs.ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial MatchedArcs.Coordinate k))
    (htest : MatchedArcs.exteriorMinorTest a ∈
      MatchedArcs.ordinary (MatchedArcs.cableTests legTests tests))
    (Rcab : (CableLegs.category legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0)
    (ξ : (MatchedArcs.cableLocalizedKoszul a legTests tests).H) :
    koszulCableScal a legTests tests htest Rcab cabUnit hc hd ξ =
      (DGCat.barPairWith (MatchedArcs.cableScalarModule a legTests tests true) Rcab ()
        cabUnit hc hd).mapH
        (MatchedArcs.cableScalarClass a legTests tests true
          (MatchedArcs.cableLocalizedKoszulCohomologyEquiv a legTests tests htest ξ)) := by
  change (DGCat.barPairWith _ _ _ _ _ _).mapH
      ((MatchedArcs.cableLocalizedKoszulToScalarModule a legTests tests htest).mapH ξ) = _
  rw [MatchedArcs.cableScalarClass_comp_localizedKoszulEquiv]

/-- Injectivity of `koszulCableScal` directly from `MatchedArcKoszul` (localized Koszul
discreteness) and `CableCounit` (Proposition 9.3, X l.6447–6451). -/
theorem koszulCableScal_injective (a : MatchedArcs.ActiveData k)
    (legTests : Set (MvPolynomial (Fin 2) k)) (tests : Set (MvPolynomial MatchedArcs.Coordinate k))
    (htest : MatchedArcs.exteriorMinorTest a ∈
      MatchedArcs.ordinary (MatchedArcs.cableTests legTests tests))
    (Rcab : (CableLegs.category legTests).LeftModule)
    (cabUnit : (Rcab.obj ()).V) (hc : (Rcab.obj ()).d cabUnit = 0)
    (hd : cabUnit ∈ (Rcab.obj ()).deg 0 0) (counit : CableCounit Rcab () cabUnit) :
    Function.Injective (koszulCableScal a legTests tests htest Rcab cabUnit hc hd) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have hmem : (MatchedArcs.cableLocalizedKoszulToScalarModule a legTests tests htest).mapH ξ ∈
      ((MatchedArcs.cableScalarModule a legTests tests true).obj ()).Hδ 0 := by
    rw [← MatchedArcs.cableScalarClass_comp_localizedKoszulEquiv]
    exact MatchedArcs.cableScalarClass_mem _ _ _ _ _
  have hzero := DGCat.LeftModule.pair_injective_of_cofiber_bound Rcab () cabUnit hc hd
    (counit.resolution hc hd).bounds.2
    (MatchedArcs.cableScalarModule a legTests tests true)
    (MatchedArcs.cableScalarModule_cohGE a legTests tests true) _ hmem hξ
  exact (MatchedArcs.cableLocalizedKoszulToScalarModule_quasiIso a legTests tests htest).1
    (hzero.trans (map_zero _).symm)

end ExoticS4.Handles

/-! ### `PolygonTraceLocalization.ofMatchedArcs` and bundled `CleavedPolygonPackage` -/

namespace ExoticS4

open Handles Handles.MatchedArcs

variable {k : Type} [Field k] [CharZero k]

/-- Construct `PolygonTraceLocalization M` on the canonical matched-arc chart
`OrderZeroRing` and its arc ring `Ring ... false`, automatically discharging `arc`, `universal`,
`arcToFinal`, `tower`, `localization`, and `trace_eq` via `orderZeroUniversalArc` and
`ringTrue_isLocalization` (X l.6049–6052, 6090–6177). -/
def PolygonTraceLocalization.ofMatchedArcs {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
    (M : PolygonModule S)
    (squaredTrace : ∀ i, K.bars.H i →
      OrderZeroRing M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests))
    (matched : PolygonMatched K.bars squaredTrace
      (orderZeroPolygon M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)))
    (holonomy : ∀ (B : Type) [Field B] [IsAlgClosed B] [Algebra k B]
      (p : OrderZeroRing M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[k] B),
      ∃ r : ∀ i, K.bars.H i → Matrix.GeneralLinearGroup (Fin 2) B,
        (∀ i g h, ∃ u : Bˣ, (r i (g * h)).val = (u : B) • ((r i g).val * (r i h).val)) ∧
        ∀ i g, p (squaredTrace i g) = sqTrace (r i g).val)
    (atPin : OrderZeroRing M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) →ₐ[k] k)
    (pin_eq : ∀ i g, atPin (squaredTrace i g) = (pin.ρ i g).val.trace ^ 2)
    (slotClass : ∀ (_ : Fin 11), (M.Rf.Hom M.ptf M.ptf).H)
    (slotClass_eq : ∀ e, let a := M.slotVacuum e
      HEq (slotClass e) ((((S.slotToR e).comp M.vacuumToFinal).map a a).mapH
        (((S.slotAlg e).Hom a a).cls ((M.slotFirstJet e).cycle a) ((M.slotFirstJet e).closed a))))
    (slot_action : ∀ e b, (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal b) (slotClass e) =
      M.scal (b * toFinal M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
        (polygonCoeff M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) false
          (slotPolygon e) 1))) :
    PolygonTraceLocalization M where
  chart := OrderZeroRing M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
  arcs := Ring M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) false
  squaredTrace := squaredTrace
  polygonTrace := orderZeroPolygon M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
  matched := matched
  holonomy := holonomy
  atPin := atPin
  pin_eq := pin_eq
  arc := orderZeroUniversalArc M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
  universal := orderZeroUniversalArc_universal M.matchedActive
    (cableTests M.cableOrdinaryTests M.matchedTests)
  arcToFinal := ringTrueAlgebra M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
  tower := ringTrue_isScalarTower M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
  localization := ringTrue_isLocalization_universalArc M.matchedActive
    (cableTests M.cableOrdinaryTests M.matchedTests)
  trace_eq j := toFinal_coeff_zero_universalArc M.matchedActive
    (cableTests M.cableOrdinaryTests M.matchedTests) j
  slotClass := slotClass
  slotClass_eq := slotClass_eq
  slot_action e b := by
    change (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal b) (slotClass e) =
      M.scal (b * toFinal M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
        (PowerSeries.coeff 1
          (orderZeroUniversalArc M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
            (orderZeroPolygon M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
              (slotPolygon e)))))
    rw [coeff_orderZeroUniversalArc_polygon]
    exact slot_action e b

/-- The localized first-jet product of `PolygonTraceLocalization.ofMatchedArcs` is literally
`firstJetProduct`, whose telescope cohomology equivalence is
`cableLocalizedKoszulCohomologyEquiv`. -/
theorem PolygonTraceLocalization.ofMatchedArcs_firstJetProduct {G : DerivedGluingTheory k}
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
    {S : VacuumSewing G K pin} (M : PolygonModule S) :
    (∏ j : Fin 4, PowerSeries.coeff 1
      (orderZeroUniversalArc M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests)
        (orderZeroPolygon M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) j))) =
      firstJetProduct M.matchedActive (cableTests M.cableOrdinaryTests M.matchedTests) :=
  Finset.prod_congr rfl fun j _ => coeff_orderZeroUniversalArc_polygon _ _ j 1

/-- **Bundled C10 cleaved Koszul assembly package** (Paper X l.6076–6449).

Supplies the geometric handle, slot, seam, boundary, cable-counit, matched-arc, and cleaved
bimodule inputs, and automatically discharges the homological skeletal/domain/injectivity
obligations of `PolygonData` (`afDomain`, `thm_10_6_N`, `word`, `word_cohGE`, `skel`,
`skel_zero`, `skel_layer`, `v0_lowest`) from `MatchedArcKoszul`, `CleavedSkeleta`,
`RelativeRemainderBound`, and `CableUnitLift`. -/
structure CleavedPolygonPackage {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} (S : VacuumSewing G K pin) where
  /-- The annular theory (Theorem 7.1). -/
  annular : AnnularTheory k
  /-- Claim 4.0 annular comparison. -/
  annularTie : AnnularComparison G.gl2 annular
  /-- The classical handle arc ring `S_H`. -/
  SH : Type
  [shRing : CommRing SH]
  [shAlg : Algebra k SH]
  /-- The handle dg algebra. -/
  handleAlg : DGCat k
  /-- The inclusion `S_H → R_H`. -/
  classicalToHandle : DGCat.DGFunctor (DGCat.ofAlgebra SH) handleAlg
  /-- Positive graph comparison discharging Corollary 8.4 (`cor_8_4`). -/
  handlePositive : Handles.PositiveComparison classicalToHandle
  /-- The jet ring `J_e` at each torus slot. -/
  slotJet : Fin 11 → Type
  [slotJetRing : ∀ e, CommRing (slotJet e)]
  [slotJetAlg : ∀ e, Algebra k (slotJet e)]
  /-- The slot map `J_e → E_e`. -/
  jetToSlot : ∀ e, DGCat.DGFunctor (DGCat.ofAlgebra (slotJet e)) (S.slotAlg e)
  /-- Theorem 8.5(1) slot strictness. -/
  thm_8_5_1 : ∀ e, (jetToSlot e).IsStrict
  /-- Classical seam page algebras. -/
  seamClassical : Fin 8 → Type
  [seamClassicalRing : ∀ i, CommRing (seamClassical i)]
  [seamClassicalAlg : ∀ i, Algebra k (seamClassical i)]
  /-- Ordinary marked pants map `S → R_U`. -/
  classicalToSeam : ∀ i, DGCat.DGFunctor (DGCat.ofAlgebra (seamClassical i)) (S.seamAlg i)
  /-- Theorem 8.5(2) seam strictness. -/
  thm_8_5_2 : ∀ i, (classicalToSeam i).IsStrict
  /-- Placed cuff algebras on the four pants. -/
  cuffAlgebra : Fin 4 → Finset (Fin 3) → DGCat k
  /-- Inclusion of full cuff collars into the seam algebra. -/
  cuffPlacement : ∀ i I, DGCat.DGFunctor (cuffAlgebra i I) (S.seamAlg (i.castLE (by decide)))
  /-- Placement of an incident slot on the cuff bank. -/
  slotToCuffs : ∀ i j, DGCat.DGFunctor (S.slotAlg (pantsSlot i j)) (cuffAlgebra i Finset.univ)
  cuff_on_vacuum : ∀ i j,
    ((slotToCuffs i j).comp (cuffPlacement i Finset.univ)).comp
      (S.seamToR (i.castLE (by decide))) = S.slotToR (pantsSlot i j)
  /-- First-jet coefficients at the eleven slots. -/
  slotFirstJet : ∀ e, Handles.FirstJet (S.slotAlg e)
  /-- Empty object at which the geometric first-jet coefficient is read at each slot. -/
  slotVacuum : ∀ e, (S.slotAlg e).Obj
  slot_vacuum : ∀ e, (S.slotToR e).obj (slotVacuum e) = S.pt
  /-- Marked slot holonomy word in the exterior sweep theory. -/
  slotHolonomy : Fin 8 × Fin 8 → S.sweeps.Word
  slot_first_coefficient : ∀ e,
    let a := slotVacuum e
    HEq (((S.slotToR e).map a a).mapH
      (((S.slotAlg e).Hom a a).cls ((slotFirstJet e).cycle a) ((slotFirstJet e).closed a)))
      (S.locEnd.mapH (S.sweeps.vacuumCoeff (slotHolonomy (polygonSlotSeams e)) 1))
  /-- First-jet coefficients of the incident slots read on each cuff bank. -/
  cuffFirstJet : ∀ i, Fin 3 → Unit → Handles.FirstJet (cuffAlgebra i Finset.univ)
  cuff_first_jet : ∀ i j,
    (slotFirstJet (pantsSlot i j)).PreservedBy (cuffFirstJet i j ()) (slotToCuffs i j)
  /-- Central extensions of the placed cuffs of each ordinary pants. -/
  boundary : ∀ i, Handles.BoundaryComparison _ _ (classicalToSeam (i.castLE (by decide)))
    (cuffPlacement i)
  /-- First-jet localization at the selected cuff of each pants. -/
  boundaryFirstJet : ∀ i, Handles.LocalizedBoundary (boundary i)
    (fun _ : Unit => (0 : Fin 3)) (cuffFirstJet i)
  /-- Joint ordinary squared-trace denominators at the two ordered cable legs. -/
  cableOrdinaryTests : Set (MvPolynomial (Fin 2) k)
  /-- The cable algebra `R_cab` as a left module over the cable-leg coefficients. -/
  Rcab : (Handles.CableLegs.category cableOrdinaryTests).LeftModule
  /-- The cable vacuum unit of bidegree `(0, 0)`. -/
  cabUnit : (Rcab.obj ()).V
  cabUnit_closed : (Rcab.obj ()).d cabUnit = 0
  cabUnit_deg : cabUnit ∈ (Rcab.obj ()).deg 0 0
  /-- Marked normalized counit tower discharging Proposition 9.3. -/
  cableCounit : Handles.CableCounit Rcab () cabUnit
  /-- Active meridian/longitude data of the signed matched arc chart. -/
  matchedActive : MatchedArcs.ActiveData k
  /-- Additional ordinary tests on the matched chart. -/
  matchedTests : Set (MvPolynomial MatchedArcs.Coordinate k)
  /-- The order-zero matched chart is an integral domain. -/
  [orderZeroDomain :
    IsDomain (OrderZeroRing matchedActive (cableTests cableOrdinaryTests matchedTests))]
  /-- The exterior Jacobian minor is inverted on the ordinary matched chart, supplying
  all-orders and localized Koszul discreteness as well as `IsDomain Af`. -/
  exteriorMinor_mem :
    exteriorMinorTest matchedActive ∈ ordinary (cableTests cableOrdinaryTests matchedTests)
  /-- Ordinary cleaved model `N ≃ P ⊗_{E_m} (Q_H ⊗_k R_cab)` (X l.6401). -/
  ordinaryCleaved : PageCalculation.CleavedPolygonModel S.N Rcab ()
  /-- Source category of joint match jets for the ordinary cleaved bar. -/
  ordinaryJetAlg : DGCat k
  /-- Strict, essentially-surjective-on-objects inclusion of joint match jets into `matchAlg`. -/
  ordinaryJetFunctor : DGCat.DGFunctor ordinaryJetAlg ordinaryCleaved.matchAlg
  ordinaryJet_surj : Function.Surjective ordinaryJetFunctor.obj
  ordinaryJet_strict : ordinaryJetFunctor.IsStrict
  ordinaryHandle_bound : ∀ e, (ordinaryCleaved.handle.left e).HasRelativeBound 0
  ordinaryPolygon_bound :
    ∀ r, (ordinaryJetFunctor.restrictLeft (ordinaryCleaved.polygon.left r)).HasRelativeBound 0
  /-- Finally localized vacuum algebra `R_f`. -/
  Rf : DGCat k
  /-- Final localization functor carrying marked slot actions from `S.R` into `R_f`. -/
  vacuumToFinal : DGCat.DGFunctor S.R Rf
  /-- Base object of `R_f`. -/
  ptf : Rf.Obj
  /-- First-jet localization `N_f` of the polygon vacuum module. -/
  Nf : Rf.RightModule
  /-- Fractions `K_f` on the complementary cap module `K`. -/
  Kf : Rf.LeftModule
  /-- Empty filling class `k_O` in `K_f`. -/
  kOf : (Kf.obj ptf).V
  kOf_closed : (Kf.obj ptf).d kOf = 0
  kOf_deg : kOf ∈ (Kf.obj ptf).deg 0 0
  /-- Final localization chain map `W^clv → W^fin`. -/
  fin : GComplex.Hom S.Wclv (DGCat.barTensor Nf Kf)
  /-- Final localized cleaved model `N_f ≃ P_f ⊗_{E_{m,f}} (Q_{H,f} ⊗_k R_cab)` (X l.6401). -/
  finalCleaved : PageCalculation.CleavedPolygonModel Nf Rcab ()
  /-- Source category of localized joint match jets for the final cleaved bar. -/
  finalJetAlg : DGCat k
  /-- Strict, surjective-on-objects inclusion of localized joint match jets. -/
  finalJetFunctor : DGCat.DGFunctor finalJetAlg finalCleaved.matchAlg
  finalJet_surj : Function.Surjective finalJetFunctor.obj
  finalJet_strict : finalJetFunctor.IsStrict
  finalHandle_bound : ∀ e, (finalCleaved.handle.left e).HasRelativeBound 0
  finalPolygon_bound :
    ∀ c, (finalJetFunctor.restrictLeft (finalCleaved.polygon.left c)).HasRelativeBound 0
  /-- Stage-0 scalar map `V_{0,f} = A_f ⊗_{J_c} R_c → cleavedRelativeSkeleton 0` (X l.6441–6444). -/
  v0 : GComplex.Hom
    (DGCat.barTensor (cableScalarModule matchedActive cableOrdinaryTests matchedTests true) Rcab)
    (cleavedRelativeSkeleton finalJetFunctor finalCleaved.polygon finalCleaved.handle Rcab ptf () 0)
  /-- Cofiber connectivity of `v0` (from polygon-unit cofiber ≥ 1 and positive handle pieces ≥ 1),
  discharging `PolygonData.v0_lowest` (X l.6439–6444). -/
  v0_cone_cohGE : (GComplex.cone v0).CohGE 0

attribute [instance] CleavedPolygonPackage.shRing CleavedPolygonPackage.shAlg
  CleavedPolygonPackage.slotJetRing CleavedPolygonPackage.slotJetAlg
  CleavedPolygonPackage.seamClassicalRing CleavedPolygonPackage.seamClassicalAlg
  CleavedPolygonPackage.orderZeroDomain

namespace CleavedPolygonPackage

variable {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} (P : CleavedPolygonPackage S)

/-- The localized all-orders bigraded Koszul complex for `P`'s matched chart. -/
abbrev localizedKoszul : GComplex k :=
  cableLocalizedKoszul P.matchedActive P.cableOrdinaryTests P.matchedTests

/-- The ordinary all-orders bigraded Koszul complex for `P`'s matched chart. -/
abbrev ordinaryKoszul : GComplex k :=
  cableAllOrdersKoszul P.matchedActive P.cableOrdinaryTests P.matchedTests

/-- All-orders bigraded Koszul discreteness (`H^m_δ = 0` for `m ≠ 0`) on `P`'s ordinary chart. -/
theorem ordinaryKoszul_Hδ_eq_bot {m : ℤ} (hm : m ≠ 0) : P.ordinaryKoszul.Hδ m = ⊥ :=
  cableAllOrdersKoszul_Hδ_eq_bot P.matchedActive P.cableOrdinaryTests P.matchedTests
    P.exteriorMinor_mem hm

/-- Localized all-orders bigraded Koszul discreteness (`H^m_δ = 0` for `m ≠ 0`) on `P`'s final
chart (X l.6157–6163, 6421–6445). -/
theorem localizedKoszul_Hδ_eq_bot {m : ℤ} (hm : m ≠ 0) : P.localizedKoszul.Hδ m = ⊥ :=
  cableLocalizedKoszul_Hδ_eq_bot P.matchedActive P.cableOrdinaryTests P.matchedTests
    P.exteriorMinor_mem hm

/-- `H^{<0}_δ = 0` for `P.localizedKoszul`. -/
theorem localizedKoszul_cohGE : P.localizedKoszul.CohGE 0 :=
  cableLocalizedKoszul_cohGE P.matchedActive P.cableOrdinaryTests P.matchedTests
    P.exteriorMinor_mem

/-- Cohomology equivalence `H (P.localizedKoszul) ≃ₗ[k] A_f`. -/
def localizedKoszulEquiv :
    P.localizedKoszul.H ≃ₗ[k]
      Ring P.matchedActive (cableTests P.cableOrdinaryTests P.matchedTests) true :=
  cableLocalizedKoszulCohomologyEquiv P.matchedActive P.cableOrdinaryTests P.matchedTests
    P.exteriorMinor_mem

/-- Assemble `PolygonData S` from `CleavedPolygonPackage S`, automatically discharging
`afDomain`, `thm_10_6_N`, `word`, `word_cohGE`, `skel`, `skel_zero`, `skel_layer`, and
`v0_lowest` (X l.6076–6449). -/
def toPolygonData : PolygonData S where
  annular := P.annular
  annularTie := P.annularTie
  SH := P.SH
  handleAlg := P.handleAlg
  classicalToHandle := P.classicalToHandle
  handlePositive := P.handlePositive
  slotJet := P.slotJet
  jetToSlot := P.jetToSlot
  thm_8_5_1 := P.thm_8_5_1
  seamClassical := P.seamClassical
  classicalToSeam := P.classicalToSeam
  thm_8_5_2 := P.thm_8_5_2
  cuffAlgebra := P.cuffAlgebra
  cuffPlacement := P.cuffPlacement
  slotToCuffs := P.slotToCuffs
  cuff_on_vacuum := P.cuff_on_vacuum
  slotFirstJet := P.slotFirstJet
  slotVacuum := P.slotVacuum
  slot_vacuum := P.slot_vacuum
  slotHolonomy := P.slotHolonomy
  slot_first_coefficient := P.slot_first_coefficient
  cuffFirstJet := P.cuffFirstJet
  cuff_first_jet := P.cuff_first_jet
  boundary := P.boundary
  boundaryFirstJet := P.boundaryFirstJet
  cableOrdinaryTests := P.cableOrdinaryTests
  Rcab := P.Rcab
  cabUnit := P.cabUnit
  cabUnit_closed := P.cabUnit_closed
  cabUnit_deg := P.cabUnit_deg
  cableCounit := P.cableCounit
  matchedActive := P.matchedActive
  matchedTests := P.matchedTests
  afDomain := cableRing_true_isDomain P.matchedActive P.cableOrdinaryTests P.matchedTests
    P.exteriorMinor_mem
  Rf := P.Rf
  vacuumToFinal := P.vacuumToFinal
  ptf := P.ptf
  Nf := P.Nf
  Kf := P.Kf
  kOf := P.kOf
  kOf_closed := P.kOf_closed
  kOf_deg := P.kOf_deg
  fin := P.fin
  thm_10_6_N := cleavedModel_cohGE_of_counit P.cabUnit_closed P.cabUnit_deg P.cableCounit
    P.ordinaryCleaved P.ordinaryJetFunctor P.ordinaryJet_surj P.ordinaryJet_strict
    P.ordinaryHandle_bound P.ordinaryPolygon_bound
  word c s := P.finalJetFunctor.relativeTestedInduction
    ((innerCable P.finalCleaved.handle P.Rcab).right ()) (P.finalCleaved.polygon.left c) s
  word_cohGE c s := cleavedRelativeWord_cohGE P.cabUnit_closed P.cabUnit_deg P.cableCounit
    P.finalCleaved P.finalJetFunctor P.finalJet_strict P.finalHandle_bound P.finalPolygon_bound c s
  skel c := cleavedRelativeFiltration P.finalCleaved P.finalJetFunctor P.finalJet_surj c
  skel_zero c := cleavedRelativeFiltration_zero P.finalCleaved P.finalJetFunctor P.finalJet_surj c
  skel_layer c s := cleavedRelativeFiltration_layer P.finalCleaved P.finalJetFunctor
    P.finalJet_surj c s
  v0 := P.v0
  v0_lowest := v0_lowest_of_cone_cohGE P.v0 P.v0_cone_cohGE

/-- **Corollary 8.4** directly from `CleavedPolygonPackage` (X l.5391–5393). -/
theorem cor_8_4 : P.classicalToHandle.IsStrict := P.toPolygonData.cor_8_4

/-- **Proposition 9.3** directly from `CleavedPolygonPackage` (X l.6003–6010). -/
theorem prop_9_3 :
    P.Rcab.HasRelativeBound 0 ∧
      (DGCat.LeftModule.cone P.toPolygonData.cabUnitMap).HasRelativeBound 0 :=
  P.toPolygonData.prop_9_3

/-- **Theorem 10.6** (`CohGE 0` for `N`) directly from `CleavedPolygonPackage`. -/
theorem thm_10_6_N (P : CleavedPolygonPackage S) : S.N.CohGE 0 := P.toPolygonData.thm_10_6_N

/-- **Theorem 10.6** (`CohGE 0` for `N_f`) directly from `CleavedPolygonPackage`. -/
theorem thm_10_6_Nf : P.Nf.CohGE 0 := P.toPolygonData.thm_10_6_Nf

/-- **Theorem 10.6** scalar injection `A_f ↪ H_δ^0 N_f` from `CleavedPolygonPackage`
(X l.6381–6383, 6445–6451). -/
theorem thm_10_6_injective : Function.Injective P.toPolygonData.scal :=
  P.toPolygonData.thm_10_6_injective

/-- The direct map from localized all-orders Koszul cohomology into `H (N_f.obj ptf)` at
cleaved bar length zero (X l.6445–6451). -/
def koszulScal : P.localizedKoszul.H →ₗ[k] (P.Nf.obj P.ptf).H :=
  ((P.toPolygonData.skel P.ptf).incl 0).mapH ∘ₗ P.v0.mapH ∘ₗ
    koszulCableScal P.matchedActive P.cableOrdinaryTests P.matchedTests P.exteriorMinor_mem
      P.Rcab P.cabUnit P.cabUnit_closed P.cabUnit_deg

/-- `koszulScal` agrees with `PolygonData.scal` composed with `localizedKoszulEquiv`. -/
theorem koszulScal_eq_scal (ξ : P.localizedKoszul.H) :
    P.koszulScal ξ = P.toPolygonData.scal (P.localizedKoszulEquiv ξ) := by
  change ((P.toPolygonData.skel P.ptf).incl 0).mapH
      (P.v0.mapH (koszulCableScal P.matchedActive P.cableOrdinaryTests P.matchedTests
        P.exteriorMinor_mem P.Rcab P.cabUnit P.cabUnit_closed P.cabUnit_deg ξ)) =
    ((P.toPolygonData.skel P.ptf).incl 0).mapH
      (P.v0.mapH (P.toPolygonData.cableScal (P.localizedKoszulEquiv ξ)))
  rw [koszulCableScal_eq_pair]
  rfl

/-- Every class in the image of `koszulScal` lies in diagonal degree `δ = 0`. -/
theorem koszulScal_degree (ξ : P.localizedKoszul.H) :
    P.koszulScal ξ ∈ (P.Nf.obj P.ptf).Hδ 0 := by
  rw [P.koszulScal_eq_scal]
  exact P.toPolygonData.thm_10_6_degree (P.localizedKoszulEquiv ξ)

/-- **Theorem 10.6 on the localized all-orders Koszul model**: `H (localizedAllOrdersKoszul) ↪
H_δ^0 (N_f)` is injective (X l.6157–6163, 6381–6383, 6445–6451). -/
theorem koszulScal_injective : Function.Injective P.koszulScal := by
  intro ξ₁ ξ₂ h
  rw [P.koszulScal_eq_scal, P.koszulScal_eq_scal] at h
  exact P.localizedKoszulEquiv.injective (P.thm_10_6_injective h)

/-- Extend `CleavedPolygonPackage` with sector splitting and normalized seam-volume data to
produce `PolygonSectorData S` (X l.8039–8094). -/
def toPolygonSectorData
    (sectors : DGCat.SectorSplitting P.Rf P.Nf P.Kf)
    (volume : ∀ a, (P.Rf.Hom a a).V)
    (volume_closed : ∀ a, (P.Rf.Hom a a).d (volume a) = 0)
    (volume_degree : ∀ a, volume a ∈ (P.Rf.Hom a a).deg 0 0)
    (volume_proj : ∀ χ a, let D := sectors.alg χ
      let b := (sectors.proj χ).obj a
      ∃ w, (D.Hom b b).d w = ((sectors.proj χ).map a a).f (volume a) -
        (if χ then (1 : k) else -1) • D.id b) :
    PolygonSectorData S where
  toPolygonData := P.toPolygonData
  sectors := sectors
  volume := volume
  volume_closed := volume_closed
  volume_degree := volume_degree
  volume_proj := volume_proj

/-- Extend `CleavedPolygonPackage` with sector and cap-insertion normalizations to produce
`PolygonModule S` (X l.6498–6523, 8169–8173). -/
def toPolygonModule
    (sectors : DGCat.SectorSplitting P.Rf P.Nf P.Kf)
    (volume : ∀ a, (P.Rf.Hom a a).V)
    (volume_closed : ∀ a, (P.Rf.Hom a a).d (volume a) = 0)
    (volume_degree : ∀ a, volume a ∈ (P.Rf.Hom a a).deg 0 0)
    (volume_proj : ∀ χ a, let D := sectors.alg χ
      let b := (sectors.proj χ).obj a
      ∃ w, (D.Hom b b).d w = ((sectors.proj χ).map a a).f (volume a) -
        (if χ then (1 : k) else -1) • D.id b)
    (thm_10_6_positive : ∀ a, ((sectors.toRight false).app P.ptf).mapH (P.toPolygonData.scal a) = 0)
    (locN : GComplex.Hom (S.N.obj S.pt) (P.Nf.obj P.ptf))
    (fin_pair : ∀ (n : (S.N.obj S.pt).V) (hn : (S.N.obj S.pt).d n = 0),
      P.fin.mapH (DGCat.barClass S.N S.Kmod S.pt n S.kO hn S.kO_closed S.kO_deg) =
        (DGCat.barPairWith P.Nf P.Kf P.ptf P.kOf P.kOf_closed P.kOf_deg).mapH
          (locN.mapH ((S.N.obj S.pt).cls n hn)))
    (polygonPair : (P.Nf.obj P.ptf).H →ₗ[k] (P.Nf.obj P.ptf).H)
    (loc_cap_pair : (locN.mapH ∘ₗ S.capToN.mapH) ∘ₗ S.polygonCap.pair.mapH =
      polygonPair ∘ₗ (locN.mapH ∘ₗ S.capToN.mapH))
    (scalar_empty : locN.mapH (S.capToN.mapH (S.polygonCap.cls 0)) = P.toPolygonData.scal 1)
    (scalar_pair : ∀ a : P.toPolygonData.Af,
      polygonPair (P.toPolygonData.scal a) =
        P.toPolygonData.scal (P.toPolygonData.t 0 * a)) :
    PolygonModule S where
  toPolygonData := P.toPolygonData
  sectors := sectors
  volume := volume
  volume_closed := volume_closed
  volume_degree := volume_degree
  volume_proj := volume_proj
  thm_10_6_positive := thm_10_6_positive
  locN := locN
  fin_pair := fin_pair
  polygonPair := polygonPair
  loc_cap_pair := loc_cap_pair
  scalar_empty := scalar_empty
  scalar_pair := scalar_pair

end CleavedPolygonPackage

end ExoticS4
