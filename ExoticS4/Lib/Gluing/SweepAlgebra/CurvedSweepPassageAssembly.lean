module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Crossing
public import ExoticS4.Lib.Gluing.SweepAlgebra.GradedPassage
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelHom
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelExchangeWord
public import ExoticS4.Lib.Gluing.SweepAlgebra.CoalescedBead
public import ExoticS4.Lib.Gluing.SweepAlgebra.PlacedBend
public import ExoticS4.Lib.Gluing.SweepAlgebra.PrimaryJets

/-!
# Curved sweep passage assembly, parallel conjugation, placed bends, and primary jet towers

Unifies the seven remaining pure-library modules of `ExoticS4/Lib/Gluing/SweepAlgebra/`
covering Paper F §§3–4 (l.1628–1780, 2122–2158, 2515–2685; C4/C8 `SweepTheory`):

1. **Curved passage dg category and two-color crossing equivalence (`CurvedPassageSystem`):**
   Unifies `Crossing` (`positive`, `negative`, `passage_inverse`, `passage_intertwines`,
   `cleared_at_zero`, `inverse_at_zero`) with `GradedPassage` (`Twist`, `curvature`,
   `differential_sq`, `homComplex`, `exchange_d`, `category`). Upgrades invertible passages to
   `LinearEquiv`s intertwining both signs and their Hom commutators, establishes cleared/regular
   factorizations before inverting the weight difference `z` (specializing at `z = 0` to
   complementary smoothing idempotents), and constructs `CurvedPassageSystem` with two-sided
   chart-change chain maps (`GComplex.Hom`), cohomology isomorphisms, and central-potential
   instantiation.
2. **Parallel mixed-color Hom conjugation and slide round-trip algebra (`ParallelSlideAlgebra`):**
   Unifies `ParallelHom` (`parallelPassageIso`, `parallel_curvature_commutes`,
   `exchangeParallelHom_d`, `exchangeParallelHom_twice`, `parallel_conjugate_d`) with
   `ParallelExchangeWord` (`reversePerturbation`, `parallelExchangeLetter`,
   `parallelReturnLetter`, `parallel_slide_roundTrip`). Constructs the full sign-generalized
   conjugation `LinearEquiv` on `(parallelFamily ⟶ parallelFamily)` for all four `(source, target)`
   sign pairs, proves its multiplicativity, identity preservation, and graded Leibniz rule for
   `parallelHomD`, and proves `n`-fold iterated slide round-trip shift formulas and `DGFunctor`
   transport for graded exchange words.
3. **Coalesced-bead perfect-hull generation and placed bend phase conservation
   (`PlacedCoalescedBendSystem`):**
   Pairs `CoalescedBead` (`coalescedDot_comp`, `wire_of_coalesced_beads`) with `PlacedBend`
   (`placedRead`, `placed_bend_mates`) and `SignedBend` (`sew_negativeTranspose`,
   `sew_disjointMorse`). Proves naturality and multi-step vanishing of `coalescedDot`,
   shift-tower and isomorphism transfer for thick triangulated hull generation, simultaneous
   common-mesh conservation of signed bend readings and dual cup/cap mates, two-step chart
   composition in `𝓝[>] 0`, and planar sewing compatibility.
4. **Arbitrary-order simultaneous primary collision jet tower (`PrimaryJetTower`):**
   Packages `PrimaryJets` (`layer_shortExact`, `finite_jet_isIso`, `recover_restrict`,
   `total_jet_isIso`) into a functorial inverse system of finite-order collision-jet
   equivalences. Proves functoriality and surjectivity of `restrictJet`, establishes
   invertibility on simultaneous rectangular (`rectRegion`), two-group (`twoGroupRegion`),
   union, and intersection jet regions, constructs coherent distinguished-triangle isomorphisms
   across every monomial peel, and packages `PrimaryJetTower` together with the exhaustive
   canonical `totalOrderTower` (where every finite lower set embeds into some total-order jet).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SweepAlgebra.CurvedSweepPassageAssembly

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DGCat GComplex TensorProduct Filter Set MvPolynomial TauCeti.Contour
open ExoticS4.SweepAlgebra.Crossing
open ExoticS4.SweepAlgebra.GradedPassage
open ExoticS4.SweepAlgebra.PrimaryJets
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.FoamCat
open ExoticS4.Gl2.Tangle.MovieMove.Grid
open ExoticS4.SweepExchange
open scoped Topology

/-! ## Section 1: Curved passage dg category and two-color crossing equivalence -/

section TwoColorCrossing

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Two-color curved crossing data on `A × B`: scalar `q` (product `a z` of normalization unit
and weight difference) together with the two saddle maps `s : A →ₗ[R] B` and `t : B →ₗ[R] A`
(F l.1641–1661). -/
structure CrossingData (R A B : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] where
  /-- Product `a z` of normalization unit and color-weight difference. -/
  q : R
  /-- Forward saddle from the `A` smoothing to the `B` smoothing. -/
  s : A →ₗ[R] B
  /-- Reverse saddle from the `B` smoothing to the `A` smoothing. -/
  t : B →ₗ[R] A

namespace CrossingData

/-- The crossing differential for sign `false` (positive) or `true` (negative). -/
def diff (D : CrossingData R A B) (neg : Bool) : Module.End R (A × B) :=
  if neg then negative D.q D.s D.t else positive D.q D.s D.t

/-- The common block curvature `(q • (t ∘ s)) × (q • (s ∘ t))` of both crossing signs. -/
def blockCurvature (D : CrossingData R A B) : Module.End R (A × B) :=
  (D.q • D.t.comp D.s).prodMap (D.q • D.s.comp D.t)

/-- Both crossing differentials square to `D.blockCurvature` (F l.1641–1661). -/
theorem diff_sq (D : CrossingData R A B) (neg : Bool) :
    (D.diff neg).comp (D.diff neg) = D.blockCurvature := by
  cases neg
  · exact positive_sq D.q D.s D.t
  · exact negative_sq D.q D.s D.t

/-- When both saddle composites act by the same geometric potential scalar `w`, the block
curvature is the central scalar `(q * w) • id` (F l.1652–1661). -/
theorem blockCurvature_of_potential (D : CrossingData R A B) (w : R)
    (hts : D.t.comp D.s = w • LinearMap.id) (hst : D.s.comp D.t = w • LinearMap.id) :
    D.blockCurvature = (D.q * w) • LinearMap.id := by
  ext x <;> simp [blockCurvature, hts, hst, smul_smul]

/-- Signed graded Hom commutator between two crossing signs on `Module.End R (A × B)`. -/
def homDiff (D : CrossingData R A B) (source target : Bool) (ε : R) :
    Module.End R (A × B) →ₗ[R] Module.End R (A × B) where
  toFun f := (D.diff target).comp f - ε • (f.comp (D.diff source))
  map_add' f g := by
    ext x <;> simp [LinearMap.comp_add, LinearMap.add_comp, smul_add] <;> abel
  map_smul' r f := by
    ext x <;> simp [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub, smul_comm r ε]

/-- Squaring `homDiff` with alternating sign `-ε` yields the curvature commutator
`blockCurvature ∘ f - f ∘ blockCurvature` whenever `ε * ε = 1`. -/
theorem homDiff_sq (D : CrossingData R A B) (source target : Bool) (ε : R) (hε : ε * ε = 1)
    (f : Module.End R (A × B)) :
    D.homDiff source target (-ε) (D.homDiff source target ε f) =
      D.blockCurvature.comp f - f.comp D.blockCurvature := by
  have h1 : (D.diff target).comp (D.diff target) = D.blockCurvature := D.diff_sq target
  have h2 : (D.diff source).comp (D.diff source) = D.blockCurvature := D.diff_sq source
  refine LinearMap.ext fun x => ?_
  have hx1 : D.diff target (D.diff target (f x)) = D.blockCurvature (f x) :=
    LinearMap.congr_fun h1 (f x)
  have hx2 : D.diff source (D.diff source x) = D.blockCurvature x :=
    LinearMap.congr_fun h2 x
  simp only [homDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_smul, hx1, hx2]
  rw [neg_smul, smul_sub, sub_neg_eq_add, smul_smul, mul_neg, hε, neg_smul, one_smul]
  abel

/-- Under equal scalar port potentials `t ∘ s = w • id` and `s ∘ t = w • id`, the Hom
commutator squares to zero on every endomorphism of `A × B` (F l.1628–1661). -/
theorem homDiff_sq_of_potential (D : CrossingData R A B) (source target : Bool) (w ε : R)
    (hε : ε * ε = 1) (hts : D.t.comp D.s = w • LinearMap.id)
    (hst : D.s.comp D.t = w • LinearMap.id) (f : Module.End R (A × B)) :
    D.homDiff source target (-ε) (D.homDiff source target ε f) = 0 := by
  rw [D.homDiff_sq source target ε hε f, D.blockCurvature_of_potential w hts hst]
  exact LinearMap.ext fun x => by simp [map_smul]

end CrossingData

/-- The invertible passage isomorphism `diag(q⁻¹, 1)` on `A × B` when `q` is a unit
(F l.1741–1745). -/
def crossingPassageEquiv (q : Rˣ) : (A × B) ≃ₗ[R] (A × B) where
  toLinearMap := passage (A := A) (B := B) (↑q⁻¹ : R)
  invFun := passage (A := A) (B := B) (q : R)
  left_inv x := by
    have h := LinearMap.congr_fun
      (passage_inverse (A := A) (B := B) (q : R) (↑q⁻¹ : R) (Units.mul_inv q)) x
    simpa [LinearMap.comp_apply] using h
  right_inv x := by
    have h := LinearMap.congr_fun
      (passage_inverse (A := A) (B := B) (↑q⁻¹ : R) (q : R) (Units.inv_mul q)) x
    simpa [LinearMap.comp_apply] using h

/-- The forward passage intertwines `positive` with `negative` for unit `q`. -/
theorem crossingPassageEquiv_intertwines (q : Rˣ) (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (crossingPassageEquiv (A := A) (B := B) q).toLinearMap.comp (positive (q : R) s t) =
      (negative (q : R) s t).comp (crossingPassageEquiv q).toLinearMap :=
  passage_intertwines (q : R) (↑q⁻¹ : R) (Units.inv_mul q) s t

/-- The inverse passage `diag(q, 1)` intertwines `negative` back to `positive` for unit `q`. -/
theorem crossingPassageEquiv_symm_intertwines (q : Rˣ) (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (crossingPassageEquiv (A := A) (B := B) q).symm.toLinearMap.comp
        (negative (q : R) s t) =
      (positive (q : R) s t).comp (crossingPassageEquiv q).symm.toLinearMap :=
  LinearMap.ext fun x => Prod.ext (by simp [crossingPassageEquiv, passage, positive, negative])
    (by simp [crossingPassageEquiv, passage, positive, negative])

/-- Regular reverse passage `diag(a z, 1)` pairing with the cleared passage `cleared aInv z`
before inverting `z` (F l.1741–1745). -/
def regularReversePassage (a z : R) : Module.End R (A × B) :=
  cleared (A := A) (B := B) (a * z) 1

/-- Before inverting `z`, the cleared passage `cleared aInv z` intertwines `positive (a * z)`
with `negative (a * z)` whenever `aInv * a = 1`. -/
theorem cleared_intertwines (a aInv z : R) (ha : aInv * a = 1)
    (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (cleared aInv z).comp (positive (a * z) s t) =
      (negative (a * z) s t).comp (cleared aInv z) := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · change aInv • (a * z) • t x.2 = t (z • x.2)
    rw [map_smul, smul_smul]
    congr 1
    calc aInv * (a * z) = (aInv * a) * z := by ring
      _ = z := by rw [ha, one_mul]
  · change z • s x.1 = (a * z) • s (aInv • x.1)
    rw [map_smul, smul_smul]
    congr 1
    calc z = (aInv * a) * z := by rw [ha, one_mul]
      _ = (a * z) * aInv := by ring

/-- Before inverting `z`, the regular reverse passage intertwines `negative (a * z)` with
`positive (a * z)`. -/
theorem regularReversePassage_intertwines (a z : R) (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (regularReversePassage a z).comp (negative (a * z) s t) =
      (positive (a * z) s t).comp (regularReversePassage a z) :=
  LinearMap.ext fun x => Prod.ext
    (by simp [regularReversePassage, cleared, positive, negative])
    (by simp [regularReversePassage, cleared, positive, negative])

/-- Both round trips of the cleared and regular passages equal `z • id` on `A × B`. -/
theorem cleared_regular_roundTrip (a aInv z : R) (ha : aInv * a = 1) :
    (cleared (A := A) (B := B) aInv z).comp (regularReversePassage a z) = z • LinearMap.id ∧
    (regularReversePassage (A := A) (B := B) a z).comp (cleared aInv z) = z • LinearMap.id := by
  constructor
  · refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, regularReversePassage, cleared, LinearMap.prodMap_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      congr 1
      calc aInv * (a * z) = (aInv * a) * z := by ring
        _ = z := by rw [ha, one_mul]
    · simp [regularReversePassage, cleared]
  · refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp only [LinearMap.comp_apply, regularReversePassage, cleared, LinearMap.prodMap_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      congr 1
      calc (a * z) * aInv = (aInv * a) * z := by ring
        _ = z := by rw [ha, one_mul]
    · simp [regularReversePassage, cleared]

/-- At coincidence `z = 0`, the cleared passage and regular reverse passage are complementary
smoothing projectors on `A × B` (F l.1743–1745). -/
theorem coincidence_complementary_projectors (a aInv : R) (ha : a * aInv = 1) :
    (cleared (A := A) (B := B) aInv 0).comp (regularReversePassage a 0) = 0 ∧
    (regularReversePassage (A := A) (B := B) a 0).comp (cleared aInv 0) = 0 ∧
    a • (cleared (A := A) (B := B) aInv 0) + regularReversePassage a 0 = LinearMap.id := by
  have h0 : regularReversePassage (A := A) (B := B) a 0 =
      (LinearMap.inr R A B).comp (LinearMap.snd R A B) := by
    simpa [regularReversePassage] using inverse_at_zero (R := R) (A := A) (B := B)
  have h1 : cleared (A := A) (B := B) aInv 0 =
      (aInv • LinearMap.inl R A B).comp (LinearMap.fst R A B) :=
    cleared_at_zero (A := A) (B := B) aInv
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h0]; ext x <;> simp
  · rw [h1, h0]; ext x <;> simp
  · rw [h1, h0]; ext x <;> simp [smul_smul, ha]

end TwoColorCrossing

section CurvedPassageDGCategory

variable {k : Type} [CommRing k]

/-- A curved passage system on a bigraded dg category `C`: a family of degree-`(1, 0)` twists
whose Maurer–Cartan curvatures act identically at both ends of every Hom complex
(F l.1628–1634, 2564–2576). -/
structure CurvedPassageSystem (C : DGCat k) where
  /-- Degree-`(1, 0)` perturbation on each object. -/
  twist : ∀ a : C.Obj, Twist a
  /-- Equal port-potential condition: left and right curvature actions agree on every morphism. -/
  sameCurvature : ∀ a b (f : (C.Hom a b).V),
    C.compL a b b (curvature (twist b)) f = C.compL a a b f (curvature (twist a))

namespace CurvedPassageSystem

variable {C : DGCat k} (sys : CurvedPassageSystem C)

/-- The perturbed bigraded dg category associated to `sys` (F l.1628–1634). -/
def toDGCat : DGCat k :=
  GradedPassage.category sys.twist sys.sameCurvature

/-- The perturbed bigraded Hom complex between two objects in `sys`. -/
def homComplex (a b : C.Obj) : GComplex k :=
  GradedPassage.homComplex (sys.twist a) (sys.twist b) (sys.sameCurvature a b)

/-- The perturbed Hom differential squares to zero on every coupon. -/
theorem differential_sq_zero (a b : C.Obj) (f : (C.Hom a b).V) :
    differential (sys.twist a) (sys.twist b) (differential (sys.twist a) (sys.twist b) f) = 0 := by
  rw [differential_sq, sys.sameCurvature a b f, sub_self]

/-- Construct a `CurvedPassageSystem` from twists whose curvatures are all a common central
scalar multiple `w • C.id a` (the geometric potential case of F l.1628–1661). -/
def ofCentralCurvature (T : ∀ a : C.Obj, Twist a) (w : k)
    (hcentral : ∀ a, curvature (T a) = w • C.id a) : CurvedPassageSystem C where
  twist := T
  sameCurvature a b f := by
    rw [hcentral b, hcentral a, map_smul, LinearMap.smul_apply, map_smul,
      C.id_compL, C.compL_id]

/-- A closed degree-`(0, 0)` chart change between two twisted objects in `sys`
(F l.1734–1745, 2574–2576). -/
structure ChartChange (a b : C.Obj) where
  /-- Underlying morphism in `C.Hom a b`. -/
  val : (C.Hom a b).V
  /-- Bidegree `(0, 0)` (in particular even parity). -/
  deg : val ∈ (C.Hom a b).deg 0 0
  /-- Closedness for the perturbed differential from `a` to `b`. -/
  closed : differential (sys.twist a) (sys.twist b) val = 0

/-- Every chart change has even parity (`sgn val = val`). -/
theorem ChartChange.sgn_eq {a b : C.Obj} (u : sys.ChartChange a b) :
    (C.Hom a b).sgn u.val = u.val := by
  simpa using (C.Hom a b).sgn_deg 0 0 u.val u.deg

/-- Identity chart change on an object. -/
def ChartChange.id (a : C.Obj) : sys.ChartChange a a where
  val := C.id a
  deg := C.id_deg a
  closed := by
    simp [differential, C.id_closed, C.sgn_id, C.compL_id, C.id_compL]

/-- Composition of chart changes is again a closed degree-`(0, 0)` chart change. -/
def ChartChange.comp {a b c : C.Obj} (v : sys.ChartChange b c) (u : sys.ChartChange a b) :
    sys.ChartChange a c where
  val := C.compL a b c v.val u.val
  deg := C.compL_mem a b c v.deg u.deg (by omega) (by omega)
  closed := by
    rw [differential_comp (sys.twist a) (sys.twist b) (sys.twist c), v.closed, u.closed]
    simp

/-- Two-sided chart change `f ↦ v ∘ f ∘ u` as a genuine chain map `GComplex.Hom` between
perturbed Hom complexes (F l.1734–1745, 2574–2576). -/
def chartChangeHom {a a' b b' : C.Obj}
    (u : sys.ChartChange a' a) (v : sys.ChartChange b b') :
    GComplex.Hom (sys.homComplex a b) (sys.homComplex a' b') where
  f := (C.compL a' b b' v.val).comp ((C.compL a' a b).flip u.val)
  comm := by
    ext f
    exact (exchange_d (sys.twist a) (sys.twist b) (sys.twist a') (sys.twist b')
      u.val v.val u.closed v.closed v.sgn_eq f).symm
  deg_le h q f hf :=
    C.compL_mem a' b b' v.deg
      (C.compL_mem a' a b (h := h) (q := q) hf u.deg (by omega) (by omega))
      (by omega) (by omega)

/-- Composition law for two-sided chart-change chain maps. -/
theorem chartChangeHom_comp {a a' a'' b b' b'' : C.Obj}
    (u₁ : sys.ChartChange a' a) (u₂ : sys.ChartChange a'' a')
    (v₁ : sys.ChartChange b b') (v₂ : sys.ChartChange b' b'') (f : (C.Hom a b).V) :
    (sys.chartChangeHom u₂ v₂).f ((sys.chartChangeHom u₁ v₁).f f) =
      (sys.chartChangeHom (ChartChange.comp sys u₁ u₂) (ChartChange.comp sys v₂ v₁)).f f := by
  change C.compL a'' b' b'' v₂.val
      (C.compL a'' a' b' (C.compL a' b b' v₁.val (C.compL a' a b f u₁.val)) u₂.val) =
    C.compL a'' b b'' (C.compL b b' b'' v₂.val v₁.val)
      (C.compL a'' a b f (C.compL a'' a' a u₁.val u₂.val))
  simp only [C.compL_assoc]

/-- Identity law for two-sided chart-change chain maps. -/
theorem chartChangeHom_id (a b : C.Obj) (f : (C.Hom a b).V) :
    (sys.chartChangeHom (ChartChange.id sys a) (ChartChange.id sys b)).f f = f := by
  change C.compL a b b (C.id b) (C.compL a a b f (C.id a)) = f
  rw [C.compL_id, C.id_compL]

/-- A cleared two-color passage pair between objects `a` and `b` in `sys`: two closed
degree-`(0, 0)` chart changes whose round trips equal `z • id` (F l.1741–1745). -/
structure ClearedPassagePair (a b : C.Obj) (z : k) where
  /-- Forward cleared passage `a → b`. -/
  fwd : sys.ChartChange a b
  /-- Return regular passage `b → a`. -/
  bwd : sys.ChartChange b a
  /-- Return-after-forward round trip equals `z • id a`. -/
  bwd_fwd : C.compL a b a bwd.val fwd.val = z • C.id a
  /-- Forward-after-return round trip equals `z • id b`. -/
  fwd_bwd : C.compL b a b fwd.val bwd.val = z • C.id b

/-- Two-sided passage round trip on Hom complexes multiplies every coupon by `z * z`, one
clearing factor per bank (F l.1741–1745). -/
theorem ClearedPassagePair.hom_roundTrip {a b : C.Obj} {z : k}
    (P : sys.ClearedPassagePair a b z) (f : (C.Hom a a).V) :
    (sys.chartChangeHom P.fwd P.bwd).f ((sys.chartChangeHom P.bwd P.fwd).f f) =
      (z * z) • f := by
  rw [sys.chartChangeHom_comp]
  change C.compL a a a (C.compL a b a P.bwd.val P.fwd.val)
      (C.compL a a a f (C.compL a b a P.bwd.val P.fwd.val)) = (z * z) • f
  rw [P.bwd_fwd, map_smul, LinearMap.smul_apply, map_smul, C.id_compL, C.compL_id, smul_smul]

/-- When `z` is a unit, a `ClearedPassagePair` induces an explicit linear isomorphism on
total cohomology `H` of the perturbed endomorphism complexes (F l.1734–1745). -/
def ClearedPassagePair.cohomologyEquiv {a b : C.Obj} {z : kˣ}
    (P : sys.ClearedPassagePair a b (z : k)) :
    (sys.homComplex a a).H ≃ₗ[k] (sys.homComplex b b).H where
  toLinearMap := (↑z⁻¹ : k) • (sys.chartChangeHom P.bwd P.fwd).mapH
  invFun := (↑z⁻¹ : k) • (sys.chartChangeHom P.fwd P.bwd).mapH
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      rcases y with ⟨f, hf⟩
      have hrt : (sys.chartChangeHom P.fwd P.bwd).f ((sys.chartChangeHom P.bwd P.fwd).f f) =
          ((z : k) * (z : k)) • f := ClearedPassagePair.hom_roundTrip sys P f
      have hmem : (sys.chartChangeHom P.fwd P.bwd).f ((sys.chartChangeHom P.bwd P.fwd).f f) ∈
          (sys.homComplex a a).cocycles := by
        rw [hrt]
        exact Submodule.smul_mem _ _ hf
      change (↑z⁻¹ : k) • (sys.chartChangeHom P.fwd P.bwd).mapH
        ((↑z⁻¹ : k) • (sys.chartChangeHom P.bwd P.fwd).mapH
          (Submodule.Quotient.mk (⟨f, hf⟩ : (sys.homComplex a a).cocycles))) = _
      rw [map_smul, smul_smul]
      change (↑z⁻¹ * ↑z⁻¹ : k) • Submodule.Quotient.mk
        (⟨(sys.chartChangeHom P.fwd P.bwd).f ((sys.chartChangeHom P.bwd P.fwd).f f), hmem⟩ :
          (sys.homComplex a a).cocycles) = _
      rw [← Submodule.Quotient.mk_smul]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change (↑z⁻¹ * ↑z⁻¹ : k) •
        (sys.chartChangeHom P.fwd P.bwd).f ((sys.chartChangeHom P.bwd P.fwd).f f) = f
      rw [hrt, smul_smul]
      have hz : (↑z⁻¹ * ↑z⁻¹ : k) * ((z : k) * (z : k)) = 1 := by
        calc (↑z⁻¹ * ↑z⁻¹ : k) * ((z : k) * (z : k))
            = ((↑z⁻¹ : k) * (z : k)) * ((↑z⁻¹ : k) * (z : k)) := by ring
          _ = 1 * 1 := by rw [Units.inv_mul]
          _ = 1 := mul_one 1
      rw [hz, one_smul]
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      rcases y with ⟨g, hg⟩
      have hrt : (sys.chartChangeHom P.bwd P.fwd).f ((sys.chartChangeHom P.fwd P.bwd).f g) =
          ((z : k) * (z : k)) • g := by
        rw [sys.chartChangeHom_comp]
        change C.compL b b b (C.compL b a b P.fwd.val P.bwd.val)
            (C.compL b b b g (C.compL b a b P.fwd.val P.bwd.val)) = ((z : k) * (z : k)) • g
        rw [P.fwd_bwd, map_smul, LinearMap.smul_apply, map_smul, C.id_compL, C.compL_id, smul_smul]
      have hmem : (sys.chartChangeHom P.bwd P.fwd).f ((sys.chartChangeHom P.fwd P.bwd).f g) ∈
          (sys.homComplex b b).cocycles := by
        rw [hrt]
        exact Submodule.smul_mem _ _ hg
      change (↑z⁻¹ : k) • (sys.chartChangeHom P.bwd P.fwd).mapH
        ((↑z⁻¹ : k) • (sys.chartChangeHom P.fwd P.bwd).mapH
          (Submodule.Quotient.mk (⟨g, hg⟩ : (sys.homComplex b b).cocycles))) = _
      rw [map_smul, smul_smul]
      change (↑z⁻¹ * ↑z⁻¹ : k) • Submodule.Quotient.mk
        (⟨(sys.chartChangeHom P.bwd P.fwd).f ((sys.chartChangeHom P.fwd P.bwd).f g), hmem⟩ :
          (sys.homComplex b b).cocycles) = _
      rw [← Submodule.Quotient.mk_smul]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      change (↑z⁻¹ * ↑z⁻¹ : k) •
        (sys.chartChangeHom P.bwd P.fwd).f ((sys.chartChangeHom P.fwd P.bwd).f g) = g
      rw [hrt, smul_smul]
      have hz : (↑z⁻¹ * ↑z⁻¹ : k) * ((z : k) * (z : k)) = 1 := by
        calc (↑z⁻¹ * ↑z⁻¹ : k) * ((z : k) * (z : k))
            = ((↑z⁻¹ : k) * (z : k)) * ((↑z⁻¹ : k) * (z : k)) := by ring
          _ = 1 * 1 := by rw [Units.inv_mul]
          _ = 1 := mul_one 1
      rw [hz, one_smul]

end CurvedPassageSystem

end CurvedPassageDGCategory

/-! ## Section 2: Parallel mixed-color Hom conjugation and slide round-trip algebra -/

section ParallelConjugationAndSlide

section ParallelHomAlgebra

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R}

local notation "PF" => parallelFamily (P := P) (k := k)

/-- `parallelHomD` as a `k`-linear endomorphism of `PF ⟶ PF`. -/
def parallelHomDLinear (source target : Bool) (z ε : k) : (PF ⟶ PF) →ₗ[k] (PF ⟶ PF) where
  toFun := parallelHomD (P := P) source target z ε
  map_add' f g := by
    simp only [parallelHomD, Preadditive.add_comp, Preadditive.comp_add, smul_add]
    abel
  map_smul' r f := by
    simp only [parallelHomD, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply, smul_sub,
      smul_comm r ε]

/-- Graded Leibniz rule for `parallelHomD` on composable Hom matrices in `FoamCat`
(F l.1628–1634). -/
theorem parallelHomD_leibniz (s₁ s₂ s₃ : Bool) (z ε₁ ε₂ : k) (f g : PF ⟶ PF) :
    parallelHomD (P := P) s₁ s₃ z (ε₁ * ε₂) (f ≫ g) =
      f ≫ parallelHomD s₂ s₃ z ε₂ g + ε₂ • (parallelHomD s₁ s₂ z ε₁ f ≫ g) := by
  simp only [parallelHomD, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
    Linear.smul_comp, Category.assoc, smul_sub, smul_smul, mul_comm ε₂ ε₁]
  abel

/-- `exchangeParallelHom` as a `k`-linear map on `PF ⟶ PF`. -/
def exchangeParallelHomLinear (source target : Bool) (z : k) :
    (PF ⟶ PF) →ₗ[k] (PF ⟶ PF) where
  toFun := exchangeParallelHom (P := P) source target z
  map_add' f g := by
    simp only [exchangeParallelHom, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r f := by
    simp only [exchangeParallelHom, Linear.comp_smul, Linear.smul_comp, RingHom.id_apply]

private theorem parallel_smul_entry (r : k) (f : PF ⟶ PF) (i j : Bool) :
    (r • f) i j = r • f i j := rfl

private theorem parallelExchange_roundTrip_scalar (s : Bool) (z : k) :
    parallelExchange (P := P) s z ≫ parallelExchange (!s) z = z • 𝟙 PF := by
  have hdiag : parallelPassageDiag (P := P) z z = z • 𝟙 PF := by
    apply Mat_.hom_ext; intro i j
    cases i <;> cases j <;> simp [parallelPassageDiag, parallel_smul_entry]
  cases s
  · exact (parallel_passage_roundTrip (P := P) z).1.trans hdiag
  · exact (parallel_passage_roundTrip (P := P) z).2.trans hdiag

/-- Normalized invertible conjugation equivalence on `PF ⟶ PF` for every pair of crossing
signs `(source, target)` and unit weight difference `z : kˣ` (F l.1734–1745, 2574–2576). -/
def parallelConjugateEquiv (source target : Bool) (z : kˣ) :
    (PF ⟶ PF) ≃ₗ[k] (PF ⟶ PF) where
  toLinearMap := (↑z⁻¹ : k) • exchangeParallelHomLinear (P := P) source target (z : k)
  invFun g := (↑z⁻¹ : k) • exchangeParallelHom (P := P) (!source) (!target) (z : k) g
  left_inv f := by
    have hsmul : ∀ (r : k) (h : PF ⟶ PF),
        exchangeParallelHom (P := P) (!source) (!target) (z : k) (r • h) =
          r • exchangeParallelHom (P := P) (!source) (!target) (z : k) h :=
      fun r h => (exchangeParallelHomLinear (P := P) (!source) (!target) (z : k)).map_smul r h
    change (↑z⁻¹ : k) • exchangeParallelHom (!source) (!target) (z : k)
      ((↑z⁻¹ : k) • exchangeParallelHom source target (z : k) f) = f
    rw [hsmul, exchangeParallelHom_twice, smul_smul, smul_smul]
    have hz : ((↑z⁻¹ : k) * (↑z⁻¹ : k)) * ((z : k) * (z : k)) = 1 := by
      calc ((↑z⁻¹ : k) * (↑z⁻¹ : k)) * ((z : k) * (z : k))
          = ((↑z⁻¹ : k) * (z : k)) * ((↑z⁻¹ : k) * (z : k)) := by ring
        _ = 1 * 1 := by rw [Units.inv_mul]
        _ = 1 := mul_one 1
    rw [hz, one_smul]
  right_inv g := by
    have hsmul : ∀ (r : k) (h : PF ⟶ PF),
        exchangeParallelHom (P := P) source target (z : k) (r • h) =
          r • exchangeParallelHom (P := P) source target (z : k) h :=
      fun r h => (exchangeParallelHomLinear (P := P) source target (z : k)).map_smul r h
    have h2 := exchangeParallelHom_twice (P := P) (!source) (!target) (z : k) g
    simp only [Bool.not_not] at h2
    change (↑z⁻¹ : k) • exchangeParallelHom source target (z : k)
      ((↑z⁻¹ : k) • exchangeParallelHom (!source) (!target) (z : k) g) = g
    rw [hsmul, h2, smul_smul, smul_smul]
    have hz : ((↑z⁻¹ : k) * (↑z⁻¹ : k)) * ((z : k) * (z : k)) = 1 := by
      calc ((↑z⁻¹ : k) * (↑z⁻¹ : k)) * ((z : k) * (z : k))
          = ((↑z⁻¹ : k) * (z : k)) * ((↑z⁻¹ : k) * (z : k)) := by ring
        _ = 1 * 1 := by rw [Units.inv_mul]
        _ = 1 := mul_one 1
    rw [hz, one_smul]

/-- `parallelConjugateEquiv` strictly intertwines `parallelHomD` for all four sign pairs
`(source, target)` and every sign `ε` (generalizing `parallel_conjugate_d`). -/
theorem parallelConjugateEquiv_d (source target : Bool) (z : kˣ) (ε : k) (f : PF ⟶ PF) :
    parallelHomD (P := P) (!source) (!target) (z : k) ε
        (parallelConjugateEquiv source target z f) =
      parallelConjugateEquiv source target z (parallelHomD source target (z : k) ε f) := by
  change parallelHomD (!source) (!target) (z : k) ε
      ((↑z⁻¹ : k) • exchangeParallelHom source target (z : k) f) =
    (↑z⁻¹ : k) • exchangeParallelHom source target (z : k) (parallelHomD source target (z : k) ε f)
  rw [← exchangeParallelHom_d]
  exact (parallelHomDLinear (!source) (!target) (z : k) ε).map_smul (↑z⁻¹ : k) _

/-- On `(false, false)`, `parallelConjugateEquiv` coincides with conjugation by
`parallelPassageIso z`, directly recovering `parallel_conjugate_d`. -/
theorem parallelConjugateEquiv_false_false_eq (z : kˣ) (f : PF ⟶ PF) :
    parallelConjugateEquiv (P := P) false false z f =
      (parallelPassageIso z).inv ≫ f ≫ (parallelPassageIso z).hom := by
  change (↑z⁻¹ : k) • (parallelExchange true (z : k) ≫ f ≫ parallelExchange false (z : k)) =
    (parallelPassageIso z).inv ≫ f ≫ (parallelPassageIso z).hom
  simp only [parallelExchange, parallelPassageIso, Bool.false_eq_true, ↓reduceIte,
    Linear.comp_smul]

/-- `parallelConjugateEquiv` preserves categorical composition across matching middle signs. -/
theorem parallelConjugateEquiv_comp (s₁ s₂ s₃ : Bool) (z : kˣ) (f g : PF ⟶ PF) :
    parallelConjugateEquiv (P := P) s₁ s₂ z f ≫ parallelConjugateEquiv s₂ s₃ z g =
      parallelConjugateEquiv s₁ s₃ z (f ≫ g) := by
  change ((↑z⁻¹ : k) • (parallelExchange (!s₁) (z : k) ≫ f ≫ parallelExchange s₂ (z : k))) ≫
      ((↑z⁻¹ : k) • (parallelExchange (!s₂) (z : k) ≫ g ≫ parallelExchange s₃ (z : k))) =
    (↑z⁻¹ : k) • (parallelExchange (!s₁) (z : k) ≫ (f ≫ g) ≫ parallelExchange s₃ (z : k))
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [← Category.assoc (parallelExchange s₂ (z : k)) (parallelExchange (!s₂) (z : k)),
    parallelExchange_roundTrip_scalar s₂ (z : k), Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul]
  have hz : ((↑z⁻¹ : k) * (↑z⁻¹ : k)) * (z : k) = (↑z⁻¹ : k) := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  rw [hz]

/-- `parallelConjugateEquiv` preserves the identity endomorphism for both crossing signs. -/
theorem parallelConjugateEquiv_id (s : Bool) (z : kˣ) :
    parallelConjugateEquiv (P := P) s s z (𝟙 PF) = 𝟙 PF := by
  change (↑z⁻¹ : k) • (parallelExchange (!s) (z : k) ≫ 𝟙 PF ≫ parallelExchange s (z : k)) = 𝟙 PF
  have h := parallelExchange_roundTrip_scalar (P := P) (!s) (z : k)
  simp only [Bool.not_not] at h
  rw [Category.id_comp, h, smul_smul, Units.inv_mul, one_smul]

/-- `parallel_conjugate_d` recovered directly from the general `parallelConjugateEquiv_d`
theorem on `(false, false)`. -/
theorem parallel_conjugate_d_of_equiv (z : kˣ) (ε : k) (f : PF ⟶ PF) :
    let I := parallelPassageIso (P := P) z
    parallelHomD true true (z : k) ε (I.inv ≫ f ≫ I.hom) =
      I.inv ≫ parallelHomD false false (z : k) ε f ≫ I.hom :=
  parallel_conjugate_d z ε f

end ParallelHomAlgebra

section ParallelWordAlgebra

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R}

local notation "EC" => exchangeCx (P := P) (k := k)
local notation "DC" => dgCatOn EC

/-- The combined lowest Laurent order of a parallel crossing and its return is `-1` for
both signs (F l.1741–1745, 2515–2523). -/
theorem exchangeLower_add_not (s : Bool) :
    exchangeLower s + exchangeLower (!s) = -1 := by
  cases s <;> rfl

/-- The `n`-fold iterated slide round-trip on an incoming Laurent expansion at sign `s`
(F l.1741–1745, 1775–1780). -/
def iteratedRoundTrip (s : Bool) :
    (n : ℕ) → {a : Bool} → {A : Perturbation (C := DC) a} → {l : ℤ} →
      Expansion A (reversePerturbation (P := P) (k := k) s) l →
      Expansion A (reversePerturbation (P := P) (k := k) s) (l - n)
  | 0, _, _, l, z =>
      (show l = l - ((0 : ℕ) : ℤ) by omega) ▸ z
  | n + 1, _, _, l, z =>
      (show exchangeLower (!s) + (exchangeLower s + (l - n)) = l - ↑(n + 1) by
        have h := exchangeLower_add_not s
        omega) ▸
      (((iteratedRoundTrip s n z).append
        (parallelExchangeLetter (P := P) (k := k) s)).append
        (parallelReturnLetter (P := P) (k := k) s))

private theorem coeff_eqRec {a b : Bool} {A : Perturbation (C := DC) a}
    {B : Perturbation (C := DC) b} {l₁ l₂ : ℤ} (h : l₁ = l₂) (z : Expansion A B l₁) (j : ℤ) :
    (h ▸ z).coeff j = z.coeff j := by
  subst h; rfl

/-- Appending `n` slide round-trips shifts every regularized Laurent coefficient by `n`:
coefficient `j` equals the incoming coefficient `j - n` (F l.1741–1745, 2739–2747). -/
theorem iteratedRoundTrip_coeff (s : Bool) (n : ℕ) {a : Bool}
    {A : Perturbation (C := DC) a} {l : ℤ}
    (z : Expansion A (reversePerturbation (P := P) (k := k) s) l) (j : ℤ) :
    (iteratedRoundTrip s n z).coeff j = z.coeff (j - n) := by
  induction n generalizing j with
  | zero =>
      simp only [iteratedRoundTrip, Nat.cast_zero, sub_zero]
      exact coeff_eqRec _ z j
  | succ n ih =>
      simp only [iteratedRoundTrip]
      rw [coeff_eqRec, parallel_slide_roundTrip, ih]
      congr 1
      omega

/-- Below order `n`, every coefficient of an `n`-fold iterated slide round-trip vanishes. -/
theorem iteratedRoundTrip_coeff_below (s : Bool) (n : ℕ) {a : Bool}
    {A : Perturbation (C := DC) a} {l : ℤ}
    (z : Expansion A (reversePerturbation (P := P) (k := k) s) l) {j : ℤ} (hj : j < n) :
    (iteratedRoundTrip s n z).coeff j = 0 := by
  rw [iteratedRoundTrip_coeff]
  exact z.below (j - n) (by omega)

/-- At exact order `n`, the `n`-fold iterated round-trip recovers the leading incoming
coefficient `z.coeff 0`. -/
theorem iteratedRoundTrip_coeff_at (s : Bool) (n : ℕ) {a : Bool}
    {A : Perturbation (C := DC) a} {l : ℤ}
    (z : Expansion A (reversePerturbation (P := P) (k := k) s) l) :
    (iteratedRoundTrip s n z).coeff n = z.coeff 0 := by
  rw [iteratedRoundTrip_coeff, sub_self]

/-- The `n`-fold round-trip exchange word starting and ending at `reversePerturbation s`. -/
def parallelRoundTripWord (s : Bool) :
    (n : ℕ) → Word (reversePerturbation (P := P) (k := k) s)
      (reversePerturbation (P := P) (k := k) s) (-(n : ℤ))
  | 0 =>
      (show (0 : ℤ) = -((0 : ℕ) : ℤ) by omega) ▸
        (Word.nil (A := reversePerturbation (P := P) (k := k) s))
  | n + 1 =>
      (show exchangeLower (!s) + (exchangeLower s + -(n : ℤ)) = -((n + 1 : ℕ) : ℤ) by
        have h := exchangeLower_add_not s
        omega) ▸
      Word.snoc (Word.snoc (parallelRoundTripWord s n)
        (parallelExchangeLetter (P := P) (k := k) s))
        (parallelReturnLetter (P := P) (k := k) s)

private theorem expand_eqRec {a b : Bool} {A : Perturbation (C := DC) a}
    {B : Perturbation (C := DC) b} {l₁ l₂ : ℤ} (h : l₁ = l₂) (w : Word A B l₁) (j : ℤ) :
    (h ▸ w).expand.coeff j = w.expand.coeff j := by
  subst h; rfl

/-- The `n`-fold parallel round-trip word expands to the identity cylinder concentrated in
exact regularized order `j = n` (F l.1741–1745, 2515–2523). -/
theorem parallelRoundTripWord_expand_coeff (s : Bool) (n : ℕ) (j : ℤ) :
    (parallelRoundTripWord (P := P) (k := k) s n).expand.coeff j =
      if j = n then (DC).id s else 0 := by
  induction n generalizing j with
  | zero =>
      simp only [parallelRoundTripWord]
      rfl
  | succ n ih =>
      simp only [parallelRoundTripWord]
      rw [expand_eqRec]
      change (((parallelRoundTripWord s n).expand.append
        (parallelExchangeLetter s)).append (parallelReturnLetter s)).coeff j = _
      rw [parallel_slide_roundTrip, ih]
      have hiff : (j - 1 = (n : ℤ)) ↔ (j = ((n + 1 : ℕ) : ℤ)) := by omega
      simp only [hiff]

/-- Any dg functor `H` sends the `n`-fold parallel round-trip word to an expansion
concentrated at regularized order `j = n` with coefficient `E.id (H.obj s)`
(F l.561–576, 2515–2523). -/
theorem parallelRoundTripWord_map_coeff {E : DGCat k} (H : DGFunctor (DC) E)
    (s : Bool) (n : ℕ) (j : ℤ) :
    ((parallelRoundTripWord (P := P) (k := k) s n).map H).expand.coeff j =
      if j = n then E.id (H.obj s) else 0 := by
  rw [Word.map_coeff, parallelRoundTripWord_expand_coeff]
  split_ifs with h
  · exact H.map_id s
  · exact map_zero _

end ParallelWordAlgebra

section ParallelSlidePackage

variable {R : Type} [CommRing R] [Invertible (2 : R)]

/-- Unified parallel slide and conjugation algebra package over a field `k`: combines
invertible mixed-color conjugation in `FoamCat` with `n`-fold graded Laurent round-trip
transport in `dgCatOn exchangeCx`. -/
structure ParallelSlideAlgebra (P : Pigments R) (k : Type) [Field k] [Algebra k R] where
  /-- Unit color difference for parallel conjugation. -/
  z : kˣ
  /-- Sign-generalized conjugation equivalence on `parallelFamily ⟶ parallelFamily`. -/
  conjugate : Bool → Bool →
    (parallelFamily (P := P) (k := k) ⟶ parallelFamily (P := P) (k := k)) ≃ₗ[k]
      (parallelFamily (P := P) (k := k) ⟶ parallelFamily (P := P) (k := k))
  /-- Conjugation intertwines `parallelHomD` for all signs and parities. -/
  intertwinesD : ∀ source target ε f,
    parallelHomD (P := P) (!source) (!target) (z : k) ε (conjugate source target f) =
      conjugate source target (parallelHomD source target (z : k) ε f)
  /-- Conjugation preserves composition across matching middle signs. -/
  preservesComp : ∀ s₁ s₂ s₃ f g,
    conjugate s₁ s₂ f ≫ conjugate s₂ s₃ g = conjugate s₁ s₃ (f ≫ g)
  /-- Graded round-trip shift identity for arbitrary `n`-fold slide words. -/
  roundTripShift : ∀ (s : Bool) (n : ℕ) (j : ℤ),
    (parallelRoundTripWord (P := P) (k := k) s n).expand.coeff j =
      if j = n then (dgCatOn (exchangeCx (P := P) (k := k))).id s else 0

/-- Canonical construction of `ParallelSlideAlgebra` from any unit color difference `z : kˣ`. -/
def parallelSlideAlgebra (P : Pigments R) (k : Type) [Field k] [Algebra k R] (z : kˣ) :
    ParallelSlideAlgebra P k where
  z := z
  conjugate source target := parallelConjugateEquiv (P := P) source target z
  intertwinesD source target ε f := parallelConjugateEquiv_d (P := P) source target z ε f
  preservesComp s₁ s₂ s₃ f g := parallelConjugateEquiv_comp (P := P) s₁ s₂ s₃ z f g
  roundTripShift s n j := parallelRoundTripWord_expand_coeff (P := P) (k := k) s n j

end ParallelSlidePackage

end ParallelConjugationAndSlide

/-! ## Section 3: Coalesced-bead perfect-hull generation and placed bend phase conservation -/

section CoalescedBeadAndPlacedBend

section CoalescedBeadHull

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C : Type}

/-- The reduced coalesced boundary dot is natural for every morphism in `FoamCat P k C`
(MWW Lem. 3.9, F l.1607–1613). -/
theorem coalescedDot_naturality (b : BoundaryMark C) {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (FoamCat₀.reduce P k C).map f ≫ coalescedDot b Y =
      coalescedDot b X ≫ (FoamCat₀.reduce P k C).map (shiftMap 2 f) := by
  simp only [coalescedDot, ← Functor.map_comp, boundaryDot_naturality]

/-- Any three-step shifted coalesced-dot chain vanishes in the reduced foam category
(consequence of `coalescedDot_comp`). -/
theorem coalescedDot_triple_comp (b : BoundaryMark C) (X : FoamCat P k C) :
    coalescedDot b X ≫ coalescedDot b (shiftObj X 2) ≫
      coalescedDot b (shiftObj (shiftObj X 2) 2) = 0 := by
  rw [← Category.assoc, coalescedDot_comp, zero_comp]

variable {B : Type*} [Category* B] [HasZeroObject B] [HasShift B ℤ]
  [Preadditive B] [∀ n : ℤ, (CategoryTheory.shiftFunctor B n).Additive]
  [Pretriangulated B] [IsTriangulated B]

/-- Shift-tower generation: if the two consecutive shifted coalesced bead cones at
`shiftObj X m` lie in `S.trW`, then the shifted wire `shiftObj X m` lies in `S`
(F l.1672–1685). -/
theorem wire_of_coalesced_beads_shift (place : FoamCat₀ P k C ⥤ B) [place.Additive]
    (S : ObjectProperty B) [S.IsTriangulated] [S.IsStableUnderRetracts]
    (b : BoundaryMark C) (X : FoamCat P k C) (m : ℤ)
    (first : S.trW (place.map (coalescedDot b (shiftObj X m))))
    (second : S.trW (place.map (coalescedDot b (shiftObj (shiftObj X m) 2)))) :
    S (place.obj ((FoamCat₀.reduce P k C).obj (shiftObj X m))) :=
  wire_of_coalesced_beads place S b (shiftObj X m) first second

/-- Isomorphism transfer: if `Y` is isomorphic in `FoamCat₀` to a wire `X` whose two
shifted coalesced bead cones lie in `S.trW`, then `place.obj ((reduce).obj Y)` lies in `S`. -/
theorem wire_of_coalesced_beads_iso (place : FoamCat₀ P k C ⥤ B) [place.Additive]
    (S : ObjectProperty B) [S.IsTriangulated] [S.IsStableUnderRetracts]
    (b : BoundaryMark C) {X Y : FoamCat P k C}
    (e : (FoamCat₀.reduce P k C).obj X ≅ (FoamCat₀.reduce P k C).obj Y)
    (first : S.trW (place.map (coalescedDot b X)))
    (second : S.trW (place.map (coalescedDot b (shiftObj X 2)))) :
    S (place.obj ((FoamCat₀.reduce P k C).obj Y)) :=
  S.prop_of_iso (place.mapIso e) (wire_of_coalesced_beads place S b X first second)

/-- Family generation: if every member of a family of marked foam wires has both shifted
coalesced bead cones in `S.trW`, then every placed wire in the family lies in `S`. -/
theorem wires_of_coalesced_beads_family {ι : Type*} (place : FoamCat₀ P k C ⥤ B)
    [place.Additive] (S : ObjectProperty B) [S.IsTriangulated] [S.IsStableUnderRetracts]
    (b : ι → BoundaryMark C) (X : ι → FoamCat P k C)
    (hfirst : ∀ i, S.trW (place.map (coalescedDot (b i) (X i))))
    (hsecond : ∀ i, S.trW (place.map (coalescedDot (b i) (shiftObj (X i) 2)))) (i : ι) :
    S (place.obj ((FoamCat₀.reduce P k C).obj (X i))) :=
  wire_of_coalesced_beads place S (b i) (X i) (hfirst i) (hsecond i)

end CoalescedBeadHull

section PlacedBendPhase

variable {ι μ : Type*} [Finite ι] [Finite μ]

/-- A planar bend placement chart bundling compact marked regions, an open partial
homeomorphism covering them, and marked sample probes (F l.1746–1780, 2675–2685). -/
structure PlacedBendChart (ι μ : Type*) [Finite ι] [Finite μ] where
  /-- Compact marked planar regions. -/
  region : ι → Set ℂ
  /-- Compactness of every marked region. -/
  compact : ∀ i, IsCompact (region i)
  /-- Planar placement change of chart. -/
  chart : OpenPartialHomeomorph ℂ ℂ
  /-- All marked regions lie inside the chart domain. -/
  covered : ∀ i, region i ⊆ chart.source
  /-- Marked sample probe points. -/
  probe : μ → ℂ
  /-- All sample probes lie inside the chart domain. -/
  probeInSource : ∀ j, probe j ∈ chart.source

namespace PlacedBendChart

/-- Pushed-forward compact regions under the placement chart. -/
theorem imageCompact (G : PlacedBendChart ι μ) (i : ι) :
    IsCompact (G.chart '' G.region i) :=
  (G.compact i).image_of_continuousOn (G.chart.continuousOn.mono (G.covered i))

/-- Simultaneous common-mesh conservation of signed bend readings, pocket edge signs, and
both dual cup/cap mate matrices on a single mesh scale `δ ∈ 𝓝[>] 0`
(F l.1248–1255, 1775–1780, 2675–2685). -/
theorem placedBend_simultaneous {R k : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}
    (G : PlacedBendChart ι μ) (X : FoamCat P k C) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, G.probe j ∈ gridSquare δ (q j)) →
      (∀ j, G.chart (G.probe j) ∈ gridSquare δ (q' j)) →
      let left := sampledInside hδ G.compact q
      let right := sampledInside hδ G.imageCompact q'
      (∀ blue red active p,
        markedRead left blue red p = markedRead right blue red p ∧
        markedEdge left blue active red p = markedEdge right blue active red p) ∧
      (∀ b₁ r₁ p₁ b₂ r₂ p₂,
        (dualMap ((markedRead left b₁ r₁ p₁).2 • X.circleCup)).val =
          ((markedRead right b₁ r₁ p₁).2 • (dualObj X).circleCap).val ∧
        (dualMap ((markedRead left b₂ r₂ p₂).2 • X.circleCap)).val =
          ((markedRead right b₂ r₂ p₂).2 • (dualObj X).circleCup).val) := by
  have hread := placedRead G.compact G.chart G.covered G.probe G.probeInSource
  have hmates := placed_bend_mates X G.compact G.chart G.covered G.probe G.probeInSource
  filter_upwards [hread, hmates] with δ hr hm hδ q q' hq hq'
  exact ⟨hr hδ q q' hq hq', hm hδ q q' hq hq'⟩

/-- Two-step chart-composition phase conservation: composing two consecutive planar
placement charts `e₁` and `e₂` preserves both `markedRead` and `markedEdge` on a common
sufficiently fine mesh in `𝓝[>] 0`. -/
theorem placedRead_comp (G : PlacedBendChart ι μ) (e₂ : OpenPartialHomeomorph ℂ ℂ)
    (hcov₂ : ∀ i, G.chart '' G.region i ⊆ e₂.source)
    (hprobe₂ : ∀ j, G.chart (G.probe j) ∈ e₂.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' q'' : μ → Point,
      (∀ j, G.probe j ∈ gridSquare δ (q j)) →
      (∀ j, G.chart (G.probe j) ∈ gridSquare δ (q' j)) →
      (∀ j, e₂ (G.chart (G.probe j)) ∈ gridSquare δ (q'' j)) →
      let left := sampledInside hδ G.compact q
      let compCompact := fun i =>
        (G.imageCompact i).image_of_continuousOn (e₂.continuousOn.mono (hcov₂ i))
      let right := sampledInside hδ compCompact q''
      ∀ blue red active p,
        markedRead left blue red p = markedRead right blue red p ∧
        markedEdge left blue active red p = markedEdge right blue active red p := by
  have h₁ := placedRead G.compact G.chart G.covered G.probe G.probeInSource
  have h₂ := placedRead G.imageCompact e₂ hcov₂ (fun j => G.chart (G.probe j)) hprobe₂
  filter_upwards [h₁, h₂] with δ hδ₁ hδ₂ hδ q q' q'' hq hq' hq''
  dsimp only
  intro blue red active p
  obtain ⟨hr₁, he₁⟩ := hδ₁ hδ q q' hq hq' blue red active p
  obtain ⟨hr₂, he₂⟩ := hδ₂ hδ q' q'' hq' hq'' blue red active p
  exact ⟨hr₁.trans hr₂, he₁.trans he₂⟩

/-- Combining placed bend mate conservation with planar sewing (`sew_negativeTranspose` and
`sew_disjointMorse` from `SignedBend`) (F l.1633–1640, 1775–1780, 2659–2685). -/
theorem placedBend_with_sewing {R k : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} {C D E : Type}
    (G : PlacedBendChart ι μ) (X : FoamCat P k C)
    (θ : Equiv.Perm C) (keep : D ↪ C) {Y : FoamCat P k C} (f : X ⟶ Y)
    (θ' : Equiv.Perm (C ⊕ D)) (keep' : E ↪ C ⊕ D) {U V : FoamCat P k D} (morse : U ⟶ V) :
    let sew₁ := reglue θ ⋙ reindex keep
    let sew₂ := reglue θ' ⋙ reindex keep'
    sew₁.map (-dualMap f) = -dualMap (sew₁.map f) ∧
    sew₂.map (tensor.map f (𝟙 U) ≫ tensor.map (𝟙 Y) morse) =
      sew₂.map (tensor.map (𝟙 X) morse ≫ tensor.map f (𝟙 V)) ∧
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, G.probe j ∈ gridSquare δ (q j)) →
      (∀ j, G.chart (G.probe j) ∈ gridSquare δ (q' j)) →
      let left := markedRead (sampledInside hδ G.compact q)
      let right := markedRead (sampledInside hδ G.imageCompact q')
      ∀ b₁ r₁ p₁ b₂ r₂ p₂,
        (dualMap ((left b₁ r₁ p₁).2 • X.circleCup)).val =
          ((right b₁ r₁ p₁).2 • (dualObj X).circleCap).val ∧
        (dualMap ((left b₂ r₂ p₂).2 • X.circleCap)).val =
          ((right b₂ r₂ p₂).2 • (dualObj X).circleCup).val :=
  ⟨sew_negativeTranspose θ keep f,
   sew_disjointMorse θ' keep' f morse,
   placed_bend_mates X G.compact G.chart G.covered G.probe G.probeInSource⟩

end PlacedBendChart

/-- Unified theorem pairing coalesced-bead perfect-hull generation (`CoalescedBead`) with
simultaneous placed-bend phase and dual-mate conservation (`PlacedBend`) on a marked foam
wire `X` (F l.1666–1685, 1746–1780, 2675–2685). -/
theorem placed_coalesced_bend_assembly {R k : Type} [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}
    {B : Type*} [Category* B] [HasZeroObject B] [HasShift B ℤ]
    [Preadditive B] [∀ n : ℤ, (CategoryTheory.shiftFunctor B n).Additive]
    [Pretriangulated B] [IsTriangulated B]
    (place : FoamCat₀ P k C ⥤ B) [place.Additive]
    (S : ObjectProperty B) [S.IsTriangulated] [S.IsStableUnderRetracts]
    (b : BoundaryMark C) (X : FoamCat P k C)
    (first : S.trW (place.map (coalescedDot b X)))
    (second : S.trW (place.map (coalescedDot b (shiftObj X 2))))
    (G : PlacedBendChart ι μ) :
    S (place.obj ((FoamCat₀.reduce P k C).obj X)) ∧
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, G.probe j ∈ gridSquare δ (q j)) →
      (∀ j, G.chart (G.probe j) ∈ gridSquare δ (q' j)) →
      let left := sampledInside hδ G.compact q
      let right := sampledInside hδ G.imageCompact q'
      (∀ blue red active p,
        markedRead left blue red p = markedRead right blue red p ∧
        markedEdge left blue active red p = markedEdge right blue active red p) ∧
      (∀ b₁ r₁ p₁ b₂ r₂ p₂,
        (dualMap ((markedRead left b₁ r₁ p₁).2 • X.circleCup)).val =
          ((markedRead right b₁ r₁ p₁).2 • (dualObj X).circleCap).val ∧
        (dualMap ((markedRead left b₂ r₂ p₂).2 • X.circleCap)).val =
          ((markedRead right b₂ r₂ p₂).2 • (dualObj X).circleCup).val) :=
  ⟨wire_of_coalesced_beads place S b X first second, G.placedBend_simultaneous X⟩

end PlacedBendPhase

end CoalescedBeadAndPlacedBend

/-! ## Section 4: Arbitrary-order simultaneous primary collision jet tower -/

section PrimaryJetTowerSection

section JetRestrictionAlgebra

variable {σ R : Type*} [CommRing R]

/-- Identity law for `restrictJet`. -/
theorem restrictJet_id {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) :
    restrictJet (R := R) hs hs Subset.rfl = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ p => rfl

/-- Composition law for `restrictJet`: jet restrictions form a functorial inverse system. -/
theorem restrictJet_comp {s r t : Set (σ →₀ ℕ)}
    (hs : IsLowerSet s) (hr : IsLowerSet r) (ht : IsLowerSet t)
    (hrs : r ⊆ s) (htr : t ⊆ r) :
    (restrictJet (R := R) hr ht htr).comp (restrictJet hs hr hrs) =
      restrictJet hs ht (htr.trans hrs) := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ p => rfl

/-- Every jet restriction map between lower sets is surjective. -/
theorem restrictJet_surjective {s r : Set (σ →₀ ℕ)}
    (hs : IsLowerSet s) (hr : IsLowerSet r) (h : r ⊆ s) :
    Function.Surjective (restrictJet (R := R) hs hr h) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ p => exact ⟨Submodule.Quotient.mk p, rfl⟩

/-- Deleting a maximal monomial from a lower set preserves `IsLowerSet`. -/
theorem isLowerSet_erase_maximal {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : IsLowerSet (s \ {d}) := by
  rintro a b hab ⟨hb, hbd⟩
  refine ⟨hs hab hb, ?_⟩
  rintro rfl
  exact hbd ((hm.2 hb hab).antisymm hab)

/-- Single-monomial peeling `layerOut` coincides with `restrictJet` onto `s \ {d}`. -/
theorem restrictJet_erase_eq_layerOut {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) :
    restrictJet (R := R) hs (isLowerSet_erase_maximal hs hm) sdiff_subset =
      layerOut hs hm := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ p => rfl

/-- Total-order jet region `{d | d.degree < n}` (F l.2124–2145). -/
def totalRegion (σ : Type*) (n : ℕ) : Set (σ →₀ ℕ) :=
  {d : σ →₀ ℕ | d.degree < n}

/-- Every total-order region is a lower set. -/
theorem totalRegion_isLowerSet (σ : Type*) (n : ℕ) : IsLowerSet (totalRegion σ n) :=
  fun _ _ h hd => lt_of_le_of_lt (Finsupp.degree_mono h) hd

/-- Total-order regions are monotone in `n`. -/
theorem totalRegion_mono (σ : Type*) : Monotone (totalRegion σ) :=
  fun _ _ hmn _ hd => lt_of_lt_of_le hd hmn

/-- Over finitely many primary parameters, every total-order region is finite. -/
theorem totalRegion_finite (σ : Type*) [Finite σ] (n : ℕ) : (totalRegion σ n).Finite :=
  Finsupp.finite_of_degree_lt n

/-- The monomial ideal discarding exponents outside `totalRegion σ n` equals
`idealOfVars σ R ^ n` (F l.2124–2145). -/
theorem discarded_totalRegion (σ R : Type*) [CommRing R] (n : ℕ) :
    discarded R (totalRegion σ n) = MvPolynomial.idealOfVars σ R ^ n := by
  ext p
  exact (mem_discarded (totalRegion_isLowerSet σ n) p).trans
    (MvPolynomial.mem_pow_idealOfVars_iff' n p).symm

/-- Every monomial exponent belongs to `totalRegion σ (d.degree + 1)`, so the total-order
regions exhaust `σ →₀ ℕ`. -/
theorem iUnion_totalRegion (σ : Type*) : (⋃ n : ℕ, totalRegion σ n) = Set.univ := by
  ext d
  simp only [Set.mem_iUnion, totalRegion, Set.mem_univ, iff_true]
  exact ⟨d.degree + 1, Nat.lt_succ_self _⟩

/-- Every finite subset of `σ →₀ ℕ` is contained in some total-order region `totalRegion σ N`. -/
theorem exists_subset_totalRegion {s : Set (σ →₀ ℕ)} (hf : s.Finite) :
    ∃ N : ℕ, s ⊆ totalRegion σ N := by
  classical
  refine ⟨hf.toFinset.sup Finsupp.degree + 1, ?_⟩
  intro d hd
  have hle : d.degree ≤ hf.toFinset.sup Finsupp.degree :=
    Finset.le_sup (f := Finsupp.degree) (hf.mem_toFinset.mpr hd)
  exact Nat.lt_succ_of_le hle

/-- Rectangular (coordinatewise) jet region `{d | ∀ i, d i < bound i}` (F l.2122–2158). -/
def rectRegion (bound : σ → ℕ) : Set (σ →₀ ℕ) :=
  {d : σ →₀ ℕ | ∀ i, d i < bound i}

/-- Every rectangular jet region is a lower set. -/
theorem rectRegion_isLowerSet (bound : σ → ℕ) : IsLowerSet (rectRegion bound) :=
  fun _ _ hab hb i => lt_of_le_of_lt (hab i) (hb i)

/-- Over finitely many primary parameters, every rectangular jet region is finite. -/
theorem rectRegion_finite [Finite σ] (bound : σ → ℕ) : (rectRegion bound).Finite := by
  let : Fintype σ := Fintype.ofFinite σ
  refine (totalRegion_finite σ ((∑ i : σ, bound i) + 1)).subset ?_
  intro d hd
  change d.degree < (∑ i : σ, bound i) + 1
  have hdeg : d.degree ≤ ∑ i : σ, bound i := by
    calc d.degree = ∑ i ∈ d.support, d i := rfl
      _ ≤ ∑ i : σ, d i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ i : σ, bound i := Finset.sum_le_sum fun i _ => le_of_lt (hd i)
  exact Nat.lt_succ_of_le hdeg

/-- Two-group simultaneous jet region bounding total degree independently on two
complementary parameter groups `P` and `¬ P` (F l.2122–2158). -/
def twoGroupRegion [Fintype σ] (P : σ → Prop) [DecidablePred P] (n₁ n₂ : ℕ) : Set (σ →₀ ℕ) :=
  {d : σ →₀ ℕ | (∑ i with P i, d i) < n₁ ∧ (∑ i with ¬ P i, d i) < n₂}

/-- Every two-group simultaneous jet region is a lower set. -/
theorem twoGroupRegion_isLowerSet [Fintype σ] (P : σ → Prop) [DecidablePred P] (n₁ n₂ : ℕ) :
    IsLowerSet (twoGroupRegion P n₁ n₂) := by
  rintro a b hab ⟨hb₁, hb₂⟩
  exact ⟨lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hab i) hb₁,
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hab i) hb₂⟩

/-- Every two-group simultaneous jet region is finite. -/
theorem twoGroupRegion_finite [Fintype σ] (P : σ → Prop) [DecidablePred P] (n₁ n₂ : ℕ) :
    (twoGroupRegion P n₁ n₂).Finite := by
  refine (totalRegion_finite σ (n₁ + n₂)).subset ?_
  rintro d ⟨hd₁, hd₂⟩
  change d.degree < n₁ + n₂
  have hdeg : d.degree = (∑ i with P i, d i) + (∑ i with ¬ P i, d i) := by
    have hsup : (∑ i ∈ d.support, d i) = ∑ i : σ, d i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
    calc d.degree = ∑ i ∈ d.support, d i := rfl
      _ = ∑ i : σ, d i := hsup
      _ = (∑ i with P i, d i) + (∑ i with ¬ P i, d i) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ P (fun i => d i)).symm
  omega

end JetRestrictionAlgebra

section DerivedJetTower

universe u v

variable {ι S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} (MvPolynomial ι S))]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : DerivedCategory (ModuleCat.{u} (MvPolynomial ι S)) ⥤ D}
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]

/-- Simultaneous rectangular-bound jet equivalence: a fixed-end comparison invertible on the
reduced fibre is invertible on every coordinatewise rectangular jet region (F l.2122–2158). -/
theorem rect_jet_isIso [Finite ι] (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) (bound : ι → ℕ) :
    IsIso (η.app (fibre (discarded S (rectRegion bound)))) :=
  finite_jet_isIso η zero (rectRegion bound) (rectRegion_finite bound)
    (rectRegion_isLowerSet bound)

/-- Simultaneous two-group collision-jet equivalence: a fixed-end comparison invertible on the
reduced fibre is invertible on every independent two-group order bound `(n₁, n₂)`
(F l.2122–2158). -/
theorem twoGroup_jet_isIso [Fintype ι] (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) (P : ι → Prop) [DecidablePred P]
    (n₁ n₂ : ℕ) :
    IsIso (η.app (fibre (discarded S (twoGroupRegion P n₁ n₂)))) :=
  finite_jet_isIso η zero (twoGroupRegion P n₁ n₂) (twoGroupRegion_finite P n₁ n₂)
    (twoGroupRegion_isLowerSet P n₁ n₂)

/-- Closure of finite-jet invertibility under binary unions and intersections of finite lower
sets of monomial exponents. -/
theorem union_inter_jet_isIso (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    {s r : Set (ι →₀ ℕ)} (hfs : s.Finite) (hfr : r.Finite)
    (hs : IsLowerSet s) (hr : IsLowerSet r) :
    IsIso (η.app (fibre (discarded S (s ∪ r)))) ∧
    IsIso (η.app (fibre (discarded S (s ∩ r)))) :=
  ⟨finite_jet_isIso η zero (s ∪ r) (hfs.union hfr) (hs.union hr),
   finite_jet_isIso η zero (s ∩ r) (hfs.inter_of_left r) (hs.inter hr)⟩

/-- Every single-monomial peel `layer_shortExact` yields an isomorphism of distinguished
triangles between `F` and `G` once `η` is invertible on the reduced fibre (F l.2130–2145). -/
theorem layer_triangle_isIso (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    {s : Set (ι →₀ ℕ)} (hf : s.Finite) (hs : IsLowerSet s) {d : ι →₀ ℕ}
    (hm : Maximal (· ∈ s) d) :
    IsIso (η.app (fibre (idealOfVars ι S))) ∧
    IsIso (η.app (fibre (discarded S s))) ∧
    IsIso (η.app (fibre (discarded S (s \ {d})))) :=
  ⟨zero,
   finite_jet_isIso η zero s hf hs,
   finite_jet_isIso η zero (s \ {d}) hf.sdiff (isLowerSet_erase_maximal hs hm)⟩

/-- A monotone tower of finite lower sets of primary collision exponents (F l.2122–2158). -/
structure PrimaryJetTower (ι : Type u) where
  /-- The retained monomial region at tower order `n`. -/
  level : ℕ → Set (ι →₀ ℕ)
  /-- Each level retains finitely many monomials. -/
  finite : ∀ n, (level n).Finite
  /-- Each level is a lower set of exponents. -/
  lower : ∀ n, IsLowerSet (level n)
  /-- Higher levels retain all lower-level monomials. -/
  mono : Monotone level

namespace PrimaryJetTower

/-- Canonical total-order primary collision jet tower `level n = {d | d.degree < n}`
(F l.2124–2145). -/
def totalOrderTower (ι : Type u) [Finite ι] : PrimaryJetTower ι where
  level := totalRegion ι
  finite := totalRegion_finite ι
  lower := totalRegion_isLowerSet ι
  mono := totalRegion_mono ι

/-- Derived-category object at tower level `n`. -/
abbrev obj (T : PrimaryJetTower ι) (S : Type u) [CommRing S]
    [HasDerivedCategory.{v} (ModuleCat.{u} (MvPolynomial ι S))] (n : ℕ) :
    DerivedCategory (ModuleCat.{u} (MvPolynomial ι S)) :=
  fibre (discarded S (T.level n))

/-- Derived-category transition morphism from level `n` down to level `m ≤ n`. -/
def transition (T : PrimaryJetTower ι) (S : Type u) [CommRing S]
    [HasDerivedCategory.{v} (ModuleCat.{u} (MvPolynomial ι S))]
    {m n : ℕ} (h : m ≤ n) :
    T.obj S n ⟶ T.obj S m :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} (MvPolynomial ι S)) 0).map
    (ModuleCat.ofHom (restrictJet (R := S) (T.lower n) (T.lower m) (T.mono h)))

/-- Identity law for tower transitions. -/
theorem transition_id (T : PrimaryJetTower ι) (n : ℕ) :
    T.transition S (le_refl n) = 𝟙 (T.obj S n) := by
  unfold transition
  rw [restrictJet_id (R := S)]
  exact (DerivedCategory.singleFunctor (ModuleCat.{u} (MvPolynomial ι S)) 0).map_id _

/-- Composition law for tower transitions (`l ≤ m ≤ n`). -/
theorem transition_comp (T : PrimaryJetTower ι) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    T.transition S hmn ≫ T.transition S hlm = T.transition S (hlm.trans hmn) := by
  unfold transition
  rw [← Functor.map_comp]
  congr 1
  exact ModuleCat.hom_ext
    (restrictJet_comp (R := S) (T.lower n) (T.lower m) (T.lower l) (T.mono hmn) (T.mono hlm))

/-- Inductive finite-order collision-jet equivalence: invertibility on the single reduced
fibre `idealOfVars ι S` implies invertibility at every level `n` of any `PrimaryJetTower`
(F l.2122–2158). -/
theorem isIso (T : PrimaryJetTower ι) (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) (n : ℕ) :
    IsIso (η.app (T.obj S n)) :=
  finite_jet_isIso η zero (T.level n) (T.finite n) (T.lower n)

/-- Canonical isomorphism `F.obj (T.obj S n) ≅ G.obj (T.obj S n)` at every tower level `n`. -/
def levelIso (T : PrimaryJetTower ι) (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) (n : ℕ) :
    F.obj (T.obj S n) ≅ G.obj (T.obj S n) :=
  letI := T.isIso η zero n
  asIso (η.app (T.obj S n))

/-- Forward naturality of the tower equivalence across every transition `m ≤ n`. -/
theorem levelIso_hom_naturality (T : PrimaryJetTower ι) (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) {m n : ℕ} (h : m ≤ n) :
    F.map (T.transition S h) ≫ (T.levelIso η zero m).hom =
      (T.levelIso η zero n).hom ≫ G.map (T.transition S h) :=
  η.naturality (T.transition S h)

/-- Recovered inverse naturality across every transition `m ≤ n` in the inverse system
(F l.2139–2155). -/
theorem levelIso_inv_naturality (T : PrimaryJetTower ι) (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) {m n : ℕ} (h : m ≤ n) :
    G.map (T.transition S h) ≫ (T.levelIso η zero m).inv =
      (T.levelIso η zero n).inv ≫ F.map (T.transition S h) :=
  recover_restrict η zero (T.finite n) (T.lower n) (T.lower m) (T.mono h)

/-- Every finite lower set `s` admits a total-order dominance level `N` with a restriction
morphism from `(totalOrderTower ι).obj S N` to `fibre (discarded S s)` intertwining the
recovered inverse equivalences (F l.2122–2158). -/
theorem exists_totalOrder_dominance [Finite ι] (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    (s : Set (ι →₀ ℕ)) (hf : s.Finite) (hs : IsLowerSet s) :
    ∃ (N : ℕ) (hsub : s ⊆ totalRegion ι N),
      letI := finite_jet_isIso η zero (totalRegion ι N) (totalRegion_finite ι N)
        (totalRegion_isLowerSet ι N)
      letI := finite_jet_isIso η zero s hf hs
      let res := (DerivedCategory.singleFunctor (ModuleCat.{u} (MvPolynomial ι S)) 0).map
        (ModuleCat.ofHom (restrictJet (R := S) (totalRegion_isLowerSet ι N) hs hsub))
      G.map res ≫ inv (η.app (fibre (discarded S s))) =
        inv (η.app (fibre (discarded S (totalRegion ι N)))) ≫ F.map res := by
  obtain ⟨N, hsub⟩ := exists_subset_totalRegion hf
  exact ⟨N, hsub,
    recover_restrict η zero (totalRegion_finite ι N) (totalRegion_isLowerSet ι N) hs hsub⟩

/-- On the canonical `totalOrderTower`, level `n` recovers `total_jet_isIso` on
`idealOfVars ι S ^ n` together with coherent inverse-system compatibility at all orders
`m ≤ n` (F l.2124–2155). -/
theorem totalOrderTower_coherent [Finite ι] (η : F ⟶ G) [NatTrans.CommShift η ℤ]
    (zero : IsIso (η.app (fibre (idealOfVars ι S)))) :
    (∀ n, IsIso (η.app (fibre (MvPolynomial.idealOfVars ι S ^ n)))) ∧
    (∀ {m n : ℕ} (h : m ≤ n),
      G.map ((totalOrderTower ι).transition S h) ≫
          ((totalOrderTower ι).levelIso η zero m).inv =
        ((totalOrderTower ι).levelIso η zero n).inv ≫
          F.map ((totalOrderTower ι).transition S h)) :=
  ⟨total_jet_isIso η zero, fun h => (totalOrderTower ι).levelIso_inv_naturality η zero h⟩

end PrimaryJetTower

end DerivedJetTower

end PrimaryJetTowerSection

end ExoticS4.SweepAlgebra.CurvedSweepPassageAssembly
