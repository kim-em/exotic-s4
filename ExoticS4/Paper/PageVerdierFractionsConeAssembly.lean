/-
Unified Paper F §5 / Paper X §5–6 assembly of based page loops, detection page sewing,
vacuum joint fractions, vacuum sweep cones, vacuum sewing wiring, page vacuum cones,
placed end actions, page Verdier cones, page denominator arrows/actions/images,
page Verdier & source fractions, and geometric marked page quotient comparison.
-/
module

public import ExoticS4.Paper.BasedPageLoops
public import ExoticS4.Paper.DetectionPageSewing
public import ExoticS4.Paper.PageDenominatorAction
public import ExoticS4.Paper.PageDenominatorArrow
public import ExoticS4.Paper.PageDenominatorImage
public import ExoticS4.Paper.PagePlacedEndActions
public import ExoticS4.Paper.PageQuotientComparison
public import ExoticS4.Paper.PageSourceFractions
public import ExoticS4.Paper.PageVacuumCone
public import ExoticS4.Paper.PageVerdierCone
public import ExoticS4.Paper.PageVerdierFractions
public import ExoticS4.Paper.VacuumJointFractions
public import ExoticS4.Paper.VacuumSewingWiring
public import ExoticS4.Paper.VacuumSweepCone

/-!
# Page-Verdier Fractions & Cone Unifying Assembly (Paper F §5, Paper X §5–6)

This paper-layer assembly unifies all fourteen vacuum-cone, denominator-localization,
and Verdier-fraction leaf modules under `ExoticS4/Paper/`:
`BasedPageLoops`, `DetectionPageSewing`, `VacuumJointFractions`, `VacuumSweepCone`,
`VacuumSewingWiring`, `PageVacuumCone`, `PagePlacedEndActions`, `PageVerdierCone`,
`PageDenominatorArrow`, `PageVerdierFractions`, `PageDenominatorAction`,
`PageDenominatorImage`, `PageSourceFractions`, and `PageQuotientComparison`.

The assembly is organized into five cohesive sections:

1. **Based Page Loops, Detection Page Sewing & Vacuum Wiring
   (`BasedLoopsVacuumWiringPackage`):**
   Unifies `BasedPageLoops`, `DetectionPageSewing`, `VacuumJointFractions`,
   `VacuumSweepCone`, and `VacuumSewingWiring`. Establishes full group-reading and
   pin-value invariance for `BasedPageLoops`, universal localization lifts,
   uniqueness, and finite-family common-denominator clearing for `PageFractionMap`,
   left/right cap invertibility for `JointVacuumCone`, direct wiring from locally
   nilpotent perturbations of units and `SweepTheory.vacRankTwoTrace` paired traces to
   `VacuumSewing.jointTest_class`, and joint cap-pair / exterior-empty / cleaved-torus
   transport.
2. **Page Vacuum Cone, Placed End Actions & Page Verdier Cone
   (`PageConePlacedVerdierPackage`):**
   Unifies `PageVacuumCone`, `PagePlacedEndActions`, and `PageVerdierCone`. Builds
   full algebraic calculus on `GComplex.ZeroCycle`, proves symmetry, cohomological unit
   and pin-sum acyclicity criteria for `jointPageCycle` together with Kan base-change
   equivalences, develops full polynomial end-difference calculus and F:5.3 unit
   transfer on ordinary tuple Homs, and establishes functoriality, commutativity, and
   completed-quotient invertibility for `hullOfCycle` and `hullJointArrow`.
3. **Page Denominator Arrows, Actions & Image Localization
   (`PageDenominatorLocalizationPackage`):**
   Unifies `PageDenominatorArrow`, `PageDenominatorAction`, and `PageDenominatorImage`.
   Establishes multiplicative commutativity of `denominatorArrow`, identifies
   `hullJointArrow` as an exact instance of `denominatorArrow`, proves public
   cohomology-class, ring-unit, two-sided postcomposition/precomposition invertibility,
   and homotopy-category unit-monoid functoriality for `imageDenominatorCycle`, and
   connects translated isomorphisms with Yoneda cone acyclicity across all objects.
4. **Page Verdier Fractions, Source Fractions & Quotient Comparison
   (`PageVerdierQuotientComparisonPackage`):**
   Unifies `PageVerdierFractions`, `PageSourceFractions`, and `PageQuotientComparison`.
   Proves `jointConeGenerators ≤ denominatorCones`, constructs the full two-sided
   Ore/roof calculus (common denominators, roof addition, roof composition, torsion
   equivalence across variances, and ordinary-denominator isomorphism criteria), and
   delivers complete naturality, cone annihilation, roof preservation, and
   fullness/faithfulness characterizations for `geometricQuotientComparison`.
5. **Master Page-Verdier Fractions & Cone Unifying Assembly
   (`PageVerdierFractionsConeMasterPackage`):**
   Unifies all fourteen leaf modules into unconditional
   (`mkPageVerdierFractionsConeMasterPackage`), full localization-and-comparison
   (`FullPageVerdierFractionsConePackage`), and width-regularized
   (`master_widthRegularization_and_page_verdier_assembly`) end-to-end interfaces.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.PageVerdierFractionsConeAssembly

open CategoryTheory Pretriangulated Preadditive Limits Idempotents TauCeti MvPolynomial
open ExoticS4.Strict.LowerWidth
open scoped TensorProduct

/-!
## Section 1: Based Page Loops, Detection Page Sewing & Vacuum Wiring
-/

section BasedLoopsAndVacuumWiring

section BasedPageLoopsCalculus

variable {k : Type} [Field k] [CharZero k] {B : BarGroups} {pin : MatchedPin k B}

/-- Transporting the constant loop along a basing tail gives the identity element
in the handle-bar group `B.H i` (X l.1991–2004). -/
theorem basedLoop_read_refl (D : BasedPageLoops pin) (i : Fin 3) :
    D.read i (Path.refl (D.base i)) = 1 := by
  unfold BasedPageLoops.read
  have hhom : (((D.tail i).trans
      ((Path.refl (D.base i)).map (pin.marking i).splitting.surface.incl.continuous)).trans
      (D.tail i).symm).Homotopic (Path.refl (pin.marking i).bar.space.basepoint) := by
    have hmap : (Path.refl (D.base i)).map (pin.marking i).splitting.surface.incl.continuous =
        Path.refl _ := by
      ext t
      rfl
    rw [hmap]
    exact ((Path.Homotopic.trans_refl (D.tail i)).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_symm (D.tail i))
  rw [KnotBar.pathClass_eq hhom, KnotBar.pathClass_refl, map_one]

/-- Path-homotopic based page loops have identical handle-bar readings (X l.1991–2004). -/
theorem basedLoop_read_homotopic (D : BasedPageLoops pin) (i : Fin 3)
    {p q : Path (D.base i) (D.base i)} (h : p.Homotopic q) :
    D.read i p = D.read i q := by
  unfold BasedPageLoops.read
  let f := (pin.marking i).splitting.surface.incl
  obtain ⟨H⟩ := h
  have hmap : (p.map f.continuous).Homotopic (q.map f.continuous) :=
    ⟨{ toFun := fun x => f (H x)
       continuous_toFun := f.continuous.comp H.continuous
       map_zero_left := fun t => congrArg f (H.map_zero_left t)
       map_one_left := fun t => congrArg f (H.map_one_left t)
       prop' := fun t x hx => congrArg f (H.prop' t x hx) }⟩
  have hconj : (((D.tail i).trans (p.map f.continuous)).trans (D.tail i).symm).Homotopic
      (((D.tail i).trans (q.map f.continuous)).trans (D.tail i).symm) :=
    ((Path.Homotopic.refl (D.tail i)).hcomp hmap).hcomp (Path.Homotopic.refl _)
  rw [KnotBar.pathClass_eq hconj]

/-- Reading a concatenation of based page loops multiplies their handle-bar group
classes in path order (X l.1991–2004). -/
theorem basedLoop_read_trans (D : BasedPageLoops pin) (i : Fin 3)
    (p q : Path (D.base i) (D.base i)) :
    D.read i (p.trans q) = D.read i p * D.read i q := by
  unfold BasedPageLoops.read
  rw [← map_mul, ← KnotBar.pathClass_trans]
  apply congrArg (pin.marking i).bar.groupEquiv
  apply KnotBar.pathClass_eq
  let f := (pin.marking i).splitting.surface.incl.continuous
  have hmap : (p.trans q).map f = (p.map f).trans (q.map f) := Path.map_trans p q f
  rw [hmap]
  let t := D.tail i
  let mp := p.map f
  let mq := q.map f
  have h1 : ((t.trans (mp.trans mq)).trans t.symm).Homotopic
      (((t.trans mp).trans (Path.refl _)).trans (mq.trans t.symm)) := by
    have ha := (Path.Homotopic.trans_assoc t mp mq).symm
    have hb := (ha.hcomp (Path.Homotopic.refl t.symm)).trans
      (Path.Homotopic.trans_assoc (t.trans mp) mq t.symm)
    exact hb.trans (((Path.Homotopic.trans_refl (t.trans mp)).symm).hcomp
      (Path.Homotopic.refl (mq.trans t.symm)))
  have h2 : (((t.trans mp).trans (Path.refl _)).trans (mq.trans t.symm)).Homotopic
      (((t.trans mp).trans (t.symm.trans t)).trans (mq.trans t.symm)) :=
    (((Path.Homotopic.refl (t.trans mp)).hcomp (Path.Homotopic.symm_trans t).symm)).hcomp
      (Path.Homotopic.refl (mq.trans t.symm))
  have h3 : (((t.trans mp).trans (t.symm.trans t)).trans (mq.trans t.symm)).Homotopic
      (((t.trans mp).trans t.symm).trans ((t.trans mq).trans t.symm)) := by
    have ha := (Path.Homotopic.trans_assoc (t.trans mp) t.symm t).symm
    have hb := (ha.hcomp (Path.Homotopic.refl (mq.trans t.symm))).trans
      (Path.Homotopic.trans_assoc ((t.trans mp).trans t.symm) t (mq.trans t.symm))
    exact hb.trans ((Path.Homotopic.refl _).hcomp
      (Path.Homotopic.trans_assoc t mq t.symm).symm)
  exact (h1.trans h2).trans h3

/-- Reading the reversed based page loop inverts its handle-bar group class (X l.1991–2004). -/
theorem basedLoop_read_symm (D : BasedPageLoops pin) (i : Fin 3)
    (p : Path (D.base i) (D.base i)) :
    D.read i p.symm = (D.read i p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← basedLoop_read_trans]
  have h : (p.symm.trans p).Homotopic (Path.refl (D.base i)) := Path.Homotopic.symm_trans p
  exact (basedLoop_read_homotopic D i h).trans (basedLoop_read_refl D i)

/-- The constant based loop on any of the three Heegaard pages belongs to `D.Words`,
since `1 ∈ (B.incl i 0).range` (X l.1998–2004). -/
def basedLoopReflWord (D : BasedPageLoops pin) (i : Fin 3) : D.Words :=
  ⟨i, ⟨Path.refl (D.base i), Or.inr ⟨1, Or.inl ⟨0, one_mem _⟩, by
    rw [basedLoop_read_refl]⟩⟩⟩

/-- Every based loop on page 45 (`i = 2`) belongs unconditionally to `D.Words` (X l.1998–2003). -/
def basedLoopBar2Word (D : BasedPageLoops pin) (p : Path (D.base 2) (D.base 2)) : D.Words :=
  ⟨2, ⟨p, Or.inl rfl⟩⟩

/-- The pinned squared trace of any contractible based page word equals `4` (X l.2003–2024). -/
theorem basedLoop_atPin_of_read_eq_one (D : BasedPageLoops pin) (w : D.Words)
    (hw : D.read w.1 w.2.val = 1) :
    D.atPin w = 4 := by
  unfold BasedPageLoops.atPin
  rw [hw, map_one]
  change Characters.SL2.tr (1 : Matrix.SpecialLinearGroup (Fin 2) k) ^ 2 = 4
  rw [Characters.SL2.tr_one]
  norm_num

/-- In particular, the pinned squared trace of `basedLoopReflWord D i` equals `4`. -/
theorem basedLoop_atPin_reflWord (D : BasedPageLoops pin) (i : Fin 3) :
    D.atPin (basedLoopReflWord D i) = 4 :=
  basedLoop_atPin_of_read_eq_one D (basedLoopReflWord D i) (basedLoop_read_refl D i)

/-- Any contractible loop `KnotBar.pathClass w.2.val = 1` reads to `1` in `B.H w.1`
and therefore has `D.atPin w = 4`. -/
theorem basedLoop_atPin_of_pathClass_one (D : BasedPageLoops pin) (w : D.Words)
    (hw : KnotBar.pathClass w.2.val = 1) :
    D.atPin w = 4 := by
  apply basedLoop_atPin_of_read_eq_one D w
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w.2.val) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (D.base w.1))) :=
    MulOpposite.op_injective hw
  have hq : Path.Homotopic.Quotient.mk w.2.val =
      Path.Homotopic.Quotient.mk (Path.refl (D.base w.1)) :=
    congrArg FundamentalGroup.toPath h1
  have hhom : w.2.val.Homotopic (Path.refl (D.base w.1)) :=
    Path.Homotopic.Quotient.eq.mp hq
  exact (basedLoop_read_homotopic D w.1 hhom).trans (basedLoop_read_refl D w.1)

/-- Conjugate handle-bar readings yield identical pinned squared traces (X l.2003–2024). -/
theorem basedLoop_atPin_eq_of_isConj (D : BasedPageLoops pin) {i : Fin 3}
    {p q : Path (D.base i) (D.base i)}
    (hp : i = 2 ∨ ∃ u : B.H i,
      ((∃ j, u ∈ (B.incl i j).range) ∨ u = B.ext i ∨ u = (B.ext i)⁻¹) ∧ IsConj (D.read i p) u)
    (hq : i = 2 ∨ ∃ u : B.H i,
      ((∃ j, u ∈ (B.incl i j).range) ∨ u = B.ext i ∨ u = (B.ext i)⁻¹) ∧ IsConj (D.read i q) u)
    (hconj : IsConj (D.read i p) (D.read i q)) :
    D.atPin ⟨i, ⟨p, hp⟩⟩ = D.atPin ⟨i, ⟨q, hq⟩⟩ := by
  obtain ⟨c, hc⟩ := hconj
  unfold BasedPageLoops.atPin
  change Characters.SL2.tr (pin.ρ i (D.read i p)) ^ 2 =
    Characters.SL2.tr (pin.ρ i (D.read i q)) ^ 2
  have hqeq : D.read i q = (c : B.H i) * D.read i p * (c : B.H i)⁻¹ :=
    eq_mul_inv_of_mul_eq hc.symm
  have htr : Characters.SL2.tr (pin.ρ i (D.read i q)) =
      Characters.SL2.tr (pin.ρ i (D.read i p)) := by
    rw [hqeq, map_mul, map_mul, map_inv]
    exact Characters.SL2.tr_conj _ _
  rw [htr]

/-- Reversing a loop on page 45 preserves its pinned squared trace (since `tr(g⁻¹) = tr(g)` in
`SL₂`, X l.2003–2024). -/
theorem basedLoop_atPin_bar2_symm (D : BasedPageLoops pin) (p : Path (D.base 2) (D.base 2)) :
    D.atPin (basedLoopBar2Word D p.symm) = D.atPin (basedLoopBar2Word D p) := by
  unfold BasedPageLoops.atPin basedLoopBar2Word
  dsimp only
  rw [basedLoop_read_symm, map_inv]
  change Characters.SL2.tr (pin.ρ 2 (D.read 2 p))⁻¹ ^ 2 =
    Characters.SL2.tr (pin.ρ 2 (D.read 2 p)) ^ 2
  rw [Characters.SL2.tr_inv]

/-- A sum of two order-zero page variables belongs to `oneColorDenominators D.atPin`
precisely when the sum of their pinned squared traces is nonzero (F l.3124–3153). -/
theorem basedLoop_jointSum_mem_oneColorDenominators (D : BasedPageLoops pin)
    (w v : D.Words) (hne : D.atPin w + D.atPin v ≠ 0) :
    (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (D.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators D.atPin := by
  refine ⟨(isWeightedHomogeneous_X ℚ Prod.snd (w, (0 : ℤ))).add
    (isWeightedHomogeneous_X ℚ Prod.snd (v, (0 : ℤ))), ?_⟩
  rw [SweepAlgebra.mem_pinDenominators]
  change SweepAlgebra.oneColorPin D.atPin (X (w, (0 : ℤ)) + X (v, (0 : ℤ))) ≠ 0
  simpa [SweepAlgebra.oneColorPin] using hne

/-- Any nonzero rational constant belongs to `oneColorDenominators D.atPin`. -/
theorem basedLoop_const_mem_oneColorDenominators (D : BasedPageLoops pin)
    {r : ℚ} (hr : r ≠ 0) :
    (MvPolynomial.C r : MvPolynomial (D.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators D.atPin := by
  refine ⟨isWeightedHomogeneous_C Prod.snd r, ?_⟩
  rw [SweepAlgebra.mem_pinDenominators]
  change SweepAlgebra.oneColorPin D.atPin (MvPolynomial.C r) ≠ 0
  simp only [SweepAlgebra.oneColorPin, aeval_C, eq_ratCast]
  exact_mod_cast hr

end BasedPageLoopsCalculus

section PageFractionMapCalculus

variable {k : Type} [Field k] {R : Type} [CommRing R] {D : Submonoid R}
  {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {f : V →ₗ[k] W}

/-- Every denominator `d ∈ D` acts as a unit on `W` under `P.fractionAction` (F l.3148–3158). -/
theorem pageFraction_isUnit (P : PageFractionMap D f) (d : D) :
    IsUnit (P.fractionAction (algebraMap R (Localization D) d.val)) :=
  (IsLocalization.map_units (Localization D) d).map P.fractionAction

/-- Every denominator `d ∈ D` acts bijectively on `W` under `P.fractionAction` (F l.3148–3158). -/
theorem pageFraction_bijective (P : PageFractionMap D f) (d : D) :
    Function.Bijective (P.fractionAction (algebraMap R (Localization D) d.val)) :=
  (Module.End.isUnit_iff _).mp (pageFraction_isUnit P d)

/-- Any two ordinary operators in `P.ordinaryAction` commute (since `R` is commutative). -/
theorem pageFraction_ordinary_commute (P : PageFractionMap D f) (r s : R) :
    Commute (P.ordinaryAction r) (P.ordinaryAction s) :=
  (Commute.all r s).map P.ordinaryAction

/-- Any two localized operators in `P.fractionAction` commute. -/
theorem pageFraction_action_commute (P : PageFractionMap D f) (a b : Localization D) :
    Commute (P.fractionAction a) (P.fractionAction b) :=
  (Commute.all a b).map P.fractionAction

/-- Clearing the denominator of `IsLocalization.mk' (Localization D) r d` under `P.fractionAction`
recovers the numerator action `P.fractionAction (algebraMap R _ r)` (F l.3148–3158). -/
theorem pageFraction_mk_clear (P : PageFractionMap D f) (r : R) (d : D) (w : W) :
    P.fractionAction (algebraMap R (Localization D) d.val)
      (P.fractionAction (IsLocalization.mk' (Localization D) r d) w) =
      P.fractionAction (algebraMap R (Localization D) r) w := by
  have hm := congrArg P.fractionAction (IsLocalization.mk'_spec' (Localization D) r d)
  have h1 := congrArg (fun g : Module.End k W => g w) hm
  simpa only [map_mul, mul_apply_eq_comp] using h1

/-- Two elements of `V` have the same image under `f` iff some denominator `d ∈ D`
equalizes them under `P.ordinaryAction` (F l.3148–3158). -/
theorem pageFraction_eq_iff_torsion (P : PageFractionMap D f) (v₁ v₂ : V) :
    f v₁ = f v₂ ↔ ∃ d : D, P.ordinaryAction d.val v₁ = P.ordinaryAction d.val v₂ := by
  rw [← sub_eq_zero, ← map_sub, P.torsion]
  refine exists_congr fun d => ?_
  rw [map_sub, sub_eq_zero]

/-- The kernel of `f` consists precisely of `D`-torsion vectors for `P.ordinaryAction`. -/
theorem pageFraction_mem_ker_iff (P : PageFractionMap D f) (v : V) :
    v ∈ LinearMap.ker f ↔ ∃ d : D, P.ordinaryAction d.val v = 0 :=
  P.torsion v

/-- Common-denominator clearing for a pair of elements in `W`: one single denominator `d ∈ D`
simultaneously lifts both `w₁` and `w₂` into the range of `f` (F l.3148–3158). -/
theorem pageFraction_clear_pair (P : PageFractionMap D f) (w₁ w₂ : W) :
    ∃ (d : D) (v₁ v₂ : V),
      P.fractionAction (algebraMap R (Localization D) d.val) w₁ = f v₁ ∧
      P.fractionAction (algebraMap R (Localization D) d.val) w₂ = f v₂ := by
  obtain ⟨d₁, v₁, h₁⟩ := P.clearDenominator w₁
  obtain ⟨d₂, v₂, h₂⟩ := P.clearDenominator w₂
  refine ⟨d₁ * d₂, P.ordinaryAction d₂.val v₁, P.ordinaryAction d₁.val v₂, ?_, ?_⟩
  · calc
      P.fractionAction (algebraMap R (Localization D) (d₁ * d₂).val) w₁
          = P.fractionAction (algebraMap R (Localization D) d₂.val)
              (P.fractionAction (algebraMap R (Localization D) d₁.val) w₁) := by
            rw [Submonoid.coe_mul, mul_comm d₁.val d₂.val, map_mul, map_mul, mul_apply_eq_comp]
      _ = P.fractionAction (algebraMap R (Localization D) d₂.val) (f v₁) := by rw [h₁]
      _ = f (P.ordinaryAction d₂.val v₁) := P.commute d₂.val v₁
  · calc
      P.fractionAction (algebraMap R (Localization D) (d₁ * d₂).val) w₂
          = P.fractionAction (algebraMap R (Localization D) d₁.val)
              (P.fractionAction (algebraMap R (Localization D) d₂.val) w₂) := by
            rw [Submonoid.coe_mul, map_mul, map_mul, mul_apply_eq_comp]
      _ = P.fractionAction (algebraMap R (Localization D) d₁.val) (f v₂) := by rw [h₂]
      _ = f (P.ordinaryAction d₁.val v₂) := P.commute d₁.val v₂

/-- Common-denominator clearing for any finite set of elements in `W` (F l.3148–3158). -/
theorem pageFraction_clear_finset {ι : Type*} (P : PageFractionMap D f)
    (s : Finset ι) (w : ι → W) :
    ∃ d : D, ∀ i ∈ s, ∃ v : V,
      P.fractionAction (algebraMap R (Localization D) d.val) (w i) = f v := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a t ha ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    obtain ⟨d₂, v₂, hv₂⟩ := P.clearDenominator (w a)
    refine ⟨d₁ * d₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · refine ⟨P.ordinaryAction d₁.val v₂, ?_⟩
      calc
        P.fractionAction (algebraMap R (Localization D) (d₁ * d₂).val) (w i)
            = P.fractionAction (algebraMap R (Localization D) d₁.val)
                (P.fractionAction (algebraMap R (Localization D) d₂.val) (w i)) := by
              rw [Submonoid.coe_mul, map_mul, map_mul, mul_apply_eq_comp]
        _ = P.fractionAction (algebraMap R (Localization D) d₁.val) (f v₂) := by rw [hv₂]
        _ = f (P.ordinaryAction d₁.val v₂) := P.commute d₁.val v₂
    · obtain ⟨v₁, hv₁⟩ := hd₁ i hit
      refine ⟨P.ordinaryAction d₂.val v₁, ?_⟩
      calc
        P.fractionAction (algebraMap R (Localization D) (d₁ * d₂).val) (w i)
            = P.fractionAction (algebraMap R (Localization D) d₂.val)
                (P.fractionAction (algebraMap R (Localization D) d₁.val) (w i)) := by
              rw [Submonoid.coe_mul, mul_comm d₁.val d₂.val, map_mul, map_mul, mul_apply_eq_comp]
        _ = P.fractionAction (algebraMap R (Localization D) d₂.val) (f v₁) := by rw [hv₁]
        _ = f (P.ordinaryAction d₂.val v₁) := P.commute d₂.val v₁

/-- **Uniqueness of equivariant lifts out of a `PageFractionMap`** (F l.3148–3158):
two `k`-linear maps `g₁, g₂ : W →ₗ[k] U` intertwining `P.fractionAction` with a denominator-regular
`R`-action `ρ` on `U` that agree on the range of `f` are identical on all of `W`. -/
theorem pageFraction_lift_unique (P : PageFractionMap D f) {U : Type*}
    [AddCommGroup U] [Module k U] (ρ : R →+* Module.End k U)
    (hreg : ∀ d : D, Function.Injective (ρ d.val))
    {g₁ g₂ : W →ₗ[k] U}
    (hg₁ : ∀ r w, ρ r (g₁ w) = g₁ (P.fractionAction (algebraMap R (Localization D) r) w))
    (hg₂ : ∀ r w, ρ r (g₂ w) = g₂ (P.fractionAction (algebraMap R (Localization D) r) w))
    (hagree : ∀ v, g₁ (f v) = g₂ (f v)) :
    g₁ = g₂ := by
  apply LinearMap.ext
  intro w
  obtain ⟨d, v, hdv⟩ := P.clearDenominator w
  apply hreg d
  rw [hg₁ d.val w, hg₂ d.val w, hdv, hagree v]

/-- **Universal property of `PageFractionMap`**: any `R`-equivariant `k`-linear map
`g : V →ₗ[k] U` into a `k`-module `U` where every `d ∈ D` acts as a unit factors uniquely
through `f : V →ₗ[k] W` as a `k`-linear map intertwining `P.fractionAction` and `ρ`
(F l.3148–3158). -/
theorem pageFraction_existsUnique_lift (P : PageFractionMap D f) {U : Type*}
    [AddCommGroup U] [Module k U] (ρ : R →+* Module.End k U)
    (hunit : ∀ d : D, IsUnit (ρ d.val))
    (g : V →ₗ[k] U) (hg : ∀ r v, ρ r (g v) = g (P.ordinaryAction r v)) :
    ∃! G : W →ₗ[k] U,
      (∀ v, G (f v) = g v) ∧
      (∀ r w, ρ r (G w) = G (P.fractionAction (algebraMap R (Localization D) r) w)) := by
  let invD (d : D) : Module.End k U := ↑(hunit d).unit⁻¹
  have hinv_left (d : D) (u : U) : invD d (ρ d.val u) = u := by
    have h : ((↑(hunit d).unit⁻¹ : Module.End k U) * (hunit d).unit) u = (1 : Module.End k U) u :=
      congrArg (fun φ : Module.End k U => φ u) (Units.inv_mul (hunit d).unit)
    simpa only [invD, mul_apply_eq_comp, (hunit d).unit_spec, one_apply_eq_self] using h
  have hinv_right (d : D) (u : U) : ρ d.val (invD d u) = u := by
    have h : ((hunit d).unit * (↑(hunit d).unit⁻¹ : Module.End k U)) u = (1 : Module.End k U) u :=
      congrArg (fun φ : Module.End k U => φ u) (Units.mul_inv (hunit d).unit)
    simpa only [invD, mul_apply_eq_comp, (hunit d).unit_spec, one_apply_eq_self] using h
  have hreg (d : D) : Function.Injective (ρ d.val) :=
    ((Module.End.isUnit_iff _).mp (hunit d)).injective
  have hwell : ∀ (w : W) (d₁ d₂ : D) (v₁ v₂ : V),
      P.fractionAction (algebraMap R (Localization D) d₁.val) w = f v₁ →
      P.fractionAction (algebraMap R (Localization D) d₂.val) w = f v₂ →
      invD d₁ (g v₁) = invD d₂ (g v₂) := by
    intro w d₁ d₂ v₁ v₂ h₁ h₂
    have hfeq : f (P.ordinaryAction d₂.val v₁) = f (P.ordinaryAction d₁.val v₂) := by
      rw [← P.commute d₂.val v₁, ← P.commute d₁.val v₂, ← h₁, ← h₂]
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, mul_comm]
    obtain ⟨d₃, hd₃⟩ := (pageFraction_eq_iff_torsion P _ _).mp hfeq
    apply hreg (d₃ * d₁ * d₂)
    have hL : ρ (d₃ * d₁ * d₂).val (invD d₁ (g v₁)) =
        g (P.ordinaryAction d₃.val (P.ordinaryAction d₂.val v₁)) := by
      have hcomm : ρ (d₃ * d₁ * d₂).val = ρ d₃.val * ρ d₂.val * ρ d₁.val := by
        simp only [Submonoid.coe_mul, map_mul]
        rw [mul_assoc (ρ d₃.val) (ρ d₁.val) (ρ d₂.val),
          ((Commute.all d₁.val d₂.val).map ρ).eq, ← mul_assoc]
      rw [hcomm, mul_apply_eq_comp, mul_apply_eq_comp, hinv_right d₁, hg d₂.val v₁, hg d₃.val]
    have hR : ρ (d₃ * d₁ * d₂).val (invD d₂ (g v₂)) =
        g (P.ordinaryAction d₃.val (P.ordinaryAction d₁.val v₂)) := by
      have hcomm : ρ (d₃ * d₁ * d₂).val = ρ d₃.val * ρ d₁.val * ρ d₂.val := by
        simp only [Submonoid.coe_mul, map_mul]
      rw [hcomm, mul_apply_eq_comp, mul_apply_eq_comp, hinv_right d₂, hg d₁.val v₂, hg d₃.val]
    rw [hL, hR, hd₃]
  let toFun : W → U := fun w =>
    invD (P.clearDenominator w).choose (g (P.clearDenominator w).choose_spec.choose)
  have hval : ∀ (w : W) (d : D) (v : V),
      P.fractionAction (algebraMap R (Localization D) d.val) w = f v →
      toFun w = invD d (g v) := fun w d v hdv =>
    hwell w _ d _ v (P.clearDenominator w).choose_spec.choose_spec hdv
  let G : W →ₗ[k] U :=
    { toFun := toFun
      map_add' := fun w₁ w₂ => by
        obtain ⟨d, v₁, v₂, h₁, h₂⟩ := pageFraction_clear_pair P w₁ w₂
        have hsum : P.fractionAction (algebraMap R (Localization D) d.val) (w₁ + w₂) =
            f (v₁ + v₂) := by
          rw [map_add, h₁, h₂, map_add]
        rw [hval (w₁ + w₂) d (v₁ + v₂) hsum, hval w₁ d v₁ h₁, hval w₂ d v₂ h₂, map_add, map_add]
      map_smul' := fun c w => by
        obtain ⟨d, v, hv⟩ := P.clearDenominator w
        have hsm : P.fractionAction (algebraMap R (Localization D) d.val) (c • w) =
            f (c • v) := by
          rw [map_smul, hv, map_smul]
        rw [hval (c • w) d (c • v) hsm, hval w d v hv, map_smul, map_smul]
        rfl }
  have hGf : ∀ v, G (f v) = g v := fun v => by
    have h1 : P.fractionAction (algebraMap R (Localization D) (1 : D).val) (f v) = f v := by
      simp
    change toFun (f v) = g v
    rw [hval (f v) 1 v h1]
    apply hreg 1
    rw [hinv_right 1]
    simp
  have hGr : ∀ r w, ρ r (G w) = G (P.fractionAction (algebraMap R (Localization D) r) w) := by
    intro r w
    obtain ⟨d, v, hdv⟩ := P.clearDenominator w
    have hrw : P.fractionAction (algebraMap R (Localization D) d.val)
        (P.fractionAction (algebraMap R (Localization D) r) w) =
        f (P.ordinaryAction r v) := by
      rw [← mul_apply_eq_comp, (pageFraction_action_commute P _ _).eq,
        mul_apply_eq_comp, hdv, P.commute]
    change ρ r (toFun w) = toFun (P.fractionAction (algebraMap R (Localization D) r) w)
    rw [hval w d v hdv, hval _ d (P.ordinaryAction r v) hrw]
    apply hreg d
    rw [hinv_right d, ← mul_apply_eq_comp, ((Commute.all d.val r).map ρ).eq,
      mul_apply_eq_comp, hinv_right d, hg r v]
  exact ⟨G, ⟨hGf, hGr⟩, fun G' ⟨hG'f, hG'r⟩ =>
    pageFraction_lift_unique P ρ hreg hG'r hGr fun v => (hG'f v).trans (hGf v).symm⟩

/-- **Uniqueness of commuting localized actions**: if `ψ : Localization D →+* Module.End k W`
agrees with `P.ordinaryAction` on `im(f)` and commutes with `P.fractionAction` on denominators,
then `ψ = P.fractionAction`. -/
theorem pageFraction_action_unique_of_commute (P : PageFractionMap D f)
    (ψ : Localization D →+* Module.End k W)
    (hψ : ∀ r v, ψ (algebraMap R (Localization D) r) (f v) = f (P.ordinaryAction r v))
    (hcomm : ∀ (r : R) (d : D),
      Commute (ψ (algebraMap R (Localization D) r))
        (P.fractionAction (algebraMap R (Localization D) d.val))) :
    ψ = P.fractionAction := by
  have hR : ∀ r : R, ψ (algebraMap R (Localization D) r) =
      P.fractionAction (algebraMap R (Localization D) r) := by
    intro r
    apply LinearMap.ext
    intro w
    obtain ⟨d, v, hdv⟩ := P.clearDenominator w
    apply (pageFraction_bijective P d).injective
    calc
      P.fractionAction (algebraMap R (Localization D) d.val)
          (ψ (algebraMap R (Localization D) r) w)
          = ψ (algebraMap R (Localization D) r)
              (P.fractionAction (algebraMap R (Localization D) d.val) w) := by
            rw [← mul_apply_eq_comp, (hcomm r d).symm.eq, mul_apply_eq_comp]
      _ = ψ (algebraMap R (Localization D) r) (f v) := by rw [hdv]
      _ = f (P.ordinaryAction r v) := hψ r v
      _ = P.fractionAction (algebraMap R (Localization D) r) (f v) := (P.commute r v).symm
      _ = P.fractionAction (algebraMap R (Localization D) r)
            (P.fractionAction (algebraMap R (Localization D) d.val) w) := by rw [hdv]
      _ = P.fractionAction (algebraMap R (Localization D) d.val)
            (P.fractionAction (algebraMap R (Localization D) r) w) := by
            rw [← mul_apply_eq_comp, (pageFraction_action_commute P _ _).eq, mul_apply_eq_comp]
  exact IsLocalization.ringHom_ext D (RingHom.ext hR)

end PageFractionMapCalculus

section VacuumJointConeWiring

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin}

/-- Every power of `pin.jointTest` acts as a unit on left-cap cohomology `(S.Kmod.obj S.pt).H`
via `Q.leftAction` (F l.3155–3163, X l.3161–3170). -/
theorem jointVacuumCone_leftAction_isUnit (Q : S.JointVacuumCone)
    (d : Submonoid.powers pin.jointTest) :
    IsUnit (Q.leftAction (algebraMap _ pin.jointFractions d.val)) :=
  (IsLocalization.map_units pin.jointFractions d).map Q.leftAction

/-- Every power of `pin.jointTest` acts as a unit on right-cap cohomology `(S.N.obj S.pt).H`
via `Q.rightAction` (F l.3155–3163, X l.3161–3170). -/
theorem jointVacuumCone_rightAction_isUnit (Q : S.JointVacuumCone)
    (d : Submonoid.powers pin.jointTest) :
    IsUnit (Q.rightAction (algebraMap _ pin.jointFractions d.val)) :=
  (IsLocalization.map_units pin.jointFractions d).map Q.rightAction

/-- Explicit two-sided inverse equations for `pin.jointTest` on left-cap cohomology
`(S.Kmod.obj S.pt).H` (F l.3155–3163). -/
theorem jointVacuumCone_leftAction_inv_spec (Q : S.JointVacuumCone) :
    let d : Submonoid.powers pin.jointTest := ⟨_, Submonoid.mem_powers _⟩
    let fwd := Q.leftAction (algebraMap _ pin.jointFractions pin.jointTest)
    let inv := Q.leftAction (IsLocalization.mk' pin.jointFractions 1 d)
    inv * fwd = 1 ∧ fwd * inv = 1 := by
  intro d fwd inv
  have h1 : inv * fwd = 1 := by
    change Q.leftAction (IsLocalization.mk' pin.jointFractions 1 d) *
        Q.leftAction (algebraMap _ pin.jointFractions d.val) = 1
    rw [← map_mul, IsLocalization.mk'_spec, map_one, map_one]
  have h2 : fwd * inv = 1 := by
    rw [((Commute.all _ _).map Q.leftAction).eq]
    exact h1
  exact ⟨h1, h2⟩

/-- Explicit two-sided inverse equations for `pin.jointTest` on right-cap cohomology
`(S.N.obj S.pt).H` (F l.3155–3163). -/
theorem jointVacuumCone_rightAction_inv_spec (Q : S.JointVacuumCone) :
    let d : Submonoid.powers pin.jointTest := ⟨_, Submonoid.mem_powers _⟩
    let fwd := Q.rightAction (algebraMap _ pin.jointFractions pin.jointTest)
    let inv := Q.rightAction (IsLocalization.mk' pin.jointFractions 1 d)
    inv * fwd = 1 ∧ fwd * inv = 1 := by
  intro d fwd inv
  have h1 : inv * fwd = 1 := by
    change Q.rightAction (IsLocalization.mk' pin.jointFractions 1 d) *
        Q.rightAction (algebraMap _ pin.jointFractions d.val) = 1
    rw [← map_mul, IsLocalization.mk'_spec, map_one, map_one]
  have h2 : fwd * inv = 1 := by
    rw [((Commute.all _ _).map Q.rightAction).eq]
    exact h1
  exact ⟨h1, h2⟩

/-- Combining `VacuumSweepCone.jointVacuumConeOfAcyclic` with `VacuumJointFractions`:
acyclic `S.jointRepresentableCone.obj S.pt` identifies the postcomposition action of
`S.jointImageCycle` with `Q.coefficients (algebraMap _ _ pin.jointTest)` and makes
`pin.jointTest` invertible on `S.R`, `S.Kmod`, and `S.N` simultaneously
(F l.3151–3164, X l.3161–3170). -/
theorem jointVacuumCone_ofAcyclic_postComp_and_caps
    (h : (S.jointRepresentableCone.obj S.pt).Acyclic) :
    let Q := S.jointVacuumConeOfAcyclic h
    let d : Submonoid.powers pin.jointTest := ⟨_, Submonoid.mem_powers _⟩
    (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH =
      Q.coefficients (algebraMap _ pin.jointFractions pin.jointTest) ∧
    IsUnit (Q.coefficients (algebraMap _ pin.jointFractions pin.jointTest)) ∧
    IsUnit (Q.leftAction (algebraMap _ pin.jointFractions d.val)) ∧
    IsUnit (Q.rightAction (algebraMap _ pin.jointFractions d.val)) := by
  intro Q d
  let := DGCat.cohEndRing S.R S.pt
  have hpost : (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH =
      Q.coefficients (algebraMap _ pin.jointFractions pin.jointTest) := by
    rw [Q.extends_action, ← S.lmul_vacuumPolynomialClass]
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
    rw [GComplex.Hom.mapH_cls, ← S.jointImageCycle_class]
    change _ = (S.R.Hom S.pt S.pt).cls S.jointImageCycle.val.val S.jointImageCycle.val.property *
      (S.R.Hom S.pt S.pt).cls y hy
    rw [DGCat.cohEnd_mul]
    exact ((S.R.comp S.pt S.pt S.pt).mapH₂_cls S.jointImageCycle.val.property hy).symm
  exact ⟨hpost,
    (IsLocalization.map_units pin.jointFractions d).map Q.coefficients,
    jointVacuumCone_leftAction_isUnit Q d,
    jointVacuumCone_rightAction_isUnit Q d⟩

/-- Combining `VacuumSewingWiring.jointVacuumConeOfUnitSubLocallyNilpotent` with
`VacuumJointFractions` and `VacuumSweepCone`: a commuting locally nilpotent perturbation
of a unit on `H*(S.R.Hom S.pt S.pt)` simultaneously forces acyclicity of
`S.jointRepresentableCone.obj S.pt` and unit actions on the vacuum and both caps
(F l.3151–3164, X l.3161–3170). -/
theorem jointVacuumCone_ofUnitSubNil_cap_units (S : VacuumSewing G K pin)
    (u : (Module.End k (S.R.Hom S.pt S.pt).H)ˣ)
    (N : Module.End k (S.R.Hom S.pt S.pt).H)
    (hcomm : Commute (u : Module.End k (S.R.Hom S.pt S.pt).H) N)
    (hN : ∀ ξ : (S.R.Hom S.pt S.pt).H, ∃ n : ℕ, (N ^ n) ξ = 0)
    (heq : (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH = (u : Module.End k (S.R.Hom S.pt S.pt).H) - N) :
    let Q := S.jointVacuumConeOfUnitSubLocallyNilpotent u N hcomm hN heq
    let d : Submonoid.powers pin.jointTest := ⟨_, Submonoid.mem_powers _⟩
    (S.jointRepresentableCone.obj S.pt).Acyclic ∧
    IsUnit (Q.coefficients (algebraMap _ pin.jointFractions d.val)) ∧
    IsUnit (Q.leftAction (algebraMap _ pin.jointFractions d.val)) ∧
    IsUnit (Q.rightAction (algebraMap _ pin.jointFractions d.val)) := by
  intro Q d
  refine ⟨Q.acyclic,
    (IsLocalization.map_units pin.jointFractions d).map Q.coefficients,
    jointVacuumCone_leftAction_isUnit Q d,
    jointVacuumCone_rightAction_isUnit Q d⟩

/-- **Cross-leaf bridge between `VacuumSewingWiring.vacRankTwoTrace`, `VacuumSweepCone`,
and `VacuumJointFractions`** (F l.2468, 3151–3153, X l.2002–2024, 3161–3170):
lifting the two marked cuff words `pin.jointCuff` and `pin.jointCuffSquare` along
`S.sweeps.proj`, the cohomology class of `S.jointImageCycle` (equivalently
`S.vacuumPolynomialClass pin.jointTest`) equals the `S.locEnd`-image of the sum of
their `vacRankTwoTrace` paired traces. -/
theorem vacuum_jointTest_class_eq_pairedTrace_sum (S : VacuumSewing G K pin) :
    ∃ g₁ g₂ : S.sweeps.Lift,
      S.sweeps.proj g₁ = S.extWord 2 pin.jointCuff.2.val ∧
      S.sweeps.proj g₂ = S.extWord 2 pin.jointCuffSquare.2.val ∧
      (S.R.Hom S.pt S.pt).cls S.jointImageCycle.val.val S.jointImageCycle.val.property =
        S.locEnd.mapH
          ((S.sweeps.vacRankTwoTrace.pairedTrace g₁).val +
            (S.sweeps.vacRankTwoTrace.pairedTrace g₂).val) ∧
      S.vacuumPolynomialClass pin.jointTest =
        S.locEnd.mapH
          ((S.sweeps.vacRankTwoTrace.pairedTrace g₁).val +
            (S.sweeps.vacRankTwoTrace.pairedTrace g₂).val) := by
  obtain ⟨g₁, hg₁⟩ := S.sweeps.proj_surjective (S.extWord 2 pin.jointCuff.2.val)
  obtain ⟨g₂, hg₂⟩ := S.sweeps.proj_surjective (S.extWord 2 pin.jointCuffSquare.2.val)
  have hp₁ : (S.sweeps.vacRankTwoTrace.pairedTrace g₁).val =
      S.sweeps.vacuumCoeff (S.extWord 2 pin.jointCuff.2.val) 0 := by
    rw [S.sweeps.vacRankTwoTrace_pairedTrace_val g₁, hg₁]
  have hp₂ : (S.sweeps.vacRankTwoTrace.pairedTrace g₂).val =
      S.sweeps.vacuumCoeff (S.extWord 2 pin.jointCuffSquare.2.val) 0 := by
    rw [S.sweeps.vacRankTwoTrace_pairedTrace_val g₂, hg₂]
  have hpoly : S.vacuumPolynomialClass pin.jointTest =
      S.locEnd.mapH ((S.sweeps.vacRankTwoTrace.pairedTrace g₁).val +
        (S.sweeps.vacRankTwoTrace.pairedTrace g₂).val) := by
    rw [hp₁, hp₂]
    exact S.jointTest_class
  exact ⟨g₁, g₂, hg₁, hg₂, S.jointImageCycle_class.trans hpoly, hpoly⟩

/-- **Cross-leaf bridge between `DetectionPageSewing.sweeps` and `VacuumSewingWiring`**:
every one of the three page sweep theories `C.sweeps i` carries a canonical rank-two
vacuum trace `vacRankTwoTrace` whose paired trace recovers its order-zero vacuum
coefficients and in which `2` is regular. -/
theorem pageSweeps_vacRankTwoTrace_compat {loops : BasedPageLoops pin}
    {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts) (i : Fin 3) :
    (∀ g : (C.sweeps i).Lift,
      ((C.sweeps i).vacRankTwoTrace.pairedTrace g).val =
        (C.sweeps i).vacuumCoeff ((C.sweeps i).proj g) 0) ∧
    (∀ x : SweepTheory.VacTraceRing (C.sweeps i), 2 * x = 0 → x = 0) :=
  ⟨(C.sweeps i).vacRankTwoTrace_pairedTrace_val, (C.sweeps i).vacTraceRing_two_regular⟩

/-- **Cross-leaf cap-pair, exterior-empty, and cleaved-torus transport**:
unifies `CapLift.exterior_empty`, `DetectionPageSewing.marked_pair`, and
`VacuumSewingWiring.sweepPackage.torus_to_clv` for every filling index `j : ℕ`
(X l.8160–8173). -/
theorem detection_markedPair_exteriorEmpty_toClv {loops : BasedPageLoops pin}
    {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts) (j : ℕ) :
    ((CutTangle.ofFilling (lifts j).transverse (lifts j).lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling (lifts j).transverse (lifts j).lift).lift.path (t, x) =
        S.eval.thom.zero) ∧
    (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
        (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift) =
      S.zeroIncl.mapH (S.torusZero j)) ∧
    (S.toClv (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg) :=
  ⟨(lifts j).exterior_empty, C.marked_pair j, S.sweepPackage.torus_to_clv j⟩

/-- **Section 1 Unifying Package (`BasedLoopsVacuumWiringPackage`)**:
bundles `BasedPageLoops`, `DetectionPageSewing`, `VacuumJointFractions`, `VacuumSweepCone`,
and `VacuumSewingWiring` into a single coherent interface. -/
structure BasedLoopsVacuumWiringPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (C : DetectionPageSewing S loops lifts) where
  /-- Unified `SweepAlgebra` wiring package on the underlying `VacuumSewing`. -/
  sweepPkg : VacuumSewing.VacuumSewingSweepPackage S
  /-- Contractible page loops read to `1` and evaluate to `4` at the pin. -/
  refl_read_and_pin : ∀ i : Fin 3,
    loops.read i (Path.refl (loops.base i)) = 1 ∧
      loops.atPin (basedLoopReflWord loops i) = 4
  /-- Every admitted rational denominator acts as a unit on every page tuple. -/
  pinned_units : ∀ (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin),
    IsUnit (C.coefficients a (algebraMap _ _ d.val))
  /-- Target and source fraction maps are invertible on every admitted denominator. -/
  hom_fraction_bijective : ∀ (a b : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin),
    Function.Bijective ((C.targetFractions a b).fractionAction (algebraMap _ _ d.val)) ∧
    Function.Bijective ((C.sourceFractions a b).fractionAction (algebraMap _ _ d.val))
  /-- Joint vacuum test membership and distinctness from individual shifts. -/
  jointTest_spec :
    pin.jointTest ∈ SweepAlgebra.oneColorDenominators (VacuumSewing.externalPinValues pin) ∧
    pin.jointCuff ≠ pin.jointCuffSquare
  /-- `S.jointImageCycle` represents `S.vacuumPolynomialClass pin.jointTest` and matches
  the paired `vacRankTwoTrace` sum. -/
  jointCycle_matches_trace :
    ∃ g₁ g₂ : S.sweeps.Lift,
      S.sweeps.proj g₁ = S.extWord 2 pin.jointCuff.2.val ∧
      S.sweeps.proj g₂ = S.extWord 2 pin.jointCuffSquare.2.val ∧
      (S.R.Hom S.pt S.pt).cls S.jointImageCycle.val.val S.jointImageCycle.val.property =
        S.locEnd.mapH
          ((S.sweeps.vacRankTwoTrace.pairedTrace g₁).val +
            (S.sweeps.vacRankTwoTrace.pairedTrace g₂).val)
  /-- Each page sweep theory carries a regular characteristic-zero rank-two vacuum trace. -/
  page_traces : ∀ i : Fin 3,
    (∀ g : (C.sweeps i).Lift,
      ((C.sweeps i).vacRankTwoTrace.pairedTrace g).val =
        (C.sweeps i).vacuumCoeff ((C.sweeps i).proj g) 0) ∧
    (∀ x : SweepTheory.VacTraceRing (C.sweeps i), 2 * x = 0 → x = 0)
  /-- Cap-lift exterior emptiness, marked pair transport, and cleaved torus transport. -/
  cap_transport : ∀ j : ℕ,
    ((CutTangle.ofFilling (lifts j).transverse (lifts j).lift).lift.tube = ∅ ∧
      ∀ t x, (CutTangle.ofFilling (lifts j).transverse (lifts j).lift).lift.path (t, x) =
        S.eval.thom.zero) ∧
    (((C.loc.pushBarTensor C.posMap C.negMap).comp C.refineCut).mapH
        (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift) =
      S.zeroIncl.mapH (S.torusZero j)) ∧
    (S.toClv (S.eval.torusClass (K.cap 0) j) =
      DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
        S.kO_closed S.kO_deg)

/-- Canonical constructor of `BasedLoopsVacuumWiringPackage` requiring no extra assumptions
beyond `C : DetectionPageSewing S loops lifts`. -/
def mkBasedLoopsVacuumWiringPackage {loops : BasedPageLoops pin}
    {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts) :
    BasedLoopsVacuumWiringPackage S loops lifts C where
  sweepPkg := S.sweepPackage
  refl_read_and_pin i := ⟨basedLoop_read_refl loops i, basedLoop_atPin_reflWord loops i⟩
  pinned_units := C.pinned
  hom_fraction_bijective a b d :=
    ⟨pageFraction_bijective (C.targetFractions a b) d,
     pageFraction_bijective (C.sourceFractions a b) d⟩
  jointTest_spec := ⟨pin.jointTest_mem, pin.jointCuff_ne_square⟩
  jointCycle_matches_trace :=
    let ⟨g₁, g₂, h₁, h₂, hcls, _⟩ := vacuum_jointTest_class_eq_pairedTrace_sum S
    ⟨g₁, g₂, h₁, h₂, hcls⟩
  page_traces := pageSweeps_vacRankTwoTrace_compat C
  cap_transport := detection_markedPair_exteriorEmpty_toClv C

/-- **Enhanced Section 1 Package with `JointVacuumCone`**: adds vacuum and two-cap
invertibility of `pin.jointTest` to `BasedLoopsVacuumWiringPackage`. -/
structure JointConeVacuumWiringPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (C : DetectionPageSewing S loops lifts) extends
    BasedLoopsVacuumWiringPackage S loops lifts C where
  /-- The joint vacuum cone witness on `S.R`. -/
  jointCone : S.JointVacuumCone
  /-- Invertibility of `pin.jointTest` in the vacuum cohomology ring. -/
  jointTest_unit_ring :
    let := DGCat.cohEndRing S.R S.pt
    IsUnit (S.vacuumPolynomialClass pin.jointTest)
  /-- Invertibility of `pin.jointTest` on left-cap cohomology. -/
  jointTest_unit_left :
    IsUnit (jointCone.leftAction (algebraMap _ pin.jointFractions pin.jointTest))
  /-- Invertibility of `pin.jointTest` on right-cap cohomology. -/
  jointTest_unit_right :
    IsUnit (jointCone.rightAction (algebraMap _ pin.jointFractions pin.jointTest))

/-- Canonical constructor of `JointConeVacuumWiringPackage` from `C` and `Q : S.JointVacuumCone`. -/
def mkJointConeVacuumWiringPackage {loops : BasedPageLoops pin}
    {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)
    (Q : S.JointVacuumCone) :
    JointConeVacuumWiringPackage S loops lifts C where
  toBasedLoopsVacuumWiringPackage := mkBasedLoopsVacuumWiringPackage C
  jointCone := Q
  jointTest_unit_ring := Q.isUnit
  jointTest_unit_left :=
    jointVacuumCone_leftAction_isUnit Q ⟨pin.jointTest, Submonoid.mem_powers _⟩
  jointTest_unit_right :=
    jointVacuumCone_rightAction_isUnit Q ⟨pin.jointTest, Submonoid.mem_powers _⟩

end VacuumJointConeWiring

end BasedLoopsAndVacuumWiring

/-!
## Section 2: Page Vacuum Cone, Placed End Actions & Page Verdier Cone
-/

section PageConePlacedVerdier

section ZeroCycleCalculus

variable {k : Type} [Field k]

/-- The cohomology class of a `GComplex.ZeroCycle` in `A.H`. -/
def zeroCycleCls {A : GComplex k} (z : A.ZeroCycle) : A.H :=
  A.cls z.val.val z.val.property

/-- The zero `ZeroCycle` on any bigraded complex `A`. -/
def zeroCycleZero (A : GComplex k) : A.ZeroCycle :=
  ⟨⟨0, map_zero A.d⟩, (A.deg 0 0).zero_mem⟩

/-- Sum of two `ZeroCycle`s on `A`. -/
def zeroCycleAdd {A : GComplex k} (x y : A.ZeroCycle) : A.ZeroCycle :=
  ⟨x.val + y.val, (A.deg 0 0).add_mem x.property y.property⟩

/-- Negation of a `ZeroCycle` on `A`. -/
def zeroCycleNeg {A : GComplex k} (x : A.ZeroCycle) : A.ZeroCycle :=
  ⟨-x.val, (A.deg 0 0).neg_mem x.property⟩

/-- Difference of two `ZeroCycle`s on `A`. -/
def zeroCycleSub {A : GComplex k} (x y : A.ZeroCycle) : A.ZeroCycle :=
  ⟨x.val - y.val, (A.deg 0 0).sub_mem x.property y.property⟩

/-- Scalar multiple of a `ZeroCycle` on `A`. -/
def zeroCycleSmul {A : GComplex k} (c : k) (x : A.ZeroCycle) : A.ZeroCycle :=
  ⟨c • x.val, (A.deg 0 0).smul_mem c x.property⟩

/-- The cohomology class of `zeroCycleZero A` is `0`. -/
theorem zeroCycleCls_zero (A : GComplex k) : zeroCycleCls (zeroCycleZero A) = 0 :=
  Submodule.Quotient.mk_zero _

/-- The cohomology class of `zeroCycleAdd x y` is the sum of their classes. -/
theorem zeroCycleCls_add {A : GComplex k} (x y : A.ZeroCycle) :
    zeroCycleCls (zeroCycleAdd x y) = zeroCycleCls x + zeroCycleCls y :=
  GComplex.cls_add' x.val.val y.val.val x.val.property y.val.property

/-- The cohomology class of `zeroCycleNeg x` is the negation of its class. -/
theorem zeroCycleCls_neg {A : GComplex k} (x : A.ZeroCycle) :
    zeroCycleCls (zeroCycleNeg x) = -zeroCycleCls x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← zeroCycleCls_add]
  have hz : zeroCycleAdd (zeroCycleNeg x) x = zeroCycleZero A := by
    apply Subtype.ext
    apply Subtype.ext
    exact neg_add_cancel x.val.val
  rw [hz]
  exact zeroCycleCls_zero A

/-- The cohomology class of `zeroCycleSub x y` is the difference of their classes. -/
theorem zeroCycleCls_sub {A : GComplex k} (x y : A.ZeroCycle) :
    zeroCycleCls (zeroCycleSub x y) = zeroCycleCls x - zeroCycleCls y := by
  have heq : zeroCycleSub x y = zeroCycleAdd x (zeroCycleNeg y) := by
    apply Subtype.ext
    apply Subtype.ext
    exact sub_eq_add_neg x.val.val y.val.val
  rw [heq, zeroCycleCls_add, zeroCycleCls_neg, sub_eq_add_neg]

/-- The cohomology class of `zeroCycleSmul c x` scales its class by `c`. -/
theorem zeroCycleCls_smul {A : GComplex k} (c : k) (x : A.ZeroCycle) :
    zeroCycleCls (zeroCycleSmul c x) = c • zeroCycleCls x :=
  GComplex.cls_smul' c x.val.val x.val.property

/-- Transporting a `ZeroCycle` along a chain map commutes with taking cohomology classes. -/
theorem zeroCycleCls_map {A B : GComplex k} (z : A.ZeroCycle) (f : GComplex.Hom A B) :
    zeroCycleCls (z.map f) = f.mapH (zeroCycleCls z) :=
  (f.mapH_cls z.val.val z.val.property).symm

/-- Every `ZeroCycle` represents a bidegree-`(0, 0)` cohomology class. -/
theorem zeroCycleCls_mem_Hdeg {A : GComplex k} (z : A.ZeroCycle) :
    zeroCycleCls z ∈ A.Hdeg 0 0 :=
  A.cls_mem_Hdeg z.val.property z.property

/-- Transporting a `ZeroCycle` along the identity chain map is the identity. -/
theorem zeroCycleMap_id {A : GComplex k} (z : A.ZeroCycle) :
    z.map (GComplex.Hom.id A) = z :=
  rfl

/-- Transporting a `ZeroCycle` along a composite chain map is functorial. -/
theorem zeroCycleMap_comp {A B E : GComplex k} (z : A.ZeroCycle)
    (f : GComplex.Hom A B) (g : GComplex.Hom B E) :
    z.map (g.comp f) = (z.map f).map g :=
  rfl

/-- The canonical identity `ZeroCycle` on `D.Hom a a`. -/
def zeroCycleId (D : DGCat k) (a : D.Obj) : (D.Hom a a).ZeroCycle :=
  ⟨⟨D.id a, D.id_closed a⟩, D.id_deg a⟩

/-- Composition of two `ZeroCycle`s in `D.Hom a b` and `D.Hom b c`. -/
def zeroCycleComp (D : DGCat k) {a b c : D.Obj}
    (y : (D.Hom b c).ZeroCycle) (x : (D.Hom a b).ZeroCycle) :
    (D.Hom a c).ZeroCycle :=
  ⟨⟨D.compL a b c y.val.val x.val.val, by
    change (D.Hom a c).d (D.compL a b c y.val.val x.val.val) = 0
    have hy : (D.Hom b c).d y.val.val = 0 := y.val.property
    have hx : (D.Hom a b).d x.val.val = 0 := x.val.property
    simp [D.d_compL, hx, hy]⟩,
    D.compL_mem a b c y.property x.property (zero_add 0) (zero_add 0)⟩

/-- The cohomology class of `zeroCycleId D a` is `1` in `DGCat.cohEndRing D a`. -/
theorem zeroCycleCls_id (D : DGCat k) (a : D.Obj) :
    let := DGCat.cohEndRing D a
    zeroCycleCls (zeroCycleId D a) = 1 :=
  rfl

/-- The cohomology class of `zeroCycleComp D y x` is the cohomology composition `mapH₂`. -/
theorem zeroCycleCls_comp (D : DGCat k) {a b c : D.Obj}
    (y : (D.Hom b c).ZeroCycle) (x : (D.Hom a b).ZeroCycle) :
    zeroCycleCls (zeroCycleComp D y x) =
      (D.comp a b c).mapH₂ (zeroCycleCls y) (zeroCycleCls x) :=
  ((D.comp a b c).mapH₂_cls y.val.property x.val.property).symm

/-- On endomorphisms of `a`, `zeroCycleComp D y x` multiplies classes in `cohEndRing D a`. -/
theorem zeroCycleCls_comp_end (D : DGCat k) (a : D.Obj)
    (y x : (D.Hom a a).ZeroCycle) :
    let := DGCat.cohEndRing D a
    zeroCycleCls (zeroCycleComp D y x) = zeroCycleCls y * zeroCycleCls x := by
  dsimp only
  let := DGCat.cohEndRing D a
  rw [DGCat.cohEnd_mul]
  exact zeroCycleCls_comp D y x

end ZeroCycleCalculus

section PageVacuumAndPlacedEndActions

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (P : DetectionPageSewing S loops lifts)

/-- Swapping the two based words in `P.jointOrdinaryCycle a w v` yields the exact same
ordinary `ZeroCycle` (by commutativity of chain addition). -/
theorem jointOrdinaryCycle_comm (a : S.Tuple) (w v : loops.Words) :
    P.jointOrdinaryCycle a w v = P.jointOrdinaryCycle a v w := by
  apply Subtype.ext
  exact add_comm _ _

/-- Swapping the two based words in `P.jointPageCycle a w v` yields the exact same
localized `ZeroCycle`. -/
theorem jointPageCycle_comm (a : S.Tuple) (w v : loops.Words) :
    P.jointPageCycle a w v = P.jointPageCycle a v w := by
  unfold DetectionPageSewing.jointPageCycle
  rw [jointOrdinaryCycle_comm]

/-- When `X (w, 0) + X (v, 0)` passes the rational pin test, postcomposition by
`P.jointPageCycle a w v` on the localized endomorphism complex is a quasi-isomorphism
(F l.3151–3164). -/
theorem jointPageCycle_postComp_quasiIso (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    let b := P.loc.obj (P.tuple a)
    let u := P.jointPageCycle a w v
    (S.initialSewing.localized.postComp u.val.val u.val.property u.property b).QuasiIso := by
  intro b u
  exact GComplex.Hom.quasiIso_of_acyclic_cone _ (P.jointPageCone_acyclic a w v h)

/-- Equivalently, the cohomology class of `P.jointPageCycle a w v` is a unit in
`DGCat.cohEndRing S.initialSewing.localized (P.loc.obj (P.tuple a))` whenever
`X (w, 0) + X (v, 0) ∈ oneColorDenominators loops.atPin` (F l.3151–3164). -/
theorem jointPageCycle_isUnit_cohEnd (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    let b := P.loc.obj (P.tuple a)
    let := DGCat.cohEndRing S.initialSewing.localized b
    IsUnit (zeroCycleCls (P.jointPageCycle a w v)) := by
  intro b
  let := DGCat.cohEndRing S.initialSewing.localized b
  let : Algebra k (S.initialSewing.localized.Hom b b).H :=
    Algebra.ofModule
      (fun _ _ _ => by simp only [DGCat.cohEnd_mul, LinearMap.map_smul₂])
      (fun _ _ _ => by simp only [DGCat.cohEnd_mul, map_smul])
  apply (Algebra.lmul_isUnit_iff (R := k)).mp
  have hlmul : Algebra.lmul k (S.initialSewing.localized.Hom b b).H
        (zeroCycleCls (P.jointPageCycle a w v)) =
      (S.initialSewing.localized.postComp (P.jointPageCycle a w v).val.val
        (P.jointPageCycle a w v).val.property
        (P.jointPageCycle a w v).property b).mapH := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
    change zeroCycleCls (P.jointPageCycle a w v) *
      (S.initialSewing.localized.Hom b b).cls y hy = _
    rw [DGCat.cohEnd_mul, GComplex.Hom.mapH_cls]
    exact (S.initialSewing.localized.comp b b b).mapH₂_cls
      (P.jointPageCycle a w v).val.property hy
  rw [hlmul]
  exact (Module.End.isUnit_iff _).mpr (jointPageCycle_postComp_quasiIso P a w v h)

/-- **Pin-sum criterion for page vacuum cone acyclicity** (bridging `BasedPageLoops.atPin`
directly into `PageVacuumCone`): whenever `loops.atPin w + loops.atPin v ≠ 0`, both the
Yoneda cone of `P.jointPageCycle a w v` is acyclic and its postcomposition is a
quasi-isomorphism. -/
theorem jointPageCone_acyclic_of_atPin_sum_ne_zero (a : S.Tuple) (w v : loops.Words)
    (hne : loops.atPin w + loops.atPin v ≠ 0) :
    let b := P.loc.obj (P.tuple a)
    let u := P.jointPageCycle a w v
    ((DGCat.RightModule.cone
        (S.initialSewing.localized.yonedaArrow u.val.val u.val.property u.property)).obj
        b).Acyclic ∧
    (S.initialSewing.localized.postComp u.val.val u.val.property u.property b).QuasiIso :=
  let h := basedLoop_jointSum_mem_oneColorDenominators loops w v hne
  ⟨P.jointPageCone_acyclic a w v h, jointPageCycle_postComp_quasiIso P a w v h⟩

/-- The right-cap derived Kan extension equivalence on cohomology induced by `P.posKanMap b`
(F l.3177–3184). -/
def posKanLinearEquiv (b : S.initialSewing.localized.Obj) :
    (DGCat.barTensor P.pos (P.loc.restrictLeft (S.initialSewing.localized.yoneda b))).H ≃ₗ[k]
      (S.initialSewing.pos.obj b).H :=
  LinearEquiv.ofBijective (P.posKanMap b).mapH (P.capKan_quasiIso b).1

/-- The left-cap derived Kan extension equivalence on cohomology induced by `P.negKanMap b`
(F l.3177–3184). -/
def negKanLinearEquiv (b : S.initialSewing.localized.Obj) :
    (DGCat.barTensor (P.loc.restrictRight (S.initialSewing.localized.coyoneda b)) P.neg).H ≃ₗ[k]
      (S.initialSewing.neg.obj b).H :=
  LinearEquiv.ofBijective (P.negKanMap b).mapH (P.capKan_quasiIso b).2

/-- The ordinary end difference vanishes on `0`. -/
theorem ordinaryEndDiff_zero (a b : S.Tuple) :
    P.ordinaryEndDifference a b 0 = 0 := by
  simp [DetectionPageSewing.ordinaryEndDifference]

/-- The ordinary end difference vanishes on `1`. -/
theorem ordinaryEndDiff_one (a b : S.Tuple) :
    P.ordinaryEndDifference a b 1 = 0 := by
  simp [DetectionPageSewing.ordinaryEndDifference]

/-- The ordinary end difference vanishes on every rational constant `C r` (F l.3163–3169). -/
theorem ordinaryEndDiff_C (a b : S.Tuple) (r : ℚ) :
    P.ordinaryEndDifference a b (MvPolynomial.C r) = 0 := by
  have hL : (P.targetFractions a b).ordinaryAction (MvPolynomial.C r) =
      algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun
      (RingHom.ext_rat ((P.targetFractions a b).ordinaryAction.comp MvPolynomial.C)
        ((algebraMap k _).comp (algebraMap ℚ k))) r
  have hR : (P.sourceFractions a b).ordinaryAction (MvPolynomial.C r) =
      algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun
      (RingHom.ext_rat ((P.sourceFractions a b).ordinaryAction.comp MvPolynomial.C)
        ((algebraMap k _).comp (algebraMap ℚ k))) r
  rw [DetectionPageSewing.ordinaryEndDifference, hL, hR, sub_self]

/-- The ordinary end difference is additive in the polynomial argument. -/
theorem ordinaryEndDiff_add (a b : S.Tuple) (p q : MvPolynomial (loops.Words × ℤ) ℚ) :
    P.ordinaryEndDifference a b (p + q) =
      P.ordinaryEndDifference a b p + P.ordinaryEndDifference a b q := by
  simp only [DetectionPageSewing.ordinaryEndDifference, map_add]
  abel

/-- The ordinary end difference respects negation. -/
theorem ordinaryEndDiff_neg (a b : S.Tuple) (p : MvPolynomial (loops.Words × ℤ) ℚ) :
    P.ordinaryEndDifference a b (-p) = -P.ordinaryEndDifference a b p := by
  simp only [DetectionPageSewing.ordinaryEndDifference, map_neg]
  abel

/-- The ordinary end difference respects subtraction. -/
theorem ordinaryEndDiff_sub (a b : S.Tuple) (p q : MvPolynomial (loops.Words × ℤ) ℚ) :
    P.ordinaryEndDifference a b (p - q) =
      P.ordinaryEndDifference a b p - P.ordinaryEndDifference a b q := by
  simp only [DetectionPageSewing.ordinaryEndDifference, map_sub]
  abel

/-- Every ordinary target action commutes with every ordinary source action across ends
(by associativity of composition in `P.ordinary`, F l.2763–2769, 3163–3169). -/
theorem ordinaryTarget_commute_source (a b : S.Tuple)
    (p q : MvPolynomial (loops.Words × ℤ) ℚ) :
    Commute ((P.targetFractions a b).ordinaryAction p)
      ((P.sourceFractions a b).ordinaryAction q) := by
  have hconstL (r : ℚ) : (P.targetFractions a b).ordinaryAction (MvPolynomial.C r) =
      algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun
      (RingHom.ext_rat ((P.targetFractions a b).ordinaryAction.comp MvPolynomial.C)
        ((algebraMap k _).comp (algebraMap ℚ k))) r
  have hconstR (r : ℚ) : (P.sourceFractions a b).ordinaryAction (MvPolynomial.C r) =
      algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun
      (RingHom.ext_rat ((P.sourceFractions a b).ordinaryAction.comp MvPolynomial.C)
        ((algebraMap k _).comp (algebraMap ℚ k))) r
  have hX : ∀ i j, Commute ((P.targetFractions a b).ordinaryAction (X i))
      ((P.sourceFractions a b).ordinaryAction (X j)) := fun i j => by
    have hc (u v z) (y x) : P.ordinary.cohomologyCategory.compL u v z y x =
        (P.ordinary.comp u v z).mapH₂ y x := (P.ordinary.comp u v z).cohomologyTensor_tmul y x
    apply LinearMap.ext
    intro x
    simpa only [mul_apply_eq_comp, P.target_X, P.source_X, hc] using
      (P.ordinary.cohomologyCategory.compL_assoc _ _ _ _ (P.ordinaryCoeff a j) x
        (P.ordinaryCoeff b i)).symm
  have hXq : ∀ i, Commute ((P.targetFractions a b).ordinaryAction (X i))
      ((P.sourceFractions a b).ordinaryAction q) := fun i =>
    q.induction_on (motive := fun f =>
        Commute ((P.targetFractions a b).ordinaryAction (X i))
          ((P.sourceFractions a b).ordinaryAction f))
      (fun r => (hconstR r) ▸ (Algebra.commutes _ _).symm)
      (fun _ _ h₁ h₂ => (map_add (P.sourceFractions a b).ordinaryAction _ _) ▸ h₁.add_right h₂)
      (fun _ j h₁ => (map_mul (P.sourceFractions a b).ordinaryAction _ _) ▸ h₁.mul_right (hX i j))
  exact p.induction_on (motive := fun f =>
      Commute ((P.targetFractions a b).ordinaryAction f)
        ((P.sourceFractions a b).ordinaryAction q))
    (fun r => (hconstL r) ▸ Algebra.commutes _ _)
    (fun _ _ h₁ h₂ => (map_add (P.targetFractions a b).ordinaryAction _ _) ▸ h₁.add_left h₂)
    (fun _ i h₁ => (map_mul (P.targetFractions a b).ordinaryAction _ _) ▸ h₁.mul_left (hXq i))

/-- Leibniz expansion of `P.ordinaryEndDifference a b (p * q)` (F l.3163–3169). -/
theorem ordinaryEndDiff_mul (a b : S.Tuple) (p q : MvPolynomial (loops.Words × ℤ) ℚ) :
    P.ordinaryEndDifference a b (p * q) =
      (P.targetFractions a b).ordinaryAction p * P.ordinaryEndDifference a b q +
      (P.sourceFractions a b).ordinaryAction q * P.ordinaryEndDifference a b p := by
  simp only [DetectionPageSewing.ordinaryEndDifference, map_mul, mul_sub]
  have h1 := (ordinaryTarget_commute_source P a b p q).eq
  have h2 := ((Commute.all q p).map (P.sourceFractions a b).ordinaryAction).eq
  rw [← h1, h2]
  abel

/-- Every ordinary end difference commutes with both the target and source ordinary actions. -/
theorem ordinaryEndDiff_commute_ends (a b : S.Tuple) (p q : MvPolynomial (loops.Words × ℤ) ℚ) :
    Commute ((P.targetFractions a b).ordinaryAction q) (P.ordinaryEndDifference a b p) ∧
    Commute ((P.sourceFractions a b).ordinaryAction q) (P.ordinaryEndDifference a b p) := by
  refine ⟨?_, ?_⟩
  · exact ((Commute.all q p).map (P.targetFractions a b).ordinaryAction).sub_right
      (ordinaryTarget_commute_source P a b q p)
  · exact (ordinaryTarget_commute_source P a b p q).symm.sub_right
      ((Commute.all q p).map (P.sourceFractions a b).ordinaryAction)

/-- If every variable occurring in `p` is supported on a contractible based page loop, then
`P.ordinaryEndDifference a b p = 0` identically (bridging `ordinaryEndDifference_identityWord`
to arbitrary polynomials, F l.2461–2468, 3163–3169). -/
theorem ordinaryEndDiff_eq_zero_of_contractible_vars (a b : S.Tuple)
    (p : MvPolynomial (loops.Words × ℤ) ℚ)
    (hvars : ∀ i ∈ p.vars, KnotBar.pathClass i.1.2.val = 1) :
    P.ordinaryEndDifference a b p = 0 := by
  obtain ⟨q, hq⟩ := exists_rename_coe_vars_eq p
  have hvanish : ∀ r : MvPolynomial p.vars ℚ,
      P.ordinaryEndDifference a b (rename Subtype.val r) = 0 := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C s =>
      rw [rename_C]
      exact ordinaryEndDiff_C P a b s
    | add f g hf hg =>
      rw [map_add, ordinaryEndDiff_add, hf, hg, add_zero]
    | mul_X f i hf =>
      rw [map_mul, rename_X, ordinaryEndDiff_mul, hf,
        P.ordinaryEndDifference_identityWord a b i.val.1 (hvars i.val i.property) i.val.2,
        mul_zero, mul_zero, add_zero]
  rw [← hq]
  exact hvanish q

/-- **F:5.3 unit transfer on ordinary tuple Homs**: when `P.ordinaryEndDifference a b p` is
locally nilpotent, the target ordinary action of `p` is a unit if and only if the source
ordinary action of `p` is a unit (combining `PagePlacedEndActions` with
`SweepAlgebra.isUnit_unit_sub`, F l.3163–3176). -/
theorem ordinaryEndDiff_target_isUnit_iff_source_isUnit (a b : S.Tuple)
    (p : MvPolynomial (loops.Words × ℤ) ℚ)
    (hnil : ∀ x, ∃ n : ℕ, (P.ordinaryEndDifference a b p ^ n) x = 0) :
    IsUnit ((P.targetFractions a b).ordinaryAction p) ↔
      IsUnit ((P.sourceFractions a b).ordinaryAction p) := by
  let L := (P.targetFractions a b).ordinaryAction p
  let R := (P.sourceFractions a b).ordinaryAction p
  let N := P.ordinaryEndDifference a b p
  constructor
  · rintro ⟨u, hu⟩
    have hR : R = (u : Module.End k _) - N := by
      change R = (u : Module.End k _) - (L - R)
      rw [hu]
      abel
    change IsUnit R
    rw [hR]
    exact SweepAlgebra.isUnit_unit_sub u N
      (hu.symm ▸ (ordinaryEndDiff_commute_ends P a b p p).1) hnil
  · rintro ⟨u, hu⟩
    have hL : L = (u : Module.End k _) - (-N) := by
      change L = (u : Module.End k _) - -(L - R)
      rw [hu]
      abel
    change IsUnit L
    rw [hL]
    have hneg : ∀ x, ∃ n : ℕ, ((-N) ^ n) x = 0 := fun x => by
      obtain ⟨n, hn⟩ := hnil x
      refine ⟨n, ?_⟩
      rw [neg_pow, mul_apply_eq_comp, hn, map_zero]
    exact SweepAlgebra.isUnit_unit_sub u (-N)
      (hu.symm ▸ (ordinaryEndDiff_commute_ends P a b p p).2.neg_right) hneg

/-- **End-to-end face-and-cut polynomial end comparison**: unifies `faceEndDifference_of_cut`,
`ordinaryVariable_of_face`, `ordinaryEndDifference_identityWord`, and
`ordinaryPolynomial_endComparison` into one criterion discharging local nilpotence of
`P.ordinaryEndDifference a b p` from contractible loops or face tensor presentations
(F l.2748–2786, 3163–3169). -/
theorem ordinaryPolynomial_endComparison_of_faces (a b : S.Tuple)
    (p : MvPolynomial (loops.Words × ℤ) ℚ)
    (hvars : ∀ i ∈ p.vars,
      KnotBar.pathClass i.1.2.val = 1 ∨
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
        (placeHom : ((S.pageMarking.face i.1.1).C.Hom
          (DetectionPageSewing.pageEntry a i.1.1)
          (DetectionPageSewing.pageEntry b i.1.1)).H ⊗[k] V →ₗ[k]
          (P.ordinary.Hom (P.tuple a) (P.tuple b)).H),
        Function.Surjective placeHom ∧
        (∀ y z, placeHom (((S.pageMarking.face i.1.1).C.comp _ _ _).mapH₂
          ((P.reading b i.1).coeff i.2) y ⊗ₜ[k] z) =
            (P.ordinary.comp _ _ _).mapH₂ (P.ordinaryCoeff b i) (placeHom (y ⊗ₜ[k] z))) ∧
        (∀ y z, placeHom (((S.pageMarking.face i.1.1).C.comp _ _ _).mapH₂
          y ((P.reading a i.1).coeff i.2) ⊗ₜ[k] z) =
            (P.ordinary.comp _ _ _).mapH₂ (placeHom (y ⊗ₜ[k] z)) (P.ordinaryCoeff a i)) ∧
        (∀ y, ∃ j : ℕ, ((P.faceEndDifference a b i.1 i.2) ^ j) y = 0)) :
    ∀ x, ∃ n : ℕ, (P.ordinaryEndDifference a b p ^ n) x = 0 := by
  apply P.ordinaryPolynomial_endComparison a b p
  intro i hi
  rcases hvars i hi with htriv | ⟨V, _, _, placeHom, hsurj, htgt, hsrc, hslide⟩
  · intro x
    refine ⟨1, ?_⟩
    rw [pow_one, P.ordinaryEndDifference_identityWord a b i.1 htriv i.2]
    rfl
  · exact P.ordinaryVariable_of_face a b i.1 i.2 placeHom hsurj htgt hsrc hslide

end PageVacuumAndPlacedEndActions

section PageVerdierConeCalculus

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (P : DetectionPageSewing S loops lifts)

/-- Two `ZeroCycle`s with the same cohomology class induce the exact same endomorphism
`P.hullOfCycle a q` in `P.tupleHull` (F l.302–310, 3151–3153). -/
theorem hullOfCycle_congr (a : S.Tuple) (q : ℤ)
    {u v : (P.ordinary.Hom (P.tuple a) (P.tuple a)).ZeroCycle}
    (h : zeroCycleCls u = zeroCycleCls v) :
    P.hullOfCycle a q u = P.hullOfCycle a q v := by
  unfold DetectionPageSewing.hullOfCycle
  apply ObjectProperty.hom_ext
  exact congrArg (fun f => (DGTwistedObject.embedding k).mapDGHomotopyCategory.map
    ((DGAdditiveClosure.embedding k).mapDGHomotopyCategory.map
      ((DGShiftClosure.ι k).mapDGHomotopyCategory.map f)))
    (DGCat.InternalTranslate.homOfZeroCycle_congr u.val.property v.val.property
      u.property v.property h q)

/-- The canonical identity `ZeroCycle` embeds as the identity morphism on `P.hullTuple a q`
(F l.302–310, 3151–3153). -/
theorem hullOfCycle_id (a : S.Tuple) (q : ℤ) :
    P.hullOfCycle a q (zeroCycleId P.ordinary (P.tuple a)) = 𝟙 (P.hullTuple a q) := by
  unfold DetectionPageSewing.hullOfCycle zeroCycleId
  apply ObjectProperty.hom_ext
  change (DGTwistedObject.embedding k).mapDGHomotopyCategory.map
      ((DGAdditiveClosure.embedding k).mapDGHomotopyCategory.map
        ((DGShiftClosure.ι k).mapDGHomotopyCategory.map
          (DGCat.InternalTranslate.homOfZeroCycle (P.ordinary.id (P.tuple a))
            (P.ordinary.id_closed (P.tuple a)) (P.ordinary.id_deg (P.tuple a)) q))) =
    𝟙 _
  rw [DGCat.InternalTranslate.homOfZeroCycle_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- Composing `hullOfCycle` morphisms in `P.tupleHull` agrees with `zeroCycleComp` in
`P.ordinary` (F l.302–310, 3151–3153). -/
theorem hullOfCycle_comp (a : S.Tuple) (q : ℤ)
    (u v : (P.ordinary.Hom (P.tuple a) (P.tuple a)).ZeroCycle) :
    P.hullOfCycle a q u ≫ P.hullOfCycle a q v =
      P.hullOfCycle a q (zeroCycleComp P.ordinary v u) := by
  let emb := (DGShiftClosure.ι (C := DGCat.InternalTranslate P.ordinary) k).mapDGHomotopyCategory ⋙
    (DGAdditiveClosure.embedding k).mapDGHomotopyCategory ⋙
      (DGTwistedObject.embedding k).mapDGHomotopyCategory
  apply ObjectProperty.hom_ext
  change emb.map (DGCat.InternalTranslate.homOfZeroCycle u.val.val u.val.property u.property q) ≫
      emb.map (DGCat.InternalTranslate.homOfZeroCycle v.val.val v.val.property v.property q) =
    emb.map (DGCat.InternalTranslate.homOfZeroCycle
      (zeroCycleComp P.ordinary v u).val.val
      (zeroCycleComp P.ordinary v u).val.property
      (zeroCycleComp P.ordinary v u).property q)
  rw [← emb.map_comp]
  exact congrArg emb.map (DGCat.InternalTranslate.homOfZeroCycle_comp u.val.val v.val.val
    u.val.property v.val.property u.property v.property q)

/-- Swapping `w` and `v` leaves `P.hullJointArrow a w v` strictly unchanged. -/
theorem hullJointArrow_comm (a : S.Tuple) (w v : loops.Words) :
    P.hullJointArrow a w v = P.hullJointArrow a v w := by
  unfold DetectionPageSewing.hullJointArrow
  rw [jointOrdinaryCycle_comm]

/-- `P.hullJointArrow a w v` belongs to the Verdier localization class
`(thick (P.jointConeGenerators w v)).trW` (F l.3151–3153). -/
theorem hullJointArrow_mem_trW (a : S.Tuple) (w v : loops.Words) :
    (thick (P.jointConeGenerators w v)).trW (P.hullJointArrow a w v) := by
  obtain ⟨Z, i, p, h⟩ := distinguished_cocone_triangle (P.hullJointArrow a w v)
  exact ObjectProperty.trW.mk _ h
    (le_thick (P.jointConeGenerators w v) (i := Z) ⟨a, i, p, h⟩)

/-- `P.hullJointArrow a w v` also becomes an isomorphism in the idempotent-completed
quotient `toCompletedQuotient (P.jointConeGenerators w v)` (F l.3151–3153). -/
theorem hullJointArrow_isIso_completed (a : S.Tuple) (w v : loops.Words) :
    IsIso ((toCompletedQuotient (P.jointConeGenerators w v)).map (P.hullJointArrow a w v)) := by
  have := P.hullJointArrow_isIso a w v
  exact (toKaroubi _).map_isIso _

/-- Every cone of `P.hullJointArrow a w v` is zero in both the Verdier quotient and its
idempotent completion (F l.3151–3153). -/
theorem hullJointArrow_cone_isZero (a : S.Tuple) (w v : loops.Words)
    (Z : P.tupleHull) (i : P.hullTuple a ⟶ Z) (p : Z ⟶ (P.hullTuple a)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (P.hullJointArrow a w v) i p ∈ distTriang P.tupleHull) :
    let Q := thick (P.jointConeGenerators w v)
    IsZero (Q.trW.Q.obj Z) ∧ IsZero ((toCompletedQuotient (P.jointConeGenerators w v)).obj Z) := by
  intro Q
  have hZ : Q Z := le_thick (P.jointConeGenerators w v) (i := Z) ⟨a, i, p, hT⟩
  have hQ : IsZero (Q.trW.Q.obj Z) := quotient_zero_of_mem Q hZ
  exact ⟨hQ, (toKaroubi _).map_isZero hQ⟩

/-- **Section 2 Unifying Package (`PageConePlacedVerdierPackage`)**:
bundles `PageVacuumCone`, `PagePlacedEndActions`, and `PageVerdierCone` for a fixed
`P : DetectionPageSewing S loops lifts`. -/
structure PageConePlacedVerdierPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) where
  /-- Exact placement identification at every tuple and page. -/
  placed_eq : ∀ (a : S.Tuple) (i : Fin 3),
    (P.place a i).obj ((S.pageMarking.face i).obj ((S.pageMarking.geometry i).link (a.2 i))) =
      P.tuple a
  /-- Every pinned two-word sum has acyclic Yoneda cone and quasi-isomorphic postcomposition. -/
  jointPage_acyclic_and_qi : ∀ (a : S.Tuple) (w v : loops.Words),
    (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin →
    let b := P.loc.obj (P.tuple a)
    let u := P.jointPageCycle a w v
    ((DGCat.RightModule.cone
        (S.initialSewing.localized.yonedaArrow u.val.val u.val.property u.property)).obj
        b).Acyclic ∧
    (S.initialSewing.localized.postComp u.val.val u.val.property u.property b).QuasiIso
  /-- Derived Kan extension cohomology equivalence for the right cap on every localized object. -/
  posKanEquiv : ∀ b : S.initialSewing.localized.Obj,
    (DGCat.barTensor P.pos (P.loc.restrictLeft (S.initialSewing.localized.yoneda b))).H ≃ₗ[k]
      (S.initialSewing.pos.obj b).H
  /-- Derived Kan extension cohomology equivalence for the left cap on every localized object. -/
  negKanEquiv : ∀ b : S.initialSewing.localized.Obj,
    (DGCat.barTensor (P.loc.restrictRight (S.initialSewing.localized.coyoneda b)) P.neg).H ≃ₗ[k]
      (S.initialSewing.neg.obj b).H
  /-- Commutation of target and source ordinary actions across ends. -/
  ends_commute : ∀ (a b : S.Tuple) (p q : MvPolynomial (loops.Words × ℤ) ℚ),
    Commute ((P.targetFractions a b).ordinaryAction p)
      ((P.sourceFractions a b).ordinaryAction q)
  /-- Vanishing of ordinary end differences on contractible based loops. -/
  contractible_endDiff_zero : ∀ (a b : S.Tuple) (w : loops.Words),
    KnotBar.pathClass w.2.val = 1 → ∀ n : ℤ, P.ordinaryEndDifference a b (X (w, n)) = 0
  /-- Invertibility of `hullJointArrow` in both the Verdier quotient and its completion. -/
  hullJoint_isIso : ∀ (a : S.Tuple) (w v : loops.Words),
    IsIso ((thick (P.jointConeGenerators w v)).trW.Q.map (P.hullJointArrow a w v)) ∧
    IsIso ((toCompletedQuotient (P.jointConeGenerators w v)).map (P.hullJointArrow a w v))

/-- Canonical constructor of `PageConePlacedVerdierPackage` requiring no extra assumptions
beyond `P : DetectionPageSewing S loops lifts`. -/
def mkPageConePlacedVerdierPackage : PageConePlacedVerdierPackage S loops lifts P where
  placed_eq := P.placedObject
  jointPage_acyclic_and_qi a w v h :=
    ⟨P.jointPageCone_acyclic a w v h, jointPageCycle_postComp_quasiIso P a w v h⟩
  posKanEquiv := posKanLinearEquiv P
  negKanEquiv := negKanLinearEquiv P
  ends_commute := ordinaryTarget_commute_source P
  contractible_endDiff_zero := P.ordinaryEndDifference_identityWord
  hullJoint_isIso a w v := ⟨P.hullJointArrow_isIso a w v, hullJointArrow_isIso_completed P a w v⟩

end PageVerdierConeCalculus

end PageConePlacedVerdier

/-!
## Section 3: Page Denominator Arrows, Actions & Image Localization
-/

section PageDenominatorLocalization

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (P : DetectionPageSewing S loops lifts)

section DenominatorArrowsAndActions

/-- The denominator arrow at `1` is the identity endomorphism of `P.hullTuple a q`
(F l.3174–3177). -/
theorem denominatorArrow_one (a : S.Tuple) (q : ℤ) :
    P.denominatorArrow a q 1 = 1 :=
  (P.denominatorAction a q).map_one

/-- Multiplying admitted rational tests multiplies their evaluated denominator arrows
(F l.3174–3177). -/
theorem denominatorArrow_mul (a : S.Tuple) (q : ℤ)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    P.denominatorArrow a q (d * e) = P.denominatorArrow a q d * P.denominatorArrow a q e :=
  (P.denominatorAction a q).map_mul d e

/-- Powers of admitted rational tests map to powers of denominator arrows (F l.3174–3177). -/
theorem denominatorArrow_pow (a : S.Tuple) (q : ℤ)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) (n : ℕ) :
    P.denominatorArrow a q (d ^ n) = P.denominatorArrow a q d ^ n :=
  (P.denominatorAction a q).map_pow d n

/-- Any two denominator arrows at the same translated tuple `(a, q)` commute in
`End (P.hullTuple a q)` (since `oneColorDenominators` is commutative, F l.3174–3177). -/
theorem denominatorArrow_comm (a : S.Tuple) (q : ℤ)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    P.denominatorArrow a q d * P.denominatorArrow a q e =
      P.denominatorArrow a q e * P.denominatorArrow a q d := by
  rw [← denominatorArrow_mul, mul_comm d e, denominatorArrow_mul]

/-- Category-composition form of `denominatorArrow_one`: the underlying morphism is `𝟙`. -/
theorem denominatorArrow_asHom_one (a : S.Tuple) (q : ℤ) :
    (P.denominatorArrow a q 1).asHom = 𝟙 (P.hullTuple a q) := by
  rw [denominatorArrow_one]
  rfl

/-- Category-composition form of `denominatorArrow_mul` (in `End`, `f * g = g ≫ f`). -/
theorem denominatorArrow_asHom_mul (a : S.Tuple) (q : ℤ)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    (P.denominatorArrow a q (d * e)).asHom =
      (P.denominatorArrow a q e).asHom ≫ (P.denominatorArrow a q d).asHom := by
  rw [denominatorArrow_mul]
  rfl

/-- Category-composition commutativity for denominator arrows at `(a, q)`. -/
theorem denominatorArrow_asHom_comm (a : S.Tuple) (q : ℤ)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    (P.denominatorArrow a q d).asHom ≫ (P.denominatorArrow a q e).asHom =
      (P.denominatorArrow a q e).asHom ≫ (P.denominatorArrow a q d).asHom := by
  rw [← denominatorArrow_asHom_mul, mul_comm e d, denominatorArrow_asHom_mul]

/-- Every element of `P.targetDenominators a q` is a single evaluated denominator arrow
`P.denominatorArrow a q d` (F l.3148–3153, 3174–3177). -/
theorem targetDenominators_mem_iff (a : S.Tuple) (q : ℤ) (s : End (P.hullTuple a q)) :
    s ∈ P.targetDenominators a q ↔
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin, P.denominatorArrow a q d = s := by
  rw [P.targetDenominators_eq_range]
  rfl

/-- Any two target denominators in `P.targetDenominators a q` commute with each other. -/
theorem targetDenominators_comm (a : S.Tuple) (q : ℤ)
    (s t : P.targetDenominators a q) :
    s * t = t * s := by
  obtain ⟨d, hd⟩ := (targetDenominators_mem_iff P a q s.val).mp s.property
  obtain ⟨e, he⟩ := (targetDenominators_mem_iff P a q t.val).mp t.property
  apply Subtype.ext
  change s.val * t.val = t.val * s.val
  rw [← hd, ← he]
  exact denominatorArrow_comm P a q d e

/-- **Exact identification of `hullJointArrow` (`PageVerdierCone`) with `denominatorArrow`
(`PageDenominatorArrow`)** (F l.3151–3153): whenever `X (w, 0) + X (v, 0)` passes the
rational pin test, the general denominator arrow at shift `0` equals `P.hullJointArrow a w v`
on the nose. -/
theorem denominatorArrow_eq_hullJointArrow (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    (P.denominatorArrow a 0 ⟨_, h⟩).asHom = P.hullJointArrow a w v := by
  unfold DetectionPageSewing.denominatorArrow DetectionPageSewing.hullJointArrow
  apply hullOfCycle_congr P a 0
  let b := P.tuple a
  let E := P.ordinary.Hom b b
  let := DGCat.cohEndRing P.ordinary b
  have h1 : zeroCycleCls (P.denominatorCycle a ⟨_, h⟩) =
      (P.targetFractions a a).ordinaryAction (X (w, (0 : ℤ)) + X (v, (0 : ℤ)))
        (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) :=
    P.denominatorCycle_class a ⟨_, h⟩
  have hXw : (P.targetFractions a a).ordinaryAction (X (w, (0 : ℤ)))
        (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) =
      P.ordinaryCoeff a (w, 0) :=
    (P.target_X a a (w, 0) 1).trans ((DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _))
  have hXv : (P.targetFractions a a).ordinaryAction (X (v, (0 : ℤ)))
        (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) =
      P.ordinaryCoeff a (v, 0) :=
    (P.target_X a a (v, 0) 1).trans ((DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _))
  have h2 : zeroCycleCls (P.jointOrdinaryCycle a w v) =
      P.ordinaryCoeff a (w, 0) + P.ordinaryCoeff a (v, 0) :=
    (zeroCycleCls_add (P.ordinaryZeroCycle a w) (P.ordinaryZeroCycle a v)).trans
      (congrArg₂ (· + ·) (P.ordinaryZeroCycle_class a w) (P.ordinaryZeroCycle_class a v))
  rw [h1, map_add, LinearMap.add_apply, hXw, hXv, h2]

/-- The cohomology class of `denominatorCycle a` on a nonzero rational constant `C r`
equals `(algebraMap ℚ k r) • 1` in `H*(P.ordinary.Hom (P.tuple a) (P.tuple a))`. -/
theorem denominatorCycle_const_class (a : S.Tuple) {r : ℚ} (hr : r ≠ 0) :
    let b := P.tuple a
    let E := P.ordinary.Hom b b
    let d : SweepAlgebra.oneColorDenominators loops.atPin :=
      ⟨MvPolynomial.C r, basedLoop_const_mem_oneColorDenominators loops hr⟩
    zeroCycleCls (P.denominatorCycle a d) =
      (algebraMap ℚ k r) • E.cls (P.ordinary.id b) (P.ordinary.id_closed b) := by
  intro b E d
  have hconst : (P.targetFractions a a).ordinaryAction (MvPolynomial.C r) =
      algebraMap k _ (algebraMap ℚ k r) :=
    DFunLike.congr_fun
      (RingHom.ext_rat ((P.targetFractions a a).ordinaryAction.comp MvPolynomial.C)
        ((algebraMap k _).comp (algebraMap ℚ k))) r
  exact (P.denominatorCycle_class a d).trans (by
    change (P.targetFractions a a).ordinaryAction (MvPolynomial.C r) _ = _
    rw [hconst, Module.algebraMap_end_apply])

end DenominatorArrowsAndActions

section DenominatorImageLocalization

/-- Public cohomology-class formula for `P.imageDenominatorCycle b d` (F l.3151–3158):
its class in `H*(S.initialSewing.localized.Hom t t)` equals
`P.coefficients b (algebraMap _ _ d.val) 1`. -/
theorem imageDenominatorCycle_class_eq (b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    let t := P.loc.obj (P.tuple b)
    let E := S.initialSewing.localized.Hom t t
    zeroCycleCls (P.imageDenominatorCycle b d) =
      P.coefficients b (algebraMap _ _ d.val)
        (E.cls (S.initialSewing.localized.id t) (S.initialSewing.localized.id_closed t)) := by
  intro t E
  let u := P.tuple b
  let Eu := P.ordinary.Hom u u
  let := DGCat.cohEndRing P.ordinary u
  let := DGCat.cohEndRing S.initialSewing.localized t
  have h₁ : (P.loc.map u u).mapH (1 : Eu.H) = (1 : E.H) := (DGCat.cohEndMap P.loc u).map_one
  have hc := (P.targetFractions b b).commute d.val (1 : Eu.H)
  rw [zeroCycleCls_map]
  exact (congrArg (P.loc.map u u).mapH (P.denominatorCycle_class b d)).trans
    (hc.symm.trans (congrArg (P.coefficients b (algebraMap _ _ d.val)) h₁))

/-- The image of `denominatorCycle b 1` represents the identity class `1` in
`DGCat.cohEndRing S.initialSewing.localized (P.loc.obj (P.tuple b))`. -/
theorem imageDenominatorCycle_one_class (b : S.Tuple) :
    let t := P.loc.obj (P.tuple b)
    let := DGCat.cohEndRing S.initialSewing.localized t
    zeroCycleCls (P.imageDenominatorCycle b 1) = 1 := by
  intro t
  dsimp only
  let := DGCat.cohEndRing S.initialSewing.localized t
  exact (imageDenominatorCycle_class_eq P b 1).trans (by
    change P.coefficients b (algebraMap _ _ (1 : MvPolynomial _ ℚ)) 1 = 1
    simp only [map_one, one_apply_eq_self])

/-- Cohomology classes of `imageDenominatorCycle` multiply homomorphically in
`DGCat.cohEndRing S.initialSewing.localized (P.loc.obj (P.tuple b))` (F l.3151–3164). -/
theorem imageDenominatorCycle_mul_class (b : S.Tuple)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    let t := P.loc.obj (P.tuple b)
    let := DGCat.cohEndRing S.initialSewing.localized t
    zeroCycleCls (P.imageDenominatorCycle b (d * e)) =
      zeroCycleCls (P.imageDenominatorCycle b d) * zeroCycleCls (P.imageDenominatorCycle b e) := by
  intro t
  dsimp only
  let := DGCat.cohEndRing S.initialSewing.localized t
  rw [imageDenominatorCycle_class_eq, imageDenominatorCycle_class_eq,
    imageDenominatorCycle_class_eq]
  change P.coefficients b (algebraMap _ _ (d * e).val) 1 =
    P.coefficients b (algebraMap _ _ d.val) 1 * P.coefficients b (algebraMap _ _ e.val) 1
  have hmul : P.coefficients b (algebraMap _ _ (d * e).val) 1 =
      P.coefficients b (algebraMap _ _ d.val) (P.coefficients b (algebraMap _ _ e.val) 1) := by
    rw [Submonoid.coe_mul, map_mul, map_mul, mul_apply_eq_comp]
  rw [hmul, P.target_frac b b (algebraMap _ _ d.val)
    (P.coefficients b (algebraMap _ _ e.val) 1), DGCat.cohEnd_mul]
  rfl

/-- Every `P.imageDenominatorCycle b d` represents a unit in the localized cohomology
endomorphism ring `DGCat.cohEndRing S.initialSewing.localized (P.loc.obj (P.tuple b))`
(F l.3151–3164). -/
theorem imageDenominatorCycle_isUnit_cohEnd (b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    let t := P.loc.obj (P.tuple b)
    let := DGCat.cohEndRing S.initialSewing.localized t
    IsUnit (zeroCycleCls (P.imageDenominatorCycle b d)) := by
  intro t
  let := DGCat.cohEndRing S.initialSewing.localized t
  let : Algebra k (S.initialSewing.localized.Hom t t).H :=
    Algebra.ofModule
      (fun _ _ _ => by simp only [DGCat.cohEnd_mul, LinearMap.map_smul₂])
      (fun _ _ _ => by simp only [DGCat.cohEnd_mul, map_smul])
  apply (Algebra.lmul_isUnit_iff (R := k)).mp
  have hlmul : Algebra.lmul k (S.initialSewing.localized.Hom t t).H
        (zeroCycleCls (P.imageDenominatorCycle b d)) =
      (S.initialSewing.localized.postComp (P.imageDenominatorCycle b d).val.val
        (P.imageDenominatorCycle b d).val.property
        (P.imageDenominatorCycle b d).property t).mapH := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
    change zeroCycleCls (P.imageDenominatorCycle b d) *
      (S.initialSewing.localized.Hom t t).cls y hy = _
    rw [DGCat.cohEnd_mul, GComplex.Hom.mapH_cls]
    exact (S.initialSewing.localized.comp t t t).mapH₂_cls
      (P.imageDenominatorCycle b d).val.property hy
  rw [hlmul]
  exact (Module.End.isUnit_iff _).mpr (P.imageDenominator_postComp_quasiIso b b d)

/-- On every localized Hom `H*(S.initialSewing.localized.Hom A B)`, postcomposition by
`P.imageDenominatorCycle b d` equals the target fraction action of `d` (F l.3151–3164). -/
theorem imageDenominator_postComp_mapH_eq (a b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    let A := P.loc.obj (P.tuple a)
    let z := P.imageDenominatorCycle b d
    (S.initialSewing.localized.postComp z.val.val z.val.property z.property A).mapH =
      (P.targetFractions a b).fractionAction (algebraMap _ _ d.val) := by
  intro A z
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
  rw [GComplex.Hom.mapH_cls]
  calc
    (S.initialSewing.localized.Hom A (P.loc.obj (P.tuple b))).cls _ _
        = (S.initialSewing.localized.comp A (P.loc.obj (P.tuple b))
              (P.loc.obj (P.tuple b))).mapH₂
            (zeroCycleCls z)
            ((S.initialSewing.localized.Hom A (P.loc.obj (P.tuple b))).cls y hy) :=
          ((S.initialSewing.localized.comp A _ _).mapH₂_cls z.val.property hy).symm
    _ = (S.initialSewing.localized.comp A (P.loc.obj (P.tuple b))
            (P.loc.obj (P.tuple b))).mapH₂
          (P.coefficients b (algebraMap _ _ d.val)
            ((S.initialSewing.localized.Hom _ _).cls (S.initialSewing.localized.id _)
              (S.initialSewing.localized.id_closed _))) _ := by
          rw [imageDenominatorCycle_class_eq]
    _ = (P.targetFractions a b).fractionAction (algebraMap _ _ d.val) _ :=
          (P.target_frac a b (algebraMap _ _ d.val) _).symm

/-- Linear automorphism of `H*(S.initialSewing.localized.Hom A B)` induced by postcomposition
with `P.imageDenominatorCycle b d` (F l.3151–3164). -/
def imageDenominatorPostCompEquiv (a b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a)) (P.loc.obj (P.tuple b))).H ≃ₗ[k]
      (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a)) (P.loc.obj (P.tuple b))).H :=
  let z := P.imageDenominatorCycle b d
  LinearEquiv.ofBijective
    ((S.initialSewing.localized.postComp z.val.val z.val.property z.property
      (P.loc.obj (P.tuple a))).mapH)
    (P.imageDenominator_postComp_quasiIso a b d)

/-- **Dual source-side action identity on localized Homs** (bridging `sourceFractions`,
`source_frac`, and `PageDenominatorImage`): precomposing in cohomology by
`P.imageDenominatorCycle a d` equals `(P.sourceFractions a b).fractionAction (algebraMap _ _ d)`
and is therefore bijective (F l.3151–3164). -/
theorem imageDenominator_preComp_mapH_eq (a b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin)
    (x : (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a)) (P.loc.obj (P.tuple b))).H) :
    (S.initialSewing.localized.comp (P.loc.obj (P.tuple a))
        (P.loc.obj (P.tuple a)) (P.loc.obj (P.tuple b))).mapH₂
      x (zeroCycleCls (P.imageDenominatorCycle a d)) =
      (P.sourceFractions a b).fractionAction (algebraMap _ _ d.val) x := by
  rw [imageDenominatorCycle_class_eq]
  exact (P.source_frac a b (algebraMap _ _ d.val) x).symm

/-- Dual source-side bijectivity: right-composition by `P.imageDenominatorCycle a d` on
`H*(S.initialSewing.localized.Hom A B)` is a `k`-linear automorphism (F l.3151–3164). -/
theorem imageDenominator_preComp_bijective (a b : S.Tuple)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    Function.Bijective
      (fun x : (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a))
          (P.loc.obj (P.tuple b))).H =>
        (S.initialSewing.localized.comp _ _ _).mapH₂ x
          (zeroCycleCls (P.imageDenominatorCycle a d))) := by
  have heq : (fun x : (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a))
        (P.loc.obj (P.tuple b))).H =>
      (S.initialSewing.localized.comp _ _ _).mapH₂ x
        (zeroCycleCls (P.imageDenominatorCycle a d))) =
      (P.sourceFractions a b).fractionAction (algebraMap _ _ d.val) :=
    funext (imageDenominator_preComp_mapH_eq P a b d)
  rw [heq]
  exact pageFraction_bijective (P.sourceFractions a b) d

/-- The translated homotopy-category image of `imageDenominatorCycle b 1` is the identity. -/
theorem imageDenominator_homOfZeroCycle_one (b : S.Tuple) (q : ℤ) :
    let z := P.imageDenominatorCycle b 1
    DGCat.InternalTranslate.homOfZeroCycle z.val.val z.val.property z.property q =
      𝟙 (DGHomotopyCategory.of k
        (⟨P.loc.obj (P.tuple b), q⟩ : DGCat.InternalTranslate S.initialSewing.localized)) := by
  intro z
  have hcls : zeroCycleCls z =
      zeroCycleCls (zeroCycleId S.initialSewing.localized (P.loc.obj (P.tuple b))) :=
    imageDenominatorCycle_one_class P b
  exact (DGCat.InternalTranslate.homOfZeroCycle_congr z.val.property
    (S.initialSewing.localized.id_closed _) z.property (S.initialSewing.localized.id_deg _)
    hcls q).trans (DGCat.InternalTranslate.homOfZeroCycle_id _ q)

/-- The translated homotopy-category image of `imageDenominatorCycle b` respects
multiplication of rational tests (F l.3151–3164). -/
theorem imageDenominator_homOfZeroCycle_mul (b : S.Tuple) (q : ℤ)
    (d e : SweepAlgebra.oneColorDenominators loops.atPin) :
    let zd := P.imageDenominatorCycle b d
    let ze := P.imageDenominatorCycle b e
    let zde := P.imageDenominatorCycle b (d * e)
    DGCat.InternalTranslate.homOfZeroCycle zde.val.val zde.val.property zde.property q =
      DGCat.InternalTranslate.homOfZeroCycle ze.val.val ze.val.property ze.property q ≫
      DGCat.InternalTranslate.homOfZeroCycle zd.val.val zd.val.property zd.property q := by
  intro zd ze zde
  have hcomp := DGCat.InternalTranslate.homOfZeroCycle_comp ze.val.val zd.val.val
    ze.val.property zd.val.property ze.property zd.property q
  rw [hcomp]
  apply DGCat.InternalTranslate.homOfZeroCycle_congr
  have hmul : zeroCycleCls zde = zeroCycleCls (zeroCycleComp S.initialSewing.localized zd ze) := by
    rw [zeroCycleCls_comp_end]
    exact imageDenominatorCycle_mul_class P b d e
  exact hmul

/-- **Unit-group action of all rational tests on the translated localized object**
(bridging `PageDenominatorAction` and `PageDenominatorImage`, F l.3151–3164):
every rational test `d` acts by a unit in
`End (DGHomotopyCategory.of k ⟨P.loc.obj (P.tuple b), q⟩)`. -/
def imageDenominatorUnitAction (b : S.Tuple) (q : ℤ) :
    SweepAlgebra.oneColorDenominators loops.atPin →*
      (End (DGHomotopyCategory.of k
        (⟨P.loc.obj (P.tuple b), q⟩ : DGCat.InternalTranslate S.initialSewing.localized)))ˣ :=
  let toEnd : SweepAlgebra.oneColorDenominators loops.atPin →*
      End (DGHomotopyCategory.of k
        (⟨P.loc.obj (P.tuple b), q⟩ : DGCat.InternalTranslate S.initialSewing.localized)) :=
    { toFun := fun d =>
        let z := P.imageDenominatorCycle b d
        End.of (DGCat.InternalTranslate.homOfZeroCycle z.val.val z.val.property z.property q)
      map_one' := by
        apply End.ext
        exact imageDenominator_homOfZeroCycle_one P b q
      map_mul' := fun d e => by
        apply End.ext
        exact imageDenominator_homOfZeroCycle_mul P b q d e }
  Units.liftRight toEnd
    (fun d =>
      letI := P.imageDenominator_isIso b d q
      let z := P.imageDenominatorCycle b d
      let f := DGCat.InternalTranslate.homOfZeroCycle z.val.val z.val.property z.property q
      Units.mk (End.of f) (End.of (inv f)) (End.ext (IsIso.inv_hom_id f))
        (End.ext (IsIso.hom_inv_id f)))
    (fun _ => rfl)

/-- At any two-word pinned sum `X (w, 0) + X (v, 0)`, `imageDenominatorCycle a`
and `jointPageCycle a w v` represent the exact same cohomology class
(bridging `PageVacuumCone`, `PageDenominatorArrow`, and `PageDenominatorImage`). -/
theorem imageDenominator_jointPage_class_eq (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    zeroCycleCls (P.imageDenominatorCycle a ⟨_, h⟩) =
      zeroCycleCls (P.jointPageCycle a w v) := by
  let b := P.tuple a
  let E := P.ordinary.Hom b b
  let := DGCat.cohEndRing P.ordinary b
  have hord : zeroCycleCls (P.denominatorCycle a ⟨_, h⟩) =
      zeroCycleCls (P.jointOrdinaryCycle a w v) := by
    have h1 : zeroCycleCls (P.denominatorCycle a ⟨_, h⟩) =
        (P.targetFractions a a).ordinaryAction (X (w, (0 : ℤ)) + X (v, (0 : ℤ)))
          (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) :=
      P.denominatorCycle_class a ⟨_, h⟩
    have hXw : (P.targetFractions a a).ordinaryAction (X (w, (0 : ℤ)))
          (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) =
        P.ordinaryCoeff a (w, 0) :=
      (P.target_X a a (w, 0) 1).trans ((DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _))
    have hXv : (P.targetFractions a a).ordinaryAction (X (v, (0 : ℤ)))
          (E.cls (P.ordinary.id b) (P.ordinary.id_closed b)) =
        P.ordinaryCoeff a (v, 0) :=
      (P.target_X a a (v, 0) 1).trans ((DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _))
    have h2 : zeroCycleCls (P.jointOrdinaryCycle a w v) =
        P.ordinaryCoeff a (w, 0) + P.ordinaryCoeff a (v, 0) :=
      (zeroCycleCls_add (P.ordinaryZeroCycle a w) (P.ordinaryZeroCycle a v)).trans
        (congrArg₂ (· + ·) (P.ordinaryZeroCycle_class a w) (P.ordinaryZeroCycle_class a v))
    rw [h1, map_add, LinearMap.add_apply, hXw, hXv, h2]
  rw [zeroCycleCls_map, hord, ← zeroCycleCls_map]
  rfl

/-- **Section 3 Unifying Package (`PageDenominatorLocalizationPackage`)**:
bundles `PageDenominatorArrow`, `PageDenominatorAction`, and `PageDenominatorImage`
for a fixed `P : DetectionPageSewing S loops lifts`. -/
structure PageDenominatorLocalizationPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) where
  /-- Every admitted denominator acts neutrally on the ordinary identity class. -/
  class_bidegree_zero : ∀ (a : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin),
    zeroCycleCls (P.denominatorCycle a d) ∈ (P.ordinary.Hom (P.tuple a) (P.tuple a)).Hdeg 0 0
  /-- Multiplicative monoid action of `oneColorDenominators` on `End (P.hullTuple a q)`. -/
  ordinaryAction : ∀ (a : S.Tuple) (q : ℤ),
    SweepAlgebra.oneColorDenominators loops.atPin →* End (P.hullTuple a q)
  /-- Target denominators coincide with the monoid range of `ordinaryAction`. -/
  targetDenom_eq_range : ∀ (a : S.Tuple) (q : ℤ),
    P.targetDenominators a q = MonoidHom.mrange (ordinaryAction a q)
  /-- Pairwise commutativity of target denominators. -/
  targetDenom_comm : ∀ (a : S.Tuple) (q : ℤ) (s t : P.targetDenominators a q), s * t = t * s
  /-- Exact match between `denominatorArrow` at shift `0` and `hullJointArrow`. -/
  matches_hullJoint : ∀ (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin),
    (P.denominatorArrow a 0 ⟨_, h⟩).asHom = P.hullJointArrow a w v
  /-- Two-sided localized Hom invertibility: postcomposition quasi-isomorphism and
  precomposition cohomology bijection. -/
  twoSided_hom_invertible : ∀ (a b : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin),
    let zB := P.imageDenominatorCycle b d
    let zA := P.imageDenominatorCycle a d
    (S.initialSewing.localized.postComp zB.val.val zB.val.property zB.property
      (P.loc.obj (P.tuple a))).QuasiIso ∧
    Function.Bijective
      (fun x : (S.initialSewing.localized.Hom (P.loc.obj (P.tuple a))
          (P.loc.obj (P.tuple b))).H =>
        (S.initialSewing.localized.comp _ _ _).mapH₂ x (zeroCycleCls zA))
  /-- Unit-group monoid action of `oneColorDenominators` on every translated localized object. -/
  localizedUnitAction : ∀ (b : S.Tuple) (q : ℤ),
    SweepAlgebra.oneColorDenominators loops.atPin →*
      (End (DGHomotopyCategory.of k
        (⟨P.loc.obj (P.tuple b), q⟩ : DGCat.InternalTranslate S.initialSewing.localized)))ˣ
  /-- Global Yoneda cone acyclicity across all objects of `S.initialSewing.localized`. -/
  global_cone_acyclic : ∀ (b : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin)
    (A : S.initialSewing.localized.Obj),
    let z := P.imageDenominatorCycle b d
    ((DGCat.RightModule.cone
        (S.initialSewing.localized.yonedaArrow z.val.val z.val.property z.property)).obj
      A).Acyclic

/-- Canonical constructor of `PageDenominatorLocalizationPackage` requiring no extra assumptions
beyond `P : DetectionPageSewing S loops lifts`. -/
def mkPageDenominatorLocalizationPackage : PageDenominatorLocalizationPackage S loops lifts P where
  class_bidegree_zero a d := zeroCycleCls_mem_Hdeg (P.denominatorCycle a d)
  ordinaryAction := P.denominatorAction
  targetDenom_eq_range := P.targetDenominators_eq_range
  targetDenom_comm := targetDenominators_comm P
  matches_hullJoint := denominatorArrow_eq_hullJointArrow P
  twoSided_hom_invertible a b d :=
    ⟨P.imageDenominator_postComp_quasiIso a b d, imageDenominator_preComp_bijective P a b d⟩
  localizedUnitAction := imageDenominatorUnitAction P
  global_cone_acyclic := P.imageDenominator_cone_acyclic

end DenominatorImageLocalization

end PageDenominatorLocalization

/-!
## Section 4: Page Verdier Fractions, Source Fractions & Quotient Comparison
-/

section PageVerdierQuotientComparison

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}
  (P : DetectionPageSewing S loops lifts)

section VerdierQuotientAndJointCones

/-- **Cross-leaf inclusion `jointConeGenerators ≤ denominatorCones`** (bridging
`PageVerdierCone` and `PageVerdierFractions`, F l.3151–3153): whenever `X (w, 0) + X (v, 0)`
passes the rational pin test, every two-word cone generator belongs to the global
denominator cone class `P.denominatorCones`. -/
theorem jointConeGenerators_le_denominatorCones (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    P.jointConeGenerators w v ≤ P.denominatorCones := by
  rintro Z ⟨a, i, p, hT⟩
  exact ⟨a, 0, ⟨_, h⟩, i, p, by rwa [denominatorArrow_eq_hullJointArrow P a w v h]⟩

/-- The thick closure of `P.jointConeGenerators w v` is contained in `thick P.denominatorCones`
whenever `X (w, 0) + X (v, 0)` passes the rational pin test (F l.3151–3153). -/
theorem thick_jointConeGenerators_le (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    thick (P.jointConeGenerators w v) ≤ thick P.denominatorCones :=
  (thick_le_iff (P.jointConeGenerators w v) (thick P.denominatorCones)).2 fun Z hZ =>
    le_thick P.denominatorCones Z (jointConeGenerators_le_denominatorCones P w v h Z hZ)

/-- Every pinned two-word arrow `P.hullJointArrow a w v` becomes an isomorphism in the full
completed page quotient `P.pageQuotientFunctor` (F l.3151–3153). -/
theorem hullJointArrow_isIso_pageQuotient (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    IsIso (P.pageQuotientFunctor.map (P.hullJointArrow a w v)) := by
  rw [← denominatorArrow_eq_hullJointArrow P a w v h]
  exact P.denominatorArrow_isIso a 0 ⟨_, h⟩

/-- Every object in `thick P.denominatorCones` vanishes in the completed page quotient
`P.pageQuotientFunctor` (F l.3151–3153). -/
theorem thick_denominatorCones_isZero_pageQuotient {Z : P.tupleHull}
    (hZ : thick P.denominatorCones Z) :
    IsZero (P.pageQuotientFunctor.obj Z) :=
  (toKaroubi _).map_isZero (quotient_zero_of_mem (thick P.denominatorCones) hZ)

/-- Every generator in `P.denominatorCones` vanishes in the completed page quotient. -/
theorem denominatorCones_isZero_pageQuotient {Z : P.tupleHull} (hZ : P.denominatorCones Z) :
    IsZero (P.pageQuotientFunctor.obj Z) :=
  thick_denominatorCones_isZero_pageQuotient P (le_thick P.denominatorCones Z hZ)

/-- Every finite product in `P.targetDenominators a q` maps to an isomorphism under
`P.pageQuotientFunctor` (F l.3151–3153, 3174–3177). -/
theorem pageQuotient_targetDenominator_isIso (a : S.Tuple) (q : ℤ)
    (s : P.targetDenominators a q) :
    IsIso (P.pageQuotientFunctor.map s.val.asHom) := by
  obtain ⟨d, hd⟩ := (targetDenominators_mem_iff P a q s.val).mp s.property
  rw [← hd]
  exact P.denominatorArrow_isIso a q d

/-- **Unit-group monoid action of `oneColorDenominators` in the completed page quotient**
(bridging `PageDenominatorAction` and `PageVerdierFractions`, F l.3151–3177). -/
def pageQuotientDenominatorUnits (a : S.Tuple) (q : ℤ) :
    SweepAlgebra.oneColorDenominators loops.atPin →*
      (End (P.pageQuotientFunctor.obj (P.hullTuple a q)))ˣ :=
  let toEnd : SweepAlgebra.oneColorDenominators loops.atPin →*
      End (P.pageQuotientFunctor.obj (P.hullTuple a q)) :=
    { toFun := fun d => End.of (P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom)
      map_one' := by
        apply End.ext
        rw [denominatorArrow_asHom_one, P.pageQuotientFunctor.map_id]
        rfl
      map_mul' := fun d e => by
        apply End.ext
        rw [denominatorArrow_asHom_mul, P.pageQuotientFunctor.map_comp]
        rfl }
  Units.liftRight toEnd
    (fun d =>
      letI := P.denominatorArrow_isIso a q d
      let f := P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom
      Units.mk (End.of f) (End.of (inv f)) (End.ext (IsIso.inv_hom_id f))
        (End.ext (IsIso.hom_inv_id f)))
    (fun _ => rfl)

end VerdierQuotientAndJointCones

section TwoSidedRoofCalculus

/-- Target-side zero detection in the completed page quotient (F l.3155–3177):
`P.pageQuotientFunctor.map x = 0` iff some single admitted polynomial annihilates `x` on the
target. -/
theorem pageQuotient_map_eq_zero_iff_target (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) (x : P.hullTuple a q ⟶ P.hullTuple b r) :
    P.pageQuotientFunctor.map x = 0 ↔
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        x ≫ (P.denominatorArrow b r d).asHom = 0 := by
  have hiff := ((P.pageQuotient_polynomialFractions a b q r h).2 x 0).1
  simpa only [Functor.map_zero, zero_comp] using hiff

/-- Source-side zero detection in the completed page quotient (F l.3155–3177):
`P.pageQuotientFunctor.map x = 0` iff some single admitted polynomial annihilates `x` on the
source. -/
theorem pageQuotient_map_eq_zero_iff_source (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) (x : P.hullTuple a q ⟶ P.hullTuple b r) :
    P.pageQuotientFunctor.map x = 0 ↔
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        (P.denominatorArrow a q d).asHom ≫ x = 0 := by
  have hiff := ((P.pageQuotient_polynomialFractions a b q r h).2 x 0).2
  simpa only [Functor.map_zero, comp_zero] using hiff

/-- **Direct equivalence of target torsion and source torsion** (bridging `PageVerdierFractions`
and `PageSourceFractions`, F l.3155–3177): under `P.PageEndComparison b r`, two ordinary
morphisms `x, y : P.hullTuple a q ⟶ P.hullTuple b r` are equalized by a target denominator
iff they are equalized by a source denominator. -/
theorem pageQuotient_target_torsion_iff_source_torsion (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) (x y : P.hullTuple a q ⟶ P.hullTuple b r) :
    (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) ↔
      (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        (P.denominatorArrow a q d).asHom ≫ x = (P.denominatorArrow a q d).asHom ≫ y) :=
  ((P.pageQuotient_polynomialFractions a b q r h).2 x y).1.symm.trans
    ((P.pageQuotient_polynomialFractions a b q r h).2 x y).2

/-- Target-side common denominator for a pair of quotient morphisms (F l.3155–3177). -/
theorem pageQuotient_clear_pair_target (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r)
    (f₁ f₂ : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)) :
    ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
      (x₁ x₂ : P.hullTuple a q ⟶ P.hullTuple b r),
      f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d).asHom =
        P.pageQuotientFunctor.map x₁ ∧
      f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d).asHom =
        P.pageQuotientFunctor.map x₂ := by
  obtain ⟨d₁, x₁, h₁⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f₁).1
  obtain ⟨d₂, x₂, h₂⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f₂).1
  refine ⟨d₁ * d₂, x₁ ≫ (P.denominatorArrow b r d₂).asHom,
    x₂ ≫ (P.denominatorArrow b r d₁).asHom, ?_, ?_⟩
  · calc
      f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom
          = f₁ ≫ P.pageQuotientFunctor.map
              ((P.denominatorArrow b r d₁).asHom ≫ (P.denominatorArrow b r d₂).asHom) := by
            rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm]
      _ = (f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom) ≫
            P.pageQuotientFunctor.map (P.denominatorArrow b r d₂).asHom := by
            rw [Functor.map_comp, Category.assoc]
      _ = P.pageQuotientFunctor.map x₁ ≫
            P.pageQuotientFunctor.map (P.denominatorArrow b r d₂).asHom := by rw [h₁]
      _ = P.pageQuotientFunctor.map (x₁ ≫ (P.denominatorArrow b r d₂).asHom) := by
            rw [Functor.map_comp]
  · calc
      f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom
          = f₂ ≫ P.pageQuotientFunctor.map
              ((P.denominatorArrow b r d₂).asHom ≫ (P.denominatorArrow b r d₁).asHom) := by
            rw [denominatorArrow_asHom_mul]
      _ = (f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₂).asHom) ≫
            P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom := by
            rw [Functor.map_comp, Category.assoc]
      _ = P.pageQuotientFunctor.map x₂ ≫
            P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom := by rw [h₂]
      _ = P.pageQuotientFunctor.map (x₂ ≫ (P.denominatorArrow b r d₁).asHom) := by
            rw [Functor.map_comp]

/-- Source-side common denominator for a pair of quotient morphisms (F l.3155–3177). -/
theorem pageQuotient_clear_pair_source (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r)
    (f₁ f₂ : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)) :
    ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
      (x₁ x₂ : P.hullTuple a q ⟶ P.hullTuple b r),
      P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom ≫ f₁ =
        P.pageQuotientFunctor.map x₁ ∧
      P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom ≫ f₂ =
        P.pageQuotientFunctor.map x₂ := by
  obtain ⟨d₁, x₁, h₁⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f₁).2
  obtain ⟨d₂, x₂, h₂⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f₂).2
  refine ⟨d₁ * d₂, (P.denominatorArrow a q d₂).asHom ≫ x₁,
    (P.denominatorArrow a q d₁).asHom ≫ x₂, ?_, ?_⟩
  · calc
      P.pageQuotientFunctor.map (P.denominatorArrow a q (d₁ * d₂)).asHom ≫ f₁
          = P.pageQuotientFunctor.map (P.denominatorArrow a q d₂).asHom ≫
              (P.pageQuotientFunctor.map (P.denominatorArrow a q d₁).asHom ≫ f₁) := by
            rw [denominatorArrow_asHom_mul, Functor.map_comp, Category.assoc]
      _ = P.pageQuotientFunctor.map (P.denominatorArrow a q d₂).asHom ≫
            P.pageQuotientFunctor.map x₁ := by rw [h₁]
      _ = P.pageQuotientFunctor.map ((P.denominatorArrow a q d₂).asHom ≫ x₁) := by
            rw [Functor.map_comp]
  · calc
      P.pageQuotientFunctor.map (P.denominatorArrow a q (d₁ * d₂)).asHom ≫ f₂
          = P.pageQuotientFunctor.map (P.denominatorArrow a q d₁).asHom ≫
              (P.pageQuotientFunctor.map (P.denominatorArrow a q d₂).asHom ≫ f₂) := by
            rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
              Category.assoc]
      _ = P.pageQuotientFunctor.map (P.denominatorArrow a q d₁).asHom ≫
            P.pageQuotientFunctor.map x₂ := by rw [h₂]
      _ = P.pageQuotientFunctor.map ((P.denominatorArrow a q d₁).asHom ≫ x₂) := by
            rw [Functor.map_comp]

/-- Target-side common denominator for any finite family of quotient morphisms (F l.3155–3177). -/
theorem pageQuotient_clear_finset_target {ι : Type*} (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) (s : Finset ι)
    (f : ι → (P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r))) :
    ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
      ∀ i ∈ s, ∃ x : P.hullTuple a q ⟶ P.hullTuple b r,
        f i ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d).asHom =
          P.pageQuotientFunctor.map x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert j t hj ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    obtain ⟨d₂, x₂, hx₂⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 (f j)).1
    refine ⟨d₁ * d₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · refine ⟨x₂ ≫ (P.denominatorArrow b r d₁).asHom, ?_⟩
      rw [denominatorArrow_asHom_mul, Functor.map_comp, ← Category.assoc, hx₂, Functor.map_comp]
    · obtain ⟨x₁, hx₁⟩ := hd₁ i hit
      refine ⟨x₁ ≫ (P.denominatorArrow b r d₂).asHom, ?_⟩
      rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
        ← Category.assoc, hx₁, Functor.map_comp]

/-- Source-side common denominator for any finite family of quotient morphisms (F l.3155–3177). -/
theorem pageQuotient_clear_finset_source {ι : Type*} (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) (s : Finset ι)
    (f : ι → (P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r))) :
    ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
      ∀ i ∈ s, ∃ x : P.hullTuple a q ⟶ P.hullTuple b r,
        P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom ≫ f i =
          P.pageQuotientFunctor.map x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert j t hj ih =>
    obtain ⟨d₁, hd₁⟩ := ih
    obtain ⟨d₂, x₂, hx₂⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 (f j)).2
    refine ⟨d₁ * d₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · refine ⟨(P.denominatorArrow a q d₁).asHom ≫ x₂, ?_⟩
      rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
        Category.assoc, hx₂, Functor.map_comp]
    · obtain ⟨x₁, hx₁⟩ := hd₁ i hit
      refine ⟨(P.denominatorArrow a q d₂).asHom ≫ x₁, ?_⟩
      rw [denominatorArrow_asHom_mul, Functor.map_comp, Category.assoc, hx₁, Functor.map_comp]

/-- Explicit roof-addition formula on the target side (F l.3155–3177). -/
theorem pageQuotient_roof_add_target (a b : S.Tuple) (q r : ℤ)
    {f₁ f₂ : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {d₁ d₂ : SweepAlgebra.oneColorDenominators loops.atPin}
    {x₁ x₂ : P.hullTuple a q ⟶ P.hullTuple b r}
    (h₁ : f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom =
      P.pageQuotientFunctor.map x₁)
    (h₂ : f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₂).asHom =
      P.pageQuotientFunctor.map x₂) :
    (f₁ + f₂) ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom =
      P.pageQuotientFunctor.map
        (x₁ ≫ (P.denominatorArrow b r d₂).asHom + x₂ ≫ (P.denominatorArrow b r d₁).asHom) := by
  have ha : f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom =
      P.pageQuotientFunctor.map (x₁ ≫ (P.denominatorArrow b r d₂).asHom) := by
    rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
      ← Category.assoc, h₁, Functor.map_comp]
  have hb : f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom =
      P.pageQuotientFunctor.map (x₂ ≫ (P.denominatorArrow b r d₁).asHom) := by
    rw [denominatorArrow_asHom_mul, Functor.map_comp, ← Category.assoc, h₂, Functor.map_comp]
  rw [add_comp, ha, hb, Functor.map_add]

/-- Explicit roof-addition formula on the source side (F l.3155–3177). -/
theorem pageQuotient_roof_add_source (a b : S.Tuple) (q r : ℤ)
    {f₁ f₂ : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {d₁ d₂ : SweepAlgebra.oneColorDenominators loops.atPin}
    {x₁ x₂ : P.hullTuple a q ⟶ P.hullTuple b r}
    (h₁ : P.pageQuotientFunctor.map (P.denominatorArrow a q d₁).asHom ≫ f₁ =
      P.pageQuotientFunctor.map x₁)
    (h₂ : P.pageQuotientFunctor.map (P.denominatorArrow a q d₂).asHom ≫ f₂ =
      P.pageQuotientFunctor.map x₂) :
    P.pageQuotientFunctor.map (P.denominatorArrow a q (d₁ * d₂)).asHom ≫ (f₁ + f₂) =
      P.pageQuotientFunctor.map
        ((P.denominatorArrow a q d₂).asHom ≫ x₁ + (P.denominatorArrow a q d₁).asHom ≫ x₂) := by
  have ha : P.pageQuotientFunctor.map (P.denominatorArrow a q (d₁ * d₂)).asHom ≫ f₁ =
      P.pageQuotientFunctor.map ((P.denominatorArrow a q d₂).asHom ≫ x₁) := by
    rw [denominatorArrow_asHom_mul, Functor.map_comp, Category.assoc, h₁, Functor.map_comp]
  have hb : P.pageQuotientFunctor.map (P.denominatorArrow a q (d₁ * d₂)).asHom ≫ f₂ =
      P.pageQuotientFunctor.map ((P.denominatorArrow a q d₁).asHom ≫ x₂) := by
    rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
      Category.assoc, h₂, Functor.map_comp]
  rw [comp_add, ha, hb, Functor.map_add]

/-- **Roof composition in the completed page quotient** (F l.3155–3177):
given a target-cleared roof `f ≫ Q(d₁) = Q(x)` from `(a, q)` to `(b, r)` and any morphism
`g` from `(b, r)` to `(e, s)` under `P.PageEndComparison e s`, the composite `f ≫ g` admits
an explicit target-cleared roof with numerator `x ≫ z`. -/
theorem pageQuotient_roof_comp_target (a b e : S.Tuple) (q r s : ℤ)
    (he : P.PageEndComparison e s)
    {f : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {g : P.pageQuotientFunctor.obj (P.hullTuple b r) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple e s)}
    {d₁ : SweepAlgebra.oneColorDenominators loops.atPin}
    {x : P.hullTuple a q ⟶ P.hullTuple b r}
    (hf : f ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom =
      P.pageQuotientFunctor.map x) :
    ∃ (d₃ : SweepAlgebra.oneColorDenominators loops.atPin)
      (z : P.hullTuple b r ⟶ P.hullTuple e s),
      (f ≫ g) ≫ P.pageQuotientFunctor.map (P.denominatorArrow e s d₃).asHom =
        P.pageQuotientFunctor.map (x ≫ z) := by
  have := P.denominatorArrow_isIso b r d₁
  let g' := inv (P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom) ≫ g
  obtain ⟨d₃, z, hz⟩ := ((P.pageQuotient_polynomialFractions b e r s he).1 g').1
  refine ⟨d₃, z, ?_⟩
  calc
    (f ≫ g) ≫ P.pageQuotientFunctor.map (P.denominatorArrow e s d₃).asHom
        = (f ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom) ≫
            (g' ≫ P.pageQuotientFunctor.map (P.denominatorArrow e s d₃).asHom) := by
          simp only [g', Category.assoc, IsIso.hom_inv_id_assoc]
    _ = P.pageQuotientFunctor.map x ≫ P.pageQuotientFunctor.map z := by rw [hf, hz]
    _ = P.pageQuotientFunctor.map (x ≫ z) := (P.pageQuotientFunctor.map_comp x z).symm

/-- **Exact roof equality criterion on the target side** (F l.3155–3177):
two target-cleared roofs `f₁ = Q(x₁)/Q(d₁)` and `f₂ = Q(x₂)/Q(d₂)` represent the same
morphism in the completed page quotient iff some `d` equalizes `x₁ ≫ d₂` and `x₂ ≫ d₁`
in `P.tupleHull`. -/
theorem pageQuotient_roof_eq_iff_target (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r)
    {f₁ f₂ : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {d₁ d₂ : SweepAlgebra.oneColorDenominators loops.atPin}
    {x₁ x₂ : P.hullTuple a q ⟶ P.hullTuple b r}
    (h₁ : f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₁).asHom =
      P.pageQuotientFunctor.map x₁)
    (h₂ : f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d₂).asHom =
      P.pageQuotientFunctor.map x₂) :
    f₁ = f₂ ↔
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        x₁ ≫ (P.denominatorArrow b r (d₂ * d)).asHom =
          x₂ ≫ (P.denominatorArrow b r (d₁ * d)).asHom := by
  have := P.denominatorArrow_isIso b r (d₁ * d₂)
  have hf₁ : f₁ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom =
      P.pageQuotientFunctor.map (x₁ ≫ (P.denominatorArrow b r d₂).asHom) := by
    rw [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Functor.map_comp,
      ← Category.assoc, h₁, Functor.map_comp]
  have hf₂ : f₂ ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom =
      P.pageQuotientFunctor.map (x₂ ≫ (P.denominatorArrow b r d₁).asHom) := by
    rw [denominatorArrow_asHom_mul, Functor.map_comp, ← Category.assoc, h₂, Functor.map_comp]
  constructor
  · intro heq
    have hmap : P.pageQuotientFunctor.map (x₁ ≫ (P.denominatorArrow b r d₂).asHom) =
        P.pageQuotientFunctor.map (x₂ ≫ (P.denominatorArrow b r d₁).asHom) := by
      rw [← hf₁, ← hf₂, heq]
    obtain ⟨d, hd⟩ := ((P.pageQuotient_polynomialFractions a b q r h).2 _ _).1.mp hmap
    refine ⟨d, ?_⟩
    simpa only [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Category.assoc] using hd
  · rintro ⟨d, hd⟩
    have hd' : (x₁ ≫ (P.denominatorArrow b r d₂).asHom) ≫ (P.denominatorArrow b r d).asHom =
        (x₂ ≫ (P.denominatorArrow b r d₁).asHom) ≫ (P.denominatorArrow b r d).asHom := by
      simpa only [denominatorArrow_asHom_mul, denominatorArrow_asHom_comm, Category.assoc] using hd
    have hmap := ((P.pageQuotient_polynomialFractions a b q r h).2 _ _).1.mpr ⟨d, hd'⟩
    exact (cancel_mono (P.pageQuotientFunctor.map (P.denominatorArrow b r (d₁ * d₂)).asHom)).mp
      (hf₁.trans (hmap.trans hf₂.symm))

/-- **Ordinary-denominator isomorphism certificate in the completed page quotient**:
if `x : P.hullTuple a q ⟶ P.hullTuple b r` and `y : P.hullTuple b r ⟶ P.hullTuple a q`
compose in both directions to admitted denominator arrows, then `P.pageQuotientFunctor.map x`
is an isomorphism (F l.3151–3177). -/
theorem pageQuotient_iso_of_ordinary_denominators (a b : S.Tuple) (q r : ℤ)
    (x : P.hullTuple a q ⟶ P.hullTuple b r) (y : P.hullTuple b r ⟶ P.hullTuple a q)
    (d₁ d₂ : SweepAlgebra.oneColorDenominators loops.atPin)
    (hxy : x ≫ y = (P.denominatorArrow a q d₁).asHom)
    (hyx : y ≫ x = (P.denominatorArrow b r d₂).asHom) :
    IsIso (P.pageQuotientFunctor.map x) := by
  have := P.denominatorArrow_isIso a q d₁
  have := P.denominatorArrow_isIso b r d₂
  let Q := P.pageQuotientFunctor
  let rInv := Q.map y ≫ inv (Q.map (P.denominatorArrow a q d₁).asHom)
  let lInv := inv (Q.map (P.denominatorArrow b r d₂).asHom) ≫ Q.map y
  have hr : Q.map x ≫ rInv = 𝟙 _ := by
    simp only [rInv, ← Category.assoc, ← Q.map_comp, hxy, IsIso.hom_inv_id]
  have hl : lInv ≫ Q.map x = 𝟙 _ := by
    simp only [lInv, Category.assoc, ← Q.map_comp, hyx, IsIso.inv_hom_id]
  have hrl : lInv = rInv := calc
    lInv = lInv ≫ 𝟙 _ := (Category.comp_id lInv).symm
    _ = lInv ≫ (Q.map x ≫ rInv) := by rw [hr]
    _ = (lInv ≫ Q.map x) ≫ rInv := (Category.assoc _ _ _).symm
    _ = rInv := by rw [hl, Category.id_comp]
  exact ⟨⟨rInv, hr, hrl ▸ hl⟩⟩

end TwoSidedRoofCalculus

section GeometricComparisonCalculus

/-- Canonical object isomorphism `G(Q(X)) ≅ toKaroubi(F(X))` extracted from
`P.geometricQuotientComparisonFac` (F l.3151–3158). -/
def geometricComparisonObjIso (X : P.tupleHull) :
    P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj X) ≅
      (toKaroubi _).obj (P.loc.perverseFiniteFunctor.obj X) :=
  P.geometricQuotientComparisonFac.app X

/-- Naturality square of `P.geometricQuotientComparisonFac` on any morphism `u : X ⟶ Y`
in `P.tupleHull` (F l.3151–3158). -/
theorem geometricComparison_map_naturality {X Y : P.tupleHull} (u : X ⟶ Y) :
    P.geometricQuotientComparison.map (P.pageQuotientFunctor.map u) ≫
        (geometricComparisonObjIso P Y).hom =
      (geometricComparisonObjIso P X).hom ≫
        (toKaroubi _).map (P.loc.perverseFiniteFunctor.map u) :=
  P.geometricQuotientComparisonFac.hom.naturality u

/-- Conjugation formula expressing `P.geometricQuotientComparison.map (P.pageQuotientFunctor.map u)`
in terms of `P.loc.perverseFiniteFunctor.map u` (F l.3151–3158). -/
theorem geometricComparison_map_eq_conj {X Y : P.tupleHull} (u : X ⟶ Y) :
    P.geometricQuotientComparison.map (P.pageQuotientFunctor.map u) =
      (geometricComparisonObjIso P X).hom ≫
        (toKaroubi _).map (P.loc.perverseFiniteFunctor.map u) ≫
        (geometricComparisonObjIso P Y).inv := by
  have h := geometricComparison_map_naturality P u
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every finite product in `P.targetDenominators a q` is inverted by
`P.loc.perverseFiniteFunctor` (F l.3151–3164). -/
theorem geometricComparison_finiteFunctor_isIso_targetDenom (a : S.Tuple) (q : ℤ)
    (s : P.targetDenominators a q) :
    IsIso (P.loc.perverseFiniteFunctor.map s.val.asHom) := by
  obtain ⟨d, hd⟩ := (targetDenominators_mem_iff P a q s.val).mp s.property
  rw [← hd]
  exact P.finiteFunctor_denominator_isIso a q d

/-- Every pinned two-word arrow `P.hullJointArrow a w v` is inverted by
`P.loc.perverseFiniteFunctor` (bridging `PageVerdierCone`, `PageDenominatorArrow`, and
`PageQuotientComparison`, F l.3151–3164). -/
theorem geometricComparison_finiteFunctor_isIso_jointArrow (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin) :
    IsIso (P.loc.perverseFiniteFunctor.map (P.hullJointArrow a w v)) := by
  rw [← denominatorArrow_eq_hullJointArrow P a w v h]
  exact P.finiteFunctor_denominator_isIso a 0 ⟨_, h⟩

/-- Every admitted denominator arrow is inverted by both `P.geometricQuotientComparison ∘ Q`
and `toKaroubi ∘ P.loc.perverseFiniteFunctor` (F l.3151–3164). -/
theorem geometricComparison_inverts_denominator (a : S.Tuple) (q : ℤ)
    (d : SweepAlgebra.oneColorDenominators loops.atPin) :
    IsIso (P.geometricQuotientComparison.map
        (P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom)) ∧
    IsIso ((toKaroubi _).map
        (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom)) := by
  have := P.denominatorArrow_isIso a q d
  have := P.finiteFunctor_denominator_isIso a q d
  exact ⟨P.geometricQuotientComparison.map_isIso _, (toKaroubi _).map_isIso _⟩

/-- Every object in `thick P.denominatorCones` is annihilated by both
`P.loc.perverseFiniteFunctor` and `P.geometricQuotientComparison ∘ P.pageQuotientFunctor`
(F l.3151–3158). -/
theorem geometricComparison_kills_thick_cones {Z : P.tupleHull}
    (hZ : thick P.denominatorCones Z) :
    IsZero (P.loc.perverseFiniteFunctor.obj Z) ∧
    IsZero (P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj Z)) := by
  have hF : IsZero (P.loc.perverseFiniteFunctor.obj Z) :=
    Triangle.isZero₃_of_isIso₁ _
      (P.loc.perverseFiniteFunctor.map_distinguished _ (contractible_distinguished₁ Z))
      (P.geometric_inverts _
        (ObjectProperty.trW.mk (thick P.denominatorCones) (contractible_distinguished₁ Z) hZ))
  have hG : IsZero (P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj Z)) :=
    ((toKaroubi _).map_isZero hF).of_iso (geometricComparisonObjIso P Z)
  exact ⟨hF, hG⟩

/-- Every cone of a pinned two-word arrow `P.hullJointArrow a w v` is annihilated by both
`P.loc.perverseFiniteFunctor` and `P.geometricQuotientComparison ∘ P.pageQuotientFunctor`. -/
theorem geometricComparison_kills_jointCones (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin)
    (Z : P.tupleHull) (i : P.hullTuple a ⟶ Z) (p : Z ⟶ (P.hullTuple a)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (P.hullJointArrow a w v) i p ∈ distTriang P.tupleHull) :
    IsZero (P.loc.perverseFiniteFunctor.obj Z) ∧
    IsZero (P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj Z)) :=
  geometricComparison_kills_thick_cones P
    (le_thick P.denominatorCones Z
      (jointConeGenerators_le_denominatorCones P w v h Z ⟨a, i, p, hT⟩))

/-- Target-denominator torsion in `P.tupleHull` forces equality under both
`P.loc.perverseFiniteFunctor` and `P.geometricQuotientComparison ∘ P.pageQuotientFunctor`
(F l.3151–3164). -/
theorem geometricComparison_map_eq_of_target_torsion (a b : S.Tuple) (q r : ℤ)
    {x y : P.hullTuple a q ⟶ P.hullTuple b r}
    (d : SweepAlgebra.oneColorDenominators loops.atPin)
    (hd : x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) :
    P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y ∧
    P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) =
      P.geometricQuotientComparison.map (P.pageQuotientFunctor.map y) := by
  have := P.finiteFunctor_denominator_isIso b r d
  have hF : P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y := by
    apply (cancel_mono (P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, hd]
  have hG : P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) =
      P.geometricQuotientComparison.map (P.pageQuotientFunctor.map y) := by
    rw [geometricComparison_map_eq_conj P x, geometricComparison_map_eq_conj P y, hF]
  exact ⟨hF, hG⟩

/-- Source-denominator torsion in `P.tupleHull` forces equality under both
`P.loc.perverseFiniteFunctor` and `P.geometricQuotientComparison ∘ P.pageQuotientFunctor`
(F l.3151–3164). -/
theorem geometricComparison_map_eq_of_source_torsion (a b : S.Tuple) (q r : ℤ)
    {x y : P.hullTuple a q ⟶ P.hullTuple b r}
    (d : SweepAlgebra.oneColorDenominators loops.atPin)
    (hd : (P.denominatorArrow a q d).asHom ≫ x = (P.denominatorArrow a q d).asHom ≫ y) :
    P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y ∧
    P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) =
      P.geometricQuotientComparison.map (P.pageQuotientFunctor.map y) := by
  have := P.finiteFunctor_denominator_isIso a q d
  have hF : P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y := by
    apply (cancel_epi (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, hd]
  have hG : P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) =
      P.geometricQuotientComparison.map (P.pageQuotientFunctor.map y) := by
    rw [geometricComparison_map_eq_conj P x, geometricComparison_map_eq_conj P y, hF]
  exact ⟨hF, hG⟩

/-- Target-roof transport along `P.geometricQuotientComparison` (F l.3151–3177):
if `f ≫ Q(d) = Q(x)`, then the conjugated image of `f` in the geometric Karoubi envelope
satisfies the exact cleared equation with `F(d)` and `F(x)`. -/
theorem geometricComparison_roof_target (a b : S.Tuple) (q r : ℤ)
    {f : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {d : SweepAlgebra.oneColorDenominators loops.atPin}
    {x : P.hullTuple a q ⟶ P.hullTuple b r}
    (hf : f ≫ P.pageQuotientFunctor.map (P.denominatorArrow b r d).asHom =
      P.pageQuotientFunctor.map x) :
    ((geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
        P.geometricQuotientComparison.map f ≫
        (geometricComparisonObjIso P (P.hullTuple b r)).hom) ≫
      (toKaroubi _).map (P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom) =
      (toKaroubi _).map (P.loc.perverseFiniteFunctor.map x) := by
  calc
    ((geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
        P.geometricQuotientComparison.map f ≫
        (geometricComparisonObjIso P (P.hullTuple b r)).hom) ≫
      (toKaroubi _).map (P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom)
        = (geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
            P.geometricQuotientComparison.map f ≫
            (P.geometricQuotientComparison.map
              (P.pageQuotientFunctor.map (P.denominatorArrow b r d).asHom) ≫
              (geometricComparisonObjIso P (P.hullTuple b r)).hom) := by
          simp only [Category.assoc, geometricComparison_map_naturality]
    _ = (geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
          P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) ≫
          (geometricComparisonObjIso P (P.hullTuple b r)).hom := by
          rw [← Category.assoc (P.geometricQuotientComparison.map f),
            ← P.geometricQuotientComparison.map_comp, hf]
    _ = (toKaroubi _).map (P.loc.perverseFiniteFunctor.map x) := by
          rw [geometricComparison_map_naturality, Iso.inv_hom_id_assoc]

/-- Source-roof transport along `P.geometricQuotientComparison` (F l.3151–3177). -/
theorem geometricComparison_roof_source (a b : S.Tuple) (q r : ℤ)
    {f : P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)}
    {d : SweepAlgebra.oneColorDenominators loops.atPin}
    {x : P.hullTuple a q ⟶ P.hullTuple b r}
    (hf : P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom ≫ f =
      P.pageQuotientFunctor.map x) :
    (toKaroubi _).map (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom) ≫
      ((geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
        P.geometricQuotientComparison.map f ≫
        (geometricComparisonObjIso P (P.hullTuple b r)).hom) =
      (toKaroubi _).map (P.loc.perverseFiniteFunctor.map x) := by
  have hnat : (toKaroubi _).map (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom) ≫
      (geometricComparisonObjIso P (P.hullTuple a q)).inv =
      (geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
        P.geometricQuotientComparison.map
          (P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom) := by
    rw [Iso.comp_inv_eq, Category.assoc, geometricComparison_map_naturality, Iso.inv_hom_id_assoc]
  calc
    (toKaroubi _).map (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom) ≫
      ((geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
        P.geometricQuotientComparison.map f ≫
        (geometricComparisonObjIso P (P.hullTuple b r)).hom)
        = (geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
            (P.geometricQuotientComparison.map
              (P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom) ≫
              P.geometricQuotientComparison.map f) ≫
            (geometricComparisonObjIso P (P.hullTuple b r)).hom := by
          simp only [← Category.assoc, hnat]
    _ = (geometricComparisonObjIso P (P.hullTuple a q)).inv ≫
          P.geometricQuotientComparison.map (P.pageQuotientFunctor.map x) ≫
          (geometricComparisonObjIso P (P.hullTuple b r)).hom := by
          rw [← P.geometricQuotientComparison.map_comp, hf]
    _ = (toKaroubi _).map (P.loc.perverseFiniteFunctor.map x) := by
          rw [geometricComparison_map_naturality, Iso.inv_hom_id_assoc]

/-- **Sharp faithfulness criterion for `P.geometricQuotientComparison`** (bridging
`PageVerdierFractions`, `PageSourceFractions`, and `PageQuotientComparison`, F l.3151–3177):
under `P.PageEndComparison b r`, `P.geometricQuotientComparison` is injective on morphisms
from `Q(hullTuple a q)` to `Q(hullTuple b r)` if and only if `P.loc.perverseFiniteFunctor`
reflects target-denominator torsion on `hullTuple a q ⟶ hullTuple b r`. -/
theorem geometricComparison_faithful_iff_reflects_targetTorsion (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) :
    Function.Injective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ x y : P.hullTuple a q ⟶ P.hullTuple b r,
        P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y →
        ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
          x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom := by
  let Q := P.pageQuotientFunctor
  let G := P.geometricQuotientComparison
  let F := P.loc.perverseFiniteFunctor
  constructor
  · intro hinj x y hF
    have hG : G.map (Q.map x) = G.map (Q.map y) := by
      rw [geometricComparison_map_eq_conj P x, geometricComparison_map_eq_conj P y, hF]
    exact ((P.pageQuotient_polynomialFractions a b q r h).2 x y).1.mp (hinj hG)
  · intro hrefl f₁ f₂ hG
    obtain ⟨d, x₁, x₂, h₁, h₂⟩ := pageQuotient_clear_pair_target P a b q r h f₁ f₂
    have := P.denominatorArrow_isIso b r d
    have hGx : G.map (Q.map x₁) = G.map (Q.map x₂) := by
      rw [← h₁, ← h₂, G.map_comp, G.map_comp, hG]
    have hJ : (toKaroubi _).map (F.map x₁) = (toKaroubi _).map (F.map x₂) := by
      have h1 := geometricComparison_map_naturality P x₁
      have h2 := geometricComparison_map_naturality P x₂
      apply (cancel_epi (geometricComparisonObjIso P (P.hullTuple a q)).hom).mp
      rw [← h1, ← h2, hGx]
    have hF : F.map x₁ = F.map x₂ := (toKaroubi _).map_injective hJ
    have hQx : Q.map x₁ = Q.map x₂ :=
      ((P.pageQuotient_polynomialFractions a b q r h).2 x₁ x₂).1.mpr (hrefl x₁ x₂ hF)
    exact (cancel_mono (Q.map (P.denominatorArrow b r d).asHom)).mp (h₁.trans (hQx.trans h₂.symm))

/-- Dual faithfulness criterion via source-denominator torsion reflection (F l.3151–3177). -/
theorem geometricComparison_faithful_iff_reflects_sourceTorsion (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) :
    Function.Injective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ x y : P.hullTuple a q ⟶ P.hullTuple b r,
        P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y →
        ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
          (P.denominatorArrow a q d).asHom ≫ x = (P.denominatorArrow a q d).asHom ≫ y := by
  rw [geometricComparison_faithful_iff_reflects_targetTorsion P a b q r h]
  exact forall₂_congr fun x y => imp_congr_right fun _ =>
    pageQuotient_target_torsion_iff_source_torsion P a b q r h x y

/-- **Sharp fullness criterion for `P.geometricQuotientComparison`** (bridging
`PageVerdierFractions`, `PageSourceFractions`, and `PageQuotientComparison`, F l.3151–3177):
under `P.PageEndComparison b r`, `P.geometricQuotientComparison` is surjective on morphisms
from `Q(hullTuple a q)` to `Q(hullTuple b r)` if and only if every morphism
`g : F(hullTuple a q) ⟶ F(hullTuple b r)` clears on the target by a single admitted
denominator arrow. -/
theorem geometricComparison_full_iff_clears_target (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) :
    Function.Surjective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ g : P.loc.perverseFiniteFunctor.obj (P.hullTuple a q) ⟶
          P.loc.perverseFiniteFunctor.obj (P.hullTuple b r),
        ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
          (x : P.hullTuple a q ⟶ P.hullTuple b r),
          g ≫ P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom =
            P.loc.perverseFiniteFunctor.map x := by
  let Q := P.pageQuotientFunctor
  let G := P.geometricQuotientComparison
  let F := P.loc.perverseFiniteFunctor
  let eA := geometricComparisonObjIso P (P.hullTuple a q)
  let eB := geometricComparisonObjIso P (P.hullTuple b r)
  constructor
  · intro hsurj g
    obtain ⟨f, hf⟩ := hsurj (eA.hom ≫ (toKaroubi _).map g ≫ eB.inv)
    obtain ⟨d, x, hfx⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f).1
    refine ⟨d, x, ?_⟩
    have hroof := geometricComparison_roof_target P a b q r hfx
    rw [hf] at hroof
    have hJ : (toKaroubi _).map (g ≫ F.map (P.denominatorArrow b r d).asHom) =
        (toKaroubi _).map (F.map x) := by
      simpa only [eA, eB, Functor.map_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id] using hroof
    exact (toKaroubi _).map_injective hJ
  · intro hclear u
    let g : F.obj (P.hullTuple a q) ⟶ F.obj (P.hullTuple b r) :=
      (toKaroubi _).preimage (eA.inv ≫ u ≫ eB.hom)
    obtain ⟨d, x, hgx⟩ := hclear g
    have := P.denominatorArrow_isIso b r d
    have := P.finiteFunctor_denominator_isIso b r d
    let f : Q.obj (P.hullTuple a q) ⟶ Q.obj (P.hullTuple b r) :=
      Q.map x ≫ inv (Q.map (P.denominatorArrow b r d).asHom)
    refine ⟨f, ?_⟩
    have hfx : f ≫ Q.map (P.denominatorArrow b r d).asHom = Q.map x := by
      simp only [f, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hroof := geometricComparison_roof_target P a b q r hfx
    have hJ : (eA.inv ≫ u ≫ eB.hom) ≫ (toKaroubi _).map (F.map (P.denominatorArrow b r d).asHom) =
        (toKaroubi _).map (F.map x) := by
      rw [← (toKaroubi _).map_preimage (eA.inv ≫ u ≫ eB.hom)]
      change (toKaroubi _).map g ≫ (toKaroubi _).map (F.map (P.denominatorArrow b r d).asHom) = _
      rw [← Functor.map_comp, hgx]
    have hconj : eA.inv ≫ G.map f ≫ eB.hom = eA.inv ≫ u ≫ eB.hom :=
      (cancel_mono ((toKaroubi _).map (F.map (P.denominatorArrow b r d).asHom))).mp
        (hroof.trans hJ.symm)
    have h1 : G.map f ≫ eB.hom = u ≫ eB.hom := (cancel_epi eA.inv).mp hconj
    exact (cancel_mono eB.hom).mp h1

/-- Dual fullness criterion via source-denominator clearing (F l.3151–3177). -/
theorem geometricComparison_full_iff_clears_source (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r) :
    Function.Surjective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ g : P.loc.perverseFiniteFunctor.obj (P.hullTuple a q) ⟶
          P.loc.perverseFiniteFunctor.obj (P.hullTuple b r),
        ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
          (x : P.hullTuple a q ⟶ P.hullTuple b r),
          P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom ≫ g =
            P.loc.perverseFiniteFunctor.map x := by
  let Q := P.pageQuotientFunctor
  let G := P.geometricQuotientComparison
  let F := P.loc.perverseFiniteFunctor
  let eA := geometricComparisonObjIso P (P.hullTuple a q)
  let eB := geometricComparisonObjIso P (P.hullTuple b r)
  constructor
  · intro hsurj g
    obtain ⟨f, hf⟩ := hsurj (eA.hom ≫ (toKaroubi _).map g ≫ eB.inv)
    obtain ⟨d, x, hfx⟩ := ((P.pageQuotient_polynomialFractions a b q r h).1 f).2
    refine ⟨d, x, ?_⟩
    have hroof := geometricComparison_roof_source P a b q r hfx
    rw [hf] at hroof
    have hJ : (toKaroubi _).map (F.map (P.denominatorArrow a q d).asHom ≫ g) =
        (toKaroubi _).map (F.map x) := by
      simpa only [eA, eB, Functor.map_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id] using hroof
    exact (toKaroubi _).map_injective hJ
  · intro hclear u
    let g : F.obj (P.hullTuple a q) ⟶ F.obj (P.hullTuple b r) :=
      (toKaroubi _).preimage (eA.inv ≫ u ≫ eB.hom)
    obtain ⟨d, x, hgx⟩ := hclear g
    have := P.denominatorArrow_isIso a q d
    have := P.finiteFunctor_denominator_isIso a q d
    let f : Q.obj (P.hullTuple a q) ⟶ Q.obj (P.hullTuple b r) :=
      inv (Q.map (P.denominatorArrow a q d).asHom) ≫ Q.map x
    refine ⟨f, ?_⟩
    have hfx : Q.map (P.denominatorArrow a q d).asHom ≫ f = Q.map x := by
      simp only [f, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    have hroof := geometricComparison_roof_source P a b q r hfx
    have hJ : (toKaroubi _).map (F.map (P.denominatorArrow a q d).asHom) ≫
        (eA.inv ≫ u ≫ eB.hom) = (toKaroubi _).map (F.map x) := by
      rw [← (toKaroubi _).map_preimage (eA.inv ≫ u ≫ eB.hom)]
      change (toKaroubi _).map (F.map (P.denominatorArrow a q d).asHom) ≫
        (toKaroubi _).map g = _
      rw [← Functor.map_comp, hgx]
    have hconj : eA.inv ≫ G.map f ≫ eB.hom = eA.inv ≫ u ≫ eB.hom :=
      (cancel_epi ((toKaroubi _).map (F.map (P.denominatorArrow a q d).asHom))).mp
        (hroof.trans hJ.symm)
    have h1 : G.map f ≫ eB.hom = u ≫ eB.hom := (cancel_epi eA.inv).mp hconj
    exact (cancel_mono eB.hom).mp h1

/-- **Hom-set bijection for `P.geometricQuotientComparison` from target fractions**
(F l.3151–3177): whenever `P.loc.perverseFiniteFunctor` clears and reflects target-denominator
torsion on `(hullTuple a q, hullTuple b r)` under `P.PageEndComparison b r`,
`P.geometricQuotientComparison` induces an explicit bijection of Hom sets. -/
def geometricComparisonHomEquivOfTargetFractions (a b : S.Tuple) (q r : ℤ)
    (h : P.PageEndComparison b r)
    (hclear : ∀ g : P.loc.perverseFiniteFunctor.obj (P.hullTuple a q) ⟶
        P.loc.perverseFiniteFunctor.obj (P.hullTuple b r),
      ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
        (x : P.hullTuple a q ⟶ P.hullTuple b r),
        g ≫ P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom =
          P.loc.perverseFiniteFunctor.map x)
    (hrefl : ∀ x y : P.hullTuple a q ⟶ P.hullTuple b r,
      P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y →
      ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) :
    (P.pageQuotientFunctor.obj (P.hullTuple a q) ⟶
      P.pageQuotientFunctor.obj (P.hullTuple b r)) ≃
    (P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj (P.hullTuple a q)) ⟶
      P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj (P.hullTuple b r))) :=
  Equiv.ofBijective
    (P.geometricQuotientComparison.map
      (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
      (Y := P.pageQuotientFunctor.obj (P.hullTuple b r)))
    ⟨(geometricComparison_faithful_iff_reflects_targetTorsion P a b q r h).mpr hrefl,
     (geometricComparison_full_iff_clears_target P a b q r h).mpr hclear⟩

/-- **Section 4 Unconditional Package (`PageVerdierQuotientComparisonPackage`)**:
bundles `PageVerdierFractions`, `PageSourceFractions`, and `PageQuotientComparison`
unconditionally for any `P : DetectionPageSewing S loops lifts`. -/
structure PageVerdierQuotientComparisonPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) where
  /-- Every admitted denominator arrow is invertible in the completed page quotient. -/
  quotient_inverts : ∀ (a : S.Tuple) (q : ℤ)
    (d : SweepAlgebra.oneColorDenominators loops.atPin),
    IsIso (P.pageQuotientFunctor.map (P.denominatorArrow a q d).asHom)
  /-- Unit-group monoid action of `oneColorDenominators` in the completed page quotient. -/
  quotientUnitAction : ∀ (a : S.Tuple) (q : ℤ),
    SweepAlgebra.oneColorDenominators loops.atPin →*
      (End (P.pageQuotientFunctor.obj (P.hullTuple a q)))ˣ
  /-- Every thick cone of admitted denominators vanishes in the completed page quotient. -/
  quotient_kills_cones : ∀ {Z : P.tupleHull},
    thick P.denominatorCones Z → IsZero (P.pageQuotientFunctor.obj Z)
  /-- Pinned two-word cones are contained in the global denominator cone class. -/
  jointCones_le : ∀ (w v : loops.Words),
    (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin →
    P.jointConeGenerators w v ≤ P.denominatorCones
  /-- `P.loc.perverseFiniteFunctor` inverts all denominator arrows and all thick cones. -/
  finite_inverts : ∀ (a : S.Tuple) (q : ℤ)
    (d : SweepAlgebra.oneColorDenominators loops.atPin),
    IsIso (P.loc.perverseFiniteFunctor.map (P.denominatorArrow a q d).asHom)
  /-- `P.loc.perverseFiniteFunctor` inverts `(thick P.denominatorCones).trW`. -/
  trW_inverted : (thick P.denominatorCones).trW.IsInvertedBy P.loc.perverseFiniteFunctor
  /-- Natural factorization isomorphism `Q ⋙ G ≅ F ⋙ toKaroubi`. -/
  comparisonFac :
    P.pageQuotientFunctor ⋙ P.geometricQuotientComparison ≅
      P.loc.perverseFiniteFunctor ⋙ toKaroubi _
  /-- Every thick cone is killed by both `F` and `G ∘ Q`. -/
  comparison_kills_cones : ∀ {Z : P.tupleHull},
    thick P.denominatorCones Z →
    IsZero (P.loc.perverseFiniteFunctor.obj Z) ∧
    IsZero (P.geometricQuotientComparison.obj (P.pageQuotientFunctor.obj Z))
  /-- Two-sided polynomial fraction theorem conditional on `P.PageEndComparison`. -/
  polynomial_fractions : ∀ (a b : S.Tuple) (q r : ℤ),
    P.PageEndComparison b r →
    let Q := P.pageQuotientFunctor
    let A := P.hullTuple a q
    let B := P.hullTuple b r
    let Tests := SweepAlgebra.oneColorDenominators loops.atPin
    (∀ f : Q.obj A ⟶ Q.obj B,
      (∃ (d : Tests) (x : A ⟶ B), f ≫ Q.map (P.denominatorArrow b r d).asHom = Q.map x) ∧
      (∃ (d : Tests) (x : A ⟶ B), Q.map (P.denominatorArrow a q d).asHom ≫ f = Q.map x)) ∧
    (∀ x y : A ⟶ B,
      (Q.map x = Q.map y ↔ ∃ d : Tests, x ≫ (P.denominatorArrow b r d).asHom =
        y ≫ (P.denominatorArrow b r d).asHom) ∧
      (Q.map x = Q.map y ↔ ∃ d : Tests, (P.denominatorArrow a q d).asHom ≫ x =
        (P.denominatorArrow a q d).asHom ≫ y))

/-- Canonical constructor of `PageVerdierQuotientComparisonPackage` requiring no extra
assumptions beyond `P : DetectionPageSewing S loops lifts`. -/
def mkPageVerdierQuotientComparisonPackage :
    PageVerdierQuotientComparisonPackage S loops lifts P where
  quotient_inverts := P.denominatorArrow_isIso
  quotientUnitAction := pageQuotientDenominatorUnits P
  quotient_kills_cones := thick_denominatorCones_isZero_pageQuotient P
  jointCones_le := jointConeGenerators_le_denominatorCones P
  finite_inverts := P.finiteFunctor_denominator_isIso
  trW_inverted := P.geometric_inverts
  comparisonFac := P.geometricQuotientComparisonFac
  comparison_kills_cones := geometricComparison_kills_thick_cones P
  polynomial_fractions a b q r h := P.pageQuotient_polynomialFractions a b q r h

/-- **Enhanced Section 4 Package under global `PageEndComparison`**:
supplies unconditional two-sided polynomial fractions, pair clearing, roof composition,
torsion equivalence, and sharp fullness/faithfulness characterizations across all
translated tuples. -/
structure PageEndComparisonFractionPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) extends
    PageVerdierQuotientComparisonPackage S loops lifts P where
  /-- Global page end comparison on every translated tuple `(b, r)`. -/
  endComparison : ∀ (b : S.Tuple) (r : ℤ), P.PageEndComparison b r
  /-- Target-side fractions from any finite twisted complex `A : P.tupleHull`. -/
  general_target_fractions : ∀ (A : P.tupleHull) (b : S.Tuple) (r : ℤ),
    let Q := P.pageQuotientFunctor
    let B := P.hullTuple b r
    (∀ f : Q.obj A ⟶ Q.obj B, ∃ (d : P.targetDenominators b r) (x : A ⟶ B),
      f ≫ Q.map d.val.asHom = Q.map x) ∧
    (∀ x y : A ⟶ B, Q.map x = Q.map y ↔
      ∃ d : P.targetDenominators b r, x ≫ d.val.asHom = y ≫ d.val.asHom)
  /-- Equivalence of target and source denominator torsion across all translated tuples. -/
  torsion_equiv : ∀ (a b : S.Tuple) (q r : ℤ) (x y : P.hullTuple a q ⟶ P.hullTuple b r),
    (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) ↔
      (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
        (P.denominatorArrow a q d).asHom ≫ x = (P.denominatorArrow a q d).asHom ≫ y)
  /-- Sharp target-side faithfulness characterization for `P.geometricQuotientComparison`. -/
  faithful_iff : ∀ (a b : S.Tuple) (q r : ℤ),
    Function.Injective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ x y : P.hullTuple a q ⟶ P.hullTuple b r,
        P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y →
        ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
          x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom
  /-- Sharp target-side fullness characterization for `P.geometricQuotientComparison`. -/
  full_iff : ∀ (a b : S.Tuple) (q r : ℤ),
    Function.Surjective
      (P.geometricQuotientComparison.map
        (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
        (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
      ∀ g : P.loc.perverseFiniteFunctor.obj (P.hullTuple a q) ⟶
          P.loc.perverseFiniteFunctor.obj (P.hullTuple b r),
        ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
          (x : P.hullTuple a q ⟶ P.hullTuple b r),
          g ≫ P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom =
            P.loc.perverseFiniteFunctor.map x

/-- Canonical constructor of `PageEndComparisonFractionPackage` from `P` and
`hEnd : ∀ b r, P.PageEndComparison b r`. -/
def mkPageEndComparisonFractionPackage (hEnd : ∀ (b : S.Tuple) (r : ℤ), P.PageEndComparison b r) :
    PageEndComparisonFractionPackage S loops lifts P where
  toPageVerdierQuotientComparisonPackage := mkPageVerdierQuotientComparisonPackage P
  endComparison := hEnd
  general_target_fractions A b r := P.pageQuotient_fractions A b r (hEnd b r)
  torsion_equiv a b q r x y :=
    pageQuotient_target_torsion_iff_source_torsion P a b q r (hEnd b r) x y
  faithful_iff a b q r :=
    geometricComparison_faithful_iff_reflects_targetTorsion P a b q r (hEnd b r)
  full_iff a b q r :=
    geometricComparison_full_iff_clears_target P a b q r (hEnd b r)

end GeometricComparisonCalculus

end PageVerdierQuotientComparison

/-!
## Section 5: Master Page-Verdier Fractions & Cone Unifying Assembly
-/

section MasterAssembly

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j}

/-- **Master Unconditional Page-Verdier Fractions & Cone Assembly Package**:
unifies all fourteen leaf modules (`BasedPageLoops`, `DetectionPageSewing`,
`VacuumJointFractions`, `VacuumSweepCone`, `VacuumSewingWiring`, `PageVacuumCone`,
`PagePlacedEndActions`, `PageVerdierCone`, `PageDenominatorArrow`, `PageVerdierFractions`,
`PageDenominatorAction`, `PageDenominatorImage`, `PageSourceFractions`, and
`PageQuotientComparison`) into a single end-to-end interface requiring no hypotheses
beyond `P : DetectionPageSewing S loops lifts`. -/
structure PageVerdierFractionsConeMasterPackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) where
  /-- Section 1: Based page loops, detection page sewing & vacuum wiring package. -/
  section1 : BasedLoopsVacuumWiringPackage S loops lifts P
  /-- Section 2: Page vacuum cone, placed end actions & page Verdier cone package. -/
  section2 : PageConePlacedVerdierPackage S loops lifts P
  /-- Section 3: Page denominator arrows, actions & image localization package. -/
  section3 : PageDenominatorLocalizationPackage S loops lifts P
  /-- Section 4: Page Verdier fractions, source fractions & quotient comparison package. -/
  section4 : PageVerdierQuotientComparisonPackage S loops lifts P
  /-- Cross-layer coherence: every pinned two-word sum simultaneously has
  (a) matching ordinary and localized denominator cycles,
  (b) acyclic localized Yoneda cone,
  (c) invertible arrow in the completed page quotient, and
  (d) invertible arrow under `P.loc.perverseFiniteFunctor`. -/
  pinned_twoWord_coherence : ∀ (a : S.Tuple) (w v : loops.Words)
    (h : (X (w, (0 : ℤ)) + X (v, (0 : ℤ)) : MvPolynomial (loops.Words × ℤ) ℚ) ∈
      SweepAlgebra.oneColorDenominators loops.atPin),
    zeroCycleCls (P.imageDenominatorCycle a ⟨_, h⟩) = zeroCycleCls (P.jointPageCycle a w v) ∧
    (P.denominatorArrow a 0 ⟨_, h⟩).asHom = P.hullJointArrow a w v ∧
    IsIso (P.pageQuotientFunctor.map (P.hullJointArrow a w v)) ∧
    IsIso (P.loc.perverseFiniteFunctor.map (P.hullJointArrow a w v))

/-- Canonical constructor of `PageVerdierFractionsConeMasterPackage` from any
`P : DetectionPageSewing S loops lifts`. -/
def mkPageVerdierFractionsConeMasterPackage (P : DetectionPageSewing S loops lifts) :
    PageVerdierFractionsConeMasterPackage S loops lifts P where
  section1 := mkBasedLoopsVacuumWiringPackage P
  section2 := mkPageConePlacedVerdierPackage P
  section3 := mkPageDenominatorLocalizationPackage P
  section4 := mkPageVerdierQuotientComparisonPackage P
  pinned_twoWord_coherence a w v h :=
    ⟨imageDenominator_jointPage_class_eq P a w v h,
     denominatorArrow_eq_hullJointArrow P a w v h,
     hullJointArrow_isIso_pageQuotient P a w v h,
     geometricComparison_finiteFunctor_isIso_jointArrow P a w v h⟩

/-- **Full Page-Verdier Fractions & Cone Package** (upgrading the unconditional master
package with a `JointVacuumCone` on `S.R` and global `PageEndComparison` on `P`):
simultaneously delivers vacuum + two-cap `pin.jointTest` inversion, full two-sided
polynomial fractions on all translated tuples, Kan base-change equivalences, cap-pair
and cleaved-torus transport, and complete geometric quotient comparison
characterizations. -/
structure FullPageVerdierFractionsConePackage (S : VacuumSewing G K pin)
    (loops : BasedPageLoops pin) (lifts : ∀ j, CapLift S.eval j)
    (P : DetectionPageSewing S loops lifts) extends
    PageVerdierFractionsConeMasterPackage S loops lifts P where
  /-- Enhanced Section 1 package with `S.JointVacuumCone` and cap invertibility. -/
  jointConePkg : JointConeVacuumWiringPackage S loops lifts P
  /-- Enhanced Section 4 package with global `PageEndComparison` and two-sided fractions. -/
  endComparisonPkg : PageEndComparisonFractionPackage S loops lifts P

/-- Canonical constructor of `FullPageVerdierFractionsConePackage` from `P`,
`Q : S.JointVacuumCone`, and `hEnd : ∀ b r, P.PageEndComparison b r`. -/
def mkFullPageVerdierFractionsConePackage (P : DetectionPageSewing S loops lifts)
    (Q : S.JointVacuumCone) (hEnd : ∀ (b : S.Tuple) (r : ℤ), P.PageEndComparison b r) :
    FullPageVerdierFractionsConePackage S loops lifts P where
  toPageVerdierFractionsConeMasterPackage := mkPageVerdierFractionsConeMasterPackage P
  jointConePkg := mkJointConeVacuumWiringPackage P Q
  endComparisonPkg := mkPageEndComparisonFractionPackage P hEnd

/-- **Locally-nilpotent perturbation constructor of `FullPageVerdierFractionsConePackage`**:
discharges the `JointVacuumCone` component automatically via
`VacuumSewingWiring.jointVacuumConeOfUnitSubLocallyNilpotent` whenever postcomposition by
`S.jointImageCycle` differs from a unit by a commuting locally nilpotent operator
(F l.3151–3177, X l.3161–3170). -/
def mkFullPackageOfUnitSubNil (P : DetectionPageSewing S loops lifts)
    (u : (Module.End k (S.R.Hom S.pt S.pt).H)ˣ)
    (N : Module.End k (S.R.Hom S.pt S.pt).H)
    (hcomm : Commute (u : Module.End k (S.R.Hom S.pt S.pt).H) N)
    (hN : ∀ ξ : (S.R.Hom S.pt S.pt).H, ∃ n : ℕ, (N ^ n) ξ = 0)
    (heq : (S.R.postComp S.jointImageCycle.val.val S.jointImageCycle.val.property
      S.jointImageCycle.property S.pt).mapH = (u : Module.End k (S.R.Hom S.pt S.pt).H) - N)
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), P.PageEndComparison b r) :
    FullPageVerdierFractionsConePackage S loops lifts P :=
  mkFullPageVerdierFractionsConePackage P
    (S.jointVacuumConeOfUnitSubLocallyNilpotent u N hcomm hN heq) hEnd

/-- **Master Theorem 1 (Unconditional 14-leaf unification)**:
every `P : DetectionPageSewing S loops lifts` canonically yields the complete
`PageVerdierFractionsConeMasterPackage`, simultaneously certifying:
1. Theorem 5.A (`S.zeroIncl.QuasiIso`) and cleaved torus transport (`toClv_torusClass`),
2. exterior emptiness and marked-pair transport for every filling `j`,
3. Kan base-change quasi-isomorphisms on every localized object,
4. global Yoneda cone acyclicity and unit-monoid action of all rational denominators,
5. exact matching of `denominatorArrow` with `hullJointArrow` and cone inclusion, and
6. natural factorization `Q ⋙ G ≅ F ⋙ toKaroubi` killing `thick P.denominatorCones`. -/
theorem master_unconditional_page_verdier_cone_assembly
    (P : DetectionPageSewing S loops lifts) :
    Nonempty (PageVerdierFractionsConeMasterPackage S loops lifts P) ∧
    S.zeroIncl.QuasiIso ∧
    (∀ j : ℕ, ((P.loc.pushBarTensor P.posMap P.negMap).comp P.refineCut).mapH
      (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift) = S.zeroIncl.mapH (S.torusZero j)) ∧
    (∀ b : S.initialSewing.localized.Obj,
      (P.posKanMap b).QuasiIso ∧ (P.negKanMap b).QuasiIso) ∧
    (∀ (b : S.Tuple) (d : SweepAlgebra.oneColorDenominators loops.atPin)
      (A : S.initialSewing.localized.Obj),
      let z := P.imageDenominatorCycle b d
      ((DGCat.RightModule.cone
          (S.initialSewing.localized.yonedaArrow z.val.val z.val.property z.property)).obj
        A).Acyclic) ∧
    (thick P.denominatorCones).trW.IsInvertedBy P.loc.perverseFiniteFunctor := by
  let M := mkPageVerdierFractionsConeMasterPackage P
  exact ⟨⟨M⟩, M.section1.sweepPkg.widthZero_qi, fun j => (M.section1.cap_transport j).2.1,
    P.capKan_quasiIso, M.section3.global_cone_acyclic, M.section4.trW_inverted⟩

/-- **Master Theorem 2 (Full localization, two-sided fractions & geometric comparison)**:
given `P : DetectionPageSewing S loops lifts`, an acyclic `S.jointRepresentableCone.obj S.pt`,
and global `PageEndComparison`, we obtain `FullPageVerdierFractionsConePackage` together with:
1. simultaneous invertibility of `pin.jointTest` on `S.R`, `S.Kmod`, and `S.N`,
2. two-sided single-polynomial clearing and torsion detection on all translated tuples,
3. target-vs-source torsion equivalence, and
4. sharp fullness and faithfulness characterizations for `P.geometricQuotientComparison`. -/
theorem master_full_page_verdier_fractions_and_cone_bridge
    (P : DetectionPageSewing S loops lifts)
    (hVac : (S.jointRepresentableCone.obj S.pt).Acyclic)
    (hEnd : ∀ (b : S.Tuple) (r : ℤ), P.PageEndComparison b r) :
    let Fpkg := mkFullPageVerdierFractionsConePackage P (S.jointVacuumConeOfAcyclic hVac) hEnd
    (IsUnit (Fpkg.jointConePkg.jointCone.leftAction
        (algebraMap _ pin.jointFractions pin.jointTest)) ∧
      IsUnit (Fpkg.jointConePkg.jointCone.rightAction
        (algebraMap _ pin.jointFractions pin.jointTest))) ∧
    (∀ (a b : S.Tuple) (q r : ℤ) (x y : P.hullTuple a q ⟶ P.hullTuple b r),
      (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
          x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) ↔
        (∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
          (P.denominatorArrow a q d).asHom ≫ x = (P.denominatorArrow a q d).asHom ≫ y)) ∧
    (∀ (a b : S.Tuple) (q r : ℤ),
      Function.Injective
        (P.geometricQuotientComparison.map
          (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
          (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
        ∀ x y : P.hullTuple a q ⟶ P.hullTuple b r,
          P.loc.perverseFiniteFunctor.map x = P.loc.perverseFiniteFunctor.map y →
          ∃ d : SweepAlgebra.oneColorDenominators loops.atPin,
            x ≫ (P.denominatorArrow b r d).asHom = y ≫ (P.denominatorArrow b r d).asHom) ∧
    (∀ (a b : S.Tuple) (q r : ℤ),
      Function.Surjective
        (P.geometricQuotientComparison.map
          (X := P.pageQuotientFunctor.obj (P.hullTuple a q))
          (Y := P.pageQuotientFunctor.obj (P.hullTuple b r))) ↔
        ∀ g : P.loc.perverseFiniteFunctor.obj (P.hullTuple a q) ⟶
            P.loc.perverseFiniteFunctor.obj (P.hullTuple b r),
          ∃ (d : SweepAlgebra.oneColorDenominators loops.atPin)
            (x : P.hullTuple a q ⟶ P.hullTuple b r),
            g ≫ P.loc.perverseFiniteFunctor.map (P.denominatorArrow b r d).asHom =
              P.loc.perverseFiniteFunctor.map x) := by
  intro Fpkg
  exact ⟨⟨Fpkg.jointConePkg.jointTest_unit_left, Fpkg.jointConePkg.jointTest_unit_right⟩,
    Fpkg.endComparisonPkg.torsion_equiv,
    Fpkg.endComparisonPkg.faithful_iff,
    Fpkg.endComparisonPkg.full_iff⟩

/-- **Master Theorem 3 (Width-regularized Theorem 5.A + Page-Verdier assembly)**:
bridges `VacuumSewingWiring.thm_5A_and_toClv_of_widthRegularization` directly with
`PageVerdierFractionsConeMasterPackage`: whenever `S.initialSewing` admits width-regularized
leading-unit witnesses on occupied positive tuples using the page sweep theories `P.sweeps`,
we obtain an independent `h5A : S.zeroIncl.QuasiIso`, cleaved torus-class transport, marked
cap-pair transport, and the full 14-leaf `PageVerdierFractionsConeMasterPackage`. -/
theorem master_widthRegularization_and_page_verdier_assembly
    (P : DetectionPageSewing S loops lifts)
    (tests : ∀ n (a : S.initialSewing.localized.Obj), S.initialSewing.widthIndex a = n + 1 →
      ∃ (site : S.initialSewing.WidthSite)
        (V : S.initialSewing.GeometricWidthQuotient n)
        (symbols : DGCat k)
        (ρ : DGCat.DGFunctor symbols V.target.cohomologyCategory)
        (hρ : DGCat.RelativeString.DisjointVertices symbols),
        0 < S.initialSewing.widthTuple a site ∧
        Function.Surjective ρ.obj ∧
        ∃ (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
          (_ : ∀ i s, Module (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
          ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.initialSewing.tupleStage (n + 1)).Obj),
            ρ.obj (s (Fin.last i)) = V.projection.obj x →
            S.initialSewing.widthIndex x.val = n + 1 →
            ∃ (faces : MarkedInitialSewing.SignedFourFaces S.sweeps P.sweeps x.val (A i s))
              (W : MarkedInitialSewing.WidthRegLeadingWitness (S := S.initialSewing)
                x.val site (A i s) S.sweeps P.sweeps faces),
              W.lowerIdeal (S.initialSewing.widthTuple x.val site - 2) ≤
                SweepAlgebra.nilScalarIdeal (A i s)
                  (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)) ∧
              (∀ r ∈ faces.exterior.ideal,
                ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                  ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ j, ∀ r ∈ (faces.page j).ideal,
                ∀ z : MarkedInitialSewing.fixedStringClasses V ρ hρ s,
                  ∃ d : ℕ, r ^ d • z = 0) ∧
              (∀ q ∈ Module.support (A i s)
                  (ModuleCat.of (A i s) (MarkedInitialSewing.fixedStringClasses V ρ hρ s)),
                faces.exterior.ideal ≤ q.asIdeal →
                (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
                Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
                  (faces.collar site) q.asIdeal))) :
    ∃ h5A : S.zeroIncl.QuasiIso,
      Nonempty (PageVerdierFractionsConeMasterPackage S loops lifts P) ∧
      (∀ j : ℕ,
        (S.vert ∘ₗ S.proj0.mapH ∘ₗ S.zeroToW.mapH ∘ₗ
          (LinearEquiv.ofBijective S.zeroIncl.mapH h5A).symm.toLinearMap ∘ₗ S.toIni.mapH)
          (S.eval.torusClass (K.cap 0) j) =
        DGCat.barClass S.N S.Kmod S.pt (S.torusN j) S.kO (S.torusN_closed j)
          S.kO_closed S.kO_deg) ∧
      (∀ j : ℕ,
        ((P.loc.pushBarTensor P.posMap P.negMap).comp P.refineCut).mapH
          (S.eval.caps.pair _ (lifts j).transverse (lifts j).lift) =
        S.zeroIncl.mapH (S.torusZero j)) := by
  obtain ⟨h5A, htorus⟩ := S.thm_5A_and_toClv_of_widthRegularization P.sweeps tests
  exact ⟨h5A, ⟨mkPageVerdierFractionsConeMasterPackage P⟩, htorus, P.marked_pair⟩

end MasterAssembly

end ExoticS4.Paper.PageVerdierFractionsConeAssembly
