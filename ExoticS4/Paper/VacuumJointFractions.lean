module

public import ExoticS4.Paper.Sewing
public import ExoticS4.Lib.Homological.DGCat.TranslatedBar
public import ExoticS4.Lib.Homological.DGCat.RightBarCone
public import ExoticS4.Lib.Homological.Filtration
public import Mathlib.Algebra.Algebra.Bilinear

/-! # One joint rational denominator on the vacuum and its two caps

X l.1998–2024, 3147–3170 and F l.3118–3158. The cone comparison is made on
the marked vacuum endomorphism complex. Its inverse is read on each cap
through the existing module structure.
-/

@[expose] public section

namespace ExoticS4

open MvPolynomial
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}

namespace MatchedPin

variable {B : BarGroups} (p : MatchedPin k B)

/-- The first cuff on bar 45, where all words are eligible (X l.1464–1475, 1998–2003). -/
abbrev jointCuff : ExternalPinWord B :=
  let M := p.marking 2
  let g := M.cuff (M.pants ⟨0, M.pos.1⟩ 0)
  ⟨2, g, Or.inl ⟨0, B.handle_surjective g⟩⟩

/-- The square of that same marked external word (X l.1998–2003). -/
abbrev jointCuffSquare : ExternalPinWord B :=
  ⟨2, p.jointCuff.2.val ^ 2, Or.inl ⟨0, B.handle_surjective _⟩⟩

/-- The sum of the two constant one-color residues, with rational coefficients
(X l.2002–2024, 3161–3170, F l.3124–3144). -/
noncomputable def jointTest : MvPolynomial (ExternalPinWord B × ℤ) ℚ :=
  MvPolynomial.X (p.jointCuff, 0) + MvPolynomial.X (p.jointCuffSquare, 0)

private theorem jointCuff_transcendental :
    Transcendental ℚ ((p.ρ 2 p.jointCuff.2.val).val.trace ^ 2) :=
  (p.marking 2).transcendental_sq_trace ⟨0, (p.marking 2).pos.1⟩ 0

/-- The two words are distinct since a cuff with transcendental squared trace
cannot be the identity (X l.1464–1475, 1998–2003). -/
theorem jointCuff_ne_square : p.jointCuff ≠ p.jointCuffSquare := by
  intro h
  have he : p.jointCuff.2.val ^ 2 = p.jointCuff.2.val :=
    (congrArg Subtype.val (Sigma.mk.inj_iff.mp h).2.eq).symm
  have hg : p.jointCuff.2.val = 1 :=
    mul_right_cancel ((pow_two _).symm.trans (he.trans (one_mul _).symm))
  apply p.jointCuff_transcendental
  change IsAlgebraic ℚ (Characters.SL2.tr (p.ρ 2 p.jointCuff.2.val) ^ 2)
  rw [hg, map_one, Characters.SL2.tr_one]
  norm_num
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := k) (4 : ℚ)

/-- The test has degree zero and pin value `t + (t - 2)^2`, which is nonzero
by transcendence (X l.1464–1475, 2014–2024, F l.3124–3144). -/
theorem jointTest_mem : p.jointTest ∈ SweepAlgebra.oneColorDenominators
    (fun w : ExternalPinWord B => (p.ρ w.1 w.2.val).val.trace ^ 2) := by
  refine ⟨(isWeightedHomogeneous_X ℚ Prod.snd (p.jointCuff, 0)).add
    (isWeightedHomogeneous_X ℚ Prod.snd (p.jointCuffSquare, 0)), ?_⟩
  let t := (p.ρ 2 p.jointCuff.2.val).val.trace ^ 2
  have ht : Transcendental ℚ t := p.jointCuff_transcendental
  have hs := Characters.SL2.tr_mul_inv (p.ρ 2 p.jointCuff.2.val) (p.ρ 2 p.jointCuff.2.val)
  have hs' : (p.ρ 2 p.jointCuffSquare.2.val).val.trace = t - 2 := by
    simp only [mul_inv_cancel, Characters.SL2.tr_one] at hs
    change Characters.SL2.tr (p.ρ 2 (p.jointCuff.2.val ^ 2)) = t - 2
    rw [map_pow, pow_two]
    change _ = Characters.SL2.tr (p.ρ 2 p.jointCuff.2.val) ^ 2 - 2
    linear_combination hs
  rw [SweepAlgebra.mem_pinDenominators]
  change SweepAlgebra.oneColorPin (fun w : ExternalPinWord B =>
    (p.ρ w.1 w.2.val).val.trace ^ 2) p.jointTest ≠ 0
  simp only [jointTest, map_add, SweepAlgebra.oneColorPin, aeval_X]
  change t + (p.ρ 2 p.jointCuffSquare.2.val).val.trace ^ 2 ≠ 0
  rw [hs']
  intro hz
  let q : Polynomial ℚ := Polynomial.X + (Polynomial.X - Polynomial.C 2) ^ 2
  have hq : Polynomial.aeval t q = 0 := by simpa [q] using hz
  have hzero := congrArg (Polynomial.eval (0 : ℚ)) (transcendental_iff.mp ht q hq)
  norm_num [q] at hzero

/-- All individual rational shifts allowed at the supplied pin can act by
units while this joint denominator acts by zero (F l.3124–3144, X l.2014–2024). -/
theorem jointTest_not_implied_by_shifts :
    ∃ ev : MvPolynomial (ExternalPinWord B × ℤ) ℚ →ₐ[ℚ] k,
      (∀ (w : ExternalPinWord B) (c : ℚ), (c : k) ≠ (p.ρ w.1 w.2.val).val.trace ^ 2 →
        IsUnit (ev (MvPolynomial.X (w, 0) - MvPolynomial.C c))) ∧ ev p.jointTest = 0 := by
  classical
  let t := (p.ρ 2 p.jointCuff.2.val).val.trace ^ 2
  let v : ExternalPinWord B → k := fun w =>
    if w = p.jointCuffSquare then -t else (p.ρ w.1 w.2.val).val.trace ^ 2
  refine ⟨SweepAlgebra.oneColorPin v, ?_, ?_⟩
  · intro w c hc
    simp only [map_sub, SweepAlgebra.oneColorPin, aeval_X, aeval_C]
    apply isUnit_iff_ne_zero.mpr
    by_cases hw : w = p.jointCuffSquare
    · have ht : Transcendental ℚ (-t) :=
        fun h => p.jointCuff_transcendental (by simpa [t] using h.isIntegral.neg.isAlgebraic)
      exact sub_ne_zero.mpr (by
        simpa [v, hw] using (fun h : -t = (c : k) =>
          ht (h.symm ▸ isAlgebraic_algebraMap (R := ℚ) (A := k) c)))
    · simpa [v, hw, sub_ne_zero] using hc.symm
  · simp [jointTest, SweepAlgebra.oneColorPin, v, p.jointCuff_ne_square, t, jointCuff]

/-- The partial fraction ring only inverts powers of the selected test
(F l.3151–3163, X l.2023–2024). -/
abbrev jointFractions := Localization (Submonoid.powers p.jointTest)

end MatchedPin

namespace VacuumSewing

variable (S : VacuumSewing G K pin)

local notation "Hvac" => GComplex.H (S.R.Hom S.pt S.pt)
local notation "P" => MvPolynomial (ExternalPinWord K.bars × ℤ) ℚ

/-- Composition ring of the localized vacuum (F l.3151–3158). -/
noncomputable local instance : Ring Hvac := DGCat.cohEndRing S.R S.pt

/-- The pin field acts centrally by scalars on vacuum cohomology (X l.2019–2024). -/
noncomputable local instance : Algebra k Hvac :=
  Algebra.ofModule
    (fun r x y => by simp only [DGCat.cohEnd_mul, LinearMap.map_smul₂])
    (fun r x y => by simp only [DGCat.cohEnd_mul, map_smul])

private theorem lmul_vacuumAction (f : MvPolynomial (ExternalPinWord K.bars × ℤ) k) :
    Algebra.lmul k Hvac (S.vacuumAction f 1) = S.vacuumAction f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, map_smul, map_one]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | mul_X f v hf =>
    have hx : Algebra.lmul k Hvac (S.vacuumAction (X v) 1) = S.vacuumAction (X v) := by
      rw [S.vacuumAction_X v.1 v.2]
      exact LinearMap.ext fun y => by
        simp only [Algebra.coe_lmul_eq_mul, ← DGCat.cohEnd_mul, mul_one]
        rfl
    rw [map_mul, ← hf, ← hx, ← map_mul]
    exact congrArg (Algebra.lmul k Hvac) (mul_one _)

/-- Evaluate the rational sweep action on the vacuum identity. Composition of
sweep operators is multiplication of these classes (F l.3151–3158, X l.3161–3170). -/
noncomputable def vacuumPolynomialClass : P →+* Hvac :=
  let action : P →+* Module.End k Hvac :=
    S.vacuumAction.toRingHom.comp (MvPolynomial.map (algebraMap ℚ k))
  { toFun := fun f => action f 1
    map_one' := by simp
    map_zero' := by simp
    map_add' f g := by simp
    map_mul' f g := by
      apply Algebra.lmul_injective (R := k)
      change Algebra.lmul k Hvac (S.vacuumAction _ 1) = _
      rw [S.lmul_vacuumAction, map_mul (Algebra.lmul k Hvac)]
      change S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) (f * g)) =
        Algebra.lmul k Hvac (S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) f) 1) *
          Algebra.lmul k Hvac (S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) g) 1)
      rw [S.lmul_vacuumAction, S.lmul_vacuumAction, map_mul, map_mul] }

/-- A rational polynomial acts by composition with its value on the vacuum identity
(F l.3151–3158, X l.3161–3170). -/
theorem lmul_vacuumPolynomialClass (f : P) :
    Algebra.lmul k Hvac (S.vacuumPolynomialClass f) =
      S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) f) :=
  S.lmul_vacuumAction _

/-- Left composition on the cohomology of the specified vacuum
(F l.3155–3158, X l.3161–3170). -/
noncomputable def vacuumRegularAction : Hvac →+* Module.End k Hvac :=
  (Algebra.lmul k Hvac).toRingHom

/-- Evaluate left composition on the class of the geometric vacuum identity
(F l.3155–3158, X l.3161–3168). -/
theorem vacuumRegularAction_id (a : Hvac) :
    S.vacuumRegularAction a ((S.R.Hom S.pt S.pt).cls (S.R.id S.pt) (S.R.id_closed _)) = a :=
  mul_one a

/-- Invertibility on the regular representation reflects invertibility in
the vacuum ring (F l.3151–3163, X l.3161–3170). -/
theorem vacuumPolynomialClass_isUnit_iff (f : P) :
    IsUnit (S.vacuumPolynomialClass f) ↔
      IsUnit (S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) f)) := by
  rw [← S.lmul_vacuumPolynomialClass f, Algebra.lmul_isUnit_iff]

private theorem vacuumPolynomialClass_X (v : ExternalPinWord K.bars × ℤ) :
    S.vacuumPolynomialClass (X v) =
      S.locEnd.mapH (S.sweeps.vacuumCoeff (S.extWord v.1.1 v.1.2.val) v.2) := by
  change S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) (X v)) 1 = _
  rw [MvPolynomial.map_X, S.vacuumAction_X]
  exact (DGCat.cohEnd_mul _ _ _ _).symm.trans (mul_one _)

/-- The marked denominator class is the sum of the two geometric sweep classes
after the specified vacuum map (X l.2002–2024, 3161–3170, F l.3151–3153). -/
theorem jointTest_class :
    S.vacuumPolynomialClass pin.jointTest =
      S.locEnd.mapH (S.sweeps.vacuumCoeff (S.extWord 2 pin.jointCuff.2.val) 0 +
        S.sweeps.vacuumCoeff (S.extWord 2 pin.jointCuffSquare.2.val) 0) := by
  simp only [MatchedPin.jointTest, map_add, vacuumPolynomialClass_X, MatchedPin.jointCuff,
    MatchedPin.jointCuffSquare]

/-- The comparison at the vacuum required by the cone description in F l.3151–3163
and by the regular vacuum calculation in X l.3161–3170. The compared endomorphism
and postcomposition cone both live on the actual `S.R`. -/
structure JointVacuumCone where
  /-- The image of the degree-zero denominator in the marked localization. -/
  cycle : (S.R.Hom S.pt S.pt).V
  closed : (S.R.Hom S.pt S.pt).d cycle = 0
  degree : cycle ∈ (S.R.Hom S.pt S.pt).deg 0 0
  marked : (S.R.Hom S.pt S.pt).cls cycle closed = S.vacuumPolynomialClass pin.jointTest
  acyclic : (GComplex.cone (S.R.postComp cycle closed degree S.pt)).Acyclic

variable {S} in
/-- The cone comparison forces the joint denominator class to be a unit on the
actual vacuum cohomology (F l.3151–3163, X l.3161–3170). -/
theorem JointVacuumCone.isUnit (Q : S.JointVacuumCone) :
    IsUnit (S.vacuumPolynomialClass pin.jointTest) := by
  have hm : (S.R.postComp Q.cycle Q.closed Q.degree S.pt).mapH =
      Algebra.lmul k Hvac (S.vacuumPolynomialClass pin.jointTest) := by
    rw [← Q.marked]
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls x
    rw [GComplex.Hom.mapH_cls]
    change _ = (S.R.Hom S.pt S.pt).cls Q.cycle Q.closed * (S.R.Hom S.pt S.pt).cls y hy
    rw [DGCat.cohEnd_mul, GComplex.Hom.mapH₂_cls]
    rfl
  apply (Algebra.lmul_isUnit_iff (R := k)).mp
  rw [← hm]
  exact (Module.End.isUnit_iff _).mpr (GComplex.Hom.quasiIso_of_acyclic_cone _ Q.acyclic)

variable {S} in
/-- The same cone comparison makes the original polynomial action invertible
(F l.3151–3163, X l.3161–3170). -/
theorem JointVacuumCone.action_isUnit (Q : S.JointVacuumCone) :
    IsUnit (S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) pin.jointTest)) :=
  S.lmul_vacuumPolynomialClass pin.jointTest ▸ Q.isUnit.map (Algebra.lmul k Hvac)

/-- A commutative fraction ring can act in a noncommutative ring. The
double centralizer of the polynomial image contains the image and the
inverses of its units. This implements the lift used in F l.3155–3163. -/
noncomputable def vacuumFractionClasses (D : Submonoid P)
    (h : ∀ d : D, IsUnit (S.vacuumPolynomialClass d)) : Localization D →+* Hvac :=
  let f := S.vacuumPolynomialClass
  let Z := Subring.centralizer (Set.range f).centralizer
  letI : CommRing Z :=
    { (inferInstance : Ring Z) with
      mul_comm := fun x y => Subtype.ext (Set.centralizer_centralizer_comm_of_comm
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact (Commute.all a b).map f)
        _ x.property _ y.property) }
  let g := f.codRestrict Z fun a => Set.subset_centralizer_centralizer ⟨a, rfl⟩
  Z.subtype.comp (IsLocalization.lift (S := Localization D) (g := g) fun (d : D) => by
    obtain ⟨u, hu⟩ := h d
    have huZ : (u : Hvac) ∈ Z := hu.symm ▸ (g d).property
    have hiZ : (↑u⁻¹ : Hvac) ∈ Z :=
      fun x hx => (show Commute x (u : Hvac) from huZ x hx).units_inv_right
    exact ⟨⟨⟨u, huZ⟩, ⟨↑u⁻¹, hiZ⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩,
      Subtype.ext hu⟩)

/-- The fractions extend the specified polynomial class (F l.3155–3163). -/
theorem vacuumFractionClasses_map (D : Submonoid P)
    (h : ∀ d : D, IsUnit (S.vacuumPolynomialClass d)) (f : P) :
    S.vacuumFractionClasses D h (algebraMap P (Localization D) f) =
      S.vacuumPolynomialClass f := by
  simp only [vacuumFractionClasses, RingHom.comp_apply, IsLocalization.lift_eq]
  rfl

/-- The action of the left module on vacuum endomorphism cohomology
(F l.3155–3158, X l.3161–3168). -/
noncomputable def vacuumLeftAction : Hvac →+* Module.End k (S.Kmod.obj S.pt).H where
  toFun := S.Kmod.cohomology.actL S.pt S.pt
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := LinearMap.ext (S.Kmod.cohomology.id_actL S.pt)
  map_mul' x y := LinearMap.ext fun z =>
    (S.Kmod.cohomology.actL_actL S.pt S.pt S.pt y x z).symm

/-- The right module acts by the opposite ring, with the same vacuum classes
(F l.3155–3158, X l.3161–3168). -/
noncomputable def vacuumRightAction : Hvacᵐᵒᵖ →+* Module.End k (S.N.obj S.pt).H where
  toFun x := (S.N.cohomology.actR S.pt S.pt).flip x.unop
  map_zero' := map_zero _
  map_add' x y := (S.N.cohomology.actR S.pt S.pt).flip.map_add x.unop y.unop
  map_one' := LinearMap.ext (S.N.cohomology.actR_id S.pt)
  map_mul' x y := LinearMap.ext fun z =>
    (S.N.cohomology.actR_actR S.pt S.pt S.pt x.unop y.unop z).symm

/-- The left action inserts the vacuum class into the given left cap
(F l.3155–3158, X l.3161–3168). -/
theorem vacuumLeftAction_apply (c : Hvac) (x : (S.Kmod.obj S.pt).H) :
    S.vacuumLeftAction c x = (S.Kmod.act S.pt S.pt).mapH₂ c x :=
  (S.Kmod.act S.pt S.pt).cohomologyTensor_tmul c x

/-- The right action inserts the vacuum class into the given right cap
(F l.3155–3158, X l.3161–3168). -/
theorem vacuumRightAction_apply (c : Hvac) (x : (S.N.obj S.pt).H) :
    S.vacuumRightAction (MulOpposite.op c) x = (S.N.act S.pt S.pt).mapH₂ x c := by
  change (S.N.act S.pt S.pt).cohomologyTensor.f (x ⊗ₜ[k] c) = _
  exact (S.N.act S.pt S.pt).cohomologyTensor_tmul x c

variable {S}

/-- The vacuum class of a fraction with denominator a power of the single
tested polynomial (F l.3155–3163, X l.3161–3170). -/
noncomputable def JointVacuumCone.fractionClass (Q : S.JointVacuumCone) :
    pin.jointFractions →+* Hvac :=
  S.vacuumFractionClasses _ fun d => by
    obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp d.property
    rw [← hn, map_pow]
    exact Q.isUnit.pow n

/-- The action on the vacuum cohomology for the single-test localization
(F l.3155–3163, X l.3161–3170). -/
noncomputable def JointVacuumCone.coefficients (Q : S.JointVacuumCone) :
    pin.jointFractions →+* Module.End k Hvac :=
  S.vacuumRegularAction.comp Q.fractionClass

private theorem JointVacuumCone.coefficients_apply_one (Q : S.JointVacuumCone)
    (f : pin.jointFractions) : Q.coefficients f 1 = Q.fractionClass f :=
  S.vacuumRegularAction_id _

/-- The fraction action extends exactly the given vacuum sweep action
(F l.3155–3163, X l.3161–3170). -/
theorem JointVacuumCone.extends_action (Q : S.JointVacuumCone) (f : P) :
    Q.coefficients (algebraMap P pin.jointFractions f) =
      S.vacuumAction (MvPolynomial.map (algebraMap ℚ k) f) := by
  exact (congrArg (Algebra.lmul k Hvac) (S.vacuumFractionClasses_map _ _ f)).trans
    (S.lmul_vacuumPolynomialClass f)

/-- Use the same vacuum fractions on the left cap (F l.3155–3158, X l.3161–3168). -/
noncomputable def JointVacuumCone.leftAction (Q : S.JointVacuumCone) :
    pin.jointFractions →+* Module.End k (S.Kmod.obj S.pt).H :=
  S.vacuumLeftAction.comp Q.fractionClass

/-- Use the same vacuum fractions on the right cap. The image of the
commutative fraction ring can be read in the opposite ring
(F l.3155–3158, X l.3161–3168). -/
noncomputable def JointVacuumCone.rightAction (Q : S.JointVacuumCone) :
    pin.jointFractions →+* Module.End k (S.N.obj S.pt).H :=
  S.vacuumRightAction.comp (Q.fractionClass.toOpposite fun x y => (Commute.all x y).map _)

/-- The left cap uses the fraction's value on the vacuum identity
(F l.3155–3158, X l.3161–3168). -/
theorem JointVacuumCone.left_eq (Q : S.JointVacuumCone)
    (f : pin.jointFractions) (x : (S.Kmod.obj S.pt).H) :
    Q.leftAction f x = (S.Kmod.act S.pt S.pt).mapH₂
      (Q.coefficients f 1) x := by
  rw [Q.coefficients_apply_one]
  exact S.vacuumLeftAction_apply (Q.fractionClass f) x

/-- The right cap uses that very same value on the vacuum identity
(F l.3155–3158, X l.3161–3168). -/
theorem JointVacuumCone.right_eq (Q : S.JointVacuumCone)
    (f : pin.jointFractions) (x : (S.N.obj S.pt).H) :
    Q.rightAction f x = (S.N.act S.pt S.pt).mapH₂ x
      (Q.coefficients f 1) := by
  rw [Q.coefficients_apply_one]
  exact S.vacuumRightAction_apply (Q.fractionClass f) x

/-- The inverse class is the image of the single fraction `1 / jointTest`.
Both inverse laws hold in the vacuum ring, and therefore on both caps by
their ring actions (F l.3155–3163, X l.3161–3170). -/
theorem JointVacuumCone.inverse_mul (Q : S.JointVacuumCone) :
    let d : Submonoid.powers pin.jointTest := ⟨_, Submonoid.mem_powers _⟩
    let c := Q.fractionClass (IsLocalization.mk' pin.jointFractions 1 d)
    c * S.vacuumPolynomialClass pin.jointTest = 1 ∧
      S.vacuumPolynomialClass pin.jointTest * c = 1 := by
  intro d c
  have h := congrArg Q.fractionClass (IsLocalization.mk'_spec pin.jointFractions 1 d)
  have h' : c * S.vacuumPolynomialClass pin.jointTest = 1 := by
    change Q.fractionClass (IsLocalization.mk' pin.jointFractions 1 d) *
      S.vacuumPolynomialClass (d : P) = 1
    simpa only [map_mul, JointVacuumCone.fractionClass, vacuumFractionClasses_map, map_one] using h
  exact ⟨h', Q.isUnit.mul_left_inj.mp (by rw [mul_assoc, h', mul_one, one_mul])⟩

end VacuumSewing

end ExoticS4
