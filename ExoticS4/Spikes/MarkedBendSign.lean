module

public import ExoticS4.Paper.MarkedMeridionalCut

/-!
# The sign of a marked meridional bend

F 1294–1302 identifies the bent map with a specified ball evaluation and invokes
the snake identities and substitution. The current disk evaluator ties its two
bends to one another, but allows both to be negated on the same marked theory.
A named matching identity detects this change already on the ordinary cut.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.MarkedMeridionalCut

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {U : CoherentDiskAlgebra k T}

/-- Negate both bends of one disk evaluator. The spherical movie evaluator,
every ball operation and every boundary link are the original ones (F 1294–1302). -/
def negateBends (E : DiskBallEvaluator U) : DiskBallEvaluator U where
  __ := E
  bend a b := (E.bend a b).trans (LinearEquiv.neg k)
  turnedBend a b := (E.turnedBend a b).trans (LinearEquiv.neg k)
  turn_eq a b x := congrArg Neg.neg (E.turn_eq a b x)
  bend_grade a b h q := ((Submodule.map_neg _ (E.bend a b).toLinearMap)).trans
    (E.bend_grade a b h q)

variable (G : DerivedGluingTheory k) {m : ℕ}

/-- Both choices satisfy all the fields of the signed marking, on the identical
disk, lasagna algebra, and spherical operations (F 1287–1302). -/
def negateMarkedBends : DerivedGluingTheory k :=
  { G with marking := { G.marking with evaluator := negateBends G.marking.evaluator } }

/-- On every actual rounded filling this changes the sign of the disk reading. -/
theorem unbend_negate (a b : Matching m) (x : Rounded G a b) :
    unbend (negateMarkedBends G) a b x = -unbend G a b x :=
  (G.marking.evaluator.bend a b).symm.toAddEquiv.map_neg
    (G.marking.label _ (Skein.ballEquiv _ _ x))

local notation "D" => DGCat.cohomologyCategory (G.gl2.disk m)
local notation "web" => G.gl2.web

/-- A rank-one degree-zero endomorphism space detects its identity (X 1758–1765). -/
theorem id_ne_zero_of_rank (C : DGCat k) (a : C.Obj)
    (rank : Module.finrank k ((C.Hom a a).Hdeg 0 0) = 1) : C.cohomologyCategory.id a ≠ 0 := by
  let H := (C.Hom a a).Hdeg 0 0
  have : Nontrivial ↥H := Module.nontrivial_of_finrank_eq_succ rank
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  intro h
  have he := C.cohomologyCategory.id_compL a a u.val
  rw [h, map_zero, LinearMap.zero_apply] at he
  exact hu (Subtype.ext he.symm)

/-- The identity to be calibrated at each matching (F 1205–1211). -/
theorem matching_id_ne_zero (a : Matching m) : (D).id (web a) ≠ 0 :=
  id_ne_zero_of_rank _ _ (G.gl2.end_web m a).2

/-- A rounded ball in the degree-zero scalar line is a multiple of the chosen
identity ball. This tests the grading in the original matching disk, before
its rounded-link shift (F 1205–1211, 1294–1297). -/
theorem scalar_of_identity_ball (a : Matching m) (u : Rounded G a a)
    (hu : unbend G a a u = (D).id (web a)) (x : Rounded G a a)
    (hx : unbend G a a x ∈ ((G.gl2.disk m).Hom (web a) (web a)).Hdeg 0 0) :
    ∃ c : k, c • u = x := by
  let H := ((G.gl2.disk m).Hom (web a) (web a)).Hdeg 0 0
  let e : H := ⟨(D).id (web a), (D).id_deg (web a)⟩
  have he : e ≠ 0 := fun h => matching_id_ne_zero G a (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' e he).1 (G.gl2.end_web m a).2
    ⟨unbend G a a x, hx⟩
  exact ⟨c, (unbend G a a).injective (((unbend G a a).map_smul c u).trans
    (hu.symm ▸ congrArg Subtype.val hc))⟩

/-- After calibrating the identity with its specified filling, an independent
bilinear sewing on this matching agrees with disk composition on its entire
scalar line if it passes the single identity-stack test (X 1758–1765). -/
theorem stack_on_scalar_line (a : Matching m) (u : Rounded G a a)
    (hu : unbend G a a u = (D).id (web a))
    (stack : Rounded G a a →ₗ[k] Rounded G a a →ₗ[k] Rounded G a a) (unit : stack u u = u)
    (x y : Rounded G a a)
    (hx : unbend G a a x ∈ ((G.gl2.disk m).Hom (web a) (web a)).Hdeg 0 0)
    (hy : unbend G a a y ∈ ((G.gl2.disk m).Hom (web a) (web a)).Hdeg 0 0) :
    unbend G a a (stack y x) =
      (D).compL (web a) (web a) (web a) (unbend G a a y) (unbend G a a x) := by
  obtain ⟨c, rfl⟩ := scalar_of_identity_ball G a u hu x hx
  obtain ⟨d, rfl⟩ := scalar_of_identity_ball G a u hu y hy
  have hii := (D).id_compL (web a) (web a) ((D).id (web a))
  simp only [map_smul, LinearMap.smul_apply, unit, hu, hii]

variable [CharZero k]

private theorem neg_id_ne_id (a : Matching m) : -(D).id (web a) ≠ (D).id (web a) := by
  intro he
  have h : (2 : k) • (D).id (web a) = 0 := (two_smul _ _).trans (neg_eq_iff_add_eq_zero.mp he)
  exact matching_id_ne_zero G a ((smul_eq_zero.mp h).resolve_left two_ne_zero)

/-- A fixed sewing operation on rounded skeins cannot preserve disk composition
for both choices of bends. The witness is an actual single-input filling at the
specified matching. This tests the disk composition required before the outer
annular stacking comparison of X 1758–1760. -/
theorem bends_disagree_on_stack (a : Matching m)
    (stack : Rounded G a a → Rounded G a a → Rounded G a a) :
    ∃ B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a),
      let x := Skein.mk B
      let w := web a
      ¬ (unbend G a a (stack x x) = (D).compL w w w (unbend G a a x) (unbend G a a x) ∧
        unbend (negateMarkedBends G) a a (stack x x) = (D).compL w w w
          (unbend (negateMarkedBends G) a a x) (unbend (negateMarkedBends G) a a x)) := by
  obtain ⟨B, hB⟩ := exists_ball G a a ((D).id (web a))
  have hii := (D).id_compL (web a) (web a) ((D).id (web a))
  exact ⟨B, fun ⟨h₁, h₂⟩ => neg_id_ne_id G a (by
    simpa only [unbend_negate, h₁, hB, hii, map_neg, LinearMap.neg_apply, neg_neg]
      using h₂)⟩

section OneCore

variable {A : AnnularTheory k} (C : AnnularComparison G.gl2 A)

local notation "V" => A.core [true]
local notation "E" => A.Ann.Hom V V
local notation "e" => DGCat.id (DGCat.cohomologyCategory A.Ann) V

omit [CharZero k] in
/-- The rank and spanning fields of the supplied C9 comparison give a ball
whose closure is exactly the positive core identity (X 1758–1765, 1786–1795).
This does not assume a geometric identification of any particular ball. -/
theorem exists_core_identity_ball :
    ∃ (a : Matching 1) (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)),
      closeBall G C (P := [true]) (Q := [true]) rfl rfl a (Skein.mk B) = e := by
  let S (a : Matching 1) := ((((G.gl2.disk 1).Hom (web a) (web a)).Hdeg 0 0).map
    (C.closure [true] [true] 1 rfl rfl (web a)).mapH)
  have rank : Module.finrank k ((E).Hdeg 0 0) = 1 := (A.end_rank 1).trans catalan_one
  have hem : e ∈ (E).Hdeg 0 0 := A.Ann.cohomologyCategory.id_deg V
  have hmem : e ∈ ⨆ a, S a := C.closure_span [true] [true] 1 rfl rfl 0 hem
  have hnon : ∃ a, S a ≠ ⊥ := by
    by_contra! h
    exact id_ne_zero_of_rank _ _ rank (by simpa only [h, iSup_bot, Submodule.mem_bot] using hmem)
  obtain ⟨a, ha⟩ := hnon
  obtain ⟨_, ⟨v, hv, rfl⟩, hn⟩ := (S a).ne_bot_iff.1 ha
  let close := C.closure [true] [true] 1 rfl rfl (web a)
  let t : (E).Hdeg 0 0 := ⟨close.mapH v, close.mapH_mem_Hdeg hv⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' t
    (fun hz => hn (congrArg Subtype.val hz))).1 rank ⟨e, hem⟩
  obtain ⟨B, hB⟩ := exists_ball G a a (c • v)
  refine ⟨a, B, ?_⟩
  change (C.glue _ _ _ rfl rfl).mapH ((Strict.Trace.insertZeroHom _ _).mapH
    (unbend G a a (Skein.mk B))) = e
  rw [hB, ← GComplex.Hom.mapH_comp]
  exact (close.mapH.map_smul c v).trans (congrArg Subtype.val hc)

omit [CharZero k] in
private theorem close_negate (a : Matching 1) (x : Rounded G a a) :
    closeBall (negateMarkedBends G) C (P := [true]) (Q := [true]) rfl rfl a x =
      -closeBall G C (P := [true]) (Q := [true]) rfl rfl a x := by
  let φ := (C.glue [true] [true] 1 rfl rfl).mapH ∘ₗ
    (Strict.Trace.insertZeroHom (Strict.Bimodule.diagonal (G.gl2.disk 1)) (web a)).mapH
  change φ (unbend (negateMarkedBends G) a a x) = -φ (unbend G a a x)
  exact (congrArg φ (unbend_negate G a a x)).trans (φ.map_neg _)

/-- The very same C9 witness accepts both marked theories. At an actual ball
the two readings in its positive core Hom give opposite nonzero identities
(X 1752–1760, F 1294–1302). -/
theorem opposite_core_identity_readings :
    ∃ (a : Matching 1) (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)),
      let x := Skein.mk B
      closeBall G C (P := [true]) (Q := [true]) rfl rfl a x = e ∧
      closeBall (negateMarkedBends G) C (P := [true]) (Q := [true]) rfl rfl a x = -e ∧
      -e ≠ e := by
  obtain ⟨a, B, hB⟩ := exists_core_identity_ball G C
  refine ⟨a, B, hB, (close_negate G C a _).trans (congrArg Neg.neg hB), fun he => ?_⟩
  have h : (2 : k) • e = 0 := (two_smul _ _).trans (neg_eq_iff_add_eq_zero.mp he)
  exact id_ne_zero_of_rank A.Ann V ((A.end_rank 1).trans catalan_one)
    ((smul_eq_zero.mp h).resolve_left two_ne_zero)

/-- A single physical two-hole exterior cannot give annular composition under
both readings. Even its two identity inputs detect the failure, in the Hom of
the actual supplied annular category (X 1758–1760, F 263–266, 1294–1302). -/
theorem oneCore_sewing_obstruction :
    ∃ (a : Matching 1) (B : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a)),
    ∀ (F : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a))
      (i j : Fin F.n) (h : i ≠ j) (hi : G.marking.evaluator.round a a = F.link i)
      (hj : G.marking.evaluator.round a a = F.link j),
      let x := Skein.mk B
      let z := sewBalls G a F i j h hi hj x x
      let close := closeBall G C (P := [true]) (Q := [true]) rfl rfl a
      let flip := closeBall (negateMarkedBends G) C (P := [true]) (Q := [true]) rfl rfl a
      let mul := A.Ann.cohomologyCategory.compL V V V
      ¬ (close z = mul (close x) (close x) ∧ flip z = mul (flip x) (flip x)) := by
  obtain ⟨a, B, hB, hf, hn⟩ := opposite_core_identity_readings G C
  have unit := A.Ann.cohomologyCategory.id_compL V V e
  refine ⟨a, B, fun F i j h hi hj ⟨hp, hq⟩ => hn ?_⟩
  let z := sewBalls G a F i j h hi hj (Skein.mk B) (Skein.mk B)
  have hp' : closeBall G C (P := [true]) (Q := [true]) rfl rfl a z = e := by
    simpa only [hB, unit] using hp
  exact (congrArg Neg.neg hp'.symm).trans ((close_negate G C a z).symm.trans (by
    simpa only [hf, map_neg, LinearMap.neg_apply, neg_neg, unit] using hq))

omit [CharZero k] in
/-- Calibrate the same rounded filling at the two units. Agreement with actual
annular composition on the whole scalar input line is then equivalent to one
test on the specified geometric exterior (X 1758–1765, F 263–266, 1294–1302). -/
theorem oneCore_sewing_iff (a : Matching 1)
    (F : BallFilling G.lasagna.algebra.H (G.marking.evaluator.round a a))
    (i j : Fin F.n) (h : i ≠ j) (hi : G.marking.evaluator.round a a = F.link i)
    (hj : G.marking.evaluator.round a a = F.link j) (u : Rounded G a a)
    (hd : unbend G a a u = (G.gl2.disk 1).cohomologyCategory.id (web a))
    (ha : closeBall G C (P := [true]) (Q := [true]) rfl rfl a u = e) :
    let close := closeBall G C (P := [true]) (Q := [true]) rfl rfl a
    let sew := sewBalls G a F i j h hi hj
    let H := (((G.gl2.disk 1).Hom (web a) (web a)).Hdeg 0 0)
    close (sew u u) = e ↔
      ∀ x y, unbend G a a x ∈ H → unbend G a a y ∈ H →
        close (sew y x) = A.Ann.cohomologyCategory.compL V V V (close y) (close x) := by
  dsimp only
  have unit := A.Ann.cohomologyCategory.id_compL V V e
  constructor
  · intro hs x y hx hy
    obtain ⟨c, rfl⟩ := scalar_of_identity_ball G a u hd x hx
    obtain ⟨d, rfl⟩ := scalar_of_identity_ball G a u hd y hy
    simp only [map_smul, LinearMap.smul_apply, hs, ha, unit]
  · intro hs
    have hu := hd.symm ▸ (G.gl2.disk 1).cohomologyCategory.id_deg (web a)
    simpa only [ha, unit] using hs u u hu hu

end OneCore

end ExoticS4.MarkedMeridionalCut
