module

public import ExoticS4.Spikes.MM8Sides
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Unit

/-!
# Comparison of the two sides of MM8

Bar-Natan Fig. 12, F lines 599–601, 1272–1283 and ETW Lemma 4.14 (lines 2039–2075). With both
strands of one colour, every diagram of the two sides has one canonical state, at its oriented
resolution. The last diagram is equivalent to two strands, so the two sides differ by a unit,
which is computed from these states. It is −1. The signs of the events in the oriented reference
movie are not included here.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Spikes.MM8

open CategoryTheory Gl2.Tangle Equiv FoamCat ReidemeisterDiagram AlternatingCuts.Boxes
open MovieTool.MM7Recut

/-- Choose a number by the colour of the ends. -/
def pick (s : Bool) (a b : ℕ) : ℕ := if s then b else a

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- The inverse of an equivalence carries states back with the inverse coefficient. -/
theorem carries_inv {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    {i σ j τ} {a b : R} (hi : D.IsState i σ) (hσ : D.Canonical σ) (hτ : E.Canonical τ)
    (h : Diagram.Carries e.hom i σ j τ a) (hab : b * a = 1) :
    Diagram.Carries e.inv j τ i σ b := fun i' σ' hσ' => by
  have h' := h.entry_comp hσ hτ e.inv i' hσ'
  rw [Diagram.entry_eq_of_homotopic e.hom_inv hσ hσ', Cx.id_f, Diagram.Carries.entry_id hi] at h'
  linear_combination (-b) * h' - Diagram.entry e.inv.f j τ i' σ' * hab

/-! ### The local entries -/

theorem curl_entry (u : Bool) {A B M N : ℕ} (hM : ∀ x : Bool, M.testBit x.toNat = u)
    (hN : ∀ x : Bool, N.testBit x.toNat = curlState u (!u) x) (hB : B.testBit 0 = false) :
    Diagram.entry (curlEquiv (P := P) (k := k)).hom.f (curlStrandTable.resolution A)
      (curlStrandTable.colour M) (curlTable.resolution B) (curlTable.colour N) = P.r (!u) := by
  have hv : (curlTable (P := P) (k := k)).resolution B = false :=
    (Equiv.symm_apply_eq _).mpr (funext fun _ => hB)
  rw [hv]
  refine Eq.trans ?_ (negativeInsertion_opposite (P := P) (k := k) u)
  exact congrArg₂ (negativeCurlInclusionFoam (P := P) (k := k)).val (funext hM) (funext hN)

theorem parallel_entry (σ : Bool → Bool) {A B M N : ℕ}
    (hM : ∀ x, M.testBit (bigonCode x) = RII.expandC σ x)
    (hN : ∀ x : Bool, N.testBit x.toNat = σ x) (hA : A.testBit 0 = true ∧ A.testBit 1 = false) :
    Diagram.entry (parallelRemoval (P := P) (k := k)).hom.f
      ((bigonTable positiveSwap negativeSwap rfl rfl).resolution A)
      ((bigonTable positiveSwap negativeSwap rfl rfl).colour M)
      (strandsTable.resolution B) (strandsTable.colour N) = 1 := by
  have hv : (bigonTable (positiveSwap (P := P) (k := k)) negativeSwap rfl rfl).resolution A =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact hA.1
    · exact hA.2)
  rw [hv]
  refine Eq.trans ?_ (MovieMove.MM9.parallel_remove_coefficient
    (P := P) (k := k) σ)
  refine congrArg₂ ((RII.Parallel.projection (P := P) (k := k)).f (true, false) ()).val
    (funext fun x => ?_) (funext hN)
  rcases x with x | x
  · exact hM (.inl x)
  · exact hM (.inr x)

theorem antiparallel_entry (s : Bool) {A B M N : ℕ}
    (hM : ∀ x, M.testBit (bigonCode x) = nestedState s (!s) x)
    (hN : ∀ x : Bool, N.testBit x.toNat = s) (hA : A.testBit 0 = true ∧ A.testBit 1 = false) :
    Diagram.entry (antiparallelRemoval (P := P) (k := k)).hom.f
      ((bigonTable positiveTwo negativeTwo rfl rfl).resolution A)
      ((bigonTable positiveTwo negativeTwo rfl rfl).colour M)
      (strandsTable.resolution B) (strandsTable.colour N) = ↑(P.r (!s))⁻¹ * P.r s := by
  have hv : (bigonTable (positiveTwo (P := P) (k := k)) negativeTwo rfl rfl).resolution A =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact hA.1
    · exact hA.2)
  rw [hv]
  have h := r2Projection_entry (P := P) (k := k) s (!s)
  rw [Bool.not_not, Web.chi_pos rfl, one_mul, ← Movie.MM4.equiv_hom] at h
  refine Eq.trans ?_ h
  refine congrArg₂ ((antiparallelEquiv (P := P) (k := k)).hom.f (true, false) ()).val
    (funext fun x => ?_) (funext hN)
  rcases x with x | x
  · exact hM (.inl x)
  · exact hM (.inr x)

/-! ### The states of the diagrams -/

/-- The numbers of the common first diagram. -/
def startTable : (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).Table
    (antiparallelData (bigonData false)) :=
  antiparallelTable (bigonTable positiveTwo negativeTwo rfl rfl) rfl fun _ => rfl

/-- The numbers of the first diagram before insertion of the curl. -/
def beforeCurlTable : (firstCurl.plug (negativeStrand (P := P) (k := k))).Table
    (firstCurlData curlStrandData) := firstCurlTable curlStrandTable rfl fun _ => rfl

/-- The numbers of the diagram after insertion of the curl. -/
def afterCurlTable : (firstCurl.plug (negativeCurl (P := P) (k := k))).Table
    (firstCurlData curlData) := firstCurlTable curlTable rfl fun _ => rfl

/-- The numbers of the diagram before removal of the parallel bigon. -/
def beforeParallelTable : (parallelExterior.plug (parallelBigon (P := P) (k := k))).Table
    (parallelData (bigonData true)) :=
  parallelTable (bigonTable positiveSwap negativeSwap rfl rfl) rfl fun _ => rfl

/-- The numbers of the diagram after removal of the parallel bigon. -/
def afterParallelTable : (parallelExterior.plug (r2Strands (P := P) (k := k))).Table
    (parallelData strandsData) := parallelTable strandsTable rfl fun _ => rfl

/-- The numbers of the diagram after removal of the antiparallel bigon. -/
def afterAntiparallelTable : (antiparallelExterior.plug (r2Strands (P := P) (k := k))).Table
    (antiparallelData strandsData) := antiparallelTable strandsTable rfl fun _ => rfl

/-- The numbers of the two strands before insertion of the last curl. -/
def beforeLastTable : (lastCurl.plug (negativeStrand (P := P) (k := k))).Table
    (lastCurlData curlStrandData) := lastCurlTable curlStrandTable rfl fun _ => rfl

/-- The numbers of the common last diagram. -/
def endTable : (lastCurl.plug (negativeCurl (P := P) (k := k))).Table
    (lastCurlData curlData) := lastCurlTable curlTable rfl fun _ => rfl

/-- The chosen numbers are canonical states at oriented resolutions. -/
theorem states (s : Bool) :
    ((antiparallelData (bigonData false)).State 1 (pick s 5 250) ∧
      (antiparallelData (bigonData false)).Canonical (pick s 5 250) ∧
      (antiparallelData (bigonData false)).Oriented 1) ∧
    ((firstCurlData curlStrandData).State 1 (pick s 23 1000) ∧
      (firstCurlData curlStrandData).Canonical (pick s 23 1000) ∧
      (firstCurlData curlStrandData).Oriented 1) ∧
    ((firstCurlData curlData).State 2 (pick s 21 1002) ∧
      (firstCurlData curlData).Canonical (pick s 21 1002) ∧
      (firstCurlData curlData).Oriented 2) ∧
    ((triangleData (endpointData 0 false)).State 2 (canonicalBits s 0 false) ∧
      (triangleData (endpointData 0 false)).Canonical (canonicalBits s 0 false) ∧
      (triangleData (endpointData 0 false)).Oriented 2) ∧
    ((triangleData (endpointData 4 true)).State 4 (canonicalBits s 4 true) ∧
      (triangleData (endpointData 4 true)).Canonical (canonicalBits s 4 true) ∧
      (triangleData (endpointData 4 true)).Oriented 4) ∧
    ((parallelData (bigonData true)).State 1 (pick s 25 998) ∧
      (parallelData (bigonData true)).Canonical (pick s 25 998) ∧
      (parallelData (bigonData true)).Oriented 1) ∧
    ((parallelData strandsData).State 0 (pick s 6 249) ∧
      (parallelData strandsData).Canonical (pick s 6 249) ∧
      (parallelData strandsData).Oriented 0) ∧
    ((antiparallelData strandsData).State 0 (pick s 0 63) ∧
      (antiparallelData strandsData).Canonical (pick s 0 63) ∧
      (antiparallelData strandsData).Oriented 0) ∧
    ((lastCurlData curlStrandData).State 0 (pick s 0 63) ∧
      (lastCurlData curlStrandData).Canonical (pick s 0 63) ∧
      (lastCurlData curlStrandData).Oriented 0) ∧
    ((lastCurlData curlData).State 0 (pick s 2 61) ∧
      (lastCurlData curlData).Canonical (pick s 2 61) ∧ (lastCurlData curlData).Oriented 0) := by
  revert s
  decide +kernel

/-- The chosen states agree across the reorderings. -/
theorem agree (s : Bool) :
    (antiparallelData (bigonData false)).Agree (firstCurlData curlStrandData) [0, 0] []
      [0, 3, 4, 5, 6, 7, 8, 9, 1, 2] (pick s 5 250) (pick s 23 1000) ∧
    (firstCurlData curlData).Agree (triangleData (endpointData 0 false)) [1, 1, 1, 9] []
      [2, 8, 4, 5, 6, 7, 11, 12, 10, 1, 13, 0, 3, 9] (pick s 21 1002) (canonicalBits s 0 false) ∧
    (triangleData (endpointData 4 true)).Agree (parallelData (bigonData true)) [] [2, 2, 1, 8]
      [1, 8, 4, 5, 3, 11, 0, 12, 2, 9, 13, 6, 7, 10] (canonicalBits s 4 true) (pick s 25 998) ∧
    (parallelData strandsData).Agree (lastCurlData curlData) [] [1, 5] [5, 1, 6, 0, 2, 3, 4, 7]
      (pick s 6 249) (pick s 2 61) ∧
    (antiparallelData strandsData).Agree (lastCurlData curlStrandData) [4] [5]
      [0, 5, 2, 3, 1, 6, 4] (pick s 0 63) (pick s 0 63) := by
  revert s
  decide +kernel

/-- Inside each disk the ends determine the canonical state. -/
theorem determines (s : Bool) :
    curlStrandData.Determines curlData 1 (pick s 23 1000) 2 (pick s 21 1002) ∧
    (bigonData true).Determines strandsData 1 (pick s 25 998) 0 (pick s 6 249) ∧
    (bigonData false).Determines strandsData 1 (pick s 5 250) 0 (pick s 0 63) ∧
    curlStrandData.Determines curlData 0 (pick s 0 63) 0 (pick s 2 61) := by
  revert s
  decide +kernel

theorem spectators_eq (s : Bool) :
    pick s 23 1000 >>> 2 = pick s 21 1002 >>> 2 ∧ pick s 25 998 >>> 4 = pick s 6 249 >>> 2 ∧
      pick s 5 250 >>> 4 = pick s 0 63 >>> 2 ∧ pick s 0 63 >>> 2 = pick s 2 61 >>> 2 := by
  revert s
  decide +kernel

theorem local_bits (s : Bool) :
    ((∀ x : Bool, (pick s 23 1000).testBit x.toNat = !s) ∧
      ∀ x : Bool, (pick s 21 1002).testBit x.toNat = curlState (!s) (!!s) x) ∧
    ((∀ x, (pick s 25 998).testBit (bigonCode x) = RII.expandC (fun x => x ^^ s) x) ∧
      ∀ x : Bool, (pick s 6 249).testBit x.toNat = (x ^^ s)) ∧
    ((∀ x, (pick s 5 250).testBit (bigonCode x) = nestedState s (!s) x) ∧
      ∀ x : Bool, (pick s 0 63).testBit x.toNat = s) ∧
    ∀ x : Bool, (pick s 2 61).testBit x.toNat = curlState s (!s) x := by
  revert s
  decide +kernel

theorem firstCurl_carries (s : Bool) :
    Diagram.Carries (firstCurl.mapHEquiv (curlEquiv (P := P) (k := k))).hom
      (beforeCurlTable.resolution 1) (beforeCurlTable.colour (pick s 23 1000))
      (afterCurlTable.resolution 2) (afterCurlTable.colour (pick s 21 1002)) (P.r s : R) := by
  have h := curlStrandTable.carries curlTable (fun _ => rfl) (determines s).1
    (curlEquiv (P := P) (k := k)).hom
  rw [curl_entry (!s) (local_bits s).1.1 (local_bits s).1.2 (by decide), Bool.not_not] at h
  exact curlStrandTable.carries_placed curlTable
    (positiveSwap.tensor (negativeTwo.tensor (terminalTable 0))) _ _ h rfl (spectators_eq s).1
    ((beforeCurlTable.isState_iff _ _).mpr (states s).2.1.1)

theorem parallel_carries (s : Bool) :
    Diagram.Carries (parallelExterior.mapHEquiv (parallelRemoval (P := P) (k := k))).hom
      (beforeParallelTable.resolution 1) (beforeParallelTable.colour (pick s 25 998))
      (afterParallelTable.resolution 0) (afterParallelTable.colour (pick s 6 249)) (1 : R) := by
  have h := (bigonTable positiveSwap negativeSwap rfl rfl).carries strandsTable (fun _ => rfl)
    (determines s).2.1 (parallelRemoval (P := P) (k := k)).hom
  rw [parallel_entry _ (local_bits s).2.1.1 (local_bits s).2.1.2 (by decide)] at h
  exact (bigonTable positiveSwap negativeSwap rfl rfl).carries_placed strandsTable
    (negativeTwo.tensor (terminalTable 0)) _ _ h rfl (spectators_eq s).2.1
    ((beforeParallelTable.isState_iff _ _).mpr (states s).2.2.2.2.2.1.1)

theorem antiparallel_carries (s : Bool) :
    Diagram.Carries (antiparallelExterior.mapHEquiv (antiparallelRemoval (P := P) (k := k))).hom
      (startTable.resolution 1) (startTable.colour (pick s 5 250))
      (afterAntiparallelTable.resolution 0) (afterAntiparallelTable.colour (pick s 0 63))
      (↑(P.r (!s))⁻¹ * P.r s : R) := by
  have h := (bigonTable positiveTwo negativeTwo rfl rfl).carries strandsTable (fun _ => rfl)
    (determines s).2.2.1 (antiparallelRemoval (P := P) (k := k)).hom
  rw [antiparallel_entry s (local_bits s).2.2.1.1 (local_bits s).2.2.1.2 (by decide)] at h
  exact (bigonTable positiveTwo negativeTwo rfl rfl).carries_placed strandsTable
    (terminalTable (-1)) _ _ h rfl (spectators_eq s).2.2.1
    ((startTable.isState_iff _ _).mpr (states s).1.1)

theorem lastCurl_carries (s : Bool) :
    Diagram.Carries (lastCurl.mapHEquiv (curlEquiv (P := P) (k := k))).hom
      (beforeLastTable.resolution 0) (beforeLastTable.colour (pick s 0 63))
      (endTable.resolution 0) (endTable.colour (pick s 2 61)) (P.r (!s) : R) := by
  have h := curlStrandTable.carries curlTable (fun _ => rfl) (determines s).2.2.2
    (curlEquiv (P := P) (k := k)).hom
  rw [curl_entry s (local_bits s).2.2.1.2 (local_bits s).2.2.2 (by decide)] at h
  exact curlStrandTable.carries_placed curlTable (terminalTable 0) _ _ h rfl
    (spectators_eq s).2.2.2 ((beforeLastTable.isState_iff _ _).mpr (states s).2.2.2.2.2.2.2.2.1.1)

/-- The side of negative separation has coefficient `r s` at the states with ends `s`. -/
theorem negativeSide_carries (s : Bool) :
    Diagram.Carries (negativeSide (P := P) (k := k)).hom
      (startTable.resolution 1) (startTable.colour (pick s 5 250))
      (endTable.resolution 0) (endTable.colour (pick s 2 61)) (P.r s : R) := by
  obtain ⟨h₀, -, -, -, -, -, -, h₁, h₂, h₃⟩ := states s
  have hr := afterAntiparallelTable.carries_reordering (P := P) (k := k) beforeLastTable
    (fun _ => rfl) strand_reorders h₁.2.2 h₂.2.2 (agree s).2.2.2.2
    ((afterAntiparallelTable.isState_iff _ _).mpr h₁.1)
  have h := (antiparallel_carries (P := P) (k := k) s).comp
    ((startTable.canonical_iff _).mpr h₀.2.1) ((afterAntiparallelTable.canonical_iff _).mpr h₁.2.1)
    (hr.comp ((afterAntiparallelTable.canonical_iff _).mpr h₁.2.1)
      ((beforeLastTable.canonical_iff _).mpr h₂.2.1) (lastCurl_carries s))
  have hc : (↑(P.r (!s))⁻¹ * P.r s * (1 * P.r (!s)) : R) = P.r s := by
    rw [one_mul, mul_right_comm, Units.inv_mul, one_mul]
  exact hc ▸ h

/-! ### The side of positive separation -/

/-- The entry of the R3 move in its exterior is that of the mirror image. -/
theorem triangle_entry (s : Bool) :
    Diagram.entry (triangleExterior.mapHEquiv (mirrorAlternatingEquiv (P := P) (k := k))).hom.f
      ((triangleTable 0 false).resolution 2)
      ((triangleTable 0 false).colour (canonicalBits s 0 false))
      ((triangleTable 4 true).resolution 4)
      ((triangleTable 4 true).colour (canonicalBits s 4 true)) = -1 := by
  have hs := ((triangleTable (P := P) (k := k) 0 false).isState_iff _ _).mpr
    (states s).2.2.2.1.1
  have h₀ : (triangleTable (P := P) (k := k) 0 false).resolution 2 = mirrorOrientedVertex 0 false :=
    (endpointTable 0 false).mirror_resolution (by decide +kernel)
  have h₁ : (triangleTable (P := P) (k := k) 4 true).resolution 4 = mirrorOrientedVertex 4 true :=
    (endpointTable 4 true).mirror_resolution (by decide +kernel)
  rw [h₀] at hs ⊢
  rw [h₁]
  refine Eq.trans ?_ (mirrorAlternating_entry (P := P) (k := k) s)
  refine (Matrix.diagonal_mul _ _ _ _).trans ?_
  exact (congrArg (· * _) (Web.chi_pos hs)).trans (one_mul _)

/-- The steps before the R3 move. -/
def beforeTriangle : Cx.HEquiv
    (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).complex
    (triangleExterior.plug (endpoint 0 false).mirror).complex :=
  (Cx.HEquiv.ofIso startStill.iso).trans <|
    (firstCurl.mapHEquiv curlEquiv).trans (Cx.HEquiv.ofIso curlStill.iso)

/-- The steps after the R3 move. -/
def afterTriangle : Cx.HEquiv
    (triangleExterior.plug (endpoint (P := P) (k := k) 4 true).mirror).complex
    (lastCurl.plug negativeCurl).complex :=
  (Cx.HEquiv.ofIso triangleStill.iso).trans <|
    (parallelExterior.mapHEquiv parallelRemoval).trans (Cx.HEquiv.ofIso endStill.iso)

theorem positiveSide_hom : (positiveSide (P := P) (k := k)).hom =
    (beforeTriangle.hom ≫ (triangleExterior.mapHEquiv mirrorAlternatingEquiv).hom) ≫
      afterTriangle.hom := by
  simp only [positiveSide, beforeTriangle, afterTriangle, Cx.HEquiv.trans, Category.assoc]

theorem beforeTriangle_carries (s : Bool) :
    Diagram.Carries (beforeTriangle (P := P) (k := k)).hom
      (startTable.resolution 1) (startTable.colour (pick s 5 250))
      ((triangleTable 0 false).resolution 2)
      ((triangleTable 0 false).colour (canonicalBits s 0 false)) (P.r s : R) := by
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := states s
  have a := startTable.carries_reordering (P := P) (k := k) beforeCurlTable (fun _ => rfl)
    start_reorders h₀.2.2 h₁.2.2 (agree s).1 ((startTable.isState_iff _ _).mpr h₀.1)
  have b := afterCurlTable.carries_reordering (P := P) (k := k) (triangleTable 0 false)
    (fun _ => rfl) curl_reorders h₂.2.2 h₃.2.2 (agree s).2.1
    ((afterCurlTable.isState_iff _ _).mpr h₂.1)
  have h := a.comp ((startTable.canonical_iff _).mpr h₀.2.1)
    ((beforeCurlTable.canonical_iff _).mpr h₁.2.1)
    ((firstCurl_carries s).comp ((beforeCurlTable.canonical_iff _).mpr h₁.2.1)
      ((afterCurlTable.canonical_iff _).mpr h₂.2.1) b)
  rw [one_mul, mul_one] at h
  exact h

theorem afterTriangle_carries (s : Bool) :
    Diagram.Carries (afterTriangle (P := P) (k := k)).hom
      ((triangleTable 4 true).resolution 4)
      ((triangleTable 4 true).colour (canonicalBits s 4 true))
      (endTable.resolution 0) (endTable.colour (pick s 2 61)) (1 : R) := by
  obtain ⟨-, -, -, -, h₄, h₅, h₆, -, -, h₉⟩ := states s
  have a := (triangleTable 4 true).carries_reordering (P := P) (k := k) beforeParallelTable
    (fun _ => rfl) triangle_reorders h₄.2.2 h₅.2.2 (agree s).2.2.1
    (((triangleTable 4 true).isState_iff _ _).mpr h₄.1)
  have b := afterParallelTable.carries_reordering (P := P) (k := k) endTable (fun _ => rfl)
    end_reorders h₆.2.2 h₉.2.2 (agree s).2.2.2.1 ((afterParallelTable.isState_iff _ _).mpr h₆.1)
  have h := a.comp (((triangleTable 4 true).canonical_iff _).mpr h₄.2.1)
    ((beforeParallelTable.canonical_iff _).mpr h₅.2.1)
    ((parallel_carries s).comp ((beforeParallelTable.canonical_iff _).mpr h₅.2.1)
      ((afterParallelTable.canonical_iff _).mpr h₆.2.1) b)
  rw [one_mul, one_mul] at h
  exact h

/-! ### The comparison -/

/-- Two strands with the quantum shift of the curl. -/
def strands : FoamCat P k Bool := ⟨Bool, MatchingModel.web 1, -1⟩

/-- The numbers of two strands. -/
def strandsFlatTable : (Diagram.flat (strands (P := P) (k := k))).Table
    ⟨[0, 1], [0, 1], [], [], [], -1⟩ :=
  Diagram.Table.flat (X := strands) (next := [0, 1]) (out := [0, 1]) .bool .bool
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem strands_reorders : (lastCurlData curlStrandData).Reorders
    ⟨[0, 1], [0, 1], [], [], [], -1⟩ [] [0, 0, 0, 1] [2, 3, 0, 1, 4, 5] [] := by
  decide +kernel

/-- Remove the curl of the last diagram. -/
def endEquiv : Cx.HEquiv (lastCurl.plug (negativeCurl (P := P) (k := k))).complex
    (Diagram.flat strands).complex :=
  (lastCurl.mapHEquiv curlEquiv).symm.trans
    (Cx.HEquiv.ofIso (beforeLastTable.reordering strandsFlatTable (fun _ => rfl)
      strands_reorders).iso)

/-- Two strands have only scalar endomorphisms (F l.1206–1211). -/
theorem strands_scalar (f : strands (P := P) (k := k) ⟶ strands) :
    ∃ c : k, f = c • 𝟙 (strands (P := P) (k := k)) := by
  have hf : IsFoam P k (MatchingModel.web (1 : Perm Bool)) (MatchingModel.web 1) 0 f.val :=
    f.property.of_eq (sub_self _)
  obtain ⟨c, hc⟩ := MatchingModel.degree_zero_matching_span 1 hf
  exact ⟨c, FoamCat.hom_ext hc⟩

/-- The two sides of MM8 agree up to a unit of the coefficient ring. -/
theorem exists_unit (hinj : Function.Injective (algebraMap k R)) :
    ∃ u : kˣ, Cx.Homotopic (positiveSide (P := P) (k := k)).hom
      (Cx.smulMap (u : k) negativeSide.hom) := by
  obtain ⟨u, hu, -⟩ := (identitySimple (strands (P := P) (k := k)) strands_scalar hinj
    0).existsUnique_unit (identitySimple_generator _ _ _ _) (negativeSide.trans endEquiv)
    (positiveSide.trans endEquiv)
  refine ⟨u, ?_⟩
  have cancel (φ : (antiparallelExterior.plug (antiparallelBigon (P := P) (k := k))).complex ⟶
      (lastCurl.plug negativeCurl).complex) :
      Cx.Homotopic ((φ ≫ endEquiv.hom) ≫ endEquiv.inv) φ := by
    have h := endEquiv.hom_inv.comp_right φ
    rwa [Category.comp_id, ← Category.assoc] at h
  have h := hu.comp_left endEquiv.inv
  have h' := cancel (Cx.smulMap (u : k) negativeSide.hom)
  rw [Cx.smulMap_comp] at h'
  exact (cancel positiveSide.hom).symm.trans (h.trans h')

/-- The two sides of MM8 differ by the sign −1 before the geometric signs of the events are
included. The R1 and R2 maps of both sides are `negativeCurlInclusion`, `RII.Parallel.projection`
and `RII.antiparallelProjection`. The R3 map is the mirror image of `alternatingEquiv`, which
contains one negated antiparallel R2 map (`AlternatingR3.siteEquiv true`). -/
theorem positiveSide_homotopic (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (positiveSide (P := P) (k := k)).hom
      (Cx.smulMap (-1 : k) negativeSide.hom) := by
  obtain ⟨u, hu⟩ := exists_unit (P := P) (k := k) hinj
  obtain ⟨h₀, -, -, h₃, h₄, -, -, -, -, h₉⟩ := states false
  have c₀ := ((startTable (P := P) (k := k)).canonical_iff _).mpr h₀.2.1
  have c₃ := ((triangleTable (P := P) (k := k) 0 false).canonical_iff _).mpr h₃.2.1
  have c₄ := ((triangleTable (P := P) (k := k) 4 true).canonical_iff _).mpr h₄.2.1
  have c₉ := ((endTable (P := P) (k := k)).canonical_iff _).mpr h₉.2.1
  have hl := (beforeTriangle_carries (P := P) (k := k) false).entry_comp c₀ c₃
    (triangleExterior.mapHEquiv mirrorAlternatingEquiv).hom
    ((triangleTable 4 true).resolution 4) c₄
  rw [triangle_entry] at hl
  have hi := carries_inv (afterTriangle (P := P) (k := k))
    (((triangleTable 4 true).isState_iff _ _).mpr h₄.1) c₄ c₉ (afterTriangle_carries false)
    (one_mul 1)
  have hr := ((negativeSide_carries (P := P) (k := k) false).comp c₀ c₉ hi).entry_eq c₄
  have h := hu.comp_left (afterTriangle (P := P) (k := k)).inv
  have h' := afterTriangle.hom_inv.comp_right (beforeTriangle.hom ≫
    (triangleExterior.mapHEquiv (mirrorAlternatingEquiv (P := P) (k := k))).hom)
  rw [Category.comp_id, ← Category.assoc, ← positiveSide_hom] at h'
  have key := Diagram.entry_eq_of_homotopic (h'.symm.trans h) c₀ c₄ (startTable.resolution 1)
    ((triangleTable 4 true).resolution 4)
  rw [hl, Cx.smulMap_comp] at key
  have hsm := movieCoefficient_smul (startTable.resolution 1)
    ((triangleTable (P := P) (k := k) 4 true).resolution 4)
    (startTable.colour (pick false 5 250) ∘ Diagram.arcs _ _)
    ((triangleTable 4 true).colour (canonicalBits false 4 true) ∘ Diagram.arcs _ _) (u : k)
    (negativeSide.hom ≫ afterTriangle.inv)
  have hk : (P.r false : R) * -1 = algebraMap k R u * (P.r false * 1) :=
    key.trans (hsm.trans (congrArg _ hr))
  have hu' : (u : k) = -1 := hinj (by
    rw [map_neg, map_one]
    refine (P.r false).isUnit.mul_left_cancel ?_
    linear_combination -hk)
  exact hu' ▸ hu

end ExoticS4.Spikes.MM8
