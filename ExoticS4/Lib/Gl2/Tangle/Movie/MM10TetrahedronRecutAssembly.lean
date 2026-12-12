/- Unified four-strand MM10 tetrahedron movie-move recut, matching, and rigidity assembly. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Disk
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Exchange
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Matches
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10MixedCuts
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10StackRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Through
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10TripleRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Unit
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Word

/-!
# Unified MM10 Tetrahedron Movie-Move Recut, Matching, and Rigidity Assembly

Pure-library assembly unifying all eleven four-strand `Movie.MM10*` leaves (`MM10`, `MM10Word`,
`MM10Disk`, `MM10Exchange`, `MM10Matches`, `MM10MixedCuts`, `MM10StackRecut`, `MM10TripleRecut`,
`MM10Recut`, `MM10Through`, `MM10Unit`) for the tetrahedron movie move MM10 (Bar-Natan Figure 12,
ETW Lemma 4.16 l.2137–2142, Paper F l.596–601, 1201–1232, 1272–1283):

1. **Section 1 — MM10 Core Model, Braid Words, Placed RIII Disks & Distant Exchanges
   (`MM10BandGeometry`, `MM10CoreWordDiskPackage`)**:
   Combinatorial and geometric invariants of the eight tetrahedron bands (`still`, `before`,
   `after`, `above`, `below`, `omitted`, `offset`, `turned`, `startsLeft`, `signs`, `uniformStep`),
   bijectivity and opposite-order reversal of `omitted`, exchange involutivity, exact marked-arc
   defect hierarchy (`22` for disk cuts, `24` for measured stills, `28` for six-letter words,
   `10` vs `12` for single triple boxes), syntactic non-equality obstructions across all three
   presentations, identification `place turn D = (diskContext turn).plug D`, and functoriality of
   `stackIso`, `placedStackIso`, `placeIso`, `wordCongr`, and `stillIso`.
2. **Section 2 — MM10 Matchings & Mixed-Cut Combinatorics Package
   (`MM10MatchingCatalog`, `MM10MixedCutCatalog`)**:
   Homological degree-zero theorems for `wordIndex`, `leftOriented`, `rightOriented`, and stills;
   `Matches` extensions for `wordCongr`, `wordSnoc`, `sixIso`, `stillIso`, and word-insertion
   isomorphisms; the three-way `StepSignClass` (`allNeg` / `posPosNeg` / `posNegNeg`) census
   (2 uniform + 2 `++-` + 4 `+--` = 8 bands); and unified `ProductBlock` theorems covering all
   eight tetrahedron bands and all placed three-strand boxes in both time directions.
3. **Section 3 — MM10 Stack Recut, Triple Recut & Full Recut Equivalence Package
   (`MM10StackTripleRecutPackage`, `MM10FullRecutPathPackage`)**:
   Algebra of `signedIso`, `WebRecut` transport, `stackAssoc`, and `stackExchangeIso`; triple-box
   recut combinatorics (`tripleVertexPerm` involution, `tripleKoszul` vanishing on oriented
   resolutions, 12-arc bijection `tripleArcEquiv`, exact `placedWord` recovery from `tripleSites`
   and `tripleSigns`, and direct `tripleIso` vs `leftBox`/`rightBox` comparison); and assembled
   recut-presentation steps `recutStep`, `recutSidePath`, `recutPositivePath`, and
   `recutNegativePath` with bidirectional `+1` `ThroughTest` certificates.
4. **Section 4 — MM10 Through-Strand Pigment Tests & Hom Unit Rigidity Package
   (`MM10ThroughTestRigidityPackage`)**:
   Uniqueness, congruence, scalar/linear/ring-homomorphism calculus, `MapsStates`/`Matches`
   evaluation, and homotopy-unit extraction for `ThroughTest`; constructive `wordThroughTest` for
   arbitrary four-strand braid words; bidirectional `+1` `ThroughTest` evaluations for `stillIso`,
   `boxStep`, `boxEvent`, `r3Step`, `band`, `bands`, `positiveSide`, and `negativeSide`; and
   `SimpleLocalHom` rigidity transport from `wordInverse` across every MM10 complex (`stillWord`,
   `stillDiagram`, `stepCut`, `groupedDiagram`, `tripleLayers`, and plugged RIII disks).
5. **Section 5 — Master MM10 Tetrahedron Recut Unifying Assembly
   (`MM10TetrahedronRecutPackage`)**:
   Upgrades both the word presentation (`positiveSide`, `negativeSide`) and the recut presentation
   (`recutPositivePath`, `recutNegativePath`) to full forward- and reverse-time chain homotopies
   with exact phase `+1`, proves the **Grand Four-Way MM10 Tetrahedron Homotopy Theorem**
   identifying all four paths up to `stillIso` conjugation, establishes the 8-band stepwise
   word-vs-recut homotopy bridge and endpoint-exchange bridge, and proves invariance under
   arbitrary four-strand `DiagramContext` placement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM10TetrahedronRecutAssembly

open CategoryTheory Equiv
open ExoticS4.Movie.ExceptionalQuadruple ReferenceWord
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Movie
open ExoticS4.Gl2.Tangle.Movie.MM10
open ExoticS4.Gl2.Tangle.MovieTool
open ExoticS4.Gl2.Tangle.MovieTool.R3Input
open ExoticS4.Gl2.Tangle.MovieTool.R3Placement
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open scoped Web

/-! ### Section 1: MM10 Core Model, Braid Words, Placed RIII Disks & Distant Exchanges -/

section CoreModelAndWordDisk

/-! #### 1.1 Combinatorial & Geometric Invariants of the Four-Strand Tetrahedron -/

/-- Every measured still in either MM10 movie has exactly six crossing layers. -/
theorem still_length (side : Bool) (stage : Fin 5) :
    (still side stage).length = 6 := by
  decide +revert

/-- Interchanging two adjacent layers at index `n` preserves the total layer count. -/
theorem exchange_length (n : ℕ) (w : List Layer) :
    (exchange n w).length = w.length := by
  simp only [exchange, List.length_append, List.length_reverse, List.length_take,
    List.length_drop]
  omega

/-- Interchanging two adjacent layers at index `n` is an involution whenever `n + 2 ≤ w.length`. -/
theorem exchange_involutive {n : ℕ} {w : List Layer} (h : n + 2 ≤ w.length) :
    exchange n (exchange n w) = w := by
  have htake : (w.take n).length = n := List.length_take_of_le (by omega)
  have hmid : ((w.drop n).take 2).length = 2 := by
    rw [List.length_take, List.length_drop]; omega
  have hmidr : (((w.drop n).take 2).reverse).length = 2 := by
    rw [List.length_reverse, hmid]
  unfold exchange
  have h1 : (w.take n ++ ((w.drop n).take 2).reverse ++ w.drop (n + 2)).take n = w.take n := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have h2 : ((w.take n ++ ((w.drop n).take 2).reverse ++ w.drop (n + 2)).drop n).take 2 =
      ((w.drop n).take 2).reverse := by
    rw [List.append_assoc, List.drop_append, htake, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h3 : (w.take n ++ ((w.drop n).take 2).reverse ++ w.drop (n + 2)).drop (n + 2) =
      w.drop (n + 2) := by
    have hlen : (w.take n ++ ((w.drop n).take 2).reverse).length = n + 2 := by
      rw [List.length_append, htake, hmidr]
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append]
  rw [h1, h2, h3, List.reverse_reverse, List.append_assoc]
  have h4 : (w.drop n).take 2 ++ w.drop (n + 2) = w.drop n := by
    have hd : w.drop (n + 2) = (w.drop n).drop 2 := by
      rw [List.drop_drop]
    rw [hd, List.take_append_drop]
  rw [h4, List.take_append_drop]

/-- Every pre-event word `before side step` has length six. -/
theorem before_length (side : Bool) (step : Fin 4) :
    (before side step).length = 6 := by
  decide +revert

/-- Every post-event word `after side step` has length six. -/
theorem after_length (side : Bool) (step : Fin 4) :
    (after side step).length = 6 := by
  decide +revert

/-- The upper exterior `above side step` has length `offset step`. -/
theorem above_length (side : Bool) (step : Fin 4) :
    (above side step).length = offset step := by
  decide +revert

/-- The lower exterior `below side step` has length `3 - offset step`. -/
theorem below_length (side : Bool) (step : Fin 4) :
    (below side step).length = 3 - offset step := by
  decide +revert

/-- The upper and lower exteriors together contain the three spectator crossings. -/
theorem above_add_below_length (side : Bool) (step : Fin 4) :
    (above side step).length + (below side step).length = 3 := by
  decide +revert

/-- Every placed local R3 primitive word has exactly three signed letters. -/
theorem placedWord_length (turn left : Bool) (s : Bool × Bool × Bool) :
    (placedWord turn left s).length = 3 := by
  rcases s with ⟨p, q, r⟩
  cases turn <;> cases left <;> rfl

/-- Converting a list of layers to signed letters preserves length. -/
theorem letters_length (w : List Layer) : (letters w).length = w.length :=
  List.length_map _

/-- Exact characterization of which bands require a pre-event disjoint crossing exchange. -/
theorem before_eq_still_iff (side : Bool) (step : Fin 4) :
    before side step = still side step.castSucc ↔
      ¬ ((side = true ∧ step = 0) ∨ (side = false ∧ step = 2)) := by
  decide +revert

/-- Exact characterization of which bands require a post-event disjoint crossing exchange. -/
theorem after_eq_still_iff (side : Bool) (step : Fin 4) :
    after side step = still side step.succ ↔
      ¬ ((side = true ∧ step = 1) ∨ (side = false ∧ step = 3)) := by
  decide +revert

/-- Reversing the common-end exchanges recovers the initial and terminal stills. -/
theorem common_ends_symm :
    exchange 0 (still false 0) = still true 0 ∧
      exchange 4 (still true 4) = still false 4 := by
  decide

/-- The two sides of MM10 omit the four physical sheets in exact opposite order. -/
theorem omitted_reverse (step : Fin 4) :
    omitted false step = omitted true step.rev := by
  decide +revert

/-- On either side of MM10, `omitted side` is bijective onto `Fin 4`. -/
theorem omitted_bijective (side : Bool) : Function.Bijective (omitted side) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    cases side <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · intro i
    cases side <;> fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩

/-- The sheet-omission permutation `Fin 4 ≃ Fin 4` on side `side : Bool`. -/
def omittedEquiv (side : Bool) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (omitted side) (omitted_bijective side)

/-- Every physical sheet `i : Fin 4` is omitted at a unique step `step : Fin 4` on `side`. -/
theorem exists_unique_omitted (side : Bool) (i : Fin 4) :
    ∃! step : Fin 4, omitted side step = i :=
  ⟨(omittedEquiv side).symm i, (omittedEquiv side).apply_symm_apply i,
    fun _ h => ((omittedEquiv side).symm_apply_eq.mpr h.symm).symm⟩

/-- Every physical triple track `i : Fin 4` lies in a unique physical gap interval on `side`. -/
theorem exists_unique_band_for_sheet (side : Bool) (i : Fin 4) :
    ∃! step : Fin 4,
      let s := time side
      heightSlopeTriple 2 1 s i ∈ Set.Ioo
        (gapHeight 2 1 s (physicalStage side step.castSucc))
        (gapHeight 2 1 s (physicalStage side step.succ)) := by
  obtain ⟨step, hstep, huniq⟩ := exists_unique_omitted side i
  refine ⟨step, (triple_in_band side step i).mpr hstep.symm, fun step' h' => ?_⟩
  exact huniq step' ((triple_in_band side step' i).mp h').symm

/-- The box orientation `turned` flips between the two sides at every step index. -/
theorem turned_opposite (step : Fin 4) :
    turned false step = !(turned true step) := by
  decide +revert

/-- On each side, `turned` is symmetric under step reversal (`step ↦ step.rev`). -/
theorem turned_rev (side : Bool) (step : Fin 4) :
    turned side step.rev = turned side step := by
  decide +revert

/-- The starting primitive direction alternates with step parity (`121, 212, 121, 212`). -/
theorem startsLeft_parity (step : Fin 4) :
    startsLeft step = decide (step.val % 2 = 0) := by
  decide +revert

/-- `startsLeft` reverses under `Fin.rev`. -/
theorem startsLeft_rev (step : Fin 4) :
    startsLeft step.rev = !(startsLeft step) := by
  decide +revert

/-- The uniform steps on the two sides are opposite under `Fin.rev` (`1` vs `2`). -/
theorem uniformStep_rev :
    uniformStep false = (uniformStep true).rev := by
  decide

/-- A step is the uniform step on `side` iff it omits sheet `1`. -/
theorem omitted_eq_one_iff (side : Bool) (step : Fin 4) :
    omitted side step = 1 ↔ step = uniformStep side := by
  decide +revert

/-- Sheet `1` is the unique sheet whose local 121 sign triple is all-negative
`(false, false, false)`. -/
theorem signs_eq_allNeg_iff (i : Fin 4) :
    signs i = (false, false, false) ↔ i = 1 := by
  decide +revert

/-- Exhaustive sign-triple classification of the four physical sheets. -/
theorem signs_classification (i : Fin 4) :
    (i = 0 ∧ signs i = (true, true, false)) ∨
      (i = 1 ∧ signs i = (false, false, false)) ∨
      ((i = 2 ∨ i = 3) ∧ signs i = (true, false, false)) := by
  fin_cases i <;> decide

/-- The active three-layer slice before step `step` has length three and permutes `tripleLabels`. -/
theorem band_active_slices (side : Bool) (step : Fin 4) :
    let a := ((before side step).drop (offset step)).take 3
    let b := ((after side step).drop (offset step)).take 3
    a.length = 3 ∧ b.length = 3 ∧
      (a.map Prod.snd).Perm (tripleLabels (omitted side step)) ∧
      b.map Prod.snd = (a.map Prod.snd).reverse := by
  have hb := band_reading side step
  refine ⟨?_, ?_, hb.2.2.1, hb.2.2.2.1⟩
  · have hlen := before_length side step
    rw [List.length_take, List.length_drop, hlen]
    fin_cases step <;> decide
  · have hlen := after_length side step
    rw [List.length_take, List.length_drop, hlen]
    fin_cases step <;> decide

/-! #### 1.2 Marked-Arc Obstruction Hierarchy (`10` vs `12`, `22` vs `24` vs `28`) -/

section MarkedArcs

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- Marked arcs of a flat web equal the cardinality of its arc set. -/
@[simp] theorem markedArcs_flat {C : Type} (X : FoamCat P k C) :
    markedArcs (Diagram.flat X) = Fintype.card X.E := rfl

/-- Marked arcs are additive under tensor product of diagrams. -/
@[simp] theorem markedArcs_tensor {C D : Type} (X : Diagram P k C) (Y : Diagram P k D) :
    markedArcs (X.tensor Y) = markedArcs X + markedArcs Y := rfl

/-- Marked arcs are invariant under `reglue` and `close`. -/
@[simp] theorem markedArcs_reglue {C : Type} (θ : Perm C) (X : Diagram P k C) :
    markedArcs (X.reglue θ) = markedArcs X := rfl

/-- Marked arcs are invariant under `close`. -/
@[simp] theorem markedArcs_close {C D : Type} (f : D ↪ C) (X : Diagram P k C) :
    markedArcs (X.close f) = markedArcs X := rfl

/-- Marked arcs are additive under `Placed.stack`. -/
theorem markedArcs_placedStack (D E : Diagram P k (Fin 4)) :
    markedArcs (Placed.stack D E) = markedArcs D + markedArcs E := rfl

/-- Marked arcs are additive under `Vertical.stack`. -/
theorem markedArcs_verticalStack {C : Type} (s : C → Bool) (D E : Diagram P k C) :
    markedArcs (Vertical.stack s D E) = markedArcs D + markedArcs E := rfl

/-- A single placed four-strand crossing has four marked arcs. -/
theorem markedArcs_crossing (a : Fin 3) (b : Bool) :
    markedArcs (Placed.crossing (P := P) (k := k) a b) = 4 := by
  fin_cases a <;> cases b <;> rfl

/-- A four-strand word `word w` has `4 * w.length + 4` marked arcs (4 per crossing plus the
bottom `Vertical.strands` cap). -/
theorem markedArcs_word (w : List Signed) :
    markedArcs (word (P := P) (k := k) w) = 4 * w.length + 4 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change markedArcs (Placed.crossing x.1 x.2) + markedArcs (word w) = 4 * (w.length + 1) + 4
    rw [markedArcs_crossing, ih]
    omega

/-- Every six-crossing word presentation `stillWord side j` has 28 marked arcs. -/
theorem markedArcs_stillWord (side : Bool) (j : Fin 5) :
    markedArcs (stillWord (P := P) (k := k) side j) = 28 := by
  rw [stillWord, markedArcs_word, letters_length, still_length]

/-- Syntactic obstruction: `stillWord side j` (28 marks) is never literally equal to
`Placed.diagram side j'` (24 marks), even though `stillIso` identifies their complexes. -/
theorem stillWord_ne_placedDiagram (side : Bool) (j : Fin 5) (side' : Bool) (j' : Fin 5) :
    stillWord (P := P) (k := k) side j ≠ Placed.diagram side' j' := fun h =>
  (by decide : (28 : ℕ) ≠ 24)
    ((markedArcs_stillWord side j).symm.trans
      ((congrArg markedArcs h).trans (still_marks side' j')))

/-- Syntactic obstruction: `stillWord` (28 marks) never equals any plugged disk cut (22 marks). -/
theorem stillWord_ne_diskCut (side : Bool) (j : Fin 5) (side' : Bool) (step : Fin 4)
    (left p q r : Bool) :
    stillWord (P := P) (k := k) side j ≠
      (exterior side' step).plug (if left then leftSigned p q r else rightSigned p q r) := fun h =>
  (by decide : (28 : ℕ) ≠ 22)
    ((markedArcs_stillWord side j).symm.trans
      ((congrArg markedArcs h).trans (disk_marks side' step left p q r)))

/-- Placing a three-strand diagram beside the fourth spectator wire adds exactly one marked arc. -/
theorem markedArcs_place (turn : Bool) (D : Diagram P k (Fin 3)) :
    markedArcs (place turn D) = markedArcs D + 1 := rfl

/-- Both local three-strand R3 primitives (`leftSigned` and `rightSigned`) have nine marked arcs. -/
theorem markedArcs_localPrimitive (left p q r : Bool) :
    markedArcs (if left then leftSigned (P := P) (k := k) p q r else rightSigned p q r) = 9 := by
  cases left <;> cases p <;> cases q <;> cases r <;> rfl

/-- Placing a three-strand R3 primitive beside the spectator strand yields ten marked arcs. -/
theorem markedArcs_place_primitive (turn left p q r : Bool) :
    markedArcs (place (P := P) (k := k) turn
      (if left then leftSigned p q r else rightSigned p q r)) = 10 := by
  rw [markedArcs_place, markedArcs_localPrimitive]

/-- Complete marked-arc defect hierarchy across the three MM10 six-crossing presentations
(`diskCut`: 22, `Placed.diagram`: 24, `stillWord`: 28). -/
theorem markedArcs_defect_hierarchy (side : Bool) (step : Fin 4) (stage : Fin 5)
    (left p q r : Bool) :
    markedArcs ((exterior (P := P) (k := k) side step).plug
        (if left then leftSigned p q r else rightSigned p q r)) + 2 =
      markedArcs (Placed.diagram (P := P) (k := k) side stage) ∧
    markedArcs (Placed.diagram (P := P) (k := k) side stage) + 4 =
      markedArcs (stillWord (P := P) (k := k) side stage) := by
  rw [disk_marks, still_marks, markedArcs_stillWord]
  exact ⟨rfl, rfl⟩

end MarkedArcs

/-! #### 1.3 Distant Exchange, Placed-Disk & Braid-Word Algebraic Dictionary -/

section DiskExchangeWordAlgebra

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The four-strand disk-cut equivalence `diskCuts turn` agrees with `diskBoundary turn`. -/
theorem diskCuts_toEmbedding_eq (turn : Bool) :
    (diskCuts turn).toEmbedding = diskBoundary turn := by
  ext c
  rfl

/-- `MM10Disk.place turn D` equals plugging `D` into `MM10TripleRecut.diskContext turn`. -/
theorem place_eq_diskContext_plug (turn : Bool) (D : Diagram P k (Fin 3)) :
    place (P := P) (k := k) turn D = (diskContext turn).plug D := by
  unfold place diskContext
  rw [diskCuts_toEmbedding_eq]
  rfl

/-- Turning the three-strand disk reverses the four-strand crossing site (`0 ↔ 2`, `1 ↔ 1`). -/
theorem diskSite_turn_rev (isFirst : Bool) :
    diskSite true isFirst = (diskSite false isFirst).rev := by
  cases isFirst <;> rfl

/-- `boxTop false` coincides with `localTop`, and `boxTop true` negates `localTop`. -/
theorem boxTop_cases (c : Fin 3) :
    boxTop false c = localTop c ∧ boxTop true c = !(localTop c) :=
  ⟨rfl, rfl⟩

/-- The two vertical-stack descriptions of `Placed.stack` (`MM10Exchange.placed_stack` and
`MM10Disk.placed_stack_even`) coincide. -/
theorem vertical_stack_pairs_eq_even (D E : Diagram P k (Fin 4)) :
    Vertical.stack (Sum.elim even even ∘ pairs) D E = Vertical.stack even D E :=
  (placed_stack D E).symm.trans (placed_stack_even D E)

/-- Double arc-commutation in `FoamCat.surgery` is the identity. -/
theorem surgery_comm_involutive {C : Type} (X : FoamCat P k C) (a b : X.E) :
    (X.surgery_comm a b).trans (X.surgery_comm b a) = rfl :=
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- `Vertical.tensorIso` preserves identity isomorphisms. -/
theorem tensorIso_refl {C D : Type} (X : Diagram P k C) (Y : Diagram P k D) :
    Vertical.tensorIso (Iso.refl X.complex) (Iso.refl Y.complex) =
      Iso.refl (X.tensor Y).complex := by
  apply Iso.ext
  apply Cx.hom_ext
  funext ⟨i, j⟩ ⟨i', j'⟩
  change FoamCat.tensor.map ((𝟙 X.complex.X) i i') ((𝟙 Y.complex.X) j j') =
    (𝟙 (X.tensor Y).complex.X) (i, j) (i', j')
  by_cases hi : i = i'
  · subst hi
    by_cases hj : j = j'
    · subst hj
      rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self]
      exact FoamCat.tensor.map_id _ _
    · rw [Mat_.id_apply_of_ne Y.complex.X j j' hj, Pairing.map_zero_right,
        Mat_.id_apply_of_ne (X.tensor Y).complex.X (i, j) (i, j')
          (fun h => hj (congrArg Prod.snd h))]
  · rw [Mat_.id_apply_of_ne X.complex.X i i' hi, Pairing.map_zero_left,
      Mat_.id_apply_of_ne (X.tensor Y).complex.X (i, j) (i', j')
        (fun h => hi (congrArg Prod.fst h))]

/-- `stackIso` preserves identity isomorphisms. -/
theorem stackIso_refl {C : Type} (s : C → Bool) (D E : Diagram P k C) :
    stackIso s (Iso.refl D.complex) (Iso.refl E.complex) =
      Iso.refl (Vertical.stack s D E).complex := by
  apply Iso.ext
  change (Cx.map (FoamCat.reindex (Vertical.boundary s))).map
    ((Cx.map (FoamCat.reglue (sumComm C C))).map
      (Vertical.tensorIso (Iso.refl D.complex) (Iso.refl E.complex)).hom) = 𝟙 _
  rw [tensorIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- `stackIso` respects symmetry of isomorphisms. -/
theorem stackIso_symm {C : Type} (s : C → Bool) {D D' E E' : Diagram P k C}
    (e : D.complex ≅ D'.complex) (f : E.complex ≅ E'.complex) :
    (stackIso s e f).symm = stackIso s e.symm f.symm := by
  ext
  rfl

/-- `placeIso` preserves identity isomorphisms. -/
theorem placeIso_refl (turn : Bool) (D : Diagram P k (Fin 3)) :
    placeIso turn (Iso.refl D.complex) = Iso.refl (place turn D).complex := by
  apply Iso.ext
  change (Cx.map (FoamCat.reindex (diskCuts turn).toEmbedding)).map
    (Vertical.tensorIso (Iso.refl D.complex)
      (Iso.refl (Diagram.flat Vertical.strands).complex)).hom = 𝟙 _
  rw [tensorIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id]

/-- `placeIso` respects symmetry of isomorphisms. -/
theorem placeIso_symm (turn : Bool) {D E : Diagram P k (Fin 3)} (e : D.complex ≅ E.complex) :
    (placeIso turn e).symm = placeIso turn e.symm := by
  ext
  rfl

/-- `wordCongr` on `rfl` is the identity isomorphism. -/
theorem wordCongr_rfl (w : List Signed) :
    wordCongr (P := P) (k := k) (rfl : w = w) = Iso.refl (word w).complex :=
  eqToIso_refl _

/-- `wordCongr` respects symmetry of word equalities. -/
theorem wordCongr_symm {v w : List Signed} (h : v = w) :
    (wordCongr (P := P) (k := k) h).symm = wordCongr h.symm := by
  subst h
  rfl

/-- `wordCongr` respects transitivity of word equalities. -/
theorem wordCongr_trans {u v w : List Signed} (h₁ : u = v) (h₂ : v = w) :
    wordCongr (P := P) (k := k) h₁ ≪≫ wordCongr h₂ = wordCongr (h₁.trans h₂) := by
  subst h₁; subst h₂
  exact Iso.trans_refl _

/-- `boxEvent` on `left = true` is `boxStep` and on `left = false` is `(boxStep).symm`. -/
theorem boxEvent_cases (turn : Bool) (i : Fin 4) :
    boxEvent (P := P) (k := k) turn true i = boxStep turn i ∧
      boxEvent (P := P) (k := k) turn false i = (boxStep turn i).symm :=
  ⟨rfl, rfl⟩

/-- The `stillIso` isomorphism directly identifies `(stillWord side stage).complex` with
`(stillDiagram side stage).complex`. -/
def stillWordToDiagramIso (side : Bool) (stage : Fin 5) :
    (stillWord (P := P) (k := k) side stage).complex ≅
      (stillDiagram side stage).complex :=
  stillIso side stage

/-- Transport the word-presentation 4-step path `bands side` to `stillDiagram` endpoints via
`stillIso`. -/
def wordSideOnStills (side : Bool) :
    Cx.HEquiv (stillDiagram (P := P) (k := k) side 0).complex
      (stillDiagram side 4).complex :=
  (Cx.HEquiv.ofIso (stillIso side 0).symm).trans
    ((bands side).trans (Cx.HEquiv.ofIso (stillIso side 4)))

/-- Transport the word-presentation positive MM10 path `positiveSide` to `stillDiagram true`
endpoints. -/
def wordPositiveOnStills :
    Cx.HEquiv (stillDiagram (P := P) (k := k) true 0).complex
      (stillDiagram true 4).complex :=
  (Cx.HEquiv.ofIso (stillIso true 0).symm).trans
    (positiveSide.trans (Cx.HEquiv.ofIso (stillIso true 4)))

/-- Transport the word-presentation negative MM10 path `negativeSide` to `stillDiagram true`
endpoints. -/
def wordNegativeOnStills :
    Cx.HEquiv (stillDiagram (P := P) (k := k) true 0).complex
      (stillDiagram true 4).complex :=
  (Cx.HEquiv.ofIso (stillIso true 0).symm).trans
    (negativeSide.trans (Cx.HEquiv.ofIso (stillIso true 4)))

/-- `wordPositiveOnStills` coincides definitionally with `wordSideOnStills true`. -/
theorem wordPositiveOnStills_eq :
    wordPositiveOnStills (P := P) (k := k) = wordSideOnStills true := rfl

end DiskExchangeWordAlgebra

/-! #### 1.4 Bundled Section 1 Packages -/

/-- Complete combinatorial and geometric invariants for a single tetrahedron band `(side, step)`. -/
structure MM10BandGeometry (side : Bool) (step : Fin 4) : Prop where
  /-- Length invariants of `before`, `after`, `above`, `below`. -/
  lengths : (before side step).length = 6 ∧ (after side step).length = 6 ∧
    (above side step).length = offset step ∧ (below side step).length = 3 - offset step
  /-- Exact active-triple decomposition, physical-pair reversal, and sign reading. -/
  reading :
    let a := ((before side step).drop (offset step)).take 3
    let b := ((after side step).drop (offset step)).take 3
    let readSign (x : Layer) := (x.1, positiveSign x.2)
    let i := omitted side step
    before side step = above side step ++ a ++ below side step ∧
    after side step = above side step ++ b ++ below side step ∧
    (a.map Prod.snd).Perm (tripleLabels i) ∧
    b.map Prod.snd = (a.map Prod.snd).reverse ∧
    a.map readSign = placedWord (turned side step) (startsLeft step) (signs i) ∧
    b.map readSign = placedWord (turned side step) (!(startsLeft step)) (signs i)
  /-- Fixed-time triple-rank membership criterion (`MM10.triple_in_band`). -/
  tripleTrack : ∀ i : Fin 4,
    let s := time side
    heightSlopeTriple 2 1 s i ∈ Set.Ioo
      (gapHeight 2 1 s (physicalStage side step.castSucc))
      (gapHeight 2 1 s (physicalStage side step.succ)) ↔ i = omitted side step

/-- Canonical geometric witness for band `(side, step)` of MM10. -/
theorem mm10BandGeometry (side : Bool) (step : Fin 4) : MM10BandGeometry side step where
  lengths := ⟨before_length side step, after_length side step,
    above_length side step, below_length side step⟩
  reading := band_reading side step
  tripleTrack := triple_in_band side step

/-- Section 1 unifying package bridging `MM10`, `MM10Word`, `MM10Disk`, and `MM10Exchange`. -/
structure MM10CoreWordDiskPackage {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Band-by-band combinatorial and geometric witnesses across all eight R3 bands. -/
  bandGeometry : ∀ (side : Bool) (step : Fin 4), MM10BandGeometry side step
  /-- Sheet omission is bijective on each side and reversed between sides. -/
  omittedSymmetry : (∀ side, Function.Bijective (omitted side)) ∧
    ∀ step, omitted false step = omitted true step.rev
  /-- Disjoint physical pairs at all six exchange sites and common-end matching. -/
  exchangeStructure :
    (DisjointPairs 2 3 ∧ DisjointPairs 0 5 ∧ DisjointPairs 1 4) ∧
    (exchange 0 (still true 0) = still false 0 ∧ exchange 4 (still false 4) = still true 4) ∧
    (∀ (n : ℕ) (w : List Layer), n + 2 ≤ w.length → exchange n (exchange n w) = w)
  /-- Marked-arc defect hierarchy (22 vs 24 vs 28) and syntactic non-equality obstructions. -/
  markedArcHierarchy :
    (∀ (side : Bool) (step : Fin 4) (stage : Fin 5) (left p q r : Bool),
      markedArcs ((exterior (P := P) (k := k) side step).plug
          (if left then leftSigned p q r else rightSigned p q r)) = 22 ∧
      markedArcs (Placed.diagram (P := P) (k := k) side stage) = 24 ∧
      markedArcs (stillWord (P := P) (k := k) side stage) = 28) ∧
    (∀ (side : Bool) (step : Fin 4) (left p q r : Bool) (j : Fin 5),
      (exterior (P := P) (k := k) side step).plug
          (if left then leftSigned p q r else rightSigned p q r) ≠ Placed.diagram side j) ∧
    (∀ (side : Bool) (j : Fin 5) (side' : Bool) (j' : Fin 5),
      stillWord (P := P) (k := k) side j ≠ Placed.diagram side' j')
  /-- Exact coincidence of `MM10Disk.place` with `MM10TripleRecut.diskContext.plug`. -/
  placeEqDiskContext : ∀ (turn : Bool) (D : Diagram P k (Fin 3)),
    place (P := P) (k := k) turn D = (diskContext turn).plug D
  /-- Distant crossing exchange isomorphism on four strands (`MM10Exchange.exchangeIso`). -/
  distantExchange : ∀ (p q : Bool),
    (Placed.stack (Placed.crossing (P := P) (k := k) 0 p) (Placed.crossing 2 q)).complex ≅
      (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex
  /-- Placed-box word identifications (`MM10Word.leftBox` and `MM10Word.rightBox`). -/
  placedBoxes : ∀ (turn p q r : Bool),
    ((word (P := P) (k := k) (placedWord turn true (p, q, r))).complex ≅
        (place turn (leftSigned p q r)).complex) ×
    ((word (P := P) (k := k) (placedWord turn false (p, q, r))).complex ≅
        (place turn (rightSigned p q r)).complex)
  /-- Word-to-still identification (`MM10Word.stillIso`) at all ten measured stills. -/
  stillIdentification : ∀ (side : Bool) (stage : Fin 5),
    (stillWord (P := P) (k := k) side stage).complex ≅ (stillDiagram side stage).complex
  /-- The two four-step word-presentation sides of MM10 (`positiveSide`, `negativeSide`). -/
  wordSides :
    Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex (stillWord true 4).complex ×
    Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex (stillWord true 4).complex

/-- Canonical inhabitant of `MM10CoreWordDiskPackage`. -/
def mm10CoreWordDiskPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : MM10CoreWordDiskPackage P k where
  bandGeometry := mm10BandGeometry
  omittedSymmetry := ⟨omitted_bijective, omitted_reverse⟩
  exchangeStructure :=
    ⟨⟨exchanges.1, exchanges.2.1, exchanges.2.2.1⟩, common_ends, fun _ _ h => exchange_involutive h⟩
  markedArcHierarchy :=
    ⟨fun side step stage left p q r =>
      ⟨disk_marks side step left p q r, still_marks side stage, markedArcs_stillWord side stage⟩,
     disk_ne_still, stillWord_ne_placedDiagram⟩
  placeEqDiskContext := place_eq_diskContext_plug
  distantExchange := exchangeIso
  placedBoxes := fun turn p q r => (leftBox turn p q r, rightBox turn p q r)
  stillIdentification := stillWordToDiagramIso
  wordSides := (positiveSide, negativeSide)

end CoreModelAndWordDisk

/-! ### Section 2: MM10 Matchings & Mixed-Cut Combinatorics Package -/

section MatchingsAndMixedCuts

/-! #### 2.1 Homological Degree Zero & Oriented-Resolution `Matches` Extensions (`MM10Matches`) -/

section OrientedMatchingTheory

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The oriented resolution `wordIndex w` of any four-strand braid word has homological degree 0. -/
theorem wordIndex_deg (w : List Signed) :
    (word (P := P) (k := k) w).complex.deg (wordIndex w) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change (Placed.crossing (P := P) (k := k) x.1 x.2).complex.deg (crossingIndex x.1 x.2) +
      (word w).complex.deg (wordIndex w) = 0
    rw [crossing_degree, ih, add_zero]

/-- The oriented resolution of every measured still word has homological degree 0. -/
theorem stillWord_index_deg (side : Bool) (stage : Fin 5) :
    (stillWord (P := P) (k := k) side stage).complex.deg
      (wordIndex (letters (still side stage))) = 0 :=
  wordIndex_deg (letters (still side stage))

/-- The oriented resolution of `leftSigned p q r` has homological degree 0. -/
theorem leftOriented_deg (p q r : Bool) :
    (leftSigned (P := P) (k := k) p q r).complex.deg (leftOriented p q r) = 0 := by
  rw [leftOriented_eq]
  change ((localCrossing (P := P) (k := k) true p).complex.deg (localIndex true p) +
      (localCrossing false q).complex.deg (localIndex false q)) +
    (localCrossing true r).complex.deg (localIndex true r) = 0
  rw [local_degree, local_degree, local_degree, add_zero, add_zero]

/-- The oriented resolution of `rightSigned p q r` has homological degree 0. -/
theorem rightOriented_deg (p q r : Bool) :
    (rightSigned (P := P) (k := k) p q r).complex.deg (rightOriented p q r) = 0 := by
  rw [rightOriented_eq]
  change ((localCrossing (P := P) (k := k) false r).complex.deg (localIndex false r) +
      (localCrossing true q).complex.deg (localIndex true q)) +
    (localCrossing false p).complex.deg (localIndex false p) = 0
  rw [local_degree, local_degree, local_degree, add_zero, add_zero]

/-- The oriented resolution of `stillDiagram side stage` (from `stillDiagramTest`) has degree 0. -/
theorem stillDiagramTest_deg (side : Bool) (stage : Fin 5) :
    (stillDiagram (P := P) (k := k) side stage).complex.deg
      (stillDiagramTest side stage).index = 0 := by
  change (((((Placed.crossing _ _).complex.deg (crossingIndex _ _) +
    (Placed.crossing _ _).complex.deg (crossingIndex _ _)) +
    (Placed.crossing _ _).complex.deg (crossingIndex _ _)) +
    (Placed.crossing _ _).complex.deg (crossingIndex _ _)) +
    (Placed.crossing _ _).complex.deg (crossingIndex _ _)) +
    (Placed.crossing _ _).complex.deg (crossingIndex _ _) = 0
  simp only [crossing_degree, add_zero]

/-- Equality transport `wordCongr` matches `wordIndex v` to `wordIndex w`. -/
theorem matches_wordCongr {v w : List Signed} (h : v = w) :
    Matches (wordCongr (P := P) (k := k) h) (wordIndex v) (wordIndex w) := by
  subst h
  exact Matches.refl _ _

/-- `wordCongr (before_letters side step)` matches the pre-event word indices. -/
theorem matches_before_letters (side : Bool) (step : Fin 4) :
    Matches (wordCongr (P := P) (k := k) (before_letters side step))
      (wordIndex (letters (before side step)))
      (wordIndex (letters (above side step) ++
        (placedWord (turned side step) (startsLeft step) (signs (omitted side step)) ++
          letters (below side step)))) :=
  matches_wordCongr (before_letters side step)

/-- `wordCongr (after_letters side step)` matches the post-event word indices. -/
theorem matches_after_letters (side : Bool) (step : Fin 4) :
    Matches (wordCongr (P := P) (k := k) (after_letters side step))
      (wordIndex (letters (after side step)))
      (wordIndex (letters (above side step) ++
        (placedWord (turned side step) (!(startsLeft step)) (signs (omitted side step)) ++
          letters (below side step)))) :=
  matches_wordCongr (after_letters side step)

variable [Nontrivial R]

/-- Extending a matched word isomorphism by a single bottom crossing (`wordSnoc`) preserves
`Matches` on the oriented resolutions. -/
theorem matches_wordSnoc {w : List Signed} {D : Diagram P k (Fin 4)}
    {e : (word (P := P) (k := k) w).complex ≅ D.complex} {i : D.complex.X.ι}
    (he : Matches e (wordIndex w) i) (x : Signed) :
    Matches (wordSnoc e x) (wordIndex (w ++ [x])) (i, crossingIndex x.1 x.2) :=
  (matches_wordAppend w [x]).trans <|
    (matches_stackIso even he (matches_wordSingle x)).trans <|
      matches_even_symm D (Placed.crossing x.1 x.2) i (crossingIndex x.1 x.2)

/-- The six-layer left-association isomorphism `sixIso` matches `wordIndex` to the sixfold
nested tuple of oriented crossing indices. -/
theorem matches_sixIso (a : Fin 6 → Fin 3) (b : Fin 6 → Bool) :
    Matches (sixIso (P := P) (k := k) a b)
      (wordIndex ((((([(a 0, b 0)] ++ [(a 1, b 1)]) ++ [(a 2, b 2)]) ++ [(a 3, b 3)]) ++
        [(a 4, b 4)]) ++ [(a 5, b 5)]))
      (((((crossingIndex (a 0) (b 0), crossingIndex (a 1) (b 1)),
        crossingIndex (a 2) (b 2)), crossingIndex (a 3) (b 3)),
        crossingIndex (a 4) (b 4)), crossingIndex (a 5) (b 5)) :=
  matches_wordSnoc (matches_wordSnoc (matches_wordSnoc (matches_wordSnoc
    (matches_wordSnoc (matches_wordSingle (a 0, b 0)) (a 1, b 1))
    (a 2, b 2)) (a 3, b 3)) (a 4, b 4)) (a 5, b 5)

/-- **Word-to-Still Oriented Matching Theorem:** For all ten measured MM10 stills, `stillIso`
matches the word oriented index `wordIndex (letters (still side j))` to the alternating-boundary
test vertex `(stillDiagramTest side j).index`. -/
theorem matches_stillIso (side : Bool) (stage : Fin 5) :
    Matches (stillIso (P := P) (k := k) side stage)
      (wordIndex (letters (still side stage)))
      (stillDiagramTest side stage).index :=
  (matches_wordCongr (still_letters side stage)).trans
    (matches_sixIso (Placed.site side (physicalStage side stage))
      (positiveSign ∘ Placed.label side (physicalStage side stage)))

/-- Inserting a matched subword isomorphism `e : (word a).complex ≅ (word b).complex` into
arbitrary prefix `u` and suffix `v` yields a matched isomorphism on `u ++ (a ++ v)`. -/
def insertIso (u v : List Signed) {a b : List Signed}
    (e : (word (P := P) (k := k) a).complex ≅ (word b).complex) :
    (word (P := P) (k := k) (u ++ (a ++ v))).complex ≅ (word (u ++ (b ++ v))).complex :=
  wordAppend u (a ++ v) ≪≫ stackIso even (Iso.refl _) (wordAppend a v) ≪≫
    stackIso even (Iso.refl _) (stackIso even e (Iso.refl _)) ≪≫
    (stackIso even (Iso.refl _) (wordAppend b v)).symm ≪≫ (wordAppend u (b ++ v)).symm

/-- `insertIso` preserves `Matches` on oriented word resolutions. -/
theorem matches_insertIso (u v : List Signed) {a b : List Signed}
    {e : (word (P := P) (k := k) a).complex ≅ (word b).complex}
    (he : Matches e (wordIndex a) (wordIndex b)) :
    Matches (insertIso u v e) (wordIndex (u ++ (a ++ v))) (wordIndex (u ++ (b ++ v))) :=
  (matches_wordAppend u (a ++ v)).trans <|
    (matches_stackIso even (Matches.refl _ (wordIndex u)) (matches_wordAppend a v)).trans <|
      (matches_stackIso even (Matches.refl _ (wordIndex u))
        (matches_stackIso even he (Matches.refl _ (wordIndex v)))).trans <|
        (matches_stackIso even (Matches.refl _ (wordIndex u)) (matches_wordAppend b v)).symm.trans
          (matches_wordAppend u (b ++ v)).symm

/-- Unified matching theorem for both `leftBox` (`left = true`) and `rightBox` (`left = false`). -/
theorem matches_box_unified (turn left p q r : Bool) :
    match left with
    | true => Matches (leftBox (P := P) (k := k) turn p q r)
        (wordIndex (placedWord turn true (p, q, r))) (leftOriented p q r, ())
    | false => Matches (rightBox (P := P) (k := k) turn p q r)
        (wordIndex (placedWord turn false (p, q, r))) (rightOriented p q r, ()) := by
  cases left
  · exact matches_rightBox turn p q r
  · exact matches_leftBox turn p q r

end OrientedMatchingTheory

/-! #### 2.2 Mixed-Cut Combinatorics & Unified Eight-Band `ProductBlock` Classification -/

/-- Exact three-class sign taxonomy of the eight four-strand MM10 tetrahedron bands. -/
inductive StepSignClass : Type
  /-- The two uniform all-negative `---` bands (omitting physical sheet `1`). -/
  | allNeg
  /-- The two mixed `++-` bands (omitting physical sheet `0`). -/
  | posPosNeg
  /-- The four mixed `+--` bands (omitting physical sheets `2` or `3`). -/
  | posNegNeg
  deriving DecidableEq, Repr

/-- Classify band `(side, step)` into its sign class (`allNeg`, `posPosNeg`, or `posNegNeg`). -/
def stepSignClass (side : Bool) (step : Fin 4) : StepSignClass :=
  if step = uniformStep side then .allNeg
  else if mixedMiddleSign side step then .posPosNeg
  else .posNegNeg

/-- Exact sign-triple correspondence for every `StepSignClass`. -/
theorem stepSignClass_signs (side : Bool) (step : Fin 4) :
    signs (omitted side step) =
      match stepSignClass side step with
      | .allNeg => (false, false, false)
      | .posPosNeg => (true, true, false)
      | .posNegNeg => (true, false, false) := by
  decide +revert

/-- Exact equivalence between `stepSignClass = .allNeg` and the uniform step. -/
theorem stepSignClass_eq_allNeg_iff (side : Bool) (step : Fin 4) :
    stepSignClass side step = .allNeg ↔ step = uniformStep side := by
  decide +revert

/-- Exact equivalence between `stepSignClass = .posPosNeg` and omitting sheet `0`. -/
theorem stepSignClass_eq_posPosNeg_iff (side : Bool) (step : Fin 4) :
    stepSignClass side step = .posPosNeg ↔ omitted side step = 0 := by
  decide +revert

/-- Exact equivalence between `stepSignClass = .posNegNeg` and omitting sheet `2` or `3`. -/
theorem stepSignClass_eq_posNegNeg_iff (side : Bool) (step : Fin 4) :
    stepSignClass side step = .posNegNeg ↔ omitted side step = 2 ∨ omitted side step = 3 := by
  decide +revert

/-- The middle sign of a mixed cut reverses order between the two sides (`step ↦ step.rev`). -/
theorem mixedMiddleSign_rev (step : Fin 4) :
    mixedMiddleSign false step = mixedMiddleSign true step.rev := by
  decide +revert

/-- Exact `StepSignClass` census across all eight tetrahedron bands: 2 uniform `---`,
2 mixed `++-`, and 4 mixed `+--` (with 1 uniform, 1 `++-`, and 2 `+--` on each side). -/
theorem stepSignClass_census :
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .allNeg).card = 2 ∧
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .posPosNeg).card = 2 ∧
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .posNegNeg).card = 4 ∧
    (∀ side : Bool,
      (Finset.univ.filter fun s : Fin 4 => stepSignClass side s = .allNeg).card = 1 ∧
      (Finset.univ.filter fun s : Fin 4 => stepSignClass side s = .posPosNeg).card = 1 ∧
      (Finset.univ.filter fun s : Fin 4 => stepSignClass side s = .posNegNeg).card = 2) := by
  decide

section MixedCutBlocks

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every mixed cut diagram has 22 marked arcs and therefore cannot literally equal a still. -/
theorem markedArcs_mixedCutDiagram (side : Bool) (step : Fin 4) (left : Bool) :
    markedArcs (mixedCutDiagram (P := P) (k := k) side step left) = 22 :=
  disk_marks side step left true (mixedMiddleSign side step) false

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- No mixed cut diagram is syntactically equal to any placed reference still. -/
theorem mixedCutDiagram_ne_still (side : Bool) (step : Fin 4) (left : Bool) (j : Fin 5) :
    mixedCutDiagram (P := P) (k := k) side step left ≠ Placed.diagram side j :=
  disk_ne_still side step left true (mixedMiddleSign side step) false j

/-- Explicit direction dispatch for `mixedCutEvent` at even vs odd steps. -/
theorem mixedCutEvent_parity (side : Bool) :
    (∀ h : (0 : Fin 4) ≠ uniformStep side,
      mixedCutEvent (P := P) (k := k) side 0 h = mixedCutEquiv side 0 h) ∧
    (∀ h : (1 : Fin 4) ≠ uniformStep side,
      mixedCutEvent (P := P) (k := k) side 1 h = (mixedCutEquiv side 1 h).symm) ∧
    (∀ h : (2 : Fin 4) ≠ uniformStep side,
      mixedCutEvent (P := P) (k := k) side 2 h = mixedCutEquiv side 2 h) ∧
    (∀ h : (3 : Fin 4) ≠ uniformStep side,
      mixedCutEvent (P := P) (k := k) side 3 h = (mixedCutEquiv side 3 h).symm) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Contextual Primitive Product-Block Theorem:** For every sheet `i : Fin 4`, any three-strand
diagram context `H`, and any spectator tuple `s`, `H.mapHEquiv (primitive i)` has a `ProductBlock`
at the oriented resolution in both forward and inverse directions. -/
theorem primitive_contextual_productBlock (i : Fin 4) {D : Type}
    (H : DiagramContext P k (Fin 3) D) (s : Spectators H) :
    let t := signs i
    let e := H.mapHEquiv (primitive i)
    let l := vertex (X := leftSigned t.1 t.2.1 t.2.2) H (leftOriented t.1 t.2.1 t.2.2) s
    let r := vertex (X := rightSigned t.1 t.2.1 t.2.2) H (rightOriented t.1 t.2.1 t.2.2) s
    ProductBlock (e.hom.f l r) ∧ ProductBlock (e.inv.f r l) := by
  fin_cases i
  · exact ExoticS4.Movie.R3Placement.mixed_contextual_blocks true true H s
  · exact uniform_blocks false H s
  · exact ExoticS4.Movie.R3Placement.mixed_contextual_blocks true false H s
  · exact ExoticS4.Movie.R3Placement.mixed_contextual_blocks true false H s

/-- **Unified 8-Band Product-Block Theorem (at Reference Cuts):** For every band `(side, step)`
(both the 2 uniform bands and the 6 mixed bands) and every spectator resolution tuple `s`, the
contextual R3 primitive equivalence `(exterior side step).mapHEquiv (primitive (omitted side step))`
has a `ProductBlock` on its all-oriented resolution in both forward and inverse directions. -/
theorem all_bands_primitive_productBlock (side : Bool) (step : Fin 4)
    (s : Spectators (exterior (P := P) (k := k) side step)) :
    let H := exterior (P := P) (k := k) side step
    let i := omitted side step
    let t := signs i
    let e := H.mapHEquiv (primitive i)
    let l := vertex (X := leftSigned t.1 t.2.1 t.2.2) H (leftOriented t.1 t.2.1 t.2.2) s
    let r := vertex (X := rightSigned t.1 t.2.1 t.2.2) H (rightOriented t.1 t.2.1 t.2.2) s
    ProductBlock (e.hom.f l r) ∧ ProductBlock (e.inv.f r l) :=
  primitive_contextual_productBlock (omitted side step) (exterior side step) s

/-- One-hole context realizing `MM10Disk.place turn`. -/
def placeContext (turn : Bool) : DiagramContext P k (Fin 3) (Fin 4) :=
  .close (diskCuts turn).toEmbedding (.left .hole (.flat Vertical.strands))

/-- Abstract transport of `ProductBlock` from `(placeContext turn).mapHEquiv` to `placeHEquiv`. -/
theorem placeHEquiv_productBlock_of_context (turn : Bool) {D E : Diagram P k (Fin 3)}
    (e : Cx.HEquiv D.complex E.complex) (a : D.complex.X.ι) (b : E.complex.X.ι)
    (h : ProductBlock (((placeContext turn).mapHEquiv e).hom.f
        (vertex (X := D) (placeContext turn) a ((), ()))
        (vertex (X := E) (placeContext turn) b ((), ()))) ∧
      ProductBlock (((placeContext turn).mapHEquiv e).inv.f
        (vertex (X := E) (placeContext turn) b ((), ()))
        (vertex (X := D) (placeContext turn) a ((), ())))) :
    ProductBlock ((placeHEquiv (P := P) (k := k) turn e).hom.f (a, ()) (b, ())) ∧
      ProductBlock ((placeHEquiv (P := P) (k := k) turn e).inv.f (b, ()) (a, ())) :=
  h

/-- **Placed-Disk Product-Block Theorem:** For every sheet `i : Fin 4` and either box orientation
`turn : Bool`, `placeHEquiv turn (primitive i)` has a `ProductBlock` at the oriented resolution
`(leftOriented ..., ())` / `(rightOriented ..., ())` in both forward and inverse directions. -/
theorem placeHEquiv_primitive_productBlock (turn : Bool) (i : Fin 4) :
    let t := signs i
    let e := placeHEquiv (P := P) (k := k) turn (primitive (P := P) (k := k) i)
    let l : (place (P := P) (k := k) turn (leftSigned t.1 t.2.1 t.2.2)).complex.X.ι :=
      (leftOriented t.1 t.2.1 t.2.2, ())
    let r : (place (P := P) (k := k) turn (rightSigned t.1 t.2.1 t.2.2)).complex.X.ι :=
      (rightOriented t.1 t.2.1 t.2.2, ())
    ProductBlock (e.hom.f l r) ∧ ProductBlock (e.inv.f r l) :=
  placeHEquiv_productBlock_of_context turn (primitive (P := P) (k := k) i)
    (leftOriented (signs i).1 (signs i).2.1 (signs i).2.2)
    (rightOriented (signs i).1 (signs i).2.1 (signs i).2.2)
    (primitive_contextual_productBlock (P := P) (k := k) i (placeContext turn) ((), ()))

end MixedCutBlocks

/-! #### 2.3 Bundled Section 2 Packages -/

/-- Section 2 oriented-resolution matching catalog (`MM10Matches`). -/
structure MM10MatchingCatalog {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] [Nontrivial R] where
  /-- Every braid word oriented resolution has homological degree 0. -/
  wordDegZero : ∀ w : List Signed, (word (P := P) (k := k) w).complex.deg (wordIndex w) = 0
  /-- Local 121 and 212 oriented resolutions have homological degree 0. -/
  localOrientedDegZero : ∀ p q r : Bool,
    (leftSigned (P := P) (k := k) p q r).complex.deg (leftOriented p q r) = 0 ∧
    (rightSigned (P := P) (k := k) p q r).complex.deg (rightOriented p q r) = 0
  /-- Distant crossing exchanges match oriented resolutions in both stack and word form. -/
  exchangeMatches : ∀ p q : Bool,
    Matches (exchangeIso (P := P) (k := k) p q)
      (crossingIndex 0 p, crossingIndex 2 q) (crossingIndex 2 q, crossingIndex 0 p) ∧
    Matches (exchangeWord (P := P) (k := k) p q)
      (wordIndex [(0, p), (2, q)]) (wordIndex [(2, q), (0, p)])
  /-- Single placed layers and both `leftBox`/`rightBox` identifications match oriented states. -/
  boxMatches :
    (∀ turn a p : Bool, Matches (layer (P := P) (k := k) turn a p)
      (crossingIndex (diskSite turn a) p) (localIndex a p, ())) ∧
    (∀ turn p q r : Bool,
      Matches (leftBox (P := P) (k := k) turn p q r)
        (wordIndex (placedWord turn true (p, q, r))) (leftOriented p q r, ()) ∧
      Matches (rightBox (P := P) (k := k) turn p q r)
        (wordIndex (placedWord turn false (p, q, r))) (rightOriented p q r, ()))
  /-- Concatenation, singleton, triple, and still-word isomorphisms match oriented resolutions. -/
  wordMatches :
    (∀ v w : List Signed, Matches (wordAppend (P := P) (k := k) v w)
      (wordIndex (v ++ w)) (wordIndex v, wordIndex w)) ∧
    (∀ x : Signed, Matches (wordSingle (P := P) (k := k) x)
      (wordIndex [x]) (crossingIndex x.1 x.2)) ∧
    (∀ side stage, Matches (stillIso (P := P) (k := k) side stage)
      (wordIndex (letters (still side stage))) (stillDiagramTest side stage).index)

/-- Canonical inhabitant of `MM10MatchingCatalog`. -/
theorem mm10MatchingCatalog {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] [Nontrivial R] :
    MM10MatchingCatalog P k where
  wordDegZero := wordIndex_deg
  localOrientedDegZero := fun p q r => ⟨leftOriented_deg p q r, rightOriented_deg p q r⟩
  exchangeMatches := fun p q => ⟨matches_exchangeIso p q, matches_exchangeWord p q⟩
  boxMatches := ⟨matches_layer, fun turn p q r =>
    ⟨matches_leftBox turn p q r, matches_rightBox turn p q r⟩⟩
  wordMatches := ⟨matches_wordAppend, matches_wordSingle, matches_stillIso⟩

/-- Section 2 mixed-cut combinatorics and unified product-block catalog (`MM10MixedCuts`). -/
structure MM10MixedCutCatalog {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- The six mixed cut equivalences in physical forward time (`MM10MixedCuts.mixedCutEvent`). -/
  mixedEvents : ∀ (side : Bool) (step : Fin 4) (_h : step ≠ uniformStep side),
    Cx.HEquiv (mixedCutDiagram (P := P) (k := k) side step (startsLeft step)).complex
      (mixedCutDiagram side step (!(startsLeft step))).complex
  /-- Exact 2 + 2 + 4 census of uniform `---`, mixed `++-`, and mixed `+--` bands. -/
  signCensus :
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .allNeg).card = 2 ∧
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .posPosNeg).card = 2 ∧
    (Finset.univ.filter fun p : Bool × Fin 4 => stepSignClass p.1 p.2 = .posNegNeg).card = 4
  /-- Every nonuniform band has reference sign triple `(true, mixedMiddleSign side step, false)`. -/
  mixedSigns : ∀ side step, step ≠ uniformStep side →
    signs (omitted side step) = (true, mixedMiddleSign side step, false)
  /-- Every mixed cut diagram matches the reference sign presentation and has 22 marked arcs. -/
  mixedDiagramRef : ∀ side step (_h : step ≠ uniformStep side) left,
    mixedCutDiagram (P := P) (k := k) side step left =
      (exterior side step).plug
        (let (p, q, r) := signs (omitted side step)
         if left then leftSigned p q r else rightSigned p q r) ∧
    markedArcs (mixedCutDiagram (P := P) (k := k) side step left) = 22
  /-- Product blocks on the six nonuniform cuts (`MM10MixedCuts.mixed_blocks_at_cut`). -/
  mixedBlocks : ∀ side step (h : step ≠ uniformStep side)
      (s : Spectators (exterior (P := P) (k := k) side step)),
    let H := exterior (P := P) (k := k) side step
    let b := mixedMiddleSign side step
    let l := vertex (X := leftSigned true b false) H (leftOriented true b false) s
    let r := vertex (X := rightSigned true b false) H (rightOriented true b false) s
    ProductBlock ((mixedCutEquiv side step h).hom.f l r) ∧
      ProductBlock ((mixedCutEquiv side step h).inv.f r l)
  /-- Unified product blocks across all eight bands (2 uniform + 6 mixed). -/
  allBandBlocks : ∀ side step (s : Spectators (exterior (P := P) (k := k) side step)),
    let H := exterior (P := P) (k := k) side step
    let i := omitted side step
    let t := signs i
    let e := H.mapHEquiv (primitive i)
    let l := vertex (X := leftSigned t.1 t.2.1 t.2.2) H (leftOriented t.1 t.2.1 t.2.2) s
    let r := vertex (X := rightSigned t.1 t.2.1 t.2.2) H (rightOriented t.1 t.2.1 t.2.2) s
    ProductBlock (e.hom.f l r) ∧ ProductBlock (e.inv.f r l)
  /-- Product blocks on all placed three-strand boxes `placeHEquiv turn (primitive i)`. -/
  placedBoxBlocks : ∀ (turn : Bool) (i : Fin 4),
    let t := signs i
    let e := placeHEquiv (P := P) (k := k) turn (primitive i)
    let l : (place (P := P) (k := k) turn (leftSigned t.1 t.2.1 t.2.2)).complex.X.ι :=
      (leftOriented t.1 t.2.1 t.2.2, ())
    let r : (place (P := P) (k := k) turn (rightSigned t.1 t.2.1 t.2.2)).complex.X.ι :=
      (rightOriented t.1 t.2.1 t.2.2, ())
    ProductBlock (e.hom.f l r) ∧ ProductBlock (e.inv.f r l)

/-- Canonical inhabitant of `MM10MixedCutCatalog`. -/
def mm10MixedCutCatalog {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : MM10MixedCutCatalog P k where
  mixedEvents := mixedCutEvent
  signCensus := ⟨stepSignClass_census.1, stepSignClass_census.2.1, stepSignClass_census.2.2.1⟩
  mixedSigns := mixed_reference_signs
  mixedDiagramRef := fun side step h left =>
    ⟨mixedCutDiagram_eq_reference side step h left, markedArcs_mixedCutDiagram side step left⟩
  mixedBlocks := mixed_blocks_at_cut
  allBandBlocks := all_bands_primitive_productBlock
  placedBoxBlocks := placeHEquiv_primitive_productBlock

end MatchingsAndMixedCuts

/-! ### Section 3: MM10 Stack Recut, Triple Recut & Full Recut Equivalence Package -/

section StackTripleAndFullRecut

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 3.1 `signedIso` Algebra, `WebRecut` Transport & Stack Recuts (`MM10StackRecut`) -/

/-- `signedIso` at an even Koszul exponent is the original isomorphism. -/
theorem signedIso_even {A : Type*} [Category A] [Preadditive A] {X Y : A}
    {s : ℤ} (hs : Even s) (e : X ≅ Y) : signedIso s e = e := by
  apply Iso.ext
  change s.negOnePow • e.hom = e.hom
  rw [Int.negOnePow_even _ hs, one_smul]

/-- `signedIso` at an odd Koszul exponent equals `signedIso 1 e`. -/
theorem signedIso_odd {A : Type*} [Category A] [Preadditive A] {X Y : A}
    {s : ℤ} (hs : Odd s) (e : X ≅ Y) : signedIso s e = signedIso 1 e := by
  apply Iso.ext
  change s.negOnePow • e.hom = (1 : ℤ).negOnePow • e.hom
  rw [Int.negOnePow_odd _ hs, Int.negOnePow_one]

/-- `signedIso` is multiplicative under isomorphism composition (additive in the exponent). -/
theorem signedIso_trans {A : Type*} [Category A] [Preadditive A] {X Y Z : A}
    (s t : ℤ) (e : X ≅ Y) (f : Y ≅ Z) :
    signedIso s e ≪≫ signedIso t f = signedIso (s + t) (e ≪≫ f) := by
  apply Iso.ext
  change (s.negOnePow • e.hom) ≫ (t.negOnePow • f.hom) = (s + t).negOnePow • (e.hom ≫ f.hom)
  rw [Units.smul_def, Units.smul_def, Units.smul_def, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]

/-- `signedIso` commutes with isomorphism inversion. -/
theorem signedIso_symm {A : Type*} [Category A] [Preadditive A] {X Y : A}
    (s : ℤ) (e : X ≅ Y) : (signedIso s e).symm = signedIso s e.symm := rfl

/-- `signedIso` on a negated exponent agrees with the original exponent. -/
theorem signedIso_neg_exp {A : Type*} [Category A] [Preadditive A] {X Y : A}
    (s : ℤ) (e : X ≅ Y) : signedIso (-s) e = signedIso s e := by
  apply Iso.ext
  change (-s).negOnePow • e.hom = s.negOnePow • e.hom
  rw [Int.negOnePow_neg]

/-- The local crossing degree vanishes on the oriented resolution `b = p`. -/
theorem crossDeg_self_eq_zero (p : Bool) : crossDeg p p = 0 := by
  cases p <;> rfl

/-- The local crossing degree on the non-oriented bit `b = !p` is `-1` (pos) or `+1` (neg). -/
theorem crossDeg_not_eq (p : Bool) : crossDeg p (!p) = if p then -1 else 1 := by
  cases p <;> rfl

/-- The oriented resolution `(p, q)` of `baseExchangeCx p q` has homological degree 0. -/
theorem baseExchangeCx_oriented_deg (p q : Bool) :
    (baseExchangeCx (P := P) (k := k) p q).deg (p, q) = 0 := by
  change crossDeg p p + crossDeg q q = 0
  rw [crossDeg_self_eq_zero, crossDeg_self_eq_zero, add_zero]

/-- Stacking a fixed upper diagram via `stackLeftContext` preserves `+1` `ThroughTest` entries
for arbitrary chain homotopy equivalences. -/
theorem throughTest_entry_stackLeft_hequiv {L D E : Diagram P k (Fin 4)}
    (uL : ThroughTest L) (uD : ThroughTest D) (uE : ThroughTest E)
    (e : Cx.HEquiv D.complex E.complex)
    (h : uD.entry uE e.hom.f = 1 ∧ uE.entry uD e.inv.f = 1) :
    (uL.stack uD).entry (uL.stack uE) ((stackLeftContext L).mapHEquiv e).hom.f = 1 ∧
      (uL.stack uE).entry (uL.stack uD) ((stackLeftContext L).mapHEquiv e).inv.f = 1 :=
  ⟨(uL.entry_stackLeft uD uE e.hom).trans h.1, (uL.entry_stackLeft uE uD e.inv).trans h.2⟩

/-- Stacking a fixed lower diagram via `stackRightContext` preserves `+1` `ThroughTest` entries
for arbitrary chain homotopy equivalences. -/
theorem throughTest_entry_stackRight_hequiv {D E L : Diagram P k (Fin 4)}
    (uD : ThroughTest D) (uE : ThroughTest E) (uL : ThroughTest L)
    (e : Cx.HEquiv D.complex E.complex)
    (h : uD.entry uE e.hom.f = 1 ∧ uE.entry uD e.inv.f = 1) :
    (uD.stack uL).entry (uE.stack uL) ((stackRightContext L).mapHEquiv e).hom.f = 1 ∧
      (uE.stack uL).entry (uD.stack uL) ((stackRightContext L).mapHEquiv e).inv.f = 1 :=
  ⟨(uD.entry_stackRight uE uL e.hom).trans h.1, (uE.entry_stackRight uD uL e.inv).trans h.2⟩

/-- Reverse-direction `ThroughTest` evaluation for `stackAssoc.iso.symm`. -/
theorem stackAssoc_symm_entry {A B C : Diagram P k (Fin 4)}
    (uA : ThroughTest A) (uB : ThroughTest B) (uC : ThroughTest C) :
    (uA.stack (uB.stack uC)).entry ((uA.stack uB).stack uC)
        (stackAssoc A B C).iso.symm.hom.f = 1 ∧
      ((uA.stack uB).stack uC).entry (uA.stack (uB.stack uC))
        (stackAssoc A B C).iso.symm.inv.f = 1 :=
  ThroughTest.entry_iso_symm _ _ _ (stackAssoc_entry uA uB uC)

/-- Reverse-direction `ThroughTest` evaluation for `(stackExchangeIso p q).symm`. -/
theorem stackExchangeIso_symm_entry (p q : Bool) :
    let u := (crossingTest (P := P) (k := k) 2 q).stack (crossingTest 0 p)
    let v := (crossingTest (P := P) (k := k) 0 p).stack (crossingTest 2 q)
    u.entry v (stackExchangeIso p q).symm.hom.f = 1 ∧
      v.entry u (stackExchangeIso p q).symm.inv.f = 1 :=
  ThroughTest.entry_iso_symm _ _ _ (stackExchangeIso_entry p q)

/-! #### 3.2 Triple-Box Recut Combinatorics, Arc Bijection & Koszul Vanishing (`MM10TripleRecut`) -/

/-- The cube-vertex permutation `tripleVertexPerm turn` is an involution. -/
theorem tripleVertexPerm_involutive (turn : Bool) (u : (Bool × Bool) × Bool) :
    tripleVertexPerm turn (tripleVertexPerm turn u) = u := by
  cases turn <;> rcases u with ⟨⟨a, b⟩, c⟩ <;> rfl

/-- On an upright box (`turn = false`), `tripleKoszul` vanishes identically at every cube vertex. -/
theorem tripleKoszul_false (left p q r : Bool) (u : (Bool × Bool) × Bool) :
    tripleKoszul false left p q r u = 0 := rfl

/-- On either upright or turned boxes, `tripleKoszul` vanishes at the all-oriented resolution. -/
theorem tripleKoszul_oriented (turn left p q r : Bool) :
    let (p0, p1, p2) := primSigns left p q r
    tripleKoszul turn left p q r ((p0, p1), p2) = 0 := by
  cases turn
  · rfl
  · cases left <;>
      simp only [primSigns, tripleKoszul, crossDeg_self_eq_zero, mul_zero, add_zero, ite_self]

/-- Both sides of the triple-box arc bijection `tripleArcEquiv` have cardinality twelve
(`9` box arcs + `1` spectator wire + `2` subdivisions = `3 × 4` layer arcs). -/
theorem card_tripleArcs :
    Fintype.card TripleSrcArcs = 12 ∧ Fintype.card TripleDstArcs = 12 := by
  constructor
  · change Fintype.card (Option (Option (ReidemeisterThree.Arcs ⊕ Unit))) = 12
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit]
    decide
  · decide

/-- Exact dictionary between `MM10TripleRecut.tripleSites`/`tripleSigns` and `MM10.placedWord`. -/
theorem tripleSites_tripleSigns_eq_placedWord (turn left p q r : Bool) :
    let (a, b, c) := tripleSites turn left
    let (x, y, z) := tripleSigns turn left p q r
    [(a, x), (b, y), (c, z)] = placedWord turn left (p, q, r) := by
  cases turn <;> cases left <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The plugged R3 disk has 10 marked arcs while the three-layer stack `tripleLayers` has 12. -/
theorem markedArcs_diskContext_vs_tripleLayers (turn left p q r : Bool) :
    markedArcs ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)) = 10 ∧
      markedArcs (tripleLayers (P := P) (k := k) turn left p q r) = 12 := by
  constructor
  · rw [← place_eq_diskContext_plug]
    cases left
    · exact markedArcs_place_primitive turn false p q r
    · exact markedArcs_place_primitive turn true p q r
  · cases turn <;> cases left <;>
      simp only [tripleLayers, markedArcs_placedStack, markedArcs_crossing]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Syntactic obstruction at the single-box level: the plugged disk (10 marks) never equals
`tripleLayers` (12 marks), necessitating the 2-arc spectator subdivision of `tripleIso`. -/
theorem diskContext_plug_ne_tripleLayers (turn left p q r : Bool) :
    (diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r) ≠
      tripleLayers turn left p q r := fun h =>
  (by decide : (10 : ℕ) ≠ 12)
    ((markedArcs_diskContext_vs_tripleLayers turn left p q r).1.symm.trans
      ((congrArg markedArcs h).trans (markedArcs_diskContext_vs_tripleLayers turn left p q r).2))

/-- Explicit chain isomorphism from the three-letter word `word (placedWord turn left (p, q, r))`
to the left-associated three-layer stack `tripleLayers turn left p q r`. -/
def tripleWordToLayersIso (turn left p q r : Bool) :
    (word (P := P) (k := k) (placedWord turn left (p, q, r))).complex ≅
      (tripleLayers turn left p q r).complex :=
  match turn, left with
  | false, true => wordTriple (0, p) (1, q) (0, r)
  | false, false => wordTriple (1, r) (0, q) (1, p)
  | true, true => wordTriple (2, r) (1, q) (2, p)
  | true, false => wordTriple (1, p) (2, q) (1, r)

/-- Direct chain isomorphism from the three-letter word `word (placedWord turn left (p, q, r))`
to the plugged disk `(diskContext turn).plug (triplePrimitive left p q r)` routed through
`MM10TripleRecut.tripleIso`. -/
def tripleWordToDiskIso (turn left p q r : Bool) :
    (word (P := P) (k := k) (placedWord turn left (p, q, r))).complex ≅
      ((diskContext turn).plug (triplePrimitive left p q r)).complex :=
  tripleWordToLayersIso turn left p q r ≪≫ (tripleIso turn left p q r).symm

/-- Unified vertex characterization of `diskThroughTest` for `left = true` and `left = false`. -/
theorem diskThroughTest_index_unified (turn left p q r : Bool) :
    (diskThroughTest (P := P) (k := k) turn left p q r).index =
      match left with
      | true => (leftOriented p q r, ())
      | false => (rightOriented p q r, ()) := by
  cases left
  · exact diskThroughTest_index_false turn p q r
  · exact diskThroughTest_index_true turn p q r

/-! #### 3.3 Full 8-Step Recut Equivalences & Assembled 4-Step Tetrahedron Paths (`MM10Recut`) -/

/-- `ThroughTest` evaluation is multiplicative across composition of `Cx.HEquiv`s. -/
theorem throughTest_entry_hequiv_trans {D E F : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (w : ThroughTest F)
    (e₁ : Cx.HEquiv D.complex E.complex) (e₂ : Cx.HEquiv E.complex F.complex)
    (h₁ : u.entry v e₁.hom.f = 1 ∧ v.entry u e₁.inv.f = 1)
    (h₂ : v.entry w e₂.hom.f = 1 ∧ w.entry v e₂.inv.f = 1) :
    u.entry w (e₁.trans e₂).hom.f = 1 ∧ w.entry u (e₁.trans e₂).inv.f = 1 :=
  ⟨by change u.entry w (e₁.hom.f ≫ e₂.hom.f) = 1; rw [u.entry_comp v w, h₁.1, h₂.1, mul_one],
   by change w.entry u (e₂.inv.f ≫ e₁.inv.f) = 1; rw [w.entry_comp v u, h₂.2, h₁.2, mul_one]⟩

/-- `ThroughTest` evaluation swaps forward and inverse under `Cx.HEquiv.symm`. -/
theorem throughTest_entry_hequiv_symm {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (e : Cx.HEquiv D.complex E.complex)
    (h : u.entry v e.hom.f = 1 ∧ v.entry u e.inv.f = 1) :
    v.entry u e.symm.hom.f = 1 ∧ u.entry v e.symm.inv.f = 1 :=
  ⟨h.2, h.1⟩

/-- `ThroughTest` evaluation on `Cx.HEquiv.ofIso` agrees with the underlying isomorphism. -/
theorem throughTest_entry_hequiv_ofIso {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (Φ : D.complex ≅ E.complex)
    (h : u.entry v Φ.hom.f = 1 ∧ v.entry u Φ.inv.f = 1) :
    u.entry v (Cx.HEquiv.ofIso Φ).hom.f = 1 ∧ v.entry u (Cx.HEquiv.ofIso Φ).inv.f = 1 :=
  h

/-- `ThroughTest` evaluation on `Cx.HEquiv.refl` is `+1` in both directions. -/
theorem throughTest_entry_hequiv_refl {D : Diagram P k (Fin 4)} (u : ThroughTest D) :
    u.entry u (Cx.HEquiv.refl D.complex).hom.f = 1 ∧
      u.entry u (Cx.HEquiv.refl D.complex).inv.f = 1 :=
  ⟨u.entry_id, u.entry_id⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every step cut `stepCut side step left` has 22 marked arcs while `groupedDiagram` has 24. -/
theorem markedArcs_stepCut_vs_grouped (side : Bool) (step : Fin 4) (left : Bool) :
    markedArcs (stepCut (P := P) (k := k) side step left) = 22 ∧
      markedArcs (groupedDiagram (P := P) (k := k) side step left) = 24 := by
  constructor
  · cases left
    · exact disk_marks side step false _ _ _
    · exact disk_marks side step true _ _ _
  · cases side <;> fin_cases step <;> cases left <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- No step cut `stepCut` is syntactically equal to `groupedDiagram` or `stillDiagram`. -/
theorem stepCut_ne_grouped_and_still (side : Bool) (step : Fin 4) (left : Bool) (stage : Fin 5) :
    stepCut (P := P) (k := k) side step left ≠ groupedDiagram side step left ∧
      stepCut (P := P) (k := k) side step left ≠ stillDiagram side stage :=
  ⟨fun h => (by decide : (22 : ℕ) ≠ 24)
      ((markedArcs_stepCut_vs_grouped side step left).1.symm.trans
        ((congrArg markedArcs h).trans (markedArcs_stepCut_vs_grouped side step left).2)),
   fun h => (by decide : (22 : ℕ) ≠ 24)
      ((markedArcs_stepCut_vs_grouped side step left).1.symm.trans
        ((congrArg markedArcs h).trans (still_marks side (physicalStage side stage))))⟩

/-- One assembled recut-presentation R3 step between consecutive measured stills, sandwiching
`stepEquiv side step` between `preRecutIso side step` and `postRecutIso side step`. -/
def recutStep (side : Bool) (step : Fin 4) :
    Cx.HEquiv (stillDiagram (P := P) (k := k) side step.castSucc).complex
      (stillDiagram side step.succ).complex :=
  (Cx.HEquiv.ofIso (preRecutIso side step)).trans
    ((stepEquiv side step).trans (Cx.HEquiv.ofIso (postRecutIso side step)))

/-- Every assembled recut step evaluates to `+1` on `stillDiagramTest` in both time directions. -/
theorem recutStep_entry (side : Bool) (step : Fin 4) :
    let u := stillDiagramTest (P := P) (k := k) side step.castSucc
    let v := stillDiagramTest (P := P) (k := k) side step.succ
    u.entry v (recutStep side step).hom.f = 1 ∧ v.entry u (recutStep side step).inv.f = 1 :=
  throughTest_entry_hequiv_trans _ _ _ _ _
    (throughTest_entry_hequiv_ofIso _ _ _ (preRecutIso_entry side step))
    (throughTest_entry_hequiv_trans _ _ _ _ _
      (stepEquiv_entry side step)
      (throughTest_entry_hequiv_ofIso _ _ _ (postRecutIso_entry side step)))

/-- Full 4-step recut-presentation MM10 path on side `side : Bool` in physical forward order. -/
def recutSidePath (side : Bool) :
    Cx.HEquiv (stillDiagram (P := P) (k := k) side 0).complex
      (stillDiagram side 4).complex :=
  ((recutStep side 0).trans (recutStep side 1)).trans
    ((recutStep side 2).trans (recutStep side 3))

/-- Both full 4-step recut paths evaluate to `+1` on `stillDiagramTest` in both directions. -/
theorem recutSidePath_entry (side : Bool) :
    let u := stillDiagramTest (P := P) (k := k) side 0
    let v := stillDiagramTest (P := P) (k := k) side 4
    u.entry v (recutSidePath side).hom.f = 1 ∧ v.entry u (recutSidePath side).inv.f = 1 :=
  throughTest_entry_hequiv_trans _ _ _ _ _
    (throughTest_entry_hequiv_trans _ _ _ _ _
      (recutStep_entry side 0) (recutStep_entry side 1))
    (throughTest_entry_hequiv_trans _ _ _ _ _
      (recutStep_entry side 2) (recutStep_entry side 3))

/-- The positive-side recut-presentation MM10 path between `stillDiagram true 0` and
`stillDiagram true 4`. -/
def recutPositivePath :
    Cx.HEquiv (stillDiagram (P := P) (k := k) true 0).complex
      (stillDiagram true 4).complex :=
  recutSidePath true

/-- The negative-side recut-presentation MM10 path transported to the common `stillDiagram true`
endpoints via `initialEndIso.symm` and `terminalEndIso`. -/
def recutNegativePath :
    Cx.HEquiv (stillDiagram (P := P) (k := k) true 0).complex
      (stillDiagram true 4).complex :=
  (Cx.HEquiv.ofIso initialEndIso.symm).trans
    ((recutSidePath false).trans (Cx.HEquiv.ofIso terminalEndIso))

/-- Exact bidirectional `+1` `ThroughTest` evaluation for `recutPositivePath`. -/
theorem recutPositivePath_entry :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (recutPositivePath (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (recutPositivePath (P := P) (k := k)).inv.f = 1 :=
  recutSidePath_entry true

/-- Exact bidirectional `+1` `ThroughTest` evaluation for `recutNegativePath`. -/
theorem recutNegativePath_entry :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (recutNegativePath (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (recutNegativePath (P := P) (k := k)).inv.f = 1 :=
  throughTest_entry_hequiv_trans _ _ _ _ _
    (throughTest_entry_hequiv_ofIso _ _ _
      (ThroughTest.entry_iso_symm _ _ _ initialEndIso_entry))
    (throughTest_entry_hequiv_trans _ _ _ _ _
      (recutSidePath_entry false)
      (throughTest_entry_hequiv_ofIso _ _ _ terminalEndIso_entry))

/-- Alternating-line phase agreement (`+1` in both time directions) between `recutPositivePath`
and `recutNegativePath`. -/
theorem recut_paths_phase_agreement :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (recutPositivePath (P := P) (k := k)).hom.f =
        u.entry v (recutNegativePath (P := P) (k := k)).hom.f ∧
      u.entry v (recutPositivePath (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (recutPositivePath (P := P) (k := k)).inv.f =
        v.entry u (recutNegativePath (P := P) (k := k)).inv.f ∧
      v.entry u (recutPositivePath (P := P) (k := k)).inv.f = 1 := by
  have hP := recutPositivePath_entry (P := P) (k := k)
  have hN := recutNegativePath_entry (P := P) (k := k)
  exact ⟨hP.1.trans hN.1.symm, hP.1, hP.2.trans hN.2.symm, hP.2⟩

/-! #### 3.4 Bundled Section 3 Packages -/

/-- Section 3 building-block package unifying `MM10StackRecut` and `MM10TripleRecut`. -/
structure MM10StackTripleRecutPackage {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Associativity `CubeRecut` for `Placed.stack` with bidirectional `+1` `ThroughTest` entry. -/
  assocRecut : ∀ (A B C : Diagram P k (Fin 4)),
    CubeRecut (Placed.stack (Placed.stack A B) C).complex
      (Placed.stack A (Placed.stack B C)).complex
  /-- Bidirectional `+1` `ThroughTest` evaluation for `stackAssoc`. -/
  assocEntry : ∀ {A B C : Diagram P k (Fin 4)}
      (uA : ThroughTest A) (uB : ThroughTest B) (uC : ThroughTest C),
    ((uA.stack uB).stack uC).entry (uA.stack (uB.stack uC)) (stackAssoc A B C).iso.hom.f = 1 ∧
      (uA.stack (uB.stack uC)).entry ((uA.stack uB).stack uC) (stackAssoc A B C).iso.inv.f = 1
  /-- Explicit disjoint crossing exchange chain isomorphism (`stackExchangeIso`). -/
  exchangeRecutIso : ∀ (p q : Bool),
    (Placed.stack (Placed.crossing (P := P) (k := k) 0 p) (Placed.crossing 2 q)).complex ≅
      (Placed.stack (Placed.crossing 2 q) (Placed.crossing 0 p)).complex
  /-- Bidirectional `+1` `ThroughTest` evaluation for `stackExchangeIso`. -/
  exchangeEntry : ∀ (p q : Bool),
    let u := (crossingTest (P := P) (k := k) 0 p).stack (crossingTest 2 q)
    let v := (crossingTest (P := P) (k := k) 2 q).stack (crossingTest 0 p)
    u.entry v (stackExchangeIso p q).hom.f = 1 ∧ v.entry u (stackExchangeIso p q).inv.f = 1
  /-- Triple-box 10-to-12-arc recut chain isomorphism (`tripleIso`). -/
  tripleBoxIso : ∀ (turn left p q r : Bool),
    ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex ≅
      (tripleLayers turn left p q r).complex
  /-- Bidirectional `+1` `ThroughTest` evaluation for `tripleIso`. -/
  tripleBoxEntry : ∀ (turn left p q r : Bool),
    let u := diskThroughTest (P := P) (k := k) turn left p q r
    let v := tripleLayersTest (P := P) (k := k) turn left p q r
    u.entry v (tripleIso turn left p q r).hom.f = 1 ∧
      v.entry u (tripleIso turn left p q r).inv.f = 1
  /-- Triple-box combinatorial invariants: 12-arc cardinality, `tripleKoszul` vanishing on the
  oriented vertex, `tripleSites`/`tripleSigns` = `placedWord`, and `10 ≠ 12` arc obstruction. -/
  tripleInvariants :
    (Fintype.card TripleSrcArcs = 12 ∧ Fintype.card TripleDstArcs = 12) ∧
    (∀ turn left p q r,
      let (p0, p1, p2) := primSigns left p q r
      tripleKoszul turn left p q r ((p0, p1), p2) = 0) ∧
    (∀ turn left p q r,
      let (a, b, c) := tripleSites turn left
      let (x, y, z) := tripleSigns turn left p q r
      [(a, x), (b, y), (c, z)] = placedWord turn left (p, q, r)) ∧
    (∀ turn left p q r,
      (diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r) ≠
        tripleLayers turn left p q r)

/-- Canonical inhabitant of `MM10StackTripleRecutPackage`. -/
def mm10StackTripleRecutPackage : MM10StackTripleRecutPackage P k where
  assocRecut := stackAssoc
  assocEntry := fun uA uB uC => stackAssoc_entry uA uB uC
  exchangeRecutIso := stackExchangeIso
  exchangeEntry := stackExchangeIso_entry
  tripleBoxIso := tripleIso
  tripleBoxEntry := tripleIso_entry
  tripleInvariants :=
    ⟨card_tripleArcs, tripleKoszul_oriented, tripleSites_tripleSigns_eq_placedWord,
     diskContext_plug_ne_tripleLayers⟩

/-- `ThroughTest` evaluation on `(ofIso Φ).trans (e.trans (ofIso Ψ))` without unfolding `e`. -/
theorem throughTest_entry_conj_iso {D D' E' E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (u' : ThroughTest D') (v' : ThroughTest E') (v : ThroughTest E)
    (Φ : D.complex ≅ D'.complex) (e : Cx.HEquiv D'.complex E'.complex)
    (Ψ : E'.complex ≅ E.complex)
    (hΦ : u.entry u' Φ.hom.f = 1 ∧ u'.entry u Φ.inv.f = 1)
    (he : u'.entry v' e.hom.f = 1 ∧ v'.entry u' e.inv.f = 1)
    (hΨ : v'.entry v Ψ.hom.f = 1 ∧ v.entry v' Ψ.inv.f = 1) :
    let c := (Cx.HEquiv.ofIso Φ).trans (e.trans (Cx.HEquiv.ofIso Ψ))
    u.entry v c.hom.f = 1 ∧ v.entry u c.inv.f = 1 :=
  throughTest_entry_hequiv_trans u u' v (Cx.HEquiv.ofIso Φ) (e.trans (Cx.HEquiv.ofIso Ψ))
    (throughTest_entry_hequiv_ofIso u u' Φ hΦ)
    (throughTest_entry_hequiv_trans u' v' v e (Cx.HEquiv.ofIso Ψ) he
      (throughTest_entry_hequiv_ofIso v' v Ψ hΨ))

/-- Four-step `ThroughTest` composition for chained `Cx.HEquiv`s without unfolding diagrams. -/
theorem throughTest_entry_hequiv_trans4 {D₀ D₁ D₂ D₃ D₄ : Diagram P k (Fin 4)}
    (u₀ : ThroughTest D₀) (u₁ : ThroughTest D₁) (u₂ : ThroughTest D₂)
    (u₃ : ThroughTest D₃) (u₄ : ThroughTest D₄)
    (e₀ : Cx.HEquiv D₀.complex D₁.complex) (e₁ : Cx.HEquiv D₁.complex D₂.complex)
    (e₂ : Cx.HEquiv D₂.complex D₃.complex) (e₃ : Cx.HEquiv D₃.complex D₄.complex)
    (h₀ : u₀.entry u₁ e₀.hom.f = 1 ∧ u₁.entry u₀ e₀.inv.f = 1)
    (h₁ : u₁.entry u₂ e₁.hom.f = 1 ∧ u₂.entry u₁ e₁.inv.f = 1)
    (h₂ : u₂.entry u₃ e₂.hom.f = 1 ∧ u₃.entry u₂ e₂.inv.f = 1)
    (h₃ : u₃.entry u₄ e₃.hom.f = 1 ∧ u₄.entry u₃ e₃.inv.f = 1) :
    let c := e₀.trans (e₁.trans (e₂.trans e₃))
    u₀.entry u₄ c.hom.f = 1 ∧ u₄.entry u₀ c.inv.f = 1 :=
  throughTest_entry_hequiv_trans u₀ u₁ u₄ e₀ (e₁.trans (e₂.trans e₃)) h₀
    (throughTest_entry_hequiv_trans u₁ u₂ u₄ e₁ (e₂.trans e₃) h₁
      (throughTest_entry_hequiv_trans u₂ u₃ u₄ e₂ e₃ h₂ h₃))

end StackTripleAndFullRecut

/-- Bidirectional `+1` `ThroughTest` proposition for assembled recut step `(side, step)`. -/
def RecutStepEntryProp {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] (side : Bool) (step : Fin 4) : Prop :=
  let u := stillDiagramTest (P := P) (k := k) side step.castSucc
  let v := stillDiagramTest (P := P) (k := k) side step.succ
  u.entry v (recutStep (P := P) (k := k) side step).hom.f = 1 ∧
    v.entry u (recutStep (P := P) (k := k) side step).inv.f = 1

/-- Phase-agreement proposition for the assembled positive and negative recut paths. -/
def RecutPathsPhaseAgreement {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : Prop :=
  let u := stillDiagramTest (P := P) (k := k) true 0
  let v := stillDiagramTest (P := P) (k := k) true 4
  u.entry v (recutPositivePath (P := P) (k := k)).hom.f =
      u.entry v (recutNegativePath (P := P) (k := k)).hom.f ∧
    u.entry v (recutPositivePath (P := P) (k := k)).hom.f = 1 ∧
    v.entry u (recutPositivePath (P := P) (k := k)).inv.f =
      v.entry u (recutNegativePath (P := P) (k := k)).inv.f ∧
    v.entry u (recutPositivePath (P := P) (k := k)).inv.f = 1

/-- Section 3 full recut equivalence package unifying all eight `MM10Recut` step equivalences,
endpoint identifications, and assembled 4-step tetrahedron paths. -/
structure MM10FullRecutPathPackage {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Incoming recut isomorphism from `stillDiagram side step.castSucc` to `stepCut`. -/
  preRecut : ∀ (side : Bool) (step : Fin 4) {D : Diagram P k (Fin 4)},
    D = stillDiagram (P := P) (k := k) side step.castSucc →
    (D.complex ≅ (stepCut (P := P) (k := k) side step (startsLeft step)).complex)
  /-- Local signed R3 step equivalence across the active three-strand disk. -/
  localEquiv : ∀ (side : Bool) (step : Fin 4),
    Cx.HEquiv (stepCut (P := P) (k := k) side step (startsLeft step)).complex
      (stepCut (P := P) (k := k) side step (!(startsLeft step))).complex
  /-- Outgoing recut isomorphism from `stepCut` to `stillDiagram side step.succ`. -/
  postRecut : ∀ (side : Bool) (step : Fin 4) {E : Diagram P k (Fin 4)},
    E = stillDiagram (P := P) (k := k) side step.succ →
    ((stepCut (P := P) (k := k) side step (!(startsLeft step))).complex ≅ E.complex)
  /-- Bidirectional `+1` `ThroughTest` certificates on all 8 assembled recut steps. -/
  stepEntries : ∀ (side : Bool) (step : Fin 4), RecutStepEntryProp P k side step
  /-- Common initial and terminal endpoint identifications between `side = false` and `true`. -/
  endpointIsos : ∀ {D₀ E₀ D₄ E₄ : Diagram P k (Fin 4)},
    D₀ = stillDiagram (P := P) (k := k) false 0 →
    E₀ = stillDiagram (P := P) (k := k) true 0 →
    D₄ = stillDiagram (P := P) (k := k) false 4 →
    E₄ = stillDiagram (P := P) (k := k) true 4 →
    (D₀.complex ≅ E₀.complex) × (D₄.complex ≅ E₄.complex)
  /-- Assembled 4-step positive and negative recut paths on common `stillDiagram true` endpoints. -/
  assembledPaths : ∀ {D E : Diagram P k (Fin 4)},
    D = stillDiagram (P := P) (k := k) true 0 →
    E = stillDiagram (P := P) (k := k) true 4 →
    Cx.HEquiv D.complex E.complex × Cx.HEquiv D.complex E.complex
  /-- Bidirectional `+1` `ThroughTest` certificates on the assembled positive and negative paths. -/
  phaseAgreement : RecutPathsPhaseAgreement P k

/-- Canonical inhabitant of `MM10FullRecutPathPackage`. -/
def mm10FullRecutPathPackage {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    [CommRing k] [Algebra k R] [Invertible (2 : R)] : MM10FullRecutPathPackage P k where
  preRecut := fun side step {_} h => by subst h; exact preRecutIso side step
  localEquiv := stepEquiv
  postRecut := fun side step {_} h => by subst h; exact postRecutIso side step
  stepEntries := recutStep_entry
  endpointIsos := fun {_ _ _ _} hD₀ hE₀ hD₄ hE₄ => by
    subst hD₀; subst hE₀; subst hD₄; subst hE₄
    exact (initialEndIso, terminalEndIso)
  assembledPaths := fun {_ _} hD hE => by
    subst hD; subst hE
    exact (recutPositivePath, recutNegativePath)
  phaseAgreement := recut_paths_phase_agreement

/-! ### Section 4: MM10 Through-Strand Pigment Tests & Hom Unit Rigidity Package -/

section ThroughTestAndUnitRigidity

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 4.1 `ThroughTest` Uniqueness, Linear/Scalar Calculus & `Matches` Evaluation -/

/-- Any two `ThroughTest` witnesses on the same diagram select the exact same cube vertex. -/
theorem throughTest_index_unique {D : Diagram P k (Fin 4)} (u u' : ThroughTest D) :
    u.index = u'.index :=
  (u'.only u.index (u.color u.index) u.realized.1 u.realized.2).1

/-- `ThroughTest.entry` is completely independent of the choice of `ThroughTest` witnesses. -/
theorem throughTest_entry_congr {D E : Diagram P k (Fin 4)}
    (u u' : ThroughTest D) (v v' : ThroughTest E) (f : D.complex.X ⟶ E.complex.X) :
    u.entry v f = u'.entry v' f := by
  obtain ⟨i, c, o, r⟩ := u
  obtain ⟨i', c', o', r'⟩ := u'
  obtain ⟨j, d, p, q⟩ := v
  obtain ⟨j', d', p', q'⟩ := v'
  obtain ⟨rfl, h, -⟩ := o' i _ r.1 r.2
  obtain ⟨rfl, h', -⟩ := p' j _ q.1 q.2
  change (f _ _).val (c _) (d _) = (f _ _).val (c' _) (d' _)
  rw [h, h']

/-- Boundary support selection: any nonzero entry from `(u.index, u.color u.index)` must land
at `(v.index, v.color v.index)`. -/
theorem throughTest_supported_at {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    (j : E.complex.X.ι) (τ : (E.complex.X.X j).E → Bool)
    (h : (f u.index j).val (u.color u.index) τ ≠ 0) :
    j = v.index ∧ τ = v.color j := by
  obtain ⟨_, ha, hout, hin⟩ := (f u.index j).property.supported _ _ h
  have htop : cutColors true (E.complex.X.X j).web τ = alternating := by
    rw [← u.realized.2]
    funext c
    unfold cutColors
    split <;> first | exact (congrFun hout c).symm | exact (congrFun hin c).symm
  exact ⟨(v.only _ _ ha htop).1, (v.only _ _ ha htop).2.1⟩

/-- The zero morphism evaluates to `0` on `ThroughTest`. -/
theorem throughTest_entry_zero {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) :
    u.entry v (0 : D.complex.X ⟶ E.complex.X) = 0 := rfl

/-- `ThroughTest.entry` is additive in the chain map. -/
theorem throughTest_entry_add {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f g : D.complex.X ⟶ E.complex.X) :
    u.entry v (f + g) = u.entry v f + u.entry v g := rfl

/-- `ThroughTest.entry` respects negation. -/
theorem throughTest_entry_neg {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X) :
    u.entry v (-f) = -u.entry v f := rfl

/-- `ThroughTest.entry` is `k`-linear with respect to `Cx.smulMap`. -/
theorem throughTest_entry_smul {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (c : k) (f : D.complex ⟶ E.complex) :
    u.entry v (Cx.smulMap c f).f = algebraMap k R c * u.entry v f.f := by
  change (c • f.f u.index v.index).val (u.color u.index) (v.color v.index) = _
  rw [← Algebra.smul_def]
  rfl

/-- Every chain homotopy equivalence between `ThroughTest`-equipped diagrams has an invertible
`ThroughTest` entry in `R`. -/
theorem throughTest_entry_hequiv_isUnit {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (e : Cx.HEquiv D.complex E.complex) :
    IsUnit (u.entry v e.hom.f) :=
  let h := u.entry_equiv v e
  ⟨⟨u.entry v e.hom.f, v.entry u e.inv.f, h.1, h.2⟩, rfl⟩

/-- If `f` is homotopic to `c • g`, both evaluate to `+1` on `ThroughTest`, and
`algebraMap k R` is injective, then `c = 1` unconditionally (even over a subsingleton ring). -/
theorem throughTest_scalar_eq_one_of_homotopic {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E)
    {f g : D.complex ⟶ E.complex} {c : k}
    (hinj : Function.Injective (algebraMap k R))
    (hc : Cx.Homotopic f (Cx.smulMap c g))
    (hf : u.entry v f.f = 1) (hg : u.entry v g.f = 1) :
    c = 1 := by
  apply hinj
  have h1 := u.entry_homotopic v hc
  rw [hf, throughTest_entry_smul, hg, mul_one] at h1
  rw [map_one]
  exact h1.symm

/-- **Master Phase-to-Homotopy Upgrade:** If two chain maps `f, g` differ by a unit `c : kˣ` up
to homotopy, both evaluate to `+1` on `ThroughTest`, and `algebraMap k R` is injective, then
`c = 1` and `Cx.Homotopic f g`. -/
theorem throughTest_homotopic_of_exists_unit {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E)
    {f g : D.complex ⟶ E.complex}
    (hinj : Function.Injective (algebraMap k R))
    (hex : ∃ c : kˣ, Cx.Homotopic f (Cx.smulMap (c : k) g))
    (hf : u.entry v f.f = 1) (hg : u.entry v g.f = 1) :
    Cx.Homotopic f g := by
  obtain ⟨c, hc⟩ := hex
  have h1 : (c : k) = 1 := throughTest_scalar_eq_one_of_homotopic u v hinj hc hf hg
  rw [h1] at hc
  exact hc.trans (.of_eq (Cx.hom_ext (funext fun i => funext fun j => one_smul k _)))

/-- A chain map whose `(u.index, v.index)` block sends states to states (`MapsStates`) evaluates to
`+1` on `ThroughTest` over any nontrivial ring `R`. -/
theorem throughTest_entry_of_mapsStates [Nontrivial R] {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    (h : FoamCat.MapsStates (f u.index v.index)) :
    u.entry v f = 1 := by
  obtain ⟨τ, hτ⟩ := h _ u.realized.1
  have h₁ := (hτ τ).trans (Web.chi_pos rfl)
  obtain ⟨-, rfl⟩ := throughTest_supported_at u v f _ τ (h₁.trans_ne one_ne_zero)
  exact h₁

/-- Any chain isomorphism satisfying `Matches e u.index v.index` evaluates to `+1` on
`ThroughTest` in both directions over any nontrivial ring `R`. -/
theorem throughTest_entry_of_matches [Nontrivial R] {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (e : D.complex ≅ E.complex)
    (h : Matches e u.index v.index) :
    u.entry v e.hom.f = 1 ∧ v.entry u e.inv.f = 1 :=
  ⟨throughTest_entry_of_mapsStates u v e.hom.f h.1.2,
   throughTest_entry_of_mapsStates v u e.inv.f h.2.2⟩

/-- Any chain map whose `(u.index, v.index)` block is a `ProductBlock` evaluates to `+1`. -/
theorem throughTest_entry_of_productBlock {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X)
    {i : D.complex.X.ι} {j : E.complex.X.ι}
    (hi : u.index = i) (hj : v.index = j) (h : ProductBlock (f i j)) :
    u.entry v f = 1 := by
  subst hi; subst hj
  obtain ⟨e, he⟩ := h
  exact u.entry_cylinder v f e he

/-! #### 4.2 Constructive `ThroughTest` for Arbitrary Four-Strand Braid Words -/

/-- The alternating boundary pigment test on four straight parallel strands `Vertical.strands`. -/
def flatStrandsTest :
    ThroughTest (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))) where
  index := ()
  color _ := alternating
  only := by
    rintro ⟨⟩ σ _ ht
    refine ⟨rfl, ?_, ?_⟩
    · funext c
      have hc := congrFun ht c
      fin_cases c <;> exact hc
    · funext c
      have hc := congrFun ht c
      fin_cases c <;> exact hc
  realized := ⟨fun _ h => (h ⟨_, rfl⟩).elim, by funext c; fin_cases c <;> rfl⟩

/-- Equality between the stacking boundary embeddings `Vertical.boundary even` and
`Placed.stackingBoundary`. -/
theorem vertical_boundary_even_eq :
    Vertical.boundary (even (n := 4)) = Placed.stackingBoundary := by
  ext c
  fin_cases c <;> rfl

/-- Extend `ThroughTest` across `Vertical.stack even` with definitional index `(u.index, v.index)`
and color `Sum.elim (u.color i.1) (v.color i.2)`. -/
def verticalStackTest {D E : Diagram P k (Fin 4)} (u : ThroughTest D) (v : ThroughTest E) :
    ThroughTest (Vertical.stack even D E) where
  index := (u.index, v.index)
  color i := Sum.elim (u.color i.1) (v.color i.2)
  only := by
    rintro ⟨i, j⟩ σ ha ht
    have hweb : ((Vertical.stack even D E).complex.X.X (i, j)).web =
        stackWeb (D.complex.X.X i).web (E.complex.X.X j).web := by
      change (((D.complex.X.X i).web.tensor (E.complex.X.X j).web).reglue
        (sumComm _ _)).reindex (Vertical.boundary even) = _
      rw [vertical_boundary_even_eq]; rfl
    rw [hweb] at ha ht ⊢
    exact (u.stack v).only (i, j) σ ha ht
  realized := by
    have hweb : ((Vertical.stack even D E).complex.X.X (u.index, v.index)).web =
        stackWeb (D.complex.X.X u.index).web (E.complex.X.X v.index).web := by
      change (((D.complex.X.X u.index).web.tensor (E.complex.X.X v.index).web).reglue
        (sumComm _ _)).reindex (Vertical.boundary even) = _
      rw [vertical_boundary_even_eq]; rfl
    rw [hweb]
    exact (u.stack v).realized

/-- Constructive `ThroughTest` for every four-strand braid word `word w`, selecting `wordIndex w`
definitionally. -/
def wordThroughTest : (w : List Signed) → ThroughTest (word (P := P) (k := k) w)
  | [] => flatStrandsTest
  | x :: w => verticalStackTest (crossingTest x.1 x.2) (wordThroughTest w)

/-- The selected cube vertex of `wordThroughTest w` is definitionally `wordIndex w`. -/
theorem wordThroughTest_index (w : List Signed) :
    (wordThroughTest (P := P) (k := k) w).index = wordIndex w := by
  induction w with
  | nil => rfl
  | cons x w ih => exact Prod.ext rfl ih

/-- Constructive `ThroughTest` on every measured still word `stillWord side stage`. -/
def stillWordTest (side : Bool) (stage : Fin 5) :
    ThroughTest (stillWord (P := P) (k := k) side stage) :=
  wordThroughTest (letters (still side stage))

/-- `stillWordTest` selects `wordIndex (letters (still side stage))`. -/
theorem stillWordTest_index (side : Bool) (stage : Fin 5) :
    (stillWordTest (P := P) (k := k) side stage).index = wordIndex (letters (still side stage)) :=
  wordThroughTest_index _

/-- `ThroughTest.entry` is multiplicative across `stackHEquiv` on `Vertical.stack even`. -/
theorem throughTest_entry_stackHEquiv {D D' E E' : Diagram P k (Fin 4)}
    (u : ThroughTest D) (u' : ThroughTest D') (v : ThroughTest E) (v' : ThroughTest E')
    (e : Cx.HEquiv D.complex D'.complex) (f : Cx.HEquiv E.complex E'.complex) :
    (verticalStackTest u v).entry (verticalStackTest u' v') (stackHEquiv e f).hom.f =
        u.entry u' e.hom.f * v.entry v' f.hom.f ∧
      (verticalStackTest u' v').entry (verticalStackTest u v) (stackHEquiv e f).inv.f =
        u'.entry u e.inv.f * v'.entry v f.inv.f := by
  have step : ∀ {A A' B B' : Diagram P k (Fin 4)}
      (uA : ThroughTest A) (uA' : ThroughTest A') (uB : ThroughTest B) (uB' : ThroughTest B')
      (φ : A.complex ⟶ A'.complex) (ψ : B.complex ⟶ B'.complex),
      (verticalStackTest uA uB).entry (verticalStackTest uA' uB')
        (((Cx.map (FoamCat.reindex (Vertical.boundary even))).map
          ((Cx.map (FoamCat.reglue (sumComm (Fin 4) (Fin 4)))).map
            (FoamCat.tensor.tensorMap φ ψ))).f) =
        uA.entry uA' φ.f * uB.entry uB' ψ.f := by
    intro A A' B B' uA uA' uB uB' φ ψ
    have h1 : ((((A.complex.X.X uA.index).web.tensor (B.complex.X.X uB.index).web).reglue
        (sumComm _ _)).reindex (Vertical.boundary even)).Adm
        (Sum.elim (uA.color uA.index) (uB.color uB.index)) := (verticalStackTest uA uB).realized.1
    change (((((A.complex.X.X uA.index).web.tensor (B.complex.X.X uB.index).web).reglue
        (sumComm _ _)).reindex (Vertical.boundary even)).proj ⬝
      Web.tmul (φ.f uA.index uA'.index).val (ψ.f uB.index uB'.index).val)
      (Sum.elim (uA.color uA.index) (uB.color uB.index))
      (Sum.elim (uA'.color uA'.index) (uB'.color uB'.index)) = _
    simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr]
    rw [Web.chi_pos h1, one_mul]
    rfl
  exact ⟨step u u' v v' e.hom f.hom, step u' u v' v e.inv f.inv⟩

/-- `ThroughTest` pulled back to `place turn (triplePrimitive left p q r)` via
`place_eq_diskContext_plug`. -/
def placeThroughTest (turn left p q r : Bool) :
    ThroughTest (place (P := P) (k := k) turn (triplePrimitive left p q r)) :=
  (place_eq_diskContext_plug (P := P) (k := k) turn (triplePrimitive left p q r)).symm ▸
    diskThroughTest (P := P) (k := k) turn left p q r

private theorem throughTest_cast_index {D E : Diagram P k (Fin 4)} (h : D = E)
    (u : ThroughTest D) (i : D.complex.X.ι) (hi : u.index = i) :
    (h ▸ u).index = (congrArg (fun X : Diagram P k (Fin 4) => X.complex.X.ι) h) ▸ i := by
  subst h; exact hi

/-- Selected cube vertex of `placeThroughTest` when `left = true`. -/
theorem placeThroughTest_index_true (turn p q r : Bool) :
    (placeThroughTest (P := P) (k := k) turn true p q r).index = (leftOriented p q r, ()) := by
  have h := throughTest_cast_index
    (place_eq_diskContext_plug (P := P) (k := k) turn (triplePrimitive true p q r)).symm
    (diskThroughTest (P := P) (k := k) turn true p q r)
    (leftOriented p q r, ())
    (diskThroughTest_index_true (P := P) (k := k) turn p q r)
  exact h

/-- Selected cube vertex of `placeThroughTest` when `left = false`. -/
theorem placeThroughTest_index_false (turn p q r : Bool) :
    (placeThroughTest (P := P) (k := k) turn false p q r).index = (rightOriented p q r, ()) := by
  have h := throughTest_cast_index
    (place_eq_diskContext_plug (P := P) (k := k) turn (triplePrimitive false p q r)).symm
    (diskThroughTest (P := P) (k := k) turn false p q r)
    (rightOriented p q r, ())
    (diskThroughTest_index_false (P := P) (k := k) turn p q r)
  exact h

/-- Abstract `ThroughTest` evaluation for `placeHEquiv` from a `ProductBlock` witness. -/
theorem placeHEquiv_entry_of_productBlock (turn : Bool) {D E : Diagram P k (Fin 3)}
    (e : Cx.HEquiv D.complex E.complex)
    (u : ThroughTest (place (P := P) (k := k) turn D))
    (v : ThroughTest (place (P := P) (k := k) turn E))
    (a : D.complex.X.ι) (b : E.complex.X.ι)
    (hu : u.index = (a, ())) (hv : v.index = (b, ()))
    (hb : ProductBlock ((placeHEquiv turn e).hom.f (a, ()) (b, ())) ∧
      ProductBlock ((placeHEquiv turn e).inv.f (b, ()) (a, ()))) :
    u.entry v (placeHEquiv turn e).hom.f = 1 ∧ v.entry u (placeHEquiv turn e).inv.f = 1 :=
  ⟨throughTest_entry_of_productBlock u v (placeHEquiv turn e).hom.f hu hv hb.1,
   throughTest_entry_of_productBlock v u (placeHEquiv turn e).inv.f hv hu hb.2⟩

/-- Every placed-disk primitive equivalence `placeHEquiv turn (primitive i)` evaluates to `+1` on
`placeThroughTest` in both time directions. -/
theorem placeHEquiv_primitive_entry (turn : Bool) (i : Fin 4) :
    let t := signs i
    let u := placeThroughTest (P := P) (k := k) turn true t.1 t.2.1 t.2.2
    let v := placeThroughTest (P := P) (k := k) turn false t.1 t.2.1 t.2.2
    u.entry v (placeHEquiv (P := P) (k := k) turn (primitive (P := P) (k := k) i)).hom.f = 1 ∧
      v.entry u (placeHEquiv (P := P) (k := k) turn (primitive (P := P) (k := k) i)).inv.f = 1 :=
  placeHEquiv_entry_of_productBlock turn (primitive (P := P) (k := k) i)
    (placeThroughTest (P := P) (k := k) turn true (signs i).1 (signs i).2.1 (signs i).2.2)
    (placeThroughTest (P := P) (k := k) turn false (signs i).1 (signs i).2.1 (signs i).2.2)
    (leftOriented (signs i).1 (signs i).2.1 (signs i).2.2)
    (rightOriented (signs i).1 (signs i).2.1 (signs i).2.2)
    (placeThroughTest_index_true turn _ _ _) (placeThroughTest_index_false turn _ _ _)
    (placeHEquiv_primitive_productBlock turn i)

/-! #### 4.3 Bidirectional `+1` `ThroughTest` Evaluations for All Word-Presentation Maps -/

section WordThroughEvaluations

variable [Nontrivial R]

/-- `stillIso side stage` evaluates to `+1` on `stillWordTest` / `stillDiagramTest` in both
directions. -/
theorem stillIso_entry (side : Bool) (stage : Fin 5) :
    let u := stillWordTest (P := P) (k := k) side stage
    let v := stillDiagramTest (P := P) (k := k) side stage
    u.entry v (stillIso side stage).hom.f = 1 ∧ v.entry u (stillIso side stage).inv.f = 1 :=
  throughTest_entry_of_matches _ _ (stillIso side stage)
    (by rw [stillWordTest_index]; exact matches_stillIso side stage)

/-- `wordAppend v w` evaluates to `+1` on `wordThroughTest` in both directions. -/
theorem wordAppend_entry (v w : List Signed) :
    let u := wordThroughTest (P := P) (k := k) (v ++ w)
    let u' := verticalStackTest (wordThroughTest v) (wordThroughTest w)
    u.entry u' (wordAppend v w).hom.f = 1 ∧ u'.entry u (wordAppend v w).inv.f = 1 :=
  throughTest_entry_of_matches (wordThroughTest (P := P) (k := k) (v ++ w))
    (verticalStackTest (wordThroughTest v) (wordThroughTest w)) (wordAppend v w)
    (by
      have hm := matches_wordAppend (P := P) (k := k) v w
      rw [← wordThroughTest_index (P := P) (k := k) (v ++ w),
        ← wordThroughTest_index (P := P) (k := k) v,
        ← wordThroughTest_index (P := P) (k := k) w] at hm
      exact hm)

omit [Nontrivial R] in
/-- `wordCongr h` evaluates to `+1` on `wordThroughTest` in both directions. -/
theorem wordCongr_entry {v w : List Signed} (h : v = w) :
    let u := wordThroughTest (P := P) (k := k) v
    let u' := wordThroughTest (P := P) (k := k) w
    u.entry u' (wordCongr h).hom.f = 1 ∧ u'.entry u (wordCongr h).inv.f = 1 := by
  subst h
  exact ThroughTest.entry_iso_refl _

/-- `exchangeWord p q` evaluates to `+1` on `wordThroughTest` in both directions. -/
theorem exchangeWord_entry (p q : Bool) :
    let u := wordThroughTest (P := P) (k := k) [(0, p), (2, q)]
    let v := wordThroughTest (P := P) (k := k) [(2, q), (0, p)]
    u.entry v (exchangeWord p q).hom.f = 1 ∧ v.entry u (exchangeWord p q).inv.f = 1 :=
  throughTest_entry_of_matches _ _ (exchangeWord p q)
    (by rw [wordThroughTest_index, wordThroughTest_index]; exact matches_exchangeWord p q)

/-- `leftBox turn p q r` evaluates to `+1` on `wordThroughTest` / `placeThroughTest` in both
directions. -/
theorem leftBox_entry (turn p q r : Bool) :
    let u := wordThroughTest (P := P) (k := k) (placedWord turn true (p, q, r))
    let v := placeThroughTest (P := P) (k := k) turn true p q r
    u.entry v (leftBox turn p q r).hom.f = 1 ∧ v.entry u (leftBox turn p q r).inv.f = 1 :=
  throughTest_entry_of_matches _ _ (leftBox turn p q r)
    (by
      rw [wordThroughTest_index, placeThroughTest_index_true]
      exact matches_leftBox turn p q r)

/-- `rightBox turn p q r` evaluates to `+1` on `wordThroughTest` / `placeThroughTest` in both
directions. -/
theorem rightBox_entry (turn p q r : Bool) :
    let u := wordThroughTest (P := P) (k := k) (placedWord turn false (p, q, r))
    let v := placeThroughTest (P := P) (k := k) turn false p q r
    u.entry v (rightBox turn p q r).hom.f = 1 ∧ v.entry u (rightBox turn p q r).inv.f = 1 :=
  throughTest_entry_of_matches _ _ (rightBox turn p q r)
    (by
      rw [wordThroughTest_index, placeThroughTest_index_false]
      exact matches_rightBox turn p q r)

/-- `boxStep turn i` evaluates to `+1` on `wordThroughTest` in both directions. -/
theorem boxStep_entry (turn : Bool) (i : Fin 4) :
    let u := wordThroughTest (P := P) (k := k) (placedWord turn true (signs i))
    let v := wordThroughTest (P := P) (k := k) (placedWord turn false (signs i))
    u.entry v (boxStep turn i).hom.f = 1 ∧ v.entry u (boxStep turn i).inv.f = 1 :=
  throughTest_entry_hequiv_trans _ _ _ _ _
    (throughTest_entry_hequiv_ofIso _ _ _ (leftBox_entry turn _ _ _))
    (throughTest_entry_hequiv_trans _ _ _ _ _
      (placeHEquiv_primitive_entry turn i)
      (throughTest_entry_hequiv_ofIso _ _ _
        (ThroughTest.entry_iso_symm _ _ _ (rightBox_entry turn _ _ _))))

/-- `boxEvent turn left i` evaluates to `+1` on `wordThroughTest` in both directions. -/
theorem boxEvent_entry (turn left : Bool) (i : Fin 4) :
    let u := wordThroughTest (P := P) (k := k) (placedWord turn left (signs i))
    let v := wordThroughTest (P := P) (k := k) (placedWord turn (!left) (signs i))
    u.entry v (boxEvent turn left i).hom.f = 1 ∧ v.entry u (boxEvent turn left i).inv.f = 1 := by
  cases left
  · exact throughTest_entry_hequiv_symm _ _ _ (boxStep_entry turn i)
  · exact boxStep_entry turn i

/-- `insertHEquiv u v e` preserves bidirectional `+1` `wordThroughTest` evaluation. -/
theorem insertHEquiv_entry (u v : List Signed) {a b : List Signed}
    (e : Cx.HEquiv (word (P := P) (k := k) a).complex (word b).complex)
    (he : (wordThroughTest a).entry (wordThroughTest b) e.hom.f = 1 ∧
      (wordThroughTest b).entry (wordThroughTest a) e.inv.f = 1) :
    let wa := wordThroughTest (P := P) (k := k) (u ++ (a ++ v))
    let wb := wordThroughTest (P := P) (k := k) (u ++ (b ++ v))
    wa.entry wb (insertHEquiv u v e).hom.f = 1 ∧ wb.entry wa (insertHEquiv u v e).inv.f = 1 := by
  let wu := wordThroughTest (P := P) (k := k) u
  let wv := wordThroughTest (P := P) (k := k) v
  let stackTest (c : List Signed) := verticalStackTest wu (verticalStackTest (wordThroughTest c) wv)
  have hStack : ∀ (c : List Signed),
      (wordThroughTest (P := P) (k := k) (u ++ (c ++ v))).entry (stackTest c)
        (wordAppend u (c ++ v) ≪≫ stackIso even (Iso.refl _) (wordAppend c v)).hom.f = 1 ∧
      (stackTest c).entry (wordThroughTest (P := P) (k := k) (u ++ (c ++ v)))
        (wordAppend u (c ++ v) ≪≫ stackIso even (Iso.refl _) (wordAppend c v)).inv.f = 1 := fun c =>
    ThroughTest.entry_iso_trans
      (wordThroughTest (P := P) (k := k) (u ++ (c ++ v)))
      (verticalStackTest wu (wordThroughTest (c ++ v)))
      (stackTest c)
      (wordAppend u (c ++ v))
      (stackIso even (Iso.refl _) (wordAppend c v))
      (wordAppend_entry u (c ++ v))
      (throughTest_entry_of_matches
        (verticalStackTest wu (wordThroughTest (c ++ v)))
        (stackTest c)
        (stackIso even (Iso.refl _) (wordAppend c v))
        (by
          have hm := matches_stackIso even
            (Matches.refl (word (P := P) (k := k) u).complex (wordIndex u))
            (matches_wordAppend (P := P) (k := k) c v)
          rw [← wordThroughTest_index (P := P) (k := k) u,
            ← wordThroughTest_index (P := P) (k := k) (c ++ v),
            ← wordThroughTest_index (P := P) (k := k) c,
            ← wordThroughTest_index (P := P) (k := k) v] at hm
          exact hm))
  have hMid := throughTest_entry_stackHEquiv wu wu
    (verticalStackTest (wordThroughTest a) wv)
    (verticalStackTest (wordThroughTest b) wv)
    (.refl _) (stackHEquiv e (.refl _))
  have hInner := throughTest_entry_stackHEquiv (wordThroughTest a) (wordThroughTest b)
    wv wv e (.refl _)
  have hMid1 :
      (stackTest a).entry (stackTest b)
        (stackHEquiv (.refl _) (stackHEquiv e (.refl _))).hom.f = 1 ∧
      (stackTest b).entry (stackTest a)
        (stackHEquiv (.refl _) (stackHEquiv e (.refl _))).inv.f = 1 := by
    rw [hMid.1, hMid.2, hInner.1, hInner.2,
      (throughTest_entry_hequiv_refl wu).1, (throughTest_entry_hequiv_refl wu).2,
      (throughTest_entry_hequiv_refl wv).1, (throughTest_entry_hequiv_refl wv).2,
      he.1, he.2, mul_one, mul_one]
    exact ⟨rfl, rfl⟩
  exact throughTest_entry_hequiv_trans
    (wordThroughTest (u ++ (a ++ v))) (stackTest a) (wordThroughTest (u ++ (b ++ v))) _ _
    (throughTest_entry_hequiv_ofIso _ _ _ (hStack a))
    (throughTest_entry_hequiv_trans (stackTest a) (stackTest b)
      (wordThroughTest (u ++ (b ++ v))) _ _ hMid1
      (throughTest_entry_hequiv_ofIso _ _ _ (ThroughTest.entry_iso_symm _ _ _ (hStack b))))

/-- Abstract `ThroughTest` evaluation for any equivalence equal to
`wordCongr ∘ insertHEquiv u v e ∘ wordCongr.symm`, avoiding unfolding `e` at call sites. -/
theorem wordCongr_insert_entry (u v : List Signed) {a₀ b₀ a b : List Signed}
    (ha : a = u ++ (a₀ ++ v)) (hb : b = u ++ (b₀ ++ v))
    (e : Cx.HEquiv (word (P := P) (k := k) a₀).complex (word b₀).complex)
    (he : (wordThroughTest a₀).entry (wordThroughTest b₀) e.hom.f = 1 ∧
      (wordThroughTest b₀).entry (wordThroughTest a₀) e.inv.f = 1)
    (c : Cx.HEquiv (word (P := P) (k := k) a).complex (word b).complex)
    (hc : c = (Cx.HEquiv.ofIso (wordCongr ha)).trans
      ((insertHEquiv u v e).trans (Cx.HEquiv.ofIso (wordCongr hb).symm))) :
    (wordThroughTest a).entry (wordThroughTest b) c.hom.f = 1 ∧
      (wordThroughTest b).entry (wordThroughTest a) c.inv.f = 1 := by
  subst hc
  exact throughTest_entry_conj_iso
    (wordThroughTest a) (wordThroughTest (u ++ (a₀ ++ v)))
    (wordThroughTest (u ++ (b₀ ++ v))) (wordThroughTest b)
    (wordCongr ha) (insertHEquiv u v e) (wordCongr hb).symm
    (wordCongr_entry ha) (insertHEquiv_entry u v e he)
    (ThroughTest.entry_iso_symm (wordThroughTest b)
      (wordThroughTest (u ++ (b₀ ++ v))) (wordCongr hb) (wordCongr_entry hb))

/-- Every word-presentation R3 step `r3Step side step` evaluates to `+1` in both directions. -/
theorem r3Step_entry (side : Bool) (step : Fin 4) :
    let u := wordThroughTest (P := P) (k := k) (letters (before side step))
    let v := wordThroughTest (P := P) (k := k) (letters (after side step))
    u.entry v (r3Step side step).hom.f = 1 ∧ v.entry u (r3Step side step).inv.f = 1 :=
  wordCongr_insert_entry (letters (above side step)) (letters (below side step))
    (before_letters side step) (after_letters side step)
    (boxEvent (turned side step) (startsLeft step) (omitted side step))
    (boxEvent_entry (turned side step) (startsLeft step) (omitted side step))
    (r3Step side step) rfl

omit [Nontrivial R] in
/-- Top-level definitional expansion of `exchangeStep` (avoids unfolding `exchangeWord`). -/
theorem exchangeStep_eq_conj (u v : List Signed) (p q : Bool) {a b : List Signed}
    (ha : a = u ++ ([(0, p), (2, q)] ++ v)) (hb : b = u ++ ([(2, q), (0, p)] ++ v)) :
    exchangeStep (P := P) (k := k) u v p q ha hb =
      (Cx.HEquiv.ofIso (wordCongr ha)).trans
        ((insertHEquiv u v (Cx.HEquiv.ofIso (exchangeWord p q))).trans
          (Cx.HEquiv.ofIso (wordCongr hb).symm)) := rfl

/-- Every word-presentation disjoint crossing exchange `exchangeStep` evaluates to `+1` in both
directions. -/
theorem exchangeStep_entry (u v : List Signed) (p q : Bool) {a b : List Signed}
    (ha : a = u ++ ([(0, p), (2, q)] ++ v)) (hb : b = u ++ ([(2, q), (0, p)] ++ v)) :
    let wa := wordThroughTest (P := P) (k := k) a
    let wb := wordThroughTest (P := P) (k := k) b
    wa.entry wb (exchangeStep (P := P) (k := k) u v p q ha hb).hom.f = 1 ∧
      wb.entry wa (exchangeStep (P := P) (k := k) u v p q ha hb).inv.f = 1 :=
  wordCongr_insert_entry u v ha hb
    (Cx.HEquiv.ofIso (exchangeWord (P := P) (k := k) p q))
    (exchangeWord_entry p q)
    (exchangeStep (P := P) (k := k) u v p q ha hb)
    (exchangeStep_eq_conj u v p q ha hb)

omit [Nontrivial R] in
private theorem beforeStep_false_2_eq (h : 2 < 4) :
    beforeStep (P := P) (k := k) false ⟨2, h⟩ =
      exchangeStep [(2, false), (1, false)] [(1, true), (2, true)] false false
        (by decide +revert) (by decide +revert) := rfl

omit [Nontrivial R] in
private theorem beforeStep_true_0_eq (h : 0 < 4) :
    beforeStep (P := P) (k := k) true ⟨0, h⟩ =
      exchangeStep [(0, true), (2, false), (1, false)] [(1, false)] false true
        (by decide +revert) (by decide +revert) := rfl

omit [Nontrivial R] in
private theorem afterStep_false_3_eq (h : 3 < 4) :
    afterStep (P := P) (k := k) false ⟨3, h⟩ =
      (exchangeStep [(1, false)] [(1, false), (0, false), (2, true)] true false
        (by decide +revert) (by decide +revert)).symm := rfl

omit [Nontrivial R] in
private theorem afterStep_true_1_eq (h : 1 < 4) :
    afterStep (P := P) (k := k) true ⟨1, h⟩ =
      (exchangeStep [(0, true), (1, true)] [(1, false), (0, false)] false false
        (by decide +revert) (by decide +revert)).symm := rfl

/-- Every pre-event word exchange `beforeStep side step` evaluates to `+1` in both directions. -/
theorem beforeStep_entry (side : Bool) (step : Fin 4) :
    let u := stillWordTest (P := P) (k := k) side step.castSucc
    let v := wordThroughTest (P := P) (k := k) (letters (before side step))
    u.entry v (beforeStep (P := P) (k := k) side step).hom.f = 1 ∧
      v.entry u (beforeStep (P := P) (k := k) side step).inv.f = 1 := by
  cases side <;> fin_cases step
  · exact throughTest_entry_hequiv_refl (stillWordTest false 0)
  · exact throughTest_entry_hequiv_refl (stillWordTest false 1)
  · dsimp only
    rw [beforeStep_false_2_eq]
    exact exchangeStep_entry [(2, false), (1, false)] [(1, true), (2, true)] false false
      (by decide) (by decide)
  · exact throughTest_entry_hequiv_refl (stillWordTest false 3)
  · dsimp only
    rw [beforeStep_true_0_eq]
    exact exchangeStep_entry [(0, true), (2, false), (1, false)] [(1, false)] false true
      (by decide) (by decide)
  · exact throughTest_entry_hequiv_refl (stillWordTest true 1)
  · exact throughTest_entry_hequiv_refl (stillWordTest true 2)
  · exact throughTest_entry_hequiv_refl (stillWordTest true 3)

/-- Every post-event word exchange `afterStep side step` evaluates to `+1` in both directions. -/
theorem afterStep_entry (side : Bool) (step : Fin 4) :
    let u := wordThroughTest (P := P) (k := k) (letters (after side step))
    let v := stillWordTest (P := P) (k := k) side step.succ
    u.entry v (afterStep (P := P) (k := k) side step).hom.f = 1 ∧
      v.entry u (afterStep (P := P) (k := k) side step).inv.f = 1 := by
  cases side <;> fin_cases step
  · exact throughTest_entry_hequiv_refl (stillWordTest false 1)
  · exact throughTest_entry_hequiv_refl (stillWordTest false 2)
  · exact throughTest_entry_hequiv_refl (stillWordTest false 3)
  · dsimp only
    rw [afterStep_false_3_eq]
    exact throughTest_entry_hequiv_symm (stillWordTest false 4)
      (wordThroughTest (letters (after false 3)))
      (exchangeStep [(1, false)] [(1, false), (0, false), (2, true)] true false
        (by decide) (by decide))
      (exchangeStep_entry [(1, false)] [(1, false), (0, false), (2, true)] true false
        (by decide) (by decide))
  · exact throughTest_entry_hequiv_refl (stillWordTest true 1)
  · dsimp only
    rw [afterStep_true_1_eq]
    exact throughTest_entry_hequiv_symm (stillWordTest true 2)
      (wordThroughTest (letters (after true 1)))
      (exchangeStep [(0, true), (1, true)] [(1, false), (0, false)] false false
        (by decide) (by decide))
      (exchangeStep_entry [(0, true), (1, true)] [(1, false), (0, false)] false false
        (by decide) (by decide))
  · exact throughTest_entry_hequiv_refl (stillWordTest true 3)
  · exact throughTest_entry_hequiv_refl (stillWordTest true 4)

/-- Every word-presentation band `band side step` evaluates to `+1` in both time directions. -/
theorem band_entry (side : Bool) (step : Fin 4) :
    let u := stillWordTest (P := P) (k := k) side step.castSucc
    let v := stillWordTest (P := P) (k := k) side step.succ
    u.entry v (band (P := P) (k := k) side step).hom.f = 1 ∧
      v.entry u (band (P := P) (k := k) side step).inv.f = 1 :=
  throughTest_entry_hequiv_trans
    (stillWordTest side step.castSucc)
    (wordThroughTest (letters (before side step)))
    (stillWordTest side step.succ)
    (beforeStep side step) ((r3Step side step).trans (afterStep side step))
    (beforeStep_entry side step)
    (throughTest_entry_hequiv_trans
      (wordThroughTest (letters (before side step)))
      (wordThroughTest (letters (after side step)))
      (stillWordTest side step.succ)
      (r3Step side step) (afterStep side step)
      (r3Step_entry side step) (afterStep_entry side step))

omit [Nontrivial R] in
/-- Top-level definitional expansion of `bands side`. -/
theorem bands_eq_trans4 (side : Bool) :
    bands (P := P) (k := k) side =
      (band side 0).trans ((band side 1).trans ((band side 2).trans (band side 3))) := rfl

/-- Both 4-step word-presentation sides `bands side` evaluate to `+1` in both time directions. -/
theorem bands_entry (side : Bool) :
    let u := stillWordTest (P := P) (k := k) side 0
    let v := stillWordTest (P := P) (k := k) side 4
    u.entry v (bands (P := P) (k := k) side).hom.f = 1 ∧
      v.entry u (bands (P := P) (k := k) side).inv.f = 1 := by
  intro u v
  rw [bands_eq_trans4]
  exact throughTest_entry_hequiv_trans4
    (stillWordTest side 0) (stillWordTest side 1) (stillWordTest side 2)
    (stillWordTest side 3) (stillWordTest side 4)
    (band side 0) (band side 1) (band side 2) (band side 3)
    (band_entry side 0) (band_entry side 1) (band_entry side 2) (band_entry side 3)

/-- `positiveSide` evaluates to `+1` on `stillWordTest` in both forward and reverse directions. -/
theorem positiveSide_entry :
    let u := stillWordTest (P := P) (k := k) true 0
    let v := stillWordTest (P := P) (k := k) true 4
    u.entry v (positiveSide (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (positiveSide (P := P) (k := k)).inv.f = 1 :=
  bands_entry true

/-- `negativeSide` evaluates to `+1` on `stillWordTest` in both forward and reverse directions. -/
theorem negativeSide_entry :
    let u := stillWordTest (P := P) (k := k) true 0
    let v := stillWordTest (P := P) (k := k) true 4
    u.entry v (negativeSide (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (negativeSide (P := P) (k := k)).inv.f = 1 :=
  let initEx := exchangeStep (P := P) (k := k) [] [(1, false), (0, false), (2, true), (1, false)]
    true false (a := letters (still true 0)) (b := letters (still false 0)) (by decide) (by decide)
  let termEx := exchangeStep (P := P) (k := k) [(1, false), (0, true), (2, false), (1, false)] []
    false true (a := letters (still false 4)) (b := letters (still true 4)) (by decide) (by decide)
  throughTest_entry_hequiv_trans
    (stillWordTest true 0) (stillWordTest false 0) (stillWordTest true 4)
    initEx ((bands false).trans termEx)
    (exchangeStep_entry [] [(1, false), (0, false), (2, true), (1, false)] true false
      (a := letters (still true 0)) (b := letters (still false 0)) (by decide) (by decide))
    (throughTest_entry_hequiv_trans
      (stillWordTest false 0) (stillWordTest false 4) (stillWordTest true 4)
      (bands false) termEx
      (bands_entry false)
      (exchangeStep_entry [(1, false), (0, true), (2, false), (1, false)] [] false true
        (a := letters (still false 4)) (b := letters (still true 4)) (by decide) (by decide)))

end WordThroughEvaluations

/-! #### 4.4 Hom Unit Rigidity & `SimpleLocalHom` Transport (`MM10Unit`) -/

/-- Forward homotopy between two chain homotopy equivalences automatically implies homotopy of
their inverses. -/
theorem hequiv_inv_homotopic_of_hom {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} {e e' : Cx.HEquiv K L} (h : Cx.Homotopic e.hom e'.hom) :
    Cx.Homotopic e.inv e'.inv := by
  have h1 : Cx.Homotopic e.inv (e.inv ≫ e'.hom ≫ e'.inv) := by
    have h1' := e'.hom_inv.comp_right e.inv
    rw [Category.comp_id] at h1'
    exact h1'.symm
  have h2 : Cx.Homotopic (e.inv ≫ e'.hom ≫ e'.inv) (e.inv ≫ e.hom ≫ e'.inv) :=
    (h.symm.comp_left e'.inv).comp_right e.inv
  have h3 : Cx.Homotopic (e.inv ≫ e.hom ≫ e'.inv) e'.inv := by
    have h3' := e.inv_hom.comp_left e'.inv
    rw [Category.id_comp] at h3'
    exact (Cx.Homotopic.of_eq (Category.assoc _ _ _).symm).trans h3'
  exact h1.trans (h2.trans h3)

/-- Transport `Cx.SimpleLocalHom` with identity generator along any chain homotopy equivalence. -/
def simpleLocalHomOfHEquiv {A : Type*} [Category A] [Preadditive A] [Linear k A]
    {K L : Cx A} (S : Cx.SimpleLocalHom (k := k) K K) (hS : S.generator = 𝟙 K)
    (e : Cx.HEquiv K L) : Cx.SimpleLocalHom (k := k) L L where
  generator := 𝟙 L
  coefficient φ := S.coefficient (e.hom ≫ φ ≫ e.inv)
  coefficient_homotopic h := S.coefficient_homotopic ((h.comp_left e.inv).comp_right e.hom)
  coefficient_smul c := by
    have h1 : Cx.Homotopic (e.hom ≫ Cx.smulMap c (𝟙 L) ≫ e.inv) (Cx.smulMap c S.generator) := by
      rw [Cx.smulMap_comp, Cx.comp_smulMap, Category.id_comp, hS]
      have h2 := e.hom_inv.comp_left (Cx.smulMap c (𝟙 K))
      rwa [Cx.comp_smulMap, Cx.comp_smulMap, Category.comp_id, Category.comp_id] at h2
    exact (S.coefficient_homotopic h1).trans (S.coefficient_smul c)
  spans φ := by
    obtain ⟨c, hc⟩ := S.spans (e.hom ≫ φ ≫ e.inv)
    rw [hS] at hc
    refine ⟨c, ?_⟩
    have h2 : Cx.Homotopic φ (e.inv ≫ (e.hom ≫ φ ≫ e.inv) ≫ e.hom) := by
      have ha := (e.inv_hom.comp_left φ).symm
      rw [Category.id_comp] at ha
      have hb := (e.inv_hom.comp_right φ).symm
      rw [Category.comp_id] at hb
      have hab := ha.trans (hb.comp_right (e.inv ≫ e.hom))
      refine hab.trans (Cx.Homotopic.of_eq ?_)
      simp only [Category.assoc]
    exact h2.trans (e.symm.conj_smul c hc)

/-- Transport `Cx.SimpleLocalHom` with identity generator along any chain isomorphism. -/
def simpleLocalHomOfIso {A : Type*} [Category A] [Preadditive A] [Linear k A]
    {K L : Cx A} (S : Cx.SimpleLocalHom (k := k) K K) (hS : S.generator = 𝟙 K)
    (e : K ≅ L) : Cx.SimpleLocalHom (k := k) L L :=
  simpleLocalHomOfHEquiv S hS (Cx.HEquiv.ofIso e)

/-- Every four-strand braid word `word w` has `SimpleLocalHom` with identity generator. -/
def wordSimple (w : List Signed) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (word (P := P) (k := k) w).complex (word w).complex :=
  (wordInverse w).simple even hinj

/-- Every measured still word `stillWord side stage` has `SimpleLocalHom` (`generator = 𝟙`). -/
def stillWordSimple (side : Bool) (stage : Fin 5)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (stillWord (P := P) (k := k) side stage).complex
      (stillWord side stage).complex :=
  wordSimple (letters (still side stage)) hinj

/-- Every measured placed still `stillDiagram side stage` has `SimpleLocalHom` with identity
generator, transported via `stillIso`. -/
def stillDiagramSimple (side : Bool) (stage : Fin 5)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (stillDiagram (P := P) (k := k) side stage).complex
      (stillDiagram side stage).complex :=
  simpleLocalHomOfIso (stillWordSimple side stage hinj) rfl (stillIso side stage)

/-- Every 6-crossing R3 step cut `stepCut side step left` has `SimpleLocalHom` with identity
generator, transported via `preRecutIso` or `postRecutIso`. -/
def stepCutSimple (side : Bool) (step : Fin 4) (left : Bool)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (stepCut (P := P) (k := k) side step left).complex
      (stepCut side step left).complex :=
  if h : left = startsLeft step then
    simpleLocalHomOfIso (stillDiagramSimple side step.castSucc hinj) rfl
      (preRecutIso side step ≪≫ eqToIso (by rw [h]))
  else
    have h' : left = !(startsLeft step) := by cases left <;> cases h2 : startsLeft step <;> simp_all
    simpleLocalHomOfIso (stillDiagramSimple side step.succ hinj) rfl
      ((postRecutIso side step).symm ≪≫ eqToIso (by rw [h']))

/-- Every grouped six-crossing diagram `groupedDiagram side step left` has `SimpleLocalHom`. -/
def groupedDiagramSimple (side : Bool) (step : Fin 4) (left : Bool)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (groupedDiagram (P := P) (k := k) side step left).complex
      (groupedDiagram side step left).complex :=
  simpleLocalHomOfIso (stepCutSimple side step left hinj)
    (by unfold stepCutSimple; split_ifs <;> rfl) (stepCutToGroupedIso side step left)

/-- Every three-layer stack `tripleLayers turn left p q r` has `SimpleLocalHom`. -/
def tripleLayersSimple (turn left p q r : Bool) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k) (tripleLayers (P := P) (k := k) turn left p q r).complex
      (tripleLayers turn left p q r).complex :=
  simpleLocalHomOfIso (wordSimple (placedWord turn left (p, q, r)) hinj) rfl
    (tripleWordToLayersIso turn left p q r)

/-- Every plugged three-strand R3 disk `(diskContext turn).plug (triplePrimitive left p q r)`
has `SimpleLocalHom`. -/
def diskPlugSimple (turn left p q r : Bool) (hinj : Function.Injective (algebraMap k R)) :
    Cx.SimpleLocalHom (k := k)
      ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex
      ((diskContext turn).plug (triplePrimitive left p q r)).complex :=
  simpleLocalHomOfIso (tripleLayersSimple turn left p q r hinj) rfl
    (tripleIso turn left p q r).symm

/-- Unique-unit rigidity for any two chain homotopy equivalences targeting any braid word. -/
theorem word_existsUnique_unit {K : Cx (FoamCat P k (Fin 4))} (w : List Signed)
    (hinj : Function.Injective (algebraMap k R))
    (e e' : Cx.HEquiv K (word (P := P) (k := k) w).complex) :
    ∃! u : kˣ, Cx.Homotopic e'.hom (Cx.smulMap (u : k) e.hom) :=
  (wordSimple w hinj).existsUnique_unit rfl e e'

/-- Unique-unit rigidity for any two chain homotopy equivalences targeting any measured still
`stillDiagram side stage`. -/
theorem stillDiagram_existsUnique_unit {K : Cx (FoamCat P k (Fin 4))} (side : Bool) (stage : Fin 5)
    (hinj : Function.Injective (algebraMap k R))
    (e e' : Cx.HEquiv K (stillDiagram (P := P) (k := k) side stage).complex) :
    ∃! u : kˣ, Cx.Homotopic e'.hom (Cx.smulMap (u : k) e.hom) :=
  (stillDiagramSimple side stage hinj).existsUnique_unit rfl e e'

/-! #### 4.5 Bundled Section 4 Package -/

/-- Section 4 unifying package bridging `MM10Through` and `MM10Unit` with all MM10 complexes. -/
structure MM10ThroughTestRigidityPackage {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (hinj : Function.Injective (algebraMap k R)) where
  /-- Constructive `ThroughTest` for every four-strand braid word, selecting `wordIndex w`. -/
  wordTest : ∀ w : List Signed, ThroughTest (word (P := P) (k := k) w)
  /-- `wordTest w` selects `wordIndex w`. -/
  wordTestIndex : ∀ w : List Signed, (wordTest w).index = wordIndex w
  /-- Constructive `ThroughTest` for every measured placed still. -/
  stillTestMap : ∀ (side : Bool) (stage : Fin 5),
    ThroughTest (stillDiagram (P := P) (k := k) side stage)
  /-- `ThroughTest.entry` is independent of witness choice and invariant under chain homotopy. -/
  entryInvariance :
    (∀ {D E : Diagram P k (Fin 4)} (u u' : ThroughTest D) (v v' : ThroughTest E)
        (f : D.complex.X ⟶ E.complex.X), u.entry v f = u'.entry v' f) ∧
    (∀ {D E : Diagram P k (Fin 4)} (u : ThroughTest D) (v : ThroughTest E)
        {f g : D.complex ⟶ E.complex}, Cx.Homotopic f g → u.entry v f.f = u.entry v g.f)
  /-- Two-sided vertical stack inversion for every crossing and every braid word (`MM10Unit`). -/
  wordInvertibility :
    (∀ (a : Fin 3) (pos : Bool),
      Vertical.StackInverse even (Placed.crossing (P := P) (k := k) a pos)
        (Placed.crossing a (!pos))) ×
    (∀ w : List Signed, Vertical.StackInverse even (word (P := P) (k := k) w) (inverseWord w))
  /-- `SimpleLocalHom` rigidity across braid words, stills, step cuts, grouped stacks, and disks. -/
  simpleLocalHoms :
    (∀ w : List Signed,
      Cx.SimpleLocalHom (k := k) (word (P := P) (k := k) w).complex (word w).complex) ×
    (∀ side stage,
      Cx.SimpleLocalHom (k := k) (stillDiagram (P := P) (k := k) side stage).complex
        (stillDiagram side stage).complex) ×
    (∀ side step left,
      Cx.SimpleLocalHom (k := k) (stepCut (P := P) (k := k) side step left).complex
        (stepCut side step left).complex) ×
    (∀ turn left p q r,
      Cx.SimpleLocalHom (k := k)
        ((diskContext (P := P) (k := k) turn).plug (triplePrimitive left p q r)).complex
        ((diskContext turn).plug (triplePrimitive left p q r)).complex)
  /-- Unique-unit homotopy rigidity for the two word-presentation MM10 sides (`MM10Unit`). -/
  wordUnitBound :
    ∃! u : kˣ, Cx.Homotopic (positiveSide (P := P) (k := k)).hom
      (Cx.smulMap (u : k) negativeSide.hom)
  /-- Unique-unit homotopy rigidity for any two `Cx.HEquiv`s targeting any measured still. -/
  stillUnitBound : ∀ {K : Cx (FoamCat P k (Fin 4))} (side : Bool) (stage : Fin 5)
      (e e' : Cx.HEquiv K (stillDiagram (P := P) (k := k) side stage).complex),
    ∃! u : kˣ, Cx.Homotopic e'.hom (Cx.smulMap (u : k) e.hom)

/-- Canonical inhabitant of `MM10ThroughTestRigidityPackage`. -/
def mm10ThroughTestRigidityPackage (hinj : Function.Injective (algebraMap k R)) :
    MM10ThroughTestRigidityPackage P k hinj where
  wordTest := wordThroughTest
  wordTestIndex := wordThroughTest_index
  stillTestMap := stillDiagramTest
  entryInvariance := ⟨fun {_ _} u u' v v' f => throughTest_entry_congr u u' v v' f,
    fun {_ _} u v {_ _} h => u.entry_homotopic v h⟩
  wordInvertibility := (crossingInverse, wordInverse)
  simpleLocalHoms :=
    (fun w => wordSimple w hinj,
     fun side stage => stillDiagramSimple side stage hinj,
     fun side step left => stepCutSimple side step left hinj,
     fun turn left p q r => diskPlugSimple turn left p q r hinj)
  wordUnitBound := positive_homotopic_negative hinj
  stillUnitBound := fun side stage e e' => stillDiagram_existsUnique_unit side stage hinj e e'

end ThroughTestAndUnitRigidity

/-! ### Section 5: Master MM10 Tetrahedron Recut Unifying Assembly -/

section MasterTetrahedronAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Helper: over a subsingleton ring `R`, injectivity of `algebraMap k R` implies every two chain
homotopy equivalences between complexes in `FoamCat P k C` are equal up to any unit. -/
private theorem homotopic_of_subsingleton {C : Type} [Subsingleton R]
    {K L : Cx (FoamCat P k C)} (f g : K ⟶ L) : Cx.Homotopic f g :=
  .of_eq (Cx.hom_ext (funext fun _ => funext fun _ =>
    FoamCat.hom_ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)))

/-- **Word-Presentation MM10 Tetrahedron Homotopy Theorem (Forward & Reverse Time):**
Over any `CommRing R` with `[Algebra k R]`, `[Invertible (2 : R)]`, and injective
`algebraMap k R`, `positiveSide` and `negativeSide` are chain homotopic with exact phase `+1` in
both forward and reverse time directions. -/
theorem word_positiveSide_homotopic_negativeSide (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (positiveSide (P := P) (k := k)).hom negativeSide.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv negativeSide.inv := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨homotopic_of_subsingleton _ _, homotopic_of_subsingleton _ _⟩
  · obtain ⟨u, hu, -⟩ := positive_homotopic_negative (P := P) hinj
    have hhom := throughTest_homotopic_of_exists_unit
      (stillWordTest true 0) (stillWordTest true 4) hinj ⟨u, hu⟩
      positiveSide_entry.1 negativeSide_entry.1
    exact ⟨hhom, hequiv_inv_homotopic_of_hom hhom⟩

/-- **Recut-Presentation MM10 Tetrahedron Homotopy Theorem (Forward & Reverse Time):**
Upgrades the alternating-line phase agreement of `recutPositivePath` and `recutNegativePath` to
full forward- and reverse-time chain homotopy via `stillDiagram_existsUnique_unit`. -/
theorem recut_positivePath_homotopic_negativePath (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (recutPositivePath (P := P) (k := k)).hom recutNegativePath.hom ∧
      Cx.Homotopic (recutPositivePath (P := P) (k := k)).inv recutNegativePath.inv := by
  obtain ⟨u, hu, -⟩ := stillDiagram_existsUnique_unit (P := P) (k := k) true 4 hinj
    recutNegativePath recutPositivePath
  have hhom := throughTest_homotopic_of_exists_unit
    (stillDiagramTest true 0) (stillDiagramTest true 4) hinj ⟨u, hu⟩
    recutPositivePath_entry.1 recutNegativePath_entry.1
  exact ⟨hhom, hequiv_inv_homotopic_of_hom hhom⟩

/-- Conjugate a `stillDiagram` equivalence to `stillWord` endpoints via `stillIso`. -/
def conjStillIso (side : Bool) (j₁ j₂ : Fin 5)
    (e : Cx.HEquiv (stillDiagram (P := P) (k := k) side j₁).complex
      (stillDiagram side j₂).complex) :
    Cx.HEquiv (stillWord (P := P) (k := k) side j₁).complex (stillWord side j₂).complex :=
  (Cx.HEquiv.ofIso (stillIso side j₁)).trans
    (e.trans (Cx.HEquiv.ofIso (stillIso side j₂).symm))

/-- Abstract bidirectional `+1` `ThroughTest` preservation for `conjStillIso`. -/
theorem conjStillIso_entry [Nontrivial R] (side : Bool) (j₁ j₂ : Fin 5)
    (e : Cx.HEquiv (stillDiagram (P := P) (k := k) side j₁).complex
      (stillDiagram side j₂).complex)
    (he : (stillDiagramTest side j₁).entry (stillDiagramTest side j₂) e.hom.f = 1 ∧
      (stillDiagramTest side j₂).entry (stillDiagramTest side j₁) e.inv.f = 1) :
    let u := stillWordTest (P := P) (k := k) side j₁
    let v := stillWordTest (P := P) (k := k) side j₂
    u.entry v (conjStillIso side j₁ j₂ e).hom.f = 1 ∧
      v.entry u (conjStillIso side j₁ j₂ e).inv.f = 1 :=
  throughTest_entry_conj_iso
    (stillWordTest side j₁) (stillDiagramTest side j₁)
    (stillDiagramTest side j₂) (stillWordTest side j₂)
    (stillIso side j₁) e (stillIso side j₂).symm
    (stillIso_entry side j₁) he
    (ThroughTest.entry_iso_symm _ _ _ (stillIso_entry side j₂))

/-- Abstract bidirectional `+1` `ThroughTest` preservation for `stillIso.symm ≫ e ≫ stillIso`. -/
theorem conjStillIsoInv_entry [Nontrivial R] (side : Bool) (j₁ j₂ : Fin 5)
    (e : Cx.HEquiv (stillWord (P := P) (k := k) side j₁).complex (stillWord side j₂).complex)
    (he : (stillWordTest side j₁).entry (stillWordTest side j₂) e.hom.f = 1 ∧
      (stillWordTest side j₂).entry (stillWordTest side j₁) e.inv.f = 1) :
    let c := (Cx.HEquiv.ofIso (stillIso side j₁).symm).trans
      (e.trans (Cx.HEquiv.ofIso (stillIso side j₂)))
    (stillDiagramTest side j₁).entry (stillDiagramTest side j₂) c.hom.f = 1 ∧
      (stillDiagramTest side j₂).entry (stillDiagramTest side j₁) c.inv.f = 1 :=
  throughTest_entry_conj_iso
    (stillDiagramTest side j₁) (stillWordTest side j₁)
    (stillWordTest side j₂) (stillDiagramTest side j₂)
    (stillIso side j₁).symm e (stillIso side j₂)
    (ThroughTest.entry_iso_symm _ _ _ (stillIso_entry side j₁)) he
    (stillIso_entry side j₂)

/-- Transport `recutPositivePath` to the word presentation `(stillWord true 0/4).complex`. -/
def recutPositiveOnWords :
    Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex (stillWord true 4).complex :=
  conjStillIso true 0 4 recutPositivePath

/-- Transport `recutNegativePath` to the word presentation `(stillWord true 0/4).complex`. -/
def recutNegativeOnWords :
    Cx.HEquiv (stillWord (P := P) (k := k) true 0).complex (stillWord true 4).complex :=
  conjStillIso true 0 4 recutNegativePath

/-- Transport `recutStep side step` to the word presentation via `stillIso`. -/
def recutStepOnWords (side : Bool) (step : Fin 4) :
    Cx.HEquiv (stillWord (P := P) (k := k) side step.castSucc).complex
      (stillWord side step.succ).complex :=
  conjStillIso side step.castSucc step.succ (recutStep side step)

/-- Exact bidirectional `+1` `ThroughTest` entry for `recutStepOnWords` over `[Nontrivial R]`. -/
theorem recutStepOnWords_entry [Nontrivial R] (side : Bool) (step : Fin 4) :
    let u := stillWordTest (P := P) (k := k) side step.castSucc
    let v := stillWordTest (P := P) (k := k) side step.succ
    u.entry v (recutStepOnWords (P := P) (k := k) side step).hom.f = 1 ∧
      v.entry u (recutStepOnWords (P := P) (k := k) side step).inv.f = 1 :=
  conjStillIso_entry side step.castSucc step.succ (recutStep side step) (recutStep_entry side step)

/-- Top-level definitional equation for `recutPositiveOnWords`. -/
theorem recutPositiveOnWords_eq :
    recutPositiveOnWords (P := P) (k := k) = conjStillIso true 0 4 recutPositivePath := rfl

/-- Top-level definitional equation for `recutNegativeOnWords`. -/
theorem recutNegativeOnWords_eq :
    recutNegativeOnWords (P := P) (k := k) = conjStillIso true 0 4 recutNegativePath := rfl

/-- Top-level definitional equation for `wordPositiveOnStills`. -/
theorem wordPositiveOnStills_eq_conj :
    wordPositiveOnStills (P := P) (k := k) =
      (Cx.HEquiv.ofIso (stillIso true 0).symm).trans
        (positiveSide.trans (Cx.HEquiv.ofIso (stillIso true 4))) := rfl

/-- Top-level definitional equation for `wordNegativeOnStills`. -/
theorem wordNegativeOnStills_eq_conj :
    wordNegativeOnStills (P := P) (k := k) =
      (Cx.HEquiv.ofIso (stillIso true 0).symm).trans
        (negativeSide.trans (Cx.HEquiv.ofIso (stillIso true 4))) := rfl

/-- Bidirectional `+1` `ThroughTest` entry for `recutPositiveOnWords` over `[Nontrivial R]`. -/
theorem recutPositiveOnWords_entry [Nontrivial R] :
    let u := stillWordTest (P := P) (k := k) true 0
    let v := stillWordTest (P := P) (k := k) true 4
    u.entry v (recutPositiveOnWords (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (recutPositiveOnWords (P := P) (k := k)).inv.f = 1 := by
  intro u v
  rw [recutPositiveOnWords_eq]
  exact conjStillIso_entry true 0 4 recutPositivePath recutPositivePath_entry

/-- Bidirectional `+1` `ThroughTest` entry for `recutNegativeOnWords` over `[Nontrivial R]`. -/
theorem recutNegativeOnWords_entry [Nontrivial R] :
    let u := stillWordTest (P := P) (k := k) true 0
    let v := stillWordTest (P := P) (k := k) true 4
    u.entry v (recutNegativeOnWords (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (recutNegativeOnWords (P := P) (k := k)).inv.f = 1 := by
  intro u v
  rw [recutNegativeOnWords_eq]
  exact conjStillIso_entry true 0 4 recutNegativePath recutNegativePath_entry

/-- Bidirectional `+1` `ThroughTest` entry for `wordPositiveOnStills` over `[Nontrivial R]`. -/
theorem wordPositiveOnStills_entry [Nontrivial R] :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (wordPositiveOnStills (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (wordPositiveOnStills (P := P) (k := k)).inv.f = 1 := by
  intro u v
  rw [wordPositiveOnStills_eq_conj]
  exact conjStillIsoInv_entry true 0 4 positiveSide positiveSide_entry

/-- Bidirectional `+1` `ThroughTest` entry for `wordNegativeOnStills` over `[Nontrivial R]`. -/
theorem wordNegativeOnStills_entry [Nontrivial R] :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    u.entry v (wordNegativeOnStills (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (wordNegativeOnStills (P := P) (k := k)).inv.f = 1 := by
  intro u v
  rw [wordNegativeOnStills_eq_conj]
  exact conjStillIsoInv_entry true 0 4 negativeSide negativeSide_entry

/-- **Stepwise Word-vs-Recut Homotopy Bridge (All Eight Tetrahedron Bands):**
For every side `side : Bool` and every step `step : Fin 4`, the word-presentation band
`MM10Word.band side step` and the recut-presentation step `recutStep side step` agree up to
`stillIso` conjugation and chain homotopy in both forward and reverse time directions. -/
theorem mm10_step_bridge (side : Bool) (step : Fin 4)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (band (P := P) (k := k) side step).hom (recutStepOnWords side step).hom ∧
      Cx.Homotopic (band (P := P) (k := k) side step).inv (recutStepOnWords side step).inv ∧
      Cx.Homotopic ((band (P := P) (k := k) side step).hom ≫ (stillIso side step.succ).hom)
        ((stillIso side step.castSucc).hom ≫ (recutStep side step).hom) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨homotopic_of_subsingleton _ _, homotopic_of_subsingleton _ _,
      homotopic_of_subsingleton _ _⟩
  · obtain ⟨u, hu, -⟩ := word_existsUnique_unit (P := P) (k := k)
      (letters (still side step.succ)) hinj (recutStepOnWords side step) (band side step)
    have hhom := throughTest_homotopic_of_exists_unit
      (stillWordTest side step.castSucc) (stillWordTest side step.succ) hinj ⟨u, hu⟩
      (band_entry side step).1 (recutStepOnWords_entry side step).1
    have hsq : Cx.Homotopic ((band (P := P) (k := k) side step).hom ≫ (stillIso side step.succ).hom)
        ((stillIso side step.castSucc).hom ≫ (recutStep side step).hom) := by
      have h1 := hhom.comp_left (stillIso side step.succ).hom
      refine h1.trans (.of_eq ?_)
      change (((stillIso side step.castSucc).hom ≫
        ((recutStep side step).hom ≫ (stillIso side step.succ).inv)) ≫
          (stillIso side step.succ).hom) = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact ⟨hhom, hequiv_inv_homotopic_of_hom hhom, hsq⟩

/-- **Outer Endpoint-Exchange Bridge:** Both outer common-end word exchanges in `MM10Word` agree
with `MM10Recut.initialEndIso` and `MM10Recut.terminalEndIso` up to `stillIso` conjugation and
chain homotopy. -/
theorem mm10_endpoint_exchange_bridge (hinj : Function.Injective (algebraMap k R)) :
    let initWord := exchangeStep (P := P) (k := k)
      [] [(1, false), (0, false), (2, true), (1, false)] true false (by decide) (by decide)
    let termWord := exchangeStep (P := P) (k := k)
      [(1, false), (0, true), (2, false), (1, false)] [] false true (by decide) (by decide)
    Cx.Homotopic (initWord.hom ≫ (stillIso false 0).hom)
        ((stillIso true 0).hom ≫ initialEndIso.inv) ∧
      Cx.Homotopic (termWord.hom ≫ (stillIso true 4).hom)
        ((stillIso false 4).hom ≫ terminalEndIso.hom) := by
  intro initWord termWord
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨homotopic_of_subsingleton _ _, homotopic_of_subsingleton _ _⟩
  · have hInit : Cx.Homotopic initWord.hom
        ((Cx.HEquiv.ofIso (stillIso true 0)).trans
          ((Cx.HEquiv.ofIso initialEndIso.symm).trans
            (Cx.HEquiv.ofIso (stillIso false 0).symm))).hom := by
      let rhs := (Cx.HEquiv.ofIso (stillIso (P := P) (k := k) true 0)).trans
        ((Cx.HEquiv.ofIso initialEndIso.symm).trans
          (Cx.HEquiv.ofIso (stillIso false 0).symm))
      obtain ⟨u, hu, -⟩ := word_existsUnique_unit (P := P) (k := k)
        (letters (still false 0)) hinj rhs initWord
      have hRhs : (stillWordTest (P := P) (k := k) true 0).entry
          (stillWordTest false 0) rhs.hom.f = 1 :=
        (throughTest_entry_hequiv_trans _ _ _ _ _
          (throughTest_entry_hequiv_ofIso _ _ _ (stillIso_entry true 0))
          (throughTest_entry_hequiv_trans _ _ _ _ _
            (throughTest_entry_hequiv_ofIso _ _ _
              (ThroughTest.entry_iso_symm _ _ _ initialEndIso_entry))
            (throughTest_entry_hequiv_ofIso _ _ _
              (ThroughTest.entry_iso_symm _ _ _ (stillIso_entry false 0))))).1
      exact throughTest_homotopic_of_exists_unit
        (stillWordTest true 0) (stillWordTest false 0) hinj ⟨u, hu⟩
        (exchangeStep_entry _ _ _ _ _ _).1 hRhs
    have hTerm : Cx.Homotopic termWord.hom
        ((Cx.HEquiv.ofIso (stillIso false 4)).trans
          ((Cx.HEquiv.ofIso terminalEndIso).trans
            (Cx.HEquiv.ofIso (stillIso true 4).symm))).hom := by
      let rhs := (Cx.HEquiv.ofIso (stillIso (P := P) (k := k) false 4)).trans
        ((Cx.HEquiv.ofIso terminalEndIso).trans
          (Cx.HEquiv.ofIso (stillIso true 4).symm))
      obtain ⟨u, hu, -⟩ := word_existsUnique_unit (P := P) (k := k)
        (letters (still true 4)) hinj rhs termWord
      have hRhs : (stillWordTest (P := P) (k := k) false 4).entry
          (stillWordTest true 4) rhs.hom.f = 1 :=
        (throughTest_entry_hequiv_trans _ _ _ _ _
          (throughTest_entry_hequiv_ofIso _ _ _ (stillIso_entry false 4))
          (throughTest_entry_hequiv_trans _ _ _ _ _
            (throughTest_entry_hequiv_ofIso _ _ _ terminalEndIso_entry)
            (throughTest_entry_hequiv_ofIso _ _ _
              (ThroughTest.entry_iso_symm _ _ _ (stillIso_entry true 4))))).1
      exact throughTest_homotopic_of_exists_unit
        (stillWordTest false 4) (stillWordTest true 4) hinj ⟨u, hu⟩
        (exchangeStep_entry _ _ _ _ _ _).1 hRhs
    refine ⟨(hInit.comp_left (stillIso false 0).hom).trans (.of_eq ?_),
      (hTerm.comp_left (stillIso true 4).hom).trans (.of_eq ?_)⟩
    · change (((stillIso true 0).hom ≫ (initialEndIso.inv ≫ (stillIso false 0).inv)) ≫
        (stillIso false 0).hom) = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (((stillIso false 4).hom ≫ (terminalEndIso.hom ≫ (stillIso true 4).inv)) ≫
        (stillIso true 4).hom) = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Word-to-recut positive-side homotopy bridge (forward and reverse time). -/
theorem positiveSide_homotopic_recutPositiveOnWords
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (positiveSide (P := P) (k := k)).hom recutPositiveOnWords.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv recutPositiveOnWords.inv := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨homotopic_of_subsingleton _ _, homotopic_of_subsingleton _ _⟩
  · obtain ⟨u, hu, -⟩ := word_existsUnique_unit (P := P) (k := k)
      (letters (still true 4)) hinj recutPositiveOnWords positiveSide
    have h := throughTest_homotopic_of_exists_unit
      (stillWordTest true 0) (stillWordTest true 4) hinj ⟨u, hu⟩
      positiveSide_entry.1 recutPositiveOnWords_entry.1
    exact ⟨h, hequiv_inv_homotopic_of_hom h⟩

/-- Word-to-recut negative-side homotopy bridge (forward and reverse time). -/
theorem negativeSide_homotopic_recutNegativeOnWords
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (negativeSide (P := P) (k := k)).hom recutNegativeOnWords.hom ∧
      Cx.Homotopic (negativeSide (P := P) (k := k)).inv recutNegativeOnWords.inv := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨homotopic_of_subsingleton _ _, homotopic_of_subsingleton _ _⟩
  · obtain ⟨u, hu, -⟩ := word_existsUnique_unit (P := P) (k := k)
      (letters (still true 4)) hinj recutNegativeOnWords negativeSide
    have h := throughTest_homotopic_of_exists_unit
      (stillWordTest true 0) (stillWordTest true 4) hinj ⟨u, hu⟩
      negativeSide_entry.1 recutNegativeOnWords_entry.1
    exact ⟨h, hequiv_inv_homotopic_of_hom h⟩

/-- Naturality square helper: a homotopy `f ≃ Φ.hom ≫ g ≫ Ψ.inv` yields `f ≫ Ψ.hom ≃ Φ.hom ≫ g`
and `Φ.inv ≫ f ≫ Ψ.hom ≃ g`. -/
private theorem conj_iso_homotopic_squares {A : Type*} [Category A] [Preadditive A]
    {K K' L' L : Cx A} (Φ : K ≅ K') (Ψ : L ≅ L')
    (f : Cx.HEquiv K L) (g : Cx.HEquiv K' L')
    (h : Cx.Homotopic f.hom
      ((Cx.HEquiv.ofIso Φ).trans (g.trans (Cx.HEquiv.ofIso Ψ.symm))).hom) :
    Cx.Homotopic (f.hom ≫ Ψ.hom) (Φ.hom ≫ g.hom) ∧
      Cx.Homotopic ((Cx.HEquiv.ofIso Φ.symm).trans (f.trans (Cx.HEquiv.ofIso Ψ))).hom g.hom := by
  have hsq : Cx.Homotopic (f.hom ≫ Ψ.hom) (Φ.hom ≫ g.hom) := by
    refine (h.comp_left Ψ.hom).trans (Cx.Homotopic.of_eq ?_)
    change ((Φ.hom ≫ (g.hom ≫ Ψ.inv)) ≫ Ψ.hom) = Φ.hom ≫ g.hom
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hconj : Cx.Homotopic
      ((Cx.HEquiv.ofIso Φ.symm).trans (f.trans (Cx.HEquiv.ofIso Ψ))).hom g.hom := by
    refine (hsq.comp_right Φ.inv).trans (Cx.Homotopic.of_eq ?_)
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact ⟨hsq, hconj⟩

/-- **Grand Four-Way MM10 Tetrahedron Homotopy Theorem:**
All four MM10 tetrahedron movie-move paths — word positive (`positiveSide`), word negative
(`negativeSide`), recut positive (`recutPositivePath`), and recut negative (`recutNegativePath`)
— are pairwise chain homotopic with exact phase `+1` in both forward and reverse time directions,
and commute up to chain homotopy with the word-to-still isomorphisms `stillIso true 0/4`. -/
theorem mm10_four_way_homotopy (hinj : Function.Injective (algebraMap k R)) :
    (Cx.Homotopic (positiveSide (P := P) (k := k)).hom negativeSide.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv negativeSide.inv) ∧
    (Cx.Homotopic (recutPositivePath (P := P) (k := k)).hom recutNegativePath.hom ∧
      Cx.Homotopic (recutPositivePath (P := P) (k := k)).inv recutNegativePath.inv) ∧
    (Cx.Homotopic (positiveSide (P := P) (k := k)).hom recutPositiveOnWords.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv recutPositiveOnWords.inv) ∧
    (Cx.Homotopic (negativeSide (P := P) (k := k)).hom recutNegativeOnWords.hom ∧
      Cx.Homotopic (negativeSide (P := P) (k := k)).inv recutNegativeOnWords.inv) ∧
    (Cx.Homotopic (wordPositiveOnStills (P := P) (k := k)).hom recutPositivePath.hom ∧
      Cx.Homotopic (wordNegativeOnStills (P := P) (k := k)).hom recutNegativePath.hom) ∧
    (Cx.Homotopic ((positiveSide (P := P) (k := k)).hom ≫ (stillIso true 4).hom)
        ((stillIso true 0).hom ≫ recutPositivePath.hom) ∧
      Cx.Homotopic ((negativeSide (P := P) (k := k)).hom ≫ (stillIso true 4).hom)
        ((stillIso true 0).hom ≫ recutNegativePath.hom)) := by
  have hW := word_positiveSide_homotopic_negativeSide (P := P) (k := k) hinj
  have hR := recut_positivePath_homotopic_negativePath (P := P) (k := k) hinj
  have hP := positiveSide_homotopic_recutPositiveOnWords (P := P) (k := k) hinj
  have hN := negativeSide_homotopic_recutNegativeOnWords (P := P) (k := k) hinj
  have hPsq := conj_iso_homotopic_squares (stillIso (P := P) (k := k) true 0)
    (stillIso (P := P) (k := k) true 4) positiveSide recutPositivePath hP.1
  have hNsq := conj_iso_homotopic_squares (stillIso (P := P) (k := k) true 0)
    (stillIso (P := P) (k := k) true 4) negativeSide recutNegativePath hN.1
  exact ⟨hW, hR, hP, hN, ⟨hPsq.2, hNsq.2⟩, ⟨hPsq.1, hNsq.1⟩⟩

/-- **Arbitrary Context Placement Invariance:** Placing the four-strand MM10 tetrahedron move
inside any ambient `DiagramContext P k (Fin 4) D` preserves both word-presentation and
recut-presentation chain homotopies in forward and reverse time directions. -/
theorem mm10_context_placement {D : Type} (H : DiagramContext P k (Fin 4) D)
    (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (H.mapHEquiv (positiveSide (P := P) (k := k))).hom
        (H.mapHEquiv negativeSide).hom ∧
      Cx.Homotopic (H.mapHEquiv (positiveSide (P := P) (k := k))).inv
        (H.mapHEquiv negativeSide).inv ∧
      Cx.Homotopic (H.mapHEquiv (recutPositivePath (P := P) (k := k))).hom
        (H.mapHEquiv recutNegativePath).hom ∧
      Cx.Homotopic (H.mapHEquiv (recutPositivePath (P := P) (k := k))).inv
        (H.mapHEquiv recutNegativePath).inv := by
  have hW := word_positiveSide_homotopic_negativeSide (P := P) (k := k) hinj
  have hR := recut_positivePath_homotopic_negativePath (P := P) (k := k) hinj
  exact ⟨H.map_homotopic hW.1, H.map_homotopic hW.2,
    H.map_homotopic hR.1, H.map_homotopic hR.2⟩

/-- **Arbitrary Homotopy-Invariant Comparison:** Any chain maps `f, g` homotopic to
`recutPositivePath.hom` and `recutNegativePath.hom` (respectively) are mutually chain homotopic
and evaluate to `+1` on `stillDiagramTest true 0/4`. -/
theorem mm10_homotopic_comparison
    {f g : (stillDiagram (P := P) (k := k) true 0).complex ⟶ (stillDiagram true 4).complex}
    (hinj : Function.Injective (algebraMap k R))
    (hf : Cx.Homotopic f recutPositivePath.hom) (hg : Cx.Homotopic g recutNegativePath.hom) :
    let u := stillDiagramTest (P := P) (k := k) true 0
    let v := stillDiagramTest (P := P) (k := k) true 4
    Cx.Homotopic f g ∧ u.entry v f.f = 1 ∧ u.entry v g.f = 1 := by
  have hR := recut_positivePath_homotopic_negativePath (P := P) (k := k) hinj
  exact ⟨hf.trans (hR.1.trans hg.symm),
    (stillDiagramTest true 0).entry_homotopic (stillDiagramTest true 4) hf |>.trans
      recutPositivePath_entry.1,
    (stillDiagramTest true 0).entry_homotopic (stillDiagramTest true 4) hg |>.trans
      recutNegativePath_entry.1⟩

/-- **Master Pure-Library MM10 Tetrahedron Recut Assembly Package:**
Unifies all eleven `Movie.MM10*` leaves (`MM10`, `MM10Word`, `MM10Disk`, `MM10Exchange`,
`MM10Matches`, `MM10MixedCuts`, `MM10StackRecut`, `MM10TripleRecut`, `MM10Recut`, `MM10Through`,
`MM10Unit`) into a single complete four-strand tetrahedron movie-move invariance interface. -/
structure MM10TetrahedronRecutPackage {R : Type} [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] [Nontrivial R]
    (hinj : Function.Injective (algebraMap k R)) where
  /-- Pillar 1: Core model, braid words, placed RIII disks, and distant exchanges. -/
  coreWordDisk : MM10CoreWordDiskPackage P k
  /-- Pillar 2a: Oriented-resolution matching catalog (`MM10Matches`). -/
  matchingCatalog : MM10MatchingCatalog P k
  /-- Pillar 2b: Mixed-cut combinatorics and unified eight-band product blocks (`MM10MixedCuts`). -/
  mixedCutCatalog : MM10MixedCutCatalog P k
  /-- Pillar 3a: Stack associativity, exchange recuts, and 10-to-12-arc triple-box recuts. -/
  stackTripleRecut : MM10StackTripleRecutPackage P k
  /-- Pillar 3b: Full 8-step recut equivalences and assembled 4-step tetrahedron paths. -/
  fullRecutPath : MM10FullRecutPathPackage P k
  /-- Pillar 4: Through-strand pigment tests and `SimpleLocalHom` Hom unit rigidity. -/
  throughRigidity : MM10ThroughTestRigidityPackage P k hinj
  /-- Master Theorem 1: Grand four-way MM10 homotopy equivalence (word ± ↔ recut ±, both times). -/
  fourWayHomotopy :
    (Cx.Homotopic (positiveSide (P := P) (k := k)).hom negativeSide.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv negativeSide.inv) ∧
    (Cx.Homotopic (recutPositivePath (P := P) (k := k)).hom recutNegativePath.hom ∧
      Cx.Homotopic (recutPositivePath (P := P) (k := k)).inv recutNegativePath.inv) ∧
    (Cx.Homotopic (positiveSide (P := P) (k := k)).hom recutPositiveOnWords.hom ∧
      Cx.Homotopic (positiveSide (P := P) (k := k)).inv recutPositiveOnWords.inv) ∧
    (Cx.Homotopic (negativeSide (P := P) (k := k)).hom recutNegativeOnWords.hom ∧
      Cx.Homotopic (negativeSide (P := P) (k := k)).inv recutNegativeOnWords.inv) ∧
    (Cx.Homotopic (wordPositiveOnStills (P := P) (k := k)).hom recutPositivePath.hom ∧
      Cx.Homotopic (wordNegativeOnStills (P := P) (k := k)).hom recutNegativePath.hom) ∧
    (Cx.Homotopic ((positiveSide (P := P) (k := k)).hom ≫ (stillIso true 4).hom)
        ((stillIso true 0).hom ≫ recutPositivePath.hom) ∧
      Cx.Homotopic ((negativeSide (P := P) (k := k)).hom ≫ (stillIso true 4).hom)
        ((stillIso true 0).hom ≫ recutNegativePath.hom))
  /-- Master Theorem 2: All eight individual tetrahedron bands commute between word and recut
  presentations up to `stillIso` conjugation and chain homotopy in both directions. -/
  stepwiseBridge : ∀ (side : Bool) (step : Fin 4),
    Cx.Homotopic (band (P := P) (k := k) side step).hom (recutStepOnWords side step).hom ∧
      Cx.Homotopic (band (P := P) (k := k) side step).inv (recutStepOnWords side step).inv ∧
      Cx.Homotopic ((band (P := P) (k := k) side step).hom ≫ (stillIso side step.succ).hom)
        ((stillIso side step.castSucc).hom ≫ (recutStep side step).hom)
  /-- Master Theorem 3: Outer endpoint-exchange bridge between `MM10Word` and `MM10Recut`. -/
  endpointBridge :
    let initWord := exchangeStep (P := P) (k := k)
      [] [(1, false), (0, false), (2, true), (1, false)] true false (by decide) (by decide)
    let termWord := exchangeStep (P := P) (k := k)
      [(1, false), (0, true), (2, false), (1, false)] [] false true (by decide) (by decide)
    Cx.Homotopic (initWord.hom ≫ (stillIso false 0).hom)
        ((stillIso true 0).hom ≫ initialEndIso.inv) ∧
      Cx.Homotopic (termWord.hom ≫ (stillIso true 4).hom)
        ((stillIso false 4).hom ≫ terminalEndIso.hom)
  /-- Master Theorem 4: Arbitrary four-strand `DiagramContext` placement invariance. -/
  contextInvariance : ∀ {D : Type} (H : DiagramContext P k (Fin 4) D),
    Cx.Homotopic (H.mapHEquiv (positiveSide (P := P) (k := k))).hom
        (H.mapHEquiv negativeSide).hom ∧
      Cx.Homotopic (H.mapHEquiv (positiveSide (P := P) (k := k))).inv
        (H.mapHEquiv negativeSide).inv ∧
      Cx.Homotopic (H.mapHEquiv (recutPositivePath (P := P) (k := k))).hom
        (H.mapHEquiv recutNegativePath).hom ∧
      Cx.Homotopic (H.mapHEquiv (recutPositivePath (P := P) (k := k))).inv
        (H.mapHEquiv recutNegativePath).inv

/-- Canonical inhabitant of the master `MM10TetrahedronRecutPackage`. -/
def mm10TetrahedronRecutPackage [Nontrivial R] (hinj : Function.Injective (algebraMap k R)) :
    MM10TetrahedronRecutPackage P k hinj where
  coreWordDisk := mm10CoreWordDiskPackage
  matchingCatalog := mm10MatchingCatalog
  mixedCutCatalog := mm10MixedCutCatalog
  stackTripleRecut := mm10StackTripleRecutPackage
  fullRecutPath := mm10FullRecutPathPackage
  throughRigidity := mm10ThroughTestRigidityPackage hinj
  fourWayHomotopy := mm10_four_way_homotopy hinj
  stepwiseBridge := fun side step => mm10_step_bridge side step hinj
  endpointBridge := mm10_endpoint_exchange_bridge hinj
  contextInvariance := fun H => mm10_context_placement H hinj

end MasterTetrahedronAssembly

end ExoticS4.Gl2.Tangle.Movie.MM10TetrahedronRecutAssembly
