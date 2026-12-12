/- The RIII moves of the sweep for a braid word. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepMove

/-!
# The RIII moves of the sweep for a braid word

In the sweep (MWW (3.1), lines 410–441) the moving strand crosses the strands of a braid. Each braid
crossing is carried through the row of external crossings by one RIII move, after it has been moved
past the external crossings on other strands. The composites of the front and of the back RIII maps
are filtered and agree in equal external degree, up to the signs of the turnbacks at every second
external crossing (MWW Corollary 3.14, lines 695–701).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- Front and back RIII maps from `212` to `121` which are filtered (MWW Lemma 3.12) and agree on
the parallel resolution. The internal crossing has the sign `r`. -/
structure UprightMaps (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (r : Bool) where
  /-- The front map. -/
  front : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex
  /-- The back map. -/
  back : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex
  front_filtered : Filtered
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) front.f
  back_filtered : Filtered
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) back.f
  parallel : sweepResolutionEntry true r front ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r back ((false, false), false) ((false, false), false)

/-- Front and back RIII maps from `121` to `212` which are filtered and agree on the parallel
resolution. -/
structure TurnedMaps (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (r : Bool) where
  /-- The front map. -/
  front : (signedWord (P := P) (k := k) true r true true).complex ⟶
    (signedWord false true true r).complex
  /-- The back map. -/
  back : (signedWord (P := P) (k := k) true r false false).complex ⟶
    (signedWord false false false r).complex
  front_filtered : Filtered
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) front.f
  back_filtered : Filtered
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) back.f
  parallel : reverseEntry true r front ((false, false), false) ((false, false), false) =
    reverseEntry false r back ((false, false), false) ((false, false), false)

section Letters
variable {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}

/-- A crossing with its strands in the other order. -/
def SweepLetter.flip (x : SweepLetter C) : SweepLetter C := ⟨x.snd, x.fst, x.ne.symm, x.kind⟩

/-- A crossing does not depend on the order of its strands. -/
def flipIso (x : SweepLetter C) :
    SweepIso (P := P) (k := k) x.change x.flip.change x.weight x.flip.weight :=
  match x with
  | ⟨_, _, h, .external c⟩ => ⟨(crossingOrder h true).iso, (crossingOrder h false).iso,
      crossingOrder_sameEntries h,
      (crossingOrder_preserves h true).label (CrossingKind.external c).weight⟩
  | ⟨_, _, h, .internal r⟩ => ⟨(crossingOrder h r).iso, (crossingOrder h r).iso, rfl,
      (crossingOrder_preserves h r).label (CrossingKind.internal r).weight⟩

/-- Changing the order of the strands of the first crossing of a word. -/
def SweepMap.flip (x : SweepLetter C) (w : List (SweepLetter C)) :
    SweepMap s P k (x :: w) (x.flip :: w) :=
  ⟨_, _, (flipIso x).agreement.above s (wordMatch s w) (wordWeight s w)⟩

variable (f : Fin 3 ↪ C)

/-- Three strands and the remaining ones. -/
def threeSplit : C ≃ Fin 3 ⊕ {c // ¬ c ∈ Set.range f} :=
  haveI : DecidablePred (· ∈ Set.range f) := fun _ => Fintype.decidableExistsFintype
  ((sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.sumCompl _)).symm

omit [Fintype C] in
theorem threeSplit_sides (q : Fin 3 → Bool) (h : ∀ i, s (f i) = q i) :
    Sum.elim q (s ∘ (threeSplit f).symm ∘ Sum.inr) ∘ threeSplit f = s := funext fun c => by
  obtain ⟨c, rfl⟩ := (threeSplit f).symm.surjective c
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  rcases c with c | c
  · exact (h c).symm
  · rfl

/-- Three different strands. -/
def tripleStrands {a b c : C} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ C :=
  ⟨![a, b, c], fun i j h => by
    fin_cases i <;> fin_cases j
    exacts [rfl, (hab h).elim, (hac h).elim, (hab h.symm).elim, rfl, (hbc h).elim,
      (hac h.symm).elim, (hbc h.symm).elim, rfl]⟩

/-- **The RIII move of three neighbouring strands** `u`, `v`, `w` in a word. The sides of the
strands alternate. The external crossings are those of the moving strand with two strands of the
braid. -/
def SweepMap.move (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r) {u v w : C}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hv : s v = !s u) (hw : s w = s u) (c r : Bool)
    (l : List (SweepLetter C)) :
    SweepMap s P k
      (⟨u, v, huv, .external c⟩ :: ⟨v, w, hvw, .external !c⟩ :: ⟨u, v, huv, .internal r⟩ :: l)
      (⟨v, w, hvw, .internal r⟩ :: ⟨u, v, huv, .external c⟩ :: ⟨v, w, hvw, .external !c⟩ :: l) :=
  let m : SweepMap s P k
      (⟨u, v, huv, .external c⟩ :: ⟨w, v, hvw.symm, .external !c⟩ ::
        ⟨u, v, huv, .internal r⟩ :: l)
      (⟨w, v, hvw.symm, .internal r⟩ :: ⟨u, v, huv, .external c⟩ ::
        ⟨w, v, hvw.symm, .external !c⟩ :: l) :=
    if hu : s u = true then
      let f := tripleStrands huw.symm hvw.symm huv
      have hs := threeSplit_sides (s := s) f localTop fun i => by
        fin_cases i
        exacts [hw.trans hu, hu, hv.trans (congrArg _ hu)]
      hs ▸ SweepMap.upright (threeSplit f) _ (U r).front_filtered (U r).back_filtered
          (U r).parallel c l
    else
      let f := tripleStrands huw huv hvw.symm
      have hu : s u = false := Bool.eq_false_iff.mpr hu
      have hs := threeSplit_sides (s := s) f (fun c => !localTop c) fun i => by
        fin_cases i
        exacts [hu, hw.trans hu, hv.trans (congrArg _ hu)]
      hs ▸ SweepMap.turned (threeSplit f) _ (V r).front_filtered (V r).back_filtered
          (V r).parallel c l
  ((SweepMap.flip ⟨v, w, hvw, .external !c⟩ _).cons _).comp (m.comp
    ((SweepMap.flip ⟨w, v, hvw.symm, .internal r⟩ _).comp
      (((SweepMap.flip ⟨w, v, hvw.symm, .external !c⟩ l).cons _).cons _)))

end Letters

section Braid
variable {n : ℕ}

/-- The crossing of the strands `i` and `i + 1`. The strands are numbered from the right. -/
def neighbours (i : Fin (n + 1)) (κ : CrossingKind) : SweepLetter (Fin (n + 2)) :=
  ⟨i.castSucc, i.succ, (Fin.castSucc_lt_succ).ne, κ⟩

/-- Crossings of neighbouring strands are disjoint if their positions are not neighbouring. -/
theorem neighbours_disjoint {i j : Fin (n + 1)} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (κ κ' : CrossingKind) : (neighbours i κ).Disjoint (neighbours j κ') := by
  constructor <;> simp only [neighbours, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;>
    omega

/-- The sides of the strands alternate along the row (MWW lines 446–495). -/
def alternatingSides (o : Bool) (i : Fin (n + 2)) : Bool := o ^^ i.val.bodd

/-- The external crossings of the moving strand with the `n + 1` strands of the braid, from top to
bottom. Every second crossing is counted. -/
def externalCrossing (c : Bool) (i : Fin (n + 1)) : SweepLetter (Fin (n + 2)) :=
  neighbours i (.external (c ^^ i.val.bodd))

/-- The row of external crossings. -/
def externalRow (n : ℕ) (c : Bool) : List (SweepLetter (Fin (n + 2))) :=
  (List.finRange (n + 1)).map (externalCrossing c)

/-- The external crossings before and after the two at `a` and `a + 1`. -/
theorem externalRow_split (c : Bool) (a : Fin n) : externalRow n c =
    ((List.finRange (n + 1)).take a).map (externalCrossing c) ++
      externalCrossing c a.castSucc :: externalCrossing c a.succ ::
        ((List.finRange (n + 1)).drop (a + 2)).map (externalCrossing c) := by
  have h : List.finRange (n + 1) = (List.finRange (n + 1)).take a ++
      a.castSucc :: a.succ :: (List.finRange (n + 1)).drop (a + 2) := by
    conv_lhs => rw [← List.take_append_drop a (List.finRange (n + 1))]
    rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp)]
    simp [Fin.ext_iff]
  conv_lhs => rw [externalRow, h]
  simp

theorem mem_take_finRange {m a : ℕ} {i : Fin m} (h : i ∈ (List.finRange m).take a) : i.val < a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp at hj ⊢
  omega

theorem mem_drop_finRange {m a : ℕ} {i : Fin m} (h : i ∈ (List.finRange m).drop a) : a ≤ i.val := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  simp

variable (U : ∀ r, UprightMaps P k r) (V : ∀ r, TurnedMaps P k r) (o c : Bool)

/-- A braid crossing is carried through the row of external crossings. -/
def SweepMap.throughRow (a : Fin n) (r : Bool) (l : List (SweepLetter (Fin (n + 2)))) :
    SweepMap (alternatingSides o) P k (externalRow n c ++ neighbours a.castSucc (.internal r) :: l)
      (neighbours a.succ (.internal r) :: (externalRow n c ++ l)) := by
  let u := ((List.finRange (n + 1)).take a).map (externalCrossing c)
  let v := ((List.finRange (n + 1)).drop (a + 2)).map (externalCrossing c)
  let x := externalCrossing c a.castSucc
  let y := externalCrossing c a.succ
  let z := neighbours a.castSucc (.internal r)
  let z' := neighbours a.succ (.internal r)
  have hv : ∀ t ∈ v, z.Disjoint t := fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact neighbours_disjoint (.inl (Nat.lt_of_succ_le (mem_drop_finRange hi))) _ _
  have hu : ∀ t ∈ u, z'.Disjoint t := fun t ht => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact neighbours_disjoint (.inr (by simpa using mem_take_finRange hi)) _ _
  have hy : y = neighbours a.succ (.external !(c ^^ a.val.bodd)) := by
    simp [y, externalCrossing]
  let m₁ : SweepMap (alternatingSides o) P k (u ++ x :: y :: (v ++ z :: l))
      (u ++ x :: y :: z :: (v ++ l)) := .append u (((SweepMap.slideUp z v hv l).cons y).cons x)
  let m₂ : SweepMap (alternatingSides o) P k (u ++ x :: y :: z :: (v ++ l))
      (u ++ z' :: x :: y :: (v ++ l)) := .append u (hy ▸ SweepMap.move U V
        (u := a.castSucc.castSucc) (v := a.succ.castSucc) (w := a.succ.succ) _ _
        (by simp [Fin.ext_iff]; omega) (by simp [alternatingSides])
        (by simp [alternatingSides]) _ r _)
  let m₃ := SweepMap.slideUp (s := alternatingSides o) (P := P) (k := k) z' u hu
    (x :: y :: (v ++ l))
  have e (l) : externalRow n c ++ l = u ++ x :: y :: (v ++ l) := by
    rw [externalRow_split c a]
    simp [u, v, x, y]
  rw [e, e]
  exact m₁.comp (m₂.comp m₃)

/-- The crossings of a braid word on the strands to the right of position `n + 1`, before the
moving strand has passed. The second entry is the sign. -/
def braidBefore (β : List (Fin n × Bool)) : List (SweepLetter (Fin (n + 2))) :=
  β.map fun a => neighbours a.1.castSucc (.internal a.2)

/-- The crossings of the braid word after the moving strand has passed. -/
def braidAfter (β : List (Fin n × Bool)) : List (SweepLetter (Fin (n + 2))) :=
  β.map fun a => neighbours a.1.succ (.internal a.2)

/-- **MWW Corollary 3.14** (lines 695–701), for a braid word: the composite RIII maps which carry a
braid through the row of external crossings. -/
def SweepMap.throughBraid : (β : List (Fin n × Bool)) →
    SweepMap (alternatingSides o) P k (externalRow n c ++ braidBefore β)
      (braidAfter β ++ externalRow n c)
  | [] => by
    rw [braidBefore, braidAfter, List.map_nil, List.map_nil, List.append_nil, List.nil_append]
    exact .id _
  | a :: β => (SweepMap.throughRow U V o c a.1 a.2 (braidBefore β)).comp
      ((throughBraid β).cons (neighbours a.1.succ (.internal a.2)))

end Braid

end ExoticS4.Gl2.Tangle.SweepAround
