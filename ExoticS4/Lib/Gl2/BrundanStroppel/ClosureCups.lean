module

public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureWeights
public import ExoticS4.Lib.Gl2.BrundanStroppel.WeightOrder

/-!
# The cup matching of a padded Brundan–Stroppel weight

The prefix inequalities imply that greedy pairing leaves no rays. We use the
actual matching of the padded weight in Brundan–Stroppel I, (4.4)–(4.5),
for the comparison in X 3984–3996.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

variable {m : ℕ}

private theorem mate_mem_iff {a : CupDiagram m} {w : Weight m} (hw : a.Oriented w)
    {i : Fin (2 * m)} (hi : a.mate i ≠ i) :
    a.mate i ∈ w.val ↔ i ∉ w.val := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hleft : a.mate i < a.mate (a.mate i) := by
      rw [a.invol]
      exact h
    have hlabels := hw.1 _ hleft
    change a.mate i ∈ w.val ↔ a.mate (a.mate i) ∉ w.val at hlabels
    rwa [a.invol] at hlabels
  · simpa only [not_not] using (not_congr (hw.1 _ h)).symm

private theorem cups_no_up_ray_of_prefix_balance (w : Weight m)
    (hbalance : ∀ n : ℕ, (w.valᶜ.filter (fun i => i.val < n)).card ≤
      (w.val.filter (fun i => i.val < n)).card)
    {i : Fin (2 * m)} (hup : i ∉ w.val) (hray : (cups w).mate i = i) : False := by
  let a := cups w
  let down := w.val.filter (fun j => j.val < i.val + 1)
  let up := w.valᶜ.filter (fun j => j.val < i.val + 1)
  let e := (a.invol.toPerm a.mate).toEmbedding
  have hsubset : down.map e ⊆ up.erase i := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨hkw, hki⟩ := Finset.mem_filter.1 hk
    have hlt : k < i := lt_of_le_of_ne (Nat.le_of_lt_succ hki) (ne_of_mem_of_not_mem hkw hup)
    have hn : a.mate k ≠ k := fun hf => hup ((cups_oriented w).2 _ _ hf hray hlt hkw)
    have hne : a.mate k ≠ i := fun heq => hlt.ne (a.invol.injective (heq.trans hray.symm))
    have hle : a.mate k ≤ i := le_of_not_gt fun h => (a.nested k i hlt h).2.2 hray
    exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2
      ⟨Finset.mem_compl.2 (mt (mate_mem_iff (cups_oriented w) hn).1 (not_not_intro hkw)),
        Nat.lt_succ_of_le hle⟩⟩
  have hi : i ∈ up := Finset.mem_filter.2 ⟨Finset.mem_compl.2 hup, Nat.lt_succ_self _⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_map] at hc
  have he := Finset.card_erase_add_one hi
  have hb := hbalance (i.val + 1)
  change up.card ≤ down.card at hb
  omega

/-- With nonnegative prefix counts, the greedy cup diagram is a matching. -/
theorem cups_no_ray_of_prefix_balance (w : Weight m)
    (hbalance : ∀ n : ℕ, (w.valᶜ.filter (fun i => i.val < n)).card ≤
      (w.val.filter (fun i => i.val < n)).card) (i : Fin (2 * m)) :
    (cups w).mate i ≠ i := by
  intro hi
  have hu (j : Fin (2 * m)) (hj : j ∉ w.val) : (cups w).mate j ≠ j :=
    cups_no_up_ray_of_prefix_balance w hbalance hj
  let a := cups w
  let e := (a.invol.toPerm a.mate).toEmbedding
  have hsub : w.valᶜ.map e ⊆ w.val := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
    exact (mate_mem_iff (cups_oriented w) (hu k (Finset.mem_compl.1 hk))).2 (Finset.mem_compl.1 hk)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_map, w.card_ups, w.property])
  obtain ⟨j, hj, hjm⟩ := Finset.mem_map.1 (show i ∈ w.valᶜ.map e from
    heq.symm ▸ Classical.byContradiction fun hh => hu i hh hi)
  have hji : j = i := a.invol.injective (hjm.trans hi.symm)
  exact hu i (hji ▸ Finset.mem_compl.1 hj) hi

namespace Weight

/-- The padded weight gives a noncrossing matching on twice as many feet
(Brundan–Stroppel I, (4.4)–(4.5)). -/
def closure (w : Weight m) : Matching (2 * m) where
  σ := (cups w.pad).invol.toPerm (cups w.pad).mate
  invol := (cups w.pad).invol
  noFix := cups_no_ray_of_prefix_balance w.pad w.pad_prefix_balance
  noncrossing i j hi hj := ⟨((cups w.pad).nested i j hi hj).1,
    ((cups w.pad).nested i j hi hj).2.1⟩

@[simp] theorem ofMatching_closure (w : Weight m) :
    CupDiagram.ofMatching w.closure = cups w.pad := by
  apply CupDiagram.ext
  unfold closure CupDiagram.ofMatching
  rfl

/-- The closed matching has precisely the padded weight as its canonical label. -/
theorem cupWeight_closure (w : Weight m) : cupWeight w.closure = w.pad := by
  have hor : (CupDiagram.ofMatching w.closure).Oriented w.pad := by
    rw [ofMatching_closure]
    exact cups_oriented w.pad
  have hd : (CupDiagram.ofMatching w.closure).degree w.pad = 0 := by
    rw [ofMatching_closure]
    exact cups_degree_zero w.pad
  exact (CupDiagram.ofMatching w.closure).weight_eq_of_degree_zero
    (CupDiagram.oriented_cupWeight _) hor (CupDiagram.degree_cupWeight _) hd

theorem closure_injective : Function.Injective (closure (m := m)) := by
  intro w v h
  apply pad_injective
  simpa only [cupWeight_closure] using congrArg cupWeight h

private theorem middleFoot_lt_iff {i j : Fin (2 * m)} : middleFoot m i < middleFoot m j ↔ i < j :=
  Nat.add_lt_add_iff_left

private theorem pad_mate_of_lt (w : Weight m) {i : Fin (2 * m)}
    (hi : i < (cups w).mate i) :
    (cups w.pad).mate (middleFoot m i) = middleFoot m ((cups w).mate i) := by
  let a := cups w
  let q := cups w.pad
  change i < a.mate i at hi
  change q.mate (middleFoot m i) = middleFoot m (a.mate i)
  generalize hn : (a.mate i).val - i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let j := a.mate i
    have hji : a.mate j = i := a.invol i
    have hiw := a.down_of_left_of_degree_zero (cups_degree_zero w) hi
    have hjw := (cups_oriented w).1 i hi |>.1 hiw
    have inner (k) (hik : i < k) (hkj : k < j) :
        q.mate (middleFoot m k) = middleFoot m (a.mate k) := by
      obtain ⟨hikl, hlkj, hlk⟩ := a.nested i k hik hkj
      rcases lt_or_gt_of_ne hlk with h | h
      · have hinv : a.mate (a.mate k) = k := a.invol k
        have hleft : a.mate k < a.mate (a.mate k) := hinv.symm ▸ h
        have hs : (a.mate (a.mate k)).val - (a.mate k).val < n := by
          rw [hinv, ← hn]
          change k.val - (a.mate k).val < j.val - i.val
          omega
        have hq := congrArg q.mate (ih _ hs hleft rfl)
        rw [q.invol, hinv] at hq
        exact hq.symm
      · have hs : (a.mate k).val - k.val < n := by
          rw [← hn]
          change (a.mate k).val - k.val < j.val - i.val
          omega
        exact ih _ hs h rfl
    have avoids_interior {x : Fin (2 * (2 * m))}
        (hix : middleFoot m i < x) (hxj : x < middleFoot m j) :
        q.mate (middleFoot m i) ≠ x ∧ q.mate (middleFoot m j) ≠ x := by
      have hmin : m ≤ x.val := by
        have h := (Fin.lt_def.mp hix)
        rw [val_middleFoot] at h
        omega
      have hmax : x.val < 3 * m := by
        have h := (Fin.lt_def.mp hxj)
        rw [val_middleFoot] at h
        omega
      obtain ⟨k, rfl⟩ := middleFoot_surj hmin hmax
      have hik := middleFoot_lt_iff.1 hix
      have hkj := middleFoot_lt_iff.1 hxj
      obtain ⟨h1, h2, _⟩ := a.nested i k hik hkj
      have hqk := inner k hik hkj
      exact ⟨fun h => h1.ne ((middleFoot m).injective (hqk.symm.trans (h ▸ q.invol _))).symm,
        fun h => h2.ne ((middleFoot m).injective (hqk.symm.trans (h ▸ q.invol _)))⟩
    have hqnf := cups_no_ray_of_prefix_balance w.pad w.pad_prefix_balance
    have hleft : middleFoot m i < q.mate (middleFoot m i) := by
      apply lt_of_le_of_ne _ (hqnf _).symm
      by_contra h
      have hg : q.mate (middleFoot m i) < q.mate (q.mate (middleFoot m i)) := by
        rw [q.invol]
        exact lt_of_not_ge h
      have hup := (cups_oriented w.pad).1 _ hg |>.1
        (q.down_of_left_of_degree_zero (cups_degree_zero w.pad) hg)
      change q.mate (q.mate (middleFoot m i)) ∉ w.pad.val at hup
      rw [q.invol] at hup
      exact hup ((middleFoot_mem_pad w i).2 hiw)
    have hright : q.mate (middleFoot m j) < middleFoot m j := by
      apply lt_of_le_of_ne _ (hqnf _)
      by_contra h
      exact hjw ((middleFoot_mem_pad w j).1
        (q.down_of_left_of_degree_zero (cups_degree_zero w.pad) (lt_of_not_ge h)))
    by_contra h
    have hfar : middleFoot m j < q.mate (middleFoot m i) :=
      lt_of_le_of_ne (le_of_not_gt fun hs => (avoids_interior hleft hs).1 rfl) (Ne.symm h)
    have hback : q.mate (middleFoot m j) < middleFoot m i := by
      apply lt_of_le_of_ne (le_of_not_gt fun hs => (avoids_interior hs hright).2 rfl)
      intro he
      exact h (q.invol.injective (he.trans (q.invol _).symm)).symm
    exact hback.not_gt (q.nested _ _ (middleFoot_lt_iff.2 hi) hfar).1

/-- Every original cup remains paired after padding. -/
theorem pad_mate_of_ne (w : Weight m) {i : Fin (2 * m)} (hi : (cups w).mate i ≠ i) :
    (cups w.pad).mate (middleFoot m i) = middleFoot m ((cups w).mate i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hleft : (cups w).mate i < (cups w).mate ((cups w).mate i) := by
      rw [(cups w).invol]
      exact h
    have hp := pad_mate_of_lt w hleft
    change (cups w.pad).mate (middleFoot m ((cups w).mate i)) =
      middleFoot m ((cups w).mate ((cups w).mate i)) at hp
    rw [(cups w).invol] at hp
    have hq := congrArg (cups w.pad).mate hp
    change (cups w.pad).mate ((cups w.pad).mate (middleFoot m ((cups w).mate i))) =
      (cups w.pad).mate (middleFoot m i) at hq
    rw [(cups w.pad).invol] at hq
    exact hq.symm
  · exact pad_mate_of_lt w h

private theorem no_new_middle_cup (w : Weight m) {i j : Fin (2 * m)} (hij : i < j)
    (hi : (cups w).mate i = i) (hj : (cups w).mate j = j)
    (h : (cups w.pad).mate (middleFoot m i) = middleFoot m j) : False := by
  have hl : middleFoot m i < (cups w.pad).mate (middleFoot m i) := h.symm ▸ middleFoot_lt_iff.2 hij
  have hd := (cups w.pad).down_of_left_of_degree_zero (cups_degree_zero w.pad) hl
  have hu := (cups_oriented w.pad).1 _ hl |>.1 hd
  rw [h, middleFoot_mem_pad] at hu
  exact hu ((cups_oriented w).2 i j hi hj hij ((middleFoot_mem_pad w i).1 hd))

/-- Padding introduces no cup between two vertices of the original weight. -/
theorem mate_eq_of_pad_mate_eq (w : Weight m) {i j : Fin (2 * m)}
    (h : (cups w.pad).mate (middleFoot m i) = middleFoot m j) : (cups w).mate i = j := by
  by_cases hi : (cups w).mate i = i
  · exfalso
    have hswap : (cups w.pad).mate (middleFoot m j) = middleFoot m i := by
      rw [← h, (cups w.pad).invol]
    have hj : (cups w).mate j = j := by
      by_contra hn
      have he := (middleFoot m).injective ((pad_mate_of_ne w hn).symm.trans hswap)
      have hji := (cups w).invol.injective (he.trans hi.symm)
      exact hn (by simpa only [hji] using hi)
    rcases lt_trichotomy i j with hij | hij | hij
    · exact no_new_middle_cup w hij hi hj h
    · exact cups_no_ray_of_prefix_balance w.pad w.pad_prefix_balance _ (hij ▸ h)
    · exact no_new_middle_cup w hij hj hi hswap
  · exact (middleFoot m).injective ((pad_mate_of_ne w hi).symm.trans h)

private theorem pad_mem_iff_of_outside {u v : Weight m} {x : Fin (2 * (2 * m))}
    (hx : x ∉ Set.range (middleFoot m)) : x ∈ u.pad.val ↔ x ∈ v.pad.val := by
  have hnot (w : Weight m) : x ∉ w.val.map (middleFoot m) := fun h =>
    hx (let ⟨j, _, hj⟩ := Finset.mem_map.1 h; ⟨j, hj⟩)
  simp only [mem_pad, hnot, or_false]

private theorem pad_mem_iff_of_mate_outside {u v : Weight m} (hv : (cups u).Oriented v)
    {x : Fin (2 * (2 * m))} (hx : (cups u.pad).mate x ∉ Set.range (middleFoot m)) :
    x ∈ u.pad.val ↔ x ∈ v.pad.val := by
  by_cases h : x ∈ Set.range (middleFoot m)
  · obtain ⟨i, rfl⟩ := h
    have hi : (cups u).mate i = i := by
      by_contra hn
      exact hx ⟨_, (pad_mate_of_ne u hn).symm⟩
    simpa only [middleFoot_mem_pad] using (CupDiagram.mem_iff_of_ray u v hv i hi).symm
  · exact pad_mem_iff_of_outside h

/-- Orientation on the original cups and ordered rays is equivalent to orientation
after padding (Brundan–Stroppel I, §4, preceding Lemma 4.2). -/
theorem pad_oriented_iff (u v : Weight m) :
    (cups u.pad).Oriented v.pad ↔ (cups u).Oriented v := by
  let q := cups u.pad
  have hn := cups_no_ray_of_prefix_balance u.pad u.pad_prefix_balance
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro i hi
      have hm : q.mate (middleFoot m i) = middleFoot m ((cups u).mate i) :=
        pad_mate_of_lt u hi
      have hl : middleFoot m i < q.mate (middleFoot m i) :=
        hm.symm ▸ middleFoot_lt_iff.2 hi
      have h := hv.1 _ hl
      change middleFoot m i ∈ v.pad.val ↔ q.mate (middleFoot m i) ∉ v.pad.val at h
      rw [hm, middleFoot_mem_pad, middleFoot_mem_pad] at h
      exact h
    · have ray_eq (i) (hi : (cups u).mate i = i) : i ∈ v.val ↔ i ∈ u.val := by
        have hne : q.mate (middleFoot m i) ≠ middleFoot m i := hn _
        have hout : q.mate (middleFoot m i) ∉ Set.range (middleFoot m) := by
          rintro ⟨j, hj⟩
          have h := mate_eq_of_pad_mate_eq u hj.symm
          exact hne (by rw [← h, hi] at hj; exact hj.symm)
        have hv' := mate_mem_iff hv hne
        have hu' := mate_mem_iff (cups_oriented u.pad) hne
        have he : q.mate (middleFoot m i) ∈ u.pad.val ↔ q.mate (middleFoot m i) ∈ v.pad.val :=
          pad_mem_iff_of_outside hout
        rw [middleFoot_mem_pad] at hv' hu'
        tauto
      intro i j hi hj hij hiv
      exact (ray_eq j hj).2 ((cups_oriented u).2 i j hi hj hij ((ray_eq i hi).1 hiv))
  · intro hv
    refine ⟨fun x hx => ?_, fun i _ hi => (hn i hi).elim⟩
    change x ∈ v.pad.val ↔ q.mate x ∉ v.pad.val
    by_cases hxcore : x ∈ Set.range (middleFoot m)
    · obtain ⟨i, rfl⟩ := hxcore
      by_cases hycore : q.mate (middleFoot m i) ∈ Set.range (middleFoot m)
      · obtain ⟨j, hj⟩ := hycore
        have hp := mate_eq_of_pad_mate_eq u hj.symm
        have hi : i < (cups u).mate i := by
          rw [hp]
          exact middleFoot_lt_iff.1 (hj.symm ▸ hx)
        simpa only [← hj, middleFoot_mem_pad, hp] using hv.1 _ hi
      · exact (pad_mem_iff_of_mate_outside hv hycore).symm.trans
          (((cups_oriented u.pad).1 _ hx).trans (not_congr (pad_mem_iff_of_outside hycore)))
    · have hout : q.mate (q.mate x) ∉ Set.range (middleFoot m) := by rwa [q.invol]
      exact (pad_mem_iff_of_outside hxcore).symm.trans
        (((cups_oriented u.pad).1 _ hx).trans (not_congr (pad_mem_iff_of_mate_outside hv hout)))

/-- The closure adds only anticlockwise cups, so it preserves the degree of an
oriented cup diagram (Brundan–Stroppel I, Lemma 4.2). -/
theorem pad_degree {u v : Weight m} (h : (cups u).Oriented v) :
    (cups u.pad).degree v.pad = (cups u).degree v := by
  classical
  let q := cups u.pad
  let a := cups u
  let original := Finset.univ.filter fun i => i < a.mate i ∧ i ∉ v.val
  let closed := Finset.univ.filter fun i => i < q.mate i ∧ i ∉ v.pad.val
  have he : closed = original.map (middleFoot m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, hlt, hup⟩ := Finset.mem_filter.1 hx
      have hdown : q.mate x ∈ v.pad.val := by
        by_contra hn
        exact hup (((pad_oriented_iff u v).2 h).1 _ hlt |>.2 hn)
      have hlo : m ≤ x.val := Nat.le_of_not_gt fun hn => hup (v.mem_pad_of_lt hn)
      have hhi : (q.mate x).val < 3 * m := lt_of_mem_pad hdown
      obtain ⟨i, rfl⟩ := middleFoot_surj hlo (Nat.lt_trans (Fin.lt_def.mp hlt) hhi)
      obtain ⟨j, hj⟩ := middleFoot_surj (hlo.trans (Nat.le_of_lt (Fin.lt_def.mp hlt))) hhi
      have hp : a.mate i = j := mate_eq_of_pad_mate_eq u hj.symm
      have hl : i < a.mate i := by
        rw [hp]
        exact middleFoot_lt_iff.1 (hj.symm ▸ hlt)
      exact Finset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl,
        fun hi => hup ((middleFoot_mem_pad v i).2 hi)⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨_, hil, hiu⟩ := Finset.mem_filter.1 hi
      have hp : q.mate (middleFoot m i) = middleFoot m (a.mate i) := pad_mate_of_lt u hil
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_univ _, ?_, fun hv => hiu ((middleFoot_mem_pad v i).1 hv)⟩
      rw [hp]
      exact middleFoot_lt_iff.2 hil
  change closed.card = original.card
  rw [he, Finset.card_map]

end Weight

/-- Close the two outer diagrams and their common middle weight
(Brundan–Stroppel I, (4.7), X 3984–3996). -/
def closeDiagram {a b : Weight m} (d : ExtendedHomDiagram a b) :
    HomDiagram (.ofMatching a.closure) (.ofMatching b.closure) :=
  ⟨d.val.pad, by simpa only [Weight.ofMatching_closure]
      using (Weight.pad_oriented_iff a d.val).2 d.property.1,
    by simpa only [Weight.ofMatching_closure]
      using (Weight.pad_oriented_iff b d.val).2 d.property.2⟩

@[simp] theorem closeDiagram_weight {a b : Weight m} (d : ExtendedHomDiagram a b) :
    (closeDiagram d).val = d.val.pad := by
  unfold closeDiagram
  rfl

/-- Closure preserves the total degree, including for diagrams with rays. -/
theorem closeDiagram_degree {a b : Weight m} (d : ExtendedHomDiagram a b) :
    (closeDiagram d).degree = d.degree := by
  simp only [HomDiagram.degree, closeDiagram_weight, Weight.ofMatching_closure,
    Weight.pad_degree d.property.1, Weight.pad_degree d.property.2]

private def openDiagram {a b : Weight m}
    (d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure))
    (w : Weight m) (hw : w.pad = d.val) : ExtendedHomDiagram a b :=
  ⟨w, (Weight.pad_oriented_iff a w).1 (by
      rw [hw, ← Weight.ofMatching_closure]; exact d.property.1),
    (Weight.pad_oriented_iff b w).1 (by
      rw [hw, ← Weight.ofMatching_closure]; exact d.property.2)⟩

/-- The extended-block basis is exactly the closed basis with a padded middle label.
The forward map preserves degree by `closeDiagram_degree`
(Brundan–Stroppel I, Lemma 4.2). -/
def closureDiagramEquiv (a b : Weight m) :
    ExtendedHomDiagram a b ≃
      {d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure) //
        d.val ∈ Set.range (Weight.pad (m := m))} where
  toFun d := ⟨closeDiagram d, ⟨d.val, (closeDiagram_weight d).symm⟩⟩
  invFun d := openDiagram d.val (Classical.choose d.property) (Classical.choose_spec d.property)
  left_inv d := by
    apply Subtype.ext
    unfold openDiagram
    apply Weight.pad_injective
    exact (Classical.choose_spec
      (show (closeDiagram d).val ∈ Set.range (Weight.pad (m := m)) from
        ⟨d.val, (closeDiagram_weight d).symm⟩)).trans (closeDiagram_weight d)
  right_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    rw [closeDiagram_weight]
    unfold openDiagram
    exact Classical.choose_spec d.property

end ExoticS4.Gl2.BrundanStroppel
