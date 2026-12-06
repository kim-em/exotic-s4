module

public import ExoticS4.Lib.Gl2.BrundanStroppel.Diagrams

/-!
# Greedy pairing on the vertices of a Brundan–Stroppel weight

An adjacent down–up pair can be removed without crossing any remaining cup.
The finite recursion supplies cups and rays for the extended block, including weights
outside the all-cup sector (Brundan–Stroppel I, §2 and X 3984–3988).
-/

public section

namespace ExoticS4.Gl2.BrundanStroppel

variable {m : ℕ}

private abbrev Foot (m : ℕ) := Fin (2 * m)

private def Adjacent (live : Finset (Foot m)) (i j : Foot m) : Prop :=
  ∀ x ∈ live, i < x → ¬ x < j

open Classical in
private theorem exists_adjacent_pair (w : Weight m) (live : Finset (Foot m))
    (h : ∃ i ∈ live, ∃ j ∈ live, i < j ∧ i ∈ w.val ∧ j ∉ w.val) :
    ∃ i ∈ live, ∃ j ∈ live, i < j ∧ i ∈ w.val ∧ j ∉ w.val ∧ Adjacent live i j := by
  let closes := live.filter fun j => j ∉ w.val ∧ ∃ i ∈ live, i < j ∧ i ∈ w.val
  have hc : closes.Nonempty := by
    obtain ⟨i, hi, j, hj, hij, hiw, hjw⟩ := h
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjw, i, hi, hij, hiw⟩⟩
  let j := closes.min' hc
  obtain ⟨hj, hjw, a, ha, haj, haw⟩ := Finset.mem_filter.1 (closes.min'_mem hc)
  let opens := live.filter fun i => i < j ∧ i ∈ w.val
  have ho : opens.Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, haj, haw⟩⟩
  let i := opens.max' ho
  obtain ⟨hi, hij, hiw⟩ := Finset.mem_filter.1 (opens.max'_mem ho)
  refine ⟨i, hi, j, hj, hij, hiw, hjw, fun x hx hix hxj => ?_⟩
  by_cases hxw : x ∈ w.val
  · exact (not_le_of_gt hix) (opens.le_max' x (Finset.mem_filter.2 ⟨hx, hxj, hxw⟩))
  · exact (not_le_of_gt hxj)
      (closes.min'_le x (Finset.mem_filter.2 ⟨hx, hxw, i, hi, hix, hiw⟩))

private structure Pairing (w : Weight m) (live : Finset (Foot m)) where
  mate : Foot m → Foot m
  invol : Function.Involutive mate
  off : ∀ i, i ∉ live → mate i = i
  nested : ∀ i j, j ∈ live → i < j → j < mate i →
    i < mate j ∧ mate j < mate i ∧ mate j ≠ j
  cup_labels : ∀ i, i < mate i → i ∈ w.val ∧ mate i ∉ w.val
  ray_labels : ∀ i ∈ live, ∀ j ∈ live, mate i = i → mate j = j →
    i < j → i ∈ w.val → j ∈ w.val

private theorem Pairing.mate_mem {w : Weight m} {live : Finset (Foot m)}
    (p : Pairing w live) {i : Foot m} (hi : i ∈ live) : p.mate i ∈ live := by
  by_contra h
  exact h (((p.invol i).symm.trans (p.off (p.mate i) h)) ▸ hi)

private def Pairing.withoutCups (w : Weight m) (live : Finset (Foot m))
    (h : ¬ ∃ i ∈ live, ∃ j ∈ live, i < j ∧ i ∈ w.val ∧ j ∉ w.val) :
    Pairing w live where
  mate := id
  invol _ := rfl
  off _ _ := rfl
  nested _ _ _ hij hji := (not_lt_of_ge hij.le hji).elim
  cup_labels _ hi := (lt_irrefl _ hi).elim
  ray_labels i hi j hj _ _ hij hiw := by
    by_contra hjw
    exact h ⟨i, hi, j, hj, hij, hiw, hjw⟩

private def Pairing.addPair {w : Weight m} {live : Finset (Foot m)}
    {i j : Foot m} (hi : i ∈ live) (hj : j ∈ live) (hij : i < j)
    (hiw : i ∈ w.val) (hjw : j ∉ w.val) (gap : Adjacent live i j)
    (p : Pairing w ((live.erase i).erase j)) : Pairing w live := by
  let f := Function.update (Function.update p.mate i j) j i
  have fi : f i = j := by simp [f, hij.ne]
  have fj : f j = i := by simp [f]
  have fold {x : Foot m} (hxi : x ≠ i) (hxj : x ≠ j) : f x = p.mate x := by
    simp [f, hxi, hxj]
  have mem {x : Foot m} (hx : x ∈ live) (hxi : x ≠ i) (hxj : x ≠ j) :
      x ∈ (live.erase i).erase j := Finset.mem_erase.2 ⟨hxj, Finset.mem_erase.2 ⟨hxi, hx⟩⟩
  have mate_ne {x : Foot m} (hxi : x ≠ i) (hxj : x ≠ j) :
      p.mate x ≠ i ∧ p.mate x ≠ j := by
    have hpi : p.mate i = i := p.off i (by simp)
    have hpj : p.mate j = j := p.off j (by simp)
    exact ⟨fun he => hxi (p.invol.injective (he.trans hpi.symm)),
      fun he => hxj (p.invol.injective (he.trans hpj.symm))⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hxi : x = i
    · simp [hxi, fi, fj]
    by_cases hxj : x = j
    · simp [hxj, fi, fj]
    obtain ⟨hmi, hmj⟩ := mate_ne hxi hxj
    rw [fold hxi hxj, fold hmi hmj, p.invol]
  · intro x hx
    rw [fold (ne_of_mem_of_not_mem hi hx).symm (ne_of_mem_of_not_mem hj hx).symm]
    exact p.off x (fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  · intro x y hy hxy hyx
    by_cases hxi : x = i
    · subst x
      rw [fi] at hyx
      exact (gap y hy hxy hyx).elim
    by_cases hxj : x = j
    · subst x
      rw [fj] at hyx
      exact (not_lt_of_ge (hij.le.trans hxy.le) hyx).elim
    rw [fold hxi hxj] at hyx
    rw [fold hxi hxj]
    have hm : p.mate x ∈ live := by
      have hx : x ∈ live := by
        by_contra hx
        rw [p.off x (fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))] at hyx
        exact (not_lt_of_ge hxy.le hyx).elim
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (p.mate_mem (mem hx hxi hxj)))
    by_cases hyi : y = i
    · subst y
      rw [fi]
      exact ⟨hxy.trans hij, lt_of_le_of_ne (le_of_not_gt (gap _ hm hyx))
        (Ne.symm (mate_ne hxi hxj).2), hij.ne.symm⟩
    by_cases hyj : y = j
    · subst y
      rw [fj]
      have hx : x ∈ live := by
        by_contra hx
        rw [p.off x (fun h => hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))] at hyx
        exact (not_lt_of_ge hxy.le hyx).elim
      exact ⟨lt_of_le_of_ne (le_of_not_gt fun h => gap x hx h hxy) hxi,
        hij.trans hyx, hij.ne⟩
    rw [fold hyi hyj]
    exact p.nested x y (mem hy hyi hyj) hxy hyx
  · intro x hx
    by_cases hxi : x = i
    · simpa [hxi, fi] using And.intro hiw hjw
    by_cases hxj : x = j
    · exact (not_lt_of_ge hij.le (by simpa [hxj, fj] using hx)).elim
    rw [fold hxi hxj] at hx ⊢
    exact p.cup_labels x hx
  · intro x hx y hy hfx hfy hxy hxw
    have ray {z : Foot m} (hz : f z = z) : z ≠ i ∧ z ≠ j :=
      ⟨fun h => hij.ne.symm (by simpa [h, fi] using hz),
        fun h => hij.ne (by simpa [h, fj] using hz)⟩
    obtain ⟨hxi, hxj⟩ := ray hfx
    obtain ⟨hyi, hyj⟩ := ray hfy
    rw [fold hxi hxj] at hfx
    rw [fold hyi hyj] at hfy
    exact p.ray_labels x (mem hx hxi hxj) y (mem hy hyi hyj) hfx hfy hxy hxw

private theorem Pairing.adjacent_mates {w : Weight m} {live : Finset (Foot m)}
    (p : Pairing w live) {i j : Foot m} (hi : i ∈ live) (hj : j ∈ live)
    (hij : i < j) (hiw : i ∈ w.val) (hjw : j ∉ w.val) (gap : Adjacent live i j) :
    p.mate i = j := by
  have hpi : i ≤ p.mate i := by
    by_contra h
    have hl : p.mate i < p.mate (p.mate i) := by simpa [p.invol i] using lt_of_not_ge h
    exact ((p.cup_labels _ hl).2) (by simpa [p.invol i] using hiw)
  have hpj : p.mate j ≤ j := by
    by_contra h
    exact hjw (p.cup_labels _ (lt_of_not_ge h)).1
  by_contra hne
  by_cases fi : p.mate i = i
  · have pji : p.mate j ≠ i := fun h => hne (by rw [← h, p.invol])
    have fj : p.mate j = j := by
      apply le_antisymm hpj
      by_contra h
      have hjp := lt_of_not_ge h
      have hleft : p.mate j < i :=
        lt_of_le_of_ne (le_of_not_gt fun hip => gap _ (p.mate_mem hj) hip hjp) pji
      exact (p.nested _ i hi hleft (by rwa [p.invol])).2.2 fi
    exact hjw (p.ray_labels i hi j hj fi fj hij hiw)
  · have hlt : i < p.mate i := lt_of_le_of_ne hpi (Ne.symm fi)
    have hjp : j < p.mate i :=
      lt_of_le_of_ne (le_of_not_gt (gap _ (p.mate_mem hi) hlt)) (Ne.symm hne)
    obtain ⟨hil, _, hnj⟩ := p.nested i j hj hij hjp
    exact gap _ (p.mate_mem hj) hil (lt_of_le_of_ne hpj hnj)

private def Pairing.erasePair {w : Weight m} {live : Finset (Foot m)}
    (p : Pairing w live) {i j : Foot m} (hij : i < j) (hp : p.mate i = j) :
    Pairing w ((live.erase i).erase j) := by
  let f := Function.update (Function.update p.mate i i) j j
  have fi : f i = i := by simp [f, hij.ne]
  have fj : f j = j := by simp [f]
  have pj : p.mate j = i := by rw [← hp, p.invol]
  have fold {x : Foot m} (hxi : x ≠ i) (hxj : x ≠ j) : f x = p.mate x := by
    simp [f, hxi, hxj]
  have mate_ne {x : Foot m} (hxi : x ≠ i) (hxj : x ≠ j) :
      p.mate x ≠ i ∧ p.mate x ≠ j :=
    ⟨fun he => hxj (p.invol.injective (he.trans pj.symm)),
      fun he => hxi (p.invol.injective (he.trans hp.symm))⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hxi : x = i
    · simp [hxi, fi]
    by_cases hxj : x = j
    · simp [hxj, fj]
    obtain ⟨hmi, hmj⟩ := mate_ne hxi hxj
    rw [fold hxi hxj, fold hmi hmj, p.invol]
  · intro x hx
    by_cases hxi : x = i
    · simpa [hxi] using fi
    by_cases hxj : x = j
    · simpa [hxj] using fj
    exact (fold hxi hxj).trans (p.off x (fun hl => hx (by simp [hxi, hxj, hl])))
  · intro x y hy hxy hyx
    simp only [Finset.mem_erase] at hy
    by_cases hxi : x = i
    · exact (not_lt_of_ge hxy.le (by simpa [hxi, fi] using hyx)).elim
    by_cases hxj : x = j
    · exact (not_lt_of_ge hxy.le (by simpa [hxj, fj] using hyx)).elim
    rw [fold hxi hxj] at hyx
    rw [fold hxi hxj, fold hy.2.1 hy.1]
    exact p.nested x y hy.2.2 hxy hyx
  · intro x hx
    by_cases hxi : x = i
    · simp [hxi, fi] at hx
    by_cases hxj : x = j
    · simp [hxj, fj] at hx
    rw [fold hxi hxj] at hx ⊢
    exact p.cup_labels x hx
  · intro x hx y hy hfx hfy hxy hxw
    simp only [Finset.mem_erase] at hx hy
    rw [fold hx.2.1 hx.1] at hfx
    rw [fold hy.2.1 hy.1] at hfy
    exact p.ray_labels x hx.2.2 y hy.2.2 hfx hfy hxy hxw

open Classical in
private theorem Pairing.mate_unique (w : Weight m) (live : Finset (Foot m))
    (p q : Pairing w live) : p.mate = q.mate := by
  induction live using Finset.strongInduction with
  | H live ih =>
    by_cases hasPair : ∃ i ∈ live, ∃ j ∈ live, i < j ∧ i ∈ w.val ∧ j ∉ w.val
    · obtain ⟨i, hi, j, hj, hij, hiw, hjw, gap⟩ := exists_adjacent_pair w live hasPair
      have hp := p.adjacent_mates hi hj hij hiw hjw gap
      have hq := q.adjacent_mates hi hj hij hiw hjw gap
      have hlt : (live.erase i).erase j ⊂ live :=
        Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) (Finset.erase_ssubset hi)
      have he := ih _ hlt (p.erasePair hij hp) (q.erasePair hij hq)
      funext x
      by_cases hxi : x = i
      · exact hxi ▸ hp.trans hq.symm
      by_cases hxj : x = j
      · subst x
        calc
          p.mate j = i := (congrArg p.mate hp).symm.trans (p.invol i)
          _ = q.mate j := (q.invol i).symm.trans (congrArg q.mate hq)
      simpa [Pairing.erasePair, hxi, hxj] using congrFun he x
    · have fixed (a : Pairing w live) (x : Foot m) : a.mate x = x := by
        by_contra h
        have cupImpossible (i : Foot m) (hi : i < a.mate i) : False := by
          have hil : i ∈ live := by
            by_contra hn
            rw [a.off i hn] at hi
            exact (lt_irrefl i) hi
          obtain ⟨hiw, hjw⟩ := a.cup_labels i hi
          exact hasPair ⟨i, hil, a.mate i, a.mate_mem hil, hi, hiw, hjw⟩
        rcases lt_or_gt_of_ne h with hl | hg
        · exact cupImpossible (a.mate x) (by rwa [a.invol])
        · exact cupImpossible x hg
      exact funext fun x => (fixed p x).trans (fixed q x).symm

open Classical in
private theorem pairing_nonempty (w : Weight m) (live : Finset (Foot m)) :
    Nonempty (Pairing w live) := by
  induction live using Finset.strongInduction with
  | H live ih =>
    by_cases hasPair : ∃ i ∈ live, ∃ j ∈ live, i < j ∧ i ∈ w.val ∧ j ∉ w.val
    · obtain ⟨i, hi, j, hj, hij, hiw, hjw, hgap⟩ := exists_adjacent_pair w live hasPair
      have hlt : (live.erase i).erase j ⊂ live :=
        Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) (Finset.erase_ssubset hi)
      obtain ⟨p⟩ := ih _ hlt
      exact ⟨p.addPair hi hj hij hiw hjw hgap⟩
    · exact ⟨Pairing.withoutCups w live hasPair⟩

/-- The cup diagram of a balanced weight, constructed by the adjacent-pair rule.
All remaining vertices are rays (Brundan–Stroppel I, §2). -/
noncomputable def cups (w : Weight m) : CupDiagram m :=
  let p := Classical.choice (pairing_nonempty w Finset.univ)
  ⟨p.mate, p.invol, fun i j => p.nested i j (Finset.mem_univ _)⟩

/-- The canonical cups pair down symbols with later up symbols and leave ordered rays. -/
theorem cups_oriented (w : Weight m) : (cups w).Oriented w := by
  let p := Classical.choice (pairing_nonempty w Finset.univ)
  refine ⟨fun i hi => ?_, fun i j => p.ray_labels i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  have h := p.cup_labels i hi
  exact ⟨fun _ => h.2, fun _ => h.1⟩

/-- Every cup produced by the greedy rule is anticlockwise at its defining weight. -/
theorem cups_degree_zero (w : Weight m) : (cups w).degree w = 0 := by
  classical
  unfold CupDiagram.degree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ h => h.2 (((Classical.choice (pairing_nonempty w Finset.univ)).cup_labels i h.1).1)

/-- The adjacent-pair construction is characterized by orientation and degree zero
(Brundan–Stroppel I, §2). -/
theorem eq_cups_of_oriented_zero (w : Weight m) (a : CupDiagram m)
    (ho : a.Oriented w) (hd : a.degree w = 0) : a = cups w := by
  classical
  let p : Pairing w Finset.univ := {
    mate := a.mate
    invol := a.invol
    off := fun i hi => (hi (Finset.mem_univ i)).elim
    nested := fun i j _ => a.nested i j
    cup_labels := fun i hi =>
      let hdown := a.down_of_left_of_degree_zero hd hi
      ⟨hdown, (ho.1 i hi).1 hdown⟩
    ray_labels := fun i _ j _ => ho.2 i j }
  exact CupDiagram.ext (Pairing.mate_unique w Finset.univ p (Classical.choice (pairing_nonempty _ _)))

/-- On the all-cup weights the extended-block cups recover the original matching. -/
theorem cups_cupWeight (a : Matching m) : cups (cupWeight a) = .ofMatching a :=
  (eq_cups_of_oriented_zero (cupWeight a) (.ofMatching a) (CupDiagram.oriented_cupWeight a)
    (CupDiagram.degree_cupWeight a)).symm

/-- The extended Hom basis for outer weights `a` and `b`, with no restriction on rays
(Brundan–Stroppel I, (4.13)). -/
abbrev ExtendedHomDiagram (a b : Weight m) := HomDiagram (cups a) (cups b)

/-- The vector space on the diagrams with prescribed outer weights. -/
abbrev ExtendedHom (k : Type) [Field k] (a b : Weight m) := ExtendedHomDiagram a b →₀ k

/-- The diagram basis of the extended Hom space (Brundan–Stroppel I, (4.13)). -/
noncomputable def extendedHomBasis (k : Type) [Field k] (a b : Weight m) :
    Module.Basis (ExtendedHomDiagram a b) k (ExtendedHom k a b) :=
  Finsupp.basisSingleOne

/-- The degree-zero diagram at an object (Brundan–Stroppel I, (4.12)–(4.13)). -/
def identityDiagram (a : Weight m) : ExtendedHomDiagram a a :=
  ⟨a, cups_oriented a, cups_oriented a⟩

@[simp] theorem identityDiagram_degree (a : Weight m) : (identityDiagram a).degree = 0 := by
  change (cups a).degree a + (cups a).degree a = 0
  simp [cups_degree_zero]

/-- A basis diagram of total degree zero has both outer labels equal to the middle weight.
This keeps the two cyclic coefficients in the four-foot corner distinct (X 4001–4007). -/
theorem weight_eq_of_hom_degree_zero {a b : Weight m} (d : ExtendedHomDiagram a b)
    (h : d.degree = 0) : a = d.val ∧ b = d.val := by
  change (cups a).degree d.val + (cups b).degree d.val = 0 at h
  obtain ⟨ha, hb⟩ := Nat.add_eq_zero_iff.1 h
  exact ⟨(cups a).weight_eq_of_degree_zero (cups_oriented a) d.property.1 (cups_degree_zero a) ha,
    (cups b).weight_eq_of_degree_zero (cups_oriented b) d.property.2 (cups_degree_zero b) hb⟩

/-- Diagonal Hom diagrams have even degree, so there is no weight-one loop at a deleted
label in the maximal-length argument (X 4001–4007). -/
theorem diagonal_degree_ne_one {a : Weight m} (d : ExtendedHomDiagram a a) :
    d.degree ≠ 1 := by
  change (cups a).degree d.val + (cups a).degree d.val ≠ 1
  omega

end ExoticS4.Gl2.BrundanStroppel
