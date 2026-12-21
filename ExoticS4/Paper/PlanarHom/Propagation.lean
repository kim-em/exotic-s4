import ExoticS4.Paper.PlanarHom.CutWords

/-!
# Propagation of the matching along a track (paper X, lines 4059-4114)

We prove the combinatorial core of the surface case of Proposition 7.2 of "Exotic four-spheres
detected by Khovanov homology": a cycle of combined degree zero in the quotient `C/A` of the cut
complex by the track-respecting subcomplex has empty support.

The paper's argument has three steps, each of which is a theorem below.

1. (`Spine.Word.not_respects_endFace`, lines 4075-4082.)  The end face of a word outside `A` is
   outside `A`.
2. (`Spine.Word.endFace_eq_cases`, `Spine.Word.endFace_fiber`, lines 4083-4094.)  Classification
   of all degree-zero words having a given end face: apart from the original word, there is at
   most one, and it shortens the bar at the original port and lengthens the bar at a port on a
   *different edge*.
3. (`Spine.respects_of_closed`, lines 4103-4114.)  The induction on the number `j` of edges
   along which paired feet agree.

Step 2 is where an independent review asked for a complete enumeration.  The proof here does not
use the paper's case analysis of corners of the four-interval circle.  Instead it rests on
`Spine.Word.endMap_ι`: in a word all of whose vertex circles are digons, the end matching at a
port is conjugate under the strand intervals to the end matchings at the neighbouring ports,
hence is determined by the bars on the other edges.  In particular planarity of the restoring
flip, uniqueness of its generator, and the positions of corners are not needed.
-/

namespace ExoticS4.PlanarHom

namespace Spine

variable {E : Type*} {S : Spine E}

/-- If the strand intervals take `x` and `y` to feet that agree for `j` steps, then `x` and `y`
agree for `j + 1` steps, provided they start at the same port. -/
theorem AgreeUpTo.of_step {j : ℕ} {x y : S.PFoot} (h0 : x.1 = y.1)
    (h : S.AgreeUpTo j (S.step x) (S.step y)) : S.AgreeUpTo (j + 1) x y := by
  intro n hn
  cases n with
  | zero => exact h0
  | succ n => simpa only [Function.iterate_succ_apply] using h n (by omega)

theorem step_ι (x : S.PFoot) : S.step (S.ι x) = ⟨(x.1.1, !x.1.2), x.2⟩ := by
  unfold step
  rw [S.ι_ι]

namespace Word

variable [DecidableEq E]

/-- **The end face survives modulo `A`** (paper lines 4078-4082).  If every matching of the end
face of a degree-zero word respects tracks, then so does the deleted matching, since the vertex
digons carry its pairs of feet to pairs matched at the neighbouring ports. -/
theorem not_respects_endFace (w : S.Word) (P : E × Bool) (hw : ¬ S.Respects w.bar) :
    ¬ S.Respects (S.endFace w.bar P) := by
  intro hF
  apply hw
  intro e m hm s i n
  by_cases hmF : m ∈ S.endFace w.bar P e
  · exact hF e m hmF s i n
  obtain ⟨e₀, t⟩ := P
  obtain rfl : e = e₀ := by
    by_contra he
    exact hmF (by simpa [endFace, Function.update_of_ne he] using hm)
  -- `m` is the deleted end matching at the port `(e, t)`
  have hend : endAt? t (w.bar e) = some m :=
    endAt?_of_mem_of_not_mem_dropEnd hm (by simpa [endFace] using hmF)
  -- the corner `{x, x'}` of `m` at the port and the opposite corner `{y, y'}` of its digon
  have key : ∀ i : Fin (S.k e), ∃ y : S.PFoot, ∃ m' ∈ S.endFace w.bar (e, t) y.1.1,
      S.ι ⟨(e, t), i⟩ = y ∧ S.ι ⟨(e, t), m i⟩ = ⟨y.1, m' y.2⟩ := by
    intro i
    obtain ⟨m', hm', -, hy⟩ := exists_endMap_eq w.ne_nil (S.ι ⟨(e, t), i⟩)
    refine ⟨_, m', ?_, rfl, ?_⟩
    · have hne : (S.ι ⟨(e, t), i⟩).1.1 ≠ e := S.ι_edge _
      simpa [endFace, Function.update_of_ne hne] using hm'
    · rw [← hy, w.endMap_ι, endMap_of_endAt? (x := ⟨(e, t), i⟩) hend]
  obtain ⟨y, m', hm', hy, hy'⟩ := key i
  obtain rfl | rfl : s = t ∨ t = !s := by cases s <;> cases t <;> simp
  · -- towards the vertex: one step leads to the feet `y`, `y'` on the next edge
    cases n with
    | zero => rfl
    | succ n =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have e1 : S.step ⟨(e, s), i⟩ = ⟨(y.1.1, !y.1.2), y.2⟩ := by
        unfold step; rw [hy]
      have e2 : S.step ⟨(e, s), m i⟩ = ⟨(y.1.1, !y.1.2), m' y.2⟩ := by
        unfold step; rw [hy']
      rw [e1, e2]
      exact hF y.1.1 m' hm' (!y.1.2) y.2 n
  · -- away from the vertex: the feet are one step behind `y`, `y'`
    have h1 : (⟨(e, s), i⟩ : S.PFoot) = S.step y := by
      rw [← hy, step_ι]; simp
    have h2 : (⟨(e, s), m i⟩ : S.PFoot) = S.step ⟨y.1, m' y.2⟩ := by
      rw [← hy', step_ι]; simp
    rw [h1, h2, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
    exact hF y.1.1 m' hm' y.1.2 y.2 (n + 1)

/-- **Classification of the words with a given end face, first part** (paper lines 4083-4094).
If two degree-zero words have the same end face, taken at ports `P` and `P'`, then either the two
words and the two ports coincide, or the ports lie on distinct edges.  The second word cannot
arise from the opposite end of the same bar. -/
theorem endFace_eq_cases (w w' : S.Word) (P P' : E × Bool) (h : 2 ≤ (w.bar P.1).length)
    (h' : 2 ≤ (w'.bar P'.1).length) (hF : S.endFace w.bar P = S.endFace w'.bar P') :
    (w' = w ∧ P' = P) ∨ P'.1 ≠ P.1 := by
  by_cases he : P'.1 = P.1
  swap
  · exact Or.inr he
  left
  obtain ⟨e, s⟩ := P
  obtain ⟨e', s'⟩ := P'
  obtain rfl : e = e' := he.symm
  have hoff : ∀ e', e' ≠ e → w.bar e' = w'.bar e' := by
    intro e' he'
    simpa [endFace, Function.update_of_ne he'] using congrFun hF e'
  have hon : dropEnd s (w.bar e) = dropEnd s' (w'.bar e) := by
    simpa [endFace] using congrFun hF e
  have hends := fun t : Bool => w.endAt?_eq_of_eq_off w' e hoff (e, t)
  obtain rfl | rfl : s' = s ∨ s' = !s := by cases s <;> cases s' <;> simp
  · refine ⟨?_, rfl⟩
    apply Word.ext
    funext e'
    by_cases he' : e' = e
    · subst he'
      exact (eq_of_dropEnd_eq (w.ne_nil _) (w'.ne_nil _) hon (hends s')).symm
    · exact (hoff e' he').symm
  · exact (false_of_dropEnd_eq_dropEnd_not ((w.chain e).imp fun _ _ hab => hab.ne) h h' hon
      (hends s)).elim

/-- If `w` and `w'` have the same end face, taken at ports `P`, `P'` on distinct edges, then
their end matchings agree at every port other than `P'` and the two ports of the edge of `P`. -/
theorem endMap_eq_of_endFace_eq (w w' : S.Word) (P P' : E × Bool)
    (h' : 2 ≤ (w'.bar P'.1).length) (hF : S.endFace w.bar P = S.endFace w'.bar P')
    (hne : P'.1 ≠ P.1) (y : S.PFoot) (hy : y.1.1 ≠ P.1) (hy' : y.1 ≠ P') :
    S.endMap w.bar y = S.endMap w'.bar y := by
  obtain ⟨⟨qe, qs⟩, qi⟩ := y
  obtain ⟨e', s'⟩ := P'
  by_cases hq : qe = e'
  · subst hq
    obtain rfl : qs = !s' := by
      have : qs ≠ s' := fun h2 => hy' (by rw [h2])
      revert this; cases qs <;> cases s' <;> simp
    have hb : w.bar qe = dropEnd s' (w'.bar qe) := by
      simpa [endFace, Function.update_of_ne hne] using congrFun hF qe
    simp only [endMap, endFun]
    rw [hb, endAt?_not_dropEnd h']
  · apply endMap_congr
    have := congrFun hF qe
    simpa [endFace, Function.update_of_ne hy, Function.update_of_ne hq] using this

/-- **Classification of the words with a given end face, second part.**  A second word with the
same end face as `w` at `P` must have its end face taken at the port reached from `P` along the
strand interval of any foot `i` at which the deleted matching `m₀` and the exposed matching `m₁`
differ: "corners 2, 4 must belong to one port" (paper lines 4088-4090). -/
theorem port_eq_of_endFace_eq (w w' : S.Word) (P P' : E × Bool)
    (h' : 2 ≤ (w'.bar P'.1).length) (hF : S.endFace w.bar P = S.endFace w'.bar P')
    (hne : P'.1 ≠ P.1) (i : Fin (S.k P.1))
    (hi : S.endMap w.bar ⟨P, i⟩ ≠ S.endMap (S.endFace w.bar P) ⟨P, i⟩) :
    P' = (S.ι ⟨P, i⟩).1 := by
  by_contra hP
  apply hi
  have hend : S.endMap w.bar (S.ι ⟨P, i⟩) = S.endMap w'.bar (S.ι ⟨P, i⟩) :=
    endMap_eq_of_endFace_eq w w' P P' h' hF hne _ (S.ι_edge _) (Ne.symm hP)
  have h1 := w.endMap_ι (S.ι ⟨P, i⟩)
  have h2 := w'.endMap_ι (S.ι ⟨P, i⟩)
  rw [S.ι_ι] at h1 h2
  rw [h1, hend, ← h2]
  apply endMap_congr
  simpa [endFace, Function.update_of_ne (Ne.symm hne)] using (congrFun hF P.1).symm

/-- The end matching deleted by an end face differs from the exposed one at some foot. -/
theorem exists_endMap_ne_endFace (w : S.Word) (P : E × Bool) (h : 2 ≤ (w.bar P.1).length) :
    ∃ i : Fin (S.k P.1), S.endMap w.bar ⟨P, i⟩ ≠ S.endMap (S.endFace w.bar P) ⟨P, i⟩ := by
  obtain ⟨m₀, m₁, hm₀, hm₁, hne⟩ := endAt?_ne_endAt?_dropEnd (s := P.2)
    ((w.chain P.1).imp fun _ _ hab => hab.ne) h
  obtain ⟨i, hi⟩ : ∃ i, m₀ i ≠ m₁ i := by
    by_contra hcon
    push Not at hcon
    exact hne (Matching.ext (funext hcon))
  refine ⟨i, ?_⟩
  have hm₁' : endAt? P.2 (S.endFace w.bar P P.1) = some m₁ := by simpa [endFace] using hm₁
  rw [endMap_of_endAt? (x := ⟨P, i⟩) hm₀, endMap_of_endAt? (x := ⟨P, i⟩) hm₁']
  simpa using hi

/-- Deleting the outermost letter replaces the endpoint matching by its flip
(X l.4057–4058, 4072–4078). -/
theorem endFace_isFlip (w : S.Word) (P : E × Bool) {m m' : Matching (S.k P.1)}
    (hm : endAt? P.2 (w.bar P.1) = some m)
    (hm' : endAt? P.2 (S.endFace w.bar P P.1) = some m') : m.IsFlip m' :=
  rel_endAt?_dropEnd (fun _ _ h => h.symm) (w.chain P.1) hm (by simpa [endFace] using hm')

/-- At an outermost flip, walking twice along a closure arc and then a strand
interval exchanges two distinct feet at the port. Walking once from either
foot leaves the edge, so they lie on a circle with four strand intervals
(X l.4072–4078). -/
theorem endFace_quadrilateral (w : S.Word) (P : E × Bool) (h : 2 ≤ (w.bar P.1).length) :
    let next (x : S.PFoot) := S.ι (S.endMap (S.endFace w.bar P) x)
    ∃ i j : Fin (S.k P.1), i ≠ j ∧
      next (next ⟨P, i⟩) = ⟨P, j⟩ ∧ next (next ⟨P, j⟩) = ⟨P, i⟩ := by
  obtain ⟨m, hm, _⟩ := endAt?_isSome (s := P.2) (w.ne_nil P.1)
  have hne : dropEnd P.2 (w.bar P.1) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_dropEnd]; omega)
  obtain ⟨m', hm', _⟩ := endAt?_isSome (s := P.2) hne
  have hface : endAt? P.2 (S.endFace w.bar P P.1) = some m' := by
    simpa only [endFace, Function.update_self] using hm'
  have hflip := w.endFace_isFlip P hm hface
  obtain ⟨a, c, _, hc, ha, hac, _⟩ := hflip
  have hoff (x : S.PFoot) (hx : x.1.1 ≠ P.1) :
      S.endMap (S.endFace w.bar P) x = S.endMap w.bar x :=
    endMap_congr (Function.update_of_ne hx ..)
  let next (x : S.PFoot) := S.ι (S.endMap (S.endFace w.bar P) x)
  have hnext (i : Fin (S.k P.1)) :
      next (next ⟨P, i⟩) = ⟨P, m (m' i)⟩ := by
    dsimp only [next]
    rw [endMap_of_endAt? (x := ⟨P, i⟩) hface, hoff _ (S.ι_edge ⟨P, m' i⟩),
      w.endMap_ι, S.ι_ι, endMap_of_endAt? (x := ⟨P, m' i⟩) hm]
  have hreverse : m' (m c) = m a := by rw [← hac, m'.invol]
  refine ⟨a, m c, ?_, ?_, ?_⟩
  · intro he
    apply hc
    simpa only [m.invol] using (congrArg m he).symm
  · simpa only [next, ha] using hnext a
  · simpa only [next, hreverse, m.invol] using hnext (m c)

/-- An end face contains a four-interval circle and hence differs from any
internal face with unchanged vertex digons (X l.4076–4077, 4083). -/
theorem not_digon_endFace (w : S.Word) (P : E × Bool) (h : 2 ≤ (w.bar P.1).length) :
    ¬ ∀ x, S.ι (S.endMap (S.endFace w.bar P) (S.ι (S.endMap (S.endFace w.bar P) x))) = x := by
  obtain ⟨i, j, hne, hij, _⟩ := w.endFace_quadrilateral P h
  exact fun hd => hne (by simpa using (hij.symm.trans (hd ⟨P, i⟩)).symm)

/-- **Classification of the words with a given end face** (paper lines 4083-4094): besides
`(w, P)` itself there is at most one pair of a degree-zero word and a port with the same end
face.  So an end face of a degree-zero word occurs in the differential of at most two basis
words. -/
theorem endFace_fiber (w w₁ w₂ : S.Word) (P P₁ P₂ : E × Bool) (h : 2 ≤ (w.bar P.1).length)
    (h₁ : 2 ≤ (w₁.bar P₁.1).length) (h₂ : 2 ≤ (w₂.bar P₂.1).length)
    (hF₁ : S.endFace w.bar P = S.endFace w₁.bar P₁) (hF₂ : S.endFace w.bar P = S.endFace w₂.bar P₂)
    (hne₁ : (w₁, P₁) ≠ (w, P)) (hne₂ : (w₂, P₂) ≠ (w, P)) : (w₁, P₁) = (w₂, P₂) := by
  have he₁ : P₁.1 ≠ P.1 := by
    rcases w.endFace_eq_cases w₁ P P₁ h h₁ hF₁ with ⟨rfl, rfl⟩ | h
    · exact absurd rfl hne₁
    · exact h
  have he₂ : P₂.1 ≠ P.1 := by
    rcases w.endFace_eq_cases w₂ P P₂ h h₂ hF₂ with ⟨rfl, rfl⟩ | h
    · exact absurd rfl hne₂
    · exact h
  obtain ⟨i, hi⟩ := w.exists_endMap_ne_endFace P h
  have hP₁ := w.port_eq_of_endFace_eq w₁ P P₁ h₁ hF₁ he₁ i hi
  have hP₂ := w.port_eq_of_endFace_eq w₂ P P₂ h₂ hF₂ he₂ i hi
  obtain rfl : P₁ = P₂ := hP₁.trans hP₂.symm
  rcases w₁.endFace_eq_cases w₂ P₁ P₁ h₁ h₂ (hF₁.symm.trans hF₂) with ⟨rfl, -⟩ | h
  · rfl
  · exact absurd rfl h

end Word

/-- **Propagation of the matching along a track** (paper lines 4103-4114), in a form independent
of coefficients and signs.

Let `𝒮` be a set of degree-zero words (the support of a chain) such that every end face of a
member of `𝒮` that does not respect tracks is also an end face of a different member of `𝒮`, or
of the same member at a different port (this is what cancellation in a cycle of `C/A` forces).
Then every member of `𝒮` respects tracks. -/
theorem respects_of_closed [DecidableEq E] (𝒮 : Set S.Word)
    (H : ∀ w ∈ 𝒮, ¬ S.Respects w.bar → ∀ P : E × Bool, 2 ≤ (w.bar P.1).length →
      ∃ w' ∈ 𝒮, ∃ P' : E × Bool, 2 ≤ (w'.bar P'.1).length ∧ (w', P') ≠ (w, P) ∧
        S.endFace w'.bar P' = S.endFace w.bar P) :
    ∀ w ∈ 𝒮, S.Respects w.bar := by
  -- paired feet in every matching follow the same next `j` edges in either direction
  have main : ∀ j : ℕ, ∀ w ∈ 𝒮, ∀ (e : E) (s : Bool) (n : ℕ) (m : Matching (S.k e)),
      (view s (w.bar e))[n]? = some m → ∀ i, S.AgreeUpTo j ⟨(e, s), i⟩ ⟨(e, s), m i⟩ := by
    intro j
    induction j with
    | zero =>
      intro w _ e s n m _ i k hk
      obtain rfl : k = 0 := by omega
      rfl
    | succ j ih =>
      intro w hw e s n
      induction n generalizing w with
      | zero =>
        -- the matching is exposed at the end: use the vertex digon
        intro m hm i
        have hend : endAt? s (w.bar e) = some m := by
          rw [endAt?, List.head?_eq_getElem?]; exact hm
        obtain ⟨m', hm', -, hy⟩ := exists_endMap_eq w.ne_nil (S.ι ⟨(e, s), i⟩)
        rw [w.endMap_ι, endMap_of_endAt? (x := ⟨(e, s), i⟩) hend] at hy
        obtain ⟨n', hn'⟩ := List.getElem?_of_mem
          (mem_view (s := !(S.ι ⟨(e, s), i⟩).1.2).2 hm')
        have := ih w hw _ (!(S.ι ⟨(e, s), i⟩).1.2) n' m' hn' (S.ι ⟨(e, s), i⟩).2
        have hy : S.ι ⟨(e, s), m i⟩ = ⟨(S.ι ⟨(e, s), i⟩).1, m' (S.ι ⟨(e, s), i⟩).2⟩ := hy
        have e2 : S.step ⟨(e, s), m i⟩ =
            ⟨((S.ι ⟨(e, s), i⟩).1.1, !(S.ι ⟨(e, s), i⟩).1.2), m' (S.ι ⟨(e, s), i⟩).2⟩ := by
          unfold step; rw [hy]
        refine AgreeUpTo.of_step (x := ⟨(e, s), i⟩) (y := ⟨(e, s), m i⟩) rfl ?_
        rw [e2]
        exact this
      | succ n ihn =>
        intro m hm i
        by_cases hr : S.Respects w.bar
        · intro k _
          exact hr e m (mem_view.1 (List.mem_of_getElem? hm)) s i k
        -- transfer the outermost flip to the neighbouring port
        have h2 : 2 ≤ (w.bar e).length := by
          have := (List.getElem?_eq_some_iff.1 hm).1
          simp at this
          omega
        obtain ⟨w', hw', P', h2', hne, hF⟩ := H w hw hr (e, s) h2
        rcases w.endFace_eq_cases w' (e, s) P' h2 h2' hF.symm with ⟨rfl, rfl⟩ | he
        · exact absurd rfl hne
        have hbar : w'.bar e = dropEnd s (w.bar e) := by
          simpa [endFace, Function.update_of_ne (Ne.symm he)] using congrFun hF e
        refine ihn w' hw' m ?_ i
        rw [hbar, view_dropEnd, List.getElem?_tail]
        exact hm
  intro w hw e m hm s i n
  obtain ⟨n', hn'⟩ := List.getElem?_of_mem (mem_view (s := s).2 hm)
  exact main n w hw e s n' m hn' i n le_rfl

end Spine

end ExoticS4.PlanarHom
