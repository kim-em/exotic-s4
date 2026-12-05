import Mathlib.Data.Set.Insert
import ExoticS4.Paper.PlanarHom.Tracks
import ExoticS4.Paper.PlanarHom.Propagation

/-!
# Vertex circles and endpoint actions split along the ribbons (paper X, lines 4117-4119)

In "Recovery of the annular Homs" (proof of Proposition 7.2 of "Exotic four-spheres detected by
Khovanov homology") the track-respecting part `A` of the cut complex is compared with a tensor
product over the tracks.  After the arc categories at the edges (lines 4115-4117;
`Spine.Planar.trackwiseEquiv`), the paper says: "The vertex circles and their endpoint actions
split in the same way."  This file proves the combinatorial content of that sentence.

A *ribbon* at a vertex is the family of parallel strand intervals joining the feet of one track
at one port to the feet of one track at another port (line 4022: "Assign a thin ribbon to each
passage of an underlying component, using the same ribbon for its parallel copies and for
components common to the two levels").  We encode the ribbon of a port foot `x` as the unordered
pair of the port labels (port and track) of `x` and of the other end `ι x` of its strand interval
(`Spine.ribbon`).  For bars whose matchings respect tracks:

* `Spine.ribbon_eq_of_circ`: a vertex circle (an orbit of the strand intervals and the end
  matchings, `Spine.Circ`) lies in one ribbon;
* `Spine.circ_iff_of_eqOn_ribbon`: the vertex circles in a ribbon are determined by the end
  matchings on that ribbon.  So the unlink at a vertex is the disjoint union over the ribbons
  of the unlinks of the restricted words, and its dotted-circle basis is the product of theirs;
* `Spine.Word.endMap_endFace_of_ribbon_ne`: the endpoint action at a port (the end face of
  `Spine.endFace`) changes the end matchings only on the ribbon of the feet moved by the
  outermost letter, and all feet moved by one letter lie in one track
  (`Matching.IsFlip.moved_same`).  So it acts on the tensor factor of that ribbon alone
  (`Spine.Word.circ_endFace_iff`).

These statements are about the index sets (matchings, circles); the corresponding statements
about the arc algebra (products of circle bases, product compositions) are part of the interface
`CutComplexTensorModel`.
-/

namespace ExoticS4.PlanarHom

/-- All feet moved by a flip between matchings preserving a labelling carry the same label. -/
theorem Matching.IsFlip.moved_same {k : ℕ} {T : Type*} (τ : Fin k → T) {m m' : Matching k}
    (hm : ∀ i, τ (m i) = τ i) (hm' : ∀ i, τ (m' i) = τ i) (hf : m.IsFlip m') {i j : Fin k}
    (hi : m i ≠ m' i) (hj : m j ≠ m' j) : τ i = τ j := by
  obtain ⟨x, w, hwx, hwm, hx, hmx, hrest⟩ := hf
  have hw : τ w = τ x := by rw [← hx]; exact hm' x
  have hall : ∀ i, m i ≠ m' i → τ i = τ x := by
    intro i hi
    by_contra hne
    apply hi
    refine (hrest i ?_ ?_ ?_ ?_).symm
    · rintro rfl; exact hne rfl
    · rintro rfl; exact hne (hm x)
    · rintro rfl; exact hne hw
    · rintro rfl; exact hne ((hm w).trans hw)
  rw [hall i hi, hall j hj]

/-- For a chain of a symmetric relation, the entry at an end is related to the entry exposed by
removing it. -/
theorem rel_endAt?_dropEnd {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {s : Bool}
    {l : List α} (hc : l.IsChain R) {a b : α} (ha : endAt? s l = some a)
    (hb : endAt? s (dropEnd s l) = some b) : R a b := by
  have hc' : (view s l).IsChain R := by
    cases s
    · simpa [view] using hc
    · simp only [view, ite_true]
      rw [List.isChain_reverse]
      exact hc.imp fun _ _ hab => hR _ _ hab
  simp only [endAt?, view_dropEnd] at ha hb
  generalize view s l = v at *
  match v, ha, hb with
  | x :: y :: t, ha, hb =>
    rw [List.isChain_cons_cons] at hc'
    simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
    rw [← ha, ← hb]
    exact hc'.1

namespace Spine

variable {E : Type*} (S : Spine E)

/-- The label of a port foot: its port and its track. -/
def plabel (x : S.PFoot) : (E × Bool) × (Bool → ℕ → E × Bool) := (x.1, S.track x.1.1 x.2)

omit S in
/-- The label of the other end of a strand interval, in terms of the label of the first end:
the two sequences of oriented edges are shifted. -/
def shiftLabel (L : (E × Bool) × (Bool → ℕ → E × Bool)) : (E × Bool) × (Bool → ℕ → E × Bool) :=
  (((L.2 L.1.2 1).1, !(L.2 L.1.2 1).2), fun t n =>
    if t = !(L.2 L.1.2 1).2 then
      match n with
      | 0 => ((L.2 L.1.2 1).1, !(L.2 L.1.2 1).2)
      | n + 1 => L.2 (!L.1.2) n
    else L.2 L.1.2 (n + 1))

variable {S}

theorem plabel_ι (x : S.PFoot) : S.plabel (S.ι x) = shiftLabel (S.plabel x) := by
  have h1 : S.track x.1.1 x.2 x.1.2 1 = ((S.ι x).1.1, !(S.ι x).1.2) := rfl
  have hQ : (((S.ι x).1.1, !(S.ι x).1.2).1, !((S.ι x).1.1, !(S.ι x).1.2).2) = (S.ι x).1 := by
    simp
  unfold shiftLabel plabel
  simp only [h1]
  refine Prod.ext hQ.symm ?_
  funext t n
  simp only [Bool.not_not]
  by_cases ht : t = (S.ι x).1.2
  · subst ht
    simp only [↓reduceIte]
    cases n with
    | zero => rfl
    | succ n =>
      change (S.step^[n + 1] (S.ι x)).1 = (S.step^[n] ⟨(x.1.1, !x.1.2), x.2⟩).1
      rw [Function.iterate_succ_apply, step_ι]
  · simp only [ht, ↓reduceIte]
    have ht' : t = !(S.ι x).1.2 := by
      cases t <;> cases h : (S.ι x).1.2 <;> simp_all
    rw [ht']
    change (S.step^[n] (S.step x)).1 = (S.step^[n + 1] x).1
    rw [Function.iterate_succ_apply]

variable (S) in
/-- The ribbon of a port foot at its vertex: the port labels of the two ends of its strand
interval (paper line 4022). -/
def ribbon (x : S.PFoot) : Set ((E × Bool) × (Bool → ℕ → E × Bool)) :=
  {S.plabel x, S.plabel (S.ι x)}

@[simp] theorem ribbon_ι (x : S.PFoot) : S.ribbon (S.ι x) = S.ribbon x := by
  unfold ribbon
  rw [S.ι_ι]
  ext L
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_comm

theorem ribbon_congr {x y : S.PFoot} (h : S.plabel x = S.plabel y) : S.ribbon x = S.ribbon y := by
  unfold ribbon
  rw [plabel_ι, plabel_ι, h]

/-- The end matchings of bars respecting tracks preserve the port labels. -/
theorem plabel_endMap {b : S.Bars} (hb : ∀ e, b e ≠ []) (hr : S.Respects b) (x : S.PFoot) :
    S.plabel (S.endMap b x) = S.plabel x := by
  obtain ⟨m, hm, -, hx⟩ := exists_endMap_eq hb x
  rw [hx]
  exact Prod.ext rfl ((S.respects_iff_track b).1 hr x.1.1 m hm x.2)

theorem ribbon_endMap {b : S.Bars} (hb : ∀ e, b e ≠ []) (hr : S.Respects b) (x : S.PFoot) :
    S.ribbon (S.endMap b x) = S.ribbon x :=
  ribbon_congr (plabel_endMap hb hr x)

variable (S) in
/-- Two port feet lie on the same vertex circle of the unlink formed by the strand intervals and
the end matchings of the bars `b` (paper lines 4043-4045). -/
def Circ (b : S.Bars) : S.PFoot → S.PFoot → Prop :=
  Relation.ReflTransGen fun x y => y = S.ι x ∨ y = S.endMap b x

/-- **Vertex circles split**: for bars respecting tracks, every vertex circle lies in one
ribbon (paper line 4118). -/
theorem ribbon_eq_of_circ {b : S.Bars} (hb : ∀ e, b e ≠ []) (hr : S.Respects b) {x y : S.PFoot}
    (h : S.Circ b x y) : S.ribbon y = S.ribbon x := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl
    · rw [ribbon_ι, ih]
    · rw [ribbon_endMap hb hr, ih]

theorem circ_of_eqOn_ribbon {b b' : S.Bars} (hb : ∀ e, b e ≠ []) (hr : S.Respects b)
    {x y : S.PFoot} (h : ∀ z, S.ribbon z = S.ribbon x → S.endMap b z = S.endMap b' z)
    (hc : S.Circ b x y) : S.Circ b' x y := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxz hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases hstep with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (h _ (ribbon_eq_of_circ hb hr hxz))

/-- **Vertex circles split, restricted form**: the vertex circles in a ribbon are determined by
the end matchings on that ribbon.  Hence the vertex unlink of a track-respecting word is the
disjoint union of the vertex unlinks of its restrictions to the ribbons (paper line 4118). -/
theorem circ_iff_of_eqOn_ribbon {b b' : S.Bars} (hb : ∀ e, b e ≠ []) (hb' : ∀ e, b' e ≠ [])
    (hr : S.Respects b) (hr' : S.Respects b') {x y : S.PFoot}
    (h : ∀ z, S.ribbon z = S.ribbon x → S.endMap b z = S.endMap b' z) :
    S.Circ b x y ↔ S.Circ b' x y :=
  ⟨circ_of_eqOn_ribbon hb hr h, circ_of_eqOn_ribbon hb' hr' fun z hz => (h z hz).symm⟩

namespace Word

variable [DecidableEq E]

/-- **Endpoint actions split** (paper lines 4118-4119).  The end face at a port `P` of a
track-respecting word changes the end matchings only on the ribbon of the feet moved by the
outermost letter: if `i₀` is moved by that letter, the end matchings of the face and of the word
agree at every port foot outside the ribbon of `⟨P, i₀⟩`. -/
theorem endMap_endFace_of_ribbon_ne (w : S.Word) (hr : S.Respects w.bar) (P : E × Bool)
    {m m' : Matching (S.k P.1)} (hm : endAt? P.2 (w.bar P.1) = some m)
    (hm' : endAt? P.2 (dropEnd P.2 (w.bar P.1)) = some m') {i₀ : Fin (S.k P.1)}
    (hi₀ : m i₀ ≠ m' i₀) (x : S.PFoot) (hx : S.ribbon x ≠ S.ribbon ⟨P, i₀⟩) :
    S.endMap (S.endFace w.bar P) x = S.endMap w.bar x := by
  obtain ⟨e, s⟩ := P
  obtain ⟨⟨e', s'⟩, i⟩ := x
  have h2 : 2 ≤ (w.bar e).length := by
    by_contra hlt
    have hlen : (dropEnd s (w.bar e)).length = 0 := by rw [length_dropEnd]; omega
    rw [List.length_eq_zero_iff.1 hlen] at hm'
    cases s <;> simp [endAt?, view] at hm'
  by_cases he : e' = e
  · subst he
    have hmem : m ∈ w.bar e' := by
      obtain ⟨a, ha, hmem⟩ := endAt?_isSome (s := s) (w.ne_nil e')
      rw [hm] at ha
      exact (Option.some.inj ha) ▸ hmem
    have hmem' : m' ∈ w.bar e' := by
      have hne : dropEnd s (w.bar e') ≠ [] := fun h0 => by
        rw [h0] at hm'
        cases s <;> simp [endAt?, view] at hm'
      obtain ⟨a, ha, hmem⟩ := endAt?_isSome (s := s) hne
      rw [hm'] at ha
      exact mem_of_mem_dropEnd ((Option.some.inj ha) ▸ hmem)
    have hface : S.endFace w.bar (e', s) e' = dropEnd s (w.bar e') := by simp [endFace]
    by_cases hs : s' = s
    · subst hs
      have hmi : m i = m' i := by
        by_contra hne
        apply hx
        have hf : m.IsFlip m' ∨ m'.IsFlip m :=
          rel_endAt?_dropEnd (R := fun a b : Matching (S.k e') => a.IsFlip b ∨ b.IsFlip a)
            (fun _ _ h => h.symm) ((w.chain e').imp fun _ _ h => Or.inl h) hm hm'
        have ht := (S.respects_iff_track w.bar).1 hr e'
        refine ribbon_congr (Prod.ext rfl ?_)
        rcases hf with hf | hf
        · exact hf.moved_same (S.track e') (ht m hmem) (ht m' hmem') hne hi₀
        · exact hf.moved_same (S.track e') (ht m' hmem') (ht m hmem) (Ne.symm hne) (Ne.symm hi₀)
      rw [endMap_of_endAt? (x := ⟨(e', s'), i⟩) hm,
        endMap_of_endAt? (b := S.endFace w.bar (e', s')) (x := ⟨(e', s'), i⟩)
          (by rw [hface]; exact hm'), hmi]
    · have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
      subst hs'
      simp only [endMap, hface, endFun, endAt?_not_dropEnd h2]
  · exact endMap_congr (by simp [endFace, he])

/-- **Endpoint actions split, on circles**: the end face at a port of a track-respecting word
has the same vertex circles as the word in every ribbon other than the ribbon of the outermost
letter, provided the face still respects tracks (it does: its matchings are matchings of the
word).  So the endpoint action is the action on one tensor factor. -/
theorem circ_endFace_iff (w : S.Word) (hr : S.Respects w.bar) (P : E × Bool)
    {m m' : Matching (S.k P.1)} (hm : endAt? P.2 (w.bar P.1) = some m)
    (hm' : endAt? P.2 (dropEnd P.2 (w.bar P.1)) = some m') {i₀ : Fin (S.k P.1)}
    (hi₀ : m i₀ ≠ m' i₀) {x y : S.PFoot} (hx : S.ribbon x ≠ S.ribbon ⟨P, i₀⟩) :
    S.Circ (S.endFace w.bar P) x y ↔ S.Circ w.bar x y := by
  obtain ⟨e₀, s₀⟩ := P
  have hne : ∀ e, S.endFace w.bar (e₀, s₀) e ≠ [] := by
    intro e
    by_cases he : e = e₀
    · subst he
      intro h0
      have h0' : dropEnd s₀ (w.bar e) = [] := by simpa [endFace] using h0
      rw [h0'] at hm'
      cases s₀ <;> simp [endAt?, view] at hm'
    · simpa [endFace, he] using w.ne_nil e
  have hr' : S.Respects (S.endFace w.bar (e₀, s₀)) := by
    intro e m₁ hm₁
    by_cases he : e = e₀
    · subst he
      exact hr _ m₁ (mem_of_mem_dropEnd (by simpa [endFace] using hm₁))
    · exact hr e m₁ (by simpa [endFace, he] using hm₁)
  exact circ_iff_of_eqOn_ribbon hne w.ne_nil hr' hr fun z hz =>
    w.endMap_endFace_of_ribbon_ne hr (e₀, s₀) hm hm' hi₀ z (hz ▸ hx)

end Word

end Spine

end ExoticS4.PlanarHom
