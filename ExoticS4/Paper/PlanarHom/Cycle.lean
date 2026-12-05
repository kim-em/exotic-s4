import ExoticS4.Paper.PlanarHom.Propagation
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-!
# Degree-zero cycles of `C/A` (paper X, lines 4070-4114)

The linear form of the propagation argument.  The differential of the cut complex, applied to a
basis word of combined degree zero, is a signed sum of

* internal bar faces, which multiply two adjacent letters and leave all vertex circles digons, and
* end faces, one for each port at which the bar has positive length, which apply the outermost
  flip at the vertex and produce a basis word with one undotted four-interval circle, with
  coefficient `± 1` (the merge of two undotted circles).

These two kinds of faces are distinct basis words, so a chain of degree zero which is a cycle
modulo `A` in particular has vanishing `endBoundary` modulo `A`.  We show that such a chain is
supported on words respecting tracks, i.e. lies in `A`: there are no cycles of combined degree
zero in `C/A`.  The signs `ε` are arbitrary units, so no sign convention needs checking.
-/

namespace ExoticS4.PlanarHom

namespace Spine

variable {E : Type*} [Fintype E] [DecidableEq E] {S : Spine E} {R : Type*} [Semiring R]

open Classical in
/-- The component of the cut-complex differential of a degree-zero chain on the basis words
having a four-interval circle: the signed sum of the end faces at all ports where the bar has
positive length. -/
noncomputable def endBoundary (ε : S.Word → E × Bool → R) (z : S.Word →₀ R) : S.Bars →₀ R :=
  z.sum fun w c => ∑ P ∈ Finset.univ.filter fun P : E × Bool => 2 ≤ (w.bar P.1).length,
    Finsupp.single (S.endFace w.bar P) (ε w P * c)

/-- **No degree-zero cycles in `C/A`** (paper lines 4070-4114).  If the end boundary of a chain
`z` of degree-zero words has zero coefficient on every basis word that does not respect tracks
(as holds when `z` is a cycle modulo the track-respecting subcomplex `A`), then every word in the
support of `z` respects tracks, so `z` is zero in `C/A`.  The signs `ε` of the end faces may be
arbitrary units. -/
theorem respects_of_endBoundary (ε : S.Word → E × Bool → R) (hε : ∀ w P, IsUnit (ε w P))
    (z : S.Word →₀ R) (hz : ∀ F : S.Bars, ¬ S.Respects F → endBoundary ε z F = 0) :
    ∀ w ∈ z.support, S.Respects w.bar := by
  classical
  apply respects_of_closed (↑z.support : Set S.Word)
  intro w hw hr P h2
  by_contra hcon
  push Not at hcon
  have h0 := hz _ (w.not_respects_endFace P hr)
  rw [endBoundary, Finsupp.sum, Finset.sum_apply', Finset.sum_eq_single w] at h0
  · rw [Finset.sum_apply', Finset.sum_eq_single P] at h0
    · rw [Finsupp.single_eq_same] at h0
      exact (Finsupp.mem_support_iff.1 hw) ((hε w P).mul_right_eq_zero.1 h0)
    · intro P' hP' hne
      have := hcon w hw P' (Finset.mem_filter.1 hP').2 (by simpa using hne)
      simp [this]
    · intro hP
      exact (hP (Finset.mem_filter.2 ⟨Finset.mem_univ P, h2⟩)).elim
  · intro w' hw' hne
    rw [Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro P' hP'
    have := hcon w' hw' P' (Finset.mem_filter.1 hP').2 (by simp [hne])
    simp [this]
  · intro hw'
    exact absurd hw hw'

end Spine

end ExoticS4.PlanarHom
