module

public import ExoticS4.Lib.Homological.DGCat.BarLength
public import Mathlib.RingTheory.Support

/-!
# Support and the length spectral sequence of a bar

F l.3039–3048 concerns vanishing on the second page. The boundary there can
come from an internal cycle one layer higher.
-/

public section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}
variable (M : C.RightModule) (L : C.LeftModule)

/-- The lift of a first bar boundary has one outer face and no internal component.
F l.3045–3046. -/
theorem bar_d_incl_of_layer_cycle (n : ℕ) (v : (barLayer M L (n + 1)).V)
    (hv : (barLayer M L (n + 1)).d v = 0) :
    (barTensor M L).d (barLayerIncl M L (n + 1) v) =
      barLayerIncl M L n (barOuter M L n v) := by
  simp only [barTensor_d_layerIncl_succ, hv, map_zero, zero_add]

/-- Subtract a first bar boundary and then an internal boundary to shorten a total cycle
(F l.3043–3048, X l.2064–2071). -/
theorem barLengthH_lower_of_bar_boundary (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0)
    (v : (barLayer M L (n + 1)).V) (hv : (barLayer M L (n + 1)).d v = 0)
    (u : (barLayer M L n).V)
    (htop : barLayerProj M L n x = barOuter M L n v + (barLayer M L n).d u) :
    (barTensor M L).cls x hz ∈ barLengthBelowH M L n := by
  let y := x - (barTensor M L).d (barLayerIncl M L (n + 1) v)
  have hy : y ∈ barLength M L n := (barLength M L n).sub_mem hx
    ((bar_d_incl_of_layer_cycle M L n v hv).symm ▸ barLayerIncl_mem_length M L le_rfl _)
  have hdy : (barLayer M L n).d u = barLayerProj M L n y := by
    simp only [y, map_sub, bar_d_incl_of_layer_cycle M L n v hv, barLayerProj_incl,
      htop, add_sub_cancel_left]
  have hz' := barCorrect_closed M L (barCorrect_closed M L hz (n + 1) v) n u
  have heq := GComplex.cls_eq_of_sub_eq_d _ hz hz'
    (barLayerIncl M L (n + 1) v + barLayerIncl M L n u)
    (by simp only [map_add]; abel)
  exact heq.symm ▸ ⟨⟨_, hz'⟩, barCorrect_mem M L n hy u hdy, rfl⟩

/-- The finite-length descent in F l.3039–3048 and X l.2062–2072. The page comparison
must supply a denominator and a cycle whose top term is an internal boundary plus a
first bar boundary. This statement uses direct-sum totalization and works for an
unbounded bar. -/
theorem bar_notMem_support_of_second_page
    {S : Type*} [CommRing S] [Module S (barTensor M L).H] (p : PrimeSpectrum S)
    (hpage : ∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n →
      ∃ s ∉ p.asIdeal, ∃ (x : (barTensor M L).V) (hz : (barTensor M L).d x = 0),
        (barTensor M L).cls x hz = s • ξ ∧ x ∈ barLength M L n ∧
        ∃ (v : (barLayer M L (n + 1)).V) (u : (barLayer M L n).V),
          (barLayer M L (n + 1)).d v = 0 ∧
            barLayerProj M L n x = barOuter M L n v + (barLayer M L n).d u) :
    p ∉ Module.support S (barTensor M L).H := by
  have lower (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
      ∃ s ∉ p.asIdeal, s • ξ ∈ barLengthBelowH M L n := by
    obtain ⟨s, hs, x, hz, hclass, hx, v, u, hv, htop⟩ := hpage n ξ hξ
    exact ⟨s, hs, hclass ▸ barLengthH_lower_of_bar_boundary M L n hx hz v hv u htop⟩
  rw [Module.notMem_support_iff']
  intro ξ
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  induction n generalizing ξ with
  | zero =>
    exact (lower 0 ξ hn).imp fun _ ⟨hs, hzero⟩ =>
      ⟨hs, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hzero⟩
  | succ n ih =>
    exact (lower (n + 1) ξ hn).elim fun s ⟨hs, hsmall⟩ =>
      (ih (s • ξ) (barLengthBelowH_succ M L n ▸ hsmall)).elim fun t ⟨ht, hzero⟩ =>
        ⟨t * s, fun hts => (p.isPrime.mem_or_mem hts).elim ht hs, (mul_smul t s ξ).trans hzero⟩

end ExoticS4.DGCat
