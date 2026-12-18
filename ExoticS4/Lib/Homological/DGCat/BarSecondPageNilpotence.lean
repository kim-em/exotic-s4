module

public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-!
# Local nilpotence from vanishing on the second bar-length page

The bar-length filtration of a direct-sum bar complex (F l.3017–3021) has first page given by
internal cohomology and second page given by the homology of the bar face differential
(F l.3039–3047). F l.3828–3833 argues that an operator whose action vanishes on the second
page is locally nilpotent on total cohomology: the top-length component of a cycle is an
internal boundary plus a first bar boundary, subtracting the corresponding primitives lowers
the length, and iterating over the finitely many lengths kills a given class.

This file proves that statement over any commutative ring:
`barTotalH_torsion_of_pageTwo`. The first-page analogue is
`WidthProductBar.barTotalH_torsion_of_layers` (F l.3039–3048).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open GComplex TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- If the action is locally nilpotent on the second length page, one application lowers the
length of a cohomology class up to a power (F l.3828–3830). -/
theorem barLengthH_lower_of_pageTwo_torsion
    (f : Module.End k (barTensor M L).V)
    (hf : PreservesLengthLinear M L f)
    (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (n : ℕ)
    (kill : ∀ η, ∃ j : ℕ, (barPageTwoMap M L f hf hc n ^ j) η = 0)
    {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    ∃ j : ℕ, (GComplex.mapTotalH f hc ^ j) ξ ∈ barLengthBelowH M L n := by
  let ⟨⟨x, hz⟩, hx, he⟩ := hξ
  let η := barPageTwoClass M L n (barPageOneTop M L n x hx hz)
  let ⟨j, hj⟩ := kill η
  have len : ∀ r : ℕ, (f ^ r) x ∈ barLength M L n :=
    Nat.rec (by simpa using hx) (fun r h => by
      simpa only [pow_succ', mul_apply_eq_comp] using hf n _ h)
  have closed : ∀ r : ℕ, (barTensor M L).d ((f ^ r) x) = 0 :=
    Nat.rec (by simpa only [pow_zero, one_apply_eq_self] using
      (show (barTensor M L).d x = 0 from hz)) (fun r h =>
        by simpa only [pow_succ', mul_apply_eq_comp] using (map_closed_of_comm f hc h))
  have cls : ∀ r : ℕ, (GComplex.mapTotalH f hc ^ r) ξ =
      (barTensor M L).cls ((f ^ r) x) (closed r) :=
    Nat.rec (by simpa only [pow_zero, one_apply_eq_self] using
      (show ξ = (barTensor M L).cls x hz from he.symm)) (fun r h =>
        by simp only [pow_succ', mul_apply_eq_comp, h, mapTotalH_cls])
  have cap : ∀ r : ℕ, (barPageTwoMap M L f hf hc n ^ r) η =
      barPageTwoClass M L n (barPageOneTop M L n ((f ^ r) x) (len r) (closed r)) :=
    Nat.rec (by simp [η]) (fun r ih => by
      simp only [pow_succ', mul_apply_eq_comp, ih]
      exact barPageTwoMap_top M L f hf hc n ((f ^ r) x) (len r) (closed r))
  exact ⟨j, cls j ▸ barLengthH_lower_of_pageTwo_zero M L n (len j) (closed j)
    ((cap j).symm.trans hj)⟩

/-- Local nilpotence on the second length page implies local nilpotence on total bar
cohomology (F l.3823–3833). -/
theorem barTotalH_torsion_of_pageTwo
    (f : Module.End k (barTensor M L).V)
    (hf : PreservesLengthLinear M L f)
    (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (kill : ∀ n η, ∃ j : ℕ, (barPageTwoMap M L f hf hc n ^ j) η = 0)
    (ξ : (barTensor M L).H) :
    ∃ j : ℕ, (GComplex.mapTotalH f hc ^ j) ξ = 0 := by
  have allStages : ∀ n ζ, ζ ∈ barLengthH M L n →
      ∃ j : ℕ, (GComplex.mapTotalH f hc ^ j) ζ = 0 :=
    Nat.rec (fun _ h => by
      obtain ⟨j, hj⟩ := barLengthH_lower_of_pageTwo_torsion M L f hf hc 0 (kill 0) h
      exact ⟨j, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hj⟩)
      (fun n ih ζ h =>
        let ⟨j, hj⟩ := barLengthH_lower_of_pageTwo_torsion M L f hf hc (n + 1) (kill _) h
        let ⟨r, hr⟩ := ih _ (barLengthBelowH_succ M L n ▸ hj)
        ⟨r + j, by simpa only [pow_add, mul_apply_eq_comp] using hr⟩)
  let ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  exact allStages n ξ hn

/-- The special case in which the second-page action is zero, as stated in F l.3828–3830.
`barTotalH_torsion_of_pageTwo_zero` follows from `barTotalH_torsion_of_pageTwo`. -/
theorem barTotalH_torsion_of_pageTwo_zero
    (f : Module.End k (barTensor M L).V)
    (hf : PreservesLengthLinear M L f)
    (hc : ∀ x, f ((barTensor M L).d x) = (barTensor M L).d (f x))
    (kill : ∀ n, barPageTwoMap M L f hf hc n = 0)
    (ξ : (barTensor M L).H) :
    ∃ j : ℕ, (GComplex.mapTotalH f hc ^ j) ξ = 0 :=
  barTotalH_torsion_of_pageTwo M L f hf hc
    (fun n η => ⟨1, by rw [pow_one, kill n, LinearMap.zero_apply]⟩) ξ

end ExoticS4.DGCat
