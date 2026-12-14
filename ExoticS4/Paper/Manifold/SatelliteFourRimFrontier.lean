import ExoticS4.Paper.Manifold.SatelliteRimPatchMarkedTransfer

/-!
# Germs on the frontiers of four marked rim patches

For the boundary marking of Paper X, §2.2, lines 652–656 and §2.4, lines 864–883,
pairwise disjoint closures exclude every other correction near each closed
patch. The germ of the assembled comparison therefore agrees with that of
the individual correction, including on the frontier.
-/

open TauCeti Set Topology Manifold
open scoped Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open StandardMarking

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

variable {p : ℕ} {hp : Odd p} {M J : Comparison p hp}
variable {N : Bool × Bool → Comparison p hp} {S : Bool × Bool → Set MarkedSurface}

private theorem fourRim_eventuallyEq
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (S i)) (closure (S j)))
    (hpatch : ∀ i, EqOn J (N i) (S i)) (hoff : EqOn J M (⋃ i, S i)ᶜ)
    (i : Bool × Bool) (x : MarkedSurface) (hx : x ∈ closure (S i))
    (hnear : ∀ᶠ z in 𝓝 x, z ∉ S i → M z = N i z) :
    J =ᶠ[𝓝 x] N i := by
  have havoid : ∀ᶠ z in 𝓝 x, ∀ j, i ≠ j → z ∉ S j := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    have h : x ∈ (closure (S j))ᶜ := disjoint_left.mp (hdisj hij) hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz _ hz'
    exact hz (subset_closure hz')
  filter_upwards [havoid, hnear] with z hz he
  by_cases hi : z ∈ S i
  · exact hpatch i hi
  have hout : z ∉ ⋃ j, S j := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact hz j (fun hij ↦ hi (hij.symm ▸ hj)) hj
  exact (hoff hout).trans (he hi)

private theorem germEq_at_image {x : MarkedSurface} (h : J =ᶠ[𝓝 x] M) :
    BoundaryComparisonGermEq J M (M x) := by
  have he : J.symm (M x) = x := J.symm_apply_eq.mpr h.eq_of_nhds.symm
  rw [BoundaryComparisonGermEq, he, M.symm_apply_apply]
  exact ⟨rfl, h⟩

/-- Given four patches `S i` with pairwise disjoint closures, an assembled comparison `J`
agreeing with `N i` on each `S i` and with `M` off `⋃ i, S i`, and germ agreement of `M`
and `N i` at every frontier point of each `S i`, at every frontier point `x ∈ frontier (S i)`
the assembled comparison `J` agrees with `M` near `x` and `J.symm` agrees with `M.symm` near
`M x` (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem fourRim_frontier_germs
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (S i)) (closure (S j)))
    (hpatch : ∀ i, EqOn J (N i) (S i)) (hoff : EqOn J M (⋃ i, S i)ᶜ)
    (hedge : ∀ i x, x ∈ frontier (S i) → BoundaryComparisonGermEq M (N i) (M x))
    (i : Bool × Bool) (x : MarkedSurface) (hx : x ∈ frontier (S i)) :
    BoundaryComparisonGermEq J M (M x) ∧ J.symm =ᶠ[𝓝 (M x)] M.symm := by
  have he := (hedge i x hx).2
  rw [M.symm_apply_apply] at he
  have hj := fourRim_eventuallyEq hdisj hpatch hoff i x hx.1
    (he.mono fun _ hz _ ↦ hz)
  have h := germEq_at_image (hj.trans he.symm)
  exact ⟨h, h.symm_eventuallyEq⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
