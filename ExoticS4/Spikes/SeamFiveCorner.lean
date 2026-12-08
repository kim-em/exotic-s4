import ExoticS4.Paper.Manifold.SeamData
import ExoticS4.Spikes.ProductBarPages

/-!
# What the relation `[u³, p] = 1` uses, and the homology of the slot tori

Companion to `blueprint/spikes/X-empty-filling-of-O.md` and ledger row PI-fable-x111.

`ProductBarPages.seamFive_commute` shows that the loop `γ₀ = [u³, p]` of seam 5 (`u = q y`)
is trivial in `π₁ O`. Two facts limit what this gives for the torus pair `S¹_C × γ₀`.

* `seamFive_not_commute_overC`: the relations of X (2.5) alone (the mapping torus of the full
  twist at `C` with its corner filling) do not imply `[u³, p] = 1`. So `γ₀` is not
  null-homotopic in `W_C`, the largest piece of `O` in which the circle `S¹_C` of the torus is
  the suspension direction: every null-homotopy of `γ₀` passes through the monodromy at `B`.
  The witness is in the symmetric group on four letters.
* `slot_independent`: at each of the eleven slots the two adjacent regular fibres have
  linearly independent classes in the lattice of Table 1. So no slot torus of `Y = ∂O` has a
  compressing disk in `O`, on either of its two circles or any other slope.
* `seam_cover`, `seam_cover_omit_three`: the incidence of seams and slots. The classes `b_i`
  of the seven seams of `Y' = Y ∖ seam 3` are independent square roots over the slot classes,
  and the eighth is determined up to the sign `u`.
-/

namespace ExoticS4.Spikes.SeamFiveCorner

open Equiv

/-- The relations of X (2.5), in the form used by `ProductBarPages.seamFive_commute` with the
three relations (2.4) at `B` omitted, do not force `u³ = (q y)³` to commute with `p`. -/
theorem seamFive_not_commute_overC :
    ¬ ∀ (G : Type) [Group G] (p q y c : G), Commute c p →
      c⁻¹ * y * c = q * y * y * (q * y)⁻¹ → c * q * y * q ^ 2 = 1 →
      Commute ((q * y) ^ 3) p := by
  intro h
  have := h (Perm (Fin 4)) (swap 1 2) (finRotate 4) (swap 1 3)
    (finRotate 4 * swap 1 3 * finRotate 4 ^ 2)⁻¹ (by rw [commute_iff_eq]; decide) (by decide)
    (by decide)
  rw [commute_iff_eq] at this
  revert this
  decide

/-- The eleven slots of `Y = ∂O` as pairs of seams (X l.666–669, Figure 2). -/
def slots : Fin 11 → Fin 8 × Fin 8 :=
  ![(0, 3), (0, 6), (5, 7), (0, 5), (1, 3), (2, 3), (1, 4), (1, 7), (4, 6), (2, 4), (2, 5)]

/-- The cross product of two integral vectors. -/
def cross (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- At every slot the two adjacent regular fibres are linearly independent in the lattice of
Table 1 (X l.580–595): their cross product is nonzero. -/
theorem slot_independent (e : Fin 11) :
    cross (KnotBar.slopeImage ((slots e).1.castAdd 4))
      (KnotBar.slopeImage ((slots e).2.castAdd 4)) ≠ 0 := by
  decide +revert

/-- Seam `i` is one of the two seams at slot `e`. -/
def incident (e : Fin 11) (i : Fin 8) : Bool := (slots e).1 == i || (slots e).2 == i

/-- A set of seams that meets every slot an even number of times is empty or is the set of all
eight seams. By the trace-product formula `b_i² = ∏_{e at i} t_e` (X l.8062–8067) this says
that the only product of the seam classes `b_i` whose square is a square of slot classes is
the product of all eight, the numerator of the seam-volume operator `u` of X (10.1). -/
theorem seam_cover (S : Finset (Fin 8))
    (h : ∀ e, Even (S.filter fun i => incident e i).card) : S = ∅ ∨ S = Finset.univ := by
  decide +kernel +revert

/-- With seam `3` omitted no nonempty set of seams meets every slot evenly: over the ring of
the eleven slot classes the seven square roots `b_i`, `i ≠ 3`, are independent, so the ring
they generate is a domain. Adjoining `b_3` splits it into the two sectors `u = ±1` of
X Section 13.1. -/
theorem seam_cover_omit_three (S : Finset (Fin 8)) (h3 : 3 ∉ S)
    (h : ∀ e, Even (S.filter fun i => incident e i).card) : S = ∅ := by
  rcases seam_cover S h with rfl | rfl
  · rfl
  · exact absurd (Finset.mem_univ 3) h3

end ExoticS4.Spikes.SeamFiveCorner
