module

public import ExoticS4.Spikes.AnnularSaddles

/-!
# The return-saddle test on the integral matching Hom

F l.1196–1209, 1229–1232, 1348–1350. A fully cut matching matrix is
diagonal in the boundary pigments. Between two matchings differing by a
saddle, its nonzero entries have equal pigments on the two joined arcs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MatchingModel

open Web Equiv

variable {O R : Type} [Fintype O] [DecidableEq O] [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) {a b : Perm O} {p q : O}
    (hpq : (a⁻¹ * b) p = q)
    {M : Matrix (O → Bool) (O → Bool) R} (hM : Supported (web b) (web a) M)

omit [Invertible (2 : R)] in
include hpq hM in
/-- On the return Hom the two copies of the forward saddle multiply the
colouring entry by the square of the pigment (F l.1229–1232, 1348–1350).
The other cut arcs need no restriction. -/
theorem saddle_sandwich_entry (σ τ : O → Bool) :
    ((web a).saddleMat P p q * M * (web a).saddleMat P p q) σ τ =
      (P.r (σ p) : R) ^ 2 * M σ τ := by
  rw [Web.saddleMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hz : M σ τ = 0
  · simp [hz]
  · obtain rfl : σ = τ := (hM σ τ hz).2.2.1
    have he : σ p = σ q := by simpa only [hpq] using (supported_invariant hM σ hz p).symm
    simp only [chi_pos (And.intro (adm a σ) he), one_mul, pow_two, mul_right_comm]

include hpq in
/-- The sandwich detects equality on the generated integral matching Hom
in each quantum degree (F l.1196–1209, 1348–1350). -/
theorem saddle_sandwich_injective {k : Type} [CommRing k] [Algebra k R] (d : ℤ) :
    Function.Injective (fun m : foamSub P k (web b) (web a) d =>
      (web a).saddleMat P p q * m.val * (web a).saddleMat P p q) := by
  intro m n h; apply Subtype.ext; ext σ τ
  exact ((P.r (σ p)).isUnit.pow 2).mul_left_cancel
    ((saddle_sandwich_entry P hpq m.property.supported σ τ).symm.trans
      ((congrArg (fun f : Matrix _ _ R => f σ τ) h).trans
        (saddle_sandwich_entry P hpq n.property.supported σ τ)))

end ExoticS4.Gl2.Tangle.MatchingModel

namespace ExoticS4.Spikes.AnnularSaddles

open Gl2 Gl2.Tangle Gl2.Tangle.MatchingModel

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]

/-- The actual adjacent-to-nested saddle at feet zero and two detects any
integral return foam, including outside degree zero (F l.1196–1209, 1348–1350). -/
theorem flip_sandwich_injective (P : Pigments R) (d : ℤ) :
    Function.Injective (fun m : foamSub P k (cutWeb true) (cutWeb false) d =>
      (flipFoam (k := k) P false).val * m.val * (flipFoam (k := k) P false).val) :=
  saddle_sandwich_injective P (a := (side false).evenPerm adjacent)
    (b := (side true).evenPerm adjacent) (p := p₀) (q := p₂) (by decide) d

end ExoticS4.Spikes.AnnularSaddles
