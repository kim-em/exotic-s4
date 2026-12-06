module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Sheet projectors and square-zero reduction

The denominator check in X l.8012–8014 and the compatibility of the lifted
sector projections in X l.8081–8087 are statements about the cohomology rings
of the same extended diagram.
-/

public section

namespace ExoticS4.SweepAlgebra

/-- Units lift across a surjective square-zero reduction. This works in
noncommutative rings, as required for the sewn denominators (X l.8012–8014). -/
theorem isUnit_of_squareZero_reduction {A B : Type*} [Ring A] [Ring B] (r : A →+* B)
    (hr : Function.Surjective r) (hker : ∀ x, r x = 0 → x * x = 0)
    {a : A} (ha : IsUnit (r a)) : IsUnit a := by
  obtain ⟨b₀, hab, hba⟩ := isUnit_iff_exists.mp ha
  obtain ⟨b, rfl⟩ := hr b₀
  have nearOne (x : A) (hx : r x = 1) : IsUnit x := by
    have hn : IsNilpotent (1 - x) := ⟨2, by simpa only [pow_two] using
      (hker (1 - x) (by rw [map_sub, map_one, hx, sub_self]))⟩
    simpa only [sub_sub_cancel] using hn.isUnit_one_sub
  obtain ⟨u, hu⟩ := nearOne (a * b) ((map_mul r a b).trans hab)
  obtain ⟨v, hv⟩ := nearOne (b * a) ((map_mul r b a).trans hba)
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨b * ↑u⁻¹, by rw [← mul_assoc, ← hu, Units.mul_inv]⟩,
    ⟨↑v⁻¹ * b, by rw [mul_assoc, ← hv, Units.inv_mul]⟩⟩

/-- The same lifted projector is preserved by each arrow over the reduced
diagram (X l.7997–8001, 8081–8087). The target lift is central, so its
comparison with the image of the source lift only needs idempotence and
agreement after reduction. In particular the arrow may be a placement. -/
theorem map_sheetProjector_of_reduction {A B B₀ : Type*} [Ring A] [Ring B] [Ring B₀]
    (r : B →+* B₀) (hker : ∀ x, r x = 0 → x * x = 0)
    (F : A →+* B) {p : A} {q : B} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hcentral : ∀ x, Commute q x) (hreduction : r (F p) = r q) : F p = q :=
  eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute (hp.map F) hq
    ⟨2, by simpa only [pow_two] using
      (hker (F p - q) (by rw [map_sub, hreduction, sub_self]))⟩
    (hcentral _).symm

end ExoticS4.SweepAlgebra
