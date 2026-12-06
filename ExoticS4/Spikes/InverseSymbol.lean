module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.OreLocalization.Ring

/-!
# Inverting a vertex symbol in a width quotient

The source of the vertex map in F 2994–3006 is commutative. Its target, the total
cohomology ring of endomorphisms, can be noncommutative. The Ore localization
at the powers of one symbol allows this target in its universal property.
-/

@[expose] public section

namespace ExoticS4.Spikes.InverseSymbol

open OreLocalization

variable {S E : Type*} [CommRing S] [Ring E] (ρ : S →+* E) (θ : S)

/-- The map of X 2235–2237 after absorbing the shift of F 2491–2496. -/
noncomputable def vertexMap (hθ : IsUnit (ρ θ)) : OreLocalization (Submonoid.powers θ) S →+* E :=
  let units := IsUnit.liftRight (ρ.toMonoidHom.domRestrict (Submonoid.powers θ))
    (fun ⟨_, n, rfl⟩ ↦ (map_pow ρ θ n).symm ▸ hθ.pow n)
  universalHom ρ units (fun s ↦ by simp [units, IsUnit.coe_liftRight])

/-- The quotient vertex keeps all the original readings (X 2237–2242). -/
theorem vertexMap_numerator (hθ : IsUnit (ρ θ)) (s : S) :
    vertexMap ρ θ hθ (numeratorHom s) = ρ s :=
  universalHom_commutes ..

/-- Project the right inverse identity to bidegree zero (F 2492–2494, 2965–2974).
The inverse in the total endomorphism ring is homogeneous of opposite bidegree. -/
theorem inverse_mem (G : ℤ × ℤ → AddSubmonoid E) [GradedRing G] {d : ℤ × ℤ}
    (u : Eˣ) (hu : (u : E) ∈ G d) : (↑u⁻¹ : E) ∈ G (-d) := by
  let v := DirectSum.decompose G (↑u⁻¹ : E) (-d)
  have hv : (u : E) * v = 1 := by
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem G hu, add_neg_cancel,
      Units.mul_inv, DirectSum.decompose_of_mem_same G (SetLike.one_mem_graded G)]
  exact (u.inv_eq_of_mul_eq_one_right hv).symm ▸ v.property

/-- The unit θ/1 in the commutative vertex ring, before mapping to the target (X 2237). -/
def leadingUnit : (OreLocalization (Submonoid.powers θ) S)ˣ :=
  numeratorUnit ⟨θ, Submonoid.mem_powers θ⟩

/-- The image of a homogeneous fraction has the numerator degree minus the denominator
degree (F 2492–2494, X 2235–2237). -/
theorem vertexMap_fraction_degree (hθ : IsUnit (ρ θ)) (G : ℤ × ℤ → AddSubmonoid E)
    [GradedRing G] {d b : ℤ × ℤ} (hd : ρ θ ∈ G d) (s : S) (hs : ρ s ∈ G b) (n : ℕ) :
    vertexMap ρ θ hθ (numeratorHom s * (↑(leadingUnit θ)⁻¹ : OreLocalization _ S) ^ n) ∈
      G (b + n • (-d)) := by
  let u := Units.map (vertexMap ρ θ hθ).toMonoidHom (leadingUnit θ)
  have hu : (u : E) = ρ θ := vertexMap_numerator ρ θ hθ θ
  rw [map_mul, map_pow, vertexMap_numerator]
  exact SetLike.mul_mem_graded hs (SetLike.pow_mem_graded n (inverse_mem G u (hu ▸ hd)))

/-- Contract a string prime along its vertex slot (F 3003–3007). Regularity at this
prime would put θ in the contraction, contradicting X 2237, 2242–2244. -/
theorem leading_notMem_stringPrime {T : Type*} [CommRing T]
    (slot : OreLocalization (Submonoid.powers θ) S →+* T) (q : Ideal T) [q.IsPrime] :
    slot (numeratorHom θ) ∉ q :=
  q.notMem_of_isUnit ((leadingUnit θ).isUnit.map slot)

end ExoticS4.Spikes.InverseSymbol
