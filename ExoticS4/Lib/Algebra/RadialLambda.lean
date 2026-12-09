/-
The winding lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}` of paper X §7.3.
-/
module

public import Mathlib

/-!
# The radial grading lattice `Λ` and a 2-cocycle on it

Paper X, §7.3, around l.5140–5170: "the possible labels form the lattice
`Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}`". `d` is the total signed angular winding of a web,
weighted by counting a red strand twice, and `n` is the integer winding of the underlying arc
of an embedded bare strand. The lattice `Λ` is the kernel of the mod-2 reduction
`Λ → ℤ/2`, `(d, n) ↦ d - n`.

Paper X l.5161–5174 records that, up to that label, "choices of product identifications of the
lines give a scalar associator cocycle on `Λ`"; that associator is a 3-cocycle on the monoidal
category of radial-fiber lines, not a function of two lattice elements. This file does not
formalize that 3-cocycle. It proves, for the determinant pairing on the underlying lattice,
the elementary 2-cocycle identity `detPair u v + detPair (u+v) w = detPair v w + detPair u (v+w)`
(and its half-`2` form). The paper's appeal to `H³(ℤ², kˣ) = 0` to trivialize the radial
associator is a separate statement and is not formalized here either.

What is proved, exactly:

* `radialLattice` and `radialLatticeAddSubgroup`: the lattice and its additive subgroup
  structure.
* `detPair`: the unnormalized determinant pairing `detPair u v = u.1 * v.2 - u.2 * v.1`
  (not divided by `2`).
* `detPair_even`: on `Λ`, `detPair u v` is even. Hence `detPair u v / 2` is an integer on
  `Λ × Λ` (the integer that the normalized expression `ω := detPair / 2` denotes).
* `detPair_cocycle`: the 2-cocycle identity `detPair u v + detPair (u+v) w = detPair v w +
  detPair u (v+w)` holds in `ℤ²` for arbitrary `u v w` (no lattice hypothesis needed).
* `detPair_cocycle_div_two`: the same identity with every term divided by `2`, valid on
  `Λ × Λ × Λ` because each term is even there (`detPair_even`). This is a 2-cocycle identity
  for the normalized pairing `detPair / 2`; it is not, and does not imply, the trivialization
  of the radial associator.
-/

@[expose] public section

namespace ExoticS4.RadialLambda

/-- The grading lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}` used for the radial strand
(X l.5080). -/
def radialLattice : Set (ℤ × ℤ) := {p | p.1 ≡ p.2 [ZMOD 2]}

theorem mem_radialLattice_iff {p : ℤ × ℤ} : p ∈ radialLattice ↔ p.1 ≡ p.2 [ZMOD 2] := Iff.rfl

/-- The lattice `Λ` is an additive subgroup of `ℤ²`. -/
def radialLatticeAddSubgroup : AddSubgroup (ℤ × ℤ) where
  carrier := radialLattice
  zero_mem' := by simp [radialLattice]
  add_mem' := by
    rintro ⟨d₁, n₁⟩ ⟨d₂, n₂⟩ h₁ h₂
    show (d₁ + d₂) ≡ (n₁ + n₂) [ZMOD 2]
    exact Int.ModEq.add h₁ h₂
  neg_mem' := by
    rintro ⟨d, n⟩ h
    show (-d) ≡ -n [ZMOD 2]
    exact Int.ModEq.neg h

/-- The unnormalized determinant pairing `(u, v) ↦ u.1 * v.2 - u.2 * v.1` on `ℤ²`. The
normalized quantity used for the lattice pairing is `detPair u v / 2`, which is an integer on
`Λ × Λ` by `detPair_even`. -/
def detPair (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

theorem detPair_even {u v : ℤ × ℤ} (hu : u ∈ radialLattice) (hv : v ∈ radialLattice) :
    Even (detPair u v) := by
  obtain ⟨d₁, n₁⟩ := u
  obtain ⟨d₂, n₂⟩ := v
  have h₁ : d₁ ≡ n₁ [ZMOD 2] := hu
  have h₂ : d₂ ≡ n₂ [ZMOD 2] := hv
  -- d₁*n₂ - d₂*n₁ is even because d₁ ≡ n₁, d₂ ≡ n₂ mod 2
  obtain ⟨a, ha⟩ : ∃ a : ℤ, d₁ - n₁ = 2 * a := by
    refine ⟨(d₁ - n₁) / 2, ?_⟩
    have h1 : d₁ % 2 = n₁ % 2 := h₁
    omega
  obtain ⟨b, hb⟩ : ∃ b : ℤ, d₂ - n₂ = 2 * b := by
    refine ⟨(d₂ - n₂) / 2, ?_⟩
    have h2 : d₂ % 2 = n₂ % 2 := h₂
    omega
  rw [show d₁ = n₁ + 2 * a from by omega, show d₂ = n₂ + 2 * b from by omega]
  exact ⟨a * n₂ - b * n₁, by simp [detPair]; ring⟩

/-- The 2-cocycle identity for the determinant pairing, stated on all of `ℤ²`:
`detPair u v + detPair (u + v) w = detPair v w + detPair u (v + w)`, i.e. the factor set
`ω u v = detPair u v` satisfies `ω u v * ω (u+v) w = ω v w * ω u (v+w)` in the additive group.
No hypothesis on `u v w` is needed; it is an identity in `ℤ`. -/
theorem detPair_cocycle (u v w : ℤ × ℤ) :
    detPair u v + detPair (u.1 + v.1, u.2 + v.2) w =
      detPair v w + detPair u (v.1 + w.1, v.2 + w.2) := by
  simp only [detPair]
  ring

/-- Alias of `detPair_even` under a name that notes the intended use (an integer-valued
normalized pairing on `Λ`). Kept for call-site readability. -/
theorem detPair_even_of_mem {u v : ℤ × ℤ} (hu : u ∈ radialLattice) (hv : v ∈ radialLattice) :
    Even (detPair u v) := detPair_even hu hv

/-- The 2-cocycle identity for the normalized pairing `detPair / 2` on `Λ`:
`ω(u, v) + ω(u + v, w) = ω(v, w) + ω(u, v + w)` with `ω x y := detPair x y / 2`, each term an
integer by `detPair_even`. This is a 2-cocycle (associator-shaped in the last two arguments), not
the 3-cocycle of the radial associator discussed in the paper. -/
theorem detPair_cocycle_div_two (u v w : ℤ × ℤ) (hu : u ∈ radialLattice) (hv : v ∈ radialLattice)
    (hw : w ∈ radialLattice) :
    detPair u v / 2 + detPair (u.1 + v.1, u.2 + v.2) w / 2 =
      detPair v w / 2 + detPair u (v.1 + w.1, v.2 + w.2) / 2 := by
  have h1 : Even (detPair u v) := detPair_even hu hv
  have h2 : Even (detPair (u.1 + v.1, u.2 + v.2) w) := by
    apply detPair_even
    · exact radialLatticeAddSubgroup.add_mem hu hv
    · exact hw
  have h3 : Even (detPair v w) := detPair_even hv hw
  have h4 : Even (detPair u (v.1 + w.1, v.2 + w.2)) := by
    apply detPair_even hu
    exact radialLatticeAddSubgroup.add_mem hv hw
  have hsum := detPair_cocycle u v w
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  obtain ⟨d, hd⟩ := h4
  rw [ha, hb, hc, hd] at hsum
  omega

end ExoticS4.RadialLambda
