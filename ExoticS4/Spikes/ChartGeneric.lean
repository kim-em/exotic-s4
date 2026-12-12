import ExoticS4.Spikes.ProductBarPages
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The chart conditions of X Theorem 8.5 as one nonzero polynomial

X l.5518–5522 justifies the denominators of the classical charts in two sentences:

> For pants the reducibility polynomial is still nonzero on any of the prescribed coordinate
> diagonals. For the punctured torus the two self traces and the external trace use three
> independent polygon coordinates. The generic polygon trace assignments avoid these divisors.

The second sentence is true for the product handlebody at `45` and false for a product bar at
`03`, where the first self strip and the external strip both lie on polygon `0`
(`ExoticS4/Spikes/ProductBarPages.lean`, ledger row PI-fable-prodbara). It is also more than
is used. What the third sentence needs is:

> (repair) On each page the conditions are the nonvanishing of finitely many polynomials in
> the polygon traces, none of which vanishes identically on the prescribed coordinate
> diagonal of that page.

`chartProduct v` is the product of all of them, for pants and punctured tori and both signs
of each external trace, written in the four ordinary polygon traces `v = (x, y, X, Y)` with
the diagonals of X Table 1 and (2.3) substituted.

* `chartConditions_of_chartProduct`: where `chartProduct v ≠ 0`, every chart condition holds,
  for the product bars in all three positions (`ChartConditions`) and hence for the knot
  spheres, whose only punctured-torus page is bar `45` (`KnotChartConditions`).
* `chartPoly_ne_zero`: the polynomial is not zero: it does not vanish at the product-bar pin.
* `chartConditions_of_algebraicIndependent`: algebraically independent polygon traces satisfy
  all chart conditions. This is the third sentence, with no appeal to independence of the three
  coordinates of a page.
-/

namespace ExoticS4.Spikes.ProductBarPages

/-- The chart conditions of X Theorem 8.5 that occur for the knot spheres: regular semisimple
polygon holonomies, the punctured-torus page of the product handlebody `45`, and the pants of
the eight seams restricted to their diagonals. -/
structure KnotChartConditions {k : Type*} [Field k] (t : Fin 4 → k) (e : k) : Prop where
  /-- Every polygon holonomy is regular semisimple (X l.5490–5491, 5518). -/
  regular : ∀ j, t j ≠ 0 ∧ t j ≠ 4
  /-- Bar `45`: self strips on polygons `2`, `0`, external strip on polygon `3`. -/
  bar45 : torusDisc (t 2) (t 0) e ≠ 0 ∧ torusNorm (t 2) (t 0) (t 3) ≠ 0
  /-- The pants of seams `0` to `5`. -/
  seams : pantsRed (t 0) (t 0) (t 0) ≠ 0 ∧ pantsRed (t 1) (t 2) (t 2) ≠ 0 ∧
    pantsRed (t 1) (t 3) (t 3) ≠ 0 ∧ pantsRed (t 0) (t 1) (t 1) ≠ 0 ∧
    pantsRed (t 2) (t 3) (t 2) ≠ 0 ∧ pantsRed (t 0) (t 3) (t 0) ≠ 0

/-- The conditions for three product bars contain those for the knot spheres. -/
theorem ChartConditions.toKnot {k : Type*} [Field k] {t : Fin 4 → k} {e : Fin 3 → k}
    (h : ChartConditions t e) : KnotChartConditions t (e 2) :=
  ⟨h.regular, h.bar45, h.seams⟩

section Product

variable {A : Type*} [CommRing A]

/-- The product of all chart denominators in the ordinary polygon traces `v = (x, y, X, Y)`:
regularity of the four polygons, the discriminants of the three punctured-torus pages for both
signs of the external trace together with their norms, and the six pants. -/
def chartProduct (v : Fin 4 → A) : A :=
  (∏ j, v j ^ 2 * (v j ^ 2 - 4)) *
  (torusDisc (v 0 ^ 2) (v 1 ^ 2) (v 0) * torusDisc (v 0 ^ 2) (v 1 ^ 2) (-v 0) *
    torusNorm (v 0 ^ 2) (v 1 ^ 2) (v 0 ^ 2)) *
  (torusDisc (v 2 ^ 2) (v 3 ^ 2) (v 1) * torusDisc (v 2 ^ 2) (v 3 ^ 2) (-v 1) *
    torusNorm (v 2 ^ 2) (v 3 ^ 2) (v 1 ^ 2)) *
  (torusDisc (v 2 ^ 2) (v 0 ^ 2) (v 3) * torusDisc (v 2 ^ 2) (v 0 ^ 2) (-v 3) *
    torusNorm (v 2 ^ 2) (v 0 ^ 2) (v 3 ^ 2)) *
  (pantsRed (v 0 ^ 2) (v 0 ^ 2) (v 0 ^ 2) * pantsRed (v 1 ^ 2) (v 2 ^ 2) (v 2 ^ 2) *
    pantsRed (v 1 ^ 2) (v 3 ^ 2) (v 3 ^ 2) * pantsRed (v 0 ^ 2) (v 1 ^ 2) (v 1 ^ 2) *
    pantsRed (v 2 ^ 2) (v 3 ^ 2) (v 2 ^ 2) * pantsRed (v 0 ^ 2) (v 3 ^ 2) (v 0 ^ 2))

/-- `chartProduct` commutes with ring homomorphisms. -/
theorem map_chartProduct {B : Type*} [CommRing B] (f : A →+* B) (v : Fin 4 → A) :
    f (chartProduct v) = chartProduct (fun j => f (v j)) := by
  simp [chartProduct, torusDisc, torusNorm, pantsRed, Fin.prod_univ_four, map_ofNat]

end Product

/-- **The repaired form of X l.5518–5522.** Where the one polynomial `chartProduct` does not
vanish, every chart condition holds, for each choice of the signs of the external traces. In
bar `03` the external trace is the first self trace: no independence is used. -/
theorem chartConditions_of_chartProduct {k : Type*} [Field k] (v : Fin 4 → k)
    (h : chartProduct v ≠ 0) (s : Fin 3 → Bool) :
    ChartConditions (fun j => v j ^ 2)
      ![bif s 0 then -v 0 else v 0, bif s 1 then -v 1 else v 1,
        bif s 2 then -v 3 else v 3] := by
  simp only [chartProduct, Fin.prod_univ_four, mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, ⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, b3⟩, ⟨c1, c2⟩, c3⟩,
    ⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩ := h
  have hb : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
  refine ⟨fun j => ?_, ?_, ?_, ?_, ⟨p0, p1, p2, p3, p4, p5⟩⟩
  · fin_cases j
    · exact ⟨r0.1, sub_ne_zero.mp r0.2⟩
    · exact ⟨r1.1, sub_ne_zero.mp r1.2⟩
    · exact ⟨r2.1, sub_ne_zero.mp r2.2⟩
    · exact ⟨r3.1, sub_ne_zero.mp r3.2⟩
  · rcases hb (s 0) with e | e <;> simp [e, a1, a2, a3]
  · rcases hb (s 1) with e | e <;> simp [e, b1, b2, b3]
  · rcases hb (s 2) with e | e <;> simp [e, c1, c2, c3]

/-- The chart denominators as a polynomial in the four polygon traces. -/
noncomputable def chartPoly : MvPolynomial (Fin 4) ℚ := chartProduct MvPolynomial.X

theorem aeval_chartPoly {k : Type*} [Field k] [Algebra ℚ k] (v : Fin 4 → k) :
    MvPolynomial.aeval v chartPoly = chartProduct v := by
  rw [chartPoly, ← AlgHom.coe_toRingHom, map_chartProduct]
  simp

/-- The chart polynomial is not zero: it does not vanish at the product-bar pin
`(x, y, X, Y) = (-77/20, -5/2, 5/2, 28/5)`. -/
theorem chartPoly_ne_zero : chartPoly ≠ 0 := by
  intro h
  have h0 := aeval_chartPoly (k := ℚ) ![-77 / 20, -5 / 2, 5 / 2, 28 / 5]
  rw [h, map_zero] at h0
  revert h0
  simp [chartProduct, torusDisc, torusNorm, pantsRed, Fin.prod_univ_four]
  norm_num

/-- **Generic polygon trace assignments avoid the chart divisors** (X l.5521–5522), for the
knot spheres and for product bars in every position: algebraically independent polygon traces
satisfy every chart condition. -/
theorem chartConditions_of_algebraicIndependent {k : Type*} [Field k] [Algebra ℚ k]
    (v : Fin 4 → k) (hv : AlgebraicIndependent ℚ v) (s : Fin 3 → Bool) :
    ChartConditions (fun j => v j ^ 2)
      ![bif s 0 then -v 0 else v 0, bif s 1 then -v 1 else v 1,
        bif s 2 then -v 3 else v 3] := by
  refine chartConditions_of_chartProduct v ?_ s
  rw [← aeval_chartPoly]
  exact (map_ne_zero_iff _ hv).mpr chartPoly_ne_zero

end ExoticS4.Spikes.ProductBarPages
