/- The secondary differential on the unit class of γ_(2,1) ⊗ c_C (X 3947–3953, 4030–4046). -/
import ExoticS4.Paper.PageEstimate.UnitClassCube

/-!
# The zig-zag `⟨D, D, u⟩ = ± θ` in the cut complex

Section 2 of `blueprint/spikes/X-cut-complex-unit-class.md`. The cut complex of
Proposition X:7.2 (X 4030–4046) for `hom(1, γ_(2,1) ⊗ c_C)` on the four-holed sphere has two
feet on each of the four edges `V0, V1, H0, H1` of the pillowcase. A chain is a state of the
cube, a resolution degree `r_e ≥ 0` at every edge, and a label `1` or `X` on every circle of
the front and of the back face. The differential is the cube differential `D` plus
`∂ = (-1)^{|s|} Σ_e ± ∂_e`, where `∂_e` lowers `r_e` and is `X^f_e - X^b_e` for `r_e` odd.

The four states `1100, 1101, 1110, 1111` are closed under the saddles (the crossings `2`
and `3` are the only ones in resolution zero at `1100`), so with `|r| ≤ 2` they span a
subcomplex, the truncation to resolution degrees at most two. This file is that window.

* `window_isComplex`, `total_total`: `(D + ∂)² = 0` on the window.
* `unitClass`: `u = X_{F₀} - X_{B₁}` on `1100` (a dot on one contractible circle minus a dot
  on the other), the class of `unitClass_cocycle` in `PageEstimate/UnitClassCube.lean`.
* `homotopy`: `v = [1101; V0] + [1110; V1]`. `theta`: `θ = [1111; V1] - [1111; V0]`, the class
  `dX` of `HH₁(K[X]/(X²))` carried once around `c_B` on the top state `c_B c_B`.
* `unitClass_zigzag`: **`(D + ∂)(u + v) = -θ`**, over every commutative ring. Componentwise:
  `cube_unitClass_add_del_homotopy` (`D u + ∂ v = 0`), `cube_homotopy` (`D v = -θ`).
* `theta_cycle`: `(D + ∂) θ = 0`.
* `del_injective_1101`, `del_injective_1110`: on the chains `Σ_e c_e [s; e]` with every
  circle labelled `1`, at the two states of height one, `∂` is injective.
* `theta_notMem`: **`θ ∉ im ∂ + D(ker ∂)`** in the window, over a nontrivial ring. So `θ` is
  not zero on the second page of the filtration by resolution degree, and
  `unitClass_zigzag` is a nonzero secondary differential `d₂ u = ± θ`.

**Reading.** The unit class is forbidden by Proposition X:7.2(2) with bending
(`Hom^{δ=0}(γ_(2,1), c_C) = 0`). In the cut complex it dies on the third page, against the
class of bidegree `(-1, 2)` on the essential curve `c_B`, with coefficients `± 1`: the
statement of X is consistent on this stack in every characteristic. Resolution degrees three
and more do not map to the bidegree of `θ` (the resolution differential lowers `|r|` by one),
so the truncation loses nothing for `theta_notMem`.

Encoding. A basis vector is `(81 * s + ρ, S)`: the state `s ∈ {0, 1, 2, 3}` for
`1100, 1101, 1110, 1111`, the resolution degrees `ρ = r_{V0} + 3 r_{V1} + 9 r_{H0} + 27 r_{H1}`
in base three, and `S` the bit mask of the circles carrying `X`. Circles: front `F₀, F₁,
F₂` are `0, 1, 2` and back `B₀, B₁, B₂` are `3, 4, 5`; the merged circles `F₀₁`, `B₀₁` are
`0`, `3`. The closing arcs: `F₀ ∋ V1`, `F₁ ∋ V0, H1`, `F₂ ∋ H0`, `B₀ ∋ V1`, `B₁ ∋ V0, H0`,
`B₂ ∋ H1`.
-/

noncomputable section

open ExoticS4.PageTrace.Cube

namespace ExoticS4.PageTrace.CutWindow

/-- Front faces merged (states `1101`, `1111`). -/
def frontMerged (s : ℕ) : Bool := s = 1 || s = 3

/-- Back faces merged (states `1110`, `1111`). -/
def backMerged (s : ℕ) : Bool := s = 2 || s = 3

/-- The front circle through the closing arc at the edge `e` (`0, 1, 2, 3` for
`V0, V1, H0, H1`). -/
def frontCircle (s e : ℕ) : ℕ :=
  let c := if e = 1 then 0 else if e = 2 then 2 else 1
  if frontMerged s && c = 1 then 0 else c

/-- The back circle through the closing arc at the edge `e`. -/
def backCircle (s e : ℕ) : ℕ :=
  let c := if e = 1 then 3 else if e = 3 then 5 else 4
  if backMerged s && c = 4 then 3 else c

/-- A dot on the circle `c`. -/
def dot (c S : ℕ) : List ℕ := if S.testBit c then [] else [S ||| 2 ^ c]

/-- The resolution degree at the edge `e`. -/
def digit (ρ e : ℕ) : ℕ := ρ / 3 ^ e % 3

/-- The saddles out of a state: sign, target state and the merge. -/
def saddles : ℕ → List (ℤ × ℕ × Saddle)
  | 0 => [(1, 1, .merge 0 1 0), (1, 2, .merge 3 4 3)]
  | 1 => [(1, 3, .merge 3 4 3)]
  | 2 => [(-1, 3, .merge 0 1 0)]
  | _ => []

/-- The cube differential `D` of a basis vector. -/
def cubeGen (g : Gen) : List (ℤ × Gen) :=
  (saddles (g.1 / 81)).flatMap fun t =>
    (t.2.2.apply g.2).map fun S => (t.1, (81 * t.2.1 + g.1 % 81, S))

/-- The resolution differential `∂ = (-1)^{|s|} Σ_e (-1)^{r_1 + ⋯ + r_{e-1}} ∂_e` of a basis
vector, where `∂_e` lowers `r_e` by one and is `X^f_e - X^b_e` for `r_e` odd and
`X^f_e + X^b_e` for `r_e` even. -/
def delGen (g : Gen) : List (ℤ × Gen) :=
  let s := g.1 / 81
  let ρ := g.1 % 81
  let ε : ℤ := if s = 1 || s = 2 then -1 else 1
  (List.range 4).flatMap fun e =>
    let r := digit ρ e
    if r = 0 then []
    else
      let σ : ℤ := if ((List.range e).map (digit ρ)).sum % 2 = 0 then ε else -ε
      let τ : ℤ := if r % 2 = 1 then -σ else σ
      ((dot (frontCircle s e) g.2).map fun S => (σ, (g.1 - 3 ^ e, S))) ++
        ((dot (backCircle s e) g.2).map fun S => (τ, (g.1 - 3 ^ e, S)))

/-- The total differential of a basis vector. -/
def totalGen (g : Gen) : List (ℤ × Gen) := cubeGen g ++ delGen g

/-- Extend a map on basis vectors to lists of terms. -/
def mapList (f : Gen → List (ℤ × Gen)) (L : List (ℤ × Gen)) : List (ℤ × Gen) :=
  L.flatMap fun t => (f t.2).map fun t' => (t.1 * t'.1, t'.2)

variable (R : Type) [CommRing R]

/-- The linear map of a map on basis vectors. -/
def lin (f : Gen → List (ℤ × Gen)) : (Gen →₀ R) →ₗ[R] (Gen →₀ R) :=
  Finsupp.lsum R fun g => LinearMap.toSpanSingleton R (Gen →₀ R) (chain R (f g))

variable {R}

@[simp] theorem lin_single (f : Gen → List (ℤ × Gen)) (g : Gen) (r : R) :
    lin R f (Finsupp.single g r) = r • chain R (f g) := by
  simp [lin]

theorem lin_chain (f : Gen → List (ℤ × Gen)) (L : List (ℤ × Gen)) :
    lin R f (chain R L) = chain R (mapList f L) := by
  induction L with
  | nil => simp [mapList]
  | cons t L ih =>
    rw [chain_cons, map_add, ih, lin_single]
    have : mapList f (t :: L) = ((f t.2).map fun t' => (t.1 * t'.1, t'.2)) ++ mapList f L := by
      simp [mapList]
    rw [this, chain_append]
    congr 1
    generalize f t.2 = M
    induction M with
    | nil => simp
    | cons s M ihM =>
      simp only [List.map_cons, chain_cons, smul_add, ihM, Finsupp.smul_single, smul_eq_mul,
        Int.cast_mul]

/-- The coefficient of a basis vector in the image of a chain. -/
theorem lin_apply (f : Gen → List (ℤ × Gen)) (w : Gen →₀ R) (t : Gen) :
    lin R f w t = w.sum fun g r => r * (coeffAt (f g) t : R) := by
  simp [lin, Finsupp.lsum_apply, Finsupp.sum_apply, chain_apply]

/-- The coefficient vanishes when every term does. -/
theorem lin_apply_eq_zero (f : Gen → List (ℤ × Gen)) (w : Gen →₀ R) (t : Gen)
    (h : ∀ g, w g = 0 ∨ coeffAt (f g) t = 0) : lin R f w t = 0 := by
  rw [lin_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  rcases h g with h | h <;> simp [h]

/-- The coefficient when a single basis vector contributes. -/
theorem lin_apply_eq_single (f : Gen → List (ℤ × Gen)) (w : Gen →₀ R) (t g₀ : Gen)
    (h : ∀ g, w g ≠ 0 → g ≠ g₀ → coeffAt (f g) t = 0) :
    lin R f w t = w g₀ * (coeffAt (f g₀) t : R) := by
  rw [lin_apply]
  refine Finset.sum_eq_single g₀ (fun g hg hne => ?_) fun hg => ?_
  · beta_reduce
    rw [h g (Finsupp.mem_support_iff.mp hg) hne, Int.cast_zero, mul_zero]
  · beta_reduce
    rw [Finsupp.notMem_support_iff.mp hg, zero_mul]

variable (R) in
/-- The cube differential `D` on the window. -/
abbrev cube : (Gen →₀ R) →ₗ[R] (Gen →₀ R) := lin R cubeGen

variable (R) in
/-- The resolution differential `∂` on the window. -/
abbrev del : (Gen →₀ R) →ₗ[R] (Gen →₀ R) := lin R delGen

variable (R) in
/-- The total differential `D + ∂` on the window. -/
abbrev total : (Gen →₀ R) →ₗ[R] (Gen →₀ R) := lin R totalGen

theorem total_eq : total R = cube R + del R := by
  refine Finsupp.lhom_ext fun g r => ?_
  simp [totalGen, chain_append]

/-- The basis vectors of the window: four states, `|r| ≤ 2`, any labels on the six circle
names. -/
def gens : List Gen :=
  (List.range 4).flatMap fun s =>
    ((List.range 81).filter fun ρ => ((List.range 4).map (digit ρ)).sum ≤ 2).flatMap fun ρ =>
      (List.range 64).map fun S => (81 * s + ρ, S)

/-- `(D + ∂)² = 0` on the window, coefficient by coefficient. -/
theorem window_isComplex : ∀ g ∈ gens, ∀ t ∈ mapList totalGen (totalGen g),
    coeffAt (mapList totalGen (totalGen g)) t.2 = 0 := by
  decide +kernel

/-- `(D + ∂)² = 0` on every basis vector of the window. -/
theorem total_total {g : Gen} (hg : g ∈ gens) (r : R) :
    total R (total R (Finsupp.single g r)) = 0 := by
  rw [lin_single, map_smul, lin_chain, chain_eq_zero (window_isComplex g hg), smul_zero]

/-- The unit class `u = X_{F₀} - X_{B₁}` on the state `1100`, in resolution degree zero. -/
def unitTerms : List (ℤ × Gen) := [(1, (0, 2 ^ 0)), (-1, (0, 2 ^ 4))]

/-- The homotopy `v = [1101; V0] + [1110; V1]`, all circles labelled `1`. -/
def homotopyTerms : List (ℤ × Gen) := [(1, (81 * 1 + 1, 0)), (1, (81 * 2 + 3, 0))]

/-- The class `θ = [1111; V1] - [1111; V0]`, all circles labelled `1`. -/
def thetaTerms : List (ℤ × Gen) := [(1, (81 * 3 + 3, 0)), (-1, (81 * 3 + 1, 0))]

variable (R) in
/-- The unit class as a chain. -/
abbrev unitClass : Gen →₀ R := chain R unitTerms

variable (R) in
/-- The homotopy as a chain. -/
abbrev homotopy : Gen →₀ R := chain R homotopyTerms

variable (R) in
/-- The class `θ` as a chain. -/
abbrev theta : Gen →₀ R := chain R thetaTerms

/-- The unit class is closed for the resolution differential (it has `r = 0`). -/
theorem del_unitClass : del R (unitClass R) = 0 := by
  rw [lin_chain]; exact chain_eq_zero (by decide)

/-- `D u + ∂ v = 0`: the cube differential of the unit class is a boundary of the resolution
differential, so `u` is a cocycle of the first page. -/
theorem cube_unitClass_add_del_homotopy : cube R (unitClass R) + del R (homotopy R) = 0 := by
  rw [lin_chain, lin_chain, ← chain_append]; exact chain_eq_zero (by decide)

/-- `D v = -θ`. -/
theorem cube_homotopy : cube R (homotopy R) = -theta R := by
  rw [eq_neg_iff_add_eq_zero, lin_chain, ← chain_append]; exact chain_eq_zero (by decide)

/-- **The zig-zag.** `(D + ∂)(u + v) = -θ` over every commutative ring: the secondary
differential of the unit class of `γ_(2,1) ⊗ c_C` is `± θ`, with unit coefficients. -/
theorem unitClass_zigzag : total R (unitClass R + homotopy R) = -theta R := by
  rw [eq_neg_iff_add_eq_zero, ← chain_append, lin_chain, ← chain_append]
  exact chain_eq_zero (by decide)

/-- `θ` is a cycle of the total differential. -/
theorem theta_cycle : total R (theta R) = 0 := by
  rw [lin_chain]; exact chain_eq_zero (by decide)

/-- `θ` is a cycle of the resolution differential alone. -/
theorem del_theta : del R (theta R) = 0 := by
  rw [lin_chain]; exact chain_eq_zero (by decide)

/-- The chain `Σ_e c_e [s; e]` of resolution degree one with every circle labelled `1`. -/
def onesChain (s : ℕ) (c : Fin 4 → R) : Gen →₀ R :=
  ∑ e : Fin 4, Finsupp.single (81 * s + 3 ^ e.val, 0) (c e)

theorem del_onesChain (s : ℕ) (c : Fin 4 → R) :
    del R (onesChain s c) = ∑ e : Fin 4, c e • chain R (delGen (81 * s + 3 ^ e.val, 0)) := by
  simp [onesChain]

/-- At the state `1101` the resolution differential is injective on the chains of resolution
degree one with all labels `1`: the coefficients of `X_{B₀}`, `X_{B₂}`, `X_{F₂}`, `X_{B₁}`
are `c_{V1}`, `c_{H1}`, `-c_{H0}`, `c_{V0} + c_{H0}`. -/
theorem del_injective_1101 (c : Fin 4 → R) (h : del R (onesChain 1 c) = 0) : c = 0 := by
  rw [del_onesChain] at h
  have e0 : delGen (81 * 1 + 3 ^ 0, 0) = [(-1, (81, 1)), (1, (81, 16))] := by decide
  have e1 : delGen (81 * 1 + 3 ^ 1, 0) = [(-1, (81, 1)), (1, (81, 8))] := by decide
  have e2 : delGen (81 * 1 + 3 ^ 2, 0) = [(-1, (81, 4)), (1, (81, 16))] := by decide
  have e3 : delGen (81 * 1 + 3 ^ (3 : Fin 4).val, 0) = [(-1, (81, 1)), (1, (81, 32))] := by
    decide
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, e0, e1, e2, e3] at h
  have h8 := DFunLike.congr_fun h (81, 8)
  have h32 := DFunLike.congr_fun h (81, 32)
  have h4 := DFunLike.congr_fun h (81, 4)
  have h16 := DFunLike.congr_fun h (81, 16)
  simp at h8 h32 h4 h16
  rw [h4, add_zero] at h16
  funext e
  fin_cases e <;> simp [*]

/-- At the state `1110` the resolution differential is injective on the chains of resolution
degree one with all labels `1`. -/
theorem del_injective_1110 (c : Fin 4 → R) (h : del R (onesChain 2 c) = 0) : c = 0 := by
  rw [del_onesChain] at h
  have e0 : delGen (81 * 2 + 3 ^ 0, 0) = [(-1, (162, 2)), (1, (162, 8))] := by decide
  have e1 : delGen (81 * 2 + 3 ^ 1, 0) = [(-1, (162, 1)), (1, (162, 8))] := by decide
  have e2 : delGen (81 * 2 + 3 ^ 2, 0) = [(-1, (162, 4)), (1, (162, 8))] := by decide
  have e3 : delGen (81 * 2 + 3 ^ (3 : Fin 4).val, 0) = [(-1, (162, 2)), (1, (162, 32))] := by
    decide
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, e0, e1, e2, e3] at h
  have h1 := DFunLike.congr_fun h (162, 1)
  have h32 := DFunLike.congr_fun h (162, 32)
  have h4 := DFunLike.congr_fun h (162, 4)
  have h2 := DFunLike.congr_fun h (162, 2)
  simp at h1 h32 h4 h2
  rw [h32, neg_zero, add_zero, neg_eq_zero] at h2
  funext e
  fin_cases e <;> simp [*]

/-- The resolution differential puts a dot: no term of `∂` has all circles labelled `1`
at `[1111; V1]`. -/
theorem del_coeff_theta : ∀ g ∈ gens, coeffAt (delGen g) (81 * 3 + 3, 0) = 0 := by
  decide +kernel

/-- Only `[1101; V1]` has `X_{B₀}` on the state `1101` in its resolution differential. -/
theorem del_coeff_1101 : ∀ g ∈ gens, g ≠ (81 * 1 + 3, 0) → coeffAt (delGen g) (81, 8) = 0 := by
  decide +kernel

/-- Only `[1110; V1]` has `X_{F₀}` on the state `1110` in its resolution differential. -/
theorem del_coeff_1110 : ∀ g ∈ gens, g ≠ (81 * 2 + 3, 0) → coeffAt (delGen g) (162, 1) = 0 := by
  decide +kernel

/-- Only `[1101; V1]` and `[1110; V1]` map to `[1111; V1]` under the cube differential. -/
theorem cube_coeff_theta : ∀ g ∈ gens, g ≠ (81 * 1 + 3, 0) → g ≠ (81 * 2 + 3, 0) →
    coeffAt (cubeGen g) (81 * 3 + 3, 0) = 0 := by
  decide +kernel

/-- **`θ ∉ im ∂ + D(ker ∂)`** in the window `|r| ≤ 2`, over a nontrivial ring: `θ` is not zero
on the second page of the filtration by resolution degree. With `unitClass_zigzag`, the unit
class of `γ_(2,1) ⊗ c_C` supports a nonzero secondary differential. -/
theorem theta_notMem [Nontrivial R] (a w : Gen →₀ R) (ha : ∀ g, a g ≠ 0 → g ∈ gens)
    (hw : ∀ g, w g ≠ 0 → g ∈ gens) (hdel : del R w = 0) :
    del R a + cube R w ≠ theta R := by
  intro h
  have w1 : w (81 * 1 + 3, 0) = 0 := by
    have := DFunLike.congr_fun hdel (81, 8)
    rw [lin_apply_eq_single delGen w (81, 8) (81 * 1 + 3, 0)
      fun g hg hne => del_coeff_1101 g (hw g hg) hne] at this
    have e : coeffAt (delGen (81 * 1 + 3, 0)) (81, 8) = 1 := by decide
    simpa [e] using this
  have w2 : w (81 * 2 + 3, 0) = 0 := by
    have := DFunLike.congr_fun hdel (162, 1)
    rw [lin_apply_eq_single delGen w (162, 1) (81 * 2 + 3, 0)
      fun g hg hne => del_coeff_1110 g (hw g hg) hne] at this
    have e : coeffAt (delGen (81 * 2 + 3, 0)) (162, 1) = -1 := by decide
    simpa [e] using this
  have h1 := DFunLike.congr_fun h (81 * 3 + 3, 0)
  rw [Finsupp.add_apply, lin_apply_eq_zero delGen a _ fun g => by
      by_cases hg : a g = 0
      · exact Or.inl hg
      · exact Or.inr (del_coeff_theta g (ha g hg)),
    lin_apply_eq_zero cubeGen w _ fun g => by
      by_cases hg : w g = 0
      · exact Or.inl hg
      · by_cases g1 : g = (81 * 1 + 3, 0)
        · exact Or.inl (g1 ▸ w1)
        · by_cases g2 : g = (81 * 2 + 3, 0)
          · exact Or.inl (g2 ▸ w2)
          · exact Or.inr (cube_coeff_theta g (hw g hg) g1 g2),
    chain_apply] at h1
  have e : coeffAt thetaTerms (81 * 3 + 3, 0) = 1 := by decide
  rw [e] at h1
  simp at h1

end ExoticS4.PageTrace.CutWindow
