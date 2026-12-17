import Mathlib

/-!
# Cubes of circles and the unit class of `γ_(2,1) ⊗ c_C`

Section 3 of `blueprint/spikes/X-page-first-extensions.md`. The cube of resolutions of a
stack of curves on the four-holed sphere, read through the planar functor, is a cube of
circles: every state is a set of circles and every edge merges two circles or splits one.
`CircleCube.d` is its complex over a commutative ring, with the Frobenius algebra
`K[X]/(X²)`. A basis vector is a state with a set of circles carrying `X`.

* `CircleCube.IsComplex`, `CircleCube.d_comp_d`: a decidable check that the squares
  anticommute, and `d ∘ d = 0`.
* `cBcC`: the four states of `c_B ⊗ c_C`. `cBcC_d_pants`: on the two pants classes the
  differential is `2 (b - a)` times the dot of the top state, so the pants cocycles are the
  multiples of their sum (`cBcC_pants_cocycle_iff`), which is the image of the unit of the
  bottom state (`cBcC_d_unit`). This is check 1 of `scripts/check-page-first-extensions.py`.
* `unitCube`: the sixteen states of `γ_(2,1) ⊗ c_C`. `unitClass`: the class
  `1 ⊗ X - X ⊗ 1` on the state with two contractible circles, of bidegree `(0, 0)`.
* `unitClass_cocycle`, `unitClass_notMem_range`: **it is a cocycle and, when `2 ≠ 0`, not a
  coboundary.** This is check 2 of the script.

**Reading.** The class is forbidden by Proposition X:7.2(2) (X 3947–3953) with bending
(Theorem F:1.1): `Hom^{δ=0}(γ_(2,1), c_C) = 0`. So X needs a nonzero secondary differential
from it to the class of bidegree `(-1, 2)` of `Hom(1, S₂(c_B))` at the top state, which the
complex of this file (internal homological degree zero) does not contain.

Two remarks on what the statement here does and does not use.

* The proof only looks at the state `12`: the two saddles out of it merge its two circles,
  and the two saddles into it split one contractible circle. On contractible circles the
  planar functor is faithful (delooping), so both statements hold in the surface category
  of `F`, without the hypothesis (H6) of the note.
* Read through the planar functor, the sixteen states are a diagram of a two-component
  unlink: both curves bound disks once the punctures are filled. The unit class is then one
  of the two classes of bidegree `(0, 0)` of the Khovanov homology of the unlink. It can
  only die in `F` through classes that the punctures create, such as the class of bidegree
  `(-1, 2)` on the essential curve `c_B`.

The data of the two cubes are transcribed from `scripts/four_holed_surfaces.py`
(`Cube([(CB, 1), (CC, 1)])` and `Cube([((2, 1), 1), (CC, 1)])`): the vertex `v` is the state
with resolution `v.testBit c` at the crossing `c`, and the sign of an edge is the parity of
the number of earlier crossings in resolution one.
-/

namespace ExoticS4.PageTrace.Cube

/-- A saddle between two states of a cube: it merges the circles `a`, `b` into `o`, or
splits the circle `a` into `o₁`, `o₂`. -/
inductive Saddle
  | merge (a b o : ℕ)
  | split (a o₁ o₂ : ℕ)

/-- A cube of resolutions, recorded by its circles. The vertex `v < 2 ^ n` is the state in
which the crossing `c` has the resolution `v.testBit c`. -/
structure CircleCube where
  /-- The number of crossings. -/
  n : ℕ
  /-- The circles of a state. -/
  circles : ℕ → List ℕ
  /-- The saddle at the crossing `c` out of the state `v`, when `v.testBit c = false`. -/
  saddle : ℕ → ℕ → Saddle

/-- A basis vector of the cube complex: a state and the set of its circles that carry `X`,
as a bit mask. The other circles carry `1`. -/
abbrev Gen : Type := ℕ × ℕ

/-- Remove a circle from a set. -/
def clear (S i : ℕ) : ℕ := if S.testBit i then S - 2 ^ i else S

/-- The value of a saddle on a basis vector, by the Frobenius algebra `K[X]/(X²)`:
`1 · 1 = 1`, `1 · X = X`, `X · X = 0`, `Δ 1 = 1 ⊗ X + X ⊗ 1`, `Δ X = X ⊗ X`. -/
def Saddle.apply : Saddle → ℕ → List ℕ
  | .merge a b o, S =>
    if S.testBit a && S.testBit b then []
    else if S.testBit a || S.testBit b then [clear (clear S a) b ||| 2 ^ o]
    else [S]
  | .split a o₁ o₂, S =>
    if S.testBit a then [clear S a ||| 2 ^ o₁ ||| 2 ^ o₂]
    else [S ||| 2 ^ o₁, S ||| 2 ^ o₂]

/-- The masks of the subsets of a list of circles. -/
def masks : List ℕ → List ℕ
  | [] => [0]
  | c :: cs => masks cs ++ (masks cs).map (· ||| 2 ^ c)

namespace CircleCube

variable (Q : CircleCube)

/-- The basis of the cube complex. -/
def gens : List Gen :=
  (List.range (2 ^ Q.n)).flatMap fun v => (masks (Q.circles v)).map fun S => (v, S)

/-- The sign of the edge at the crossing `c` out of the state `v`. -/
def sign (v c : ℕ) : ℤ :=
  if ((List.range c).filter v.testBit).length % 2 = 0 then 1 else -1

/-- The differential of a basis vector, as a list of terms. -/
def dGen (g : Gen) : List (ℤ × Gen) :=
  if g ∈ Q.gens then
    ((List.range Q.n).filter fun c => !g.1.testBit c).flatMap fun c =>
      ((Q.saddle g.1 c).apply g.2).map fun S => (sign g.1 c, (g.1 + 2 ^ c, S))
  else []

/-- The differential of a list of terms. -/
def dList (L : List (ℤ × Gen)) : List (ℤ × Gen) :=
  L.flatMap fun t => (Q.dGen t.2).map fun t' => (t.1 * t'.1, t'.2)

end CircleCube

/-- The coefficient of a basis vector in a list of terms. -/
def coeffAt (L : List (ℤ × Gen)) (g : Gen) : ℤ :=
  ((L.filter fun t => t.2 = g).map Prod.fst).sum

variable (R : Type) [CommRing R]

/-- The chain of a list of terms. -/
noncomputable def chain (L : List (ℤ × Gen)) : Gen →₀ R :=
  (L.map fun t => Finsupp.single t.2 (t.1 : R)).sum

variable {R}

@[simp] theorem chain_nil : chain R [] = 0 := rfl

@[simp] theorem chain_cons (t : ℤ × Gen) (L : List (ℤ × Gen)) :
    chain R (t :: L) = Finsupp.single t.2 (t.1 : R) + chain R L := by
  simp [chain]

theorem chain_append (L L' : List (ℤ × Gen)) : chain R (L ++ L') = chain R L + chain R L' := by
  simp [chain]

theorem chain_apply (L : List (ℤ × Gen)) (g : Gen) : chain R L g = (coeffAt L g : R) := by
  induction L with
  | nil => simp [coeffAt]
  | cons t L ih =>
    rw [chain_cons, Finsupp.add_apply, ih]
    by_cases h : t.2 = g
    · simp [coeffAt, h]
    · simp [coeffAt, h]

/-- A list of terms whose coefficients all cancel is the zero chain. -/
theorem chain_eq_zero {L : List (ℤ × Gen)} (h : ∀ t ∈ L, coeffAt L t.2 = 0) : chain R L = 0 := by
  ext g
  rw [chain_apply, Finsupp.zero_apply]
  by_cases hg : ∃ t ∈ L, t.2 = g
  · obtain ⟨t, ht, rfl⟩ := hg
    rw [h t ht, Int.cast_zero]
  · have : L.filter (fun t => t.2 = g) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      simpa using fun h' => hg ⟨t, ht, h'⟩
    simp [coeffAt, this]

namespace CircleCube

variable (Q : CircleCube)

variable (R) in
/-- **The cube complex** over `R`: the free module on the basis vectors of all states, with
the differential the signed sum of the saddles. -/
noncomputable def d : (Gen →₀ R) →ₗ[R] (Gen →₀ R) :=
  Finsupp.lsum R fun g => LinearMap.toSpanSingleton R (Gen →₀ R) (chain R (Q.dGen g))

@[simp] theorem d_single (g : Gen) (r : R) :
    Q.d R (Finsupp.single g r) = r • chain R (Q.dGen g) := by
  simp [d]

theorem d_chain (L : List (ℤ × Gen)) : Q.d R (chain R L) = chain R (Q.dList L) := by
  induction L with
  | nil => simp [dList]
  | cons t L ih =>
    rw [chain_cons, map_add, ih, d_single]
    have : Q.dList (t :: L) = ((Q.dGen t.2).map fun t' => (t.1 * t'.1, t'.2)) ++ Q.dList L := by
      simp [dList]
    rw [this, chain_append]
    congr 1
    generalize Q.dGen t.2 = M
    induction M with
    | nil => simp
    | cons s M ihM =>
      simp only [List.map_cons, chain_cons, smul_add, ihM, Finsupp.smul_single, smul_eq_mul,
        Int.cast_mul]

/-- The squares of the cube commute up to sign: every coefficient of `d (d g)` cancels. -/
def IsComplex : Prop :=
  ∀ g ∈ Q.gens, ∀ t ∈ Q.dList (Q.dGen g), coeffAt (Q.dList (Q.dGen g)) t.2 = 0

instance : Decidable Q.IsComplex := by unfold IsComplex; infer_instance

theorem d_comp_d (h : Q.IsComplex) : Q.d R ∘ₗ Q.d R = 0 := by
  refine Finsupp.lhom_ext fun g r => ?_
  rw [LinearMap.comp_apply, d_single, map_smul, LinearMap.zero_apply]
  have hz : Q.d R (chain R (Q.dGen g)) = 0 := by
    rw [d_chain]
    by_cases hg : g ∈ Q.gens
    · exact chain_eq_zero (h g hg)
    · simp [dGen, hg, dList]
  rw [hz, smul_zero]

/-- A basis vector `g₂` minus a basis vector `g₁`, as a functional. -/
noncomputable def diffFunctional (g₁ g₂ : Gen) : (Gen →₀ R) →ₗ[R] R :=
  Finsupp.lapply g₂ - Finsupp.lapply g₁

/-- If every differential of a basis vector has the same coefficient at `g₁` and at `g₂`,
the functional `g₂ - g₁` vanishes on the coboundaries. -/
theorem diffFunctional_comp_d {g₁ g₂ : Gen}
    (h : ∀ g ∈ Q.gens, coeffAt (Q.dGen g) g₂ = coeffAt (Q.dGen g) g₁) :
    diffFunctional (R := R) g₁ g₂ ∘ₗ Q.d R = 0 := by
  refine Finsupp.lhom_ext fun g r => ?_
  rw [LinearMap.comp_apply, d_single, map_smul, LinearMap.zero_apply]
  have : diffFunctional (R := R) g₁ g₂ (chain R (Q.dGen g)) = 0 := by
    simp only [diffFunctional, LinearMap.sub_apply, Finsupp.lapply_apply, chain_apply]
    by_cases hg : g ∈ Q.gens
    · rw [h g hg, sub_self]
    · simp [dGen, hg, coeffAt]
  rw [this, smul_zero]

end CircleCube

/-! ### The four states of `c_B ⊗ c_C` -/

/-- The cube of `c_B ⊗ c_C` (two crossings). Circles: `0` is `γ_(1,1)` (the state of height
`-1`), `1, 2` are the peripheral circles at `z, q` and `3, 4` those at `y, p` (the two states
of height `0`), `5` is `γ_(-1,1)` (the state of height `1`). Read off from
`Cube([(CB, 1), (CC, 1)])` in `scripts/four_holed_surfaces.py`. -/
def cBcC : CircleCube where
  n := 2
  circles
    | 0 => [0]
    | 1 => [1, 2]
    | 2 => [3, 4]
    | 3 => [5]
    | _ => []
  saddle
    | 0, 0 => .split 0 1 2
    | 0, 1 => .split 0 3 4
    | 1, 1 => .merge 1 2 5
    | 2, 0 => .merge 3 4 5
    | _, _ => .merge 0 0 0

theorem cBcC_isComplex : cBcC.IsComplex := by decide

variable (R) in
/-- The pants class `γ → z q`: the comultiplication of `1`, in the state `z q`. -/
noncomputable def pantsZQ : Gen →₀ R := chain R [(1, (1, 2 ^ 1)), (1, (1, 2 ^ 2))]

variable (R) in
/-- The pants class `γ → y p`: the comultiplication of `1`, in the state `y p`. -/
noncomputable def pantsYP : Gen →₀ R := chain R [(1, (2, 2 ^ 3)), (1, (2, 2 ^ 4))]

variable (R) in
/-- The dot on `γ_(-1,1)`, in the top state. -/
noncomputable def dotTop : Gen →₀ R := Finsupp.single (3, 2 ^ 5) 1

/-- The unit of the bottom state goes to the sum of the two pants classes. So for the
source `γ_(1,1)`, which has the identity map to the bottom state, the pants cocycle is a
coboundary. -/
theorem cBcC_d_unit : cBcC.d R (Finsupp.single (0, 0) 1) = pantsZQ R + pantsYP R := by
  have h : cBcC.dGen (0, 0) =
      [(1, (1, 2 ^ 1)), (1, (1, 2 ^ 2))] ++ [(1, (2, 2 ^ 3)), (1, (2, 2 ^ 4))] := by decide
  rw [CircleCube.d_single, one_smul, h, chain_append, pantsZQ, pantsYP]

theorem cBcC_d_pantsZQ : cBcC.d R (pantsZQ R) = (-2 : R) • dotTop R := by
  have h : cBcC.dList [(1, (1, 2 ^ 1)), (1, (1, 2 ^ 2))] =
      [(-1, (3, 2 ^ 5)), (-1, (3, 2 ^ 5))] := by decide
  rw [pantsZQ, CircleCube.d_chain, h, dotTop]
  simp only [chain_cons, chain_nil, add_zero, Int.cast_neg, Int.cast_one]
  rw [← Finsupp.single_add, Finsupp.smul_single]
  norm_num

theorem cBcC_d_pantsYP : cBcC.d R (pantsYP R) = (2 : R) • dotTop R := by
  have h : cBcC.dList [(1, (2, 2 ^ 3)), (1, (2, 2 ^ 4))] =
      [(1, (3, 2 ^ 5)), (1, (3, 2 ^ 5))] := by decide
  rw [pantsYP, CircleCube.d_chain, h, dotTop]
  simp only [chain_cons, chain_nil, add_zero, Int.cast_one]
  rw [← Finsupp.single_add, Finsupp.smul_single]
  norm_num

/-- **The complex of `c_B ⊗ c_C` on the pants classes.** The two loops at `γ` through its
two sides are both twice the dot, with opposite cube signs. -/
theorem cBcC_d_pants (a b : R) :
    cBcC.d R (a • pantsZQ R + b • pantsYP R) = (2 * (b - a)) • dotTop R := by
  rw [map_add, map_smul, map_smul, cBcC_d_pantsZQ, cBcC_d_pantsYP]
  module

/-- The pants cocycles are the multiples of the sum of the two pants classes, when `2` is
not a zero divisor. For the source `γ_(-1,1)` nothing bounds it: this is the class of
bidegree `(0, 1)` of `Hom¹(γ_(-1,1), c_B ⊗ c_C)`
(`blueprint/spikes/X-page-first-extensions.md`, Section 2 and check 1). -/
theorem cBcC_pants_cocycle_iff [IsDomain R] (h2 : (2 : R) ≠ 0) (a b : R) :
    cBcC.d R (a • pantsZQ R + b • pantsYP R) = 0 ↔ a = b := by
  rw [cBcC_d_pants, dotTop, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => (h.resolve_left h2).symm, fun h => Or.inr h.symm⟩

/-! ### The unit class in the sixteen states of `γ_(2,1) ⊗ c_C` -/

/-- The cube of `γ_(2,1) ⊗ c_C` (four crossings, sixteen states), read off from
`Cube([((2, 1), 1), (CC, 1)])` in `scripts/four_holed_surfaces.py`. Circles: `0, 1` are the
two parallels of `γ_(1,1)` in the bottom state, `9, 12` the two parallels of `c_B` in the top
state, `6, 13, 14` are contractible, and `2, 7` (at `z`), `3, 10` (at `q`), `4, 8` (at `y`),
`5, 11` (at `p`) are peripheral. The state `12` has the two contractible circles `13, 14`
and nothing else. -/
def unitCube : CircleCube where
  n := 4
  circles
    | 0 => [0, 1]
    | 1 => [2, 3, 1]
    | 2 => [4, 5, 0]
    | 3 => [2, 4, 5, 3]
    | 4 => [6]
    | 5 => [2, 7]
    | 6 => [4, 8]
    | 7 => [2, 4, 9]
    | 8 => [6]
    | 9 => [3, 10]
    | 10 => [5, 11]
    | 11 => [5, 3, 12]
    | 12 => [13, 14]
    | 13 => [6]
    | 14 => [6]
    | 15 => [12, 9]
    | _ => []
  saddle
    | 0, 0 => .split 0 2 3
    | 0, 1 => .split 1 4 5
    | 0, 2 => .merge 0 1 6
    | 0, 3 => .merge 0 1 6
    | 1, 1 => .split 1 4 5
    | 1, 2 => .merge 1 3 7
    | 1, 3 => .merge 1 2 10
    | 2, 0 => .split 0 2 3
    | 2, 2 => .merge 0 5 8
    | 2, 3 => .merge 0 4 11
    | 3, 2 => .merge 3 5 9
    | 3, 3 => .merge 2 4 12
    | 4, 0 => .split 6 2 7
    | 4, 1 => .split 6 4 8
    | 4, 3 => .split 6 13 14
    | 5, 1 => .split 7 4 9
    | 5, 3 => .merge 2 7 6
    | 6, 0 => .split 8 2 9
    | 6, 3 => .merge 4 8 6
    | 7, 3 => .merge 2 4 12
    | 8, 0 => .split 6 3 10
    | 8, 1 => .split 6 5 11
    | 8, 2 => .split 6 13 14
    | 9, 1 => .split 10 5 12
    | 9, 2 => .merge 3 10 6
    | 10, 0 => .split 11 3 12
    | 10, 2 => .merge 5 11 6
    | 11, 2 => .merge 3 5 9
    | 12, 0 => .merge 13 14 6
    | 12, 1 => .merge 13 14 6
    | 13, 1 => .split 6 9 12
    | 14, 0 => .split 6 9 12
    | _, _ => .merge 0 0 0

/-- The sixteen states form a complex. -/
theorem unitCube_isComplex : unitCube.IsComplex := by decide

variable (R) in
/-- The class of the unit: `1 ⊗ X - X ⊗ 1` on the two contractible circles of the state
`12`. It has bidegree `(0, 0)`. -/
noncomputable def unitClass : Gen →₀ R :=
  chain R [(1, (12, 2 ^ 14)), (-1, (12, 2 ^ 13))]

/-- **The unit class is a cocycle**: both saddles out of its state merge the two
contractible circles. -/
theorem unitClass_cocycle : unitCube.d R (unitClass R) = 0 := by
  rw [unitClass, CircleCube.d_chain]
  exact chain_eq_zero (by decide)

/-- **The unit class is not a coboundary** when `2 ≠ 0`: the two saddles into its state
split one contractible circle, and the image of a comultiplication is symmetric. -/
theorem unitClass_notMem_range (h2 : (2 : R) ≠ 0) :
    unitClass R ∉ LinearMap.range (unitCube.d R) := by
  rintro ⟨x, hx⟩
  have h := LinearMap.congr_fun
    (unitCube.diffFunctional_comp_d (R := R) (g₁ := (12, 2 ^ 13)) (g₂ := (12, 2 ^ 14))
      (by decide)) x
  rw [LinearMap.comp_apply, hx, LinearMap.zero_apply] at h
  apply h2
  rw [← h]
  simp [unitClass, CircleCube.diffFunctional, Finsupp.lapply_apply]
  norm_num

end ExoticS4.PageTrace.Cube
