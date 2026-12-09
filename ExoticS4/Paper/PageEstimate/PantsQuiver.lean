import ExoticS4.Paper.PageEstimate.SurfaceFrobenius
import ExoticS4.Paper.PageEstimate.TraceSupport

/-!
# The pants quiver

Section 2 of `blueprint/spikes/X-page-first-extensions.md`: the part of homological degree
zero of the page category of the four-holed sphere `F` is the surface category `BN(F)`
(Proposition X:7.2(1), X 3945–3946, with the cut complex of X 4030–4046), and its classes of
bidegree `(0, 1)` between irreducibly labelled multicurves are pairs of pants on one
essential curve.

* `PantsArrow L L'`: the arrows of bidegree `(0, 1)` between simples, as classified in the
  note. `PantsArrow.slope_eq`, `not_pantsArrow_of_slope_ne`: there is no such arrow between
  labels on two different essential curves. This is the definition unfolded: the
  classification itself (incompressible surfaces of Euler characteristic `-1` in `F × I`)
  is an input from the note and is not proved here.
* `PantsAlgebra K`: the algebra of the quiver at the lowest level of one essential curve `γ`
  (objects `a b`, `γ`, `c d` for the two sides of `γ`), presented by the pants, the dots and
  the two relations of degree two: `γ → a b → γ = 2 · dot_γ` and
  `a b → γ → a b = dot_a + dot_b`.
* `PantsAlgebra.loop_eq`: the two loops at `γ` through its two sides agree.
* `PantsAlgebra.grading`: the relations are homogeneous for the degree in which a pair of
  pants has degree one and a dot degree two.
* `PantsAlgebra.rep`: the planar representation on `W ⊗ W`, `W`, `W ⊗ W` with
  `W = K[X]/(X²)`. `PantsAlgebra.split_ne_zero`, `merge_ne_zero`: the pants are not zero in
  the presented algebra when `2 ≠ 0`.

The presentation contains the relations stated in the note. It is not claimed to be a
presentation of the full endomorphism algebra in `BN(F)`: dot sliding and `dot² = 0` hold in
the representation (`Frob.dot_mul`, `Frob.dot_dot`) and are not imposed.
-/

namespace ExoticS4.PageTrace

/-- The four punctures of the pillowcase. -/
inductive Puncture
  | z | y | p | q
  deriving DecidableEq

open Puncture in
/-- The two pairs of punctures separated by the essential curve of slope `u`. They depend on
`u` modulo two: `c_B = γ_(1,0)` separates `{z, y}` from `{p, q}` and `c_C = γ_(0,1)`
separates `{z, p}` from `{y, q}`. -/
def sidePairs (u : ℤ × ℤ) : (Puncture × Puncture) × (Puncture × Puncture) :=
  if u.2 % 2 = 0 then ((z, y), (p, q))
  else if u.1 % 2 = 0 then ((z, p), (y, q))
  else ((z, q), (y, p))

/-- The peripheral weights change by one at the two punctures `a`, `b` and nowhere else. -/
def PantsStep (P P' : Puncture → ℕ) (a b : Puncture) : Prop :=
  (P' a = P a + 1 ∨ P' a + 1 = P a) ∧ (P' b = P b + 1 ∨ P' b + 1 = P b) ∧
    ∀ c, c ≠ a → c ≠ b → P' c = P c

/-- **The arrows of bidegree `(0, 1)` between simples**
(`blueprint/spikes/X-page-first-extensions.md`, Section 2). A class of bidegree `(0, 1)`
between irreducibly labelled multicurves is a pair of pants with cuffs `(γ; a, b)`, where
`γ` is an essential curve and `a`, `b` are the two punctures on one side of it: the weight
on `γ` and the peripheral weights at `a` and `b` each change by one. Slopes are normalized
representatives of vectors up to sign, and the slope of a label of weight zero is not
used. -/
def PantsArrow (L L' : Label (Puncture → ℕ)) : Prop :=
  ∃ u : ℤ × ℤ, (L.weight = 0 ∨ L.slope = u) ∧ (L'.weight = 0 ∨ L'.slope = u) ∧
    (L'.weight = L.weight + 1 ∨ L'.weight + 1 = L.weight) ∧
    (PantsStep L.periph L'.periph (sidePairs u).1.1 (sidePairs u).1.2 ∨
      PantsStep L.periph L'.periph (sidePairs u).2.1 (sidePairs u).2.2)

theorem PantsStep.symm {P P' : Puncture → ℕ} {a b : Puncture} (h : PantsStep P P' a b) :
    PantsStep P' P a b :=
  ⟨h.1.symm.imp Eq.symm Eq.symm, h.2.1.symm.imp Eq.symm Eq.symm,
    fun c ha hb => (h.2.2 c ha hb).symm⟩

/-- Arrows come in opposite pairs: the same pair of pants read upside down. -/
theorem PantsArrow.symm {L L' : Label (Puncture → ℕ)} (h : PantsArrow L L') :
    PantsArrow L' L := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  exact ⟨u, h2, h1, h3.symm.imp Eq.symm Eq.symm, h4.imp PantsStep.symm PantsStep.symm⟩

/-- **No arrow of bidegree `(0, 1)` joins two different essential curves.** -/
theorem PantsArrow.slope_eq {L L' : Label (Puncture → ℕ)} (h : PantsArrow L L')
    (hL : L.weight ≠ 0) (hL' : L'.weight ≠ 0) : L.slope = L'.slope := by
  obtain ⟨u, h1, h2, -, -⟩ := h
  rw [h1.resolve_left hL, h2.resolve_left hL']

theorem not_pantsArrow_of_slope_ne {L L' : Label (Puncture → ℕ)} (hL : L.weight ≠ 0)
    (hL' : L'.weight ≠ 0) (hs : L.slope ≠ L'.slope) : ¬ PantsArrow L L' :=
  fun h => hs (h.slope_eq hL hL')

/-- An arrow changes the weight on the essential curve by exactly one. -/
theorem PantsArrow.weight {L L' : Label (Puncture → ℕ)} (h : PantsArrow L L') :
    L'.weight = L.weight + 1 ∨ L'.weight + 1 = L.weight := h.choose_spec.2.2.1

/-- There is no arrow of bidegree `(0, 1)` from a simple to itself. -/
theorem not_pantsArrow_self (L : Label (Puncture → ℕ)) : ¬ PantsArrow L L := fun h => by
  have := h.weight
  omega

/-! ### The presented algebra at one curve -/

namespace Pants

/-- The three objects at the lowest level of the quiver on a fixed essential curve `γ` with
sides `{a, b}` and `{c, d}`: the peripheral pair `a b`, the curve `γ`, the peripheral pair
`c d`. -/
inductive Vtx
  | left | mid | right
  deriving DecidableEq

/-- The vertex of a side: `false` is `{a, b}`, `true` is `{c, d}`. -/
def side (s : Bool) : Vtx := if s then .right else .left

/-- Generators: the idempotents, the two pants on each side, and the dots. -/
inductive Gen
  | e (v : Vtx)
  | split (s : Bool)
  | merge (s : Bool)
  | dotMid
  | dot (s : Bool) (i : Bool)

/-- The quantum degree of a generator: a pair of pants has degree one and a dot degree
two. -/
def Gen.degree : Gen → ℕ
  | .e _ => 0
  | .split _ => 1
  | .merge _ => 1
  | .dotMid => 2
  | .dot _ _ => 2

open FreeAlgebra in
/-- The relations: those of a path algebra, and the two relations of degree two.
Composition is written from right to left. -/
inductive Rel (K : Type) [CommRing K] : FreeAlgebra K Gen → FreeAlgebra K Gen → Prop
  | idem (v : Vtx) : Rel K (ι K (.e v) * ι K (.e v)) (ι K (.e v))
  | orth (v w : Vtx) (h : v ≠ w) : Rel K (ι K (.e v) * ι K (.e w)) 0
  | one : Rel K (ι K (.e .left) + ι K (.e .mid) + ι K (.e .right)) 1
  | split_src (s : Bool) : Rel K (ι K (.split s) * ι K (.e .mid)) (ι K (.split s))
  | split_tgt (s : Bool) : Rel K (ι K (.e (side s)) * ι K (.split s)) (ι K (.split s))
  | merge_src (s : Bool) : Rel K (ι K (.merge s) * ι K (.e (side s))) (ι K (.merge s))
  | merge_tgt (s : Bool) : Rel K (ι K (.e .mid) * ι K (.merge s)) (ι K (.merge s))
  | dotMid_src : Rel K (ι K .dotMid * ι K (.e .mid)) (ι K .dotMid)
  | dotMid_tgt : Rel K (ι K (.e .mid) * ι K .dotMid) (ι K .dotMid)
  | dot_src (s i : Bool) : Rel K (ι K (.dot s i) * ι K (.e (side s))) (ι K (.dot s i))
  | dot_tgt (s i : Bool) : Rel K (ι K (.e (side s)) * ι K (.dot s i)) (ι K (.dot s i))
  /-- `γ → a b → γ` is twice the dot on `γ`. -/
  | merge_split (s : Bool) :
      Rel K (ι K (.merge s) * ι K (.split s)) ((2 : K) • ι K .dotMid)
  /-- `a b → γ → a b` is the sum of the dots on `a` and on `b`. -/
  | split_merge (s : Bool) :
      Rel K (ι K (.split s) * ι K (.merge s)) (ι K (.dot s false) + ι K (.dot s true))

end Pants

/-- The algebra of the pants quiver at one essential curve, presented by generators and
relations. -/
abbrev PantsAlgebra (K : Type) [CommRing K] : Type := RingQuot (Pants.Rel K)

namespace PantsAlgebra

open Pants

variable (K : Type) [CommRing K]

/-- The class of a generator. -/
def gen (g : Gen) : PantsAlgebra K := RingQuot.mkAlgHom K (Rel K) (FreeAlgebra.ι K g)

variable {K}

theorem idem (v : Vtx) : gen K (.e v) * gen K (.e v) = gen K (.e v) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.idem (K := K) v)

theorem orth {v w : Vtx} (h : v ≠ w) : gen K (.e v) * gen K (.e w) = 0 := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.orth (K := K) v w h)

theorem e_add : gen K (.e .left) + gen K (.e .mid) + gen K (.e .right) = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.one (K := K))

theorem split_src (s : Bool) : gen K (.split s) * gen K (.e .mid) = gen K (.split s) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.split_src (K := K) s)

theorem split_tgt (s : Bool) : gen K (.e (side s)) * gen K (.split s) = gen K (.split s) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.split_tgt (K := K) s)

theorem merge_src (s : Bool) : gen K (.merge s) * gen K (.e (side s)) = gen K (.merge s) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.merge_src (K := K) s)

theorem merge_tgt (s : Bool) : gen K (.e .mid) * gen K (.merge s) = gen K (.merge s) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.merge_tgt (K := K) s)

theorem dotMid_src : gen K .dotMid * gen K (.e .mid) = gen K .dotMid := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.dotMid_src (K := K))

theorem dotMid_tgt : gen K (.e .mid) * gen K .dotMid = gen K .dotMid := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.dotMid_tgt (K := K))

theorem dot_src (s i : Bool) : gen K (.dot s i) * gen K (.e (side s)) = gen K (.dot s i) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.dot_src (K := K) s i)

theorem dot_tgt (s i : Bool) : gen K (.e (side s)) * gen K (.dot s i) = gen K (.dot s i) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.dot_tgt (K := K) s i)

/-- `γ → a b → γ` is twice the dot on `γ`. -/
theorem merge_split (s : Bool) :
    gen K (.merge s) * gen K (.split s) = (2 : K) • gen K .dotMid := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.merge_split (K := K) s)

/-- `a b → γ → a b` is the sum of the dots on `a` and on `b`. -/
theorem split_merge (s : Bool) :
    gen K (.split s) * gen K (.merge s) = gen K (.dot s false) + gen K (.dot s true) := by
  simpa [gen] using RingQuot.mkAlgHom_rel K (Rel.split_merge (K := K) s)

/-- **The two loops at `γ` through its two sides agree.** -/
theorem loop_eq : gen K (.merge false) * gen K (.split false) =
    gen K (.merge true) * gen K (.split true) := by
  rw [merge_split, merge_split]

/-! ### The grading -/

open Polynomial in
theorem C_mul_X_pow_mul {A : Type} [Semiring A] (a b : A) (i j : ℕ) :
    (C a * X ^ i) * (C b * X ^ j) = C (a * b) * X ^ (i + j) := by
  rw [mul_assoc, ← mul_assoc (X ^ i), X_pow_mul_C, mul_assoc, ← pow_add, ← mul_assoc, ← C_mul]

open Polynomial in
variable (K) in
/-- **The grading of the pants algebra**, as a coaction: a generator `g` goes to
`g · t ^ deg g`. It is well defined because the relations are homogeneous: the two relations
of degree two compare a composite of two pants with dots. -/
noncomputable def grading : PantsAlgebra K →ₐ[K] (PantsAlgebra K)[X] :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K fun g => C (gen K g) * X ^ g.degree, by
      intro a b h
      induction h with
      | idem v =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, idem,
          Gen.degree]
      | orth v w h =>
        simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, orth h,
          Gen.degree, zero_mul]
      | one =>
        simp only [map_add, map_one, FreeAlgebra.lift_ι_apply, Gen.degree, pow_zero, mul_one]
        rw [← C_add, ← C_add, e_add, C_1]
      | split_src s =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, split_src,
          Gen.degree]
      | split_tgt s =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, split_tgt,
          Gen.degree]
      | merge_src s =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, merge_src,
          Gen.degree]
      | merge_tgt s =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, merge_tgt,
          Gen.degree]
      | dotMid_src =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, dotMid_src,
          Gen.degree]
      | dotMid_tgt =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, dotMid_tgt,
          Gen.degree]
      | dot_src s i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, dot_src,
          Gen.degree]
      | dot_tgt s i =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, dot_tgt,
          Gen.degree]
      | merge_split s =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, merge_split,
          Gen.degree]
        rw [← Polynomial.smul_C, smul_mul_assoc]
      | split_merge s =>
        simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, C_mul_X_pow_mul, split_merge,
          Gen.degree]
        rw [← add_mul]⟩

@[simp] theorem grading_gen (g : Gen) :
    grading K (gen K g) = Polynomial.C (gen K g) * Polynomial.X ^ g.degree := by
  simp [grading, gen]

/-! ### The representation on the Frobenius algebra -/

open Frob

variable (K) in
/-- The space of the planar representation: `W ⊗ W` for the pair `a b`, `W` for `γ` and
`W ⊗ W` for the pair `c d`. -/
abbrev Rep : Type := W2 K × W K × W2 K

variable (K) in
/-- The projection to the space of a side. -/
def pS (s : Bool) : Rep K →ₗ[K] W2 K :=
  if s then LinearMap.snd K _ _ ∘ₗ LinearMap.snd K _ _ else LinearMap.fst K _ _

variable (K) in
/-- The inclusion of the space of a side. -/
def iS (s : Bool) : W2 K →ₗ[K] Rep K :=
  if s then LinearMap.inr K _ _ ∘ₗ LinearMap.inr K _ _ else LinearMap.inl K _ _

variable (K) in
/-- The projection to the space of the curve. -/
def pM : Rep K →ₗ[K] W K := LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _

variable (K) in
/-- The inclusion of the space of the curve. -/
def iM : W K →ₗ[K] Rep K := LinearMap.inr K _ _ ∘ₗ LinearMap.inl K _ _

@[simp] theorem pM_iM (g : W K) : pM K (iM K g) = g := rfl

@[simp] theorem pS_iS (s : Bool) (f : W2 K) : pS K s (iS K s f) = f := by
  cases s <;> rfl

@[simp] theorem pS_iS_not (s : Bool) (f : W2 K) : pS K s (iS K (!s) f) = 0 := by
  cases s <;> rfl

@[simp] theorem pS_not_iS (s : Bool) (f : W2 K) : pS K (!s) (iS K s f) = 0 := by
  cases s <;> rfl

@[simp] theorem pM_iS (s : Bool) (f : W2 K) : pM K (iS K s f) = 0 := by
  cases s <;> rfl

@[simp] theorem pS_iM (s : Bool) (g : W K) : pS K s (iM K g) = 0 := by
  cases s <;> rfl

theorem iS_pS_add (x : Rep K) :
    iS K false (pS K false x) + iM K (pM K x) + iS K true (pS K true x) = x := by
  obtain ⟨u, g, v⟩ := x
  simp [iS, pS, iM, pM]

variable (K) in
/-- The planar representation on generators: the pants act by the multiplication and the
comultiplication of `W`. -/
def repGen : Gen → Module.End K (Rep K)
  | .e .left => iS K false ∘ₗ pS K false
  | .e .mid => iM K ∘ₗ pM K
  | .e .right => iS K true ∘ₗ pS K true
  | .split s => iS K s ∘ₗ comul K ∘ₗ pM K
  | .merge s => iM K ∘ₗ mul K ∘ₗ pS K s
  | .dotMid => iM K ∘ₗ dot K ∘ₗ pM K
  | .dot s false => iS K s ∘ₗ dotL K ∘ₗ pS K s
  | .dot s true => iS K s ∘ₗ dotR K ∘ₗ pS K s

theorem repGen_e_side (s : Bool) : repGen K (.e (side s)) = iS K s ∘ₗ pS K s := by
  cases s <;> rfl

variable (K) in
/-- **The planar representation of the pants algebra.** The relations hold in the Frobenius
algebra `W = K[X]/(X²)`. -/
def rep : PantsAlgebra K →ₐ[K] Module.End K (Rep K) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (repGen K), by
    intro a b h
    induction h with
    | idem v =>
      rw [map_mul, FreeAlgebra.lift_ι_apply]
      cases v <;> exact LinearMap.ext fun x => by simp [repGen]
    | orth v w h =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_zero]
      cases v <;> cases w <;> first
        | exact absurd rfl h
        | exact LinearMap.ext fun x => by
            obtain ⟨u, g, v⟩ := x
            simp [repGen, pS, iS, pM, iM]
    | one =>
      simp only [map_add, map_one, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => iS_pS_add x
    | split_src s =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen]
    | split_tgt s =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, repGen_e_side]
      exact LinearMap.ext fun x => by simp [repGen]
    | merge_src s =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, repGen_e_side]
      exact LinearMap.ext fun x => by simp [repGen]
    | merge_tgt s =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen]
    | dotMid_src =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen]
    | dotMid_tgt =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen]
    | dot_src s i =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, repGen_e_side]
      cases i <;> exact LinearMap.ext fun x => by simp [repGen]
    | dot_tgt s i =>
      rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, repGen_e_side]
      cases i <;> exact LinearMap.ext fun x => by simp [repGen]
    | merge_split s =>
      rw [map_mul, map_smul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen, mul_comul_apply]
    | split_merge s =>
      rw [map_mul, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact LinearMap.ext fun x => by simp [repGen, comul_mul_apply]⟩

@[simp] theorem rep_gen (g : Gen) : rep K (gen K g) = repGen K g := by
  simp [rep, gen]

/-- **The pants arrows are not zero** when `2` is not zero in `K`: their loop at `γ` acts on
`W` by twice the dot. -/
theorem merge_mul_split_ne_zero (h2 : (2 : K) ≠ 0) (s : Bool) :
    gen K (.merge s) * gen K (.split s) ≠ 0 := by
  intro h
  have h1 := congrArg (rep K) h
  rw [map_mul, rep_gen, rep_gen, map_zero] at h1
  have h3 := congrFun (congrArg (pM K) (LinearMap.congr_fun h1 (iM K fun _ => 1))) true
  exact h2 (by simpa [repGen, mul_comul_apply, dot] using h3)

theorem split_ne_zero (h2 : (2 : K) ≠ 0) (s : Bool) : gen K (.split s) ≠ 0 := fun h =>
  merge_mul_split_ne_zero h2 s (by rw [h, mul_zero])

theorem merge_ne_zero (h2 : (2 : K) ≠ 0) (s : Bool) : gen K (.merge s) ≠ 0 := fun h =>
  merge_mul_split_ne_zero h2 s (by rw [h, zero_mul])

end PantsAlgebra

end ExoticS4.PageTrace
