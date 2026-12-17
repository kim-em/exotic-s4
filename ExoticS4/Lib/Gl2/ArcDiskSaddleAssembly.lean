/-
Unified pure-library assembly for the 13 root leaves of `ExoticS4/Lib/Gl2/`:
the colouring model, dotted basis, dot grading, `k[T]`-freeness over Laurent pigments,
`T = 0` fibre reduction, quantum grading, exact graded ranks, formal disk dg-category
realization on noncrossing matchings, orbit-genus parity, and merge/split saddle laws
(paper F, Lemma 2.2, l.1181-1247).
-/
module

public import ExoticS4.Lib.Gl2.OrbitGenus
public import ExoticS4.Lib.Gl2.Colour
public import ExoticS4.Lib.Gl2.Laurent
public import ExoticS4.Lib.Gl2.Arc
public import ExoticS4.Lib.Gl2.Basis
public import ExoticS4.Lib.Gl2.Grading
public import ExoticS4.Lib.Gl2.Free
public import ExoticS4.Lib.Gl2.Fibre
public import ExoticS4.Lib.Gl2.Rank
public import ExoticS4.Lib.Gl2.GradedFibre
public import ExoticS4.Lib.Gl2.Matching
public import ExoticS4.Lib.Gl2.Disk
public import ExoticS4.Lib.Gl2.Saddle

/-!
# Unified Assembly for the `GL₂` Arc Category, Disk DG-Categories, and Saddles

This pure-library assembly bridges all 13 root leaves of `ExoticS4/Lib/Gl2/` into four
interlocking packages and a top-level master theorem:

1. **`Gl2ArcFreeBasisPackage`** (`Colour`, `Laurent`, `Arc`, `Basis`, `Grading`, `Free`):
   Proves dot-power reduction, unit/support properties of `Θ` and `λ_π`, exact dotted product
   multiplication `b_S · b_{S'} = T^{|S ∩ S'|} b_{S Δ S'}`, commutativity of diagonal
   endomorphisms in `Arc P k O`, exact equality `gradedHom = dottedSpanDeg`, finite bases and
   exact binomial-sum ranks for every dot-graded piece (including low-degree specializations
   `n = 0, 1, 2`), internal direct sum decomposition of `P.homSub k π`, the `k[X]`-intertwining
   linear equivalence `homSubEquivPolyFun` witnessing `k[T]`-freeness together with its `X = 0`
   evaluation square into `Arc₀.dotted₀Basis`, and canonical specialization to `Pigments.laurent`.
2. **`Gl2ZeroFibreGradedRankPackage`** (`Fibre`, `GradedFibre`, `Rank`):
   Establishes the short exact sequence `0 → Hom(a, b) --[T·]--> Hom(a, b) --[reduce]--> Hom₀(a, b)
   → 0`, total rank `2 ^ c(a, b)`, circle-count symmetry and `c(a, b) = |O| ↔ a = b`, exact
   quantum-degree bounds, extremal 1-dimensional pieces at `|O| ± c(a, b)`, positivity of the
   quantum grading with diagonal 1-dimensional degree `0`, explicit complement Poincaré duality
   `homDegComplementEquiv`, and the commutative exterior-type nilpotent diagonal endomorphism
   algebra at `T = 0`.
3. **`Gl2DiskDGCatMatchingPackage`** (`Disk`, `Matching`):
   Proves injectivity of `Matching.toArc`, circle-count symmetry, maximal-circle characterization
   `a.circleCount b = m ↔ a = b`, triangle-inequality and parity laws for triples of noncrossing
   matchings via `OrbitGenus` and `Grading`, reference-matching independence of `toArc` morphism
   spaces, full `arcRank` bounds/Poincaré-duality/total-sum identities, formality (`H^{≠0} = 0`)
   and bigraded cohomology rank formulas of `Arc₀.dgCat`, and a concrete packaged `Gl2DiskTheory k`
   over Laurent pigments witnessing `exists_gl2DiskTheory`.
4. **`Gl2OrbitGenusSaddlePackage`** (`OrbitGenus`, `Saddle`, `Colour`, `Grading`, `Arc`):
   Proves the global orbit-genus Riemann–Hurwitz identity `|O| + 2·#orbits = c(ρ) + c(τ) +
   c(τρ) + 2·totalGenus`, its exact bridge `compWeight + #orbits = totalGenus + c(τρ)`,
   genus vanishing for identities and all elementary saddles, the `±1` merge/split cycle-count
   jump law, explicit degree-`+1` `k`-linear saddle maps with Frobenius merge/split rules,
   commutativity of saddle operators, and the realization of `Arc` composition `f ≫ g` as the
   composite of all saddles on `extProd f g`.
5. **`Gl2ArcDiskSaddleMaster` & `Gl2FullDiskTheoryAssembly`**:
   Unifies all four packages with cross-package graded saddle-composition reduction theorems and
   the characteristic-zero full disk theory assembly over Laurent pigments.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.ArcDiskSaddleAssembly

open CategoryTheory Equiv Polynomial LaurentPolynomial TauCeti
open ExoticS4 ExoticS4.Gl2

/-! ## Section 1: Colouring Model, Dotted Basis, Grading & `k[T]`-Freeness -/

section ArcFreeBasis

variable {O : Type*} {R : Type*} [CommRing R]

/-- Even powers of a dot reduce to powers of `T`. -/
theorem dot_pow_two_mul [Invertible (2 : R)] (P : Pigments R) (p : O) (n : ℕ) :
    P.dot p ^ (2 * n) = (P.tee : ColFun O R) ^ n := by
  rw [pow_mul, sq, P.dot_mul_dot]

/-- Odd powers of a dot reduce to a power of `T` times the dot. -/
theorem dot_pow_two_mul_add_one [Invertible (2 : R)] (P : Pigments R) (p : O) (n : ℕ) :
    P.dot p ^ (2 * n + 1) = (P.tee : ColFun O R) ^ n * P.dot p := by
  rw [pow_succ, dot_pow_two_mul]

variable [Fintype O] [Invertible (2 : R)]

/-- `Θ * λ_1 = 1` in `ColFun O R`. -/
theorem theta_mul_lam_one (P : Pigments R) : P.theta * P.lam (1 : Perm O) = 1 := by
  rw [mul_comm]
  exact P.lam_one_mul_theta

/-- `Θ` is a unit in `ColFun O R`, with explicit inverse `λ_1`. -/
theorem theta_isUnit (P : Pigments R) : IsUnit (P.theta (O := O)) :=
  ⟨⟨P.theta, P.lam (1 : Perm O), theta_mul_lam_one P, P.lam_one_mul_theta⟩, rfl⟩

/-- `λ_1` is a unit in `ColFun O R`, with explicit inverse `Θ`. -/
theorem lam_one_isUnit (P : Pigments R) : IsUnit (P.lam (1 : Perm O)) :=
  ⟨⟨P.lam (1 : Perm O), P.theta, P.lam_one_mul_theta, theta_mul_lam_one P⟩, rfl⟩

/-- Every function in `P.homSub k π` vanishes on colourings not stabilized by `π`. -/
theorem homSub_apply_eq_zero_of_not_mem {k : Type*} [CommRing k] [Algebra k R]
    (P : Pigments R) {π : Perm O} {f : ColFun O R} (hf : f ∈ P.homSub k π)
    {σ : O → Bool} (hσ : π ∉ colourStabilizer σ) : f σ = 0 := by
  obtain ⟨a, -, rfl⟩ := P.mem_homSub.1 hf
  rw [Pi.mul_apply, P.lam_apply_of_not_mem hσ, zero_mul]

/-- The Hom lattice `P.homSub k π` is closed under multiplication by elements of `P.dotAlg k O`. -/
theorem dotAlg_mul_mem_homSub {k : Type*} [CommRing k] [Algebra k R]
    (P : Pigments R) {π : Perm O} {a f : ColFun O R}
    (ha : a ∈ P.dotAlg k O) (hf : f ∈ P.homSub k π) : a * f ∈ P.homSub k π := by
  obtain ⟨b, hb, rfl⟩ := P.mem_homSub.1 hf
  exact P.mem_homSub.2 ⟨a * b, mul_mem ha hb, by ring⟩

/-- The undotted generator `b_∅` is `λ_π`. -/
theorem dotted_empty (P : Pigments R) (π : Perm O) : P.dotted π ∅ = P.lam π := by
  simp [Pigments.dotted]

omit [Fintype O] in
open Classical in
/-- Product of two subsets of cycle-dots splits into `T ^ |S ∩ S'|` times the symmetric-difference
product of cycle-dots. -/
theorem prod_dot_mul_prod_dot (P : Pigments R) (π : Perm O)
    (S S' : Finset (Quotient (Perm.SameCycle.setoid π))) :
    (∏ C ∈ S, P.dot C.out) * (∏ C ∈ S', P.dot C.out) =
      (P.tee : ColFun O R) ^ (S ∩ S').card * ∏ C ∈ symmDiff S S', P.dot C.out := by
  have hS : ∏ C ∈ S, P.dot C.out =
      (∏ C ∈ S \ S', P.dot C.out) * ∏ C ∈ S ∩ S', P.dot C.out := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S S'), Finset.sdiff_union_inter]
  have hS' : ∏ C ∈ S', P.dot C.out =
      (∏ C ∈ S' \ S, P.dot C.out) * ∏ C ∈ S ∩ S', P.dot C.out := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter S' S),
      Finset.sdiff_union_inter]
  have hsymm : ∏ C ∈ symmDiff S S', P.dot C.out =
      (∏ C ∈ S \ S', P.dot C.out) * ∏ C ∈ S' \ S, P.dot C.out := by
    rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  have hinter : (∏ C ∈ S ∩ S', P.dot C.out) * (∏ C ∈ S ∩ S', P.dot C.out) =
      (P.tee : ColFun O R) ^ (S ∩ S').card := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun C _ => P.dot_mul_dot C.out,
      Finset.prod_const]
  rw [hS, hS', hsymm]
  calc
    ((∏ C ∈ S \ S', P.dot C.out) * ∏ C ∈ S ∩ S', P.dot C.out) *
        ((∏ C ∈ S' \ S, P.dot C.out) * ∏ C ∈ S ∩ S', P.dot C.out)
      = ((∏ C ∈ S ∩ S', P.dot C.out) * ∏ C ∈ S ∩ S', P.dot C.out) *
          ((∏ C ∈ S \ S', P.dot C.out) * ∏ C ∈ S' \ S, P.dot C.out) := by ring
    _ = (P.tee : ColFun O R) ^ (S ∩ S').card *
          ((∏ C ∈ S \ S', P.dot C.out) * ∏ C ∈ S' \ S, P.dot C.out) := by rw [hinter]

open Classical in
/-- Exact product of two dotted generators on a permutation equal to `1`, multiplied by `Θ`. -/
theorem dotted_mul_dotted_mul_theta_of_eq_one (P : Pigments R) {π : Perm O} (hπ : π = 1)
    (S S' : Finset (Quotient (Perm.SameCycle.setoid π))) :
    P.dotted π S * P.dotted π S' * P.theta =
      (P.tee : ColFun O R) ^ (S ∩ S').card * P.dotted π (symmDiff S S') := by
  subst hπ
  simp only [Pigments.dotted]
  calc
    P.lam 1 * (∏ C ∈ S, P.dot C.out) * (P.lam 1 * ∏ C ∈ S', P.dot C.out) * P.theta
      = P.lam 1 * (P.lam 1 * P.theta) *
          ((∏ C ∈ S, P.dot C.out) * ∏ C ∈ S', P.dot C.out) := by ring
    _ = P.lam 1 * ((P.tee : ColFun O R) ^ (S ∩ S').card *
          ∏ C ∈ symmDiff S S', P.dot C.out) := by
        rw [P.lam_one_mul_theta, mul_one, prod_dot_mul_prod_dot]
    _ = (P.tee : ColFun O R) ^ (S ∩ S').card *
          (P.lam 1 * ∏ C ∈ symmDiff S S', P.dot C.out) := by ring

/-- Endomorphism composition in `Arc P k O` is commutative. -/
theorem arc_end_comp_comm {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    (a : Arc P k O) (f g : a ⟶ a) : f ≫ g = g ≫ f := by
  refine Subtype.ext ?_
  change f.val * g.val * P.theta = g.val * f.val * P.theta
  ring

/-- The dotted generator `b_S` packaged as a morphism in `Arc P k O`. -/
def arcDotted {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) : a ⟶ b :=
  ⟨P.dotted (b.perm⁻¹ * a.perm) S, P.dotted_mem k (b.perm⁻¹ * a.perm) S⟩

@[simp]
theorem arcDotted_val {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    (arcDotted a b S).val = P.dotted (b.perm⁻¹ * a.perm) S := rfl

open Classical in
/-- Exact composition law for dotted diagonal endomorphisms in `Arc P k O`:
`b_S ≫ b_{S'} = T^{|S ∩ S'|} b_{S Δ S'}`. -/
theorem arcDotted_self_comp_val {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    (a : Arc P k O)
    (S S' : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    (arcDotted a a S ≫ arcDotted a a S').val =
      (P.tee : ColFun O R) ^ (S ∩ S').card *
        P.dotted (a.perm⁻¹ * a.perm) (symmDiff S S') :=
  dotted_mul_dotted_mul_theta_of_eq_one P (inv_mul_cancel a.perm) S S'

/-- Converse inclusion to `Pigments.gradedHom_le_dottedSpanDeg`: every generator `T^j b_S` of dot
degree `n` lies in `P.gradedHom k π n`. -/
theorem dottedSpanDeg_le_gradedHom (k : Type*) [CommRing k] [Algebra k R]
    (P : Pigments R) (π : Perm O) (n : ℕ) :
    P.dottedSpanDeg k π n ≤ P.gradedHom k π n := by
  rw [Pigments.dottedSpanDeg, Submodule.span_le]
  rintro _ ⟨j, S, rfl, rfl⟩
  refine P.mem_gradedHom.2 ⟨P.tee ^ j * ∏ C ∈ S, P.dot C.out, ?_, ?_⟩
  · have hT : (P.tee : ColFun O R) ^ j ∈ P.dotDeg k (j * 2) :=
      P.pow_mem_dotDeg P.tee_mem_dotDeg j
    have hS : ∏ C ∈ S, P.dot C.out ∈ P.dotDeg k S.card := by
      have hprod := P.prod_mem_dotDeg (k := k) S (fun C => P.dot C.out) (fun _ => 1)
        fun C _ => P.dot_mem_dotDeg C.out
      rwa [Finset.sum_const, smul_eq_mul, mul_one] at hprod
    have hmul := P.mul_mem_dotDeg hT hS
    have hdeg : j * 2 + S.card = S.card + 2 * j := by ring
    rwa [hdeg] at hmul
  · simp only [Pigments.dotted]
    ring

/-- **Exact identification of the dot-graded pieces:**
`P.gradedHom k π n = P.dottedSpanDeg k π n`. -/
theorem gradedHom_eq_dottedSpanDeg (k : Type*) [CommRing k] [Algebra k R]
    (P : Pigments R) (π : Perm O) (n : ℕ) :
    P.gradedHom k π n = P.dottedSpanDeg k π n :=
  le_antisymm (P.gradedHom_le_dottedSpanDeg π n) (dottedSpanDeg_le_gradedHom k P π n)

/-- Every dot-graded piece lies inside `P.homSub k π`. -/
theorem gradedHom_le_homSub (k : Type*) [CommRing k] [Algebra k R]
    (P : Pigments R) (π : Perm O) (n : ℕ) :
    P.gradedHom k π n ≤ P.homSub k π :=
  (P.gradedHom_le_dottedSpanDeg π n).trans (P.dottedSpanDeg_le_homSub π n)

open Classical in
/-- The finite index set of pairs `(j, S)` of total dot degree `|S| + 2 j = n`. -/
def gradedIndex (π : Perm O) (n : ℕ) :
    Finset (ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) :=
  (Finset.range (n / 2 + 1) ×ˢ
      (Finset.univ : Finset (Finset (Quotient (Perm.SameCycle.setoid π)))))
    |>.filter fun x => x.2.card + 2 * x.1 = n

/-- Membership characterization of `gradedIndex π n`. -/
theorem mem_gradedIndex (π : Perm O) (n : ℕ)
    (x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) :
    x ∈ gradedIndex π n ↔ x.2.card + 2 * x.1 = n := by
  classical
  simp only [gradedIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro h
  omega

/-- Exact cardinality of `gradedIndex π n` as a sum of binomial coefficients. -/
theorem card_gradedIndex (π : Perm O) (n : ℕ) :
    (gradedIndex π n).card =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.card (Quotient (Perm.SameCycle.setoid π))).choose (n - 2 * j) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (n / 2 + 1))
    (fun x hx => Finset.mem_range.2 (by have := (mem_gradedIndex π n x).1 hx; omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : 2 * j ≤ n := by
    have := Finset.mem_range.1 hj
    omega
  have hcard :
      ((gradedIndex π n).filter fun x => x.1 = j).card =
        ((Finset.univ : Finset (Quotient (Perm.SameCycle.setoid π))).powersetCard (n - 2 * j)).card
      := by
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_gradedIndex] at hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ h
      rw [Finset.mem_filter] at hx₁ hx₂
      exact Prod.ext (hx₁.2.trans hx₂.2.symm) h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨(j, S), ?_, rfl⟩
      rw [Finset.mem_filter, mem_gradedIndex]
      exact ⟨by simp only [hS.2]; omega, rfl⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The dot-graded piece `P.gradedHom k π n` viewed as a submodule of `P.homSub k π`. -/
def gradedHomSub (k : Type*) [CommRing k] [Algebra k R]
    (P : Pigments R) (π : Perm O) (n : ℕ) : Submodule k (P.homSub k π) :=
  (P.gradedHom k π n).comap (P.homSub k π).subtype

theorem mem_gradedHomSub {k : Type*} [CommRing k] [Algebra k R]
    (P : Pigments R) (π : Perm O) (n : ℕ) (f : P.homSub k π) :
    f ∈ gradedHomSub k P π n ↔ f.val ∈ P.gradedHom k π n := Iff.rfl

/-- Composition in `Arc P k O` maps `gradedHomSub n × gradedHomSub n'` into
`gradedHomSub (n + n' + compWeight)`. -/
theorem arc_comp_mem_gradedHomSub {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    {a b c : Arc P k O} {n n' : ℕ} {f : a ⟶ b} {g : b ⟶ c}
    (hf : f ∈ gradedHomSub k P (b.perm⁻¹ * a.perm) n)
    (hg : g ∈ gradedHomSub k P (c.perm⁻¹ * b.perm) n') :
    f ≫ g ∈ gradedHomSub k P (c.perm⁻¹ * a.perm)
      (n + n' + compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)) := by
  have h := P.mul_mul_theta_mem_gradedHom (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) hf hg
  rwa [mul_assoc, mul_inv_cancel_left] at h

/-- Multiplication by `T` shifts `gradedHomSub` degree by `+2`. -/
theorem teeMul_mem_gradedHomSub {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}
    {a b : Arc P k O} {n : ℕ} {f : a ⟶ b}
    (hf : f ∈ gradedHomSub k P (b.perm⁻¹ * a.perm) n) :
    Arc₀.teeMul a b f ∈ gradedHomSub k P (b.perm⁻¹ * a.perm) (n + 2) := by
  rw [mem_gradedHomSub, gradedHom_eq_dottedSpanDeg] at hf ⊢
  exact P.tee_mul_mem_dottedSpanDeg (b.perm⁻¹ * a.perm) hf

section Transcendental

variable {k : Type*} [CommRing k] [Algebra k R] (P : Pigments R)

/-- Explicit finite `k`-basis of `P.gradedHom k π n` indexed by `gradedIndex π n`. -/
def gradedHomBasis (hT : Transcendental k P.teeVal) (π : Perm O) (n : ℕ) :
    Module.Basis ↥(gradedIndex π n) k (P.gradedHom k π n) := by
  have hli : LinearIndependent k (fun x : ↥(gradedIndex π n) =>
      P.tee ^ x.val.1 * P.dotted π x.val.2) :=
    (P.linearIndependent_tee_pow_mul_dotted hT π).comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span k (Set.range fun x : ↥(gradedIndex π n) =>
      P.tee ^ x.val.1 * P.dotted π x.val.2) = P.gradedHom k π n := by
    rw [gradedHom_eq_dottedSpanDeg, Pigments.dottedSpanDeg]
    congr 1
    ext f
    simp only [Set.mem_range, Subtype.exists, mem_gradedIndex, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j, S⟩, hdeg, rfl⟩
      exact ⟨j, S, hdeg, rfl⟩
    · rintro ⟨j, S, hdeg, rfl⟩
      exact ⟨(j, S), hdeg, rfl⟩
  exact (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

theorem gradedHomBasis_apply (hT : Transcendental k P.teeVal) (π : Perm O) (n : ℕ)
    (x : ↥(gradedIndex π n)) :
    (gradedHomBasis P hT π n x : ColFun O R) = P.tee ^ x.val.1 * P.dotted π x.val.2 := by
  simp only [gradedHomBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

/-- Every dot-graded piece `P.gradedHom k π n` is finitely generated over `k`. -/
theorem finite_gradedHom (hT : Transcendental k P.teeVal) (π : Perm O) (n : ℕ) :
    Module.Finite k (P.gradedHom k π n) :=
  Module.Finite.of_basis (gradedHomBasis P hT π n)

/-- **Exact dot-graded `finrank` over `k`:** the rank of `P.gradedHom k π n` is
`∑_{j ≤ ⌊n/2⌋} (c(π) choose (n - 2j))`. -/
theorem finrank_gradedHom [Nontrivial k] (hT : Transcendental k P.teeVal) (π : Perm O) (n : ℕ) :
    Module.finrank k (P.gradedHom k π n) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (Nat.card (Quotient (Perm.SameCycle.setoid π))).choose (n - 2 * j) := by
  rw [Module.finrank_eq_card_basis (gradedHomBasis P hT π n), Fintype.card_coe, card_gradedIndex]

/-- Dot-degree `0` of `P.gradedHom k π` is 1-dimensional (spanned by `λ_π`). -/
theorem finrank_gradedHom_zero [Nontrivial k] (hT : Transcendental k P.teeVal) (π : Perm O) :
    Module.finrank k (P.gradedHom k π 0) = 1 := by
  rw [finrank_gradedHom P hT π 0]
  simp

/-- Dot-degree `1` of `P.gradedHom k π` has rank equal to the number of cycles of `π`. -/
theorem finrank_gradedHom_one [Nontrivial k] (hT : Transcendental k P.teeVal) (π : Perm O) :
    Module.finrank k (P.gradedHom k π 1) = Nat.card (Quotient (Perm.SameCycle.setoid π)) := by
  rw [finrank_gradedHom P hT π 1]
  simp

/-- Dot-degree `2` of `P.gradedHom k π` has rank `c(π).choose 2 + 1` (pairs of distinct dots plus
`T · λ_π`). -/
theorem finrank_gradedHom_two [Nontrivial k] (hT : Transcendental k P.teeVal) (π : Perm O) :
    Module.finrank k (P.gradedHom k π 2) =
      (Nat.card (Quotient (Perm.SameCycle.setoid π))).choose 2 + 1 := by
  rw [finrank_gradedHom P hT π 2]
  simp [Finset.sum_range_succ]

theorem gradedHomSub_eq_span_image (hT : Transcendental k P.teeVal) (π : Perm O) (n : ℕ) :
    gradedHomSub k P π n =
      Submodule.span k (P.homBasis hT π '' {x | x.2.card + 2 * x.1 = n}) := by
  apply le_antisymm
  · intro f hf
    have hf' : f.val ∈ P.dottedSpanDeg k π n := by
      rw [← gradedHom_eq_dottedSpanDeg]
      exact hf
    suffices ∀ v (_ : v ∈ P.dottedSpanDeg k π n) (hv : v ∈ P.homSub k π),
        (⟨v, hv⟩ : P.homSub k π) ∈
          Submodule.span k (P.homBasis hT π '' {x | x.2.card + 2 * x.1 = n}) from
      this f.val hf' f.property
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, S, hdeg, rfl⟩ := hv
      intro hv'
      have heq : (⟨P.tee ^ j * P.dotted π S, hv'⟩ : P.homSub k π) = P.homBasis hT π (j, S) :=
        Subtype.ext (P.homBasis_apply hT π (j, S)).symm
      rw [heq]
      exact Submodule.subset_span ⟨(j, S), hdeg, rfl⟩
    | zero =>
      intro hv'
      have : (⟨0, hv'⟩ : P.homSub k π) = 0 := rfl
      rw [this]
      exact zero_mem _
    | add x y hx hy ihx ihy =>
      intro hv'
      have hx0 := P.dottedSpanDeg_le_homSub π n hx
      have hy0 := P.dottedSpanDeg_le_homSub π n hy
      have : (⟨x + y, hv'⟩ : P.homSub k π) = (⟨x, hx0⟩ : P.homSub k π) + ⟨y, hy0⟩ := rfl
      rw [this]
      exact add_mem (ihx hx0) (ihy hy0)
    | smul r x hx ihx =>
      intro hv'
      have hx0 := P.dottedSpanDeg_le_homSub π n hx
      have : (⟨r • x, hv'⟩ : P.homSub k π) = r • (⟨x, hx0⟩ : P.homSub k π) := rfl
      rw [this]
      exact Submodule.smul_mem _ r (ihx hx0)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, S⟩, hdeg, rfl⟩
    change (P.homBasis hT π (j, S)).val ∈ P.gradedHom k π n
    rw [gradedHom_eq_dottedSpanDeg, P.homBasis_apply]
    exact Submodule.subset_span ⟨j, S, hdeg, rfl⟩

/-- **Internal dot-graded direct sum decomposition of `P.homSub k π`.** -/
theorem isInternal_gradedHomSub (hT : Transcendental k P.teeVal) (π : Perm O) :
    DirectSum.IsInternal (gradedHomSub k P π) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · have hdisj : Disjoint {x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π)) |
        x.2.card + 2 * x.1 = n}
        {x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π)) | x.2.card + 2 * x.1 ≠ n} :=
      Set.disjoint_left.2 fun _ h h' => h' h
    rw [gradedHomSub_eq_span_image P hT]
    refine ((P.homBasis hT π).linearIndependent.disjoint_span_image hdisj).mono_right
      (iSup₂_le fun m hm => ?_)
    rw [gradedHomSub_eq_span_image P hT]
    exact Submodule.span_mono (Set.image_mono fun x hx => by
      change x.2.card + 2 * x.1 = m at hx
      change x.2.card + 2 * x.1 ≠ n
      rw [hx]
      exact hm)
  · rw [eq_top_iff, ← (P.homBasis hT π).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_iSup_of_mem (x.2.card + 2 * x.1) ?_
    rw [gradedHomSub_eq_span_image P hT]
    exact Submodule.subset_span ⟨x, rfl, rfl⟩

/-- The `k`-linear map sending a polynomial `p : k[X]` to `∑ j, (p.coeff j) • homBasis (j, S)`. -/
def polyCoordToHomSub (hT : Transcendental k P.teeVal) (π : Perm O)
    (S : Finset (Quotient (Perm.SameCycle.setoid π))) : k[X] →ₗ[k] P.homSub k π where
  toFun p := p.sum fun j c => c • P.homBasis hT π (j, S)
  map_add' p q :=
    Polynomial.sum_add_index p q _ (fun _ => zero_smul k _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r p := by
    simp only [RingHom.id_apply, Polynomial.sum_def]
    rw [Finset.smul_sum]
    have hsub : (r • p).support ⊆ p.support := by
      intro j hj
      rw [Polynomial.mem_support_iff] at hj ⊢
      intro hp
      apply hj
      rw [AddMonoidAlgebra.coeff_smul_apply, hp, smul_zero]
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]
    · intro j _ hj
      rw [Polynomial.notMem_support_iff.1 hj, zero_smul]

open Classical in
/-- The `k`-linear map sending `P.homSub k π` to `k[X]`-valued functions on subsets of cycles of
`π`, sending `T^j b_S` to `X^j` in coordinate `S`. -/
def homSubToPolyFun (hT : Transcendental k P.teeVal) (π : Perm O) :
    P.homSub k π →ₗ[k] (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) :=
  (P.homBasis hT π).constr k fun x => Pi.single x.2 (Polynomial.X ^ x.1)

open Classical in
/-- The inverse `k`-linear map reconstructing an element of `P.homSub k π` from its polynomial
coordinates on each subset `S` of cycles of `π`. -/
def polyFunToHomSub (hT : Transcendental k P.teeVal) (π : Perm O) :
    (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) →ₗ[k] P.homSub k π :=
  ∑ S : Finset (Quotient (Perm.SameCycle.setoid π)),
    polyCoordToHomSub P hT π S ∘ₗ LinearMap.proj S

open Classical in
theorem homSubToPolyFun_homBasis (hT : Transcendental k P.teeVal) (π : Perm O)
    (x : ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) :
    homSubToPolyFun P hT π (P.homBasis hT π x) =
      Pi.single x.2 (Polynomial.X ^ x.1) := by
  simp [homSubToPolyFun]

open Classical in
theorem polyFunToHomSub_single_X_pow (hT : Transcendental k P.teeVal) (π : Perm O)
    (j : ℕ) (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    polyFunToHomSub P hT π (Pi.single S (Polynomial.X ^ j)) = P.homBasis hT π (j, S) := by
  simp only [polyFunToHomSub, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single S]
  · rw [Pi.single_eq_same]
    change (Polynomial.X ^ j : k[X]).sum (fun i c => c • P.homBasis hT π (i, S)) = _
    rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (zero_smul k _), one_smul]
  · intro S' _ hne
    rw [Pi.single_eq_of_ne hne, map_zero]
  · intro h
    exact absurd (Finset.mem_univ S) h

/-- **Explicit `k[T]`-freeness isomorphism:** `P.homSub k π ≃ₗ[k] (Finset (cycles π) → k[X])`,
intertwining multiplication by `T` with multiplication by `X`. -/
def homSubEquivPolyFun (hT : Transcendental k P.teeVal) (π : Perm O) :
    P.homSub k π ≃ₗ[k] (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) :=
  LinearEquiv.ofLinearMap (homSubToPolyFun P hT π) (polyFunToHomSub P hT π)
    (by
      classical
      refine LinearMap.ext fun g => funext fun S₀ => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, polyFunToHomSub, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.proj_apply, map_sum]
      have hterm : ∀ S : Finset (Quotient (Perm.SameCycle.setoid π)),
          homSubToPolyFun P hT π (polyCoordToHomSub P hT π S (g S)) =
            Pi.single S (g S) := by
        intro S
        change homSubToPolyFun P hT π ((g S).sum fun j c => c • P.homBasis hT π (j, S)) = _
        rw [Polynomial.sum_def, map_sum]
        funext S'
        rw [Finset.sum_apply]
        by_cases hSS' : S' = S
        · subst hSS'
          rw [Pi.single_eq_same]
          have hsum :
              ∑ j ∈ (g S').support,
                  homSubToPolyFun P hT π ((g S').coeff j • P.homBasis hT π (j, S')) S' =
                ∑ j ∈ (g S').support, Polynomial.C ((g S').coeff j) * Polynomial.X ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, homSubToPolyFun_homBasis, Pi.smul_apply, Pi.single_eq_same,
              Polynomial.smul_eq_C_mul]
          rw [hsum]
          exact (Polynomial.as_sum_support_C_mul_X_pow (g S')).symm
        · rw [Pi.single_eq_of_ne hSS']
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, homSubToPolyFun_homBasis, Pi.smul_apply, Pi.single_eq_of_ne hSS',
            smul_zero]
      have hsum :
          ∑ S : Finset (Quotient (Perm.SameCycle.setoid π)),
              homSubToPolyFun P hT π (polyCoordToHomSub P hT π S (g S)) S₀ =
            ∑ S : Finset (Quotient (Perm.SameCycle.setoid π)),
              (Pi.single S (g S) : Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) S₀ :=
        Finset.sum_congr rfl fun S _ => congrFun (hterm S) S₀
      rw [hsum, Finset.sum_eq_single S₀]
      · simp
      · intro S _ hne
        simp [Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ S₀) h)
    (by
      refine (P.homBasis hT π).ext fun ⟨j, S⟩ => ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, homSubToPolyFun_homBasis,
        polyFunToHomSub_single_X_pow])

/-- `homSubEquivPolyFun` intertwines multiplication by `T` with multiplication by `Polynomial.X`. -/
theorem homSubEquivPolyFun_teeMul (hT : Transcendental k P.teeVal) (π : Perm O) (f : P.homSub k π)
    (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    homSubEquivPolyFun P hT π ⟨P.tee * f.val, P.tee_mul_mem f.property⟩ S =
      Polynomial.X * homSubEquivPolyFun P hT π f S := by
  classical
  let teeL : P.homSub k π →ₗ[k] P.homSub k π :=
    (LinearMap.mulLeft k P.tee).restrict fun _ hf => P.tee_mul_mem hf
  let mulXL : (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) →ₗ[k]
      (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X]) :=
    LinearMap.pi fun S' =>
      (LinearMap.mulLeft k (Polynomial.X : k[X])) ∘ₗ LinearMap.proj S'
  have hcomp : (homSubEquivPolyFun P hT π).toLinearMap ∘ₗ teeL =
      mulXL ∘ₗ (homSubEquivPolyFun P hT π).toLinearMap := by
    refine (P.homBasis hT π).ext fun ⟨j, S₀⟩ => ?_
    have ht : teeL (P.homBasis hT π (j, S₀)) = P.homBasis hT π (j + 1, S₀) := by
      refine Subtype.ext ?_
      change P.tee * (P.homBasis hT π (j, S₀)).val = (P.homBasis hT π (j + 1, S₀)).val
      rw [P.homBasis_apply, P.homBasis_apply, pow_succ]
      ring
    funext S'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ht, homSubEquivPolyFun,
      LinearEquiv.coe_ofLinearMap, homSubToPolyFun_homBasis, mulXL, LinearMap.pi_apply,
      LinearMap.proj_apply, LinearMap.mulLeft_apply]
    by_cases hS : S' = S₀
    · subst hS
      simp [Pi.single_eq_same, pow_succ']
    · simp [Pi.single_eq_of_ne hS]
  exact congrFun (LinearMap.congr_fun hcomp f) S

/-- **Evaluation at `X = 0` computes `T = 0` fibre reduction:**
evaluating the `S`-th polynomial coordinate of `f : a ⟶ b` at `0` recovers the `S`-th coordinate
of `Arc₀.reduceHom a b f` in `Arc₀.dotted₀Basis hT a b`. -/
theorem homSubEquivPolyFun_eval_zero (hT : Transcendental k P.teeVal) (a b : Arc P k O)
    (f : a ⟶ b) (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Polynomial.eval 0 (homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm) f S) =
      (Arc₀.dotted₀Basis hT a b).repr (Arc₀.reduceHom a b f) S := by
  classical
  let lhsL : (a ⟶ b) →ₗ[k] k :=
    (Polynomial.aeval (0 : k)).toLinearMap ∘ₗ LinearMap.proj S ∘ₗ
      (homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm)).toLinearMap
  let rhsL : (a ⟶ b) →ₗ[k] k :=
    (Arc₀.dotted₀Basis hT a b).coord S ∘ₗ Arc₀.reduceHom a b
  have hEq : lhsL = rhsL := by
    refine (Arc₀.homBasis hT a b).ext fun ⟨j, S₀⟩ => ?_
    simp only [lhsL, rhsL, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.proj_apply, AlgHom.toLinearMap_apply, Polynomial.aeval_def,
      Module.Basis.coord_apply]
    change Polynomial.eval 0 (homSubToPolyFun P hT (b.perm⁻¹ * a.perm)
        (P.homBasis hT (b.perm⁻¹ * a.perm) (j, S₀)) S) = _
    rw [homSubToPolyFun_homBasis]
    cases j with
    | zero =>
      have hd : Arc₀.reduceHom a b (Arc₀.homBasis hT a b (0, S₀)) =
          Arc₀.dotted₀Basis hT a b S₀ := by
        simp [Arc₀.dotted₀Basis, Arc₀.dotted₀]
      rw [hd, Module.Basis.repr_self, Finsupp.single_apply, pow_zero]
      by_cases hS : S = S₀
      · subst hS; simp [Pi.single_eq_same]
      · simp [hS, Ne.symm hS]
    | succ j =>
      have h0 : Arc₀.reduceHom a b (Arc₀.homBasis hT a b (j + 1, S₀)) = 0 := by
        rw [← Arc₀.teeMul_homBasis hT a b (j, S₀), Arc₀.reduceHom_teeMul]
      rw [h0, map_zero, Finsupp.zero_apply]
      by_cases hS : S = S₀
      · subst hS; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hS]
  exact LinearMap.congr_fun hEq f

/-- On `Arc P k O`, multiplication by `T` is injective whenever `T` is transcendental over `k`. -/
theorem teeMul_injective (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Function.Injective (Arc₀.teeMul a b) := by
  intro f g hfg
  apply (homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm)).injective
  funext S
  have hS := congrFun (congrArg (homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm)) hfg) S
  have hf : homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm) (Arc₀.teeMul a b f) S =
      Polynomial.X * homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm) f S :=
    homSubEquivPolyFun_teeMul P hT (b.perm⁻¹ * a.perm) f S
  have hg : homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm) (Arc₀.teeMul a b g) S =
      Polynomial.X * homSubEquivPolyFun P hT (b.perm⁻¹ * a.perm) g S :=
    homSubEquivPolyFun_teeMul P hT (b.perm⁻¹ * a.perm) g S
  rw [hf, hg] at hS
  ext n
  have hn := congrArg (fun p : k[X] => p.coeff (n + 1)) hS
  simpa [Polynomial.coeff_X_mul] using hn

end Transcendental

/-- Exact value of `teeVal` for the Laurent pigments `t, i t`. -/
theorem laurent_teeVal {K : Type*} [CommRing K] [Invertible (2 : K)]
    [Invertible (2 : K[T;T⁻¹])] (i : K) (hi : i ^ 2 = -1) :
    (Pigments.laurent i hi).teeVal =
      LaurentPolynomial.C ((⅟2 : K) ^ 2) * LaurentPolynomial.T 4 := by
  have h2 : (⅟2 : K[T;T⁻¹]) = LaurentPolynomial.C (⅟2 : K) := by
    refine invOf_eq_right_inv ?_
    rw [← map_ofNat (LaurentPolynomial.C (R := K)) 2, ← map_mul, mul_invOf_self, map_one]
  rw [Pigments.teeVal, h2, Pigments.laurent]
  simp only [Bool.false_eq_true, ite_false, LaurentPolynomial.T_pow, mul_pow, ← map_pow]
  norm_num

open Classical in
/-- **Package 1: Colouring Model, Dotted Basis, Dot Grading & `k[T]`-Freeness.**
Bundles the full `k[T]`-free graded lattice structure on every Hom space of `Arc P k O`
(paper F, Lemma 2.2, l.1201-1232). -/
structure Gl2ArcFreeBasisPackage {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R] (O : Type*) [Fintype O] where
  /-- Transcendence of `T = (u / 2)²` over `k`. -/
  tee_transcendental : Transcendental k P.teeVal
  /-- Exact `k`-basis `T^j b_S` of each Hom lattice `P.homSub k π`. -/
  basis : ∀ π : Perm O,
    Module.Basis (ℕ × Finset (Quotient (Perm.SameCycle.setoid π))) k (P.homSub k π)
  /-- Exact equality `P.gradedHom k π n = P.dottedSpanDeg k π n`. -/
  graded_eq_span : ∀ (π : Perm O) (n : ℕ), P.gradedHom k π n = P.dottedSpanDeg k π n
  /-- Finite `k`-basis of each dot-graded piece `P.gradedHom k π n`. -/
  gradedBasis : ∀ (π : Perm O) (n : ℕ),
    Module.Basis ↥(gradedIndex π n) k (P.gradedHom k π n)
  /-- Internal direct sum decomposition of `P.homSub k π` into its dot-graded pieces. -/
  graded_internal : ∀ π : Perm O, DirectSum.IsInternal (gradedHomSub k P π)
  /-- Explicit `k`-linear equivalence `P.homSub k π ≃ₗ[k] (Finset (cycles π) → k[X])`. -/
  polyEquiv : ∀ π : Perm O,
    P.homSub k π ≃ₗ[k] (Finset (Quotient (Perm.SameCycle.setoid π)) → k[X])
  /-- `polyEquiv` intertwines multiplication by `T` with multiplication by `Polynomial.X`. -/
  poly_equiv_tee : ∀ (π : Perm O) (f : P.homSub k π)
    (S : Finset (Quotient (Perm.SameCycle.setoid π))),
    polyEquiv π ⟨P.tee * f.val, P.tee_mul_mem f.property⟩ S =
      Polynomial.X * polyEquiv π f S
  /-- Evaluating `polyEquiv` at `0` recovers the `Arc₀.dotted₀Basis` coordinates. -/
  poly_equiv_eval_zero : ∀ (a b : Arc P k O) (f : a ⟶ b)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))),
    Polynomial.eval 0 (polyEquiv (b.perm⁻¹ * a.perm) f S) =
      (Arc₀.dotted₀Basis tee_transcendental a b).repr (Arc₀.reduceHom a b f) S
  /-- Injectivity of multiplication by `T` on every `Arc` Hom space. -/
  teeMul_inj : ∀ a b : Arc P k O, Function.Injective (Arc₀.teeMul a b)
  /-- Commutativity of diagonal endomorphisms in `Arc P k O`. -/
  end_comm : ∀ (a : Arc P k O) (f g : a ⟶ a), f ≫ g = g ≫ f
  /-- Exact dotted multiplication law `b_S ≫ b_{S'} = T^{|S ∩ S'|} b_{S Δ S'}` on `End(a)`. -/
  end_dotted_comp : ∀ (a : Arc P k O)
    (S S' : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))),
    (arcDotted a a S ≫ arcDotted a a S').val =
      (P.tee : ColFun O R) ^ (S ∩ S').card *
        P.dotted (a.perm⁻¹ * a.perm) (symmDiff S S')

/-- Canonical construction of `Gl2ArcFreeBasisPackage` from any pigments with transcendental `T`. -/
def Gl2ArcFreeBasisPackage.mkOfTranscendental {R : Type*} [CommRing R]
    [Invertible (2 : R)] (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [Fintype O] (hT : Transcendental k P.teeVal) :
    Gl2ArcFreeBasisPackage P k O where
  tee_transcendental := hT
  basis := P.homBasis hT
  graded_eq_span := gradedHom_eq_dottedSpanDeg k P
  gradedBasis := gradedHomBasis P hT
  graded_internal := isInternal_gradedHomSub P hT
  polyEquiv := homSubEquivPolyFun P hT
  poly_equiv_tee := homSubEquivPolyFun_teeMul P hT
  poly_equiv_eval_zero := homSubEquivPolyFun_eval_zero P hT
  teeMul_inj := teeMul_injective P hT
  end_comm := arc_end_comp_comm
  end_dotted_comp := arcDotted_self_comp_val

/-- Canonical specialization of `Gl2ArcFreeBasisPackage` to Laurent pigments `t, i t`. -/
def Gl2ArcFreeBasisPackage.ofLaurent {K : Type*} [CommRing K]
    [IsDomain K] [Invertible (2 : K)] [Invertible (2 : K[T;T⁻¹])] (i : K) (hi : i ^ 2 = -1)
    (k : Type*) [CommRing k] [Algebra k K] (O : Type*) [Fintype O]
    (hinj : Function.Injective (algebraMap k K)) :
    Gl2ArcFreeBasisPackage (Pigments.laurent i hi) k O :=
  Gl2ArcFreeBasisPackage.mkOfTranscendental (Pigments.laurent i hi) k O
    (Pigments.laurent_transcendental i hi hinj)

end ArcFreeBasis

/-! ## Section 2: `T = 0` Fibre, Quantum Grading & Exact `finrank` Formula -/

section ZeroFibreGradedRank

section CirclesBasic

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] {k : Type*} {P : Pigments R}

/-- Symmetry of circle counts: `c(a, b) = c(b, a)`. -/
theorem circles_symm [Invertible (2 : R)] [CommRing k] [Algebra k R] (a b : Arc P k O) :
    Arc₀.circles a b = Arc₀.circles b a := by
  classical
  rw [Arc₀.circles_eq_natCard, Arc₀.circles_eq_natCard]
  have hinv : (b.perm⁻¹ * a.perm)⁻¹ = a.perm⁻¹ * b.perm := by
    rw [mul_inv_rev, inv_inv]
  rw [← hinv]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun p : O => Quotient.mk (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)⁻¹) p)
      fun p q h => Quotient.sound (show (b.perm⁻¹ * a.perm)⁻¹.SameCycle p q by
        rwa [Perm.sameCycle_inv]))
    ⟨?_, ?_⟩)
  · intro x y
    induction x using Quotient.inductionOn with | _ p
    induction y using Quotient.inductionOn with | _ q
    intro h
    exact Quotient.sound ((Perm.sameCycle_inv (f := b.perm⁻¹ * a.perm)).1 (Quotient.exact h))
  · intro y
    induction y using Quotient.inductionOn with | _ p
    exact ⟨Quotient.mk _ p, rfl⟩

/-- The number of circles `c(a, b)` is at most `|O|`. -/
theorem circles_le_card (a b : Arc P k O) :
    Arc₀.circles a b ≤ Fintype.card O := by
  classical
  rw [Arc₀.circles]
  exact Fintype.card_le_of_surjective _ Quotient.mk_surjective

/-- If `O` is nonempty, every pair `(a, b)` forms at least one circle. -/
theorem circles_pos [Nonempty O] (a b : Arc P k O) : 0 < Arc₀.circles a b := by
  classical
  rw [Arc₀.circles]
  have : Nonempty (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) :=
    ⟨Quotient.mk _ (Classical.arbitrary O)⟩
  exact Fintype.card_pos

/-- **Maximal circle characterization:** `c(a, b) = |O|` if and only if `a = b`. -/
theorem circles_eq_card_iff [Invertible (2 : R)] [CommRing k] [Algebra k R] (a b : Arc P k O) :
    Arc₀.circles a b = Fintype.card O ↔ a = b := by
  classical
  constructor
  · intro h
    rw [Arc₀.circles] at h
    have hinj : Function.Injective
        (Quotient.mk (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) :=
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, h.symm⟩).1
    have hfix : b.perm⁻¹ * a.perm = 1 := by
      ext p
      have hsc : (b.perm⁻¹ * a.perm).SameCycle p ((b.perm⁻¹ * a.perm) p) := ⟨1, by simp⟩
      exact (hinj (Quotient.sound hsc)).symm
    have hperm : a.perm = b.perm := (inv_mul_eq_one.1 hfix).symm
    cases a; cases b
    simpa using hperm
  · rintro rfl
    exact Arc₀.circles_self a

/-- Distinct objects in `Arc P k O` have strictly fewer than `|O|` circles. -/
theorem circles_lt_card_of_ne [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {a b : Arc P k O} (hab : a ≠ b) : Arc₀.circles a b < Fintype.card O :=
  lt_of_le_of_ne (circles_le_card a b) (mt (circles_eq_card_iff a b).1 hab)

/-- Lower and upper quantum-degree bounds for every dotted generator `b_S`. -/
theorem degree_bounds (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    (Fintype.card O : ℤ) - Arc₀.circles a b ≤ Arc₀.degree a b S ∧
      Arc₀.degree a b S ≤ (Fintype.card O : ℤ) + Arc₀.circles a b := by
  classical
  have hle : S.card ≤ Arc₀.circles a b := by
    rw [Arc₀.circles]
    exact Finset.card_le_univ S
  rw [Arc₀.degree]
  constructor <;> omega

/-- Every dotted generator `b_S` has non-negative quantum degree. -/
theorem degree_nonneg (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    0 ≤ Arc₀.degree a b S := by
  have h1 := (degree_bounds a b S).1
  have h2 := circles_le_card a b
  omega

/-- Quantum degree of a dotted generator has the same parity as `|O| - c(a, b)`. -/
theorem degree_sub_even (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Even (Arc₀.degree a b S - ((Fintype.card O : ℤ) - Arc₀.circles a b)) := by
  refine ⟨S.card, ?_⟩
  rw [Arc₀.degree]
  ring

open Classical in
/-- Complementing the set of dotted circles reflects quantum degree across `|O|`:
`deg(Sᶜ) = 2 |O| - deg(S)`. -/
theorem degree_compl (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Arc₀.degree a b Sᶜ = 2 * (Fintype.card O : ℤ) - Arc₀.degree a b S := by
  have hcard : Sᶜ.card + S.card = Arc₀.circles a b := by
    rw [Arc₀.circles, ← Finset.card_univ]
    exact Finset.card_compl_add_card S
  rw [Arc₀.degree, Arc₀.degree]
  omega

end CirclesBasic

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Exactness in the middle of `0 → Hom(a, b) --[T·]--> Hom(a, b) --[reduce]--> Hom₀(a, b) → 0`:
`ker(reduceHom) = range(teeMul)`. -/
theorem ker_reduceHom_eq_range_teeMul (a b : Arc P k O) :
    LinearMap.ker (Arc₀.reduceHom a b) = LinearMap.range (Arc₀.teeMul a b) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · exact Arc₀.exists_teeMul_of_reduceHom_eq_zero
  · rintro ⟨g, rfl⟩
    exact Arc₀.reduceHom_teeMul g

/-- Surjectivity of the `T = 0` reduction map as `range(reduceHom) = ⊤`. -/
theorem range_reduceHom_eq_top (a b : Arc P k O) :
    LinearMap.range (Arc₀.reduceHom a b) = ⊤ :=
  LinearMap.range_eq_top.2 Arc₀.map_surjective

/-- Canonical `k`-linear isomorphism `Hom(a, b) / T · Hom(a, b) ≃ₗ[k] Hom₀(a, b)`. -/
def quotientTeeMulEquivHom₀ (a b : Arc P k O) :
    ((a ⟶ b) ⧸ LinearMap.range (Arc₀.teeMul a b)) ≃ₗ[k]
      ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :=
  (Submodule.quotEquivOfEq _ _ (ker_reduceHom_eq_range_teeMul a b).symm).trans
    ((Arc₀.reduceHom a b).quotKerEquivOfSurjective Arc₀.map_surjective)

/-- Endomorphism composition in `Arc₀ P k O` is commutative. -/
theorem arc₀_end_comp_comm (a : Arc P k O)
    (f g : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) : f ≫ g = g ≫ f := by
  obtain ⟨f', rfl⟩ := Arc₀.map_surjective f
  obtain ⟨g', rfl⟩ := Arc₀.map_surjective g
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    arc_end_comp_comm a f' g']

/-- Iterated composition power of an endomorphism in `Arc₀ P k O`. -/
def endCompPow (a : Arc P k O)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) :
    ℕ → ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a)
  | 0 => 𝟙 ((Arc₀.reduce P k O).obj a)
  | n + 1 => endCompPow a f n ≫ f

section TranscendentalFibre

/-- Every Hom space of `Arc₀ P k O` is finitely generated over `k`. -/
theorem finite_hom₀ (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Module.Finite k ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :=
  Module.Finite.of_basis (Arc₀.dotted₀Basis hT a b)

/-- **Total rank of `Hom₀(a, b)`:** `dim_k Hom₀(a, b) = 2 ^ c(a, b)`. -/
theorem finrank_hom₀ [Nontrivial k] (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Module.finrank k ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) =
      2 ^ Arc₀.circles a b := by
  classical
  rw [Module.finrank_eq_card_basis (Arc₀.dotted₀Basis hT a b), Fintype.card_finset, Arc₀.circles]

/-- Explicit `k`-basis of the quantum-graded piece `Arc₀.homDeg hT a b q`. -/
def homDegBasis (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ) :
    Module.Basis
      {S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) //
        Arc₀.degree a b S = q}
      k (Arc₀.homDeg hT a b q) :=
  Module.Basis.span ((Arc₀.linearIndependent_dotted₀ hT a b).comp _ Subtype.val_injective)

theorem homDegBasis_apply (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ)
    (S : {S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) //
      Arc₀.degree a b S = q}) :
    (homDegBasis hT a b q S : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) =
      Arc₀.dotted₀ hT a b S.val :=
  congrArg Subtype.val (Module.Basis.span_apply _ S)

/-- `Arc₀.homDeg hT a b q` vanishes strictly below the minimal degree `|O| - c(a, b)`. -/
theorem homDeg_eq_bot_of_lt (hT : Transcendental k P.teeVal) (a b : Arc P k O) {q : ℤ}
    (hq : q < (Fintype.card O : ℤ) - Arc₀.circles a b) :
    Arc₀.homDeg hT a b q = ⊥ := by
  rw [Arc₀.homDeg, Submodule.span_eq_bot]
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  have := (degree_bounds a b S).1
  omega

/-- `Arc₀.homDeg hT a b q` vanishes strictly above the maximal degree `|O| + c(a, b)`. -/
theorem homDeg_eq_bot_of_gt (hT : Transcendental k P.teeVal) (a b : Arc P k O) {q : ℤ}
    (hq : (Fintype.card O : ℤ) + Arc₀.circles a b < q) :
    Arc₀.homDeg hT a b q = ⊥ := by
  rw [Arc₀.homDeg, Submodule.span_eq_bot]
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  have := (degree_bounds a b S).2
  omega

/-- `Arc₀.homDeg hT a b q` vanishes whenever `q - (|O| - c(a, b))` is odd. -/
theorem homDeg_eq_bot_of_not_even (hT : Transcendental k P.teeVal) (a b : Arc P k O) {q : ℤ}
    (hq : ¬ Even (q - ((Fintype.card O : ℤ) - Arc₀.circles a b))) :
    Arc₀.homDeg hT a b q = ⊥ := by
  rw [Arc₀.homDeg, Submodule.span_eq_bot]
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact absurd (hS ▸ degree_sub_even a b S) hq

/-- **Non-negativity of the quantum grading on `Arc₀`:** all negative-degree Hom spaces vanish. -/
theorem homDeg_eq_bot_of_neg (hT : Transcendental k P.teeVal) (a b : Arc P k O) {q : ℤ}
    (hq : q < 0) : Arc₀.homDeg hT a b q = ⊥ :=
  homDeg_eq_bot_of_lt hT a b (by have := circles_le_card a b; omega)

/-- **Strict off-diagonal positivity:** distinct objects have no nonzero degree-`0` morphisms. -/
theorem homDeg_zero_eq_bot_of_ne (hT : Transcendental k P.teeVal) {a b : Arc P k O}
    (hab : a ≠ b) : Arc₀.homDeg hT a b 0 = ⊥ :=
  homDeg_eq_bot_of_lt hT a b (by have := circles_lt_card_of_ne hab; omega)

/-- The undotted generator `dotted₀ hT a a ∅` is the identity morphism `𝟙 a` in `Arc₀`. -/
theorem dotted₀_self_empty (hT : Transcendental k P.teeVal) (a : Arc P k O) :
    Arc₀.dotted₀ hT a a ∅ = 𝟙 ((Arc₀.reduce P k O).obj a) := by
  change (Arc₀.reduce P k O).map (Arc₀.homBasis hT a a (0, ∅)) = _
  have h : Arc₀.homBasis hT a a (0, ∅) = 𝟙 a := by
    refine Subtype.ext ?_
    rw [P.homBasis_apply, pow_zero, one_mul, dotted_empty, Arc.id_val, inv_mul_cancel]
  rw [h, CategoryTheory.Functor.map_id]

/-- Minimal quantum degree `|O| - c(a, b)` is spanned by the single undotted generator
`dotted₀ ∅`. -/
theorem homDeg_min_eq_span_empty (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b) =
      Submodule.span k {Arc₀.dotted₀ hT a b ∅} := by
  rw [Arc₀.homDeg]
  congr 1
  ext f
  simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Arc₀.degree] at hS
    have hcard : S.card = 0 := by omega
    rw [Finset.card_eq_zero.1 hcard]
  · rintro rfl
    exact ⟨∅, by simp [Arc₀.degree], rfl⟩

open Classical in
/-- Maximal quantum degree `|O| + c(a, b)` is spanned by the fully-dotted generator
`dotted₀ Finset.univ`. -/
theorem homDeg_max_eq_span_univ (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Arc₀.homDeg hT a b ((Fintype.card O : ℤ) + Arc₀.circles a b) =
      Submodule.span k {Arc₀.dotted₀ hT a b Finset.univ} := by
  rw [Arc₀.homDeg]
  congr 1
  ext f
  simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Arc₀.degree] at hS
    have hcard : S.card = Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) := by
      rw [← Arc₀.circles]
      omega
    rw [Finset.eq_univ_of_card S hcard]
  · rintro rfl
    refine ⟨Finset.univ, ?_, rfl⟩
    rw [Arc₀.degree, Finset.card_univ, Arc₀.circles]
    omega

/-- On the diagonal, degree `0` endomorphisms are precisely the scalar multiples of `𝟙 a`. -/
theorem homDeg_self_zero_eq_span_id (hT : Transcendental k P.teeVal) (a : Arc P k O) :
    Arc₀.homDeg hT a a 0 = Submodule.span k {𝟙 ((Arc₀.reduce P k O).obj a)} := by
  have h := homDeg_min_eq_span_empty hT a a
  rw [Arc₀.circles_self, sub_self, dotted₀_self_empty] at h
  exact h

/-- Exact `finrank` of `homDeg` at each even step `|O| - c(a, b) + 2 j` for `0 ≤ j ≤ c(a, b)`. -/
theorem finrank_homDeg_step [Nontrivial k] (hT : Transcendental k P.teeVal) (a b : Arc P k O)
    {j : ℕ} (hj : j ≤ Arc₀.circles a b) :
    Module.finrank k (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) =
      (Arc₀.circles a b).choose j := by
  rw [Arc₀.finrank_homDeg, Finset.sum_eq_single j]
  · intro i hi hij
    have hi' := (Finset.mem_filter.1 hi).2
    omega
  · intro h
    exfalso
    exact h (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)

/-- Minimal quantum-degree piece `|O| - c(a, b)` is 1-dimensional. -/
theorem finrank_homDeg_min [Nontrivial k] (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Module.finrank k (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b)) = 1 := by
  have h := finrank_homDeg_step hT a b (j := 0) (Nat.zero_le _)
  have h0 : ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * ((0 : ℕ) : ℤ)) =
      (Fintype.card O : ℤ) - Arc₀.circles a b := by simp
  rw [h0, Nat.choose_zero_right] at h
  exact h

/-- Maximal quantum-degree piece `|O| + c(a, b)` is 1-dimensional. -/
theorem finrank_homDeg_max [Nontrivial k] (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Module.finrank k (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) + Arc₀.circles a b)) = 1 := by
  have h := finrank_homDeg_step hT a b (j := Arc₀.circles a b) le_rfl
  have hdeg : ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * (Arc₀.circles a b : ℤ)) =
      (Fintype.card O : ℤ) + Arc₀.circles a b := by ring
  rw [hdeg, Nat.choose_self] at h
  exact h

/-- Diagonal degree-`0` endomorphisms are 1-dimensional. -/
theorem finrank_homDeg_self_zero [Nontrivial k] (hT : Transcendental k P.teeVal) (a : Arc P k O) :
    Module.finrank k (Arc₀.homDeg hT a a 0) = 1 := by
  have h := finrank_homDeg_min hT a a
  rw [Arc₀.circles_self, sub_self] at h
  exact h

open Classical in
/-- **Complement Poincaré duality linear equivalence:** sending `dotted₀ S ↦ dotted₀ Sᶜ` gives a
`k`-linear isomorphism `homDeg q ≃ₗ[k] homDeg (2 |O| - q)`. -/
def homDegComplementEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ) :
    Arc₀.homDeg hT a b q ≃ₗ[k] Arc₀.homDeg hT a b (2 * (Fintype.card O : ℤ) - q) :=
  (homDegBasis hT a b q).equiv (homDegBasis hT a b (2 * (Fintype.card O : ℤ) - q))
    { toFun := fun S => ⟨S.valᶜ, by rw [degree_compl, S.property]⟩
      invFun := fun S => ⟨S.valᶜ, by rw [degree_compl, S.property]; ring⟩
      left_inv := fun S => Subtype.ext (compl_compl S.val)
      right_inv := fun S => Subtype.ext (compl_compl S.val) }

/-- **Poincaré duality of graded ranks:** `dim homDeg (2 |O| - q) = dim homDeg q`. -/
theorem finrank_homDeg_poincare (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ) :
    Module.finrank k (Arc₀.homDeg hT a b (2 * (Fintype.card O : ℤ) - q)) =
      Module.finrank k (Arc₀.homDeg hT a b q) :=
  (homDegComplementEquiv hT a b q).finrank_eq.symm

/-- **Sum of graded ranks equals total rank `2 ^ c(a, b)`.** -/
theorem sum_finrank_homDeg [Nontrivial k] (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    ∑ j ∈ Finset.range (Arc₀.circles a b + 1),
      Module.finrank k (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) =
      2 ^ Arc₀.circles a b := by
  have hsum :
      ∑ j ∈ Finset.range (Arc₀.circles a b + 1),
        Module.finrank k (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) =
        ∑ j ∈ Finset.range (Arc₀.circles a b + 1), (Arc₀.circles a b).choose j :=
    Finset.sum_congr rfl fun j hj =>
      finrank_homDeg_step hT a b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [hsum, Nat.sum_range_choose]

open Classical in
/-- **Exterior-type diagonal multiplication law at `T = 0`:**
`dotted₀ S ≫ dotted₀ S' = dotted₀ (S ∪ S')` if `S` and `S'` are disjoint, and `0` otherwise. -/
theorem dotted₀_self_comp (hT : Transcendental k P.teeVal) (a : Arc P k O)
    (S S' : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    Arc₀.dotted₀ hT a a S ≫ Arc₀.dotted₀ hT a a S' =
      if Disjoint S S' then Arc₀.dotted₀ hT a a (S ∪ S') else 0 := by
  have h0S : Arc₀.homBasis hT a a (0, S) = arcDotted a a S := by
    refine Subtype.ext ?_
    rw [P.homBasis_apply, pow_zero, one_mul, arcDotted_val]
  have h0S' : Arc₀.homBasis hT a a (0, S') = arcDotted a a S' := by
    refine Subtype.ext ?_
    rw [P.homBasis_apply, pow_zero, one_mul, arcDotted_val]
  change (Arc₀.reduce P k O).map (Arc₀.homBasis hT a a (0, S)) ≫
      (Arc₀.reduce P k O).map (Arc₀.homBasis hT a a (0, S')) = _
  rw [← CategoryTheory.Functor.map_comp, h0S, h0S']
  split_ifs with hdisj
  · have hinter : (S ∩ S').card = 0 :=
      Finset.card_eq_zero.2 (Finset.disjoint_iff_inter_eq_empty.1 hdisj)
    have hsymm : symmDiff S S' = S ∪ S' := by
      rw [Finset.symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
        Finset.sdiff_eq_self_of_disjoint hdisj.symm]
    have hcomp : arcDotted a a S ≫ arcDotted a a S' = Arc₀.homBasis hT a a (0, S ∪ S') := by
      refine Subtype.ext ?_
      rw [arcDotted_self_comp_val, hinter, hsymm, P.homBasis_apply]
    rw [hcomp]
    rfl
  · have hpos : 0 < (S ∩ S').card := by
      rw [Finset.card_pos]
      exact Finset.not_disjoint_iff_nonempty_inter.1 hdisj
    obtain ⟨m, hm⟩ : ∃ m, (S ∩ S').card = m + 1 := ⟨(S ∩ S').card - 1, by omega⟩
    have hcomp : arcDotted a a S ≫ arcDotted a a S' =
        Arc₀.teeMul a a (Arc₀.homBasis hT a a (m, symmDiff S S')) := by
      refine Subtype.ext ?_
      rw [arcDotted_self_comp_val, hm, Arc₀.teeMul_val, P.homBasis_apply, pow_succ]
      ring
    rw [hcomp]
    exact Arc₀.reduceHom_teeMul _

/-- Every nonempty dotted endomorphism at `T = 0` is square-zero. -/
theorem dotted₀_self_comp_self_eq_zero (hT : Transcendental k P.teeVal) (a : Arc P k O)
    {S : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))}
    (hS : S.Nonempty) :
    Arc₀.dotted₀ hT a a S ≫ Arc₀.dotted₀ hT a a S = 0 := by
  classical
  rw [dotted₀_self_comp]
  simp [hS.ne_empty]

/-- Composition of two homogeneous morphisms of combined degree `> |O| + c(a, c)` vanishes. -/
theorem comp_eq_zero_of_add_gt (hT : Transcendental k P.teeVal) {a b c : Arc P k O} {q₁ q₂ : ℤ}
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    {g : (Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c}
    (hf : f ∈ Arc₀.homDeg hT a b q₁) (hg : g ∈ Arc₀.homDeg hT b c q₂)
    (hgt : (Fintype.card O : ℤ) + Arc₀.circles a c < q₁ + q₂) : f ≫ g = 0 := by
  have hmem := Arc₀.comp_mem_homDeg hT a b c hf hg
  rw [homDeg_eq_bot_of_gt hT a c hgt] at hmem
  exact (Submodule.mem_bot k).1 hmem

/-- Iterated power `endCompPow a f n` of a degree-`q` endomorphism lies in `homDeg (n * q)`. -/
theorem endCompPow_mem_homDeg (hT : Transcendental k P.teeVal) (a : Arc P k O) {q : ℤ}
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a}
    (hf : f ∈ Arc₀.homDeg hT a a q) (n : ℕ) :
    endCompPow a f n ∈ Arc₀.homDeg hT a a ((n : ℤ) * q) := by
  induction n with
  | zero =>
    simpa [endCompPow] using Arc₀.id_mem_homDeg hT a
  | succ n ih =>
    have hcomp := Arc₀.comp_mem_homDeg hT a a a ih hf
    have hdeg : ((n : ℤ) * q + q) = (((n + 1 : ℕ) : ℤ) * q) := by push_cast; ring
    rwa [hdeg] at hcomp

/-- **Universal nilpotence of positive-degree endomorphisms at `T = 0`:**
every homogeneous endomorphism `f ∈ homDeg a a q` with `q > 0` satisfies
`f^(2 |O| + 1) = 0`. -/
theorem endCompPow_eq_zero_of_pos_deg (hT : Transcendental k P.teeVal) (a : Arc P k O) {q : ℤ}
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a}
    (hf : f ∈ Arc₀.homDeg hT a a q) (hq : 0 < q) :
    endCompPow a f (2 * Fintype.card O + 1) = 0 := by
  have hmem := endCompPow_mem_homDeg hT a hf (2 * Fintype.card O + 1)
  have hgt : (Fintype.card O : ℤ) + Arc₀.circles a a < ((2 * Fintype.card O + 1 : ℕ) : ℤ) * q := by
    rw [Arc₀.circles_self]
    have h1 : (1 : ℤ) ≤ q := hq
    have h2 : (2 * (Fintype.card O : ℤ) + 1) * 1 ≤ (2 * (Fintype.card O : ℤ) + 1) * q :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    push_cast
    linarith
  rw [homDeg_eq_bot_of_gt hT a a hgt] at hmem
  exact (Submodule.mem_bot k).1 hmem

end TranscendentalFibre

/-- **Package 2: `T = 0` Reduction, Internal Quantum Grading & Exact `finrank` Formula.**
Unifies `Fibre`, `GradedFibre`, and `Rank` into a complete graded `k`-linear category package for
`Arc₀ P k O` (paper F, Lemma 2.2, l.1196-1232). -/
structure Gl2ZeroFibreGradedRankPackage {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R] (O : Type*) [Fintype O] where
  /-- Transcendence of `T` over `k`. -/
  tee_transcendental : Transcendental k P.teeVal
  /-- Exact kernel identification `ker(reduceHom) = range(teeMul)`. -/
  ker_reduce_eq_range_tee : ∀ a b : Arc P k O,
    LinearMap.ker (Arc₀.reduceHom a b) = LinearMap.range (Arc₀.teeMul a b)
  /-- Surjectivity of `reduceHom`. -/
  range_reduce_eq_top : ∀ a b : Arc P k O, LinearMap.range (Arc₀.reduceHom a b) = ⊤
  /-- Quotient isomorphism `Hom(a, b) / T · Hom(a, b) ≃ₗ[k] Hom₀(a, b)`. -/
  quotientEquiv : ∀ a b : Arc P k O,
    ((a ⟶ b) ⧸ LinearMap.range (Arc₀.teeMul a b)) ≃ₗ[k]
      ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)
  /-- Dotted `k`-basis of `Hom₀(a, b)`. -/
  basis₀ : ∀ a b : Arc P k O,
    Module.Basis (Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) k
      ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)
  /-- Internal direct sum decomposition `Hom₀(a, b) = ⨁_q homDeg q`. -/
  internal_grading : ∀ a b : Arc P k O,
    DirectSum.IsInternal (Arc₀.homDeg tee_transcendental a b)
  /-- Composition is additive in quantum degree. -/
  comp_graded : ∀ (a b c : Arc P k O) {q₁ q₂ : ℤ}
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    {g : (Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c},
    f ∈ Arc₀.homDeg tee_transcendental a b q₁ →
    g ∈ Arc₀.homDeg tee_transcendental b c q₂ →
    f ≫ g ∈ Arc₀.homDeg tee_transcendental a c (q₁ + q₂)
  /-- Identities lie in quantum degree `0`. -/
  id_degree_zero : ∀ a : Arc P k O,
    𝟙 ((Arc₀.reduce P k O).obj a) ∈ Arc₀.homDeg tee_transcendental a a 0
  /-- Negative quantum degrees vanish on every Hom space. -/
  neg_eq_bot : ∀ (a b : Arc P k O) {q : ℤ}, q < 0 → Arc₀.homDeg tee_transcendental a b q = ⊥
  /-- Distinct objects have zero degree-`0` morphisms. -/
  off_diag_zero_eq_bot : ∀ {a b : Arc P k O}, a ≠ b → Arc₀.homDeg tee_transcendental a b 0 = ⊥
  /-- Diagonal degree-`0` endomorphisms are spanned by `𝟙 a`. -/
  diag_zero_eq_span_id : ∀ a : Arc P k O,
    Arc₀.homDeg tee_transcendental a a 0 = Submodule.span k {𝟙 ((Arc₀.reduce P k O).obj a)}
  /-- Complement Poincaré duality `homDeg q ≃ₗ[k] homDeg (2 |O| - q)`. -/
  poincareEquiv : ∀ (a b : Arc P k O) (q : ℤ),
    Arc₀.homDeg tee_transcendental a b q ≃ₗ[k]
      Arc₀.homDeg tee_transcendental a b (2 * (Fintype.card O : ℤ) - q)
  /-- Exact graded `finrank` formula (requires `[Nontrivial k]`). -/
  graded_finrank : ∀ [Nontrivial k] (a b : Arc P k O) (q : ℤ),
    Module.finrank k (Arc₀.homDeg tee_transcendental a b q) =
      ∑ j ∈ (Finset.range (Arc₀.circles a b + 1)).filter
        (fun j : ℕ => q = (Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j),
        (Arc₀.circles a b).choose j
  /-- Total `finrank` equals `2 ^ c(a, b)`. -/
  total_finrank : ∀ [Nontrivial k] (a b : Arc P k O),
    Module.finrank k ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) =
      2 ^ Arc₀.circles a b
  /-- Commutativity of diagonal endomorphisms at `T = 0`. -/
  end_comm : ∀ (a : Arc P k O)
    (f g : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a), f ≫ g = g ≫ f
  /-- Square-zero nilpotence of every nonempty dotted endomorphism at `T = 0`. -/
  dotted_nilpotent : ∀ (a : Arc P k O)
    {S : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))},
    S.Nonempty → Arc₀.dotted₀ tee_transcendental a a S ≫ Arc₀.dotted₀ tee_transcendental a a S = 0
  /-- Universal nilpotence of every positive-degree homogeneous endomorphism. -/
  pos_deg_nilpotent : ∀ (a : Arc P k O) {q : ℤ}
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a},
    f ∈ Arc₀.homDeg tee_transcendental a a q → 0 < q →
    endCompPow a f (2 * Fintype.card O + 1) = 0

/-- Canonical construction of `Gl2ZeroFibreGradedRankPackage` from any pigments with
transcendental `T`. -/
def Gl2ZeroFibreGradedRankPackage.mkOfTranscendental {R : Type*}
    [CommRing R] [Invertible (2 : R)] (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [Fintype O] (hT : Transcendental k P.teeVal) :
    Gl2ZeroFibreGradedRankPackage P k O where
  tee_transcendental := hT
  ker_reduce_eq_range_tee := ker_reduceHom_eq_range_teeMul
  range_reduce_eq_top := range_reduceHom_eq_top
  quotientEquiv := quotientTeeMulEquivHom₀
  basis₀ := Arc₀.dotted₀Basis hT
  internal_grading := Arc₀.isInternal_homDeg hT
  comp_graded := fun a b c {_ _ _ _} hf hg => Arc₀.comp_mem_homDeg hT a b c hf hg
  id_degree_zero := Arc₀.id_mem_homDeg hT
  neg_eq_bot := fun a b {_} hq => homDeg_eq_bot_of_neg hT a b hq
  off_diag_zero_eq_bot := fun hab => homDeg_zero_eq_bot_of_ne hT hab
  diag_zero_eq_span_id := homDeg_self_zero_eq_span_id hT
  poincareEquiv := homDegComplementEquiv hT
  graded_finrank := fun a b q => Arc₀.finrank_homDeg hT a b q
  total_finrank := fun a b => finrank_hom₀ hT a b
  end_comm := arc₀_end_comp_comm
  dotted_nilpotent := fun a {_} hS => dotted₀_self_comp_self_eq_zero hT a hS
  pos_deg_nilpotent := fun a {_ _} hf hq => endCompPow_eq_zero_of_pos_deg hT a hf hq

end ZeroFibreGradedRank

/-! ## Section 3: Disk DG-Category Realization & Noncrossing Matching Embedding -/

section DiskDGCatMatching

section MatchingCombinatorics

variable {m : ℕ}

/-- Two noncrossing matchings with identical action on the even points are equal. -/
theorem matching_eq_of_eq_on_evens {a b : Matching m}
    (h : ∀ x : Matching.Evens m, a.σ x.val = b.σ x.val) : a = b := by
  have hσ : a.σ = b.σ := by
    ext i
    by_cases hi : Even i.val
    · exact congrArg Fin.val (h ⟨i, hi⟩)
    · have ha_even : Even (a.σ i).val := (a.even_apply_iff i).2 hi
      have hba : b.σ (a.σ i) = i := by
        rw [← h ⟨a.σ i, ha_even⟩, a.σ_σ]
      have hinv := congrArg b.σ hba
      rw [b.σ_σ] at hinv
      exact congrArg Fin.val hinv
  cases a; cases b
  simpa using hσ

/-- The embedding `Matching.toArc` of noncrossing matchings into `Arc P k (Evens m)` is
injective for every choice of reference matching `r`. -/
theorem matching_toArc_injective {R : Type*} [CommRing R]
    (P : Pigments R) (k : Type*) (r : Matching m) :
    Function.Injective (Matching.toArc P k r) := by
  intro a b hab
  refine matching_eq_of_eq_on_evens fun x => ?_
  have hperm : Matching.evenPerm a r = Matching.evenPerm b r := congrArg Arc.perm hab
  have hx : (Matching.evenPerm a r x).val = (Matching.evenPerm b r x).val :=
    congrArg Subtype.val (Equiv.congr_fun hperm x)
  change r.σ (a.σ x.val) = r.σ (b.σ x.val) at hx
  exact r.σ.injective hx

/-- `evenPerm b a` is the inverse of `evenPerm a b`. -/
theorem matching_evenPerm_inv (a b : Matching m) :
    (Matching.evenPerm a b)⁻¹ = Matching.evenPerm b a := by
  refine inv_eq_of_mul_eq_one_left ?_
  refine Equiv.ext fun x => Subtype.ext ?_
  change a.σ (b.σ (b.σ (a.σ x.val))) = x.val
  rw [b.σ_σ, a.σ_σ]

/-- Symmetry of noncrossing matching circle counts: `a.circleCount b = b.circleCount a`. -/
theorem matching_circleCount_symm (a b : Matching m) :
    a.circleCount b = b.circleCount a := by
  have hcard := (Matching.card_cycles_evenPerm a b).symm
  have hcard' := (Matching.card_cycles_evenPerm b a).symm
  rw [hcard, hcard', ← matching_evenPerm_inv a b]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x : Matching.Evens m =>
      Quotient.mk (Perm.SameCycle.setoid (Matching.evenPerm a b)⁻¹) x)
      fun x y h => Quotient.sound (show (Matching.evenPerm a b)⁻¹.SameCycle x y by
        rwa [Perm.sameCycle_inv]))
    ⟨?_, ?_⟩)
  · intro x y
    induction x using Quotient.inductionOn with | _ p
    induction y using Quotient.inductionOn with | _ q
    intro h
    exact Quotient.sound ((Perm.sameCycle_inv (f := Matching.evenPerm a b)).1 (Quotient.exact h))
  · intro y
    induction y using Quotient.inductionOn with | _ p
    exact ⟨Quotient.mk _ p, rfl⟩

/-- The circle count of any two noncrossing matchings on `2m` points is at most `m`. -/
theorem matching_circleCount_le (a b : Matching m) : a.circleCount b ≤ m := by
  classical
  have hcard : Fintype.card (Matching.Evens m) = m := Matching.card_evens a
  have hle : Fintype.card (Quotient (Perm.SameCycle.setoid (Matching.evenPerm a b))) ≤
      Fintype.card (Matching.Evens m) :=
    Fintype.card_le_of_surjective _ Quotient.mk_surjective
  rw [← Matching.card_cycles_evenPerm a b, Nat.card_eq_fintype_card]
  omega

/-- For `m > 0`, any two noncrossing matchings on `2m` points form at least one circle. -/
theorem matching_circleCount_pos (hm : 0 < m) (a b : Matching m) : 0 < a.circleCount b := by
  classical
  have hne : Nonempty (Matching.Evens m) := ⟨⟨⟨0, by omega⟩, ⟨0, rfl⟩⟩⟩
  rw [← Matching.card_cycles_evenPerm a b, Nat.card_eq_fintype_card]
  have : Nonempty (Quotient (Perm.SameCycle.setoid (Matching.evenPerm a b))) :=
    ⟨Quotient.mk _ (Classical.choice hne)⟩
  exact Fintype.card_pos

/-- **Maximal circle characterization for noncrossing matchings:**
`a.circleCount b = m ↔ a = b`. -/
theorem matching_circleCount_eq_iff (a b : Matching m) : a.circleCount b = m ↔ a = b := by
  classical
  constructor
  · intro h
    have hcard : Fintype.card (Matching.Evens m) = m := Matching.card_evens a
    have hcard_eq :
        Fintype.card (Quotient (Perm.SameCycle.setoid (Matching.evenPerm a b))) =
          Fintype.card (Matching.Evens m) := by
      rw [← Matching.card_cycles_evenPerm a b, Nat.card_eq_fintype_card] at h
      omega
    have hinj : Function.Injective
        (Quotient.mk (Perm.SameCycle.setoid (Matching.evenPerm a b))) :=
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, hcard_eq.symm⟩).1
    have hfix : Matching.evenPerm a b = 1 := by
      ext x
      have hsc : (Matching.evenPerm a b).SameCycle x (Matching.evenPerm a b x) := ⟨1, by simp⟩
      exact congrArg (fun y : Matching.Evens m => y.val.val) (hinj (Quotient.sound hsc)).symm
    refine matching_eq_of_eq_on_evens fun x => ?_
    have hx : b.σ (a.σ x.val) = x.val := congrArg Subtype.val (Equiv.congr_fun hfix x)
    have hinv := congrArg b.σ hx
    rw [b.σ_σ] at hinv
    exact hinv
  · rintro rfl
    exact a.circleCount_self

/-- Distinct noncrossing matchings on `2m` points form strictly fewer than `m` circles. -/
theorem matching_circleCount_lt_of_ne {a b : Matching m} (hab : a ≠ b) :
    a.circleCount b < m :=
  lt_of_le_of_ne (matching_circleCount_le a b) (mt (matching_circleCount_eq_iff a b).1 hab)

/-- **Exact composition-weight equation for triples of noncrossing matchings:**
`2 · compWeight (evenPerm a b) (evenPerm b c) + c(a, b) + c(b, c) = m + c(a, c)`. -/
theorem matching_two_mul_compWeight (a b c : Matching m) :
    2 * compWeight (Matching.evenPerm a b) (Matching.evenPerm b c) +
        a.circleCount b + b.circleCount c =
      m + a.circleCount c := by
  classical
  have hW := two_mul_compWeight (Matching.evenPerm a b) (Matching.evenPerm b c)
  rw [Matching.evenPerm_mul a b c, Matching.card_evens a] at hW
  simp only [← Nat.card_eq_fintype_card, Matching.card_cycles_evenPerm] at hW
  exact hW

/-- **Triangle inequality for noncrossing matching circle counts:**
`c(a, b) + c(b, c) ≤ m + c(a, c)`. -/
theorem matching_circleCount_triangle (a b c : Matching m) :
    a.circleCount b + b.circleCount c ≤ m + a.circleCount c := by
  have hW := matching_two_mul_compWeight a b c
  omega

/-- **Parity law for triples of noncrossing matchings:**
`(m + c(a, c)) - (c(a, b) + c(b, c))` is always even. -/
theorem matching_circleCount_parity (a b c : Matching m) :
    Even (m + a.circleCount c - (a.circleCount b + b.circleCount c)) := by
  refine ⟨compWeight (Matching.evenPerm a b) (Matching.evenPerm b c), ?_⟩
  have hW := matching_two_mul_compWeight a b c
  omega

/-- `arcRank m c q` vanishes below `m - c`. -/
theorem arcRank_eq_zero_of_lt (m c : ℕ) {q : ℤ} (hq : q < (m : ℤ) - c) :
    arcRank m c q = 0 := by
  rw [arcRank]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := (Finset.mem_filter.1 hj).2
  omega

/-- `arcRank m c q` vanishes above `m + c`. -/
theorem arcRank_eq_zero_of_gt (m c : ℕ) {q : ℤ} (hq : (m : ℤ) + c < q) :
    arcRank m c q = 0 := by
  rw [arcRank]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
  have h2 := (Finset.mem_filter.1 hj).2
  omega

/-- `arcRank m c q` vanishes when `q - (m - c)` is odd. -/
theorem arcRank_eq_zero_of_not_even (m c : ℕ) {q : ℤ} (hq : ¬ Even (q - ((m : ℤ) - c))) :
    arcRank m c q = 0 := by
  rw [arcRank]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h2 := (Finset.mem_filter.1 hj).2
  exfalso
  exact hq ⟨j, by omega⟩

/-- Exact binomial value of `arcRank` at each even step `m - c + 2 j` for `j ≤ c`. -/
theorem arcRank_step (m c : ℕ) {j : ℕ} (hj : j ≤ c) :
    arcRank m c ((m : ℤ) - c + 2 * j) = c.choose j := by
  rw [arcRank, Finset.sum_eq_single j]
  · intro i hi hij
    have hi' := (Finset.mem_filter.1 hi).2
    omega
  · intro h
    exfalso
    exact h (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)

/-- Extremal values: `arcRank m c (m - c) = 1` and `arcRank m c (m + c) = 1`. -/
theorem arcRank_min (m c : ℕ) : arcRank m c ((m : ℤ) - c) = 1 := by
  have h := arcRank_step m c (j := 0) (Nat.zero_le c)
  simpa using h

theorem arcRank_max (m c : ℕ) : arcRank m c ((m : ℤ) + c) = 1 := by
  have h := arcRank_step m c (j := c) le_rfl
  have hdeg : ((m : ℤ) - c + 2 * (c : ℤ)) = (m : ℤ) + c := by ring
  rw [hdeg, Nat.choose_self] at h
  exact h

/-- **Poincaré duality of `arcRank`:** `arcRank m c (2 m - q) = arcRank m c q`. -/
theorem arcRank_poincare (m c : ℕ) (q : ℤ) :
    arcRank m c (2 * (m : ℤ) - q) = arcRank m c q := by
  rw [arcRank, arcRank]
  refine Finset.sum_bij (fun j _ => c - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨c - j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact (Nat.choose_symm (Nat.lt_succ_iff.1 hj.1)).symm

/-- **Total binomial sum of `arcRank`:** `∑_{j=0}^c arcRank m c (m - c + 2j) = 2 ^ c`. -/
theorem arcRank_sum (m c : ℕ) :
    ∑ j ∈ Finset.range (c + 1), arcRank m c ((m : ℤ) - c + 2 * j) = 2 ^ c := by
  have hsum :
      ∑ j ∈ Finset.range (c + 1), arcRank m c ((m : ℤ) - c + 2 * j) =
        ∑ j ∈ Finset.range (c + 1), c.choose j :=
    Finset.sum_congr rfl fun j hj => arcRank_step m c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rw [hsum, Nat.sum_range_choose]

/-- For `c < m`, `arcRank m c 0 = 0`. -/
theorem arcRank_zero_of_lt {m c : ℕ} (hcm : c < m) : arcRank m c 0 = 0 :=
  arcRank_eq_zero_of_lt m c (by omega)

/-- For `c = m`, `arcRank m m 0 = 1`. -/
theorem arcRank_self_zero (m : ℕ) : arcRank m m 0 = 1 := by
  have h := arcRank_min m m
  simpa using h

/-- Changing the reference matching `r₁` to `r₂` leaves the underlying Hom submodule
`P.homSub k ((toArc r b).perm⁻¹ * (toArc r a).perm)` literally equal. -/
theorem toArc_homSub_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (r₁ r₂ a b : Matching m) :
    P.homSub k ((Matching.toArc P k r₁ b).perm⁻¹ * (Matching.toArc P k r₁ a).perm) =
      P.homSub k ((Matching.toArc P k r₂ b).perm⁻¹ * (Matching.toArc P k r₂ a).perm) := by
  rw [Matching.toArc_perm, Matching.toArc_perm]

end MatchingCombinatorics

section DiskFormalRealization

variable {O : Type} [Fintype O] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Every morphism complex of `Arc₀.dgCat` has zero differential. -/
theorem homComplex_d_eq_zero (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    (Arc₀.homComplex hT a b).d = 0 := rfl

/-- The bigraded cohomology of `Arc₀.homComplex` in bidegree `(0, q)` has the same `finrank` as
`Arc₀.homDeg hT a b q`. -/
theorem homComplex_Hdeg_zero_finrank (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ) :
    Module.finrank k ((Arc₀.homComplex hT a b).Hdeg 0 q) =
      Module.finrank k (Arc₀.homDeg hT a b q) :=
  (Arc₀.homDegEquivHdeg hT a b q).finrank_eq.symm

/-- Bigraded cohomology of `Arc₀.homComplex` satisfies Poincaré duality across `q ↦ 2 |O| - q`. -/
theorem homComplex_Hdeg_zero_poincare (hT : Transcendental k P.teeVal) (a b : Arc P k O) (q : ℤ) :
    Module.finrank k ((Arc₀.homComplex hT a b).Hdeg 0 (2 * (Fintype.card O : ℤ) - q)) =
      Module.finrank k ((Arc₀.homComplex hT a b).Hdeg 0 q) := by
  rw [homComplex_Hdeg_zero_finrank, homComplex_Hdeg_zero_finrank, finrank_homDeg_poincare]

/-- Bigraded cohomology of `Arc₀.homComplex` vanishes in all negative quantum degrees. -/
theorem homComplex_Hdeg_zero_eq_bot_of_neg (hT : Transcendental k P.teeVal) (a b : Arc P k O)
    {q : ℤ} (hq : q < 0) : (Arc₀.homComplex hT a b).Hdeg 0 q = ⊥ := by
  rw [GComplex.Hdeg_eq_map_clsMap _ rfl]
  have hdeg : (Arc₀.homComplex hT a b).deg 0 q = ⊥ := by
    change (if (0 : ℤ) = 0 then Arc₀.homDeg hT a b q else ⊥) = ⊥
    simp [homDeg_eq_bot_of_neg hT a b hq]
  rw [hdeg]
  exact Submodule.map_bot _

/-- Bigraded cohomology of `Arc₀.homComplex` vanishes in bidegree `(0, 0)` for distinct objects. -/
theorem homComplex_Hdeg_zero_eq_bot_of_ne (hT : Transcendental k P.teeVal) {a b : Arc P k O}
    (hab : a ≠ b) : (Arc₀.homComplex hT a b).Hdeg 0 0 = ⊥ := by
  rw [GComplex.Hdeg_eq_map_clsMap _ rfl]
  have hdeg : (Arc₀.homComplex hT a b).deg 0 0 = ⊥ := by
    change (if (0 : ℤ) = 0 then Arc₀.homDeg hT a b 0 else ⊥) = ⊥
    simp [homDeg_zero_eq_bot_of_ne hT hab]
  rw [hdeg]
  exact Submodule.map_bot _

/-- Bigraded endomorphism cohomology of `Arc₀.homComplex` in bidegree `(0, 0)` is 1-dimensional. -/
theorem homComplex_Hdeg_zero_self_finrank [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a : Arc P k O) : Module.finrank k ((Arc₀.homComplex hT a a).Hdeg 0 0) = 1 := by
  rw [homComplex_Hdeg_zero_finrank, finrank_homDeg_self_zero]

/-- Sum of cohomology `finrank`s of `Arc₀.homComplex` across quantum degrees equals
`2 ^ c(a, b)`. -/
theorem homComplex_Hdeg_zero_sum_finrank [Nontrivial k] (hT : Transcendental k P.teeVal)
    (a b : Arc P k O) :
    ∑ j ∈ Finset.range (Arc₀.circles a b + 1),
      Module.finrank k
        ((Arc₀.homComplex hT a b).Hdeg 0 ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) =
      2 ^ Arc₀.circles a b := by
  have hsum :
      ∑ j ∈ Finset.range (Arc₀.circles a b + 1),
        Module.finrank k
          ((Arc₀.homComplex hT a b).Hdeg 0 ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) =
        ∑ j ∈ Finset.range (Arc₀.circles a b + 1),
          Module.finrank k
            (Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * j)) :=
    Finset.sum_congr rfl fun j _ => homComplex_Hdeg_zero_finrank hT a b _
  rw [hsum, sum_finrank_homDeg]

end DiskFormalRealization

/-- **Package 3: Formal Disk DG-Category Realization & Noncrossing Matching Embedding.**
Unifies `Disk` (`Arc₀.dgCat`, `exists_gl2DiskTheory`) and `Matching` (`toArc`, `circles_toArc`,
`finrank_homDeg_toArc`) into a complete `Gl2DiskTheory k` package for any characteristic-zero
field `k` (paper F, Lemma 2.2, l.1181-1247). -/
structure Gl2DiskDGCatMatchingPackage (k : Type) [Field k] where
  /-- The underlying `Gl2DiskTheory k` (node C1). -/
  theory : Gl2DiskTheory k
  /-- Formality: every nonzero homological degree vanishes on matching webs. -/
  formal_vanishing : ∀ (m : ℕ) (a b : Matching m) (h q : ℤ), h ≠ 0 →
    ((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg h q = ⊥
  /-- Exact `arcRank` formula in homological degree `0`. -/
  exact_rank : ∀ (m : ℕ) (a b : Matching m) (q : ℤ),
    Module.finrank k ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 q) =
      arcRank m (a.circleCount b) q
  /-- Negative quantum-degree cohomology vanishes for all pairs of matching webs. -/
  neg_vanishing : ∀ (m : ℕ) (a b : Matching m) (q : ℤ), q < 0 →
    ((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 q = ⊥
  /-- Distinct matching webs have zero cohomology in bidegree `(0, 0)`. -/
  off_diag_zero_vanishing : ∀ (m : ℕ) {a b : Matching m}, a ≠ b →
    ((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 0 = ⊥
  /-- Diagonal matching-web endomorphisms have 1-dimensional bidegree `(0, 0)`. -/
  diag_zero_rank : ∀ (m : ℕ) (a : Matching m),
    Module.finrank k ↥(((theory.disk m).Hom (theory.web a) (theory.web a)).Hdeg 0 0) = 1
  /-- Poincaré duality of bigraded cohomology dimensions across `q ↦ 2 m - q`. -/
  poincare_rank : ∀ (m : ℕ) (a b : Matching m) (q : ℤ),
    Module.finrank k
        ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 (2 * (m : ℤ) - q)) =
      Module.finrank k ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0 q)
  /-- Sum of cohomology dimensions equals `2 ^ c(a, b)`. -/
  total_rank : ∀ (m : ℕ) (a b : Matching m),
    ∑ j ∈ Finset.range (a.circleCount b + 1),
      Module.finrank k
        ↥(((theory.disk m).Hom (theory.web a) (theory.web b)).Hdeg 0
          ((m : ℤ) - a.circleCount b + 2 * j)) =
      2 ^ a.circleCount b
  /-- Split-generation of `disk m` by the matching webs. -/
  generates : ∀ m : ℕ, (theory.disk m).Generates (Set.range (theory.web (m := m)))

/-- Any `Gl2DiskTheory k` automatically upgrades to a full `Gl2DiskDGCatMatchingPackage k`. -/
def Gl2DiskDGCatMatchingPackage.ofTheory {k : Type} [Field k] (T : Gl2DiskTheory k) :
    Gl2DiskDGCatMatchingPackage k where
  theory := T
  formal_vanishing := T.hom_h
  exact_rank := T.hom_rank
  neg_vanishing := fun m a b q hq => by
    have := T.hom_finite m a b q
    rw [← Submodule.finrank_eq_zero, T.hom_rank]
    exact arcRank_eq_zero_of_lt m (a.circleCount b)
      (by have := matching_circleCount_le a b; omega)
  off_diag_zero_vanishing := fun m a b hab => by
    have := T.hom_finite m a b 0
    rw [← Submodule.finrank_eq_zero, T.hom_rank]
    exact arcRank_zero_of_lt (matching_circleCount_lt_of_ne hab)
  diag_zero_rank := fun m a => (T.end_web m a).2
  poincare_rank := fun m a b q => by
    rw [T.hom_rank, T.hom_rank, arcRank_poincare]
  total_rank := fun m a b => by
    have hsum :
        ∑ j ∈ Finset.range (a.circleCount b + 1),
          Module.finrank k
            ↥(((T.disk m).Hom (T.web a) (T.web b)).Hdeg 0
              ((m : ℤ) - a.circleCount b + 2 * j)) =
          ∑ j ∈ Finset.range (a.circleCount b + 1),
            arcRank m (a.circleCount b) ((m : ℤ) - a.circleCount b + 2 * j) :=
      Finset.sum_congr rfl fun j _ => T.hom_rank m a b _
    rw [hsum, arcRank_sum]
  generates := T.generate

/-- Concrete Laurent-pigment `Gl2DiskDGCatMatchingPackage k` for any characteristic-zero field `k`,
directly realized by `Arc₀.dgCat` pulled back along `Matching.toArc`. -/
def Gl2DiskDGCatMatchingPackage.ofCharZero (k : Type) [Field k] [CharZero k] :
    Gl2DiskDGCatMatchingPackage k :=
  Gl2DiskDGCatMatchingPackage.ofTheory (Classical.choice (exists_gl2DiskTheory k))

end DiskDGCatMatching

/-! ## Section 4: Orbit Genus Parity & Merge/Split Saddle Product Law -/

section OrbitGenusSaddle

section GenusGlobal

variable {O : Type*} [Fintype O]

/-- The orbit-genus relation expressed directly via `orbitCount (restrictOrbit ...)`. -/
theorem orbitCount_restrictOrbit_genus (ρ τ : Perm O) (K : PairOrbit ρ τ) :
    Nat.card {p // pairOrbit ρ τ p = K} + 2 =
      orbitCount (restrictOrbit ρ τ K (left_mem_closure ρ τ)) +
        orbitCount (restrictOrbit ρ τ K (right_mem_closure ρ τ)) +
        orbitCount (restrictOrbit ρ τ K (mul_mem_closure ρ τ)) +
        2 * orbitGenus ρ τ K := by
  rw [orbitCount_restrictOrbit, orbitCount_restrictOrbit, orbitCount_restrictOrbit]
  exact orbitGenus_spec ρ τ K

/-- Parity congruence on a single orbit `K`:
`(|K| + 2) - (n_ρ(K) + n_τ(K) + n_{τρ}(K))` is even and equals `2 · g(K)`. -/
theorem orbitGenus_two_mul_eq (ρ τ : Perm O) (K : PairOrbit ρ τ) :
    2 * orbitGenus ρ τ K =
      Nat.card {p // pairOrbit ρ τ p = K} + 2 -
        (cyclesIn ρ τ K (left_mem_closure ρ τ) +
          cyclesIn ρ τ K (right_mem_closure ρ τ) +
          cyclesIn ρ τ K (mul_mem_closure ρ τ)) := by
  have h := orbitGenus_spec ρ τ K
  omega

open Classical in
/-- The total genus `∑_K g(K)` of the composition cobordism associated to `(ρ, τ)`. -/
def totalGenus (ρ τ : Perm O) : ℕ :=
  ∑ K : PairOrbit ρ τ, orbitGenus ρ τ K

/-- The number of connected components (orbits of `⟨ρ, τ⟩`). -/
def pairOrbitCount (ρ τ : Perm O) : ℕ :=
  Nat.card (PairOrbit ρ τ)

/-- **Global Riemann–Hurwitz / Euler-characteristic identity for a pair of permutations:**
`|O| + 2 · #orbits(⟨ρ, τ⟩) = c(ρ) + c(τ) + c(τρ) + 2 · totalGenus(ρ, τ)`. -/
theorem global_euler_orbitGenus (ρ τ : Perm O) :
    Fintype.card O + 2 * pairOrbitCount ρ τ =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid τ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) +
        2 * totalGenus ρ τ := by
  classical
  simp only [Nat.card_eq_fintype_card, pairOrbitCount, totalGenus]
  rw [← sum_card_orbit ρ τ, ← sum_cyclesIn ρ τ (left_mem_closure ρ τ),
    ← sum_cyclesIn ρ τ (right_mem_closure ρ τ), ← sum_cyclesIn ρ τ (mul_mem_closure ρ τ),
    Finset.mul_sum, ← Finset.card_univ, mul_comm 2 _, ← smul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  simpa [add_comm, add_left_comm, add_assoc] using orbitGenus_spec ρ τ K

/-- **Exact bridge between `compWeight` (dot degree of the composition weight) and `totalGenus`:**
`compWeight ρ τ + #orbits(⟨ρ, τ⟩) = totalGenus ρ τ + c(τρ)`. -/
theorem compWeight_add_pairOrbitCount (ρ τ : Perm O) :
    compWeight ρ τ + pairOrbitCount ρ τ =
      totalGenus ρ τ + Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) := by
  classical
  simp only [Nat.card_eq_fintype_card, pairOrbitCount, totalGenus, compWeight]
  have hcard : Fintype.card (PairOrbit ρ τ) = ∑ _K : PairOrbit ρ τ, (1 : ℕ) := by simp
  rw [← sum_cyclesIn ρ τ (mul_mem_closure ρ τ), hcard,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hpos := cyclesIn_mul_pos ρ τ K
  omega

/-- **Global Riemann–Hurwitz identity specialized to a triple of noncrossing matchings.** -/
theorem matching_global_euler {m : ℕ} (a b c : Matching m) :
    m + 2 * pairOrbitCount (Matching.evenPerm a b) (Matching.evenPerm b c) =
      a.circleCount b + b.circleCount c + a.circleCount c +
        2 * totalGenus (Matching.evenPerm a b) (Matching.evenPerm b c) := by
  have h := global_euler_orbitGenus (Matching.evenPerm a b) (Matching.evenPerm b c)
  rw [Matching.card_evens a, Matching.evenPerm_mul a b c,
    Matching.card_cycles_evenPerm, Matching.card_cycles_evenPerm,
    Matching.card_cycles_evenPerm] at h
  exact h

omit [Fintype O] in
/-- Helper: `cyclesIn` depends only on the value of the permutation, not its proof of membership. -/
theorem cyclesIn_congr {ρ τ g₁ g₂ : Perm O} (K : PairOrbit ρ τ) (h : g₁ = g₂)
    (hg₁ : g₁ ∈ Subgroup.closure {ρ, τ}) (hg₂ : g₂ ∈ Subgroup.closure {ρ, τ}) :
    cyclesIn ρ τ K hg₁ = cyclesIn ρ τ K hg₂ := by
  subst h
  rfl

/-- For `ρ = 1`, every orbit of `⟨1, τ⟩` has genus `0` and a single `τ`-cycle. -/
theorem orbitGenus_one_left (τ : Perm O) (K : PairOrbit (1 : Perm O) τ) :
    orbitGenus (1 : Perm O) τ K = 0 ∧
      cyclesIn (1 : Perm O) τ K (mul_mem_closure (1 : Perm O) τ) = 1 := by
  classical
  have hspec := orbitGenus_spec (1 : Perm O) τ K
  have h1 : cyclesIn (1 : Perm O) τ K (left_mem_closure (1 : Perm O) τ) =
      Nat.card {p // pairOrbit (1 : Perm O) τ p = K} := by
    rw [← orbitCount_restrictOrbit, orbitCount_def]
    refine Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨fun x y h => ?_,
      Quotient.mk_surjective⟩).symm
    obtain ⟨i, hi⟩ := Quotient.exact (s := Perm.SameCycle.setoid
      (restrictOrbit (1 : Perm O) τ K (left_mem_closure (1 : Perm O) τ))) h
    have htriv : restrictOrbit (1 : Perm O) τ K (left_mem_closure (1 : Perm O) τ) = 1 := by
      ext a; rfl
    rw [htriv, one_zpow] at hi
    simpa using hi
  have h2 : cyclesIn (1 : Perm O) τ K (right_mem_closure (1 : Perm O) τ) =
      cyclesIn (1 : Perm O) τ K (mul_mem_closure (1 : Perm O) τ) :=
    cyclesIn_congr K (mul_one τ).symm _ _
  have hpos := cyclesIn_mul_pos (1 : Perm O) τ K
  omega

/-- For `τ = 1`, every orbit of `⟨ρ, 1⟩` has genus `0` and a single `ρ`-cycle. -/
theorem orbitGenus_one_right (ρ : Perm O) (K : PairOrbit ρ (1 : Perm O)) :
    orbitGenus ρ (1 : Perm O) K = 0 ∧
      cyclesIn ρ (1 : Perm O) K (mul_mem_closure ρ (1 : Perm O)) = 1 := by
  classical
  have hspec := orbitGenus_spec ρ (1 : Perm O) K
  have h1 : cyclesIn ρ (1 : Perm O) K (right_mem_closure ρ (1 : Perm O)) =
      Nat.card {p // pairOrbit ρ (1 : Perm O) p = K} := by
    rw [← orbitCount_restrictOrbit, orbitCount_def]
    refine Nat.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨fun x y h => ?_,
      Quotient.mk_surjective⟩).symm
    obtain ⟨i, hi⟩ := Quotient.exact (s := Perm.SameCycle.setoid
      (restrictOrbit ρ (1 : Perm O) K (right_mem_closure ρ (1 : Perm O)))) h
    have htriv : restrictOrbit ρ (1 : Perm O) K (right_mem_closure ρ (1 : Perm O)) = 1 := by
      ext a; rfl
    rw [htriv, one_zpow] at hi
    simpa using hi
  have h2 : cyclesIn ρ (1 : Perm O) K (left_mem_closure ρ (1 : Perm O)) =
      cyclesIn ρ (1 : Perm O) K (mul_mem_closure ρ (1 : Perm O)) :=
    cyclesIn_congr K (one_mul ρ).symm _ _
  have hpos := cyclesIn_mul_pos ρ (1 : Perm O) K
  omega

/-- Total genus and composition weight vanish when either permutation is `1`. -/
theorem totalGenus_one_left (τ : Perm O) : totalGenus (1 : Perm O) τ = 0 := by
  classical
  rw [totalGenus]
  exact Finset.sum_eq_zero fun K _ => (orbitGenus_one_left τ K).1

theorem totalGenus_one_right (ρ : Perm O) : totalGenus ρ (1 : Perm O) = 0 := by
  classical
  rw [totalGenus]
  exact Finset.sum_eq_zero fun K _ => (orbitGenus_one_right ρ K).1

theorem compWeight_one_left (τ : Perm O) : compWeight (1 : Perm O) τ = 0 := by
  classical
  rw [compWeight]
  exact Finset.sum_eq_zero fun K _ => by
    rw [(orbitGenus_one_left τ K).1, (orbitGenus_one_left τ K).2]
    simp

theorem compWeight_one_right (ρ : Perm O) : compWeight ρ (1 : Perm O) = 0 := by
  classical
  rw [compWeight]
  exact Finset.sum_eq_zero fun K _ => by
    rw [(orbitGenus_one_right ρ K).1, (orbitGenus_one_right ρ K).2]
    simp

/-- Identity compositions have trivial weight `1`. -/
theorem weight_one_left {R : Type*} [CommRing R] [Invertible (2 : R)] (P : Pigments R)
    (τ : Perm O) : weight P (1 : Perm O) τ = 1 := by
  classical
  rw [weight,
    Finset.prod_eq_one fun K _ => by rw [(orbitGenus_one_left τ K).1, pow_zero], one_mul]
  refine Finset.prod_eq_one fun C _ => ?_
  have hroot := eq_rootCycle_of_cyclesIn_eq_one (1 : Perm O) τ (orbitGenus_one_left τ _).2 C rfl
  exact ite_eq_left_iff.2 fun h => absurd hroot h

theorem weight_one_right {R : Type*} [CommRing R] [Invertible (2 : R)] (P : Pigments R)
    (ρ : Perm O) : weight P ρ (1 : Perm O) = 1 := by
  classical
  rw [weight,
    Finset.prod_eq_one fun K _ => by rw [(orbitGenus_one_right ρ K).1, pow_zero], one_mul]
  refine Finset.prod_eq_one fun C _ => ?_
  have hroot := eq_rootCycle_of_cyclesIn_eq_one ρ (1 : Perm O) (orbitGenus_one_right ρ _).2 C rfl
  exact ite_eq_left_iff.2 fun h => absurd hroot h

end GenusGlobal

section SaddleCycleAndFrobenius

variable {O : Type*} [DecidableEq O] [Fintype O] (ρ : Perm O) {p q : O}

/-- A transposition `swap p q` (`p ≠ q`) has `|O| - 1` cycles. -/
theorem card_cycles_swap_add_one (hpq : p ≠ q) :
    Nat.card (Quotient (Perm.SameCycle.setoid (swap p q))) + 1 = Fintype.card O := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (swapCycleEquiv hpq), Fintype.card_subtype]
  have h : (Finset.univ.filter fun x : O => x ≠ q) = Finset.univ.erase q := by
    ext x
    simp
  rw [h, Finset.card_erase_add_one (Finset.mem_univ q), Finset.card_univ]

/-- Every orbit of an elementary saddle `⟨ρ, swap p q⟩` has genus `0`. -/
theorem orbitGenus_swap_eq_zero (hpq : p ≠ q) (K : PairOrbit ρ (swap p q)) :
    orbitGenus ρ (swap p q) K = 0 := by
  by_cases hq : pairOrbit ρ (swap p q) q = K
  · exact (swap_count_of_eq ρ hpq hq).1
  · exact (swap_count_of_ne ρ hpq hq).1

/-- Total genus of every elementary saddle cobordism vanishes. -/
theorem totalGenus_swap_eq_zero (hpq : p ≠ q) : totalGenus ρ (swap p q) = 0 := by
  classical
  rw [totalGenus]
  exact Finset.sum_eq_zero fun K _ => orbitGenus_swap_eq_zero ρ hpq K

/-- For a merging saddle (`¬ ρ.SameCycle p q`), every orbit contains exactly one cycle of
`swap p q * ρ`. -/
theorem cyclesIn_mul_swap_of_not_sameCycle {O' : Type*} [DecidableEq O'] [Finite O']
    (ρ' : Perm O') {p' q' : O'} (hpq : p' ≠ q') (h : ¬ ρ'.SameCycle p' q')
    (K : PairOrbit ρ' (swap p' q')) :
    cyclesIn ρ' (swap p' q') K (mul_mem_closure ρ' (swap p' q')) = 1 := by
  have := Fintype.ofFinite O'
  by_cases hq : pairOrbit ρ' (swap p' q') q' = K
  · have h1 := swap_count_of_eq ρ' hpq hq
    have h2 := one_lt_cyclesIn_left ρ' h
    have h3 := cyclesIn_pos ρ' (swap p' q') (mul_mem_closure ρ' (swap p' q')) K
    rw [hq] at h2
    omega
  · exact (swap_count_of_ne ρ' hpq hq).2

/-- A merging saddle has dot-degree weight `compWeight = 0`. -/
theorem compWeight_swap_of_not_sameCycle (hpq : p ≠ q) (h : ¬ ρ.SameCycle p q) :
    compWeight ρ (swap p q) = 0 := by
  classical
  rw [compWeight]
  exact Finset.sum_eq_zero fun K _ => by
    rw [orbitGenus_swap_eq_zero ρ hpq K, cyclesIn_mul_swap_of_not_sameCycle ρ hpq h K]
    simp

/-- **Merge cycle-count law:** multiplying `ρ` by `swap p q` across distinct cycles decreases the
number of circles by `1`. -/
theorem card_cycles_swap_of_not_sameCycle {O' : Type*} [DecidableEq O'] [Finite O']
    (ρ' : Perm O') {p' q' : O'} (hpq : p' ≠ q') (h : ¬ ρ'.SameCycle p' q') :
    Nat.card (Quotient (Perm.SameCycle.setoid (swap p' q' * ρ'))) + 1 =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ')) := by
  classical
  have := Fintype.ofFinite O'
  have hW := two_mul_compWeight ρ' (swap p' q')
  rw [compWeight_swap_of_not_sameCycle ρ' hpq h] at hW
  simp only [← Nat.card_eq_fintype_card] at hW
  have hswap := card_cycles_swap_add_one (O := O') hpq
  rw [← Nat.card_eq_fintype_card] at hswap
  omega

/-- A splitting saddle (`ρ.SameCycle p q`) has dot-degree weight `compWeight = 1`. -/
theorem compWeight_swap_of_sameCycle (hpq : p ≠ q) (h : ρ.SameCycle p q) :
    compWeight ρ (swap p q) = 1 := by
  classical
  have hcq : cyclesIn ρ (swap p q) (pairOrbit ρ (swap p q) q)
      (mul_mem_closure ρ (swap p q)) = 2 := by
    have h1 := (swap_count_of_eq ρ hpq (K := pairOrbit ρ (swap p q) q) rfl).2
    have h2 := cyclesIn_left_of_sameCycle ρ h
    omega
  rw [compWeight, Finset.sum_eq_single (pairOrbit ρ (swap p q) q)]
  · rw [orbitGenus_swap_eq_zero ρ hpq, hcq]
  · intro K _ hne
    rw [orbitGenus_swap_eq_zero ρ hpq K, (swap_count_of_ne ρ hpq (Ne.symm hne)).2]
    simp
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Split cycle-count law:** multiplying `ρ` by `swap p q` inside one cycle increases the number
of circles by `1`. -/
theorem card_cycles_swap_of_sameCycle {O' : Type*} [DecidableEq O'] [Finite O']
    (ρ' : Perm O') {p' q' : O'} (hpq : p' ≠ q') (h : ρ'.SameCycle p' q') :
    Nat.card (Quotient (Perm.SameCycle.setoid (swap p' q' * ρ'))) =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ')) + 1 := by
  classical
  have := Fintype.ofFinite O'
  have hW := two_mul_compWeight ρ' (swap p' q')
  rw [compWeight_swap_of_sameCycle ρ' hpq h] at hW
  simp only [← Nat.card_eq_fintype_card] at hW
  have hswap := card_cycles_swap_add_one (O := O') hpq
  rw [← Nat.card_eq_fintype_card] at hswap
  omega

/-- Two saddle multiplications commute identically on colourings. -/
theorem saddle_op_comm {R : Type*} [CommRing R] (P : Pigments R) (f : ColFun O R)
    (p₁ q₁ p₂ q₂ : O) :
    (f * (P.lam (swap p₁ q₁) * P.theta)) * (P.lam (swap p₂ q₂) * P.theta) =
      (f * (P.lam (swap p₂ q₂) * P.theta)) * (P.lam (swap p₁ q₁) * P.theta) := by
  ring

variable {R : Type*} [CommRing R] [Invertible (2 : R)]
  (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]

/-- The `k`-linear saddle operator `λ_ρ 𝔸 → λ_{(swap p q) ρ} 𝔸` given by
`f ↦ f · λ_{swap p q} · Θ`. -/
def saddleMap (p q : O) : P.homSub k ρ →ₗ[k] P.homSub k (swap p q * ρ) where
  toFun f := ⟨f.val * P.lam (swap p q) * P.theta,
    P.mul_mul_theta_mem f.property (P.mem_homSub.2 ⟨1, one_mem _, mul_one _⟩)⟩
  map_add' f g := Subtype.ext <| by
    change (f.val + g.val) * P.lam (swap p q) * P.theta =
      f.val * P.lam (swap p q) * P.theta + g.val * P.lam (swap p q) * P.theta
    ring
  map_smul' r f := Subtype.ext <| by
    change (r • f.val) * P.lam (swap p q) * P.theta =
      r • (f.val * P.lam (swap p q) * P.theta)
    rw [smul_mul_assoc, smul_mul_assoc]

@[simp]
theorem saddleMap_val (p q : O) (f : P.homSub k ρ) :
    (saddleMap ρ P k p q f).val = f.val * P.lam (swap p q) * P.theta := rfl

/-- **Frobenius merge rule on state spaces:** if `p` and `q` lie on distinct circles of `ρ`, then
`saddleMap` maps `λ_ρ a ↦ λ_{tρ} a`. -/
theorem saddleMap_merge_apply (hpq : p ≠ q) (h : ¬ ρ.SameCycle p q)
    {a : ColFun O R} (ha : a ∈ P.dotAlg k O) :
    (saddleMap ρ P k p q ⟨P.lam ρ * a, P.mem_homSub.2 ⟨a, ha, rfl⟩⟩).val =
      P.lam (swap p q * ρ) * a := by
  change P.lam ρ * a * P.lam (swap p q) * P.theta = _
  calc
    P.lam ρ * a * P.lam (swap p q) * P.theta
      = (P.lam ρ * P.lam (swap p q) * P.theta) * a := by ring
    _ = P.lam (swap p q * ρ) * a := by
        rw [P.lam_mul_lam_swap_mul_theta_of_not_sameCycle ρ hpq h]

/-- **Frobenius split rule on state spaces:** if `p` and `q` lie on one circle of `ρ`, then
`saddleMap` maps `λ_ρ a ↦ λ_{tρ} a (X_p + X_q)`. -/
theorem saddleMap_split_apply (hpq : p ≠ q) (h : ρ.SameCycle p q)
    {a : ColFun O R} (ha : a ∈ P.dotAlg k O) :
    (saddleMap ρ P k p q ⟨P.lam ρ * a, P.mem_homSub.2 ⟨a, ha, rfl⟩⟩).val =
      P.lam (swap p q * ρ) * (a * (P.dot p + P.dot q)) := by
  change P.lam ρ * a * P.lam (swap p q) * P.theta = _
  calc
    P.lam ρ * a * P.lam (swap p q) * P.theta
      = (P.lam ρ * P.lam (swap p q) * P.theta) * a := by ring
    _ = P.lam (swap p q * ρ) * (P.dot p + P.dot q) * a := by
        rw [P.lam_mul_lam_swap_mul_theta_of_sameCycle ρ hpq h]
    _ = P.lam (swap p q * ρ) * (a * (P.dot p + P.dot q)) := by ring

/-- **Merge saddle preserves dot degree (`n ↦ n`), shifting quantum degree by `+1`.** -/
theorem saddleMap_merge_graded (hpq : p ≠ q) (h : ¬ ρ.SameCycle p q) {n : ℕ}
    (f : P.homSub k ρ) (hf : f.val ∈ P.gradedHom k ρ n) :
    (saddleMap ρ P k p q f).val ∈ P.gradedHom k (swap p q * ρ) n := by
  have h1 : P.lam (swap p q) ∈ P.gradedHom k (swap p q) 0 :=
    P.mem_gradedHom.2 ⟨1, P.one_mem_dotDeg, mul_one _⟩
  have hmul := P.mul_mul_theta_mem_gradedHom ρ (swap p q) hf h1
  rwa [compWeight_swap_of_not_sameCycle ρ hpq h, add_zero, add_zero] at hmul

/-- **Split saddle shifts dot degree by `+1` (`n ↦ n + 1`), shifting quantum degree by `+1`.** -/
theorem saddleMap_split_graded (hpq : p ≠ q) (h : ρ.SameCycle p q) {n : ℕ}
    (f : P.homSub k ρ) (hf : f.val ∈ P.gradedHom k ρ n) :
    (saddleMap ρ P k p q f).val ∈ P.gradedHom k (swap p q * ρ) (n + 1) := by
  have h1 : P.lam (swap p q) ∈ P.gradedHom k (swap p q) 0 :=
    P.mem_gradedHom.2 ⟨1, P.one_mem_dotDeg, mul_one _⟩
  have hmul := P.mul_mul_theta_mem_gradedHom ρ (swap p q) hf h1
  rwa [compWeight_swap_of_sameCycle ρ hpq h, add_zero] at hmul

/-- **Universal quantum-degree `+1` shift of elementary saddles:**
in both the merge (`compWeight = 0, Δc = -1`) and split (`compWeight = 1, Δc = +1`) cases,
the quantum-degree change `2 · compWeight - Δc` equals `+1`. -/
theorem saddle_quantum_shift (hpq : p ≠ q) :
    ((Fintype.card O : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid (swap p q * ρ))) +
        2 * (compWeight ρ (swap p q) : ℤ)) =
      ((Fintype.card O : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid ρ))) + 1 := by
  by_cases h : ρ.SameCycle p q
  · have hc := card_cycles_swap_of_sameCycle ρ hpq h
    have hw := compWeight_swap_of_sameCycle ρ hpq h
    rw [hc, hw]
    push_cast
    ring
  · have hc := card_cycles_swap_of_not_sameCycle ρ hpq h
    have hw := compWeight_swap_of_not_sameCycle ρ hpq h
    rw [hw]
    omega

/-- **Realization of `Arc` composition as the composite of all saddles on `extProd`:**
for any morphisms `f : a ⟶ b` and `g : b ⟶ c` in `Arc P k O`, the saddle composite on `O ⊕ O`
equals `diagPush (f ≫ g).val`. -/
theorem arc_comp_eq_saddles_extProd_diagPush {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c) :
    extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta) =
      diagPush (f ≫ g).val :=
  P.saddles_extProd f.val g.val

/-- **Evaluation of the saddle composite at the post-saddle colourings `(σ, σ ∘ (b⁻¹ a)⁻¹)`:**
recovers `(f ≫ g).val σ` for every `f : a ⟶ b`, `g : b ⟶ c` in `Arc P k O`. -/
theorem arc_comp_eq_saddles_extProd_apply {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c)
    (σ : O → Bool) :
    (extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta))
      (Sum.elim σ (σ ∘ (b.perm⁻¹ * a.perm).symm)) = (f ≫ g).val σ :=
  P.saddles_extProd_apply (b.perm⁻¹ * a.perm) f.val g.val
    (fun _ h => homSub_apply_eq_zero_of_not_mem P f.property h) σ

/-- Diagonal evaluation of the saddle composite also recovers `(f ≫ g).val σ`. -/
theorem arc_comp_eq_saddles_extProd_diag {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c)
    (σ : O → Bool) :
    (extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta))
      (Sum.elim σ σ) = (f ≫ g).val σ := by
  classical
  rw [arc_comp_eq_saddles_extProd_diagPush]
  change (if σ = σ then (f ≫ g).val σ else 0) = (f ≫ g).val σ
  simp

end SaddleCycleAndFrobenius

/-- **Package 4: Orbit-Genus Parity & Merge/Split Saddle Product Law.**
Unifies `OrbitGenus`, `Colour`, `Grading`, and `Saddle` into a bundled cobordism-and-saddle package
for `Arc P k O` (paper F, Lemma 2.2, l.1196-1247). -/
structure Gl2OrbitGenusSaddlePackage {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [DecidableEq O] [Fintype O] where
  /-- The `k`-linear saddle operator `λ_ρ 𝔸 → λ_{(swap p q) ρ} 𝔸`. -/
  saddleOp : ∀ (ρ : Perm O) (p q : O), P.homSub k ρ →ₗ[k] P.homSub k (swap p q * ρ)
  /-- Single-orbit genus identity in terms of `orbitCount (restrictOrbit ...)`. -/
  local_orbit_genus : ∀ (ρ τ : Perm O) (K : PairOrbit ρ τ),
    Nat.card {p // pairOrbit ρ τ p = K} + 2 =
      orbitCount (restrictOrbit ρ τ K (left_mem_closure ρ τ)) +
        orbitCount (restrictOrbit ρ τ K (right_mem_closure ρ τ)) +
        orbitCount (restrictOrbit ρ τ K (mul_mem_closure ρ τ)) +
        2 * orbitGenus ρ τ K
  /-- Global Riemann–Hurwitz identity summing over all orbits of `⟨ρ, τ⟩`. -/
  global_euler : ∀ ρ τ : Perm O,
    Fintype.card O + 2 * pairOrbitCount ρ τ =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid τ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) +
        2 * totalGenus ρ τ
  /-- Exact bridge `compWeight + #orbits = totalGenus + c(τρ)`. -/
  compWeight_bridge : ∀ ρ τ : Perm O,
    compWeight ρ τ + pairOrbitCount ρ τ =
      totalGenus ρ τ + Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ)))
  /-- Every elementary saddle has total genus `0`. -/
  saddle_genus_zero : ∀ (ρ : Perm O) {p q : O}, p ≠ q → totalGenus ρ (swap p q) = 0
  /-- Merging saddle decreases cycle count by `1`. -/
  merge_cycle_drop : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ¬ ρ.SameCycle p q →
    Nat.card (Quotient (Perm.SameCycle.setoid (swap p q * ρ))) + 1 =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ))
  /-- Splitting saddle increases cycle count by `1`. -/
  split_cycle_rise : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ρ.SameCycle p q →
    Nat.card (Quotient (Perm.SameCycle.setoid (swap p q * ρ))) =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ)) + 1
  /-- Universal quantum-degree `+1` shift of every elementary saddle. -/
  saddle_deg_shift : ∀ (ρ : Perm O) {p q : O}, p ≠ q →
    ((Fintype.card O : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid (swap p q * ρ))) +
        2 * (compWeight ρ (swap p q) : ℤ)) =
      ((Fintype.card O : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid ρ))) + 1
  /-- Merging saddle has trivial weight `1`. -/
  merge_weight_one : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ¬ ρ.SameCycle p q →
    weight P ρ (swap p q) = 1
  /-- Splitting saddle weight evaluates to `(r (σ q))²` on stabilized colourings. -/
  split_weight_apply : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ρ.SameCycle p q →
    ∀ {σ : O → Bool}, ρ ∈ colourStabilizer σ → swap p q ∈ colourStabilizer σ →
    weight P ρ (swap p q) σ = (P.r (σ q) : R) ^ 2
  /-- Frobenius merge rule on state spaces `P.homSub k ρ`. -/
  merge_frobenius : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ¬ ρ.SameCycle p q →
    ∀ {a : ColFun O R} (ha : a ∈ P.dotAlg k O),
    (saddleMap ρ P k p q ⟨P.lam ρ * a, P.mem_homSub.2 ⟨a, ha, rfl⟩⟩).val =
      P.lam (swap p q * ρ) * a
  /-- Frobenius split rule on state spaces `P.homSub k ρ`. -/
  split_frobenius : ∀ (ρ : Perm O) {p q : O}, p ≠ q → ρ.SameCycle p q →
    ∀ {a : ColFun O R} (ha : a ∈ P.dotAlg k O),
    (saddleMap ρ P k p q ⟨P.lam ρ * a, P.mem_homSub.2 ⟨a, ha, rfl⟩⟩).val =
      P.lam (swap p q * ρ) * (a * (P.dot p + P.dot q))
  /-- Exact realization of `Arc` composition `f ≫ g` as the composite of saddles on `extProd`. -/
  comp_as_saddles_diagPush : ∀ {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c),
    extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta) =
      diagPush (f ≫ g).val
  /-- Post-saddle evaluation of `extProd f g * ∏ saddles` at `(σ, σ ∘ (b⁻¹ a)⁻¹)`. -/
  comp_as_saddles_apply : ∀ {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c) (σ : O → Bool),
    (extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta))
      (Sum.elim σ (σ ∘ (b.perm⁻¹ * a.perm).symm)) = (f ≫ g).val σ

/-- Canonical construction of `Gl2OrbitGenusSaddlePackage` for any pigments `P`. -/
def Gl2OrbitGenusSaddlePackage.mkCanonical {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [DecidableEq O] [Fintype O] :
    Gl2OrbitGenusSaddlePackage P k O where
  saddleOp := fun ρ p q => saddleMap ρ P k p q
  local_orbit_genus := orbitCount_restrictOrbit_genus
  global_euler := global_euler_orbitGenus
  compWeight_bridge := compWeight_add_pairOrbitCount
  saddle_genus_zero := fun ρ {_ _} hpq => totalGenus_swap_eq_zero ρ hpq
  merge_cycle_drop := fun ρ {_ _} hpq h => card_cycles_swap_of_not_sameCycle ρ hpq h
  split_cycle_rise := fun ρ {_ _} hpq h => card_cycles_swap_of_sameCycle ρ hpq h
  saddle_deg_shift := fun ρ {_ _} hpq => saddle_quantum_shift ρ hpq
  merge_weight_one := fun ρ {_ _} hpq h => weight_swap_of_not_sameCycle P ρ hpq h
  split_weight_apply := fun ρ {_ _} hpq h {_} hρ ht =>
    weight_swap_apply_of_sameCycle P ρ hpq h hρ ht
  merge_frobenius := fun ρ {_ _} hpq h {_} ha => saddleMap_merge_apply ρ P k hpq h ha
  split_frobenius := fun ρ {_ _} hpq h {_} ha => saddleMap_split_apply ρ P k hpq h ha
  comp_as_saddles_diagPush := arc_comp_eq_saddles_extProd_diagPush P k
  comp_as_saddles_apply := arc_comp_eq_saddles_extProd_apply P k

end OrbitGenusSaddle

/-! ## Section 5: Master Unifying Assembly -/

section MasterAssembly

/-- **Unified Master Package for `Arc P k O`:** combines `Gl2ArcFreeBasisPackage`,
`Gl2ZeroFibreGradedRankPackage`, and `Gl2OrbitGenusSaddlePackage` together with their cross-package
graded saddle-composition reduction law. -/
structure Gl2ArcDiskSaddleMaster {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [DecidableEq O] [Fintype O] where
  /-- Package 1: `k[T]`-free graded dotted basis structure. -/
  freeBasis : Gl2ArcFreeBasisPackage P k O
  /-- Package 2: `T = 0` fibre, quantum grading, Poincaré duality, and exact `finrank`s. -/
  zeroFibre : Gl2ZeroFibreGradedRankPackage P k O
  /-- Package 4: orbit-genus Riemann–Hurwitz identity and merge/split saddle product law. -/
  orbitSaddle : Gl2OrbitGenusSaddlePackage P k O
  /-- **Cross-package graded saddle-composition theorem:** composing dot-graded morphisms
  `f ∈ gradedHom n` and `g ∈ gradedHom n'` in `Arc P k O` agrees with the saddle composite on
  `extProd f g`, lands in dot degree `n + n' + compWeight`, and reduces modulo `T` into the exact
  sum of quantum degrees. -/
  graded_saddle_comp_reduction :
    ∀ {a b c : Arc P k O} {n n' : ℕ} (f : a ⟶ b) (g : b ⟶ c),
      f.val ∈ P.gradedHom k (b.perm⁻¹ * a.perm) n →
      g.val ∈ P.gradedHom k (c.perm⁻¹ * b.perm) n' →
      (f ≫ g).val ∈ P.gradedHom k (c.perm⁻¹ * a.perm)
          (n + n' + compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)) ∧
        extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta) =
          diagPush (f ≫ g).val ∧
        Arc₀.reduceHom a c (f ≫ g) ∈
          Arc₀.homDeg zeroFibre.tee_transcendental a c
            (((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * n) +
              ((Fintype.card O : ℤ) - Arc₀.circles b c + 2 * n'))

/-- Cross-package graded saddle-composition reduction proof. -/
theorem graded_saddle_comp_reduction_aux {O : Type*} [DecidableEq O] [Fintype O] {R : Type*}
    [CommRing R] [Invertible (2 : R)] (P : Pigments R) {k : Type*} [CommRing k] [Algebra k R]
    (hT : Transcendental k P.teeVal) {a b c : Arc P k O} {n n' : ℕ} (f : a ⟶ b) (g : b ⟶ c)
    (hf : f.val ∈ P.gradedHom k (b.perm⁻¹ * a.perm) n)
    (hg : g.val ∈ P.gradedHom k (c.perm⁻¹ * b.perm) n') :
    (f ≫ g).val ∈ P.gradedHom k (c.perm⁻¹ * a.perm)
        (n + n' + compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)) ∧
      extProd f.val g.val * ∏ x : O, (P.lam (swap (Sum.inl x) (Sum.inr x)) * P.theta) =
        diagPush (f ≫ g).val ∧
      Arc₀.reduceHom a c (f ≫ g) ∈
        Arc₀.homDeg hT a c
          (((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * n) +
            ((Fintype.card O : ℤ) - Arc₀.circles b c + 2 * n')) := by
  have hmem := P.mul_mul_theta_mem_gradedHom (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) hf hg
  have hmul : (c.perm⁻¹ * b.perm) * (b.perm⁻¹ * a.perm) = c.perm⁻¹ * a.perm := by
    rw [mul_assoc, mul_inv_cancel_left]
  rw [hmul] at hmem
  refine ⟨hmem, arc_comp_eq_saddles_extProd_diagPush P k f g, ?_⟩
  have hred := Arc₀.reduceHom_mem_homDeg hT a c
    (n + n' + compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)) (f ≫ g)
    (P.gradedHom_le_dottedSpanDeg (c.perm⁻¹ * a.perm) _ hmem)
  have hW := two_mul_compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm)
  simp only [← Nat.card_eq_fintype_card] at hW
  rw [hmul, ← Arc₀.circles_eq_natCard, ← Arc₀.circles_eq_natCard, ← Arc₀.circles_eq_natCard,
    Nat.card_eq_fintype_card] at hW
  have hdeg :
      ((Fintype.card O : ℤ) - Arc₀.circles a c +
          2 * ((n + n' + compWeight (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) : ℕ) : ℤ)) =
        ((Fintype.card O : ℤ) - Arc₀.circles a b + 2 * n) +
          ((Fintype.card O : ℤ) - Arc₀.circles b c + 2 * n') := by
    push_cast
    omega
  rwa [hdeg] at hred

/-- Canonical construction of `Gl2ArcDiskSaddleMaster` from any pigments with transcendental `T`. -/
def Gl2ArcDiskSaddleMaster.mkOfTranscendental {R : Type*} [CommRing R] [Invertible (2 : R)]
    (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R]
    (O : Type*) [DecidableEq O] [Fintype O] (hT : Transcendental k P.teeVal) :
    Gl2ArcDiskSaddleMaster P k O where
  freeBasis := Gl2ArcFreeBasisPackage.mkOfTranscendental P k O hT
  zeroFibre := Gl2ZeroFibreGradedRankPackage.mkOfTranscendental P k O hT
  orbitSaddle := Gl2OrbitGenusSaddlePackage.mkCanonical P k O
  graded_saddle_comp_reduction := fun f g hf hg =>
    graded_saddle_comp_reduction_aux P hT f g hf hg

/-- Canonical Laurent-pigment instantiation of `Gl2ArcDiskSaddleMaster`. -/
def Gl2ArcDiskSaddleMaster.ofLaurent {K : Type*} [CommRing K] [IsDomain K]
    [Invertible (2 : K)] [Invertible (2 : K[T;T⁻¹])] (i : K) (hi : i ^ 2 = -1)
    (k : Type*) [CommRing k] [Algebra k K] (O : Type*) [DecidableEq O] [Fintype O]
    (hinj : Function.Injective (algebraMap k K)) :
    Gl2ArcDiskSaddleMaster (Pigments.laurent i hi) k O :=
  Gl2ArcDiskSaddleMaster.mkOfTranscendental (Pigments.laurent i hi) k O
    (Pigments.laurent_transcendental i hi hinj)

/-- **Top-level Full Disk-Theory Assembly for any characteristic-zero field `k`:**
simultaneously packages an explicit square root `i ∈ AlgebraicClosure k` of `-1`, the Laurent
pigments `P = Pigments.laurent i hi`, the full `Gl2ArcDiskSaddleMaster` on `Matching.Evens m` for
every `m : ℕ`, and the formal disk dg-category package `Gl2DiskDGCatMatchingPackage k` realized by
pulling back `Arc₀.dgCat` along `Matching.toArc`. -/
structure Gl2FullDiskTheoryAssembly (k : Type) [Field k] [CharZero k] where
  /-- A square root of `-1` in `AlgebraicClosure k`. -/
  imag : AlgebraicClosure k
  /-- Defining relation `imag ^ 2 = -1`. -/
  imag_sq : imag ^ 2 = -1
  /-- Invertibility of `2` in `AlgebraicClosure k`. -/
  invTwoClosure : Invertible (2 : AlgebraicClosure k)
  /-- Invertibility of `2` in `LaurentPolynomial (AlgebraicClosure k)`. -/
  invTwoLaurent : Invertible (2 : LaurentPolynomial (AlgebraicClosure k))
  /-- For every `m`, the full `Arc` + `Arc₀` + `OrbitGenus/Saddle` master package on `Evens m`. -/
  arcMaster : ∀ m : ℕ,
    @Gl2ArcDiskSaddleMaster (LaurentPolynomial (AlgebraicClosure k)) _ invTwoLaurent
      (Pigments.laurent imag imag_sq) k _ _ (Matching.Evens m) _ _
  /-- Package 3: the formal `Gl2DiskTheory k` realized by `Arc₀.dgCat` on noncrossing matchings. -/
  diskPackage : Gl2DiskDGCatMatchingPackage k
  /-- Direct identification of the bigraded cohomology dimensions of `diskPackage.theory.disk m`
  with the graded Hom dimensions of `Arc₀` pulled back along `Matching.toArc` using the same
  Laurent pigments `Pigments.laurent imag imag_sq`. -/
  disk_eq_pullback : ∀ (m : ℕ) (a b : Matching m) (q : ℤ),
    Module.finrank k
        ↥(((diskPackage.theory.disk m).Hom
            (diskPackage.theory.web a) (diskPackage.theory.web b)).Hdeg 0 q) =
      @Module.finrank k
        (@Arc₀.homDeg (Matching.Evens m) _
          (LaurentPolynomial (AlgebraicClosure k)) _ invTwoLaurent
          k _ _ (Pigments.laurent imag imag_sq)
          (arcMaster m).freeBasis.tee_transcendental
          (Matching.toArc (Pigments.laurent imag imag_sq) k (Classical.choice ⟨a⟩) a)
          (Matching.toArc (Pigments.laurent imag imag_sq) k (Classical.choice ⟨a⟩) b) q)
        _ _ _

/-- **Top-level Unifying Master Theorem:** for every field `k` of characteristic zero, the complete
`GL₂` arc-category, `k[T]`-free graded basis, `T = 0` quantum-graded fibre, formal disk
dg-category on noncrossing matchings, and orbit-genus merge/split saddle assembly exists. -/
theorem exists_gl2FullDiskTheoryAssembly (k : Type) [Field k] [CharZero k] :
    Nonempty (Gl2FullDiskTheoryAssembly k) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure k, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  have : Invertible (2 : AlgebraicClosure k) := invertibleOfNonzero two_ne_zero
  have : Invertible (2 : LaurentPolynomial (AlgebraicClosure k)) :=
    (Invertible.map (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).copy _
      (map_ofNat (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).symm
  have hT : Transcendental k (Pigments.laurent i hi).teeVal :=
    Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective
  let T : Gl2DiskTheory k :=
    { disk := fun m => (Arc₀.dgCat (O := Matching.Evens m) hT).pullback
        fun a : Matching m => Matching.toArc _ k (Classical.choice ⟨a⟩) a
      web := fun a => a
      hom_h := fun m a b h q hh => Arc₀.homComplex_Hdeg_of_ne hT _ _ hh q
      hom_finite := fun m a b q => Module.Finite.equiv (Arc₀.homDegEquivHdeg hT _ _ q)
      hom_rank := fun m a b q =>
        (Arc₀.homDegEquivHdeg hT _ _ q).finrank_eq.symm.trans
          (Matching.finrank_homDeg_toArc a b _ k hT (Classical.choice ⟨a⟩) q)
      generate := fun m => DGCat.generates_of_forall_mem _ fun c => ⟨c, rfl⟩ }
  exact ⟨{
    imag := i
    imag_sq := hi
    invTwoClosure := inferInstance
    invTwoLaurent := inferInstance
    arcMaster := fun m =>
      Gl2ArcDiskSaddleMaster.ofLaurent i hi k (Matching.Evens m)
        (algebraMap k (AlgebraicClosure k)).injective
    diskPackage := Gl2DiskDGCatMatchingPackage.ofTheory T
    disk_eq_pullback := fun m a b q => by
      rw [Gl2DiskDGCatMatchingPackage.ofTheory, T.hom_rank]
      exact (Matching.finrank_homDeg_toArc a b _ k hT (Classical.choice ⟨a⟩) q).symm }⟩

end MasterAssembly

end ExoticS4.Gl2.ArcDiskSaddleAssembly
