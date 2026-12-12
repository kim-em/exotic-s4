module

public import ExoticS4.Lib.Strict.VerdierSourceDenominators
public import ExoticS4.Lib.Homological.EndTelescopeMaps
public import ExoticS4.Lib.Homological.EvenEndNilpotence

/-!
# Bridging multi-endomorphism telescopes, tensor local nilpotence, and completed Verdier quotients

Paper F Section 5.3 (F l.2770–2786, 3151–3179) connects four ingredients:

1. **Multi-endomorphism product telescope localization.** For a finite pairwise commuting family
   `f : Fin r → GComplex.Hom A A` of bidegree-`(0,0)` chain endomorphisms, `prodEnd f` is their
   composite. Its telescope cohomology `(endTelescope (prodEnd f)).colimit.H` is canonically the
   localization of `A.H` at the entire generated submonoid
   `Submonoid.closure (Set.range (fun i => (f i).mapH))` (`isLocalizedModule_prodTelescope`),
   with explicit fraction existence and torsion-vanishing criteria for every finite product
   `∏ i, (f i).mapH ^ e i`.
2. **Completed Verdier quotient Hom ↔ `LocalizedModule` equivalence.** In a triangulated category
   `C` with `P ≤ shiftedTargetTorsion D` for a commutative submonoid `D : Submonoid (End B)` whose
   elements lie in `(thick P).trW`, the canonical map from `LocalizedModule` to
   `(toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B` is an isomorphism identifying
   morphisms in `completedQuotient P` with ordinary target fractions
   (`isLocalizedModule_completedQuotient`, `completedQuotientHomEquiv`).
3. **Source-vs-target denominator transfer and telescope quasi-isomorphisms.** Combining
   `VerdierSourceDenominators.move_targetDenominators` with `CompletedVerdier`, under
   `NilpotentEndDifference (u i) (v i)` target fractions agree with source fractions in
   `completedQuotient P` (`completedQuotient_clear_source`,
   `completedQuotient_map_eq_iff_source`, `completedQuotientSourceTargetEquiv`). On chain
   telescopes, an intertwining chain map `φ : Hom A B` induces a quasi-isomorphism
   `endTelescope (prodEnd f) → endTelescope (prodEnd g)` iff `ker φ.mapH` is `f`-torsion and
   `coker φ.mapH` is `g`-torsion (`prodTelescopeMap_quasiIso_iff_closure`,
   `prodTelescopeMap_quasiIso_iff_prodPow`).
4. **Tensor-product stability of `NilpotentEndDifference` and `shiftedTargetTorsion`.**
   `NilpotentEndDifference` is closed under sums, differences, products, and powers of commuting
   endomorphisms, transferring directly to `shiftedTargetTorsion`. Combining `TensorEndNilpotence`
   and `EvenEndNilpotence` into `VerdierEndComparison`, locally nilpotent end-action differences
   on tensor factors descend to `NilpotentEndDifference` on tensor-product cohomology `H(A ⊗ B)`,
   both over a field and over any commutative ring via null-homotopic powers.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.VerdierTelescopeBridge

open CategoryTheory Limits Pretriangulated Idempotents Module
open ExoticS4.Strict.LowerWidth ExoticS4.GComplex

/-! ## Section 1: Multi-endomorphism product telescope localization -/

section ProductTelescope

variable {k : Type} [CommRing k]

/-- The ordered composite of a finite family of bidegree-`(0,0)` chain endomorphisms. -/
def prodEnd {A : GComplex k} : ∀ {r : ℕ}, (Fin r → GComplex.Hom A A) → GComplex.Hom A A
  | 0, _ => GComplex.Hom.id A
  | _ + 1, f => (f 0).comp (prodEnd (fun i => f i.succ))

/-- The multi-exponent composite `∏ i, (f i) ^ (e i)` as a bidegree-`(0,0)` chain
endomorphism. -/
def prodEndPow {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A) (e : Fin r → ℕ) :
    GComplex.Hom A A :=
  prodEnd (fun i => (f i).iter (e i))

theorem prodEnd_zero {A : GComplex k} (f : Fin 0 → GComplex.Hom A A) :
    prodEnd f = GComplex.Hom.id A :=
  rfl

theorem prodEnd_succ {A : GComplex k} {r : ℕ} (f : Fin (r + 1) → GComplex.Hom A A) :
    prodEnd f = (f 0).comp (prodEnd (fun i => f i.succ)) :=
  rfl

/-- A chain endomorphism commuting with each factor commutes with `prodEnd`. -/
theorem prodEnd_comm_of_forall {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (ψ : GComplex.Hom A A) (hψ : ∀ i x, ψ.f ((f i).f x) = (f i).f (ψ.f x)) (x : A.V) :
    ψ.f ((prodEnd f).f x) = (prodEnd f).f (ψ.f x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change ψ.f ((f 0).f ((prodEnd (fun i => f i.succ)).f x)) =
      (f 0).f ((prodEnd (fun i => f i.succ)).f (ψ.f x))
    rw [hψ 0, ih (fun i => f i.succ) (fun i => hψ i.succ)]

/-- Each factor of a pairwise commuting family commutes with `prodEnd`. -/
theorem prodEnd_comm_self {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (hcomm : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) (i : Fin r) (x : A.V) :
    (f i).f ((prodEnd f).f x) = (prodEnd f).f ((f i).f x) :=
  prodEnd_comm_of_forall f (f i) (fun j => hcomm i j) x

/-- A chain map intertwining two families termwise intertwines their `prodEnd` composites. -/
theorem prodEnd_intertwine {A B : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (g : Fin r → GComplex.Hom B B) (φ : GComplex.Hom A B)
    (hφ : ∀ i x, φ.f ((f i).f x) = (g i).f (φ.f x)) (x : A.V) :
    φ.f ((prodEnd f).f x) = (prodEnd g).f (φ.f x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change φ.f ((f 0).f ((prodEnd (fun i => f i.succ)).f x)) =
      (g 0).f ((prodEnd (fun i => g i.succ)).f (φ.f x))
    rw [hφ 0, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hφ i.succ)]

private theorem hom_iter_intertwine {A B : GComplex k} {f : GComplex.Hom A A}
    {g : GComplex.Hom B B} (φ : GComplex.Hom A B) (h : ∀ x, φ.f (f.f x) = g.f (φ.f x))
    (n : ℕ) (x : A.V) : φ.f ((f.iter n).f x) = (g.iter n).f (φ.f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change φ.f (f.f ((f.iter n).f x)) = g.f ((g.iter n).f (φ.f x))
    rw [h, ih]

/-- A chain map intertwining two families termwise intertwines their multi-power composites. -/
theorem prodEndPow_intertwine {A B : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (g : Fin r → GComplex.Hom B B) (φ : GComplex.Hom A B)
    (hφ : ∀ i x, φ.f ((f i).f x) = (g i).f (φ.f x)) (e : Fin r → ℕ) (x : A.V) :
    φ.f ((prodEndPow f e).f x) = (prodEndPow g e).f (φ.f x) :=
  prodEnd_intertwine (fun i => (f i).iter (e i)) (fun i => (g i).iter (e i)) φ
    (fun i => hom_iter_intertwine φ (hφ i) (e i)) x

/-- Pairwise commuting chain endomorphisms commute on cohomology. -/
theorem mapH_comm_of_f_comm {A : GComplex k} {f g : GComplex.Hom A A}
    (h : ∀ x, f.f (g.f x) = g.f (f.f x)) : Commute f.mapH g.mapH := by
  refine LinearMap.ext fun ξ => ?_
  change f.mapH (g.mapH ξ) = g.mapH (f.mapH ξ)
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr h ξ

private theorem prodEnd_mapH_succ {A : GComplex k} {r : ℕ} (f : Fin (r + 1) → GComplex.Hom A A) :
    (prodEnd f).mapH = (f 0).mapH * (prodEnd (fun i => f i.succ)).mapH :=
  LinearMap.ext fun ξ => GComplex.Hom.mapH_comp (f 0) (prodEnd (fun i => f i.succ)) ξ

private theorem prodEnd_mapH_zero {A : GComplex k} (f : Fin 0 → GComplex.Hom A A) :
    (prodEnd f).mapH = 1 :=
  LinearMap.ext fun ξ => GComplex.Hom.mapH_id A ξ

/-- The zero multi-exponent yields the identity on cohomology. -/
theorem prodEndPow_zero_mapH {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A) :
    (prodEndPow f 0).mapH = 1 := by
  induction r with
  | zero => exact prodEnd_mapH_zero _
  | succ r ih =>
    rw [prodEndPow, prodEnd_mapH_succ]
    have h0 : ((f 0).iter 0).mapH = 1 := by rw [GComplex.Hom.iter_mapH, pow_zero]
    rw [Pi.zero_apply, h0, one_mul]
    exact ih (fun i => f i.succ)

/-- The unit multi-exponent `Pi.single i 1` recovers `(f i).mapH`. -/
theorem prodEndPow_single_mapH {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (i : Fin r) : (prodEndPow f (Pi.single i (1 : ℕ))).mapH = (f i).mapH := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ ?_ i
    · rw [prodEndPow, prodEnd_mapH_succ]
      have h0 : ((f 0).iter (Pi.single (M := fun _ => ℕ) (0 : Fin (r + 1)) 1 0)).mapH =
          (f 0).mapH := by
        rw [Pi.single_eq_same, GComplex.Hom.iter_mapH, pow_one]
      have htail : (prodEnd (fun j : Fin r =>
          (f j.succ).iter (Pi.single (M := fun _ => ℕ) (0 : Fin (r + 1)) 1 j.succ))).mapH = 1 := by
        have hEq : (fun j : Fin r => (f j.succ).iter
            (Pi.single (M := fun _ => ℕ) (0 : Fin (r + 1)) 1 j.succ)) =
            (fun j : Fin r => (f j.succ).iter ((0 : Fin r → ℕ) j)) := by
          funext j
          exact congrArg (f j.succ).iter (Pi.single_eq_of_ne (Fin.succ_ne_zero j) (1 : ℕ))
        rw [hEq]
        exact prodEndPow_zero_mapH (fun j : Fin r => f j.succ)
      rw [h0, htail, mul_one]
    · intro j
      rw [prodEndPow, prodEnd_mapH_succ]
      have h0idx : Pi.single (M := fun _ : Fin (r + 1) => ℕ) j.succ 1 0 = 0 :=
        Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm (1 : ℕ)
      have h0 : ((f 0).iter (Pi.single (M := fun _ => ℕ) j.succ 1 0)).mapH = 1 := by
        rw [h0idx, GComplex.Hom.iter_mapH, pow_zero]
      have hEq : (fun l : Fin r => (f l.succ).iter
          (Pi.single (M := fun _ => ℕ) j.succ 1 l.succ)) =
          (fun l : Fin r => (f l.succ).iter (Pi.single (M := fun _ => ℕ) j 1 l)) := by
        funext l
        congr 1
        by_cases hlj : l = j
        · subst hlj; simp
        · rw [Pi.single_eq_of_ne (fun h => hlj (Fin.succ_injective _ h)), Pi.single_eq_of_ne hlj]
      rw [h0, one_mul, hEq]
      exact ih (fun l => f l.succ) j

/-- The constant-`1` multi-exponent agrees with `prodEnd` on cohomology. -/
theorem prodEndPow_one_mapH {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A) :
    (prodEndPow f (fun _ => (1 : ℕ))).mapH = (prodEnd f).mapH := by
  induction r with
  | zero => rw [prodEndPow, prodEnd_mapH_zero, prodEnd_mapH_zero]
  | succ r ih =>
    rw [prodEndPow, prodEnd_mapH_succ, prodEnd_mapH_succ]
    have h0 : ((f 0).iter 1).mapH = (f 0).mapH := by rw [GComplex.Hom.iter_mapH, pow_one]
    change ((f 0).iter 1).mapH * (prodEndPow (fun i => f i.succ) (fun _ => (1 : ℕ))).mapH = _
    rw [h0, ih (fun i => f i.succ)]

/-- Under pairwise commutativity, multi-exponent composites multiply by adding exponents. -/
theorem prodEndPow_add_mapH {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (hcomm : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) (e₁ e₂ : Fin r → ℕ) :
    (prodEndPow f (e₁ + e₂)).mapH = (prodEndPow f e₁).mapH * (prodEndPow f e₂).mapH := by
  induction r with
  | zero =>
    rw [prodEndPow, prodEnd_mapH_zero, prodEndPow, prodEnd_mapH_zero, prodEndPow,
      prodEnd_mapH_zero, mul_one]
  | succ r ih =>
    rw [prodEndPow, prodEnd_mapH_succ, prodEndPow, prodEnd_mapH_succ, prodEndPow,
      prodEnd_mapH_succ]
    have htail := ih (fun i => f i.succ) (fun i j => hcomm i.succ j.succ)
      (fun i => e₁ i.succ) (fun i => e₂ i.succ)
    change ((f 0).iter (e₁ 0 + e₂ 0)).mapH *
        (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ + e₂ i.succ)).mapH =
      ((f 0).iter (e₁ 0)).mapH * (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH *
        (((f 0).iter (e₂ 0)).mapH * (prodEndPow (fun i => f i.succ) (fun i => e₂ i.succ)).mapH)
    rw [show (fun i : Fin r => e₁ i.succ + e₂ i.succ) =
        (fun i => e₁ i.succ) + (fun i => e₂ i.succ) from rfl, htail]
    rw [GComplex.Hom.iter_mapH, GComplex.Hom.iter_mapH, GComplex.Hom.iter_mapH, pow_add]
    have hc : Commute ((f 0).mapH ^ e₂ 0)
        (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH := by
      have hc1 : Commute (f 0).mapH
          (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH := by
        refine mapH_comm_of_f_comm (prodEnd_comm_of_forall _ (f 0) fun i x => ?_)
        exact hom_iter_intertwine (f 0) (fun y => hcomm 0 i.succ y) (e₁ i.succ) x
      exact hc1.pow_left (e₂ 0)
    calc
      (f 0).mapH ^ e₁ 0 * (f 0).mapH ^ e₂ 0 *
          ((prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH *
            (prodEndPow (fun i => f i.succ) (fun i => e₂ i.succ)).mapH)
        = (f 0).mapH ^ e₁ 0 *
            (((f 0).mapH ^ e₂ 0 * (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH) *
              (prodEndPow (fun i => f i.succ) (fun i => e₂ i.succ)).mapH) := by
          simp only [mul_assoc]
      _ = (f 0).mapH ^ e₁ 0 *
            (((prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH * (f 0).mapH ^ e₂ 0) *
              (prodEndPow (fun i => f i.succ) (fun i => e₂ i.succ)).mapH) := by
          rw [hc.eq]
      _ = (f 0).mapH ^ e₁ 0 * (prodEndPow (fun i => f i.succ) (fun i => e₁ i.succ)).mapH *
            ((f 0).mapH ^ e₂ 0 * (prodEndPow (fun i => f i.succ) (fun i => e₂ i.succ)).mapH) := by
          simp only [mul_assoc]

/-- The constant-`n` multi-exponent equals `(prodEnd f).mapH ^ n`. -/
theorem prodEndPow_const_mapH {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (hcomm : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) (n : ℕ) :
    (prodEndPow f (fun _ => n)).mapH = (prodEnd f).mapH ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact prodEndPow_zero_mapH f
  | succ n ih =>
    have hEq : (fun _ : Fin r => n + 1) = (fun _ => n) + (fun _ => 1) := rfl
    rw [hEq, prodEndPow_add_mapH f hcomm, ih, prodEndPow_one_mapH f, pow_succ]

/-- Every multi-exponent composite lies in the submonoid generated by `{(f i).mapH}`. -/
theorem prodEndPow_mapH_mem_closure {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (e : Fin r → ℕ) :
    (prodEndPow f e).mapH ∈ Submonoid.closure (Set.range (fun i => (f i).mapH)) := by
  induction r with
  | zero =>
    rw [prodEndPow, prodEnd_mapH_zero]
    exact Submonoid.one_mem _
  | succ r ih =>
    rw [prodEndPow, prodEnd_mapH_succ, GComplex.Hom.iter_mapH]
    refine Submonoid.mul_mem _
      (Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self 0)) (e 0)) ?_
    have hsub : Submonoid.closure (Set.range (fun i : Fin r => (f i.succ).mapH)) ≤
        Submonoid.closure (Set.range (fun i : Fin (r + 1) => (f i).mapH)) := by
      refine Submonoid.closure_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    exact hsub (ih (fun i => f i.succ) (fun i => e i.succ))

/-- Elements of `Submonoid.closure (Set.range (fun i => (f i).mapH))` are precisely the
multi-exponent products `(prodEndPow f e).mapH`. -/
theorem mem_closure_range_mapH_iff {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (hcomm : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) (d : Module.End k A.H) :
    d ∈ Submonoid.closure (Set.range (fun i => (f i).mapH)) ↔
      ∃ e : Fin r → ℕ, d = (prodEndPow f e).mapH := by
  constructor
  · intro hd
    refine Submonoid.closure_induction
      (motive := fun x _ => ∃ e : Fin r → ℕ, x = (prodEndPow f e).mapH) ?_ ?_ ?_ hd
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i (1 : ℕ), (prodEndPow_single_mapH f i).symm⟩
    · exact ⟨0, (prodEndPow_zero_mapH f).symm⟩
    · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
      exact ⟨e₁ + e₂, (prodEndPow_add_mapH f hcomm e₁ e₂).symm⟩
  · rintro ⟨e, rfl⟩
    exact prodEndPow_mapH_mem_closure f e

/-- Every element `d` of the generated submonoid divides some power of `(prodEnd f).mapH` on both
sides within the generated submonoid. -/
theorem exists_complement_mul_eq_prodEnd_pow {A : GComplex k} {r : ℕ} (f : Fin r → GComplex.Hom A A)
    (hcomm : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) {d : Module.End k A.H}
    (hd : d ∈ Submonoid.closure (Set.range (fun i => (f i).mapH))) :
    ∃ c ∈ Submonoid.closure (Set.range (fun i => (f i).mapH)),
      ∃ n : ℕ, c * d = (prodEnd f).mapH ^ n ∧ d * c = (prodEnd f).mapH ^ n := by
  obtain ⟨e, rfl⟩ := (mem_closure_range_mapH_iff f hcomm d).1 hd
  let n : ℕ := Finset.univ.sup e
  let e' : Fin r → ℕ := fun i => n - e i
  have hle : ∀ i : Fin r, e i ≤ n := fun i => Finset.le_sup (Finset.mem_univ i)
  have h1 : e' + e = fun _ => n := by
    funext i
    exact Nat.sub_add_cancel (hle i)
  have h2 : e + e' = fun _ => n := by
    funext i
    exact Nat.add_sub_of_le (hle i)
  refine ⟨(prodEndPow f e').mapH, prodEndPow_mapH_mem_closure f e', n, ?_, ?_⟩
  · rw [← prodEndPow_add_mapH f hcomm e' e, h1, prodEndPow_const_mapH f hcomm n]
  · rw [← prodEndPow_add_mapH f hcomm e e', h2, prodEndPow_const_mapH f hcomm n]

/-! ### Commutative subalgebra and `IsLocalizedModule` for the product telescope -/

/-- Elements of `Algebra.adjoin R s` commute whenever the generators in `s` commute pairwise. -/
theorem adjoin_mul_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : Set A) (hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) :
    ∀ x ∈ Algebra.adjoin R s, ∀ y ∈ Algebra.adjoin R s, x * y = y * x := by
  have hgen : ∀ a ∈ s, ∀ y ∈ Algebra.adjoin R s, a * y = y * a := by
    intro a ha y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro b hb; exact hs a ha b hb
    · intro r; exact (Algebra.commutes r a).symm
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  intro x hx y hy
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro a ha; exact hgen a ha y hy
  · intro r; exact Algebra.commutes r y
  · intro u v _ _ hu hv; rw [add_mul, mul_add, hu, hv]
  · intro u v _ _ hu hv; rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

/-- A finite pairwise commuting family of bidegree-`(0,0)` chain endomorphisms of `A`. -/
structure CommEndFamily (A : GComplex k) (r : ℕ) where
  /-- The family of chain endomorphisms. -/
  endMap : Fin r → GComplex.Hom A A
  /-- Pairwise commutativity of the chain endomorphisms. -/
  comm : ∀ i j x, (endMap i).f ((endMap j).f x) = (endMap j).f ((endMap i).f x)

namespace CommEndFamily

variable {A : GComplex k} {r : ℕ} (F : CommEndFamily A r)

/-- The commutative `k`-subalgebra of `Module.End k A.H` generated by `{(F.endMap i).mapH}`. -/
def subalg : Subalgebra k (Module.End k A.H) :=
  Algebra.adjoin k (Set.range (fun i => (F.endMap i).mapH))

/-- Wrapper type for the commutative ring `F.subalg` of endomorphisms generated by `F`. -/
@[ext]
structure EndRing (F : CommEndFamily A r) where
  /-- The underlying element of the subalgebra `F.subalg`. -/
  val : F.subalg

instance : CommRing (EndRing F) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := EndRing.ext (add_assoc a.val b.val c.val)
  zero_add a := EndRing.ext (zero_add a.val)
  add_zero a := EndRing.ext (add_zero a.val)
  nsmul_zero a := EndRing.ext (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := EndRing.ext (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := EndRing.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := EndRing.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := EndRing.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := EndRing.ext (neg_add_cancel a.val)
  add_comm a b := EndRing.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := EndRing.ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := EndRing.ext (mul_assoc a.val b.val c.val)
  one_mul a := EndRing.ext (one_mul a.val)
  mul_one a := EndRing.ext (mul_one a.val)
  zero_mul a := EndRing.ext (zero_mul a.val)
  mul_zero a := EndRing.ext (mul_zero a.val)
  left_distrib a b c := EndRing.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := EndRing.ext (right_distrib a.val b.val c.val)
  npow_zero a := EndRing.ext (Monoid.npow_zero a.val)
  npow_succ n a := EndRing.ext (Monoid.npow_succ n a.val)
  natCast_zero := EndRing.ext Nat.cast_zero
  natCast_succ n := EndRing.ext (Nat.cast_succ n)
  intCast_ofNat n := EndRing.ext (Int.cast_natCast n)
  intCast_negSucc n := EndRing.ext (Int.cast_negSucc n)
  mul_comm a b := EndRing.ext <| Subtype.ext <| adjoin_mul_comm
    (Set.range (fun i => (F.endMap i).mapH))
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact (mapH_comm_of_f_comm (F.comm i j)).eq)
    a.val.val a.val.property b.val.val b.val.property

/-- The canonical ring homomorphism from `EndRing F` into `Module.End k A.H`. -/
def toEndHom : EndRing F →+* Module.End k A.H where
  toFun a := a.val.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The `i`-th generator inside `EndRing F`. -/
def gen (i : Fin r) : EndRing F :=
  ⟨⟨(F.endMap i).mapH, Algebra.subset_adjoin ⟨i, rfl⟩⟩⟩

/-- The submonoid of `EndRing F` generated by the family `F`. -/
def submonoid : Submonoid (EndRing F) :=
  Submonoid.closure (Set.range F.gen)

/-- The product endomorphism `(prodEnd F.endMap).mapH` as an element of `EndRing F`. -/
def prodElem : EndRing F :=
  ⟨⟨(prodEnd F.endMap).mapH, by
    rw [← prodEndPow_one_mapH]
    exact Submonoid.closure_le.2
      (fun x hx => Algebra.subset_adjoin hx)
      (prodEndPow_mapH_mem_closure F.endMap (fun _ => 1))⟩⟩

/-- A multi-exponent product `∏ i, F.gen i ^ e i` in `EndRing F` maps to
`(prodEndPow F.endMap e).mapH` as an endomorphism of `A.H`. -/
theorem finsetProd_gen_pow_val (e : Fin r → ℕ) :
    F.toEndHom (∏ i : Fin r, F.gen i ^ e i) = (prodEndPow F.endMap e).mapH := by
  have haux : ∀ {m : ℕ} (f : Fin m → GComplex.Hom A A)
      (hc : ∀ i j x, (f i).f ((f j).f x) = (f j).f ((f i).f x)) (e : Fin m → ℕ),
      (CommEndFamily.mk f hc).toEndHom
        (∏ i : Fin m, (CommEndFamily.mk f hc).gen i ^ e i) =
        (prodEndPow f e).mapH := by
    intro m
    induction m with
    | zero =>
      intro f hc e
      rw [Finset.univ_eq_empty, Finset.prod_empty, map_one, prodEndPow, prodEnd_mapH_zero]
    | succ m ih =>
      intro f hc e
      rw [Fin.prod_univ_succ, map_mul, map_pow, prodEndPow, prodEnd_mapH_succ,
        GComplex.Hom.iter_mapH]
      congr 1
      let Ftail : CommEndFamily A m := ⟨fun i => f i.succ, fun i j => hc i.succ j.succ⟩
      let incl : EndRing Ftail →+* EndRing (CommEndFamily.mk f hc) :=
        { toFun := fun a => ⟨Subalgebra.inclusion
            (Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)) a.val⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hcomp : ∀ a : EndRing Ftail, (CommEndFamily.mk f hc).toEndHom (incl a) =
          Ftail.toEndHom a := fun _ => rfl
      change _ = (prodEndPow (fun i => f i.succ) (fun i => e i.succ)).mapH
      rw [← ih (fun i => f i.succ) (fun i j => hc i.succ j.succ) (fun i => e i.succ)]
      rw [← hcomp, map_prod incl]
      congr 1
  exact haux F.endMap F.comm e

/-- `F.prodElem` belongs to `F.submonoid`. -/
theorem prodElem_mem_submonoid : F.prodElem ∈ F.submonoid := by
  have h1 : F.prodElem = ∏ i : Fin r, F.gen i ^ (1 : ℕ) := by
    apply EndRing.ext
    apply Subtype.ext
    change (prodEnd F.endMap).mapH = F.toEndHom (∏ i : Fin r, F.gen i ^ (1 : ℕ))
    rw [F.finsetProd_gen_pow_val (fun _ => 1), prodEndPow_one_mapH]
  rw [h1]
  exact Submonoid.prod_mem F.submonoid fun i _ =>
    Submonoid.pow_mem F.submonoid (Submonoid.subset_closure ⟨i, rfl⟩) 1

/-- The image of `F.submonoid` in `Module.End k A.H` is precisely
`Submonoid.closure (Set.range (fun i => (F.endMap i).mapH))`. -/
theorem submonoid_map_eq :
    F.submonoid.map F.toEndHom.toMonoidHom =
      Submonoid.closure (Set.range (fun i => (F.endMap i).mapH)) := by
  rw [submonoid, MonoidHom.map_mclosure]
  congr 1
  ext x
  simp [toEndHom, gen]

/-- Wrapper for `A.H` equipped with its `EndRing F`-module structure. -/
@[ext]
structure BaseMod (F : CommEndFamily A r) where
  /-- The underlying cohomology class in `A.H`. -/
  val : A.H

instance : AddCommGroup (BaseMod F) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := BaseMod.ext (add_assoc x.val y.val z.val)
  zero_add x := BaseMod.ext (zero_add x.val)
  add_zero x := BaseMod.ext (add_zero x.val)
  nsmul_zero x := BaseMod.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := BaseMod.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := BaseMod.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := BaseMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := BaseMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := BaseMod.ext (neg_add_cancel x.val)
  add_comm x y := BaseMod.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := BaseMod.ext (sub_eq_add_neg x.val y.val)

instance : Module (EndRing F) (BaseMod F) where
  smul a x := ⟨F.toEndHom a x.val⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero a := BaseMod.ext (map_zero (F.toEndHom a))
  smul_add a x y := BaseMod.ext (map_add (F.toEndHom a) x.val y.val)
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- The induced chain endomorphism of `endTelescope (prodEnd F.endMap)` coming from `F.endMap i`. -/
def prodTelescopeEnd (i : Fin r) :
    GComplex.Hom (endTelescope (prodEnd F.endMap)).colimit
      (endTelescope (prodEnd F.endMap)).colimit :=
  telescopeMap (F.endMap i) (prodEnd_comm_self F.endMap F.comm i)

/-- Every endomorphism of `A.H` commuting with `(prodEnd F.endMap).mapH` induces a canonical
endomorphism of `(endTelescope (prodEnd F.endMap)).colimit.H` acting stagewise. -/
def telescopeActOfComm (ψ : Module.End k A.H)
    (hψ : Commute ψ (prodEnd F.endMap).mapH) :
    Module.End k (endTelescope (prodEnd F.endMap)).colimit.H :=
  let P := endTelescope (prodEnd F.endMap)
  let e := LinearEquiv.ofBijective P.cohomologyMap P.cohomologyMap_bijective
  let step := fun i j (h : i ≤ j) => (P.transition i j h).mapH
  let lifted : Module.DirectLimit (fun i => (P.stage i).H) step →ₗ[k] P.colimit.H :=
    Module.DirectLimit.lift k ℕ (fun i => (P.stage i).H) step
      (fun i => (telescopeIncl (prodEnd F.endMap) i).mapH ∘ₗ ψ)
      fun i j h (ξ : A.H) => by
        change (telescopeIncl (prodEnd F.endMap) j).mapH
            (ψ (((prodEnd F.endMap).iter (j - i)).mapH ξ)) =
          (telescopeIncl (prodEnd F.endMap) i).mapH (ψ ξ)
        rw [GComplex.Hom.iter_mapH]
        have hc : ψ (((prodEnd F.endMap).mapH ^ (j - i)) ξ) =
            ((prodEnd F.endMap).mapH ^ (j - i)) (ψ ξ) :=
          LinearMap.congr_fun (hψ.pow_right (j - i)).eq ξ
        rw [hc]
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [Nat.add_sub_cancel_left, telescopeIncl_mapH_iter]
  lifted ∘ₗ e.symm.toLinearMap

theorem telescopeActOfComm_incl (ψ : Module.End k A.H)
    (hψ : Commute ψ (prodEnd F.endMap).mapH) (i : ℕ) (ξ : A.H) :
    F.telescopeActOfComm ψ hψ ((telescopeIncl (prodEnd F.endMap) i).mapH ξ) =
      (telescopeIncl (prodEnd F.endMap) i).mapH (ψ ξ) := by
  let P := endTelescope (prodEnd F.endMap)
  let e := LinearEquiv.ofBijective P.cohomologyMap P.cohomologyMap_bijective
  let step := fun i j (h : i ≤ j) => (P.transition i j h).mapH
  have hof : e.symm ((telescopeIncl (prodEnd F.endMap) i).mapH ξ) =
      Module.DirectLimit.of k ℕ (fun i => (P.stage i).H) step i ξ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (P.cohomologyMap_of i ξ).symm
  unfold telescopeActOfComm
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [show (LinearEquiv.ofBijective P.cohomologyMap P.cohomologyMap_bijective).symm
      ((telescopeIncl (prodEnd F.endMap) i).mapH ξ) =
      Module.DirectLimit.of k ℕ (fun i => (P.stage i).H) step i ξ from hof]
  exact Module.DirectLimit.lift_of _ _ _

/-- The action of `a : EndRing F` on `(endTelescope (prodEnd F.endMap)).colimit.H`. -/
def telescopeAct (a : EndRing F) :
    Module.End k (endTelescope (prodEnd F.endMap)).colimit.H :=
  F.telescopeActOfComm (F.toEndHom a) (by
    change F.toEndHom a * F.toEndHom F.prodElem = F.toEndHom F.prodElem * F.toEndHom a
    rw [← map_mul, ← map_mul, mul_comm])

theorem telescopeAct_incl (a : EndRing F) (i : ℕ) (ξ : A.H) :
    F.telescopeAct a ((telescopeIncl (prodEnd F.endMap) i).mapH ξ) =
      (telescopeIncl (prodEnd F.endMap) i).mapH (F.toEndHom a ξ) :=
  F.telescopeActOfComm_incl (F.toEndHom a) _ i ξ

/-- On generators `F.gen i`, `F.telescopeAct` agrees with `(F.prodTelescopeEnd i).mapH`. -/
theorem telescopeAct_gen (i : Fin r) :
    F.telescopeAct (F.gen i) = (F.prodTelescopeEnd i).mapH := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl, prodTelescopeEnd, telescopeMap_mapH_incl]
  rfl

/-- On `F.prodElem`, `F.telescopeAct` agrees with `(telescopeEnd (prodEnd F.endMap)).mapH`. -/
theorem telescopeAct_prodElem :
    F.telescopeAct F.prodElem = (telescopeEnd (prodEnd F.endMap)).mapH := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl, telescopeEnd_mapH_incl]
  rfl

theorem telescopeAct_one : F.telescopeAct 1 = 1 := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl]
  rfl

theorem telescopeAct_mul (a b : EndRing F) :
    F.telescopeAct (a * b) = F.telescopeAct a * F.telescopeAct b := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl]
  change (telescopeIncl (prodEnd F.endMap) m).mapH (F.toEndHom a (F.toEndHom b ξ)) =
    F.telescopeAct a (F.telescopeAct b ((telescopeIncl (prodEnd F.endMap) m).mapH ξ))
  rw [F.telescopeAct_incl, F.telescopeAct_incl]

theorem telescopeAct_zero : F.telescopeAct 0 = 0 := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl]
  change (telescopeIncl (prodEnd F.endMap) m).mapH 0 = 0
  exact map_zero _

theorem telescopeAct_add (a b : EndRing F) :
    F.telescopeAct (a + b) = F.telescopeAct a + F.telescopeAct b := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl]
  change (telescopeIncl (prodEnd F.endMap) m).mapH (F.toEndHom a ξ + F.toEndHom b ξ) =
    F.telescopeAct a ((telescopeIncl (prodEnd F.endMap) m).mapH ξ) +
      F.telescopeAct b ((telescopeIncl (prodEnd F.endMap) m).mapH ξ)
  rw [map_add, F.telescopeAct_incl, F.telescopeAct_incl]

theorem telescopeAct_pow (a : EndRing F) (n : ℕ) :
    F.telescopeAct (a ^ n) = F.telescopeAct a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact F.telescopeAct_one
  | succ n ih => rw [pow_succ, pow_succ, F.telescopeAct_mul, ih]

/-- Wrapper for `(endTelescope (prodEnd F.endMap)).colimit.H` equipped with its
`EndRing F`-module structure. -/
@[ext]
structure TelescopeMod (F : CommEndFamily A r) where
  /-- The underlying cohomology class in `(endTelescope (prodEnd F.endMap)).colimit.H`. -/
  val : (endTelescope (prodEnd F.endMap)).colimit.H

instance : AddCommGroup (TelescopeMod F) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := TelescopeMod.ext (add_assoc x.val y.val z.val)
  zero_add x := TelescopeMod.ext (zero_add x.val)
  add_zero x := TelescopeMod.ext (add_zero x.val)
  nsmul_zero x := TelescopeMod.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := TelescopeMod.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := TelescopeMod.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := TelescopeMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := TelescopeMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := TelescopeMod.ext (neg_add_cancel x.val)
  add_comm x y := TelescopeMod.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := TelescopeMod.ext (sub_eq_add_neg x.val y.val)

instance : Module (EndRing F) (TelescopeMod F) where
  smul a x := ⟨F.telescopeAct a x.val⟩
  one_smul x := TelescopeMod.ext <| by
    change F.telescopeAct 1 x.val = x.val
    rw [F.telescopeAct_one]; rfl
  mul_smul a b x := TelescopeMod.ext <| by
    change F.telescopeAct (a * b) x.val = F.telescopeAct a (F.telescopeAct b x.val)
    rw [F.telescopeAct_mul]; rfl
  smul_zero a := TelescopeMod.ext (map_zero (F.telescopeAct a))
  smul_add a x y := TelescopeMod.ext (map_add (F.telescopeAct a) x.val y.val)
  add_smul a b x := TelescopeMod.ext <| by
    change F.telescopeAct (a + b) x.val = F.telescopeAct a x.val + F.telescopeAct b x.val
    rw [F.telescopeAct_add]; rfl
  zero_smul x := TelescopeMod.ext <| by
    change F.telescopeAct 0 x.val = 0
    rw [F.telescopeAct_zero]; rfl

/-- Stage-zero insertion into the product telescope, as an `EndRing F`-linear map. -/
def prodTelescopeFractionMap : BaseMod F →ₗ[EndRing F] TelescopeMod F where
  toFun x := ⟨(telescopeIncl (prodEnd F.endMap) 0).mapH x.val⟩
  map_add' x y := TelescopeMod.ext (map_add (telescopeIncl (prodEnd F.endMap) 0).mapH x.val y.val)
  map_smul' a x := TelescopeMod.ext (F.telescopeAct_incl a 0 x.val).symm

/-- **Multi-endomorphism product telescope localization** (F l.3155–3179):
`(endTelescope (prodEnd F.endMap)).colimit.H` is canonically the localization of `A.H` at the
entire submonoid generated by `{(F.endMap i).mapH}`. -/
theorem isLocalizedModule_prodTelescope :
    IsLocalizedModule F.submonoid F.prodTelescopeFractionMap where
  map_units := by
    rintro ⟨s, hs⟩
    have hs' : F.toEndHom s ∈ Submonoid.closure (Set.range (fun i => (F.endMap i).mapH)) := by
      rw [← F.submonoid_map_eq]
      exact ⟨s, hs, rfl⟩
    obtain ⟨cval, hcval, n, hcs, hsc⟩ :=
      exists_complement_mul_eq_prodEnd_pow F.endMap F.comm hs'
    have hc_mem : cval ∈ F.subalg :=
      Submonoid.closure_le.2 (fun x hx => Algebra.subset_adjoin hx) hcval
    let c : EndRing F := ⟨⟨cval, hc_mem⟩⟩
    have hmul : c * s = F.prodElem ^ n := EndRing.ext (Subtype.ext hcs)
    have hmul' : s * c = F.prodElem ^ n := EndRing.ext (Subtype.ext hsc)
    have hbij_pow : Function.Bijective (F.telescopeAct (F.prodElem ^ n)) := by
      rw [F.telescopeAct_pow, F.telescopeAct_prodElem]
      have hb := (telescopeEnd_mapH_bijective (prodEnd F.endMap)).iterate n
      rwa [← FunLike.coe_pow_eq_iterate] at hb
    rw [Module.End.isUnit_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply TelescopeMod.ext
      apply hbij_pow.1
      rw [← hmul, F.telescopeAct_mul]
      exact congrArg (fun z : TelescopeMod F => F.telescopeAct c z.val) hxy
    · intro y
      obtain ⟨z, hz⟩ := hbij_pow.2 y.val
      refine ⟨⟨F.telescopeAct c z⟩, TelescopeMod.ext ?_⟩
      change (F.telescopeAct s * F.telescopeAct c) z = y.val
      rw [← F.telescopeAct_mul, hmul', hz]
  surj y := by
    obtain ⟨n, ξ, hξ⟩ := telescope_exists_fraction (prodEnd F.endMap) y.val
    refine ⟨⟨⟨ξ⟩, ⟨F.prodElem ^ n, Submonoid.pow_mem F.submonoid F.prodElem_mem_submonoid n⟩⟩,
      TelescopeMod.ext ?_⟩
    change F.telescopeAct (F.prodElem ^ n) y.val = (telescopeIncl (prodEnd F.endMap) 0).mapH ξ
    rw [F.telescopeAct_pow, F.telescopeAct_prodElem, hξ]
  exists_of_eq {x₁ x₂} h := by
    have hval : (telescopeIncl (prodEnd F.endMap) 0).mapH x₁.val =
        (telescopeIncl (prodEnd F.endMap) 0).mapH x₂.val :=
      congrArg TelescopeMod.val h
    have h0 : (telescopeIncl (prodEnd F.endMap) 0).mapH (x₁.val - x₂.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hval
    obtain ⟨n, hn⟩ := (telescopeIncl_mapH_eq_zero_iff (prodEnd F.endMap) 0 (x₁.val - x₂.val)).1 h0
    refine ⟨⟨F.prodElem ^ n, Submonoid.pow_mem F.submonoid F.prodElem_mem_submonoid n⟩,
      BaseMod.ext ?_⟩
    change ((prodEnd F.endMap).mapH ^ n) x₁.val = ((prodEnd F.endMap).mapH ^ n) x₂.val
    rw [← sub_eq_zero, ← map_sub]
    exact hn

/-- The canonical `EndRing F`-linear equivalence between `LocalizedModule F.submonoid (BaseMod F)`
and the product telescope cohomology `TelescopeMod F`. -/
def prodTelescopeLocalizedEquiv :
    LocalizedModule F.submonoid (BaseMod F) ≃ₗ[EndRing F] TelescopeMod F :=
  have := F.isLocalizedModule_prodTelescope
  IsLocalizedModule.iso F.submonoid F.prodTelescopeFractionMap

/-- On telescope cohomology, every multi-exponent product `∏ i, (F.prodTelescopeEnd i).mapH ^ e i`
agrees with `F.telescopeAct (∏ i, F.gen i ^ e i)`. -/
theorem prodTelescope_prodEndPow_eq_act (e : Fin r → ℕ) :
    (prodEndPow F.prodTelescopeEnd e).mapH = F.telescopeAct (∏ i : Fin r, F.gen i ^ e i) := by
  refine LinearMap.ext fun η => ?_
  obtain ⟨m, ξ, rfl⟩ := exists_telescopeIncl_mapH (prodEnd F.endMap) η
  rw [F.telescopeAct_incl, F.finsetProd_gen_pow_val]
  have hinter : ∀ x, (telescopeIncl (prodEnd F.endMap) m).f ((prodEndPow F.endMap e).f x) =
      (prodEndPow F.prodTelescopeEnd e).f ((telescopeIncl (prodEnd F.endMap) m).f x) :=
    fun x => prodEndPow_intertwine F.endMap F.prodTelescopeEnd
      (telescopeIncl (prodEnd F.endMap) m)
      (fun i y => (telescopeMap_incl (F.endMap i) (prodEnd_comm_self F.endMap F.comm i) m y).symm)
      e x
  rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
  exact (GComplex.Hom.mapH_congr hinter ξ).symm

/-- Every multi-exponent product acts bijectively on the product telescope cohomology. -/
theorem prodTelescope_prodEndPow_bijective (e : Fin r → ℕ) :
    Function.Bijective (prodEndPow F.prodTelescopeEnd e).mapH := by
  rw [F.prodTelescope_prodEndPow_eq_act e]
  have hmem : (∏ i : Fin r, F.gen i ^ e i) ∈ F.submonoid :=
    Submonoid.prod_mem F.submonoid fun i _ =>
      Submonoid.pow_mem F.submonoid (Submonoid.subset_closure ⟨i, rfl⟩) (e i)
  have hbij := (Module.End.isUnit_iff _).1
    (F.isLocalizedModule_prodTelescope.map_units ⟨_, hmem⟩)
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · exact congrArg TelescopeMod.val (hbij.1 (TelescopeMod.ext hxy))
  · obtain ⟨z, hz⟩ := hbij.2 ⟨y⟩
    exact ⟨z.val, congrArg TelescopeMod.val hz⟩

/-- Every class in `(endTelescope (prodEnd F.endMap)).colimit.H` is cleared to stage zero by a
multi-exponent product `∏ i, (F.prodTelescopeEnd i).mapH ^ e i`. -/
theorem prodTelescope_exists_fraction (η : (endTelescope (prodEnd F.endMap)).colimit.H) :
    ∃ (e : Fin r → ℕ) (ξ : A.H),
      (prodEndPow F.prodTelescopeEnd e).mapH η =
        (telescopeIncl (prodEnd F.endMap) 0).mapH ξ := by
  obtain ⟨n, ξ, hξ⟩ := telescope_exists_fraction (prodEnd F.endMap) η
  refine ⟨fun _ => n, ξ, ?_⟩
  rw [F.prodTelescope_prodEndPow_eq_act]
  have hEq : (∏ i : Fin r, F.gen i ^ n) = F.prodElem ^ n := by
    apply EndRing.ext
    apply Subtype.ext
    change F.toEndHom (∏ i : Fin r, F.gen i ^ n) = (prodEnd F.endMap).mapH ^ n
    rw [F.finsetProd_gen_pow_val, prodEndPow_const_mapH F.endMap F.comm n]
  rw [hEq, F.telescopeAct_pow, F.telescopeAct_prodElem, hξ]

/-- For every numerator `ξ : A.H` and multi-exponent `e : Fin r → ℕ`, there exists a unique
fraction `η` in the product telescope satisfying `(∏ i, f_i^{e i}) η = incl₀ ξ`. -/
theorem prodTelescope_existsUnique_fraction (e : Fin r → ℕ) (ξ : A.H) :
    ∃! η : (endTelescope (prodEnd F.endMap)).colimit.H,
      (prodEndPow F.prodTelescopeEnd e).mapH η =
        (telescopeIncl (prodEnd F.endMap) 0).mapH ξ :=
  (F.prodTelescope_prodEndPow_bijective e).existsUnique _

/-- A cohomology class vanishes in the product telescope iff it is killed by some element of the
generated submonoid `Submonoid.closure (Set.range (fun i => (F.endMap i).mapH))`. -/
theorem prodTelescope_incl_eq_zero_iff_closure (ξ : A.H) :
    (telescopeIncl (prodEnd F.endMap) 0).mapH ξ = 0 ↔
      ∃ d ∈ Submonoid.closure (Set.range (fun i => (F.endMap i).mapH)), d ξ = 0 := by
  rw [telescopeIncl_mapH_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(prodEnd F.endMap).mapH ^ n, ?_, hn⟩
    rw [← prodEndPow_const_mapH F.endMap F.comm n]
    exact prodEndPow_mapH_mem_closure F.endMap (fun _ => n)
  · rintro ⟨d, hd, hξ⟩
    obtain ⟨c, _, n, hcd, _⟩ := exists_complement_mul_eq_prodEnd_pow F.endMap F.comm hd
    refine ⟨n, ?_⟩
    rw [← hcd, mul_apply_eq_comp, hξ, map_zero]

/-- A cohomology class vanishes in the product telescope iff it is killed by some finite product
`(prodEndPow F.endMap e).mapH`. -/
theorem prodTelescope_incl_eq_zero_iff_prodPow (ξ : A.H) :
    (telescopeIncl (prodEnd F.endMap) 0).mapH ξ = 0 ↔
      ∃ e : Fin r → ℕ, (prodEndPow F.endMap e).mapH ξ = 0 := by
  rw [F.prodTelescope_incl_eq_zero_iff_closure]
  constructor
  · rintro ⟨d, hd, hξ⟩
    obtain ⟨e, rfl⟩ := (mem_closure_range_mapH_iff F.endMap F.comm d).1 hd
    exact ⟨e, hξ⟩
  · rintro ⟨e, hξ⟩
    exact ⟨(prodEndPow F.endMap e).mapH, prodEndPow_mapH_mem_closure F.endMap e, hξ⟩

end CommEndFamily

end ProductTelescope

/-! ## Section 2: Completed Verdier quotient Hom ↔ `LocalizedModule` equivalence -/

section CompletedVerdierLocalization

/-- Elements of `Subring.closure s` commute whenever the generators in `s` commute pairwise. -/
theorem subring_closure_mul_comm {R : Type*} [Ring R] (s : Set R)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) :
    ∀ x ∈ Subring.closure s, ∀ y ∈ Subring.closure s, x * y = y * x := by
  have hgen : ∀ a ∈ s, ∀ y ∈ Subring.closure s, a * y = y * a := by
    intro a ha y hy
    refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hy
    · intro b hb; exact hs a ha b hb
    · rw [mul_zero, zero_mul]
    · rw [mul_one, one_mul]
    · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
    · intro u _ hu; rw [mul_neg, neg_mul, hu]
    · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  intro x hx y hy
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro a ha; exact hgen a ha y hy
  · rw [zero_mul, mul_zero]
  · rw [one_mul, mul_one]
  · intro u v _ _ hu hv; rw [add_mul, mul_add, hu, hv]
  · intro u _ hu; rw [neg_mul, mul_neg, hu]
  · intro u v _ _ hu hv; rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

/-- Elements of `Submonoid.closure s` commute whenever the generators in `s` commute pairwise. -/
theorem submonoid_closure_mul_comm {M : Type*} [Monoid M] (s : Set M)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) :
    ∀ x ∈ Submonoid.closure s, ∀ y ∈ Submonoid.closure s, x * y = y * x := by
  have hgen : ∀ a ∈ s, ∀ y ∈ Submonoid.closure s, a * y = y * a := by
    intro a ha y hy
    refine Submonoid.closure_induction ?_ ?_ ?_ hy
    · intro b hb; exact hs a ha b hb
    · rw [mul_one, one_mul]
    · intro u v _ _ hu hv; rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
  intro x hx y hy
  refine Submonoid.closure_induction ?_ ?_ ?_ hx
  · intro a ha; exact hgen a ha y hy
  · rw [one_mul, mul_one]
  · intro u v _ _ hu hv; rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]

/-- A commutative submonoid of `End B` in a preadditive category. -/
structure CommEndSubmonoid {C : Type*} [Category* C] [Preadditive C] (B : C) where
  /-- The underlying submonoid of `End B`. -/
  submonoid : Submonoid (End B)
  /-- Pairwise commutativity of elements of the submonoid. -/
  comm : ∀ d₁ d₂ : submonoid, d₁ * d₂ = d₂ * d₁

/-- Construct a `CommEndSubmonoid` from a pairwise commuting family of endomorphisms. -/
def commEndSubmonoidOfRange {C : Type*} [Category* C] [Preadditive C] {B : C} {I : Type*}
    (v : I → End B) (hv : ∀ i j, v i * v j = v j * v i) : CommEndSubmonoid B where
  submonoid := Submonoid.closure (Set.range v)
  comm d₁ d₂ := Subtype.ext <| submonoid_closure_mul_comm (Set.range v)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hv i j)
    d₁.val d₁.property d₂.val d₂.property

namespace CommEndSubmonoid

variable {C : Type*} [Category* C] [Preadditive C] {B : C} (D : CommEndSubmonoid B)

/-- The commutative subring of `End B` generated by `D.submonoid`. -/
def subring : Subring (End B) :=
  Subring.closure (D.submonoid : Set (End B))

/-- Wrapper type for the commutative subring of `End B` generated by `D.submonoid`. -/
@[ext]
structure EndSubring {B : C} (D : CommEndSubmonoid B) where
  /-- The underlying element of `D.subring`. -/
  val : D.subring

instance : CommRing (EndSubring D) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  mul a b := ⟨a.val * b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  npow n a := ⟨a.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := EndSubring.ext (add_assoc a.val b.val c.val)
  zero_add a := EndSubring.ext (zero_add a.val)
  add_zero a := EndSubring.ext (add_zero a.val)
  nsmul_zero a := EndSubring.ext (AddMonoid.nsmul_zero a.val)
  nsmul_succ n a := EndSubring.ext (AddMonoid.nsmul_succ n a.val)
  zsmul_zero' a := EndSubring.ext (SubNegMonoid.zsmul_zero' a.val)
  zsmul_succ' n a := EndSubring.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := EndSubring.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := EndSubring.ext (neg_add_cancel a.val)
  add_comm a b := EndSubring.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := EndSubring.ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := EndSubring.ext (mul_assoc a.val b.val c.val)
  one_mul a := EndSubring.ext (one_mul a.val)
  mul_one a := EndSubring.ext (mul_one a.val)
  zero_mul a := EndSubring.ext (zero_mul a.val)
  mul_zero a := EndSubring.ext (mul_zero a.val)
  left_distrib a b c := EndSubring.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := EndSubring.ext (right_distrib a.val b.val c.val)
  npow_zero a := EndSubring.ext (Monoid.npow_zero a.val)
  npow_succ n a := EndSubring.ext (Monoid.npow_succ n a.val)
  natCast_zero := EndSubring.ext Nat.cast_zero
  natCast_succ n := EndSubring.ext (Nat.cast_succ n)
  intCast_ofNat n := EndSubring.ext (Int.cast_natCast n)
  intCast_negSucc n := EndSubring.ext (Int.cast_negSucc n)
  mul_comm a b := EndSubring.ext <| Subtype.ext <| subring_closure_mul_comm
    (D.submonoid : Set (End B))
    (fun x hx y hy => congrArg Subtype.val (D.comm ⟨x, hx⟩ ⟨y, hy⟩))
    a.val.val a.val.property b.val.val b.val.property

/-- The denominator submonoid `D` sitting inside `EndSubring D`. -/
def denom : Submonoid (EndSubring D) where
  carrier := { r : EndSubring D | r.val.val ∈ D.submonoid }
  one_mem' := D.submonoid.one_mem
  mul_mem' ha hb := D.submonoid.mul_mem ha hb

/-- Embed an element of `D.submonoid` into `D.denom`. -/
def toDenom (d : D.submonoid) : D.denom :=
  ⟨⟨⟨d.val, Subring.subset_closure d.property⟩⟩, d.property⟩

end CommEndSubmonoid

section TargetModules

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `A ⟶ B` equipped with its left `CommEndSubmonoid.EndSubring D`-module structure via
postcomposition. -/
@[ext]
structure TargetHom {B : C} (D : CommEndSubmonoid B) (A : C) where
  /-- The underlying morphism `A ⟶ B`. -/
  val : A ⟶ B

instance {B : C} (D : CommEndSubmonoid B) (A : C) : AddCommGroup (TargetHom D A) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := TargetHom.ext (add_assoc x.val y.val z.val)
  zero_add x := TargetHom.ext (zero_add x.val)
  add_zero x := TargetHom.ext (add_zero x.val)
  nsmul_zero x := TargetHom.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := TargetHom.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := TargetHom.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := TargetHom.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := TargetHom.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := TargetHom.ext (neg_add_cancel x.val)
  add_comm x y := TargetHom.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := TargetHom.ext (sub_eq_add_neg x.val y.val)

instance {B : C} (D : CommEndSubmonoid B) (A : C) :
    Module (CommEndSubmonoid.EndSubring D) (TargetHom D A) where
  smul r x := ⟨x.val ≫ r.val.val.asHom⟩
  one_smul x := TargetHom.ext (Category.comp_id x.val)
  mul_smul r s x := TargetHom.ext <| by
    change x.val ≫ (r.val.val * s.val.val).asHom = (x.val ≫ s.val.val.asHom) ≫ r.val.val.asHom
    rw [End.mul_asHom, ← Category.assoc]
  smul_zero _ := TargetHom.ext Limits.zero_comp
  smul_add _ _ _ := TargetHom.ext (Preadditive.add_comp _ _ _ _ _ _)
  add_smul _ _ _ := TargetHom.ext (Preadditive.comp_add _ _ _ _ _ _)
  zero_smul _ := TargetHom.ext Limits.comp_zero

/-- `(toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B` equipped with its left
`CommEndSubmonoid.EndSubring D`-module structure via postcomposition. -/
@[ext]
structure QuotientTargetHom (P : ObjectProperty C) {B : C} (D : CommEndSubmonoid B) (A : C) where
  /-- The underlying morphism in `completedQuotient P`. -/
  val : (toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B

instance [IsTriangulated C] (P : ObjectProperty C) {B : C} (D : CommEndSubmonoid B) (A : C) :
    AddCommGroup (QuotientTargetHom P D A) where
  zero := ⟨0⟩
  add f g := ⟨f.val + g.val⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc f g h := QuotientTargetHom.ext (add_assoc f.val g.val h.val)
  zero_add f := QuotientTargetHom.ext (zero_add f.val)
  add_zero f := QuotientTargetHom.ext (add_zero f.val)
  nsmul_zero f := QuotientTargetHom.ext (AddMonoid.nsmul_zero f.val)
  nsmul_succ n f := QuotientTargetHom.ext (AddMonoid.nsmul_succ n f.val)
  zsmul_zero' f := QuotientTargetHom.ext (SubNegMonoid.zsmul_zero' f.val)
  zsmul_succ' n f := QuotientTargetHom.ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := QuotientTargetHom.ext (SubNegMonoid.zsmul_neg' n f.val)
  neg_add_cancel f := QuotientTargetHom.ext (neg_add_cancel f.val)
  add_comm f g := QuotientTargetHom.ext (add_comm f.val g.val)
  sub_eq_add_neg f g := QuotientTargetHom.ext (sub_eq_add_neg f.val g.val)

instance [IsTriangulated C] (P : ObjectProperty C) {B : C} (D : CommEndSubmonoid B) (A : C) :
    Module (CommEndSubmonoid.EndSubring D) (QuotientTargetHom P D A) where
  smul r f := ⟨f.val ≫ (toCompletedQuotient P).map r.val.val.asHom⟩
  one_smul f := QuotientTargetHom.ext <| by
    change f.val ≫ (toCompletedQuotient P).map (𝟙 B) = f.val
    rw [(toCompletedQuotient P).map_id, Category.comp_id]
  mul_smul r s f := QuotientTargetHom.ext <| by
    change f.val ≫ (toCompletedQuotient P).map (r.val.val * s.val.val).asHom =
      (f.val ≫ (toCompletedQuotient P).map s.val.val.asHom) ≫
        (toCompletedQuotient P).map r.val.val.asHom
    rw [End.mul_asHom, (toCompletedQuotient P).map_comp, ← Category.assoc]
  smul_zero _ := QuotientTargetHom.ext Limits.zero_comp
  smul_add _ _ _ := QuotientTargetHom.ext (Preadditive.add_comp _ _ _ _ _ _)
  add_smul r s f := QuotientTargetHom.ext <| by
    change f.val ≫ (toCompletedQuotient P).map (r.val.val.asHom + s.val.val.asHom) = _
    rw [(toCompletedQuotient P).map_add, Preadditive.comp_add]
    rfl
  zero_smul f := QuotientTargetHom.ext <| by
    change f.val ≫ (toCompletedQuotient P).map (0 : B ⟶ B) = 0
    rw [(toCompletedQuotient P).map_zero, Limits.comp_zero]

/-- The canonical linear map from ordinary morphisms `A ⟶ B` into the completed Verdier
quotient. -/
def completedQuotientTargetMap [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (A : C) :
    TargetHom D A →ₗ[CommEndSubmonoid.EndSubring D] QuotientTargetHom P D A where
  toFun x := ⟨(toCompletedQuotient P).map x.val⟩
  map_add' _ _ := QuotientTargetHom.ext (toCompletedQuotient P).map_add
  map_smul' r x := QuotientTargetHom.ext
    ((toCompletedQuotient P).map_comp x.val r.val.val.asHom)

/-- A morphism in `(thick P).trW` becomes an isomorphism in `completedQuotient P`. -/
theorem toCompletedQuotient_isIso_of_trW (P : ObjectProperty C)
    {X Y : C} (s : X ⟶ Y) (hs : (thick P).trW s) :
    IsIso ((toCompletedQuotient P).map s) := by
  have : IsIso ((thick P).trW.Q.map s) := Localization.inverts (thick P).trW.Q (thick P).trW s hs
  exact Functor.map_isIso (toKaroubi (thick P).trW.Localization) ((thick P).trW.Q.map s)

/-- **Completed Verdier quotient Hom localization** (F l.3155–3177):
when `P ≤ shiftedTargetTorsion D` and every `d ∈ D` lies in `(thick P).trW`, the canonical map
from `A ⟶ B` to `(toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B` is the
module localization at `D`. -/
theorem isLocalizedModule_completedQuotient [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (hP : P ≤ shiftedTargetTorsion D.submonoid)
    (hinv : ∀ d : D.submonoid, (thick P).trW d.val.asHom) (A : C) :
    IsLocalizedModule D.denom (completedQuotientTargetMap P D A) where
  map_units := by
    rintro ⟨r, hr⟩
    have : IsIso ((toCompletedQuotient P).map r.val.val.asHom) :=
      toCompletedQuotient_isIso_of_trW P r.val.val.asHom (hinv ⟨r.val.val, hr⟩)
    rw [Module.End.isUnit_iff]
    refine ⟨fun f g hfg => ?_, fun f => ?_⟩
    · apply QuotientTargetHom.ext
      have hval : f.val ≫ (toCompletedQuotient P).map r.val.val.asHom =
          g.val ≫ (toCompletedQuotient P).map r.val.val.asHom :=
        congrArg QuotientTargetHom.val hfg
      exact (cancel_mono ((toCompletedQuotient P).map r.val.val.asHom)).mp hval
    · refine ⟨⟨f.val ≫ inv ((toCompletedQuotient P).map r.val.val.asHom)⟩,
        QuotientTargetHom.ext ?_⟩
      change (f.val ≫ inv ((toCompletedQuotient P).map r.val.val.asHom)) ≫
        (toCompletedQuotient P).map r.val.val.asHom = f.val
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  surj f := by
    obtain ⟨d, x, hx⟩ := completedQuotient_clear D.submonoid P hP f.val
    exact ⟨⟨⟨x⟩, D.toDenom d⟩, QuotientTargetHom.ext hx⟩
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨d, hd⟩ := (completedQuotient_map_eq_iff D.submonoid P hP hinv x₁.val x₂.val).1
      (congrArg QuotientTargetHom.val h)
    exact ⟨D.toDenom d, TargetHom.ext hd⟩

/-- The canonical linear isomorphism identifying `LocalizedModule D.denom (TargetHom D A)`
with `QuotientTargetHom P D A`. -/
def completedQuotientHomLinearEquiv [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (hP : P ≤ shiftedTargetTorsion D.submonoid)
    (hinv : ∀ d : D.submonoid, (thick P).trW d.val.asHom) (A : C) :
    LocalizedModule D.denom (TargetHom D A) ≃ₗ[CommEndSubmonoid.EndSubring D]
      QuotientTargetHom P D A :=
  have := isLocalizedModule_completedQuotient P D hP hinv A
  IsLocalizedModule.iso D.denom (completedQuotientTargetMap P D A)

/-- Additive equivalence unwrapping `QuotientTargetHom P D A` to the Hom group in
`completedQuotient P`. -/
def quotientTargetHomAddEquiv [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (A : C) :
    QuotientTargetHom P D A ≃+
      ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) where
  toFun f := f.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The canonical additive isomorphism identifying ordinary target fractions
`LocalizedModule D.denom (TargetHom D A)` with morphisms
`(toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B`. -/
def completedQuotientHomEquiv [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (hP : P ≤ shiftedTargetTorsion D.submonoid)
    (hinv : ∀ d : D.submonoid, (thick P).trW d.val.asHom) (A : C) :
    LocalizedModule D.denom (TargetHom D A) ≃+
      ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) :=
  (completedQuotientHomLinearEquiv P D hP hinv A).toAddEquiv.trans
    (quotientTargetHomAddEquiv P D A)

/-- On denominator `1`, `completedQuotientHomEquiv` sends `x / 1` to
`(toCompletedQuotient P).map x`. -/
theorem completedQuotientHomEquiv_mk_one [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (hP : P ≤ shiftedTargetTorsion D.submonoid)
    (hinv : ∀ d : D.submonoid, (thick P).trW d.val.asHom) (A : C) (x : A ⟶ B) :
    completedQuotientHomEquiv P D hP hinv A (LocalizedModule.mk ⟨x⟩ 1) =
      (toCompletedQuotient P).map x := by
  have := isLocalizedModule_completedQuotient P D hP hinv A
  exact congrArg QuotientTargetHom.val
    (IsLocalizedModule.iso_mk_one D.denom (completedQuotientTargetMap P D A) ⟨x⟩)

/-- Clearing the denominator of an ordinary target fraction recovers the numerator in
`completedQuotient P`. -/
theorem completedQuotientHomEquiv_mk_comp [IsTriangulated C] (P : ObjectProperty C) {B : C}
    (D : CommEndSubmonoid B) (hP : P ≤ shiftedTargetTorsion D.submonoid)
    (hinv : ∀ d : D.submonoid, (thick P).trW d.val.asHom) (A : C) (x : A ⟶ B) (d : D.submonoid) :
    completedQuotientHomEquiv P D hP hinv A (LocalizedModule.mk ⟨x⟩ (D.toDenom d)) ≫
        (toCompletedQuotient P).map d.val.asHom =
      (toCompletedQuotient P).map x := by
  have := isLocalizedModule_completedQuotient P D hP hinv A
  let e := completedQuotientHomLinearEquiv P D hP hinv A
  have h1 : (D.toDenom d : CommEndSubmonoid.EndSubring D) •
      LocalizedModule.mk (S := D.denom) (M := TargetHom D A) ⟨x⟩ (D.toDenom d) =
      LocalizedModule.mk ⟨x⟩ 1 := by
    rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def]⟩
  have h2 := congrArg (fun z => (e z).val) h1
  rw [map_smul] at h2
  change (e (LocalizedModule.mk ⟨x⟩ (D.toDenom d))).val ≫
      (toCompletedQuotient P).map d.val.asHom =
    (e (LocalizedModule.mk ⟨x⟩ 1)).val at h2
  exact h2.trans (completedQuotientHomEquiv_mk_one P D hP hinv A x)

end TargetModules

end CompletedVerdierLocalization

/-! ## Section 3: Source-vs-target denominator transfer and chain-telescope quasi-isomorphisms -/

section SourceTargetTransfer

section VerdierSourceTarget

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- Under `NilpotentEndDifference (u i) (v i)`, any morphism in `completedQuotient P` can be
cleared on the source by an ordinary source denominator from `Submonoid.closure (Set.range u)`
(F l.3163–3177). -/
theorem completedQuotient_clear_source {A B : C} {I : Type*} (u : I → End A) (v : I → End B)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (f : (toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) :
    ∃ (s : Submonoid.closure (Set.range u)) (y : A ⟶ B),
      (toCompletedQuotient P).map s.val.asHom ≫ f = (toCompletedQuotient P).map y := by
  obtain ⟨d, x, hx⟩ := completedQuotient_clear (Submonoid.closure (Set.range v)) P hP f
  obtain ⟨s, y, hsy⟩ := (move_targetDenominators u v h d).1 x
  have : IsIso ((toCompletedQuotient P).map d.val.asHom) :=
    toCompletedQuotient_isIso_of_trW P d.val.asHom (hinvD d)
  refine ⟨s, y, (cancel_mono ((toCompletedQuotient P).map d.val.asHom)).mp ?_⟩
  calc
    ((toCompletedQuotient P).map s.val.asHom ≫ f) ≫ (toCompletedQuotient P).map d.val.asHom
      = (toCompletedQuotient P).map s.val.asHom ≫ (toCompletedQuotient P).map x := by
        rw [Category.assoc, hx]
    _ = (toCompletedQuotient P).map (s.val.asHom ≫ x) := (Functor.map_comp _ _ _).symm
    _ = (toCompletedQuotient P).map (y ≫ d.val.asHom) := congrArg _ hsy
    _ = (toCompletedQuotient P).map y ≫ (toCompletedQuotient P).map d.val.asHom :=
        Functor.map_comp _ _ _

/-- Under `NilpotentEndDifference (u i) (v i)`, two ordinary morphisms agree in
`completedQuotient P` iff a source denominator from `Submonoid.closure (Set.range u)` equalizes
them (F l.3163–3177). -/
theorem completedQuotient_map_eq_iff_source {A B : C} {I : Type*} (u : I → End A) (v : I → End B)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom)
    (x y : A ⟶ B) :
    (toCompletedQuotient P).map x = (toCompletedQuotient P).map y ↔
      ∃ s : Submonoid.closure (Set.range u), s.val.asHom ≫ x = s.val.asHom ≫ y := by
  constructor
  · intro heq
    obtain ⟨d, hd⟩ := (completedQuotient_map_eq_iff (Submonoid.closure (Set.range v)) P hP hinvD
      x y).1 heq
    have hdiff : (x - y) ≫ d.val.asHom = 0 := by
      rw [Preadditive.sub_comp, hd, sub_self]
    obtain ⟨s, hs⟩ := (move_targetDenominators u v h d).2 (x - y) hdiff
    refine ⟨s, sub_eq_zero.mp ?_⟩
    rwa [← Preadditive.comp_sub]
  · rintro ⟨s, hs⟩
    have : IsIso ((toCompletedQuotient P).map s.val.asHom) :=
      toCompletedQuotient_isIso_of_trW P s.val.asHom (hinvU s)
    refine (cancel_epi ((toCompletedQuotient P).map s.val.asHom)).mp ?_
    rw [← Functor.map_comp, ← Functor.map_comp, hs]

/-- `A ⟶ B` equipped with its left `CommEndSubmonoid.EndSubring U`-module structure via
precomposition (using commutativity of `U`). -/
@[ext]
structure SourceHom {A : C} (U : CommEndSubmonoid A) (B : C) where
  /-- The underlying morphism `A ⟶ B`. -/
  val : A ⟶ B

instance {A : C} (U : CommEndSubmonoid A) (B : C) : AddCommGroup (SourceHom U B) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := SourceHom.ext (add_assoc x.val y.val z.val)
  zero_add x := SourceHom.ext (zero_add x.val)
  add_zero x := SourceHom.ext (add_zero x.val)
  nsmul_zero x := SourceHom.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := SourceHom.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := SourceHom.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := SourceHom.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := SourceHom.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := SourceHom.ext (neg_add_cancel x.val)
  add_comm x y := SourceHom.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := SourceHom.ext (sub_eq_add_neg x.val y.val)

instance {A : C} (U : CommEndSubmonoid A) (B : C) :
    Module (CommEndSubmonoid.EndSubring U) (SourceHom U B) where
  smul r x := ⟨r.val.val.asHom ≫ x.val⟩
  one_smul x := SourceHom.ext (Category.id_comp x.val)
  mul_smul r s x := SourceHom.ext <| by
    change (r * s).val.val.asHom ≫ x.val = r.val.val.asHom ≫ s.val.val.asHom ≫ x.val
    rw [mul_comm r s]
    change (s.val.val * r.val.val).asHom ≫ x.val = _
    rw [End.mul_asHom, Category.assoc]
  smul_zero _ := SourceHom.ext Limits.comp_zero
  smul_add _ _ _ := SourceHom.ext (Preadditive.comp_add _ _ _ _ _ _)
  add_smul _ _ _ := SourceHom.ext (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul _ := SourceHom.ext Limits.zero_comp

/-- `(toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B` equipped with its left
`CommEndSubmonoid.EndSubring U`-module structure via precomposition. -/
@[ext]
structure QuotientSourceHom (P : ObjectProperty C) {A : C} (U : CommEndSubmonoid A) (B : C) where
  /-- The underlying morphism in `completedQuotient P`. -/
  val : (toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B

instance (P : ObjectProperty C) {A : C} (U : CommEndSubmonoid A) (B : C) :
    AddCommGroup (QuotientSourceHom P U B) where
  zero := ⟨0⟩
  add f g := ⟨f.val + g.val⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc f g h := QuotientSourceHom.ext (add_assoc f.val g.val h.val)
  zero_add f := QuotientSourceHom.ext (zero_add f.val)
  add_zero f := QuotientSourceHom.ext (add_zero f.val)
  nsmul_zero f := QuotientSourceHom.ext (AddMonoid.nsmul_zero f.val)
  nsmul_succ n f := QuotientSourceHom.ext (AddMonoid.nsmul_succ n f.val)
  zsmul_zero' f := QuotientSourceHom.ext (SubNegMonoid.zsmul_zero' f.val)
  zsmul_succ' n f := QuotientSourceHom.ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := QuotientSourceHom.ext (SubNegMonoid.zsmul_neg' n f.val)
  neg_add_cancel f := QuotientSourceHom.ext (neg_add_cancel f.val)
  add_comm f g := QuotientSourceHom.ext (add_comm f.val g.val)
  sub_eq_add_neg f g := QuotientSourceHom.ext (sub_eq_add_neg f.val g.val)

instance (P : ObjectProperty C) {A : C} (U : CommEndSubmonoid A) (B : C) :
    Module (CommEndSubmonoid.EndSubring U) (QuotientSourceHom P U B) where
  smul r f := ⟨(toCompletedQuotient P).map r.val.val.asHom ≫ f.val⟩
  one_smul f := QuotientSourceHom.ext <| by
    change (toCompletedQuotient P).map (𝟙 A) ≫ f.val = f.val
    rw [(toCompletedQuotient P).map_id, Category.id_comp]
  mul_smul r s f := QuotientSourceHom.ext <| by
    change (toCompletedQuotient P).map (r * s).val.val.asHom ≫ f.val = _
    rw [mul_comm r s]
    change (toCompletedQuotient P).map (s.val.val * r.val.val).asHom ≫ f.val = _
    rw [End.mul_asHom, (toCompletedQuotient P).map_comp, Category.assoc]
    rfl
  smul_zero _ := QuotientSourceHom.ext Limits.comp_zero
  smul_add _ _ _ := QuotientSourceHom.ext (Preadditive.comp_add _ _ _ _ _ _)
  add_smul r s f := QuotientSourceHom.ext <| by
    change (toCompletedQuotient P).map (r.val.val.asHom + s.val.val.asHom) ≫ f.val = _
    rw [(toCompletedQuotient P).map_add, Preadditive.add_comp]
    rfl
  zero_smul f := QuotientSourceHom.ext <| by
    change (toCompletedQuotient P).map (0 : A ⟶ A) ≫ f.val = 0
    rw [(toCompletedQuotient P).map_zero, Limits.zero_comp]

/-- The canonical linear map from ordinary morphisms `A ⟶ B` into the completed Verdier
quotient, linear for precomposition by `U`. -/
def completedQuotientSourceMap (P : ObjectProperty C) {A : C} (U : CommEndSubmonoid A) (B : C) :
    SourceHom U B →ₗ[CommEndSubmonoid.EndSubring U] QuotientSourceHom P U B where
  toFun x := ⟨(toCompletedQuotient P).map x.val⟩
  map_add' _ _ := QuotientSourceHom.ext (toCompletedQuotient P).map_add
  map_smul' r x := QuotientSourceHom.ext
    ((toCompletedQuotient P).map_comp r.val.val.asHom x.val)

/-- Additive equivalence unwrapping `QuotientSourceHom P U B` to the Hom group in
`completedQuotient P`. -/
def quotientSourceHomAddEquiv (P : ObjectProperty C) {A : C} (U : CommEndSubmonoid A) (B : C) :
    QuotientSourceHom P U B ≃+
      ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) where
  toFun f := f.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Under `NilpotentEndDifference (u i) (v i)`, morphisms in `completedQuotient P` are also the
module localization of `A ⟶ B` at the source denominators `u`. -/
theorem isLocalizedModule_completedQuotient_source {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) :
    IsLocalizedModule (commEndSubmonoidOfRange u hu).denom
      (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B) where
  map_units := by
    rintro ⟨r, hr⟩
    have : IsIso ((toCompletedQuotient P).map r.val.val.asHom) :=
      toCompletedQuotient_isIso_of_trW P r.val.val.asHom (hinvU ⟨r.val.val, hr⟩)
    rw [Module.End.isUnit_iff]
    refine ⟨fun f g hfg => ?_, fun f => ?_⟩
    · apply QuotientSourceHom.ext
      have hval : (toCompletedQuotient P).map r.val.val.asHom ≫ f.val =
          (toCompletedQuotient P).map r.val.val.asHom ≫ g.val :=
        congrArg QuotientSourceHom.val hfg
      exact (cancel_epi ((toCompletedQuotient P).map r.val.val.asHom)).mp hval
    · refine ⟨⟨inv ((toCompletedQuotient P).map r.val.val.asHom) ≫ f.val⟩,
        QuotientSourceHom.ext ?_⟩
      change (toCompletedQuotient P).map r.val.val.asHom ≫
        (inv ((toCompletedQuotient P).map r.val.val.asHom) ≫ f.val) = f.val
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  surj f := by
    obtain ⟨s, y, hy⟩ := completedQuotient_clear_source u v h P hP hinvD f.val
    exact ⟨⟨⟨y⟩, (commEndSubmonoidOfRange u hu).toDenom s⟩, QuotientSourceHom.ext hy⟩
  exists_of_eq {x₁ x₂} heq := by
    obtain ⟨s, hs⟩ := (completedQuotient_map_eq_iff_source u v h P hP hinvD hinvU x₁.val x₂.val).1
      (congrArg QuotientSourceHom.val heq)
    exact ⟨(commEndSubmonoidOfRange u hu).toDenom s, SourceHom.ext hs⟩

/-- The canonical additive isomorphism identifying source fractions with morphisms in
`completedQuotient P`. -/
def completedQuotientSourceHomEquiv {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) :
    LocalizedModule (commEndSubmonoidOfRange u hu).denom
        (SourceHom (commEndSubmonoidOfRange u hu) B) ≃+
      ((toCompletedQuotient P).obj A ⟶ (toCompletedQuotient P).obj B) :=
  have := isLocalizedModule_completedQuotient_source u v hu h P hP hinvD hinvU
  (IsLocalizedModule.iso (commEndSubmonoidOfRange u hu).denom
    (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B)).toAddEquiv.trans
      (quotientSourceHomAddEquiv P (commEndSubmonoidOfRange u hu) B)

/-- **Source fractions ↔ target fractions in `completedQuotient P`** (F l.3163–3177):
under `NilpotentEndDifference (u i) (v i)` for commuting source and target denominator families,
the source-fraction module and the target-fraction module are canonically isomorphic via
`completedQuotient P`, fixing every ordinary morphism `x / 1`. -/
def completedQuotientSourceTargetEquiv {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) :
    LocalizedModule (commEndSubmonoidOfRange u hu).denom
        (SourceHom (commEndSubmonoidOfRange u hu) B) ≃+
      LocalizedModule (commEndSubmonoidOfRange v hv).denom
        (TargetHom (commEndSubmonoidOfRange v hv) A) :=
  (completedQuotientSourceHomEquiv u v hu h P hP hinvD hinvU).trans
    (completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A).symm

/-- The source-to-target fraction isomorphism preserves every ordinary morphism `x / 1`. -/
theorem completedQuotientSourceTargetEquiv_mk_one {A B : C} {I : Type*}
    (u : I → End A) (v : I → End B)
    (hu : ∀ i j, u i * u j = u j * u i) (hv : ∀ i j, v i * v j = v j * v i)
    (h : ∀ i, NilpotentEndDifference (u i) (v i)) (P : ObjectProperty C)
    (hP : P ≤ shiftedTargetTorsion (Submonoid.closure (Set.range v)))
    (hinvD : ∀ d : Submonoid.closure (Set.range v), (thick P).trW d.val.asHom)
    (hinvU : ∀ s : Submonoid.closure (Set.range u), (thick P).trW s.val.asHom) (x : A ⟶ B) :
    completedQuotientSourceTargetEquiv u v hu hv h P hP hinvD hinvU (LocalizedModule.mk ⟨x⟩ 1) =
      LocalizedModule.mk ⟨x⟩ 1 := by
  have := isLocalizedModule_completedQuotient_source u v hu h P hP hinvD hinvU
  have hsrc : completedQuotientSourceHomEquiv u v hu h P hP hinvD hinvU
      (LocalizedModule.mk ⟨x⟩ 1) = (toCompletedQuotient P).map x :=
    congrArg QuotientSourceHom.val
      (IsLocalizedModule.iso_mk_one (commEndSubmonoidOfRange u hu).denom
        (completedQuotientSourceMap P (commEndSubmonoidOfRange u hu) B) ⟨x⟩)
  have htgt := completedQuotientHomEquiv_mk_one P (commEndSubmonoidOfRange v hv) hP hinvD A x
  change (completedQuotientHomEquiv P (commEndSubmonoidOfRange v hv) hP hinvD A).symm
    (completedQuotientSourceHomEquiv u v hu h P hP hinvD hinvU (LocalizedModule.mk ⟨x⟩ 1)) = _
  rw [hsrc, ← htgt, AddEquiv.symm_apply_apply]

end VerdierSourceTarget

section ChainTelescopeQuasiIso

variable {k : Type} [CommRing k] {A B : GComplex k} {r : ℕ}

/-- The chain map between product telescopes induced by a chain map intertwining two commuting
families termwise. -/
def prodTelescopeMap (F : CommEndFamily A r) (G : CommEndFamily B r) (φ : GComplex.Hom A B)
    (hφ : ∀ i x, φ.f ((F.endMap i).f x) = (G.endMap i).f (φ.f x)) :
    GComplex.Hom (endTelescope (prodEnd F.endMap)).colimit
      (endTelescope (prodEnd G.endMap)).colimit :=
  telescopeMap φ (prodEnd_intertwine F.endMap G.endMap φ hφ)

/-- **Product-telescope quasi-isomorphism criterion (submonoid form)**:
`prodTelescopeMap F G φ hφ` is a quasi-isomorphism iff `ker φ.mapH` is torsion for the submonoid
generated by `F` and `coker φ.mapH` is torsion for the submonoid generated by `G`. -/
theorem prodTelescopeMap_quasiIso_iff_closure (F : CommEndFamily A r) (G : CommEndFamily B r)
    (φ : GComplex.Hom A B) (hφ : ∀ i x, φ.f ((F.endMap i).f x) = (G.endMap i).f (φ.f x)) :
    (prodTelescopeMap F G φ hφ).QuasiIso ↔
      (∀ ξ : A.H, φ.mapH ξ = 0 →
        ∃ d ∈ Submonoid.closure (Set.range (fun i => (F.endMap i).mapH)), d ξ = 0) ∧
      (∀ η : B.H,
        ∃ d ∈ Submonoid.closure (Set.range (fun i => (G.endMap i).mapH)),
          ∃ ξ : A.H, d η = φ.mapH ξ) := by
  rw [prodTelescopeMap, telescopeMap_quasiIso_iff]
  refine and_congr ?_ ?_
  · constructor
    · intro hker ξ hξ
      obtain ⟨n, hn⟩ := hker ξ hξ
      refine ⟨(prodEnd F.endMap).mapH ^ n, ?_, hn⟩
      rw [← prodEndPow_const_mapH F.endMap F.comm n]
      exact prodEndPow_mapH_mem_closure F.endMap (fun _ => n)
    · intro hker ξ hξ
      obtain ⟨d, hd, hdξ⟩ := hker ξ hξ
      obtain ⟨c, _, n, hcd, _⟩ := exists_complement_mul_eq_prodEnd_pow F.endMap F.comm hd
      exact ⟨n, by rw [← hcd, mul_apply_eq_comp, hdξ, map_zero]⟩
  · constructor
    · intro hcok η
      obtain ⟨n, ξ, hξ⟩ := hcok η
      refine ⟨(prodEnd G.endMap).mapH ^ n, ?_, ξ, hξ⟩
      rw [← prodEndPow_const_mapH G.endMap G.comm n]
      exact prodEndPow_mapH_mem_closure G.endMap (fun _ => n)
    · intro hcok η
      obtain ⟨d, hd, ξ, hξ⟩ := hcok η
      obtain ⟨e, rfl⟩ := (mem_closure_range_mapH_iff G.endMap G.comm d).1 hd
      let n : ℕ := Finset.univ.sup e
      let e' : Fin r → ℕ := fun i => n - e i
      have hsum : e' + e = fun _ => n := by
        funext i
        exact Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))
      refine ⟨n, (prodEndPow F.endMap e').mapH ξ, ?_⟩
      have hinter : φ.mapH ((prodEndPow F.endMap e').mapH ξ) =
          (prodEndPow G.endMap e').mapH (φ.mapH ξ) := by
        rw [← GComplex.Hom.mapH_comp, ← GComplex.Hom.mapH_comp]
        exact GComplex.Hom.mapH_congr (prodEndPow_intertwine F.endMap G.endMap φ hφ e') ξ
      rw [hinter, ← hξ, ← mul_apply_eq_comp, ← prodEndPow_add_mapH G.endMap G.comm e' e,
        hsum, prodEndPow_const_mapH G.endMap G.comm n]

/-- **Product-telescope quasi-isomorphism criterion (multi-exponent form)**:
`prodTelescopeMap F G φ hφ` is a quasi-isomorphism iff `ker φ.mapH` is killed by multi-exponent
products of `F` and `coker φ.mapH` is cleared by multi-exponent products of `G`. -/
theorem prodTelescopeMap_quasiIso_iff_prodPow (F : CommEndFamily A r) (G : CommEndFamily B r)
    (φ : GComplex.Hom A B) (hφ : ∀ i x, φ.f ((F.endMap i).f x) = (G.endMap i).f (φ.f x)) :
    (prodTelescopeMap F G φ hφ).QuasiIso ↔
      (∀ ξ : A.H, φ.mapH ξ = 0 → ∃ e : Fin r → ℕ, (prodEndPow F.endMap e).mapH ξ = 0) ∧
      (∀ η : B.H, ∃ (e : Fin r → ℕ) (ξ : A.H), (prodEndPow G.endMap e).mapH η = φ.mapH ξ) := by
  rw [prodTelescopeMap_quasiIso_iff_closure]
  refine and_congr ?_ ?_
  · constructor
    · intro h ξ hξ
      obtain ⟨d, hd, hdξ⟩ := h ξ hξ
      obtain ⟨e, rfl⟩ := (mem_closure_range_mapH_iff F.endMap F.comm d).1 hd
      exact ⟨e, hdξ⟩
    · intro h ξ hξ
      obtain ⟨e, he⟩ := h ξ hξ
      exact ⟨(prodEndPow F.endMap e).mapH, prodEndPow_mapH_mem_closure F.endMap e, he⟩
  · constructor
    · intro h η
      obtain ⟨d, hd, ξ, hξ⟩ := h η
      obtain ⟨e, rfl⟩ := (mem_closure_range_mapH_iff G.endMap G.comm d).1 hd
      exact ⟨e, ξ, hξ⟩
    · intro h η
      obtain ⟨e, ξ, hξ⟩ := h η
      exact ⟨(prodEndPow G.endMap e).mapH, prodEndPow_mapH_mem_closure G.endMap e, ξ, hξ⟩

/-- A quasi-isomorphism intertwining two commuting families induces a quasi-isomorphism on their
product telescopes. -/
theorem prodTelescopeMap_quasiIso_of_quasiIso (F : CommEndFamily A r) (G : CommEndFamily B r)
    (φ : GComplex.Hom A B) (hφ : ∀ i x, φ.f ((F.endMap i).f x) = (G.endMap i).f (φ.f x))
    (hqi : φ.QuasiIso) : (prodTelescopeMap F G φ hφ).QuasiIso :=
  telescopeMap_quasiIso_of_quasiIso φ (prodEnd_intertwine F.endMap G.endMap φ hφ) hqi

end ChainTelescopeQuasiIso

end SourceTargetTransfer

/-! ## Section 4: Tensor-product stability of `NilpotentEndDifference` and `shiftedTargetTorsion` -/

section NilpotentStability

section PreadditiveStability

variable {C : Type*} [Category* C] [Preadditive C] {A B : C}

private def endDifferenceZLin (u : End A) (v : End B) : (A ⟶ B) →ₗ[ℤ] (A ⟶ B) where
  toFun := endDifference u v
  map_add' x y := by
    simp only [endDifference, Preadditive.add_comp, Preadditive.comp_add]
    abel
  map_smul' n x := by
    simp only [endDifference, Preadditive.zsmul_comp, Preadditive.comp_zsmul, RingHom.id_apply,
      smul_sub]

private def leftCompZLin (u : End A) : (A ⟶ B) →ₗ[ℤ] (A ⟶ B) where
  toFun x := u.asHom ≫ x
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' _ _ := Preadditive.comp_zsmul _ _ _

private def rightCompZLin (v : End B) : (A ⟶ B) →ₗ[ℤ] (A ⟶ B) where
  toFun x := x ≫ v.asHom
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Preadditive.zsmul_comp _ _ _

private theorem endDifferenceZLin_eq (u : End A) (v : End B) :
    endDifferenceZLin u v = rightCompZLin v - leftCompZLin u :=
  LinearMap.ext fun _ => rfl

private theorem nilpotentEndDifference_iff_zLin (u : End A) (v : End B) :
    NilpotentEndDifference u v ↔ ∀ x : A ⟶ B, ∃ n : ℕ, (endDifferenceZLin u v ^ n) x = 0 := by
  refine forall_congr' fun x => exists_congr fun n => ?_
  rw [FunLike.coe_pow_eq_iterate]
  rfl

private theorem commute_leftComp_rightComp (u : End A) (v : End B) :
    Commute (leftCompZLin (B := B) u) (rightCompZLin (A := A) v) := by
  refine LinearMap.ext fun x => ?_
  change u.asHom ≫ (x ≫ v.asHom) = (u.asHom ≫ x) ≫ v.asHom
  rw [Category.assoc]

private theorem commute_leftComp_leftComp {u₁ u₂ : End A} (hu : Commute u₁ u₂) :
    Commute (leftCompZLin (B := B) u₁) (leftCompZLin (B := B) u₂) := by
  refine LinearMap.ext fun x => ?_
  change u₁.asHom ≫ (u₂.asHom ≫ x) = u₂.asHom ≫ (u₁.asHom ≫ x)
  rw [← Category.assoc, ← Category.assoc, ← End.mul_asHom, ← End.mul_asHom, hu.eq]

private theorem commute_rightComp_rightComp {v₁ v₂ : End B} (hv : Commute v₁ v₂) :
    Commute (rightCompZLin (A := A) v₁) (rightCompZLin (A := A) v₂) := by
  refine LinearMap.ext fun x => ?_
  change (x ≫ v₂.asHom) ≫ v₁.asHom = (x ≫ v₁.asHom) ≫ v₂.asHom
  rw [Category.assoc, Category.assoc, ← End.mul_asHom, ← End.mul_asHom, hv.eq]

private theorem commute_endDifferenceZLin {u₁ u₂ : End A} {v₁ v₂ : End B}
    (hu : Commute u₁ u₂) (hv : Commute v₁ v₂) :
    Commute (endDifferenceZLin u₁ v₁) (endDifferenceZLin u₂ v₂) := by
  rw [endDifferenceZLin_eq, endDifferenceZLin_eq]
  exact ((commute_rightComp_rightComp hv).sub_right
    (commute_leftComp_rightComp u₂ v₁).symm).sub_left
      ((commute_leftComp_rightComp u₁ v₂).sub_right (commute_leftComp_leftComp hu))

/-- `NilpotentEndDifference` holds trivially for `(0, 0)`. -/
theorem nilpotentEndDifference_zero : NilpotentEndDifference (0 : End A) (0 : End B) :=
  fun x => ⟨1, by simp [endDifference]⟩

/-- `NilpotentEndDifference` holds trivially for `(1, 1)`. -/
theorem nilpotentEndDifference_one : NilpotentEndDifference (1 : End A) (1 : End B) :=
  fun x => ⟨1, by simp [endDifference]⟩

/-- `NilpotentEndDifference` is preserved under negation. -/
theorem nilpotentEndDifference_neg {u : End A} {v : End B} (h : NilpotentEndDifference u v) :
    NilpotentEndDifference (-u) (-v) := by
  rw [nilpotentEndDifference_iff_zLin] at h ⊢
  have hneg : endDifferenceZLin (-u) (-v) = -(endDifferenceZLin u v) := by
    refine LinearMap.ext fun x => ?_
    change x ≫ (-v.asHom) - (-u.asHom) ≫ x = -(x ≫ v.asHom - u.asHom ≫ x)
    simp only [Preadditive.comp_neg, Preadditive.neg_comp]
    abel
  intro x
  obtain ⟨n, hn⟩ := h x
  refine ⟨n, ?_⟩
  rw [hneg, neg_pow, mul_apply_eq_comp, hn, map_zero]

/-- `NilpotentEndDifference` is closed under sums of commuting endomorphisms. -/
theorem nilpotentEndDifference_add {u₁ u₂ : End A} {v₁ v₂ : End B}
    (hu : Commute u₁ u₂) (hv : Commute v₁ v₂)
    (h₁ : NilpotentEndDifference u₁ v₁) (h₂ : NilpotentEndDifference u₂ v₂) :
    NilpotentEndDifference (u₁ + u₂) (v₁ + v₂) := by
  rw [nilpotentEndDifference_iff_zLin] at h₁ h₂ ⊢
  have hadd : endDifferenceZLin (u₁ + u₂) (v₁ + v₂) =
      endDifferenceZLin u₁ v₁ + endDifferenceZLin u₂ v₂ := by
    refine LinearMap.ext fun x => ?_
    change x ≫ (v₁.asHom + v₂.asHom) - (u₁.asHom + u₂.asHom) ≫ x =
      (x ≫ v₁.asHom - u₁.asHom ≫ x) + (x ≫ v₂.asHom - u₂.asHom ≫ x)
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    abel
  rw [hadd]
  exact ExoticS4.locallyNilpotent_add _ _ (commute_endDifferenceZLin hu hv) h₁ h₂

/-- `NilpotentEndDifference` is closed under differences of commuting endomorphisms. -/
theorem nilpotentEndDifference_sub {u₁ u₂ : End A} {v₁ v₂ : End B}
    (hu : Commute u₁ u₂) (hv : Commute v₁ v₂)
    (h₁ : NilpotentEndDifference u₁ v₁) (h₂ : NilpotentEndDifference u₂ v₂) :
    NilpotentEndDifference (u₁ - u₂) (v₁ - v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact nilpotentEndDifference_add hu.neg_right hv.neg_right h₁ (nilpotentEndDifference_neg h₂)

/-- `NilpotentEndDifference` is closed under products of commuting endomorphisms. -/
theorem nilpotentEndDifference_mul {u₁ u₂ : End A} {v₁ v₂ : End B}
    (hu : Commute u₁ u₂) (hv : Commute v₁ v₂)
    (h₁ : NilpotentEndDifference u₁ v₁) (h₂ : NilpotentEndDifference u₂ v₂) :
    NilpotentEndDifference (u₁ * u₂) (v₁ * v₂) := by
  rw [nilpotentEndDifference_iff_zLin] at h₁ h₂ ⊢
  have hmul : endDifferenceZLin (u₁ * u₂) (v₁ * v₂) =
      rightCompZLin v₁ * endDifferenceZLin u₂ v₂ + leftCompZLin u₂ * endDifferenceZLin u₁ v₁ := by
    refine LinearMap.ext fun x => ?_
    change x ≫ (v₂.asHom ≫ v₁.asHom) - (u₂.asHom ≫ u₁.asHom) ≫ x =
      (x ≫ v₂.asHom - u₂.asHom ≫ x) ≫ v₁.asHom + u₂.asHom ≫ (x ≫ v₁.asHom - u₁.asHom ≫ x)
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
    abel
  have hR₁δ₂ : Commute (rightCompZLin (A := A) v₁) (endDifferenceZLin u₂ v₂) := by
    rw [endDifferenceZLin_eq]
    exact (commute_rightComp_rightComp hv).sub_right (commute_leftComp_rightComp u₂ v₁).symm
  have hL₂δ₁ : Commute (leftCompZLin (B := B) u₂) (endDifferenceZLin u₁ v₁) := by
    rw [endDifferenceZLin_eq]
    exact (commute_leftComp_rightComp u₂ v₁).sub_right (commute_leftComp_leftComp hu.symm)
  have hR₁δ₁ : Commute (rightCompZLin (A := A) v₁) (endDifferenceZLin u₁ v₁) := by
    rw [endDifferenceZLin_eq]
    exact (Commute.refl _).sub_right (commute_leftComp_rightComp u₁ v₁).symm
  have hL₂δ₂ : Commute (leftCompZLin (B := B) u₂) (endDifferenceZLin u₂ v₂) := by
    rw [endDifferenceZLin_eq]
    exact (commute_leftComp_rightComp u₂ v₂).sub_right (Commute.refl _)
  have hcomm_terms : Commute (rightCompZLin v₁ * endDifferenceZLin u₂ v₂)
      (leftCompZLin u₂ * endDifferenceZLin u₁ v₁) :=
    ((commute_leftComp_rightComp u₂ v₁).symm.mul_right hR₁δ₁).mul_left
      (hL₂δ₂.symm.mul_right (commute_endDifferenceZLin hu hv).symm)
  rw [hmul]
  exact ExoticS4.locallyNilpotent_add _ _ hcomm_terms
    (ExoticS4.locallyNilpotent_mul_of_commute_right hR₁δ₂ h₂)
    (ExoticS4.locallyNilpotent_mul_of_commute_right hL₂δ₁ h₁)

/-- `NilpotentEndDifference` is closed under natural-number powers. -/
theorem nilpotentEndDifference_pow {u : End A} {v : End B}
    (h : NilpotentEndDifference u v) (n : ℕ) :
    NilpotentEndDifference (u ^ n) (v ^ n) := by
  induction n with
  | zero => exact nilpotentEndDifference_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact nilpotentEndDifference_mul (Commute.pow_self u n) (Commute.pow_self v n) ih h

/-- If `u` acts locally nilpotently on the left and `v` acts locally nilpotently on the right of
`A ⟶ B`, then `NilpotentEndDifference u v` holds. -/
theorem nilpotentEndDifference_of_locallyNilpotent {u : End A} {v : End B}
    (hu : ∀ x : A ⟶ B, ∃ n : ℕ, (u ^ n).asHom ≫ x = 0)
    (hv : ∀ x : A ⟶ B, ∃ n : ℕ, x ≫ (v ^ n).asHom = 0) :
    NilpotentEndDifference u v := by
  rw [nilpotentEndDifference_iff_zLin, endDifferenceZLin_eq, sub_eq_add_neg]
  have hL : ∀ x : A ⟶ B, ∃ n : ℕ, ((-leftCompZLin (B := B) u) ^ n) x = 0 := by
    intro x
    obtain ⟨n, hn⟩ := hu x
    refine ⟨n, ?_⟩
    have hpow : ∀ m (y : A ⟶ B), (leftCompZLin (B := B) u ^ m) y = (u ^ m).asHom ≫ y := by
      intro m
      induction m with
      | zero => intro y; exact (Category.id_comp y).symm
      | succ m ih =>
        intro y
        rw [pow_succ', pow_succ, End.mul_asHom, mul_apply_eq_comp]
        change u.asHom ≫ (leftCompZLin (B := B) u ^ m) y = (u.asHom ≫ (u ^ m).asHom) ≫ y
        rw [ih, ← Category.assoc]
    rw [neg_pow, mul_apply_eq_comp, hpow, hn, map_zero]
  have hR : ∀ x : A ⟶ B, ∃ n : ℕ, (rightCompZLin (A := A) v ^ n) x = 0 := by
    intro x
    obtain ⟨n, hn⟩ := hv x
    refine ⟨n, ?_⟩
    have hpow : ∀ m (y : A ⟶ B), (rightCompZLin (A := A) v ^ m) y = y ≫ (v ^ m).asHom := by
      intro m
      induction m with
      | zero => intro y; exact (Category.comp_id y).symm
      | succ m ih =>
        intro y
        rw [pow_succ', pow_succ', End.mul_asHom, mul_apply_eq_comp]
        change (rightCompZLin (A := A) v ^ m) y ≫ v.asHom = y ≫ (v ^ m).asHom ≫ v.asHom
        rw [ih, Category.assoc]
    rw [hpow, hn]
  exact ExoticS4.locallyNilpotent_add _ _ (commute_leftComp_rightComp u v).symm.neg_right hR hL

end PreadditiveStability

section TriangulatedStability

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Enlarging the denominator submonoid enlarges `shiftedTargetTorsion`. -/
theorem shiftedTargetTorsion_mono {B : C} {D₁ D₂ : Submonoid (End B)} (h : D₁ ≤ D₂) :
    shiftedTargetTorsion D₁ ≤ shiftedTargetTorsion D₂ :=
  fun _ hZ n x => let ⟨d, hd⟩ := hZ n x; ⟨⟨d.val, h d.property⟩, hd⟩

/-- A cone of a product of commuting endomorphisms lies in `shiftedTargetTorsion D` whenever
both factors satisfy the end-difference local nilpotence test in every shift. -/
theorem shiftedTargetTorsion_of_endDifference_mul {A B Z : C} (D : Submonoid (End B))
    (v₁ v₂ : D) (u₁ u₂ : End A) (hu : Commute u₁ u₂) (hv : Commute v₁.val v₂.val)
    (i : A ⟶ Z) (p : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (u₁ * u₂).asHom i p ∈ distTriang C)
    (h₁ : ∀ j : ℤ, let w := (shiftFunctor C j).mapEnd B v₁.val
      NilpotentEndDifference u₁ w ∧ NilpotentEndDifference (End.of (u₁.asHom⟦1⟧')) w)
    (h₂ : ∀ j : ℤ, let w := (shiftFunctor C j).mapEnd B v₂.val
      NilpotentEndDifference u₂ w ∧ NilpotentEndDifference (End.of (u₂.asHom⟦1⟧')) w) :
    shiftedTargetTorsion D Z := by
  refine shiftedTargetTorsion_of_endDifference D (v₁ * v₂) (u₁ * u₂) i p hT fun j => ?_
  have hw : (shiftFunctor C j).mapEnd B (v₁ * v₂).val =
      (shiftFunctor C j).mapEnd B v₁.val * (shiftFunctor C j).mapEnd B v₂.val :=
    map_mul ((shiftFunctor C j).mapEnd B) v₁.val v₂.val
  have hcw : Commute ((shiftFunctor C j).mapEnd B v₁.val) ((shiftFunctor C j).mapEnd B v₂.val) :=
    hv.map ((shiftFunctor C j).mapEnd B)
  have hu1 : End.of ((u₁ * u₂).asHom⟦1⟧') =
      End.of (u₁.asHom⟦1⟧') * End.of (u₂.asHom⟦1⟧') := by
    apply End.ext
    change (u₂.asHom ≫ u₁.asHom)⟦1⟧' = u₂.asHom⟦1⟧' ≫ u₁.asHom⟦1⟧'
    exact Functor.map_comp (shiftFunctor C (1 : ℤ)) u₂.asHom u₁.asHom
  have hcu1 : Commute (End.of (u₁.asHom⟦1⟧')) (End.of (u₂.asHom⟦1⟧')) := by
    apply End.ext
    have h := congrArg (fun f : End A => f.asHom⟦1⟧') hu.eq
    change (u₂.asHom ≫ u₁.asHom)⟦1⟧' = (u₁.asHom ≫ u₂.asHom)⟦1⟧' at h
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  rw [hw, hu1]
  exact ⟨nilpotentEndDifference_mul hu hcw (h₁ j).1 (h₂ j).1,
    nilpotentEndDifference_mul hcu1 hcw (h₁ j).2 (h₂ j).2⟩

/-- In a triangulated category, cones of composites of maps whose cones lie in
`shiftedTargetTorsion D` remain in `shiftedTargetTorsion D` (by multiplicativity of `trW`). -/
theorem shiftedTargetTorsion_of_comp [IsTriangulated C] {B X Y Z : C} (D : Submonoid (End B))
    {f : X ⟶ Y} {g : Y ⟶ Z} {C₁ C₂ C₃ : C}
    {i₁ : Y ⟶ C₁} {p₁ : C₁ ⟶ X⟦(1 : ℤ)⟧}
    {i₂ : Z ⟶ C₂} {p₂ : C₂ ⟶ Y⟦(1 : ℤ)⟧}
    {i₃ : Z ⟶ C₃} {p₃ : C₃ ⟶ X⟦(1 : ℤ)⟧}
    (hT₁ : Triangle.mk f i₁ p₁ ∈ distTriang C)
    (hT₂ : Triangle.mk g i₂ p₂ ∈ distTriang C)
    (hT₃ : Triangle.mk (f ≫ g) i₃ p₃ ∈ distTriang C)
    (h₁ : shiftedTargetTorsion D C₁) (h₂ : shiftedTargetTorsion D C₂) :
    shiftedTargetTorsion D C₃ := by
  have hf : (shiftedTargetTorsion D).trW f := ⟨C₁, i₁, p₁, hT₁, h₁⟩
  have hg : (shiftedTargetTorsion D).trW g := ⟨C₂, i₂, p₂, hT₂, h₂⟩
  have hfg : (shiftedTargetTorsion D).trW (f ≫ g) :=
    (shiftedTargetTorsion D).trW.comp_mem f g hf hg
  have hiso : IsIso ((shiftedTargetTorsion D).trW.Q.map (f ≫ g)) :=
    Localization.inverts (shiftedTargetTorsion D).trW.Q (shiftedTargetTorsion D).trW (f ≫ g) hfg
  exact mem_of_quotient_zero (shiftedTargetTorsion D) C₃
    (Triangle.isZero₃_of_isIso₁ _ ((shiftedTargetTorsion D).trW.Q.map_distinguished _ hT₃) hiso)

/-- Exact functors preserve the end-difference cone criterion for `shiftedTargetTorsion`. -/
theorem shiftedTargetTorsion_of_exactFunctor {C' : Type*} [Category* C'] [HasZeroObject C']
    [HasShift C' ℤ] [Preadditive C'] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
    (F : C ⥤ C') [F.CommShift ℤ] [F.IsTriangulated]
    {A Z : C} {B' : C'} (D : Submonoid (End B')) (v : D)
    (u : End A) (i : A ⟶ Z) (p : Z ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u.asHom i p ∈ distTriang C)
    (h : ∀ j : ℤ, let w := (shiftFunctor C' j).mapEnd B' v.val
      NilpotentEndDifference (F.mapEnd A u) w ∧
      NilpotentEndDifference (End.of ((F.mapEnd A u).asHom⟦1⟧')) w) :
    shiftedTargetTorsion D (F.obj Z) :=
  shiftedTargetTorsion_of_endDifference D v (F.mapEnd A u) (F.map i)
    (F.map p ≫ (F.commShiftIso (1 : ℤ)).hom.app A)
    (F.map_distinguished (Triangle.mk u.asHom i p) hT) h

end TriangulatedStability

/-! ### Applying `TensorEndNilpotence` and `EvenEndNilpotence` in `ModuleCat` -/

section ModuleCatBridge

variable {k : Type} [CommRing k]

private theorem moduleCat_end_pow_hom {M : Type} [AddCommGroup M] [Module k M]
    (u : Module.End k M) (n : ℕ) :
    ((End.of (ModuleCat.ofHom u) : End (ModuleCat.of k M)) ^ n).asHom.hom = u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', End.mul_asHom, pow_succ']
    change (ModuleCat.ofHom u).hom.comp
      (((End.of (ModuleCat.ofHom u) : End (ModuleCat.of k M)) ^ n).asHom.hom) = u * u ^ n
    rw [ih]
    rfl

private theorem moduleCat_endDifference_zero_left {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (v : Module.End k N) (n : ℕ)
    (x : ModuleCat.of k M ⟶ ModuleCat.of k N) :
    ((endDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom v)))^[n] x).hom = (v ^ n) ∘ₗ x.hom := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id_eq, pow_zero]
    exact (LinearMap.id_comp x.hom).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep : endDifference (0 : End (ModuleCat.of k M)) (End.of (ModuleCat.ofHom v))
        ((endDifference (0 : End (ModuleCat.of k M)) (End.of (ModuleCat.ofHom v)))^[n] x) =
        ((endDifference (0 : End (ModuleCat.of k M)) (End.of (ModuleCat.ofHom v)))^[n] x) ≫
          ModuleCat.ofHom v := by
      simp [endDifference]
    rw [hstep]
    change v ∘ₗ ((endDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom v)))^[n] x).hom = (v * v ^ n) ∘ₗ x.hom
    rw [ih, ← LinearMap.comp_assoc]
    rfl

/-- Over any commutative ring, local nilpotence of `v : Module.End k N` is equivalent to
`NilpotentEndDifference 0 v` on `ModuleCat.of k k ⟶ ModuleCat.of k N`. -/
theorem nilpotentEndDifference_moduleCat_unit_iff {N : Type} [AddCommGroup N] [Module k N]
    (v : Module.End k N) :
    NilpotentEndDifference (0 : End (ModuleCat.of k k)) (End.of (ModuleCat.ofHom v)) ↔
      ∀ y : N, ∃ n : ℕ, (v ^ n) y = 0 := by
  constructor
  · intro h y
    let x : ModuleCat.of k k ⟶ ModuleCat.of k N :=
      ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf k k N).symm y)
    obtain ⟨n, hn⟩ := h x
    refine ⟨n, ?_⟩
    have h1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k N => f.hom 1) hn
    rw [moduleCat_endDifference_zero_left] at h1
    simpa [x] using h1
  · intro h x
    obtain ⟨n, hn⟩ := h (x.hom 1)
    refine ⟨n, ?_⟩
    apply ModuleCat.hom_ext
    rw [moduleCat_endDifference_zero_left]
    refine LinearMap.ext fun r => ?_
    simp only [LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [show r = r • (1 : k) by simp, map_smul, map_smul, hn, smul_zero]

/-- On a finitely generated source `M`, locally nilpotent endomorphisms `u` on `M` and `v` on `N`
yield `NilpotentEndDifference u v` in `ModuleCat k`. -/
theorem nilpotentEndDifference_moduleCat_of_locallyNilpotent_finite {M N : Type}
    [AddCommGroup M] [Module k M] [Module.Finite k M] [AddCommGroup N] [Module k N]
    (u : Module.End k M) (v : Module.End k N)
    (hu : ∀ m : M, ∃ n : ℕ, (u ^ n) m = 0) (hv : ∀ y : N, ∃ n : ℕ, (v ^ n) y = 0) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v)) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  refine nilpotentEndDifference_of_locallyNilpotent ?_ ?_
  · intro x
    have hex : ∀ t : Finset M, ∃ n : ℕ, ∀ m ∈ t, (u ^ n) m = 0 := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a t _ ih =>
        obtain ⟨n₁, hn₁⟩ := hu a
        obtain ⟨n₂, hn₂⟩ := ih
        refine ⟨max n₁ n₂, fun m hm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hmt
        · exact Module.End.pow_map_zero_of_le (le_max_left n₁ n₂) hn₁
        · exact Module.End.pow_map_zero_of_le (le_max_right n₁ n₂) (hn₂ m hmt)
    obtain ⟨n, hn⟩ := hex s
    refine ⟨n, ?_⟩
    apply ModuleCat.hom_ext
    change x.hom ∘ₗ (((End.of (ModuleCat.ofHom u)) ^ n).asHom.hom) = 0
    rw [moduleCat_end_pow_hom]
    have hker : (⊤ : Submodule k M) ≤ LinearMap.ker (x.hom ∘ₗ (u ^ n)) := by
      rw [← hs, Submodule.span_le]
      intro m hm
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hn m hm, map_zero]
    exact LinearMap.ext fun m => hker Submodule.mem_top
  · intro x
    have hex : ∀ t : Finset M, ∃ n : ℕ, ∀ m ∈ t, (v ^ n) (x.hom m) = 0 := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a t _ ih =>
        obtain ⟨n₁, hn₁⟩ := hv (x.hom a)
        obtain ⟨n₂, hn₂⟩ := ih
        refine ⟨max n₁ n₂, fun m hm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hmt
        · exact Module.End.pow_map_zero_of_le (le_max_left n₁ n₂) hn₁
        · exact Module.End.pow_map_zero_of_le (le_max_right n₁ n₂) (hn₂ m hmt)
    obtain ⟨n, hn⟩ := hex s
    refine ⟨n, ?_⟩
    apply ModuleCat.hom_ext
    change (((End.of (ModuleCat.ofHom v)) ^ n).asHom.hom) ∘ₗ x.hom = 0
    rw [moduleCat_end_pow_hom]
    have hker : (⊤ : Submodule k M) ≤ LinearMap.ker ((v ^ n) ∘ₗ x.hom) := by
      rw [← hs, Submodule.span_le]
      intro m hm
      exact hn m hm
    exact LinearMap.ext fun m => hker Submodule.mem_top

/-- Over any commutative ring and any source module `M`, uniformly nilpotent endomorphisms yield
`NilpotentEndDifference` in `ModuleCat k`. -/
theorem nilpotentEndDifference_moduleCat_of_pow_eq_zero {M N : Type}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {u : Module.End k M} {v : Module.End k N} {m n : ℕ}
    (hu : u ^ m = 0) (hv : v ^ n = 0) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v)) := by
  refine nilpotentEndDifference_of_locallyNilpotent ?_ ?_
  · intro x
    refine ⟨m, ?_⟩
    apply ModuleCat.hom_ext
    change x.hom ∘ₗ (((End.of (ModuleCat.ofHom u)) ^ m).asHom.hom) = 0
    rw [moduleCat_end_pow_hom, hu, LinearMap.comp_zero]
  · intro x
    refine ⟨n, ?_⟩
    apply ModuleCat.hom_ext
    change (((End.of (ModuleCat.ofHom v)) ^ n).asHom.hom) ∘ₗ x.hom = 0
    rw [moduleCat_end_pow_hom, hv, LinearMap.zero_comp]

/-- Modifying the target endomorphism by a commuting locally nilpotent perturbation preserves
`NilpotentEndDifference` on any finitely generated source module. -/
theorem nilpotentEndDifference_moduleCat_perturb_target_finite {M N : Type}
    [AddCommGroup M] [Module k M] [Module.Finite k M] [AddCommGroup N] [Module k N]
    (u : Module.End k M) {v₁ v₂ : Module.End k N} (hcomm : Commute v₁ v₂)
    (h₁ : NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v₁)))
    (hdiff : ∀ y : N, ∃ n : ℕ, ((v₂ - v₁) ^ n) y = 0) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v₂)) := by
  have h0 : NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom (v₂ - v₁))) :=
    nilpotentEndDifference_moduleCat_of_locallyNilpotent_finite (0 : Module.End k M) (v₂ - v₁)
      (fun _ => ⟨1, by simp⟩) hdiff
  have hc : Commute (End.of (ModuleCat.ofHom v₁)) (End.of (ModuleCat.ofHom (v₂ - v₁))) := by
    apply End.ext
    apply ModuleCat.hom_ext
    change v₁ ∘ₗ (v₂ - v₁) = (v₂ - v₁) ∘ₗ v₁
    exact (hcomm.sub_right (Commute.refl v₁)).eq
  have hsum := nilpotentEndDifference_add (Commute.zero_right (End.of (ModuleCat.ofHom u))) hc h₁ h0
  have heqU : (End.of (ModuleCat.ofHom u)) + 0 = End.of (ModuleCat.ofHom u) := add_zero _
  have heqV : End.of (ModuleCat.ofHom v₁) + End.of (ModuleCat.ofHom (v₂ - v₁)) =
      End.of (ModuleCat.ofHom v₂) := by
    apply End.ext
    apply ModuleCat.hom_ext
    change v₁ + (v₂ - v₁) = v₂
    abel
  rwa [heqU, heqV] at hsum

/-- Modifying the target endomorphism by a commuting uniformly nilpotent perturbation preserves
`NilpotentEndDifference` on every source module `M` over any commutative ring. -/
theorem nilpotentEndDifference_moduleCat_perturb_target_pow {M N : Type}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (u : Module.End k M) {v₁ v₂ : Module.End k N} {n : ℕ} (hcomm : Commute v₁ v₂)
    (h₁ : NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v₁)))
    (hdiff : (v₂ - v₁) ^ n = 0) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u)) (End.of (ModuleCat.ofHom v₂)) := by
  have h0 : NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom (v₂ - v₁))) :=
    nilpotentEndDifference_moduleCat_of_pow_eq_zero (m := 1) (n := n) (pow_one 0) hdiff
  have hc : Commute (End.of (ModuleCat.ofHom v₁)) (End.of (ModuleCat.ofHom (v₂ - v₁))) := by
    apply End.ext
    apply ModuleCat.hom_ext
    change v₁ ∘ₗ (v₂ - v₁) = (v₂ - v₁) ∘ₗ v₁
    exact (hcomm.sub_right (Commute.refl v₁)).eq
  have hsum := nilpotentEndDifference_add (Commute.zero_right (End.of (ModuleCat.ofHom u))) hc h₁ h0
  have heqU : (End.of (ModuleCat.ofHom u)) + 0 = End.of (ModuleCat.ofHom u) := add_zero _
  have heqV : End.of (ModuleCat.ofHom v₁) + End.of (ModuleCat.ofHom (v₂ - v₁)) =
      End.of (ModuleCat.ofHom v₂) := by
    apply End.ext
    apply ModuleCat.hom_ext
    change v₁ + (v₂ - v₁) = v₂
    abel
  rwa [heqU, heqV] at hsum

private theorem evenMapH_sub {A : GComplex k} {f g : Module.End k A.V}
    (hf : f ∈ evenEnds A) (hg : g ∈ evenEnds A) :
    evenMapH (f - g) ((evenEnds A).sub_mem hf hg) = evenMapH f hf - evenMapH g hg := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

private theorem evenMapH_rTensor_sub {A B : GComplex k}
    {uA vA : Module.End k A.V} (huA : uA ∈ evenEnds A) (hvA : vA ∈ evenEnds A) :
    evenMapH _ (rTensor_mem_evenEnds hvA B) - evenMapH _ (rTensor_mem_evenEnds huA B) =
      evenMapH _ (rTensor_mem_evenEnds ((evenEnds A).sub_mem hvA huA) B) := by
  have hsub : (TensorProduct.map (vA - uA) LinearMap.id : Module.End k (A.tensor B).V) =
      TensorProduct.map vA LinearMap.id - TensorProduct.map uA LinearMap.id :=
    TensorProduct.ext' fun a b => by
      change (vA a - uA a) ⊗ₜ[k] b = vA a ⊗ₜ[k] b - uA a ⊗ₜ[k] b
      exact TensorProduct.sub_tmul (vA a) (uA a) b
  exact ((evenMapH_congr (rTensor_mem_evenEnds ((evenEnds A).sub_mem hvA huA) B)
    ((evenEnds (A.tensor B)).sub_mem (rTensor_mem_evenEnds hvA B) (rTensor_mem_evenEnds huA B))
    hsub).trans (evenMapH_sub (rTensor_mem_evenEnds hvA B) (rTensor_mem_evenEnds huA B))).symm

private theorem evenMapH_lTensor_sub {A B : GComplex k}
    {uB vB : Module.End k B.V} (huB : uB ∈ evenEnds B) (hvB : vB ∈ evenEnds B) :
    evenMapH _ (lTensor_mem_evenEnds A hvB) - evenMapH _ (lTensor_mem_evenEnds A huB) =
      evenMapH _ (lTensor_mem_evenEnds A ((evenEnds B).sub_mem hvB huB)) := by
  have hsub : (TensorProduct.map LinearMap.id (vB - uB) : Module.End k (A.tensor B).V) =
      TensorProduct.map LinearMap.id vB - TensorProduct.map LinearMap.id uB :=
    TensorProduct.ext' fun a b => by
      change a ⊗ₜ[k] (vB b - uB b) = a ⊗ₜ[k] vB b - a ⊗ₜ[k] uB b
      exact TensorProduct.tmul_sub a (vB b) (uB b)
  exact ((evenMapH_congr (lTensor_mem_evenEnds A ((evenEnds B).sub_mem hvB huB))
    ((evenEnds (A.tensor B)).sub_mem (lTensor_mem_evenEnds A hvB) (lTensor_mem_evenEnds A huB))
    hsub).trans (evenMapH_sub (lTensor_mem_evenEnds A hvB) (lTensor_mem_evenEnds A huB))).symm

/-- Tensor-product `NilpotentEndDifference` over any commutative ring (applying
`EvenEndNilpotence` into `VerdierEndComparison`, F l.2773–2786):
if `f ∈ evenEnds A` and `g ∈ evenEnds B` have null-homotopic powers `f^m` and `g^n`, then their
slot sum on `H(A ⊗ B)` gives `NilpotentEndDifference` against `0` for every source module `M`. -/
theorem nilpotentEndDifference_evenTensorSlotSum_ring {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M]
    {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B)
    {m n : ℕ} (sf : EvenNullHomotopy A (f ^ m)) (sg : EvenNullHomotopy B (g ^ n)) :
    NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds hf B) + evenMapH _ (lTensor_mem_evenEnds A hg)))) :=
  nilpotentEndDifference_moduleCat_of_pow_eq_zero (m := 1) (n := m + n - 1) (pow_one 0)
    (evenTensorSlotSum_pow_eq_zero hf hg sf sg)

/-- **Tensor-product stability of `NilpotentEndDifference` over any commutative ring**:
if `(vA - uA)^m` and `(vB - uB)^n` admit `EvenNullHomotopy` on the factors `A` and `B`, then
passing from `uA ⊗ 1 + 1 ⊗ uB` to a commuting `vA ⊗ 1 + 1 ⊗ vB` preserves
`NilpotentEndDifference` on `H(A ⊗ B)`. -/
theorem nilpotentEndDifference_evenTensorDiff_ring {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M]
    {uA vA : Module.End k A.V} (huA : uA ∈ evenEnds A) (hvA : vA ∈ evenEnds A)
    {uB vB : Module.End k B.V} (huB : uB ∈ evenEnds B) (hvB : vB ∈ evenEnds B)
    {m n : ℕ}
    (sA : EvenNullHomotopy A ((vA - uA) ^ m)) (sB : EvenNullHomotopy B ((vB - uB) ^ n))
    (u : Module.End k M)
    (hcomm : Commute
      (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB))
      (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)))
    (hu : NilpotentEndDifference (End.of (ModuleCat.ofHom u))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB))))) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)))) := by
  have hdiff : (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)) -
      (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB)) =
      evenMapH _ (rTensor_mem_evenEnds ((evenEnds A).sub_mem hvA huA) B) +
        evenMapH _ (lTensor_mem_evenEnds A ((evenEnds B).sub_mem hvB huB)) := by
    rw [← evenMapH_rTensor_sub huA hvA, ← evenMapH_lTensor_sub huB hvB]
    abel
  refine nilpotentEndDifference_moduleCat_perturb_target_pow u hcomm hu (n := m + n - 1) ?_
  rw [hdiff]
  exact evenTensorSlotSum_pow_eq_zero ((evenEnds A).sub_mem hvA huA)
    ((evenEnds B).sub_mem hvB huB) sA sB

end ModuleCatBridge

section FieldTensorBridge

variable {k : Type} [Field k]

/-- **Tensor-product `NilpotentEndDifference` for bidegree-`(0,0)` chain maps over a field**
(applying `TensorEndNilpotence` to `VerdierEndComparison`, F l.2773–2779). -/
theorem nilpotentEndDifference_tensorMap_mapH {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (h : (∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0) ∨ (∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0)) :
    NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom (f.tensorMap g).mapH)) :=
  nilpotentEndDifference_moduleCat_of_locallyNilpotent_finite (0 : Module.End k M)
    (f.tensorMap g).mapH (fun _ => ⟨1, by simp⟩)
    (GComplex.Hom.tensorMap_mapH_locallyNilpotent f g h)

/-- **Tensor slot-sum `NilpotentEndDifference` for bidegree-`(0,0)` chain maps over a field**
(applying `TensorEndNilpotence.tensorSlotSum_mapH_locallyNilpotent` to `VerdierEndComparison`). -/
theorem nilpotentEndDifference_tensorSlotSum_mapH {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    (f : GComplex.Hom A A) (g : GComplex.Hom B B)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0) (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom
        ((f.tensorMap (GComplex.Hom.id B)).mapH + ((GComplex.Hom.id A).tensorMap g).mapH))) :=
  nilpotentEndDifference_moduleCat_of_locallyNilpotent_finite (0 : Module.End k M) _
    (fun _ => ⟨1, by simp⟩) (tensorSlotSum_mapH_locallyNilpotent f g hf hg)

/-- **Tensor slot-sum `NilpotentEndDifference` for shifted even operators over a field**
(applying `EvenEndNilpotence.evenTensorSlotSum_locallyNilpotent` to `VerdierEndComparison`,
F l.2779–2782). -/
theorem nilpotentEndDifference_evenTensorSlotSum_field {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B)
    (hnf : ∀ x, ∃ n : ℕ, (evenMapH f hf ^ n) x = 0)
    (hng : ∀ y, ∃ n : ℕ, (evenMapH g hg ^ n) y = 0) :
    NilpotentEndDifference (0 : End (ModuleCat.of k M))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds hf B) + evenMapH _ (lTensor_mem_evenEnds A hg)))) :=
  nilpotentEndDifference_moduleCat_of_locallyNilpotent_finite (0 : Module.End k M) _
    (fun _ => ⟨1, by simp⟩) (evenTensorSlotSum_locallyNilpotent hf hg hnf hng)

/-- **Tensor-product stability of `NilpotentEndDifference` over a field** (F l.2770–2786):
if `evenMapH (vA - uA)` is locally nilpotent on `A.H` and `evenMapH (vB - uB)` is locally
nilpotent on `B.H`, then passing from `uA ⊗ 1 + 1 ⊗ uB` to a commuting `vA ⊗ 1 + 1 ⊗ vB`
preserves `NilpotentEndDifference` on `H(A ⊗ B)` for every finitely generated source module `M`. -/
theorem nilpotentEndDifference_evenTensorDiff_field {A B : GComplex k}
    {M : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    {uA vA : Module.End k A.V} (huA : uA ∈ evenEnds A) (hvA : vA ∈ evenEnds A)
    {uB vB : Module.End k B.V} (huB : uB ∈ evenEnds B) (hvB : vB ∈ evenEnds B)
    (hnA : ∀ x, ∃ n : ℕ, (evenMapH _ ((evenEnds A).sub_mem hvA huA) ^ n) x = 0)
    (hnB : ∀ y, ∃ n : ℕ, (evenMapH _ ((evenEnds B).sub_mem hvB huB) ^ n) y = 0)
    (u : Module.End k M)
    (hcomm : Commute
      (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB))
      (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)))
    (hu : NilpotentEndDifference (End.of (ModuleCat.ofHom u))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB))))) :
    NilpotentEndDifference (End.of (ModuleCat.ofHom u))
      (End.of (ModuleCat.ofHom
        (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)))) := by
  have hdiff : (evenMapH _ (rTensor_mem_evenEnds hvA B) + evenMapH _ (lTensor_mem_evenEnds A hvB)) -
      (evenMapH _ (rTensor_mem_evenEnds huA B) + evenMapH _ (lTensor_mem_evenEnds A huB)) =
      evenMapH _ (rTensor_mem_evenEnds ((evenEnds A).sub_mem hvA huA) B) +
        evenMapH _ (lTensor_mem_evenEnds A ((evenEnds B).sub_mem hvB huB)) := by
    rw [← evenMapH_rTensor_sub huA hvA, ← evenMapH_lTensor_sub huB hvB]
    abel
  refine nilpotentEndDifference_moduleCat_perturb_target_finite u hcomm hu ?_
  rw [hdiff]
  exact evenTensorSlotSum_locallyNilpotent ((evenEnds A).sub_mem hvA huA)
    ((evenEnds B).sub_mem hvB huB) hnA hnB

end FieldTensorBridge

end NilpotentStability

end ExoticS4.Strict.VerdierTelescopeBridge
