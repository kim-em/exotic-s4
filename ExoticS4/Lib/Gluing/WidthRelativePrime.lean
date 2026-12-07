module

public import ExoticS4.Lib.Homological.DGCat.RelativeTermCohomology
public import ExoticS4.Lib.Homological.DGCat.BarStringSupport
public import ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces

/-!
# Testing the leading inverse on a derived string

At X 2237–2244 the exterior equations and the Laurent coefficient have to
be read in the same residue domain. F 3002–3007 gives only containment of
the contraction in the exterior prime. Membership in that exterior prime
does not descend along this containment.
-/

public section

namespace ExoticS4.DGCat.DGFunctor

variable {k : Type} [Field k] {C D : DGCat k} (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {R : Type} [CommRing R]

local notation "Rem" i => GComplex.H (barTensor M (F.relativeRemainder L i))
local notation "Ind" i =>
  GComplex.H (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i))))
local notation "Term" i => GComplex.H (barTensor (F.restrictRight M) (F.relativeLeftTerm L i))

/-- Apply the derived relative augmentation of #806, then select a prime of
a string summand. A support cover allows a filtered presentation of the
term as well as a direct-sum decomposition. The chosen prime belongs to
this very string, including classes in higher Tor (F 3022–3041). -/
theorem exists_relative_string_prime
    (surj : Function.Surjective F.obj)
    [∀ i, Module R (Rem i)] [∀ i, Module R (Ind i)] [∀ i, Module R (Term i)]
    (aug : ∀ i, (Ind i) →ₗ[R] (Rem i))
    (step : ∀ i, (Rem i) →ₗ[R] (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (linear : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    {I : ℕ → Type} {A H : (n : ℕ) → I n → Type}
    [∀ i s, CommRing (A i s)] [∀ i s, Algebra R (A i s)]
    [∀ i s, AddCommGroup (H i s)] [∀ i s, Module R (H i s)]
    [∀ i s, Module (A i s) (H i s)] [∀ i s, IsScalarTower R (A i s) (H i s)]
    (cover : ∀ i p, p ∈ Module.support R (Term i) → ∃ s, p ∈ Module.support R (H i s))
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (Rem 0)) :
    ∃ i s, ∃ q ∈ Module.support (A i s) (H i s),
      (q.comap (algebraMap R (A i s))).asIdeal ≤ p.asIdeal :=
  let ⟨i, hi⟩ := F.exists_mem_support_relativeLeftTerm surj M L aug step haug hstep linear p hp
  let ⟨s, hs⟩ := cover i p hi
  let ⟨q, hq, hqp⟩ := (mem_support_iff_exists_support_comap_le (T := A i s) p).mp hs
  ⟨i, s, q, hq, hqp⟩

/-- Regularity of the exterior Laurent reading and the shifted leading
inverse exclude a common string prime. The equations of each of the
three pages and the exterior are imposed in the same string ring. The
inverse can be represented by any symbol satisfying the inverse relation
at that prime (X 2228–2243). -/
theorem no_prime_of_signed_leading {A : Type*} [CommRing A] {width : ℕ} (hw : 0 < width)
    (coeff : ℤ → A) (inverse : A) (q : PrimeSpectrum A)
    (exterior : Ideal A) (pages : Fin 3 → Ideal A)
    (exterior_eq : exterior ≤ q.asIdeal) (page_eq : ∀ j, pages j ≤ q.asIdeal)
    (regular : exterior ≤ q.asIdeal → (∀ j, pages j ≤ q.asIdeal) →
      ∀ j : ℤ, j < 0 → coeff j ∈ q.asIdeal)
    (inv_eq : coeff (-(width : ℤ)) * inverse - 1 ∈ q.asIdeal) : False :=
  have lead := regular exterior_eq page_eq (-(width : ℤ)) (by omega)
  have one : (1 : A) ∈ q.asIdeal :=
    sub_sub_cancel (coeff (-(width : ℤ)) * inverse) 1 ▸
      q.asIdeal.sub_mem (q.asIdeal.mul_mem_right inverse lead) inv_eq
  q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 one)

/-- Without fixing an exterior prime, every surviving dg sewing has a surviving
graded sewing. Descend the top length of the individual class. This requires
no lift of an exterior action (F 3017–3021, 3039–3048). -/
theorem acyclic_of_graded_bar
    (h : (barTensor M.cohomology L.cohomology).Acyclic) : (barTensor M L).Acyclic :=
  have lower (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
      ξ ∈ barLengthBelowH M L n :=
    let ⟨⟨x, hz⟩, hx, he⟩ := hξ
    he ▸ barLengthH_lower_of_pageTwo_zero M L n hx hz
      ((barPageTwoToGradedPairing_injective M L n)
        ((h _).trans (map_zero (barPageTwoToGradedPairing M L n)).symm))
  fun ξ =>
    let ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
    Nat.rec (fun h₀ => by simpa using lower 0 ξ h₀)
      (fun i ih hi => ih (by simpa using lower (i+1) ξ hi)) n hn

/-- At least one genuine derived relative term of the graded sewing survives
if the geometric dg bar survives. All actions used to select this term are
ground-field actions; the signed exterior and interior symbols are needed
on its strings (F 3022–3041, X 2238–2243). -/
theorem exists_nontrivial_graded_relativeTerm {A : DGCat k}
    (S : DGFunctor A D.cohomologyCategory) (surj : Function.Surjective S.obj)
    (h : ¬ (barTensor M L).Acyclic) :
    ∃ i, Nontrivial (barTensor (S.restrictRight M.cohomology)
      (S.relativeLeftTerm L.cohomology i)).H :=
  have nonzero : Nontrivial (barTensor M.cohomology L.cohomology).H :=
    not_subsingleton_iff_nontrivial.mp fun hz =>
      h (acyclic_of_graded_bar M L (fun _ => hz.elim _ _))
  let ⟨p, hp⟩ := (Module.nonempty_support_iff (R := k)).2 nonzero
  let ⟨i, hi⟩ := S.exists_mem_support_relativeLeftTerm surj M.cohomology L.cohomology
    (fun i => (barMap M.cohomology (S.relativeAug (S.relativeRemainder L.cohomology i))).mapH)
    (fun i => (barMap M.cohomology (S.relativeRemainderStep L.cohomology i)).mapH)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i r ξ => (S.testedRelativeTermCohomology M.cohomology L.cohomology i).map_smul r ξ)
    p hp
  ⟨i, Module.nonempty_support_iff.mp ⟨p, hi⟩⟩

end ExoticS4.DGCat.DGFunctor
