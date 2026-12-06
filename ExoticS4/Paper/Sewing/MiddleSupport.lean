module

public import ExoticS4.Paper.Sewing.MiddleLocalization
public import ExoticS4.Lib.Homological.DGCat.BarStringSupport
public import ExoticS4.Spikes.DiagonalCofiber

/-! # The common-prime test for C8

The surviving exterior support detects a symbol-relative string term.
Only a prime on that string is used to test the middle denominator.
This is the factor clause of F:5.1 in the middle-diagonal argument
(X l.3473–3486).
-/

@[expose] public section

namespace ExoticS4.Sewing

open DGCat Strict TensorProduct Spikes.R19

variable {k : Type} [Field k] {A Aa D : DGCat k}

/-- If the relative strings detect the support of the paired cofiber, and
their primes restrict into the support of the actual inserted factor,
one can apply the middle fraction and transport calculation to those
restrictions. Here `x i, y i` are the two middle objects of string `i`
(X l.3468–3524, F l.3001–3009, 3027–3034). -/
theorem middleLocalization_quasiIso_of_strings (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule)
    {R S E : Type*} [CommRing R] [CommRing S] [Algebra k S] [CommRing E]
    [Module R (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H]
    (sym : EvenSymbolData k S A) (a : Submonoid S) (d : Submonoid E)
    {I : Type*} (T N : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module (T i) (N i)] [∀ i, IsScalarTower R (T i) (N i)]
    (x y : I → A.Obj) (middle : ∀ i, S ⊗[k] S →+* T i)
    (outside : ∀ i, E →+* T i)
    (units : ∀ i g, g ∈ d → IsUnit (outside i g))
    (invertible : ∀ i, letI := dgModuleMa sym j (x i) (y i)
      ∀ w : targetSubmonoid k a,
        Function.Bijective (fun z : (Aa.Hom (j.obj (x i)) (j.obj (y i))).H =>
          (w : S ⊗[k] S) • z))
    (fractions : ∀ i,
      letI := dgModuleM0 sym (x i) (y i)
      letI := dgModuleMa sym j (x i) (y i)
      Function.Bijective (universalFractionMap (targetSubmonoid k a)
        (dgMapPhi sym j (x i) (y i)) (invertible i)))
    (endDifference : ∀ i, letI := dgModuleM0 sym (x i) (y i)
      ∀ s : S, ∀ z : (A.Hom (x i) (y i)).H,
        ∃ n : ℕ, (targetSlotMap k S s - sourceSlotMap k S s) ^ n • z = 0)
    (detect : ∀ p ∈ Module.support R
      (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H,
      ∃ i, p ∈ Module.support R (N i))
    (factor : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
      letI := dgModuleCone sym j (x i) (y i)
      q.comap (middle i) ∈ Module.support (S ⊗[k] S)
        (GComplex.cone (j.map (x i) (y i))).H)
    (transport : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
      ∀ f ∈ a, ∃ g ∈ d, middle i (sourceSlotMap k S f) - outside i g ∈ q.asIdeal) :
    (middleLocalizationMap j M P L).QuasiIso := by
  exact (middleLocalization_quasiIso_iff j M P L).2 (fun ξ =>
    let h := (Module.support_eq_empty_iff (R := R)).mp
      (Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
        (detect p hp).elim fun i hi =>
          ((mem_support_iff_exists_support_comap_le (T := T i) p).mp hi).elim
            fun q hq => dg_diagonal_cofiber_contradiction sym j (x i) (y i) a d
              (outside i) (units i) (invertible i) (fractions i) (endDifference i)
              (middle i) q (factor i q hq.1) (transport i q hq.1))
    h.elim ξ 0)

/-- Transport a whole ground-coefficient Heegaard test by moving each word
to its prescribed exterior representative (X l.3431–3446, 3519–3524).
The same polynomial, reindexed on the exterior surfaces of one color,
passes the original pin test and has the same value modulo the string prime. -/
theorem rename_middle_test {B K T : Type*} [CommRing B] [CommRing K] [IsDomain K] [CommRing T]
    {I J : Type*} (representative : I → J) (groundPin : B →+* K) (groundString : B →+* T)
    (pinMiddle : I → K) (pinOutside : J → K)
    (middle : I → T) (outside : J → T) (q : PrimeSpectrum T)
    (atPin : ∀ i, pinMiddle i = pinOutside (representative i))
    (atPrime : ∀ i, middle i - outside (representative i) ∈ q.asIdeal)
    (f : MvPolynomial I B) (hf : f ∈ pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)) :
    MvPolynomial.rename representative f ∈
        pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinOutside) ∧
      MvPolynomial.eval₂Hom groundString middle f -
        MvPolynomial.eval₂Hom groundString outside (MvPolynomial.rename representative f) ∈
          q.asIdeal := by
  exact And.intro
    (show MvPolynomial.eval₂Hom groundPin pinOutside (MvPolynomial.rename representative f) ≠ 0
      from by
        have h : pinOutside ∘ representative = pinMiddle := (funext atPin).symm
        simpa only [MvPolynomial.eval₂Hom_rename, h] using
          (show MvPolynomial.eval₂Hom groundPin pinMiddle f ≠ 0 from hf))
    (Ideal.Quotient.eq.mp (by
      simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_rename] using
        DFunLike.congr_fun
          (MvPolynomial.ringHom_ext
            (f := (Ideal.Quotient.mk q.asIdeal).comp (MvPolynomial.eval₂Hom groundString middle))
            (g := (Ideal.Quotient.mk q.asIdeal).comp
              (MvPolynomial.eval₂Hom groundString (outside ∘ representative)))
            (fun _ => by simp)
            (fun i => by simpa using Ideal.Quotient.eq.mpr (atPrime i))) f))

end ExoticS4.Sewing
