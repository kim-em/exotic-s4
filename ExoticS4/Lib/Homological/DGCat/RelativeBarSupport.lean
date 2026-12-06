module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarConvergence
public import Mathlib.RingTheory.Support

/-!
# Support detected in the relative augmentation tower

After testing with a right module, the relative remainder steps kill every class
at finite length. Exactness of the augmentation triangles then detects support in
one of the tested induced terms (F l.3022–3041).
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C D : DGCat k} {R : Type*} [CommRing R]

/-- If the source functor covers the objects and the exterior symbol actions make
the augmentation and remainder maps linear, a prime supporting the original bar
supports some tested induced term. This detects support before the comparison of
these terms with individual derived symbol-relative strings (F l.3022–3041). -/
theorem DGFunctor.exists_mem_support_relativeAug (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    (aug : ∀ i, (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H →ₗ[R]
      (barTensor M (F.relativeRemainder L i)).H)
    (step : ∀ i, (barTensor M (F.relativeRemainder L i)).H →ₗ[R]
      (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ i, p ∈ Module.support R
      (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H := by
  by_contra hterms
  obtain ⟨ξ, hξ⟩ := Module.mem_support_iff'.mp hp
  have preserve (i : ℕ) (η : (barTensor M (F.relativeRemainder L i)).H)
      (hη : ∀ t ∉ p.asIdeal, t • η ≠ 0) (s : R) (hs : s ∉ p.asIdeal) :
      s • step i η ≠ 0 := by
    intro hz
    have hz' : (barMap M (F.relativeRemainderStep L i)).mapH (s • η) = 0 :=
      (hstep i (s • η)).symm.trans ((map_smul (step i) s η).trans hz)
    obtain ⟨u, hu⟩ := F.exists_mapH_eq_of_relativeRemainderStep M L i hz'
    obtain ⟨t, ht, htu⟩ := (Module.notMem_support_iff'.mp fun hp' => hterms ⟨i, hp'⟩) u
    have hau : aug i u = s • η := (haug i u).trans hu
    exact hη (t * s) (fun hts => (p.isPrime.mem_or_mem hts).elim ht hs)
      (by rw [mul_smul, ← hau, ← map_smul (aug i), htu, map_zero])
  have survive (r : ℕ) : ∀ s ∉ p.asIdeal, s • (F.relativeRemainderTrans M L 0 r).mapH ξ ≠ 0 :=
    Nat.rec (by simpa only [DGFunctor.relativeRemainderTrans, Hom.mapH_id] using hξ)
      (fun r ih => by
        simpa only [DGFunctor.relativeRemainderTrans, Hom.mapH_comp, ← hstep] using
          preserve (0 + r) _ ih) r
  obtain ⟨r, hr⟩ := F.relativeRemainderTrans_eventually_zero hsurj M L 0 ξ
  exact survive r 1 (Ideal.ne_top_iff_one p.asIdeal |>.mp p.isPrime.ne_top)
    (by rw [hr, smul_zero])

end ExoticS4.DGCat
