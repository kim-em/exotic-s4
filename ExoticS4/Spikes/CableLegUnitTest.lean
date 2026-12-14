module

public import ExoticS4.Lib.Algebra.TwistedCocenterCount
public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Paper.Handles.CableLegs
public import Mathlib.RingTheory.Localization.Basic

/-!
# The order-zero cable unit

The unit of Proposition 9.3 uses the two squared-trace jet rings with joint ordinary
denominators (X l.5850–5855). Order zero uses only the constant squared traces and
those denominators. In the twisted cocenter of Lemma 10.5 the all-even part comes
from the squared traces, while the class `b` has fixed label `(1, 1; 1)`
(X l.6314–6339).
-/

@[expose] public noncomputable section

namespace ExoticS4.TwistedCocenterCount.CableCocenterAlg

variable {k : Type*} [CommRing k]

/-- The order-zero leg inclusion after inverting the same squared-trace denominators
on both sides (X l.5850–5855, 6314–6317). -/
def localizedTraceInclusion (M : Submonoid (MvPolynomial (Fin 2) k)) :
    Localization M →+* Localization (M.map (ofPoly (R := k)).toRingHom) :=
  IsLocalization.map _ (ofPoly (R := k)).toRingHom (Submonoid.le_comap_map M)

/-- In the presentation of Lemma 10.5, the order-zero part of the two-leg unit
misses the class of the odd fixed label `(1, 1; 1)`. Clearing joint ordinary
denominators makes its odd coefficient a product of denominators, which is
nonzero for a nontrivial localization (X l.6314–6339). -/
theorem localized_b_not_mem_range (M : Submonoid (MvPolynomial (Fin 2) k))
    (hM : (0 : MvPolynomial (Fin 2) k) ∉ M) :
    algebraMap (CableCocenterAlg k)
        (Localization (M.map (ofPoly (R := k)).toRingHom)) b ∉
      Set.range (localizedTraceInclusion M) := by
  rintro ⟨x, hx⟩
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj M x
  have hbd := congrArg (localizedTraceInclusion M) hd
  rw [map_mul, hx] at hbd
  simp only [localizedTraceInclusion, IsLocalization.map_eq, ← map_mul] at hbd
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (M.map (ofPoly (R := k)).toRingHom) _).mp hbd
  obtain ⟨q, hq, hqc⟩ := c.property
  rw [← hqc] at hc
  have hodd : q * (d : MvPolynomial (Fin 2) k) = 0 := by
    simpa using congrArg CableCocenterAlg.odd hc
  exact hM (hodd ▸ M.mul_mem hq d.property)

open DGCat GComplex.RayReduction Handles in
/-- For the actual graded leg source, a comparison with the localized cocenter that
sends the degree-zero unit image into the squared traces rules out strictness
(X l.3804–3806, 5850–5855, 6314–6339). -/
theorem legFunctor_not_strict {K : Type} [Field K]
    {tests : Set (MvPolynomial (Fin 2) K)}
    (hM : (0 : MvPolynomial (Fin 2) K) ∉ Submonoid.closure tests)
    {D : DGCat K} (F : DGFunctor (CableLegs.category tests) D)
    (e : (D.Hom (F.obj ()) (F.obj ())).Hdeg 0 0 ≃
      Localization ((Submonoid.closure tests).map (ofPoly (R := K)).toRingHom))
    (he : ∀ x (hx : x ∈ ((CableLegs.category tests).Hom () ()).Hdeg 0 0),
      e ⟨(F.map () ()).mapH x, (F.map () ()).mapH_mem_Hdeg hx⟩ ∈
        Set.range (localizedTraceInclusion (Submonoid.closure tests))) :
    ¬ F.IsStrict := by
  intro hs
  have hreg : ((CableLegs.category tests).yoneda ()).CohGE 0 :=
    fun _ => GComplex.ofOrderGrading_cohGE (CableLegs.presentation tests).homogeneousPart
      (CableLegs.presentation tests).homogeneousPart_isInternal
  have hcone : (GComplex.cone (F.map () ())).CohGE 1 :=
    GComplex.CohGE.of_surjective (yonedaAug (F.rightCofiber ()) ())
      (yonedaAug_quasiIso _ _).2 ((hs ()).2 _ hreg)
  let bClass := e.symm (algebraMap (CableCocenterAlg K) _ b)
  obtain ⟨x, hx, hxb⟩ := cone_surjective_of_Hdeg_cone_eq_bot (F.map () ())
    (Hdeg_eq_bot_of_CohGE hcone (by decide)) bClass.property
  have hsame : ⟨(F.map () ()).mapH x, (F.map () ()).mapH_mem_Hdeg hx⟩ = bClass :=
    Subtype.ext hxb
  exact localized_b_not_mem_range _ hM (by
    simpa only [hsame, bClass, Equiv.apply_symm_apply] using he x hx)

end ExoticS4.TwistedCocenterCount.CableCocenterAlg
