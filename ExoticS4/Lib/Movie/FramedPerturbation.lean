/-
Framed-germ transport for small embedded perturbations (F l.587-598).
-/
module

public import ExoticS4.Lib.Movie.EmbeddedPerturbation
public import ExoticS4.Lib.Lasagna.Map

/-!
# Perturbing the actual framed surface

The ambient small-displacement lemma acts on the existing `SurfaceData`, carrying
its entire defining germ and its holes together. It gives equality of germs on the
protected exterior, not just equality of tangent kernels. The compact carrier may
have boundary along holes. Construction of a Morse/projection-generic displacement
and the event/slab realization still remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology NNReal

/-- F l.587-598: a supplied small displacement of the compact carrier is realized
by a relative ambient diffeotopy of the actual framed germ. Holes move by that same
map. On the exterior of `U` both the motion and the full defining function are fixed.
This is a realization adapter, with the analytic smallness hypothesis explicit. -/
theorem exists_relativeFramedDisplacement {S : SurfaceData E4} {hole U : Set E4}
    (hS : IsFramedSurface S hole) (hcarrier : IsCompact S.carrier)
    {u : E4 → E4} (hu : ContDiff ℝ ∞ u) {k : ℝ≥0}
    (hlip : LipschitzWith k u) (hk : k < 1) (hcompact : HasCompactSupport u)
    (hU : IsOpen U) (hsupp : tsupport u ⊆ U) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4, ∃ K : Set E4, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      IsFramedSurface (S.map Φ.final.toEquiv) (Φ.final '' hole) ∧
      (S.map Φ.final.toEquiv).carrier = (fun x => x + u x) '' S.carrier ∧
      (∀ x, (S.map Φ.final.toEquiv).f (Φ.final x) = S.f x) ∧
      ∀ x ∉ U, (S.map Φ.final.toEquiv).f x = S.f x := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    exists_relativeDisplacement hu hlip hk hcompact hU hsupp hcarrier
  have hfinal (x : E4) (hx : x ∈ S.carrier) : Φ.final x = x + u x := by
    simpa only [Diffeotopy.final_apply, Set.Icc.coe_one,
      unitInterval.smoothTransition_one, one_smul] using hΦ 1 x hx
  refine ⟨Φ, K, hK, hout, hfix, hS.map Φ.final, ?_, ?_, ?_⟩
  · exact Set.image_congr hfinal
  · exact fun x => congrArg S.f (Φ.final.symm_apply_apply x)
  · intro x hx
    have hfx : Φ.final x = x := by
      simpa only [Diffeotopy.final_apply] using hfix 1 x hx
    exact congrArg S.f ((congrArg Φ.final.symm hfx).symm.trans
      (Φ.final.symm_apply_apply x))

end ExoticS4.Movie
