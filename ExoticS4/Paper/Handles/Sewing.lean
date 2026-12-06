/-
Paper X, Section 9: counit and cable resolutions with their test-module actions.
-/
module

public import ExoticS4.Paper.Handles.Relative
public import ExoticS4.Lib.Homological.DGCat.ConeComposition

/-!
# Sewing resolutions with relative bounds

The counit layer `f d^n r[n]` has `n` positive entries and a suspension costing `n`
(X l.5749–5759). Lemma 9.1 supplies cells shifted by at least `n` before that suspension.
Proposition 9.2 therefore gives nonnegative representable cells **with their actions**.
`CounitResolution` records the resulting tested filtration of a specified module, replacing
unrelated `sewingLayer n` complexes. Constructing the coend (9.1) and this resolution from
collar placements still requires the stable-category and enriched Yoneda constructions.

For Proposition 9.3 the unit factors through the first stage of the tested
target filtration. Its cofiber there has bound zero, because the other diagonal
blocks can contribute in degree zero (X l.5998–6003). The positive target layers
already suffice to propagate this bound to the total unit cofiber.
-/

@[expose] public section

namespace ExoticS4.Handles

variable {k : Type} [Field k] {C : DGCat k}

/-- Relative conclusion of the cells in Lemma 9.1 and Proposition 9.2, with the
filtration tied to the sewing module `M` (X l.5796–5839). All layers include the bar shift. -/
structure CounitResolution (M : C.RightModule) where
  layer : ℕ → C.RightModule
  layer_bound : ∀ n, (layer n).HasRelativeBound 0
  tested_filtration : ∀ T : C.LeftModule, T.CohGE 0 →
    GComplex.Filtered (DGCat.barTensor M T) (fun n => DGCat.barTensor (layer n) T)

/-- Proposition 9.2: relative nonnegativity of the specified sewing module. The
endomorphism action is retained by the tested filtration, X l.5837–5839. -/
theorem CounitResolution.bound {M : C.RightModule} (P : CounitResolution M) :
    M.HasRelativeBound 0 :=
  right_bound_of_filtered P.tested_filtration P.layer_bound

/-- The tested cable counit filtration, with the specified unit placed in stage
zero (X l.5975–6007). Only its stage-zero cofiber requires a separate test;
the later layers are the target layers. -/
structure CableResolution {R : C.LeftModule} {J : C.LeftModule} (unit : J.Hom R) where
  targetLayer : ℕ → C.LeftModule
  target_layer_bound : ∀ n, (targetLayer n).HasRelativeBound 0
  target_filtration : ∀ T : C.RightModule, T.CohGE 0 →
    ∃ F : GComplex.Filtration (DGCat.barTensor T R),
      GComplex.QuasiIsomorphic (DGCat.barTensor T (targetLayer 0)) (F.stage 0) ∧
      (∀ n, GComplex.QuasiIsomorphic (DGCat.barTensor T (targetLayer (n + 1)))
        (GComplex.cone (F.next n))) ∧
      ∃ u₀ : GComplex.Hom (DGCat.barTensor T J) (F.stage 0),
        (F.incl 0).comp u₀ = DGCat.barMap T unit ∧ (GComplex.cone u₀).CohGE 0

/-- The relative bounds of Proposition 9.3 follow from a single tested
filtration and the length-zero unit comparison (X l.6003–6010). -/
theorem CableResolution.bounds {R J : C.LeftModule} {unit : J.Hom R}
    (P : CableResolution unit) :
    R.HasRelativeBound 0 ∧ (DGCat.LeftModule.cone unit).HasRelativeBound 0 := by
  have hR : R.HasRelativeBound 0 := left_bound_of_filtered
    (fun T hT => by
      obtain ⟨F, h0, hn, _⟩ := P.target_filtration T hT
      exact ⟨F, h0, hn⟩) P.target_layer_bound
  refine ⟨hR, fun T hT => ?_⟩
  obtain ⟨F, _, hn, u₀, hu₀, hcone₀⟩ := P.target_filtration T hT
  have hpos (n : ℕ) : (GComplex.cone (F.next n)).CohGE 0 :=
    GComplex.CohGE.of_quasiIsomorphic (hn n) (P.target_layer_bound (n + 1) T hT)
  apply GComplex.CohGE.of_surjective _ (DGCat.leftBarCone_quasiIso T unit).2
  apply (DGCat.barMap T unit).cone_cohGE_of_exact
  · intro m hm η hη
    rw [hR T hT m hm, Submodule.mem_bot] at hη
    exact ⟨0, zero_mem _, (map_zero _).trans hη.symm⟩
  · intro m hm ξ hξ hzero
    exact GComplex.injective_of_cone_cohGE u₀ (hcone₀.mono hm) ξ hξ
      (F.incl_zero_injective (fun n => (hpos n).mono hm) _ (u₀.mapH_mem_Hδ hξ)
        (by rwa [← GComplex.Hom.mapH_comp, hu₀]))

end ExoticS4.Handles
