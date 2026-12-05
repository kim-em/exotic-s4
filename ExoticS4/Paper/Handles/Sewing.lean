/-
Paper X, Section 9: counit and cable resolutions with their test-module actions.
-/
module

public import ExoticS4.Paper.Handles.Relative

/-!
# Sewing resolutions with relative bounds

The counit layer `f d^n r[n]` has `n` positive entries and a suspension costing `n`
(X l.5749–5759). Lemma 9.1 supplies cells shifted by at least `n` before that suspension.
Proposition 9.2 therefore gives nonnegative representable cells **with their actions**.
`CounitResolution` records the resulting tested filtration of a specified module, replacing
unrelated `sewingLayer n` complexes. Constructing the coend (9.1) and this resolution from
collar placements still requires the stable-category and enriched Yoneda constructions.

For Proposition 9.3 the unit cofiber has a different length-zero layer from the target.
`CableResolution` keeps both filtrations. Its cofiber layer has bound **zero**, including
at length zero; it must not be strengthened to one, because other diagonal blocks of the
collar resolution contribute (X l.5998–6002).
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

/-- Proposition 9.3's two tested resolutions, X l.5941–6010. The unit cofiber uses its
own length-zero term. `unit` is the actual unit map, not an unrelated closed class. -/
structure CableResolution {R : C.LeftModule} {J : C.LeftModule} (unit : J.Hom R) where
  targetLayer : ℕ → C.LeftModule
  unitCofiberLayer : ℕ → C.LeftModule
  target_layer_bound : ∀ n, (targetLayer n).HasRelativeBound 0
  unit_cofiber_layer_bound : ∀ n, (unitCofiberLayer n).HasRelativeBound 0
  target_filtration : ∀ T : C.RightModule, T.CohGE 0 →
    GComplex.Filtered (DGCat.barTensor T R) (fun n => DGCat.barTensor T (targetLayer n))
  unit_cofiber_filtration : ∀ T : C.RightModule, T.CohGE 0 →
    GComplex.Filtered (DGCat.barTensor T (DGCat.LeftModule.cone unit))
      (fun n => DGCat.barTensor T (unitCofiberLayer n))

/-- Proposition 9.3, relative part, X l.5855–5858, 6003–6010. The construction of the
resolutions, their geometric unit identification, and the separate `h ≤ 0` assertion are
not consequences of this theorem. -/
theorem CableResolution.bounds {R J : C.LeftModule} {unit : J.Hom R}
    (P : CableResolution unit) :
    R.HasRelativeBound 0 ∧ (DGCat.LeftModule.cone unit).HasRelativeBound 0 :=
  ⟨left_bound_of_filtered P.target_filtration P.target_layer_bound,
    left_bound_of_filtered P.unit_cofiber_filtration P.unit_cofiber_layer_bound⟩

end ExoticS4.Handles
