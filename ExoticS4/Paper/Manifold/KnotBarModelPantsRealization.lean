import ExoticS4.Paper.Manifold.KnotBarPositiveIdentification
import ExoticS4.Paper.Manifold.PlanarPositivePantsTransport
import ExoticS4.Paper.Manifold.KnotBarPantsRealization

/-! # Knot-bar realization from actual smooth model pants

The remaining input is the full smooth source pants and their cuff classes
in the model solid (X 1490–1496). The marked identification and exact
ambient basing then give the actual realization (X 1512–1522).
No existence of source pants is asserted here.
-/

open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar

variable {n : ℕ} {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
  {i : Fin 2} (bar : MarkedBarSpace B i.castSucc)
  (w : BarGroups.MarkedEquiv.KnotPantsWords (B := B) n i)
  (T : BarHeegaardSplitting bar.space (Pants.genus n)) (v : T.positive)
  (β_T : FreeGroup (Pants.BasisLabel n) ≃* PathGroup T.positive v)
  (δ : Path bar.space.basepoint v.val)
  (c : Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n))
  (σ : ∀ r, Path (Pants.modelCutBasepoint n) (c r 1).val)
  (D : SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) c)
  {β_M : FreeGroup (Pants.BasisLabel n) ≃*
    PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n)}

/-- The target marked positive inclusion, before prescribing the vertex
words (X 1513–1519). This is defined on the actual supplied positive side. -/
def markedPositiveInclusion : FreeGroup (Pants.BasisLabel n) →* B.H i.castSucc :=
  bar.groupEquiv.toMonoidHom.comp ((PathGroup.conjPath δ).toMonoidHom.comp
    ((T.positiveInclusion v.property).comp β_T.toMonoidHom))

include D in
/-- After realizing the basis automorphism smoothly, actual model cuff
conjugacy gives the conjugate cuff equations in the marked ambient group
(X 1493–1496, 1512–1522). -/
theorem exists_transferredPants_conjugateCuffs
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (hc : ∀ r, IsConj (planarBasedCuffClass c σ r)
      (β_M (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))) :
    ∃ Q : BarPantsDecomposition T.surface (Pants.indexedPants n),
      ∀ r, IsConj (bar.groupEquiv (Q.cuffClass r))
        (markedPositiveInclusion bar T v β_T δ
          (A (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))) := by
  obtain ⟨F, η, hF⟩ := exists_smooth_marked_positive_identification T v β_T A β_M
  refine ⟨F.transferPants δ η c σ D, fun r => ?_⟩
  simpa only [markedPositiveInclusion, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    PlanarPositiveDiffeomorph.transferPants_cuffClass,
    F.basedAmbientMap_basis β_T A δ η (β_M := β_M) hF] using
      (bar.groupEquiv.toMonoidHom.comp (F.basedAmbientMap δ η)).map_isConj (hc r)

/-- Construct the actual knot-bar realization from complete smooth model
pants and the prescribed ambient basis images. Only the tails are adjusted
after transferring the fixed geometric pants (X 1493–1496, 1512–1522). -/
def KnotBarPantsRealization.ofSmoothModelPants
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (hc : ∀ r, IsConj (planarBasedCuffClass c σ r)
      (β_M (Pants.cuffWord ((Pants.edgeEquiv n).symm r))))
    (hA : ∀ q, markedPositiveInclusion bar T v β_T δ (A (Pants.cuffWord q)) =
      e.knotPantsWord w (Pants.edge q).1 * (e.knotPantsWord w (Pants.edge q).2)⁻¹) :
    KnotBarPantsRealization n e bar :=
  let hQ := exists_transferredPants_conjugateCuffs bar T v β_T δ c σ D (β_M := β_M) A hc
  KnotBarPantsRealization.ofConjugateCuffs e bar w T (Classical.choose hQ)
    (fun r => (hA ((Pants.edgeEquiv n).symm r)) ▸ Classical.choose_spec hQ r)

/-- The prescribed word assignment is retained definitionally
(X 1512–1522). In particular it can be `independentKnotPantsWords`. -/
@[simp] theorem KnotBarPantsRealization.ofSmoothModelPants_words
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (hc : ∀ r, IsConj (planarBasedCuffClass c σ r)
      (β_M (Pants.cuffWord ((Pants.edgeEquiv n).symm r))))
    (hA : ∀ q, markedPositiveInclusion bar T v β_T δ (A (Pants.cuffWord q)) =
      e.knotPantsWord w (Pants.edge q).1 * (e.knotPantsWord w (Pants.edge q).2)⁻¹) :
    (ofSmoothModelPants e bar w T v β_T δ c σ D (β_M := β_M) A hc hA).words = w := rfl

include D in
/-- Combine the already proved Nielsen prescription with smooth model
pants to construct a realization with the exact supplied words
(X 1493–1496, 1513–1522). The two inclusion hypotheses are the proved
outputs of the stabilized-basis allocation, not new topology admissions. -/
theorem exists_knotPantsRealization_of_modelPants
    (old_surjective : Function.Surjective (FreeGroup.lift
      (fun a : Fin 20 ⊕ Fin n => markedPositiveInclusion bar T v β_T δ (FreeGroup.of (.inl a)))))
    (reserved_trivial : ∀ b,
      markedPositiveInclusion bar T v β_T δ (FreeGroup.of (.inr b)) = 1)
    (hc : ∀ r, IsConj (planarBasedCuffClass c σ r)
      (β_M (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))) :
    ∃ R : KnotBarPantsRealization n e bar, R.words = w := by
  obtain ⟨A, hA⟩ := e.exists_knotPants_cuff_images w
    (markedPositiveInclusion bar T v β_T δ) old_surjective reserved_trivial
  exact ⟨KnotBarPantsRealization.ofSmoothModelPants e bar w T v β_T δ c σ D
    (β_M := β_M) A hc hA, rfl⟩

end ExoticS4.KnotBar
