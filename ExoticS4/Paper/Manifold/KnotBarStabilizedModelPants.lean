import ExoticS4.Paper.Manifold.KnotBarModelPantsRealization
import ExoticS4.Paper.Manifold.KnotBarStabilizedBasis

/-! # Smooth planar pants on the stabilized knot bar

The target basis and its ambient images are supplied by the actual relative
stabilization, rather than by additional hypotheses (X 1500–1522).
The source smooth pants and their solid cuff classes remain explicit inputs.
-/

open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar

variable {n : ℕ} {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
  (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
  {i : Fin 2} (bar : MarkedBarSpace B i.castSucc)
  (w : BarGroups.MarkedEquiv.KnotPantsWords (B := B) n i)
  (c : Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n))
  (σ : ∀ r, Path (Pants.modelCutBasepoint n) (c r 1).val)
  (D : SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) c)
  {β_M : FreeGroup (Pants.BasisLabel n) ≃*
    PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n)}
  (hc : ∀ r, IsConj (planarBasedCuffClass c σ r)
    (β_M (Pants.cuffWord ((Pants.edgeEquiv n).symm r))))

include D hc in
private theorem exists_modelPantsRealization_of_genus_eq {G : ℕ}
    (S : BarHeegaardSplitting bar.space G) (v : S.positive)
    (β : FreeGroup (Pants.BasisLabel n) ≃* PathGroup S.positive v)
    (δ : Path bar.space.basepoint v.val)
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n))
    (hgen : G = Pants.genus n)
    (hA : ∀ q, bar.groupEquiv
      (PathGroup.conjPath δ (S.positiveInclusion v.property (β (A (Pants.cuffWord q))))) =
      e.knotPantsWord w (Pants.edge q).1 * (e.knotPantsWord w (Pants.edge q).2)⁻¹) :
    ∃ R : KnotBarPantsRealization n e bar, R.words = w := by
  subst G
  exact ⟨KnotBarPantsRealization.ofSmoothModelPants e bar w S v β δ c σ D (β_M := β_M) A hc hA, rfl⟩

include D hc in
/-- Transfer the source smooth pants using the actual stabilized positive
basis and its prescribed images, retaining the supplied word assignment
definitionally (X 1493–1496, 1500–1522). No separate target surjectivity or
reserved-generator hypothesis is needed. -/
theorem exists_knotPantsRealization_of_stabilization
    {g r k : ℕ} {S : BarHeegaardSplitting bar.space g} {v : bar.space.carrier}
    {hv : v ∈ S.positive}
    {basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩}
    {ribbons : BarSurfaceRibbons S.surface r}
    (T : BarRelativeStabilization S v hv basis ribbons k)
    (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k) :
    ∃ R : KnotBarPantsRealization n e bar, R.words = w := by
  obtain ⟨δ, A, hA⟩ := exists_stabilizedKnotPants_cuff_images e bar w T hgen hseven
  exact exists_modelPantsRealization_of_genus_eq e bar w c σ D (β_M := β_M) hc
    (T.splitting (Fin.last k)) ⟨v, T.point_mem⟩ (T.knotPantsBasis hgen hseven) δ A hgen hA

/-- Given smooth source pants in every member of the model family, any
supplied initial splitting yields a realization of the prescribed words
at a sufficiently large genus (X 1500–1522). The initial positive basis,
stabilization, reserved positions and ambient basing paths are constructed
by existing results. This does not assert existence of the source pants. -/
theorem exists_knotPantsRealization_of_initialSplitting
    {g : ℕ} (S : BarHeegaardSplitting bar.space g)
    (words : ∀ n, BarGroups.MarkedEquiv.KnotPantsWords (B := B) n i)
    (cuffs : ∀ n, Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n))
    (tails : ∀ n r, Path (Pants.modelCutBasepoint n) (cuffs n r 1).val)
    (pants : ∀ n, SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (cuffs n))
    {β_M : ∀ n, FreeGroup (Pants.BasisLabel n) ≃*
      PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n)}
    (cuff_classes : ∀ n r, IsConj (planarBasedCuffClass (cuffs n) (tails n) r)
      (β_M n (Pants.cuffWord ((Pants.edgeEquiv n).symm r)))) :
    ∃ n, Pants.genus n = max 27 (g + 7) ∧
      ∃ R : KnotBarPantsRealization n e bar, R.words = words n := by
  obtain ⟨basis, _, n, k, hn, hk, hseven, ⟨T⟩⟩ :=
    exists_targetKnotBarStabilization_with_dualBasis S (BarSurfaceRibbons.empty S.surface)
  exact ⟨n, hn, exists_knotPantsRealization_of_stabilization e bar (words n)
    (cuffs n) (tails n) (pants n) (β_M := β_M n) (cuff_classes n) T (hk.trans hn.symm) hseven⟩

end ExoticS4.KnotBar
