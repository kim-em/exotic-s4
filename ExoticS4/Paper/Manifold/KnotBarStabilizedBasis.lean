import ExoticS4.Paper.Manifold.KnotBarStabilization
import ExoticS4.Paper.Manifold.KnotBarPantsRealization

/-! # Based generator allocation after knot-bar stabilization

X 1500–1504 and 1513–1522 require seven reserved generators with trivial
ambient images. This module allocates them from the actual stabilization
basis and transports its inclusion to the marked bar basepoint. Smooth
planar-graph pants and realization by handle slides remain separate.
-/

namespace ExoticS4.KnotBar

private theorem old_surjective_of_reserved_trivial {α β G : Type*} [Group G]
    (φ : FreeGroup (α ⊕ β) →* G) (hφ : Function.Surjective φ)
    (hβ : ∀ b, φ (FreeGroup.of (.inr b)) = 1) :
    Function.Surjective (FreeGroup.lift (fun a : α => φ (FreeGroup.of (.inl a)))) := by
  have hf : (FreeGroup.lift (fun a : α => φ (FreeGroup.of (.inl a)))).comp
      (FreeGroup.lift (Sum.elim FreeGroup.of (fun _ : β => 1))) = φ := by
    apply FreeGroup.ext_hom
    exact fun j => by cases j <;> simp [hβ]
  exact fun z => (hφ z).elim fun x hx =>
    ⟨FreeGroup.lift (Sum.elim FreeGroup.of (fun _ : β => 1)) x,
      (DFunLike.congr_fun hf x).trans hx⟩

/-- Allocate the seven reserved positions to new handles, retaining all old
positions in the unreserved part (X 1500–1504, 1513–1519). -/
noncomputable def Pants.stabilizedBasisEquiv {g k n : ℕ}
    (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k) :
    Pants.BasisLabel n ≃ Fin g ⊕ Fin k := by
  have hgen' : g + k = 27 + n := hgen
  let old : (Fin 20 ⊕ Fin n) ≃ Fin g ⊕ Fin (k - 7) :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_sum, Fintype.card_fin] using
        (show 20 + n = g + (k - 7) from by omega))
  let reserved : Satellite.BarGenerator ≃ Fin 7 :=
    Fintype.equivOfCardEq (by decide)
  exact ((Equiv.sumCongr old reserved).trans (Equiv.sumAssoc _ _ _)).trans
    (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.trans (finCongr (by omega))))

/-- Each reserved position is one of the new handles (X 1513–1519). -/
theorem Pants.stabilizedBasisEquiv_reserved {g k n : ℕ}
    (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k)
    (b : Satellite.BarGenerator) :
    ∃ j : Fin k, Pants.stabilizedBasisEquiv hgen hseven (.inr b) = .inr j := by
  exact ⟨_, rfl⟩

namespace BarRelativeStabilization

variable {H : CollaredGenusTwoEnd} {g r k n : ℕ}
  {S : BarHeegaardSplitting H g} {v : H.carrier} {hv : v ∈ S.positive}
  {basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩}
  {R : BarSurfaceRibbons S.surface r}
  (T : BarRelativeStabilization S v hv basis R k)

/-- The actual stabilized positive free basis with the pants vertex labels
and seven reserved new handles (X 1493–1495, 1513–1519). -/
noncomputable def knotPantsBasis (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k) :
    FreeGroup (Pants.BasisLabel n) ≃*
      PathGroup (T.splitting (Fin.last k)).positive ⟨v, T.point_mem⟩ :=
  (FreeGroup.freeGroupCongr (Pants.stabilizedBasisEquiv hgen hseven)).trans T.extendedBasis

/-- The positive inclusion with its actual based path to the ambient bar
basepoint (X 1512–1519). -/
noncomputable def knotPantsInclusion (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k)
    (δ : Path H.basepoint v) :
    FreeGroup (Pants.BasisLabel n) →* PathGroup H.carrier H.basepoint :=
  (PathGroup.conjPath δ).toMonoidHom.comp
    (((T.splitting (Fin.last k)).positiveInclusion T.point_mem).comp
      (T.knotPantsBasis hgen hseven).toMonoidHom)

/-- The based positive inclusion is still surjective after relabeling
(X 1513–1519). -/
theorem knotPantsInclusion_surjective (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k)
    (δ : Path H.basepoint v) : Function.Surjective (T.knotPantsInclusion hgen hseven δ) :=
  (PathGroup.conjPath δ).surjective.comp
    (T.positive_surjective.comp (T.knotPantsBasis hgen hseven).surjective)

/-- The reserved pants generators have trivial ambient images at the
marked basepoint (X 1513–1519). -/
theorem knotPantsInclusion_reserved (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k)
    (δ : Path H.basepoint v) (b : Satellite.BarGenerator) :
    T.knotPantsInclusion hgen hseven δ (FreeGroup.of (.inr b)) = 1 := by
  obtain ⟨j, hj⟩ := Pants.stabilizedBasisEquiv_reserved hgen hseven b
  simpa only [knotPantsInclusion, knotPantsBasis, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, FreeGroup.freeGroupCongr_apply,
    FreeGroup.map.of, hj, map_one] using congrArg (PathGroup.conjPath δ) (T.new_images j)

end BarRelativeStabilization

/-- Both algebraic changes of basis are available on the actual stabilized
positive handlebody at the marked ambient basepoint (X 1512–1522). This
establishes the based word equations, before constructing any smooth cuff. -/
theorem exists_stabilizedKnotPants_cuff_images
    {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂} {B : BarGroups}
    (e : BarGroups.MarkedEquiv (Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂) B)
    {i : Fin 2} (bar : MarkedBarSpace B i.castSucc)
    {g r k n : ℕ} (w : BarGroups.MarkedEquiv.KnotPantsWords (B := B) n i)
    {S : BarHeegaardSplitting bar.space g} {v : bar.space.carrier}
    {hv : v ∈ S.positive}
    {basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩}
    {R : BarSurfaceRibbons S.surface r}
    (T : BarRelativeStabilization S v hv basis R k)
    (hgen : g + k = Pants.genus n) (hseven : 7 ≤ k) :
    ∃ δ : Path bar.space.basepoint v,
      ∃ A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n),
        ∀ q, bar.groupEquiv (T.knotPantsInclusion hgen hseven δ (A (Pants.cuffWord q))) =
          e.knotPantsWord w (Pants.edge q).1 * (e.knotPantsWord w (Pants.edge q).2)⁻¹ := by
  let : LocallyPathConnectedSpace bar.space.carrier :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ℝ) bar.space.carrier
  let : PathConnectedSpace bar.space.carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let δ := PathConnectedSpace.somePath bar.space.basepoint v
  let φ := bar.groupEquiv.toMonoidHom.comp (T.knotPantsInclusion hgen hseven δ)
  have hφ : Function.Surjective φ :=
    bar.groupEquiv.surjective.comp (T.knotPantsInclusion_surjective hgen hseven δ)
  have hreserved : ∀ b, φ (FreeGroup.of (.inr b)) = 1 := fun b => by
    simpa only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_one] using
      congrArg bar.groupEquiv (T.knotPantsInclusion_reserved hgen hseven δ b)
  exact ⟨δ, e.exists_knotPants_cuff_images w φ
    (old_surjective_of_reserved_trivial φ hφ hreserved) hreserved⟩

end ExoticS4.KnotBar
