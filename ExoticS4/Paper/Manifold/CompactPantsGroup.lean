import ExoticS4.Paper.Manifold.GenusTwoSurface
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.Analysis.Normed.Module.Ball.Radial.PuncturedBall

/-!
# The compact pants in the marked satellite bar

The compact surface in X l.857–870 includes in the plane punctured at zero and one.
Push each of the three disjoint ends out to radius one quarter in its own coordinate.
The deformation fixes the entire compact surface, including the attaching circle.
-/

open TauCeti Set
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.StandardMarking

private abbrev pushCoord (r : Fin 3) (t : I) (z : planarPants) :=
  puncturedBallPush (1 / 4) t (endCoord r z)

private theorem pushCoord_small {r : Fin 3} {z : planarPants} (t : I)
    (h : ‖endCoord r z‖ < 1 / 4) : pushCoord r t z ∈ endDisk :=
  ⟨norm_pos_iff.mpr (puncturedBallPush_ne_zero _ _ (endCoord_ne_zero r z.property)),
    (norm_puncturedBallPush_le _ _ _).trans_lt
      (max_lt (h.trans (by norm_num)) (by norm_num))⟩

private def pushEnd (r : Fin 3) (t : I) (z : planarPants) : planarPants :=
  ⟨fromEnd r (pushCoord r t z), by
    by_cases h : 1 / 4 ≤ ‖endCoord r z‖
    · simpa only [pushCoord, puncturedBallPush_of_le_norm t h, fromEnd_endCoord r z.property]
        using z.property
    · exact fromEnd_mem_pants r (pushCoord_small t (lt_of_not_ge h))⟩

private theorem pushEnd_fixed (r : Fin 3) (t : I) (z : planarPants)
    (h : 1 / 4 ≤ ‖endCoord r z‖) : pushEnd r t z = z :=
  Subtype.ext ((congrArg (fromEnd r) (puncturedBallPush_of_le_norm t h)).trans
    (fromEnd_endCoord r z.property))

private theorem pushEnd_zero (r : Fin 3) (z : planarPants) : pushEnd r 0 z = z :=
  Subtype.ext ((congrArg (fromEnd r) (puncturedBallPush_zero _ _)).trans
    (fromEnd_endCoord r z.property))

private theorem continuous_pushEnd (r : Fin 3) : Continuous fun x : I × planarPants ↦
    pushEnd r x.1 x.2 := by
  have he : Continuous fun z : planarPants ↦ endCoord r z := by
    fin_cases r
    · exact continuous_subtypeVal
    · exact continuous_subtypeVal.sub continuous_const
    · exact (continuous_const.mul continuous_subtypeVal).inv₀
        fun z ↦ mul_ne_zero (by norm_num) z.property.1
  have hw : Continuous fun x : I × planarPants ↦ pushCoord r x.1 x.2 :=
    continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_puncturedBallPush _ (endCoord_ne_zero r x.2.property)).comp
        (f := fun q : I × planarPants ↦ (q.1, endCoord r q.2))
        (continuous_fst.prodMk (he.comp continuous_snd)).continuousAt
  apply continuous_induced_rng.mpr
  fin_cases r
  · exact hw
  · exact hw.add continuous_const
  · exact (continuous_const.mul hw).inv₀ fun x ↦ mul_ne_zero (by norm_num)
      (puncturedBallPush_ne_zero _ _ (endCoord_ne_zero _ x.2.property))

private theorem pushEnd_one_le (r s : Fin 3) (z : planarPants)
    (hs : r = s ∨ 1 / 4 ≤ ‖endCoord s z‖) :
    1 / 4 ≤ ‖endCoord s (pushEnd r 1 z)‖ := by
  by_cases h : 1 / 4 ≤ ‖endCoord r z‖
  · rw [pushEnd_fixed _ _ _ h]
    exact hs.elim (fun e ↦ e ▸ h) id
  have hw := pushCoord_small (r := r) (z := z) 1 (lt_of_not_ge h)
  have he : endCoord r (pushEnd r 1 z) = pushCoord r 1 z := endCoord_fromEnd r hw
  rcases eq_or_ne r s with rfl | hne
  · rw [he]
    exact le_norm_puncturedBallPush_one _ (endCoord_ne_zero _ z.property)
  · by_contra! hlt
    exact endCoords_disjoint (pushEnd r 1 z).property hne
      ⟨he ▸ hw, norm_pos_iff.mpr (endCoord_ne_zero s (pushEnd r 1 z).property), by linarith⟩

private def deform (t : I) (z : planarPants) : planarPants :=
  pushEnd 2 t (pushEnd 1 t (pushEnd 0 t z))

private theorem continuous_deform : Continuous fun x : I × planarPants ↦ deform x.1 x.2 :=
  have h₀ := continuous_pushEnd 0
  have h₁ : Continuous fun x : I × planarPants ↦ pushEnd 1 x.1 (pushEnd 0 x.1 x.2) :=
    (continuous_pushEnd 1).comp (f := fun x : I × planarPants ↦ (x.1, pushEnd 0 x.1 x.2))
      (continuous_fst.prodMk h₀)
  (continuous_pushEnd 2).comp (f := fun x : I × planarPants ↦
    (x.1, pushEnd 1 x.1 (pushEnd 0 x.1 x.2))) (continuous_fst.prodMk h₁)

private theorem deform_one_mem (z : planarPants) : (deform 1 z : ℂ) ∈ compactPants := by
  apply (mem_compactPants_iff _).mpr
  intro s
  fin_cases s
  · exact pushEnd_one_le _ _ _ (.inr <| pushEnd_one_le _ _ _ <|
      .inr (pushEnd_one_le _ _ _ (.inl rfl)))
  · exact pushEnd_one_le _ _ _ (.inr (pushEnd_one_le _ _ _ (.inl rfl)))
  · exact pushEnd_one_le _ _ _ (.inl rfl)

private theorem deform_fixed (t : I) (z : planarPants) (hz : (z : ℂ) ∈ compactPants) :
    deform t z = z := by
  have h := (mem_compactPants_iff _).mp hz
  simp only [deform, pushEnd_fixed _ _ z (h _)]

/-- The inclusion of the compact pants into the twice-punctured plane is a homotopy
equivalence, fixing the attaching circle of X l.857–870 throughout the deformation. -/
def compactPantsHomotopyEquiv : ContinuousMap.HomotopyEquiv (↥compactPants) planarPants where
  toFun := ContinuousMap.inclusion compactPants_subset_pants
  invFun := ⟨fun z ↦ ⟨deform 1 z, deform_one_mem z⟩, by
    have h : Continuous fun z : planarPants ↦ deform 1 z :=
      continuous_deform.comp (f := fun z : planarPants ↦ ((1 : I), z))
        (continuous_const.prodMk continuous_id)
    apply continuous_induced_rng.mpr
    exact (continuous_subtypeVal (p := fun z ↦ z ∈ planarPants)).comp h⟩
  left_inv := ⟨{ toFun := Prod.snd
                 continuous_toFun := continuous_snd
                 map_zero_left := fun z ↦ Subtype.ext <|
                   congrArg (fun w : planarPants ↦ (w : ℂ))
                     (deform_fixed 1 (Set.inclusion compactPants_subset_pants z) z.property).symm
                 map_one_left := fun _ ↦ rfl }⟩
  right_inv := by
    apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := fun x ↦ deform x.1 x.2
             continuous_toFun := continuous_deform
             map_zero_left := fun z ↦ by simp only [deform, pushEnd_zero]; rfl
             map_one_left := fun _ ↦ rfl }⟩

/-- The inclusion induces the based fundamental-group isomorphism at every point
of the actual compact pants in the bar (X l.857–870). -/
def compactPantsFundamentalGroup (z : ↥compactPants) :
    FundamentalGroup _ z ≃* FundamentalGroup _ (compactPantsHomotopyEquiv z) :=
  MulEquiv.ofBijective _ (compactPantsHomotopyEquiv.fundamentalGroup_map_bijective z)

end ExoticS4.KnotBar.StandardMarking
