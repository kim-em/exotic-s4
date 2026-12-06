module

public import ExoticS4.Lib.Movie.LeeRelativeShell

/-!
# Recognition of relative rounded shell readings

Compare the actual carrier and the full normal defining map in common
rounded windows. The windows may have independent cuts, provided that they
cover the two carriers in the unit ball after the same relative ambient
motion. The radial input chart and the outer cone give a relative spherical
comparison (F l.582–601, 1294–1306).
-/

@[expose] public section

namespace ExoticS4.Movie.SphericalCobordism

open Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

variable {source target : FramedLink} {S T : SphericalCobordism source target}

private theorem inputIndex_eq (S : SphericalCobordism source target) (i : Fin S.filling.n) :
    i = S.inputIndex := by
  exact Fin.ext (by have := S.one; omega)

/-- A relative motion of the rounded shell already gives the correct comparison
of the two radial input charts, including their germs beyond the closed balls
(F l.582–601, 1299–1306). -/
theorem Isotopic.of_roundedWindows
    (Φ : Diffeotopy (𝓡 4) ∞ E4) {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (fixed : ∀ t y, ‖y‖ ≤ a ∨ b ≤ ‖y‖ → Φ (t, y) = y)
    {ι : Type*} (U : ι → Set E4) (open_window : ∀ j, IsOpen (U j))
    (cover : (Φ.final '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
      closedBall 0 1 ⊆ ⋃ j, U j)
    (carrier : ∀ j, U j ∩ T.filling.surface.carrier =
      U j ∩ Φ.final '' S.filling.surface.carrier)
    (framing : ∀ j, EqOn T.filling.surface.f (S.filling.surface.f ∘ Φ.final.symm) (U j)) :
    S.Isotopic T := by
  obtain ⟨rS, hrS, hS⟩ := S.inUnitBall.2
  obtain ⟨rT, hrT, hT⟩ := T.inUnitBall.2
  let r := max b (max rS rT)
  have hr : r < 1 := max_lt hb (max_lt hrS hrT)
  have outer (x : E4) (hx : r < ‖x‖) :
      (x ∈ T.filling.surface.carrier ↔ x ∈ Φ.final '' S.filling.surface.carrier) ∧
        T.filling.surface.f x = S.filling.surface.f (Φ.final.symm x) := by
    have hfix : Φ.final x = x := (Φ.final_apply x).trans
      (fixed 1 x (.inr ((le_max_left b (max rS rT)).trans hx.le)))
    have hinv : Φ.final.symm x = x :=
      (congrArg (fun y => Φ.final.symm y) hfix.symm).trans (Φ.final.symm_apply_apply x)
    have hs := hS x ((le_max_of_le_right (le_max_left rS rT)).trans hx.le)
    have ht := hT x ((le_max_of_le_right (le_max_right rS rT)).trans hx.le)
    rw [hinv, ht.1, hs.1]
    refine ⟨ht.2.trans (hs.2.symm.trans ?_), rfl⟩
    exact ⟨fun h => ⟨x, h, hfix⟩, fun ⟨y, hy, he⟩ => (Φ.final.injective (he.trans hfix.symm)) ▸ hy⟩
  let e : Fin S.filling.n ≃ Fin T.filling.n := finCongr (S.one.trans T.one.symm)
  refine ⟨Φ, e, ⟨a, b, ha, hb, fixed⟩,
    ⟨closedBall 0 1, isCompact_closedBall _ _, fun t y hy =>
      fixed t y (.inr (hb.le.trans (le_of_not_ge
        (fun h => hy (mem_closedBall_zero_iff.mpr h)))))⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact Sigma.ext ((T.link_eq_source (e i)).trans (S.link_eq_source i).symm)
      (heq_of_eq (Subsingleton.elim _ _))
  · intro i
    rw [inputIndex_eq S i, inputIndex_eq T (e S.inputIndex)]
    have hnear : ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), ‖(1 / 2 : ℝ) • y‖ < a :=
      (isOpen_lt (continuous_norm.comp (continuous_const_smul _)) continuous_const).mem_nhdsSet.mpr
        (fun y hy => by
          change ‖(1 / 2 : ℝ) • y‖ < a
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [mem_closedBall_zero_iff.mp hy])
    filter_upwards [S.input_chart, T.input_chart, hnear] with y hchartS hchartT hy
    exact hchartT.trans (((Φ.final_apply _).trans (fixed 1 _ (.inl hy.le))).symm.trans
      (congrArg Φ.final hchartS.symm))
  · ext x
    by_cases hx : x ∈ closedBall (0 : E4) 1
    · constructor
      · intro ht
        obtain ⟨j, hj⟩ := mem_iUnion.mp (cover ⟨Or.inr ht, hx⟩)
        exact (show x ∈ U j ∩ Φ.final '' S.filling.surface.carrier from
          carrier j ▸ ⟨hj, ht⟩).2
      · intro hs
        obtain ⟨j, hj⟩ := mem_iUnion.mp (cover ⟨Or.inl hs, hx⟩)
        exact (show x ∈ U j ∩ T.filling.surface.carrier from
          (carrier j).symm ▸ ⟨hj, hs⟩).2
    · exact (outer x (hr.trans (lt_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h)))).1
  · let V := (⋃ j, U j) ∪ {x : E4 | r < ‖x‖}
    have hV : IsOpen V := (isOpen_iUnion open_window).union
      (isOpen_lt continuous_const continuous_norm)
    have hnear : ∀ᶠ x in 𝓝ˢ S.filling.surface.carrier, Φ.final x ∈ V :=
      (hV.preimage Φ.final.continuous).mem_nhdsSet.mpr fun x hx =>
        (le_or_gt ‖Φ.final x‖ 1).elim
          (fun h => Or.inl (cover ⟨Or.inl ⟨x, hx, rfl⟩, mem_closedBall_zero_iff.mpr h⟩))
          (fun h => Or.inr (hr.trans h))
    filter_upwards [hnear] with x hx
    rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      simpa only [Function.comp_apply, Diffeomorph.symm_apply_apply] using framing j hj
    · simpa only [Diffeomorph.symm_apply_apply] using (outer (Φ.final x) hx).2

end ExoticS4.Movie.SphericalCobordism
