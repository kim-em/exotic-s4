module

public import ExoticS4.Lib.Movie.LeeRelativeShell
import ExoticS4.Lib.Movie.EmbeddedPerturbation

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
open scoped ContDiff Manifold NNReal Topology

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


/-- Choose finitely many common comparison windows from pointwise germ
comparisons on the two compact traces. Both the carrier and the normal
defining map are read in the same windows (F l.582–601, 1294–1306). -/
theorem exists_finite_roundedWindows (e : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4)
    (germ : ∀ x ∈ (e '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
        closedBall 0 1,
      ∀ᶠ y in 𝓝 x, (y ∈ T.filling.surface.carrier ↔ y ∈ e '' S.filling.surface.carrier) ∧
        T.filling.surface.f y = S.filling.surface.f (e.symm y)) :
    ∃ (n : ℕ) (U : Fin n → Set E4), (∀ j, IsOpen (U j)) ∧
      (e '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
        closedBall 0 1 ⊆ ⋃ j, U j ∧
      (∀ j, U j ∩ T.filling.surface.carrier = U j ∩ e '' S.filling.surface.carrier) ∧
      ∀ j, EqOn T.filling.surface.f (S.filling.surface.f ∘ e.symm) (U j) := by
  classical
  let K := (e '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩ closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
    (((e.toHomeomorph.isClosedMap _ S.filling.isFramedSurface.isClosed).union
      T.filling.isFramedSurface.isClosed).inter isClosed_closedBall) inter_subset_right
  have windows (x : K) := eventually_nhdsSet_iff_exists.mp
    (show ∀ᶠ y in 𝓝ˢ ({x.val} : Set E4), _ from by
      simpa only [nhdsSet_singleton] using germ x x.property)
  choose U hU hcenter hcompare using windows
  have hcover : K ⊆ ⋃ i, U i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hcenter _ (mem_singleton _)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  let index := (Fintype.equivFin (↥s)).symm
  refine ⟨_, fun j => U (index j), fun j => hU _, ?_, ?_, fun j _ hy => (hcompare _ _ hy).2⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨index.symm ⟨i, hi⟩, by simpa only [Equiv.apply_symm_apply] using hxi⟩
  · intro j
    ext y
    exact and_congr_right fun hy => (hcompare _ _ hy).1

/-- A relative ambient motion with pointwise comparisons on the compact
traces yields the spherical comparison. The windows can be chosen
independently of the number of frames in a placed film (F l.582–601). -/
theorem Isotopic.of_roundedGerms
    (Φ : Diffeotopy (𝓡 4) ∞ E4) {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (fixed : ∀ t y, ‖y‖ ≤ a ∨ b ≤ ‖y‖ → Φ (t, y) = y)
    (germ : ∀ x ∈ (Φ.final '' S.filling.surface.carrier ∪ T.filling.surface.carrier) ∩
        closedBall 0 1,
      ∀ᶠ y in 𝓝 x, (y ∈ T.filling.surface.carrier ↔ y ∈ Φ.final '' S.filling.surface.carrier) ∧
        T.filling.surface.f y = S.filling.surface.f (Φ.final.symm y)) :
    S.Isotopic T := by
  obtain ⟨_, U, hU, cover, carrier, framing⟩ := exists_finite_roundedWindows Φ.final germ
  exact Isotopic.of_roundedWindows Φ ha hb fixed U hU cover carrier framing


/-- Construct the ambient rounding motion for a placed small displacement.
The germ test uses the displaced carrier and the target framing evaluated
after displacement. The support is contained between the two fixed collars
(F l.587–601, 1294–1306). -/
theorem Isotopic.of_roundedDisplacement {u : E4 → E4} {k : ℝ≥0}
    (hu : ContDiff ℝ ∞ u) (lip : LipschitzWith k u) (hk : k < 1)
    {a b : ℝ} (ha : 1 / 2 < a) (hb : b < 1)
    (hsupp : tsupport u ⊆ {x | a < ‖x‖ ∧ ‖x‖ < b})
    (germ : ∀ x ∈ ((fun y => y + u y) '' S.filling.surface.carrier ∪
        T.filling.surface.carrier) ∩ closedBall 0 1,
      ∀ᶠ y in 𝓝 x,
        (y ∈ T.filling.surface.carrier ↔
          y ∈ (fun z => z + u z) '' S.filling.surface.carrier) ∧
        (∀ z, z + u z = y → T.filling.surface.f y = S.filling.surface.f z)) :
    S.Isotopic T := by
  let U : Set E4 := {x | a < ‖x‖ ∧ ‖x‖ < b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : U ⊆ closedBall 0 1 :=
    fun _ hx => mem_closedBall_zero_iff.mpr (hx.2.trans hb).le
  have hc : HasCompactSupport u :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport u) (hsupp.trans hsub)
  obtain ⟨Φ, _, _, _, onCore, fixed⟩ :=
    exists_relativeDisplacement hu lip hk hc hU hsupp (isCompact_closedBall (0 : E4) 1)
  have endpoint (x : E4) : Φ.final x = x + u x := by
    by_cases hx : x ∈ closedBall 0 1
    · exact (Φ.final_apply x).trans (by simpa using onCore 1 x hx)
    · have hout : x ∉ U := fun h => hx (hsub h)
      exact (Φ.final_apply x).trans ((fixed 1 x hout).trans
        (by rw [image_eq_zero_of_notMem_tsupport (fun h => hout (hsupp h)), add_zero]))
  refine Isotopic.of_roundedGerms Φ ha hb (fun t y hy => fixed t y ?_) ?_
  · exact fun h : y ∈ U => hy.elim h.1.not_ge h.2.not_ge
  · intro x hx
    filter_upwards [germ x (funext endpoint ▸ hx)] with y hy
    exact ⟨(funext endpoint).symm ▸ hy.1,
      hy.2 _ ((endpoint (Φ.final.symm y)).symm.trans (Φ.final.apply_symm_apply y))⟩


/-- Successive relative comparisons give one ambient motion with fixed
end collars. This composes rounded readings across a finite sequence of
placed perturbations (F l.582–601, 1299–1306). -/
theorem Isotopic.trans {U : SphericalCobordism source target}
    (hST : S.Isotopic T) (hTU : T.Isotopic U) : S.Isotopic U := by
  obtain ⟨Φ, e, ⟨a, b, ha, hb, hΦ⟩, ⟨K, hK, outΦ⟩, tagΦ, chartΦ, carrierΦ, frameΦ⟩ := hST
  obtain ⟨Ψ, f, ⟨a', b', ha', hb', hΨ⟩, ⟨K', hK', outΨ⟩, tagΨ, chartΨ, carrierΨ, frameΨ⟩ := hTU
  refine ⟨Φ.trans Ψ, e.trans f, ⟨min a a', max b b', lt_min ha ha', max_lt hb hb', ?_⟩,
    ⟨K ∪ K', hK.union hK', ?_⟩, fun i => (tagΨ (e i)).trans (tagΦ i), ?_, ?_, ?_⟩
  · intro t y hy
    rw [Diffeotopy.trans_apply, hΦ t y (hy.imp (fun h => h.trans (min_le_left _ _))
      (fun h => (le_max_left _ _).trans h))]
    exact hΨ t y (hy.imp (fun h => h.trans (min_le_right _ _))
      (fun h => (le_max_right _ _).trans h))
  · intro t y hy
    rw [Diffeotopy.trans_apply, outΦ t y (fun h => hy (.inl h))]
    exact outΨ t y (fun h => hy (.inr h))
  · intro i
    filter_upwards [chartΦ i, chartΨ (e i)] with y h₁ h₂
    simpa only [Equiv.trans_apply, Diffeotopy.final_trans, Diffeomorph.coe_trans,
      Function.comp_apply] using h₂.trans (congrArg Ψ.final h₁)
  · rw [Diffeotopy.final_trans, Diffeomorph.coe_trans, carrierΨ, carrierΦ]
    exact image_image Ψ.final Φ.final S.filling.surface.carrier
  · have hmap : map Φ.final (𝓝ˢ S.filling.surface.carrier) =
        𝓝ˢ (Φ.final '' S.filling.surface.carrier) :=
      Φ.final.toHomeomorph.isOpenMap.map_nhdsSet_eq Φ.final.continuous _
    rw [carrierΦ, ← hmap] at frameΨ
    filter_upwards [frameΦ, eventually_map.mp frameΨ] with y h₁ h₂
    simpa only [Diffeotopy.final_trans, Diffeomorph.coe_trans, Function.comp_apply] using
      h₂.trans h₁

end ExoticS4.Movie.SphericalCobordism
