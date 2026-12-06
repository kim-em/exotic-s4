/- Vacuum and radial shells, MWW l.1045–1052, 1070–1076 and F l.199–210. -/
module

public import ExoticS4.Lib.Lasagna.Compress
public import ExoticS4.Lib.Movie.BallCharts
public import ExoticS4.Lib.Movie.SphericalLasagna
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Orientation

/-!
# The vacuum sphere in a ball filling

Puncturing a nullary filling at an empty collared ball gives a spherical
cobordism. Filling that puncture recovers the original sheet and its defining
germ. The empty filling itself uses the radial shell of the empty link.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set Metric Filter
open scoped Manifold ContDiff Topology Pointwise

/-- The fixed incoming ball lies in each larger open concentric ball. -/
theorem halfBall_subset {r : ℝ} (hr : 1 / 2 < r) :
    (fun y : E4 => (1 / 2 : ℝ) • y) '' closedBall 0 1 ⊆ ball 0 r := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_closedBall, dist_zero_right] at hy
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  exact ((mul_le_mul_of_nonneg_left hy (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
    (mul_one _).le).trans_lt hr

/-- The actual product collar, with the linear radius-one-half incoming chart
(MWW l.1045–1048). -/
def radial (ℓ : FramedLink) : SphericalCobordism ℓ ℓ where
  filling := Filling.radial ℓ (1 / 2) (by norm_num) ()
  one := rfl
  input := rfl
  input_chart := Eventually.of_forall fun _ => rfl
  inUnitBall := ⟨fun _ => halfBall_subset (by norm_num), 1 / 2, by norm_num,
    fun _ hy => ⟨rfl, and_iff_left_of_imp fun _ => hy⟩⟩

/-- Labelling the product collar gives the actual radial filling. -/
theorem labelled_radial {H : FramedLink → Type} (ℓ : FramedLink) (v : H ℓ) :
    (radial ℓ).labelled v = Filling.radial ℓ (1 / 2) (by norm_num) v :=
  rfl

open Classical in
/-- Replacing the defining function by the empty link function on the open
puncture preserves the full germ along the sheet. -/
theorem punctureDefiningMap_eventuallyEq {S : SurfaceData E4} {r : ℝ}
    (h : Disjoint S.carrier (closedBall 0 r)) :
    (ball 0 r).piecewise FramedLink.empty.f S.f =ᶠ[𝓝ˢ S.carrier] S.f :=
  eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhdsSet.mpr
    (disjoint_left.mp h : S.carrier ⊆ (closedBall 0 r)ᶜ))
      fun _ hx => piecewise_eq_of_notMem (ball 0 r) FramedLink.empty.f S.f
        (fun hy => hx (ball_subset_closedBall hy))

open Classical in
/-- Insert the empty incoming sphere. The puncture is allowed whenever its
padded closed ball is disjoint from the original sheet
(MWW l.1024–1027, 1070–1076). -/
def puncture {H : FramedLink → Type} {ℓ : FramedLink} (F : BallFilling H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) : SphericalCobordism FramedLink.empty ℓ where
  filling := {
    n := 1
    chart _ y := (1 / 2 : ℝ) • y
    link _ := FramedLink.empty
    label _ := ()
    surface := ⟨F.surface.carrier, (ball 0 r).piecewise FramedLink.empty.f F.surface.f⟩
    isBallChart _ := isBallChart_smul _ (by norm_num)
    disjoint := Subsingleton.pairwise
    isFramedSurface := by
      let he := punctureDefiningMap_eventuallyEq h
      refine ⟨F.isFramedSurface.isClosed, ?_, ?_, ?_, ?_, ?_⟩
      · refine h.mono_right (iUnion_subset fun _ => ?_)
        exact (image_mono ball_subset_closedBall).trans
          ((halfBall_subset hr).trans ball_subset_closedBall)
      · exact fun x hx => (he.self_of_nhdsSet hx).trans (F.isFramedSurface.f_eq_zero x hx)
      · exact (he.eventually_nhdsSet.and F.isFramedSurface.smooth).mono
          fun _ ⟨he', hs⟩ => hs.congr_of_eventuallyEq he'
      · exact (he.and F.isFramedSurface.zeros).mono fun _ ⟨he', hs⟩ hz =>
          (hs (he'.symm.trans hz)).imp_right fun hy => by
            obtain ⟨i, hi⟩ := mem_iUnion.mp hy
            exact (Fin.elim0 (Fin.cast hn i))
      · exact fun x hx => by
          rw [(he.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq]
          exact F.isFramedSurface.submersion x hx
    collar _ := by
      have hp : IsOpen ((fun y : E4 => (1 / 2 : ℝ) • y) ⁻¹' ball 0 r) :=
        isOpen_ball.preimage (continuous_const_smul _)
      have hsub : sphere (0 : E4) 1 ⊆ (fun y : E4 => (1 / 2 : ℝ) • y) ⁻¹' ball 0 r := fun y hy =>
        halfBall_subset hr ⟨y, sphere_subset_closedBall hy, rfl⟩
      refine eventually_of_mem (hp.mem_nhdsSet.mpr hsub) fun y hy => ⟨?_, ?_⟩
      · change (ball 0 r).piecewise FramedLink.empty.f F.surface.f ((1 / 2 : ℝ) • y) =
          FramedLink.empty.f y
        rw [piecewise_eq_of_mem (ball 0 r) FramedLink.empty.f F.surface.f (mem_preimage.mp hy)]
        rfl
      · intro _
        change (1 / 2 : ℝ) • y ∈ F.surface.carrier ↔ y ∈ FramedLink.empty.cone
        exact iff_of_false (fun hm => disjoint_left.mp h hm (ball_subset_closedBall hy))
          (notMem_empty _)
    end_eq := by
      filter_upwards [F.end_eq, (isCompact_closedBall (0 : E4) r).compl_mem_cocompact]
        with y hy hny
      exact ⟨(piecewise_eq_of_notMem (ball 0 r) FramedLink.empty.f F.surface.f
        (fun hb => hny (ball_subset_closedBall hb))).trans hy.1, hy.2⟩
  }
  one := rfl
  input := rfl
  input_chart := Eventually.of_forall fun _ => rfl
  inUnitBall := by
    obtain ⟨_, s, hs, hcone⟩ := hF
    refine ⟨fun _ => halfBall_subset (by norm_num), max r s, max_lt hr' hs, fun y hy => ?_⟩
    have hy' := hcone y ((le_max_right _ _).trans hy)
    exact ⟨(piecewise_eq_of_notMem (ball 0 r) FramedLink.empty.f F.surface.f
      (fun hb => (not_lt_of_ge ((le_max_left _ _).trans hy)) (mem_ball_zero_iff.mp hb))).trans
      hy'.1, hy'.2⟩

/-- Grafting the empty filling into the puncture recovers the original filling
with its full normal germ and the original (empty) order of inputs
(MWW l.1050–1052, F l.207–210). -/
theorem puncture_graft {H : FramedLink → Type} {ℓ : FramedLink} (F : BallFilling H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) {r : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (h : Disjoint F.surface.carrier (closedBall 0 r)) (v : H FramedLink.empty) :
    ((puncture F hn hF hr hr' h).labelled v).IsOrderedSubst
      (puncture F hn hF hr hr' h).inputIndex (Filling.emptyBall H) F := by
  let S := puncture F hn hF hr hr' h
  change (S.labelled v).IsOrderedSubst S.inputIndex (Filling.emptyBall H) F
  let : IsEmpty (Fin F.n) := ⟨fun i => (Fin.cast hn i).elim0⟩
  let : IsEmpty (Fin (Filling.emptyBall H).n) := inferInstanceAs (IsEmpty (Fin 0))
  let : IsEmpty {j : Fin (S.labelled v).n // j ≠ S.inputIndex} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) j.val S.inputIndex)⟩
  refine ⟨Equiv.equivOfIsEmpty _ _, fun j => isEmptyElim j, fun j => isEmptyElim j,
    fun j => j.elim0, ?_, ?_, ?_⟩
  · simp [S, puncture, labelled, Filling.emptyBall, Filling.empty, SurfaceData.empty]
  · exact (punctureDefiningMap_eventuallyEq h).symm
  · simp [Filling.emptyBall, Filling.empty, SurfaceData.empty]

/-- The canonical vacuum shell is the empty radial film with the fixed incoming
sphere. Grafting the empty filling into that sphere deletes it
(MWW l.1045–1052, 1070–1076). -/
theorem radial_empty_graft {H : FramedLink → Type} (v : H FramedLink.empty) :
    ((radial FramedLink.empty).labelled v).IsOrderedSubst
      (radial FramedLink.empty).inputIndex (Filling.emptyBall H) (Filling.emptyBall H) := by
  have h : Disjoint (Filling.emptyBall H).surface.carrier (closedBall (0 : E4) (3 / 4)) :=
    empty_disjoint _
  have he : puncture (Filling.emptyBall H) rfl Filling.emptyBall_isInUnitBall
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (by norm_num) h = radial FramedLink.empty := by
    simp only [puncture, radial, Filling.emptyBall, Filling.empty, Filling.radial,
      SurfaceData.empty, FramedLink.empty, empty_inter, piecewise_same]
  rw [← he]
  exact puncture_graft _ rfl Filling.emptyBall_isInUnitBall _ _ h v

private theorem exists_point_off_sheet {S : SurfaceData E4} {hole U : Set E4}
    (h : IsFramedSurface S hole) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, x ∉ S.carrier := by
  by_contra! hsub
  obtain ⟨x, hx⟩ := hne
  have he : S.f =ᶠ[𝓝 x] fun _ => (0 : E2) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => h.f_eq_zero y (hsub y hy)
  have hs := h.submersion x (hsub x hx)
  rw [he.mfderiv_eq, mfderiv_const] at hs
  obtain ⟨b, hb⟩ := exists_ne (0 : E2)
  obtain ⟨y, hy⟩ := hs b
  exact hb (hy.symm.trans (by rfl))

/-- A nullary filling in the unit ball admits an actual empty spherical
puncture after a compactly supported ambient isotopy relative to its outer
collar (the zero-input case of MWW l.1070–1076). -/
theorem exists_nullary_shell {H : FramedLink → Type} {ℓ : FramedLink} (F : BallFilling H ℓ)
    (hn : F.n = 0) (hF : F.IsInUnitBall) :
    ∃ (G : BallFilling H ℓ) (S : SphericalCobordism FramedLink.empty ℓ),
      (∃ (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4) (e : Fin F.n ≃ Fin G.n),
        RealizesMotion F G Φ e ∧ ∃ s < (1 : ℝ), ∀ t y, s ≤ ‖y‖ → Φ (t, y) = y) ∧
      ∀ v : H FramedLink.empty,
        (S.labelled v).IsOrderedSubst S.inputIndex (Filling.emptyBall H) G := by
  let U := ball (0 : E4) 1
  let r : ℝ := 3 / 4
  have hr : 0 < r := by norm_num [r]
  have hr' : r < 1 := by norm_num [r]
  have hball : (fun y : E4 => r • y) '' closedBall 0 1 = closedBall 0 r := by
    rw [Set.image_smul, smul_closedBall' hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]
  obtain ⟨f, A, hA, hfU, hfo, hcover⟩ := exists_oriented_source_embedding
    (isBallChart_smul r hr) isOpen_ball (hball ▸ closedBall_subset_ball hr')
  obtain ⟨x, hxU, hxS⟩ := exists_point_off_sheet F.isFramedSurface isOpen_ball
    ⟨0, mem_ball_self one_pos⟩
  obtain ⟨g, hgU, hgo⟩ := exists_oriented_embedding_mem (o := stdOrientation)
    (isOpen_ball.inter F.isFramedSurface.isClosed.isOpen_compl)
    (show x ∈ U ∩ F.surface.carrierᶜ from ⟨hxU, hxS⟩)
  obtain ⟨Φ, K, hK, hKU, hfix, hΦ⟩ :=
    TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_isOrientationPreservingAt_of_range_subset
      isOpen_ball (convex_ball (0 : E4) 1).isPreconnected f g hfU
      (hgU.trans inter_subset_left) stdOrientation stdOrientation hfo hgo hA
  have hback (t) (y : E4) (hy : y ∉ K) : Φ.symm (t, y) = y :=
    (congrArg (fun z => Φ.symm (t, z)) (hfix t y hy)).symm.trans (Φ.symm_apply_apply_mk t y)
  have hfinal (y : E4) (hy : y ∉ K) : Φ.symm.final.toEquiv.symm y = y := by
    rw [TauCeti.Diffeotopy.final_symm]
    exact (Φ.final_apply y).trans (hfix 1 y hy)
  have hend : ℓ.toSurfaceData.IsMapOf Φ.symm.final.toEquiv ℓ.toSurfaceData := by
    refine eventually_of_mem hK.compl_mem_cocompact fun y hy => ?_
    change ℓ.f y = ℓ.f (Φ.symm.final.toEquiv.symm y) ∧
      (y ∈ ℓ.cone ↔ Φ.symm.final.toEquiv.symm y ∈ ℓ.cone)
    simp only [hfinal y hy, iff_self, and_self]
  let G := F.map Φ.symm.final (Φ.symm.isOrientationPreservingAt_final (by simp) stdOrientation) hend
  have hmotion : RealizesMotion F G Φ.symm (Equiv.refl _) :=
    ⟨⟨K, hK, hback⟩, fun _ => rfl,
      fun _ => Eventually.of_forall fun _ => rfl, rfl,
      Eventually.of_forall fun y => congrArg F.surface.f (Φ.symm.final.symm_apply_apply y)⟩
  have hclear : Disjoint G.surface.carrier (closedBall 0 r) := by
    refine disjoint_left.mpr fun y hy hyb => ?_
    obtain ⟨z, hzA, rfl⟩ := hcover (hball.symm ▸ hyb)
    have hy' : Φ.symm.final.symm (f z) ∈ F.surface.carrier :=
      (SurfaceData.mem_map_carrier ..).mp hy
    rw [TauCeti.Diffeotopy.final_symm] at hy'
    exact (hgU (mem_range_self z)).2 ((hΦ hzA) ▸ hy')
  obtain ⟨s, hs, hKs⟩ := exists_lt_subset_ball hK.isClosed hKU
  have hfixOuter (t) (y : E4) (hy : s ≤ ‖y‖) : Φ.symm (t, y) = y :=
    hback t y fun hyK => (not_lt_of_ge hy) (mem_ball_zero_iff.mp (hKs hyK))
  have hG : G.IsInUnitBall := by
    obtain ⟨_, a, ha, hcone⟩ := hF
    refine ⟨fun i => (Fin.cast hn i).elim0, max s a, max_lt hs ha, fun y hy => ?_⟩
    have hnot : y ∉ K := fun hyK =>
      (not_lt_of_ge ((le_max_left _ _).trans hy)) (mem_ball_zero_iff.mp (hKs hyK))
    simp only [G, Filling.map_surface, SurfaceData.map_f, SurfaceData.mem_map_carrier]
    rw [hfinal y hnot]
    exact hcone y ((le_max_right _ _).trans hy)
  exact ⟨G, puncture G hn hG (by norm_num [r]) hr' hclear,
    ⟨Φ.symm, Equiv.refl _, hmotion, s, hs, hfixOuter⟩,
    puncture_graft G hn hG (by norm_num [r]) hr' hclear⟩

end ExoticS4.Movie.SphericalCobordism
