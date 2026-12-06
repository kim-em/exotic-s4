/-
Comparing two product identifications at a fixed cut (F l.596–601, 692–713).
-/
module

public import ExoticS4.Lib.Movie.FramedCutCollar
public import ExoticS4.Lib.Movie.LocalGraphPasting
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! # Relative contraction of a height-preserving collar transition -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti Topology
open scoped Manifold ContDiff Topology

section Transition

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M]

local notation "J[" I "]" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

/-- F l.692–713: a change between height-product collars of the same cut
is contracted by reading its spatial map at a scaled height. The cut and
the height are fixed, and so are all spatial points where the original
transition was stationary throughout the common tube. Any spatial datum
pulled back throughout the transition is preserved by the contraction. -/
theorem exists_collarTransition_diffeotopy
    (T : PartialDiffeomorph J[I] J[I] (M × ℝ) (M × ℝ) ∞)
    {r : ℝ} (hsource : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.source)
    (htarget : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.target)
    (hheight : ∀ p ∈ T.source, (T p).2 = p.2)
    (hbase : ∀ b, T (b, 0) = (b, 0))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hrange : ∀ s, ‖η s‖ ≤ r) :
    ∃ Ψ : Diffeotopy J[I] ∞ (M × ℝ),
      ∀ (t : unitInterval) (b : M) (s : ℝ),
        Ψ (t, (b, s)) = ((T (b, (t : ℝ) * η s)).1, s) := by
  let sample (p : unitInterval × (M × ℝ)) : M × ℝ := (p.2.1, (p.1 : ℝ) * η p.2.2)
  have hstrip (p : unitInterval × (M × ℝ)) :
      sample p ∈ (univ : Set M) ×ˢ closedBall (0 : ℝ) r :=
    ⟨mem_univ _, mem_closedBall_zero_iff.mpr (by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans (hrange _))⟩
  let act (p : unitInterval × (M × ℝ)) : unitInterval × (M × ℝ) :=
    (p.1, (T (sample p)).1, p.2.2)
  let back (p : unitInterval × (M × ℝ)) : unitInterval × (M × ℝ) :=
    (p.1, (T.symm (sample p)).1, p.2.2)
  have hinvHeight (p : M × ℝ) (hp : p ∈ T.target) : (T.symm p).2 = p.2 :=
    (hheight _ (T.map_target hp)).symm.trans (congrArg Prod.snd (T.right_inv hp))
  have hsampleAct (p) : sample (act p) = T (sample p) :=
    Prod.ext rfl (hheight _ (hsource (hstrip p))).symm
  have hsampleBack (p) : sample (back p) = T.symm (sample p) :=
    Prod.ext rfl (hinvHeight _ (htarget (hstrip p))).symm
  have hleft (p) : back (act p) = p := by
    have hpair := (congrArg T.symm (hsampleAct p)).trans (T.left_inv (hsource (hstrip p)))
    have hfirst := congrArg (fun q : M × ℝ => q.1) hpair
    exact Prod.ext rfl (Prod.ext hfirst rfl)
  have hright (p) : act (back p) = p := by
    have hpair := (congrArg T (hsampleBack p)).trans (T.right_inv (htarget (hstrip p)))
    have hfirst := congrArg (fun q : M × ℝ => q.1) hpair
    exact Prod.ext rfl (Prod.ext hfirst rfl)
  have hsmooth : ContMDiff ((𝓡∂ 1).prod J[I]) J[I] ∞ sample :=
    (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
      (hη.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
  have hsmAct : ContMDiff ((𝓡∂ 1).prod J[I]) ((𝓡∂ 1).prod J[I]) ∞ act :=
    contMDiff_fst.prodMk
      ((contMDiff_fst.comp ((T.contMDiffOn.comp_contMDiff hsmooth
        (fun p => hsource (hstrip p))))).prodMk (contMDiff_snd.comp contMDiff_snd))
  have hsmBack : ContMDiff ((𝓡∂ 1).prod J[I]) ((𝓡∂ 1).prod J[I]) ∞ back :=
    contMDiff_fst.prodMk
      ((contMDiff_fst.comp ((T.symm.contMDiffOn.comp_contMDiff hsmooth
        (fun p => htarget (hstrip p))))).prodMk (contMDiff_snd.comp contMDiff_snd))
  let d : (unitInterval × (M × ℝ)) ≃ₘ^∞⟮(𝓡∂ 1).prod J[I], (𝓡∂ 1).prod J[I]⟯
      (unitInterval × (M × ℝ)) := ⟨⟨act, back, hleft, hright⟩, hsmAct, hsmBack⟩
  exact ⟨⟨d, fun _ => rfl, fun x => by
    change ((T (x.1, (↑(0 : unitInterval) : ℝ) * η x.2)).1, x.2) = x
    simp only [Set.Icc.coe_zero, zero_mul, hbase, Prod.mk.eta]⟩, fun _ _ _ => rfl⟩

/-- F l.692–713: the height rescaling can be taken to be the identity near
zero and to vanish outside a narrower band. At the end the diffeotopy
therefore realizes the given collar transition on an open germ of the cut. -/
theorem exists_supported_collarTransition
    (T : PartialDiffeomorph J[I] J[I] (M × ℝ) (M × ℝ) ∞)
    {r : ℝ} (hr : 0 < r) (hsource : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.source)
    (htarget : univ ×ˢ closedBall (0 : ℝ) r ⊆ T.target)
    (hheight : ∀ p ∈ T.source, (T p).2 = p.2)
    (hbase : ∀ b, T (b, 0) = (b, 0)) :
    ∃ Ψ : Diffeotopy J[I] ∞ (M × ℝ),
      (∀ p, (Ψ.final p).2 = p.2) ∧
      (∀ t (p : M × ℝ), p.2 ∉ ball 0 r → Ψ (t, p) = p) ∧
      ∀ b, ∀ᶠ s in 𝓝 (0 : ℝ), Ψ.final (b, s) = T (b, s) := by
  have hR : (0 : ℝ) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨β, hβ, hone, -, hsupp, hβrange⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, ℝ)
      isOpen_ball (singleton_subset_iff.mpr hR)
  let η (s : ℝ) := β s * s
  have hη : ContDiff ℝ ∞ η := hβ.contDiff.mul contDiff_id
  have hrange (s : ℝ) : ‖η s‖ ≤ r := by
    by_cases hs : s ∈ ball (0 : ℝ) r
    · exact (norm_mul (β s) s).le.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_eq_abs, abs_of_nonneg (hβrange s).1]
          exact (hβrange s).2)).trans (mem_ball_zero_iff.mp hs).le)
    · simp only [η, image_eq_zero_of_notMem_tsupport (fun h => hs (hsupp h)),
        zero_mul, norm_zero, hr.le]
  obtain ⟨Ψ, hΨ⟩ := exists_collarTransition_diffeotopy T hsource htarget hheight hbase η hη hrange
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · rintro ⟨b, s⟩
    rw [Diffeotopy.final_apply, hΨ]
  · intro t p hp
    simp only [hΨ, η, image_eq_zero_of_notMem_tsupport (fun h => hp (hsupp h)),
      zero_mul, mul_zero, hbase, Prod.mk.eta]
  · intro b
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), β s = 1 :=
      hone.filter_mono (nhds_le_nhdsSet (mem_singleton 0))
    exact hnear.mono fun s hs => by
      have hηs : η s = s := by simp [η, hs]
      rw [Diffeotopy.final_apply, hΨ, Set.Icc.coe_one, one_mul, hηs]
      have hs' : s ∈ closedBall (0 : ℝ) r := mem_closedBall_zero_iff.mpr (hηs ▸ hrange s)
      exact Prod.ext rfl (hheight (b, s) (hsource ⟨mem_univ _, hs'⟩)).symm

variable {X : ClosedSmooth4} [CompactSpace M]

/-- F l.596–601, 692–713: two independently chosen bicollar charts of the
same compact cut admit an actual ambient motion matching their germs. They
use the same parametrization along the cut and have the same height. The
motion is supported inside the supplied open collar region and preserves
the two banks of the cut. -/
theorem exists_ambient_collarTransition
    (C₀ C₁ : PartialDiffeomorph J[I] (𝓡 4) (M × ℝ) X ∞)
    (h₀ : ∀ b, (b, 0) ∈ C₀.source) (h₁ : ∀ b, (b, 0) ∈ C₁.source)
    (hbase : ∀ b, C₀ (b, 0) = C₁ (b, 0))
    (height : X → ℝ) (hh₀ : ∀ p ∈ C₀.source, height (C₀ p) = p.2)
    (hh₁ : ∀ p ∈ C₁.source, height (C₁ p) = p.2)
    {R : Set X} (hR : IsOpen R) (hcut : ∀ b, C₀ (b, 0) ∈ R) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t x, x ∉ R → Φ (t, x) = x) ∧
      (∀ x, height (Φ.final x) = height x) ∧
      ∀ b, ∀ᶠ s in 𝓝 (0 : ℝ), Φ.final (C₀ (b, s)) = C₁ (b, s) := by
  let T := C₁.trans C₀.symm
  let U : TopologicalSpace.Opens (M × ℝ) := ⟨C₀.source, C₀.open_source⟩
  let W : TopologicalSpace.Opens (M × ℝ) :=
    ⟨T.source ∩ T.target ∩ (C₀.source ∩ C₀ ⁻¹' R),
      (T.open_source.inter T.open_target).inter
        (C₀.toOpenPartialHomeomorph.isOpen_inter_preimage hR)⟩
  have hzero (b : M) : (b, (0 : ℝ)) ∈ W :=
    have hc₀ : C₁ (b, 0) ∈ C₀.target := hbase b ▸ C₀.map_source (h₀ b)
    have hc₁ : C₀ (b, 0) ∈ C₁.target := (hbase b).symm ▸ C₁.map_source (h₁ b)
    ⟨⟨⟨h₁ b, hc₀⟩, ⟨h₀ b, hc₁⟩⟩, h₀ b, hcut b⟩
  have hTbase (b : M) : T (b, 0) = (b, 0) :=
    (congrArg C₀.symm (hbase b).symm).trans (C₀.left_inv (h₀ b))
  have hTHeight (p : M × ℝ) (hp : p ∈ T.source) : (T p).2 = p.2 :=
    let ⟨hp₁, hp₀⟩ := hp
    (hh₀ (C₀.symm (C₁ p)) (C₀.map_target hp₀)).symm.trans
      ((congrArg height (C₀.right_inv hp₀)).trans (hh₁ p hp₁))
  obtain ⟨r, hr, hrW⟩ := exists_uniformNormalDisc
    (isCompact_univ : IsCompact (univ : Set M)) W.isOpen (fun b _ => hzero b)
  let K := (univ : Set M) ×ˢ closedBall (0 : ℝ) r
  obtain ⟨Λ, hΛheight, hΛfix, hΛend⟩ := exists_supported_collarTransition T hr
    (fun p hp => (hrW hp).1.1) (fun p hp => (hrW hp).1.2) hTHeight hTbase
  obtain ⟨ΛW, hΛW⟩ := exists_diffeotopy_restrictOpen Λ W hrW
    (fun t p hp => hΛfix t p fun h => hp ⟨mem_univ _, ball_subset_closedBall h⟩)
  have hWU : W ≤ U := fun _ hp => hp.2.1
  let χ : W → X := fun p => C₀ p.val
  have hχ : IsLocalDiffeomorph J[I] (𝓡 4) ∞ χ := fun p =>
    (isLocalDiffeomorph_subtype_val (I := J[I]) (n := ∞) p).comp
      (hg := C₀.isLocalDiffeomorphAt J[I] (𝓡 4) ∞ (hWU p.property))
  have hχopen : IsOpenEmbedding χ :=
    C₀.toOpenPartialHomeomorph.isOpenEmbedding_restrict.comp
      (TopologicalSpace.Opens.isOpenEmbedding_of_le hWU)
  let KW : Set W := (Subtype.val : W → M × ℝ) ⁻¹' K
  have hKW : IsCompact KW := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    change IsCompact (Subtype.val '' ((Subtype.val : W → M × ℝ) ⁻¹' K))
    rw [image_preimage_eq_inter_range,
      show range (Subtype.val : W → M × ℝ) = (W : Set (M × ℝ)) from Subtype.range_coe,
      inter_eq_left.mpr hrW]
    exact isCompact_univ.prod (isCompact_closedBall (0 : ℝ) r))
  obtain ⟨Φ, hΦ, hfix⟩ := Diffeotopy.exists_extend_of_isCompact hχ hχopen ΛW hKW
    (fun t p hp => Subtype.ext ((hΛW t p).trans
      (hΛfix t p fun h => hp ⟨mem_univ _, ball_subset_closedBall h⟩)))
  have hχR : range χ ⊆ R := fun _ ⟨p, hp⟩ => hp ▸ p.property.2.2
  have hfixR (t) (x : X) (hx : x ∉ R) : Φ (t, x) = x :=
    hfix t x (fun h => hx (hχR (image_subset_range χ KW h)))
  refine ⟨Φ, hfixR, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ range χ
    · obtain ⟨p, rfl⟩ := hx
      rw [Diffeotopy.final_apply, hΦ]
      have hp := congrArg Prod.snd (hΛW 1 p)
      exact (hh₀ _ (hWU (ΛW (1, p)).property)).trans
        (hp.trans (((congrArg Prod.snd (Diffeotopy.final_apply Λ p)).symm.trans
          (hΛheight p)).trans (hh₀ _ (hWU p.property)).symm))
    · rw [Diffeotopy.final_apply, hfix 1 x (fun h => hx (image_subset_range χ KW h))]
  · intro b
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), (b, s) ∈ W :=
      (continuous_const.prodMk continuous_id).continuousAt (W.isOpen.mem_nhds (hzero b))
    refine (hnear.and (hΛend b)).mono fun s hs => ?_
    let p : W := ⟨(b, s), hs.1⟩
    change Φ.final (χ p) = C₁ (b, s)
    rw [Diffeotopy.final_apply, hΦ]
    change C₀ (ΛW (1, p) : M × ℝ) = C₁ (b, s)
    rw [hΛW, ← Diffeotopy.final_apply, hs.2]
    exact C₀.right_inv hs.1.1.1.2

end Transition

end ExoticS4.Movie
