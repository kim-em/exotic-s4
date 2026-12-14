import ExoticS4.Paper.Manifold.SatelliteOuterRimProtectedSlabCoordinates

/-!
# Disjoint native outer rim patches and compact supports

Each native outer rim is the junction of an end pair of pants and the exterior
annulus in the satellite bar of Paper X (§2.2, lines 652–656, and §2.4,
lines 864–883). At zero signed depth the rounded exterior cuff meets the rim
at the phases satisfying `Re(2w) = 1 / 2` in the formalization's coordinates.
A positive real-coordinate margin and compactness give a common signed-depth
width for all four supports in open patches whose closures are pairwise
disjoint and avoid the cuff.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open AnnulusEndpoint BarAtlas CornerRounding DrilledTube

variable (p : ℕ) (hp : Odd p)

/-- The compact bar atlas used by its intrinsic boundary (X, lines 861–867). -/
local instance regularRimBarChart : ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  barChartedSpace p hp

local instance regularRimBarManifold : IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  barIsManifold p hp

local instance regularRimBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))

open private isCompact_separatedOuterRimPhases
  from ExoticS4.Paper.Manifold.SatelliteOuterRimProtectedSlabCoordinates

private def rimPoint (w : Circle) : fullOuterSeamDomain :=
  ⟨(w, 0), by norm_num [fullOuterSeamDomain]⟩

private theorem rimMap_comp_rimPoint (e : Bool) :
    fullOuterSeamMap p hp e ∘ rimPoint = fullOuterSeamRim p hp e :=
  funext (fullOuterSeamMap_zero p hp e)

private theorem fullOuterSeamRim_continuous (e : Bool) :
    Continuous (fullOuterSeamRim p hp e) := by
  rw [← rimMap_comp_rimPoint p hp e]
  exact ((fullOuterSeamMap_local p hp e).contMDiff.continuous).comp
    ((continuous_id.prodMk continuous_const).subtype_mk _)

private theorem separatedOuterRimPhases_re_ne {b : Bool} {ε : ℝ} (hε : 0 < ε)
    {w : Circle} (hw : w ∈ separatedOuterRimPhases b ε) : (w : ℂ).re ≠ 1 / 4 := by
  intro he
  cases b
  · change (2 * (w : ℂ)).re ≤ 1 / 2 - ε at hw
    norm_num [Complex.mul_re, he] at hw
    linarith
  · change 1 / 2 + ε ≤ (2 * (w : ℂ)).re at hw
    norm_num [Complex.mul_re, he] at hw
    linarith

private theorem disjoint_separatedOuterRimPhases {ε : ℝ} (hε : 0 < ε)
    {b c : Bool} (hbc : b ≠ c) :
    Disjoint (separatedOuterRimPhases b ε) (separatedOuterRimPhases c ε) := by
  have hd : Disjoint (separatedOuterRimPhases false ε) (separatedOuterRimPhases true ε) := by
    refine disjoint_left.mpr fun w hf ht ↦ ?_
    change (2 * (w : ℂ)).re ≤ 1 / 2 - ε at hf
    change 1 / 2 + ε ≤ (2 * (w : ℂ)).re at ht
    linarith
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hbc rfl).elim

private theorem endpointHeight_injective : Function.Injective endpointHeight := by
  intro e f hef
  cases e <;> cases f <;> simp_all [endpointHeight]

private theorem disjoint_fullOuterSeamRim_images {ε : ℝ} (hε : 0 < ε) :
    Pairwise fun i j : Bool × Bool ↦ Disjoint
      (fullOuterSeamRim p hp i.1 '' separatedOuterRimPhases i.2 ε)
      (fullOuterSeamRim p hp j.1 '' separatedOuterRimPhases j.2 ε) := by
  rintro ⟨e, b⟩ ⟨f, c⟩ hij
  refine disjoint_left.mpr ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, he⟩
  have hheight : endpointHeight f = endpointHeight e :=
    congrArg Prod.snd ((fromPants_closed p hp).injective (congrArg Subtype.val he))
  have hef := endpointHeight_injective hheight
  subst f
  have hphase : z = w := by
    have hq : rimPoint z = rimPoint w := by
      apply (fullOuterSeamDiffeomorph p hp e).injective
      apply Subtype.ext
      exact (fullOuterSeamMap_zero p hp e z).trans (he.trans (fullOuterSeamMap_zero p hp e w).symm)
    exact congrArg (fun q : fullOuterSeamDomain ↦ q.val.1) hq
  subst z
  exact disjoint_left.mp (disjoint_separatedOuterRimPhases hε
    (fun h ↦ hij (Prod.ext rfl h))) hw hz

/-- The native outer seam image of the strip with phase margin `ε` and signed
depth satisfying `|depth| ≤ r`, at the end and on the side specified by `i`.
This image is compact for `r < 1 / 8` (X, lines 652–656 and 864–883). -/
def regularOuterRimSupport (i : Bool × Bool) (ε r : ℝ) : Set (IntrinsicBoundary p hp) :=
  fullOuterSeamMap p hp i.1 '' {q | q.val.1 ∈ separatedOuterRimPhases i.2 ε ∧ |q.val.2| ≤ r}

/-- The native outer seam image of the open strip with strict phase margin
`ε / 2` and signed depth satisfying `|depth| < 2 * r`, at the end and on the
side specified by `i` (X, lines 652–656 and 864–883). -/
def regularOuterRimPatch (i : Bool × Bool) (ε r : ℝ) : Set (IntrinsicBoundary p hp) :=
  fullOuterSeamMap p hp i.1 '' {q |
    (if i.2 then 1 / 2 + ε / 2 < (2 * (q.val.1 : ℂ)).re
      else (2 * (q.val.1 : ℂ)).re < 1 / 2 - ε / 2) ∧ |q.val.2| < 2 * r}

private theorem isCompact_regularOuterRimSupport (i : Bool × Bool) (ε : ℝ)
    {r : ℝ} (hr : r < 1 / 8) : IsCompact (regularOuterRimSupport p hp i ε r) := by
  let K := separatedOuterRimPhases i.2 ε ×ˢ Icc (-r) r
  have hK : IsCompact K := (isCompact_separatedOuterRimPhases i.2 ε).prod isCompact_Icc
  have hsub : K ⊆ (fullOuterSeamDomain : Set (Circle × ℝ)) := by
    rintro ⟨w, d⟩ ⟨_, hd⟩
    exact ⟨(neg_lt_neg hr).trans_le hd.1, hd.2.trans_lt hr⟩
  have hc : IsCompact (Subtype.val ⁻¹' K : Set fullOuterSeamDomain) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun q hq ↦ ⟨⟨q, hsub hq⟩, rfl⟩)
  have he : (Subtype.val ⁻¹' K : Set fullOuterSeamDomain) =
      {q | q.val.1 ∈ separatedOuterRimPhases i.2 ε ∧ |q.val.2| ≤ r} := by
    ext q
    exact and_congr_right (fun _ ↦ abs_le.symm)
  rw [he] at hc
  exact hc.image (fullOuterSeamMap_local p hp i.1).contMDiff.continuous

private theorem isOpen_regularOuterRimPatch (i : Bool × Bool) (ε r : ℝ) :
    IsOpen (regularOuterRimPatch p hp i ε r) := by
  apply (fullOuterSeamMap_local p hp i.1).isOpenMap
  have hRe : Continuous (fun q : fullOuterSeamDomain ↦ (2 * (q.val.1 : ℂ)).re) :=
    Complex.continuous_re.comp (continuous_const.mul
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)))
  have hdepth : IsOpen {q : fullOuterSeamDomain | |q.val.2| < 2 * r} :=
    isOpen_lt (continuous_snd.comp continuous_subtypeVal).abs continuous_const
  have hphase : IsOpen {q : fullOuterSeamDomain |
      if i.2 then 1 / 2 + ε / 2 < (2 * (q.val.1 : ℂ)).re
      else (2 * (q.val.1 : ℂ)).re < 1 / 2 - ε / 2} := by
    rcases i with ⟨_, b⟩
    cases b
    · exact isOpen_lt hRe continuous_const
    · exact isOpen_lt continuous_const hRe
  exact hphase.inter hdepth

private theorem regularOuterRimSupport_subset_patch (i : Bool × Bool) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) :
    regularOuterRimSupport p hp i ε r ⊆ regularOuterRimPatch p hp i ε r := by
  rintro _ ⟨q, ⟨hw, hd⟩, rfl⟩
  refine ⟨q, ⟨?_, by linarith only [hd, hr]⟩, rfl⟩
  rcases i with ⟨_, b⟩
  cases b
  · change (2 * (q.val.1 : ℂ)).re ≤ 1 / 2 - ε at hw
    change (2 * (q.val.1 : ℂ)).re < 1 / 2 - ε / 2
    linarith only [hw, hε]
  · change 1 / 2 + ε ≤ (2 * (q.val.1 : ℂ)).re at hw
    change 1 / 2 + ε / 2 < (2 * (q.val.1 : ℂ)).re
    linarith only [hw, hε]

private theorem regularOuterRimPatch_subset_support (i : Bool × Bool) (ε r : ℝ) :
    regularOuterRimPatch p hp i ε r ⊆ regularOuterRimSupport p hp i (ε / 2) (2 * r) := by
  rintro _ ⟨q, ⟨hw, hd⟩, rfl⟩
  refine ⟨q, ⟨?_, hd.le⟩, rfl⟩
  rcases i with ⟨_, b⟩
  cases b
  · exact (show (2 * (q.val.1 : ℂ)).re < 1 / 2 - ε / 2 from hw).le
  · exact (show 1 / 2 + ε / 2 < (2 * (q.val.1 : ℂ)).re from hw).le

private theorem exists_regularOuterRimSupport_subset (i : Bool × Bool) (ε : ℝ)
    {O : Set (IntrinsicBoundary p hp)} (hO : IsOpen O)
    (hzero : fullOuterSeamRim p hp i.1 '' separatedOuterRimPhases i.2 ε ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 8 ∧ regularOuterRimSupport p hp i ε r ⊆ O := by
  let V := fullOuterSeamMap p hp i.1 ⁻¹' O
  have hV : IsOpen V := hO.preimage (fullOuterSeamMap_local p hp i.1).contMDiff.continuous
  obtain ⟨N, hN, hNV⟩ := isOpen_induced_iff.mp hV
  have hIN : separatedOuterRimPhases i.2 ε ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨w, d⟩ ⟨hw, hd⟩
    have hz : d = 0 := mem_singleton_iff.mp hd
    subst d
    change rimPoint w ∈ Subtype.val ⁻¹' N
    rw [hNV]
    change fullOuterSeamMap p hp i.1 (rimPoint w) ∈ O
    rw [show fullOuterSeamMap p hp i.1 (rimPoint w) = fullOuterSeamRim p hp i.1 w
      from fullOuterSeamMap_zero p hp i.1 w]
    exact hzero (mem_image_of_mem _ hw)
  obtain ⟨U, J, _, hJ, hKU, h0J, hUJ⟩ :=
    generalized_tube_lemma (isCompact_separatedOuterRimPhases i.2 ε) isCompact_singleton hN hIN
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (by simp))
  let r := min (δ / 2) (1 / 16 : ℝ)
  refine ⟨r, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  rintro _ ⟨q, ⟨hw, hd⟩, rfl⟩
  have hqd : q.val.2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hq : q.val ∈ N := hUJ ⟨hKU hw, hqd⟩
  change q ∈ V
  rwa [← hNV]

/-- Given a positive phase margin `ε` and a closed set `F` disjoint from all four
zero-depth phase images at margin `ε / 2`, there is a common signed-depth bound
`0 < r` with `2 * r < 1 / 8`. At each end and on each side, the open patch
contains the compact support, and its closure lies in the corresponding native
outer seam image. The four closures are pairwise disjoint and each avoids both
`F` and the pullback of the rounded exterior cuff at winding `n` and rounding
time `s` (X, lines 652–656 and 864–883). -/
theorem exists_disjoint_regularOuterRimPatches_avoiding (n : ℤ) (s : I) {ε : ℝ} (hε : 0 < ε)
    {F : Set (IntrinsicBoundary p hp)} (hF : IsClosed F)
    (hZF : ∀ i : Bool × Bool,
      Disjoint (fullOuterSeamRim p hp i.1 '' separatedOuterRimPhases i.2 (ε / 2)) F) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < 1 / 8 ∧
      Pairwise (fun i j ↦ Disjoint (closure (regularOuterRimPatch p hp i ε r))
        (closure (regularOuterRimPatch p hp j ε r))) ∧
      ∀ i, IsOpen (regularOuterRimPatch p hp i ε r) ∧
        IsCompact (regularOuterRimSupport p hp i ε r) ∧
        regularOuterRimSupport p hp i ε r ⊆ regularOuterRimPatch p hp i ε r ∧
        closure (regularOuterRimPatch p hp i ε r) ⊆ fullOuterSeamImage p hp i.1 ∧
        Disjoint (closure (regularOuterRimPatch p hp i ε r))
          ((fun z : IntrinsicBoundary p hp ↦ physicalBar p hp z.val) ⁻¹'
            range (roundedCuff p hp n s)) ∧
        Disjoint (closure (regularOuterRimPatch p hp i ε r)) F := by
  let Z (i : Bool × Bool) :=
    fullOuterSeamRim p hp i.1 '' separatedOuterRimPhases i.2 (ε / 2)
  have hZ (i) : IsCompact (Z i) :=
    (isCompact_separatedOuterRimPhases i.2 (ε / 2)).image
      (fullOuterSeamRim_continuous p hp i.1)
  have hZZ : Pairwise fun i j ↦ Disjoint (𝓝ˢ (Z i)) (𝓝ˢ (Z j)) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed (hZ i) (hZ j) (hZ j).isClosed
      (disjoint_fullOuterSeamRim_images p hp (half_pos hε) hij)).disjoint_nhdsSet
  obtain ⟨N, hN, hNN⟩ := hZZ.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet (Z i))
  let A := (fun z : IntrinsicBoundary p hp ↦ physicalBar p hp z.val) ⁻¹'
    range (roundedCuff p hp n s)
  have hA : IsClosed A :=
    (roundedCuff_closed p hp n s).isClosed_range.preimage
      ((physicalBar p hp).continuous.comp continuous_subtypeVal)
  have hZA (i) : Z i ⊆ Aᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hc
    exact separatedOuterRimPhases_re_ne (half_pos hε) hw
      ((fullOuterSeamRim_on_externalCuff_iff p hp i.1 n s w).mp hc)
  let O (i) := N i ∩ (fullOuterSeamImage p hp i.1 : Set _) ∩ Aᶜ ∩ Fᶜ
  have hO (i) : IsOpen (O i) :=
    (((hN i).1.inter (fullOuterSeamImage p hp i.1).isOpen).inter
      hA.isOpen_compl).inter hF.isOpen_compl
  have hZO (i) : Z i ⊆ O i := fun z hz ↦
    ⟨⟨⟨(hN i).2 hz, range_fullOuterSeamRim_subset p hp i.1 (image_subset_range _ _ hz)⟩,
      hZA i hz⟩, fun h ↦ disjoint_left.mp (hZF i) hz h⟩
  choose t ht ht' hsub using fun i ↦ exists_regularOuterRimSupport_subset p hp i (ε / 2)
    (hO i) (hZO i)
  let u (e : Bool) := min (t (e, false)) (t (e, true))
  let v := min (u false) (u true)
  have hv : 0 < v := lt_min (lt_min (ht _) (ht _)) (lt_min (ht _) (ht _))
  have hvt (i) : v ≤ t i := by
    rcases i with ⟨e, b⟩
    have he : v ≤ u e := by
      cases e
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hb : u e ≤ t (e, b) := by
      cases b
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact he.trans hb
  let r := v / 2
  have hr : 0 < r := half_pos hv
  have hr' : 2 * r < 1 / 8 := by
    have h := (hvt (false, false)).trans_lt (ht' (false, false))
    dsimp [r]
    linarith
  have hcl (i) : closure (regularOuterRimPatch p hp i ε r) ⊆ O i := by
    refine (closure_minimal (regularOuterRimPatch_subset_support p hp i ε r)
      (isCompact_regularOuterRimSupport p hp i (ε / 2) hr').isClosed).trans ?_
    rintro _ ⟨q, ⟨hw, hd⟩, rfl⟩
    apply hsub i
    refine ⟨q, ⟨hw, hd.trans ?_⟩, rfl⟩
    have h := hvt i
    dsimp [r]
    linarith
  refine ⟨r, hr, hr', ?_, fun i ↦ ⟨isOpen_regularOuterRimPatch p hp i ε r,
    isCompact_regularOuterRimSupport p hp i ε (by linarith),
    regularOuterRimSupport_subset_patch p hp i hε hr,
    fun z hz ↦ (hcl i hz).1.1.2, disjoint_left.mpr fun z hz ↦ (hcl i hz).1.2,
    disjoint_left.mpr fun z hz ↦ (hcl i hz).2⟩⟩
  intro i j hij
  exact (hNN hij).mono (fun z hz ↦ (hcl i hz).1.1.1) (fun z hz ↦ (hcl j hz).1.1.1)

/-- Given a positive phase margin `ε`, there is a common signed-depth bound
`0 < r` with `2 * r < 1 / 8`. At each end and on each side, the open patch
contains the compact support, and its closure lies in the corresponding native
outer seam image. The four closures are pairwise disjoint and each avoids the
pullback of the rounded exterior cuff at winding `n` and rounding time `s`
(X, lines 652–656 and 864–883). -/
theorem exists_disjoint_regularOuterRimPatches (n : ℤ) (s : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < 1 / 8 ∧
      Pairwise (fun i j ↦ Disjoint (closure (regularOuterRimPatch p hp i ε r))
        (closure (regularOuterRimPatch p hp j ε r))) ∧
      ∀ i, IsOpen (regularOuterRimPatch p hp i ε r) ∧
        IsCompact (regularOuterRimSupport p hp i ε r) ∧
        regularOuterRimSupport p hp i ε r ⊆ regularOuterRimPatch p hp i ε r ∧
        closure (regularOuterRimPatch p hp i ε r) ⊆ fullOuterSeamImage p hp i.1 ∧
        Disjoint (closure (regularOuterRimPatch p hp i ε r))
          ((fun z : IntrinsicBoundary p hp ↦ physicalBar p hp z.val) ⁻¹'
            range (roundedCuff p hp n s)) := by
  obtain ⟨r, hr, hdepth, hpair, hpatch⟩ :=
    exists_disjoint_regularOuterRimPatches_avoiding p hp n s hε
      (F := ∅) isClosed_empty (fun _ ↦ disjoint_empty _)
  refine ⟨r, hr, hdepth, hpair, fun i ↦ ?_⟩
  obtain ⟨ho, hc, hsub, hseam, hext, _⟩ := hpatch i
  exact ⟨ho, hc, hsub, hseam, hext⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
