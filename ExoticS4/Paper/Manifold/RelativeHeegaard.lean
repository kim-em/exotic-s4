module

public import ExoticS4.Paper.Manifold.BarHeegaard
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional

/-! # Relative Heegaard splittings in standard compression-body form

The compact smooth three-manifold with nonempty connected boundary `F` is split
into a positive genus-`g` handlebody and a negative compression body obtained
from `F × [0, 1]` by attaching `g - b` disjoint smooth one-handles to `F × {1}`
with corners rounded (X l.1445–1451, 3421–3425; Kobayashi Thm 2.1, Martelli
Thm 1.7.14, Scharlemann §§2.2–2.4). Away from the closed attachment locus on
`F`, and everywhere on the lower collar `F × [0, 1/2]`, the negative product is
smooth through both end faces and agrees with the complete compression map.
-/

public section

open Set Topology Metric TauCeti TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

variable (M : Type) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A closed oriented genus-`g` surface embedded in the intrinsic interior of
the compact three-manifold (X l.1445–1448). -/
structure RelativeHeegaardSurface (g : ℕ) where
  /-- The underlying closed surface. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : ConnectedSpace carrier]
  [charted : ChartedSpace ℂ carrier]
  [smooth : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- An orientation of the splitting surface. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) carrier (Fin 2)
  euler : OAI.AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ carrier
    (2 - 2 * (g : ℤ))
  /-- The actual inclusion into the compact three-manifold. -/
  incl : C(carrier, M)
  embedding : IsEmbedding incl
  incl_smooth : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ incl
  incl_immersive : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) incl p)
  range_interior : range incl ⊆ (𝓡∂ 3).interior M

attribute [instance] RelativeHeegaardSurface.top RelativeHeegaardSurface.t2
  RelativeHeegaardSurface.compact RelativeHeegaardSurface.connected
  RelativeHeegaardSurface.charted RelativeHeegaardSurface.smooth

variable {M}

/-- Smooth co-core disks with pairwise disjoint product neighborhoods on one
side of the exterior splitting (X l.1445–1451). Each product neighborhood
extends over `[-2, 2]` while cutting omits the open inner slab `(-1, 1)`, so
transverse widths can be shrunk without losing the complete compression. -/
structure RelativeHeegaardDiskSystem {g : ℕ} (S : RelativeHeegaardSurface M g)
    (side : Set M) (n : ℕ) where
  /-- Product neighborhoods extending each closed co-core thickening. -/
  disk : Fin n → OpenPartialHomeomorph (ℂ × ℝ) M
  source_contains : ∀ i, closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2 ⊆ (disk i).source
  disk_smooth : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡∂ 3) ∞ (disk i) (disk i).source
  disk_symm_smooth : ∀ i,
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ (disk i).symm (disk i).target
  /-- In each product chart, `side` is cut out by the closed unit disk `‖z‖ ≤ 1`. -/
  disk_mem_side_iff : ∀ i, ∀ p ∈ (disk i).source, disk i p ∈ side ↔ p.1 ∈ closedBall (0 : ℂ) 1
  disk_interior : ∀ i, disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) ⊆ (𝓡∂ 3).interior M
  disk_disjoint : Pairwise fun i j ↦ Disjoint
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2))
    (disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2))
  meets_surface : ∀ i,
    (disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)) ∩ range S.incl =
      disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)
  nonseparating : ∀ i,
    IsConnected (S.incl ⁻¹' (disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ

namespace RelativeHeegaardDiskSystem

noncomputable section

variable {g n : ℕ} {S : RelativeHeegaardSurface M g} {side : Set M}
  (D : RelativeHeegaardDiskSystem S side n)

/-- Every closed `[-2, 2]` disk thickening lies in `side`. -/
theorem disk_subset (i : Fin n) :
    D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) ⊆ side := by
  rintro _ ⟨p, hp, rfl⟩
  exact (D.disk_mem_side_iff i p (D.source_contains i hp)).mpr hp.1

/-- Every closed `[-1, 1]` disk thickening lies in `side`. -/
theorem disk_unit_subset (i : Fin n) :
    D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ side :=
  (image_mono (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)))).trans
    (D.disk_subset i)

/-- Cutting the thickened disks retains their two end disks at `±1`
(X l.1445–1451). -/
@[expose]
noncomputable def cutSide : Set M :=
  side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- Linear rescaling of the transverse coordinate on `ℂ × ℝ`. -/
def scaleHomeo (ε : ℝ) (hε : 0 < ε) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun p := (p.1, ε * p.2)
  invFun p := (p.1, ε⁻¹ * p.2)
  left_inv p := Prod.ext rfl (inv_mul_cancel_left₀ hε.ne' p.2)
  right_inv p := Prod.ext rfl (mul_inv_cancel_left₀ hε.ne' p.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem scaleHomeo_contDiff (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (scaleHomeo ε hε) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

private theorem scaleHomeo_symm_contDiff (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (Homeomorph.symm (scaleHomeo ε hε)) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

/-- Rescale the transverse thickness of every disk thickening by `ε ∈ (0, 1]`. -/
noncomputable def shrink (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    RelativeHeegaardDiskSystem S side n := by
  let f := (scaleHomeo ε hε0).toOpenPartialHomeomorph
  have hsub : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2,
      f p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2 := fun p hp ↦
    ⟨hp.1, by change -2 ≤ ε * p.2 ∧ ε * p.2 ≤ 2
              exact ⟨by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩⟩
  have hsubSphere : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2,
      f p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2 := fun p hp ↦
    ⟨hp.1, by change -2 ≤ ε * p.2 ∧ ε * p.2 ≤ 2
              exact ⟨by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩⟩
  have hImg (i : Fin n) :
      (f.trans (D.disk i)) '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) ⊆
        D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨f p, hsub p hp, rfl⟩
  refine
    { disk := fun i ↦ f.trans (D.disk i)
      source_contains := fun i p hp ↦ ⟨mem_univ _, D.source_contains i (hsub p hp)⟩
      disk_smooth := fun i ↦
        (D.disk_smooth i).comp (scaleHomeo_contDiff ε hε0).contMDiff.contMDiffOn
          (fun _ h ↦ h.2)
      disk_symm_smooth := fun i ↦
        ((scaleHomeo_symm_contDiff ε hε0).contMDiff.comp_contMDiffOn (D.disk_symm_smooth i)).mono
          (fun _ h ↦ h.1)
      disk_mem_side_iff := fun i p hp ↦ D.disk_mem_side_iff i (f p) hp.2
      disk_interior := fun i ↦ (hImg i).trans (D.disk_interior i)
      disk_disjoint := fun i j hij ↦ (D.disk_disjoint hij).mono (hImg i) (hImg j)
      meets_surface := fun i ↦ ?_
      nonseparating := fun i ↦ ?_ }
  · apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, hx⟩
      have hmem : D.disk i (f p) ∈
          (D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)) ∩ range S.incl :=
        ⟨⟨f p, hsub p hp, rfl⟩, hx⟩
      rw [D.meets_surface i] at hmem
      rcases hmem with ⟨q, hq, hqe⟩
      have hqp : q = f p := (D.disk i).injOn
        (D.source_contains i ⟨sphere_subset_closedBall hq.1, hq.2⟩)
        (D.source_contains i (hsub p hp)) hqe
      have hsp : p.1 ∈ sphere (0 : ℂ) 1 := by
        simpa [f, scaleHomeo, hqp] using hq.1
      exact ⟨p, ⟨hsp, hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨p, ⟨sphere_subset_closedBall hp.1, hp.2⟩, rfl⟩, ?_⟩
      have hmem : D.disk i (f p) ∈ D.disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) :=
        ⟨f p, hsubSphere p hp, rfl⟩
      rw [← D.meets_surface i] at hmem
      exact hmem.2
  · convert D.nonseparating i using 3
    ext x
    simp [f, scaleHomeo]

/-- The central curve of a shrunk disk coincides with the original central curve. -/
@[simp]
theorem shrink_disk_apply (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (i : Fin n) (p : ℂ × ℝ) :
    (D.shrink ε hε0 hε1).disk i p = D.disk i (p.1, ε * p.2) := by
  unfold shrink
  rfl

private def collarPiece (ε : ℝ) (t : ℝ) : ℝ :=
  if t ≤ -ε then -2 + (1 / (2 - ε)) * (t + 2)
  else if ε ≤ t then 2 - (1 / (2 - ε)) * (2 - t)
  else t

private def collarPieceInv (ε : ℝ) (t : ℝ) : ℝ :=
  if t ≤ -1 then -2 + (2 - ε) * (t + 2)
  else if 1 ≤ t then 2 - (2 - ε) * (2 - t)
  else t

private theorem collarPiece_neg_two (ε : ℝ) (hε1 : ε ≤ 1) :
    collarPiece ε (-2) = -2 := by
  simp [collarPiece, show (-2 : ℝ) ≤ -ε by linarith]

private theorem collarPiece_two (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    collarPiece ε 2 = 2 := by
  have h1 : ¬ ((2 : ℝ) ≤ -ε) := by linarith
  have h2 : ε ≤ 2 := by linarith
  simp [collarPiece, h1, h2]

private theorem collarPieceInv_neg_two (ε : ℝ) : collarPieceInv ε (-2) = -2 := by
  simp [collarPieceInv]

private theorem collarPieceInv_two (ε : ℝ) : collarPieceInv ε 2 = 2 := by
  simp [collarPieceInv, show ¬ ((2 : ℝ) ≤ -1) by norm_num]

private theorem collarPiece_left_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-ε) ∪ Icc ε 2) :
    collarPieceInv ε (collarPiece ε t) = t := by
  have h2e : (2 : ℝ) - ε ≠ 0 := by linarith
  have h2ep : (0 : ℝ) < 2 - ε := by linarith
  rcases ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hcp : collarPiece ε t = -2 + (1 / (2 - ε)) * (t + 2) := by
      simp [collarPiece, hu]
    have hle : collarPiece ε t ≤ -1 := by
      rw [hcp]
      have : (1 / (2 - ε)) * (t + 2) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ h2ep]
        linarith
      linarith
    have hci : collarPieceInv ε (collarPiece ε t) = -2 + (2 - ε) * (collarPiece ε t + 2) := by
      simp [collarPieceInv, hle]
    rw [hci, hcp]
    field_simp [h2e]
    ring
  · have hnot : ¬ (t ≤ -ε) := by linarith
    have hcp : collarPiece ε t = 2 - (1 / (2 - ε)) * (2 - t) := by
      simp [collarPiece, hnot, hl]
    have hge : 1 ≤ collarPiece ε t := by
      rw [hcp]
      have : (1 / (2 - ε)) * (2 - t) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ h2ep]
        linarith
      linarith
    have hnot1 : ¬ (collarPiece ε t ≤ -1) := by linarith
    have hci : collarPieceInv ε (collarPiece ε t) = 2 - (2 - ε) * (2 - collarPiece ε t) := by
      simp [collarPieceInv, hnot1, hge]
    rw [hci, hcp]
    field_simp [h2e]
    ring

private theorem collarPiece_right_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2) :
    collarPiece ε (collarPieceInv ε t) = t := by
  have h2e : (2 : ℝ) - ε ≠ 0 := by linarith
  rcases ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · have hci : collarPieceInv ε t = -2 + (2 - ε) * (t + 2) := by
      simp [collarPieceInv, hu]
    have hle : collarPieceInv ε t ≤ -ε := by
      rw [hci]
      nlinarith
    have hcp : collarPiece ε (collarPieceInv ε t) =
        -2 + (1 / (2 - ε)) * (collarPieceInv ε t + 2) := by
      simp [collarPiece, hle]
    rw [hcp, hci]
    field_simp [h2e]
    ring
  · have hnot : ¬ (t ≤ -1) := by linarith
    have hci : collarPieceInv ε t = 2 - (2 - ε) * (2 - t) := by
      simp [collarPieceInv, hnot, hl]
    have hge : ε ≤ collarPieceInv ε t := by
      rw [hci]
      nlinarith
    have hnot1 : ¬ (collarPieceInv ε t ≤ -ε) := by linarith
    have hcp : collarPiece ε (collarPieceInv ε t) =
        2 - (1 / (2 - ε)) * (2 - collarPieceInv ε t) := by
      simp [collarPiece, hnot1, hge]
    rw [hcp, hci]
    field_simp [h2e]
    ring

private theorem collarPiece_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-ε) ∪ Icc ε 2) :
    collarPiece ε t ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2 := by
  have h2ep : (0 : ℝ) < 2 - ε := by linarith
  rcases ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · left
    have hcp : collarPiece ε t = -2 + (1 / (2 - ε)) * (t + 2) := by simp [collarPiece, hu]
    rw [hcp]
    have hnn : 0 ≤ (1 / (2 - ε)) * (t + 2) := mul_nonneg (by positivity) (by linarith)
    have hle : (1 / (2 - ε)) * (t + 2) ≤ 1 := by rw [one_div, inv_mul_le_iff₀ h2ep]; linarith
    exact ⟨by linarith, by linarith⟩
  · right
    have hcp : collarPiece ε t = 2 - (1 / (2 - ε)) * (2 - t) := by
      simp [collarPiece, show ¬ (t ≤ -ε) by linarith, hl]
    rw [hcp]
    have hnn : 0 ≤ (1 / (2 - ε)) * (2 - t) := mul_nonneg (by positivity) (by linarith)
    have hle : (1 / (2 - ε)) * (2 - t) ≤ 1 := by rw [one_div, inv_mul_le_iff₀ h2ep]; linarith
    exact ⟨by linarith, by linarith⟩

private theorem collarPieceInv_mem {ε : ℝ} (hε1 : ε ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-2 : ℝ) (-1) ∪ Icc 1 2) :
    collarPieceInv ε t ∈ Icc (-2 : ℝ) (-ε) ∪ Icc ε 2 := by
  rcases ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · left
    have hci : collarPieceInv ε t = -2 + (2 - ε) * (t + 2) := by simp [collarPieceInv, hu]
    rw [hci]
    exact ⟨by nlinarith, by nlinarith⟩
  · right
    have hci : collarPieceInv ε t = 2 - (2 - ε) * (2 - t) := by
      simp [collarPieceInv, show ¬ (t ≤ -1) by linarith, hl]
    rw [hci]
    exact ⟨by nlinarith, by nlinarith⟩

private theorem continuousOn_collarPiece {ε : ℝ} (hε0 : 0 < ε) :
    ContinuousOn (collarPiece ε) (Icc (-2 : ℝ) (-ε) ∪ Icc ε 2) := by
  have h1 : ContinuousOn (collarPiece ε) (Icc (-2 : ℝ) (-ε)) :=
    ContinuousOn.congr (f := fun t ↦ -2 + (1 / (2 - ε)) * (t + 2))
      (by fun_prop) (fun t ht ↦ by simp [collarPiece, ht.2])
  have h2 : ContinuousOn (collarPiece ε) (Icc ε 2) :=
    ContinuousOn.congr (f := fun t ↦ 2 - (1 / (2 - ε)) * (2 - t))
      (by fun_prop) (fun t ht ↦ by simp [collarPiece, show ¬ (t ≤ -ε) by linarith [ht.1], ht.1])
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private theorem continuousOn_collarPieceInv (ε : ℝ) :
    ContinuousOn (collarPieceInv ε) (Icc (-2 : ℝ) (-1) ∪ Icc 1 2) := by
  have h1 : ContinuousOn (collarPieceInv ε) (Icc (-2 : ℝ) (-1)) :=
    ContinuousOn.congr (f := fun t ↦ -2 + (2 - ε) * (t + 2))
      (by fun_prop) (fun t ht ↦ by simp [collarPieceInv, ht.2])
  have h2 : ContinuousOn (collarPieceInv ε) (Icc 1 2) :=
    ContinuousOn.congr (f := fun t ↦ 2 - (2 - ε) * (2 - t))
      (by fun_prop) (fun t ht ↦ by simp [collarPieceInv, show ¬ (t ≤ -1) by linarith [ht.1], ht.1])
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private theorem isOpen_openSlab_in_side (i : Fin n) :
    IsOpen ((Subtype.val : side → M) ⁻¹'
      (D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2))) := by
  have hOpen : IsOpen (D.disk i '' ((D.disk i).source ∩ (univ ×ˢ Ioo (-2 : ℝ) 2))) :=
    (D.disk i).isOpen_image_of_subset_source
      ((D.disk i).open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left
  convert hOpen.preimage continuous_subtypeVal using 1
  ext ⟨x, hx⟩
  simp only [mem_preimage, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨D.source_contains i ⟨hp1, hp2.1.le, hp2.2.le⟩, hp2⟩, rfl⟩
  · rintro ⟨p, ⟨hps, hp2⟩, hpe⟩
    have hp1 : p.1 ∈ closedBall (0 : ℂ) 1 := (D.disk_mem_side_iff i p hps).mp (hpe.symm ▸ hx)
    exact ⟨p, ⟨hp1, hp2⟩, hpe⟩

private def diskCollar (r : ℝ) (i : Fin n) : Set M :=
  D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ (Icc (-2 : ℝ) (-r) ∪ Icc r 2))

private theorem diskCollar_subset_thickening {r : ℝ} (hr0 : 0 ≤ r) (i : Fin n) :
    D.diskCollar r i ⊆ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
    (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩, rfl⟩

private theorem isClosed_diskCollar [T2Space M] {r : ℝ} (hr0 : 0 ≤ r) (i : Fin n) :
    IsClosed (D.diskCollar r i) :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc.union isCompact_Icc)
    |>.image_of_continuousOn ((D.disk i).continuousOn.mono fun p hp ↦
      D.source_contains i ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩)).isClosed

private theorem shrink_cutSide_eq (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (D.shrink ε hε0 hε1).cutSide =
      side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-ε) ε) := by
  ext x
  simp only [cutSide, mem_sdiff, mem_iUnion, mem_image, Prod.exists, shrink_disk_apply]
  refine and_congr_right fun _ ↦ not_congr (exists_congr fun i ↦ ?_)
  constructor
  · rintro ⟨z, t, ⟨hz, ht1, ht2⟩, rfl⟩
    exact ⟨z, ε * t, ⟨hz, by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨z, s, ⟨hz, hs1, hs2⟩, rfl⟩
    have hinv := inv_mul_cancel₀ hε0.ne'
    have hpos := inv_pos.mpr hε0
    exact ⟨z, ε⁻¹ * s, ⟨hz, by nlinarith, by nlinarith⟩, by simp [mul_inv_cancel_left₀ hε0.ne']⟩

private def collarMap (r : ℝ) (f : ℝ → ℝ) (x : M) : M := by
  classical
  exact if h : ∃ i, x ∈ D.diskCollar r i then
    let i := h.choose
    let q := (D.disk i).symm x
    D.disk i (q.1, f q.2)
  else x

private theorem collarMap_eq_of_mem {r : ℝ} (hr0 : 0 ≤ r) (f : ℝ → ℝ)
    (i : Fin n) {x : M} (hx : x ∈ D.diskCollar r i) :
    D.collarMap r f x = D.disk i (((D.disk i).symm x).1, f ((D.disk i).symm x).2) := by
  classical
  have hex : ∃ j, x ∈ D.diskCollar r j := ⟨i, hx⟩
  have hji : hex.choose = i := by
    by_contra hne
    exact disjoint_left.mp (D.disk_disjoint hne)
      (D.diskCollar_subset_thickening hr0 _ hex.choose_spec)
      (D.diskCollar_subset_thickening hr0 _ hx)
  simp only [collarMap, dite_eq_left hex, hji]

private theorem collarMap_eq_self_of_notMem_openSlab {r : ℝ} (hr0 : 0 ≤ r)
    (f : ℝ → ℝ) (hneg : f (-2) = -2) (hpos : f 2 = 2) {x : M}
    (hx : ∀ i, x ∉ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2)) :
    D.collarMap r f x = x := by
  classical
  by_cases h : ∃ i, x ∈ D.diskCollar r i
  · rcases h with ⟨i, hi⟩
    rw [D.collarMap_eq_of_mem hr0 f i hi]
    rcases hi with ⟨p, hp, rfl⟩
    have hps : p ∈ (D.disk i).source := D.source_contains i
      ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
    rw [(D.disk i).left_inv hps]
    have hnot : p.2 ∉ Ioo (-2 : ℝ) 2 := fun ht ↦ hx i ⟨p, ⟨hp.1, ht⟩, rfl⟩
    rcases hp.2 with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · have he : p.2 = -2 := le_antisymm (le_of_not_gt fun hgt ↦ hnot ⟨hgt, by linarith⟩) hl
      rw [he, hneg]; exact congrArg (D.disk i) (Prod.ext rfl he.symm)
    · have he : p.2 = 2 := le_antisymm hu (le_of_not_gt fun hlt ↦ hnot ⟨by linarith, hlt⟩)
      rw [he, hpos]; exact congrArg (D.disk i) (Prod.ext rfl he.symm)
  · simp [collarMap, dite_eq_right h]

private theorem continuous_collarMap_on_cut [T2Space M] {r s : ℝ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-2 : ℝ) (-r) ∪ Icc r 2))
    (hf_mem : ∀ t ∈ Icc (-2 : ℝ) (-r) ∪ Icc r 2, f t ∈ Icc (-2 : ℝ) (-s) ∪ Icc s 2)
    (hneg : f (-2) = -2) (hpos : f 2 = 2)
    {C : Set M} (hC_sub : C ⊆ side)
    (hC_collar : ∀ i (x : M), x ∈ C →
      x ∈ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2) → x ∈ D.diskCollar r i) :
    Continuous (fun x : C ↦ D.collarMap r f x.val) := by
  let O (i : Fin n) : Set M := D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-2 : ℝ) 2)
  let incl : C → side := fun x ↦ ⟨x.val, hC_sub x.property⟩
  have hincl : Continuous incl := continuous_subtypeVal.subtype_mk _
  let pieces : Option (Fin n) → Set C
    | none => (⋃ i, (Subtype.val ⁻¹' O i))ᶜ
    | some i => Subtype.val ⁻¹' D.diskCollar r i
  have hclosed : ∀ o, IsClosed (pieces o) := by
    rintro (_ | i)
    · exact (isOpen_iUnion fun i ↦ (D.isOpen_openSlab_in_side i).preimage hincl).isClosed_compl
    · exact (D.isClosed_diskCollar hr0 i).preimage continuous_subtypeVal
  have hcover : ⋃ o, pieces o = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases h : ∃ i, x.val ∈ O i
    · rcases h with ⟨i, hi⟩
      rcases hi with ⟨p, hp, hpe⟩
      exact ⟨some i, hC_collar i x.val x.property ⟨p, ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, hpe⟩⟩
    · exact ⟨none, by simpa [pieces] using h⟩
  refine continuousOn_univ.mp (hcover ▸ LocallyFinite.continuousOn_iUnion
    (locallyFinite_of_finite _) hclosed fun o ↦ ?_)
  cases o with
  | none =>
    refine continuous_subtypeVal.continuousOn.congr fun x hx ↦ ?_
    exact D.collarMap_eq_self_of_notMem_openSlab hr0 f hneg hpos fun i hi ↦
      hx (mem_iUnion.mpr ⟨i, hi⟩)
  | some i =>
    have hsymm : ContinuousOn (D.disk i).symm (D.diskCollar r i) :=
      (D.disk i).continuousOn_symm.mono fun x hx ↦ by
        rcases D.diskCollar_subset_thickening hr0 i hx with ⟨p, hp, rfl⟩
        exact (D.disk i).map_source (D.source_contains i hp)
    have hmaps : MapsTo (fun x ↦ (((D.disk i).symm x).1, f ((D.disk i).symm x).2))
        (D.diskCollar r i) (D.disk i).source := by
      rintro _ ⟨p, hp, rfl⟩
      have hps : p ∈ (D.disk i).source := D.source_contains i
        ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
      dsimp only
      rw [(D.disk i).left_inv hps]
      exact D.source_contains i ⟨hp.1, (hf_mem p.2 hp.2).elim
        (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
    have hpair : ContinuousOn (fun x ↦ (((D.disk i).symm x).1, f ((D.disk i).symm x).2))
        (D.diskCollar r i) := by
      refine (continuous_fst.comp_continuousOn hsymm).prodMk ?_
      refine hf_cont.comp (continuous_snd.comp_continuousOn hsymm) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hps : p ∈ (D.disk i).source := D.source_contains i
        ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
      dsimp only
      rw [(D.disk i).left_inv hps]
      exact hp.2
    exact (((D.disk i).continuousOn.comp hpair hmaps).comp continuous_subtypeVal.continuousOn
      fun _ hx ↦ hx).congr fun _ hx ↦ D.collarMap_eq_of_mem hr0 f i hx

private theorem collarMap_mem_cut {r s : ℝ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hs1 : s ≤ 2)
    {f : ℝ → ℝ} (hf_mem : ∀ t ∈ Icc (-2 : ℝ) (-r) ∪ Icc r 2, f t ∈ Icc (-2 : ℝ) (-s) ∪ Icc s 2)
    {x : M} (hx : x ∈ side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-r) r)) :
    D.collarMap r f x ∈ side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-s) s) := by
  classical
  have hcol (i : Fin n) (hK : x ∈ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)) :
      x ∈ D.diskCollar r i := by
    rcases hK with ⟨p, hp, rfl⟩
    have hnot : p.2 ∉ Ioo (-r) r := fun ht ↦ hx.2 (mem_iUnion.mpr ⟨i, p, ⟨hp.1, ht⟩, rfl⟩)
    rcases not_and_or.mp hnot with hle | hge
    · exact ⟨p, ⟨hp.1, Or.inl ⟨hp.2.1, le_of_not_gt hle⟩⟩, rfl⟩
    · exact ⟨p, ⟨hp.1, Or.inr ⟨le_of_not_gt hge, hp.2.2⟩⟩, rfl⟩
  by_cases h : ∃ i, x ∈ D.diskCollar r i
  · rcases h with ⟨i, hi⟩
    rw [D.collarMap_eq_of_mem hr0 f i hi]
    rcases hi with ⟨p, hp, rfl⟩
    have hps : p ∈ (D.disk i).source := D.source_contains i
      ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
    rw [(D.disk i).left_inv hps]
    have hmemS : D.disk i (p.1, f p.2) ∈ D.diskCollar s i :=
      ⟨(p.1, f p.2), ⟨hp.1, hf_mem p.2 hp.2⟩, rfl⟩
    refine ⟨D.disk_subset i (D.diskCollar_subset_thickening hs0 i hmemS), ?_⟩
    intro hrem
    rcases mem_iUnion.mp hrem with ⟨j, q, hq, hqe⟩
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (D.disk_disjoint hne)
        ⟨q, ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, hqe⟩
        (D.diskCollar_subset_thickening hs0 i hmemS)
    subst hji
    have hqr : q = (p.1, f p.2) := (D.disk j).injOn
      (D.source_contains j ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      (D.source_contains j ⟨hp.1, (hf_mem p.2 hp.2).elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩) hqe
    rw [hqr] at hq
    rcases hf_mem p.2 hp.2 with h1 | h2
    · linarith [hq.2.1, h1.2]
    · linarith [hq.2.2, h2.1]
  · simp only [collarMap, dite_eq_right h]
    refine ⟨hx.1, fun hrem ↦ ?_⟩
    rcases mem_iUnion.mp hrem with ⟨i, q, hq, hqe⟩
    exact h ⟨i, hcol i ⟨q, ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, hqe⟩⟩

private theorem collarMap_comp {r s : ℝ} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    {f g : ℝ → ℝ}
    (hf_mem : ∀ t ∈ Icc (-2 : ℝ) (-r) ∪ Icc r 2, f t ∈ Icc (-2 : ℝ) (-s) ∪ Icc s 2)
    (hgf : ∀ t ∈ Icc (-2 : ℝ) (-r) ∪ Icc r 2, g (f t) = t)
    {x : M} (hx : x ∈ side \ ⋃ i, D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Ioo (-r) r)) :
    D.collarMap s g (D.collarMap r f x) = x := by
  classical
  by_cases h : ∃ i, x ∈ D.diskCollar r i
  · rcases h with ⟨i, hi⟩
    rw [D.collarMap_eq_of_mem hr0 f i hi]
    rcases hi with ⟨p, hp, rfl⟩
    have hps : p ∈ (D.disk i).source := D.source_contains i
      ⟨hp.1, hp.2.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
    rw [(D.disk i).left_inv hps]
    have hmemS : D.disk i (p.1, f p.2) ∈ D.diskCollar s i :=
      ⟨(p.1, f p.2), ⟨hp.1, hf_mem p.2 hp.2⟩, rfl⟩
    rw [D.collarMap_eq_of_mem hs0 g i hmemS]
    have hps2 : (p.1, f p.2) ∈ (D.disk i).source := D.source_contains i
      ⟨hp.1, (hf_mem p.2 hp.2).elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩
    rw [(D.disk i).left_inv hps2, hgf p.2 hp.2]
  · simp only [collarMap, dite_eq_right h]
    have hnotS : ¬ ∃ i, x ∈ D.diskCollar s i := fun ⟨i, hi⟩ ↦ by
      rcases D.diskCollar_subset_thickening hs0 i hi with ⟨p, hp, rfl⟩
      have hnot : p.2 ∉ Ioo (-r) r := fun ht ↦ hx.2 (mem_iUnion.mpr ⟨i, p, ⟨hp.1, ht⟩, rfl⟩)
      rcases not_and_or.mp hnot with hle | hge
      · exact h ⟨i, p, ⟨hp.1, Or.inl ⟨hp.2.1, le_of_not_gt hle⟩⟩, rfl⟩
      · exact h ⟨i, p, ⟨hp.1, Or.inr ⟨le_of_not_gt hge, hp.2.2⟩⟩, rfl⟩
    simp only [dite_eq_right hnotS]

/-- Shrinking the transverse widths of all co-core disks produces a cut-open
side homeomorphic to the original cut-open side, fixed outside the `[-2, 2]`
thickenings. -/
noncomputable def shrinkCutSideHomeomorph [T2Space M] (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (D.shrink ε hε0 hε1).cutSide ≃ₜ D.cutSide := by
  have hcut := D.shrink_cutSide_eq ε hε0 hε1
  have hfwd_mem : ∀ x : (D.shrink ε hε0 hε1).cutSide,
      D.collarMap ε (collarPiece ε) x.val ∈ D.cutSide := fun x ↦
    D.collarMap_mem_cut hε0.le zero_le_one (by norm_num)
      (fun _ ht ↦ collarPiece_mem hε0 hε1 ht) (hcut ▸ x.property)
  have hbwd_mem : ∀ x : D.cutSide,
      D.collarMap 1 (collarPieceInv ε) x.val ∈ (D.shrink ε hε0 hε1).cutSide := fun x ↦
    hcut ▸ D.collarMap_mem_cut zero_le_one hε0.le (by linarith)
      (fun _ ht ↦ collarPieceInv_mem hε1 ht) x.property
  refine
    { toFun := fun x ↦ ⟨D.collarMap ε (collarPiece ε) x.val, hfwd_mem x⟩
      invFun := fun x ↦ ⟨D.collarMap 1 (collarPieceInv ε) x.val, hbwd_mem x⟩
      left_inv := fun x ↦ Subtype.ext (D.collarMap_comp hε0.le zero_le_one
        (fun _ ht ↦ collarPiece_mem hε0 hε1 ht) (fun _ ht ↦ collarPiece_left_inv hε0 hε1 ht)
        (hcut ▸ x.property))
      right_inv := fun x ↦ Subtype.ext (D.collarMap_comp zero_le_one hε0.le
        (fun _ ht ↦ collarPieceInv_mem hε1 ht) (fun _ ht ↦ collarPiece_right_inv hε0 hε1 ht)
        x.property)
      continuous_toFun := (D.continuous_collarMap_on_cut hε0.le zero_le_one
        (continuousOn_collarPiece hε0) (fun _ ht ↦ collarPiece_mem hε0 hε1 ht)
        (collarPiece_neg_two ε hε1) (collarPiece_two ε hε0 hε1)
        (C := (D.shrink ε hε0 hε1).cutSide) (fun _ hx ↦ hx.1)
        (fun i x hx hK ↦ ?_)).subtype_mk _
      continuous_invFun := (D.continuous_collarMap_on_cut zero_le_one hε0.le
        (continuousOn_collarPieceInv ε) (fun _ ht ↦ collarPieceInv_mem hε1 ht)
        (collarPieceInv_neg_two ε) (collarPieceInv_two ε)
        (C := D.cutSide) (fun _ hx ↦ hx.1)
        (fun i x hx hK ↦ ?_)).subtype_mk _ }
  · rcases hK with ⟨p, hp, rfl⟩
    rw [hcut] at hx
    have hnot : p.2 ∉ Ioo (-ε) ε := fun ht ↦ hx.2 (mem_iUnion.mpr ⟨i, p, ⟨hp.1, ht⟩, rfl⟩)
    rcases not_and_or.mp hnot with hle | hge
    · exact ⟨p, ⟨hp.1, Or.inl ⟨hp.2.1, le_of_not_gt hle⟩⟩, rfl⟩
    · exact ⟨p, ⟨hp.1, Or.inr ⟨le_of_not_gt hge, hp.2.2⟩⟩, rfl⟩
  · rcases hK with ⟨p, hp, rfl⟩
    have hnot : p.2 ∉ Ioo (-1 : ℝ) 1 := fun ht ↦ hx.2 (mem_iUnion.mpr ⟨i, p, ⟨hp.1, ht⟩, rfl⟩)
    rcases not_and_or.mp hnot with hle | hge
    · exact ⟨p, ⟨hp.1, Or.inl ⟨hp.2.1, le_of_not_gt hle⟩⟩, rfl⟩
    · exact ⟨p, ⟨hp.1, Or.inr ⟨le_of_not_gt hge, hp.2.2⟩⟩, rfl⟩

end

end RelativeHeegaardDiskSystem

variable (M)

/-- A relative Heegaard splitting in standard smooth compression-body form,
with the entire intrinsic boundary `F = ∂M` on the negative side
(X l.1445–1451, 3421–3425; Decision 16 = A).

The negative compression body is obtained from `F × [0, 1]` by attaching
`g - b` disjoint smooth one-handles to `F × {1}` inside the closed attachment
locus `handleFootRegion ⊆ F` (with corners rounded). The smooth product map
`product` covers both the full lower collar `F × [0, 1/2]` and the untouched
vertical product `handleFootRegionᶜ × [0, 1]` through both end faces, avoids
all negative co-core thickenings there, and agrees with `negativeComplete`. -/
structure RelativeHeegaardSplitting (b g : ℕ) where
  /-- The common boundary of the two sides in the intrinsic interior. -/
  surface : RelativeHeegaardSurface M g
  /-- The positive genus-`g` handlebody. -/
  positive : Set M
  /-- The negative compression body containing the entire original boundary. -/
  negative : Set M
  positive_closed : IsClosed positive
  negative_closed : IsClosed negative
  covers : positive ∪ negative = univ
  meets : positive ∩ negative = range surface.incl
  boundary_negative : (𝓡∂ 3).boundary M ⊆ negative
  positive_frontier : frontier positive = range surface.incl
  negative_frontier : frontier negative = range surface.incl
  /-- The complete system of `g` positive co-cores. -/
  positiveDisks : RelativeHeegaardDiskSystem surface positive g
  /-- The complete system of `g - b` negative co-cores. -/
  negativeDisks : RelativeHeegaardDiskSystem surface negative (g - b)
  /-- Complete positive compression gives a three-ball. -/
  positiveComplete : positiveDisks.cutSide ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Complete negative compression gives the original boundary times an interval. -/
  negativeComplete : negativeDisks.cutSide ≃ₜ (↥((𝓡∂ 3).boundary M) × I)
  negative_boundary : ∀ p : negativeDisks.cutSide,
    p.val ∈ (𝓡∂ 3).boundary M ↔ (negativeComplete p).2 = 0
  /-- The top face `F × {1}` of the cut-open negative compression body is where it
  meets the positive handlebody and the cut ends of the negative one-handles. -/
  negative_top : ∀ p : negativeDisks.cutSide,
    (negativeComplete p).2 = 1 ↔
      p.val ∈ positive ∪ ⋃ i, negativeDisks.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- Closed subset of the intrinsic boundary containing all negative one-handle
  attaching disks and corner-rounding annuli on `F × {1}`. -/
  handleFootRegion : Set ↥((𝓡∂ 3).boundary M)
  handleFootRegion_closed : IsClosed handleFootRegion
  untouched_nonempty : handleFootRegionᶜ.Nonempty
  /-- Smooth product coordinates for the untouched part of `F × [0, 1]`,
  extending smoothly past `t = 1` over `handleFootRegionᶜ` and over all of `F`
  for `t ∈ [0, 1/2]`. -/
  product : OpenPartialHomeomorph (↥((𝓡∂ 3).boundary M) × EuclideanHalfSpace 1) M
  product_bottom_source : ∀ (x : ↥((𝓡∂ 3).boundary M)) (t : ℝ),
    t ∈ Icc (0 : ℝ) (1 / 2) → (x, normalRay t) ∈ product.source
  product_untouched_source : ∀ x ∈ handleFootRegionᶜ, ∀ t : ℝ,
    t ∈ Icc (0 : ℝ) 1 → (x, normalRay t) ∈ product.source
  product_smooth :
    ContMDiffOn ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ product product.source
  product_symm_smooth :
    ContMDiffOn (𝓡∂ 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ product.symm product.target
  /-- At height zero the product map is the boundary inclusion `F ↪ M`. -/
  product_zero : ∀ x : ↥((𝓡∂ 3).boundary M), product (x, normalRay 0) = x.val
  /-- The lower collar `F × [0, 1/2]` lies entirely in the negative side. -/
  product_bottom_negative : ∀ (x : ↥((𝓡∂ 3).boundary M)) (t : ℝ),
    t ∈ Icc (0 : ℝ) (1 / 2) → product (x, normalRay t) ∈ negative
  /-- Over `handleFootRegionᶜ`, the negative side is `t ≤ 1`. -/
  product_untouched_negative : ∀ x ∈ handleFootRegionᶜ, ∀ t : EuclideanHalfSpace 1,
    (x, t) ∈ product.source → (product (x, t) ∈ negative ↔ t.val 0 ≤ 1)
  /-- Over `handleFootRegionᶜ`, the positive side is `1 ≤ t`. -/
  product_untouched_positive : ∀ x ∈ handleFootRegionᶜ, ∀ t : EuclideanHalfSpace 1,
    (x, t) ∈ product.source → (product (x, t) ∈ positive ↔ 1 ≤ t.val 0)
  /-- Both the lower collar `F × [0, 1/2]` and the untouched vertical product
  `handleFootRegionᶜ × [0, 1 + δ)` avoid all negative co-core thickenings. -/
  product_disjoint_negativeDisks : ∀ p ∈ product.source,
    (p.2.val 0 ≤ 1 / 2 ∨ p.1 ∈ handleFootRegionᶜ) →
      ∀ i, product p ∉ negativeDisks.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-2 : ℝ) 2)
  /-- On the untouched product and lower collar, the complete negative
  compression agrees pointwise with the smooth product coordinates. -/
  product_negativeComplete : ∀ (x : ↥((𝓡∂ 3).boundary M)) (t : I)
    (_h : (t : ℝ) ≤ 1 / 2 ∨ x ∈ handleFootRegionᶜ)
    (hmem : product (x, normalRay t) ∈ negativeDisks.cutSide),
    negativeComplete ⟨product (x, normalRay t), hmem⟩ = (x, t)

variable {M}

namespace RelativeHeegaardSplitting

/-- The positive handlebody misses the original boundary of the exterior
(X l.1445–1451). -/
theorem positive_disjoint_boundary {b g : ℕ} (S : RelativeHeegaardSplitting M b g) :
    Disjoint S.positive ((𝓡∂ 3).boundary M) :=
  disjoint_left.mpr fun x hx hb ↦
    ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mp hb
      (S.surface.range_interior (S.meets ▸ ⟨hx, S.boundary_negative hb⟩))

/-- The positive handlebody lies inside the intrinsic interior of `M`. -/
theorem positive_subset_interior {b g : ℕ} (S : RelativeHeegaardSplitting M b g) :
    S.positive ⊆ (𝓡∂ 3).interior M := fun x hx ↦
  by_contra fun hni ↦ disjoint_left.mp S.positive_disjoint_boundary hx
    (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hni)

/-- Over `handleFootRegionᶜ`, the splitting surface is the exact level `t = 1`. -/
theorem product_untouched_surface {b g : ℕ} (S : RelativeHeegaardSplitting M b g)
    {x : ↥((𝓡∂ 3).boundary M)} (hx : x ∈ S.handleFootRegionᶜ)
    {t : EuclideanHalfSpace 1} (ht : (x, t) ∈ S.product.source) :
    S.product (x, t) ∈ range S.surface.incl ↔ t.val 0 = 1 := by
  rw [← S.meets, mem_inter_iff, S.product_untouched_positive x hx t ht,
    S.product_untouched_negative x hx t ht]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every point of the lower collar `F × [0, 1/2]` or the untouched vertical
product `handleFootRegionᶜ × [0, 1]` lies in `negativeDisks.cutSide`. -/
theorem product_mem_cutSide {b g : ℕ} (S : RelativeHeegaardSplitting M b g)
    (x : ↥((𝓡∂ 3).boundary M)) (t : I)
    (h : (t : ℝ) ≤ 1 / 2 ∨ x ∈ S.handleFootRegionᶜ) :
    S.product (x, normalRay t) ∈ S.negativeDisks.cutSide := by
  have hnorm : (normalRay (t : ℝ)).val 0 = (t : ℝ) := by
    rw [normalRay_coe_apply, max_eq_left t.property.1]
  have hsrc : (x, normalRay t) ∈ S.product.source :=
    h.elim (fun ht ↦ S.product_bottom_source x t ⟨t.property.1, ht⟩)
      (fun hx ↦ S.product_untouched_source x hx t t.property)
  have hneg : S.product (x, normalRay t) ∈ S.negative :=
    h.elim (fun ht ↦ S.product_bottom_negative x t ⟨t.property.1, ht⟩)
      (fun hx ↦ (S.product_untouched_negative x hx _ hsrc).mpr (hnorm.trans_le t.property.2))
  refine ⟨hneg, ?_⟩
  intro hrem
  rcases mem_iUnion.mp hrem with ⟨i, q, hq, hqe⟩
  exact S.product_disjoint_negativeDisks (x, normalRay t) hsrc
    (h.imp (fun ht ↦ hnorm.trans_le ht) id) i
    ⟨q, ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩, hqe⟩

/-- Shrink the transverse width of every positive co-core disk by `ε ∈ (0, 1]`
while preserving the splitting surface, both sides, all negative data, and the
untouched smooth product. -/
noncomputable def shrinkPositiveDisks [T2Space M] {b g : ℕ}
    (S : RelativeHeegaardSplitting M b g) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    RelativeHeegaardSplitting M b g where
  surface := S.surface
  positive := S.positive
  negative := S.negative
  positive_closed := S.positive_closed
  negative_closed := S.negative_closed
  covers := S.covers
  meets := S.meets
  boundary_negative := S.boundary_negative
  positive_frontier := S.positive_frontier
  negative_frontier := S.negative_frontier
  positiveDisks := S.positiveDisks.shrink ε hε0 hε1
  negativeDisks := S.negativeDisks
  positiveComplete := (S.positiveDisks.shrinkCutSideHomeomorph ε hε0 hε1).trans S.positiveComplete
  negativeComplete := S.negativeComplete
  negative_boundary := S.negative_boundary
  negative_top := S.negative_top
  handleFootRegion := S.handleFootRegion
  handleFootRegion_closed := S.handleFootRegion_closed
  untouched_nonempty := S.untouched_nonempty
  product := S.product
  product_bottom_source := S.product_bottom_source
  product_untouched_source := S.product_untouched_source
  product_smooth := S.product_smooth
  product_symm_smooth := S.product_symm_smooth
  product_zero := S.product_zero
  product_bottom_negative := S.product_bottom_negative
  product_untouched_negative := S.product_untouched_negative
  product_untouched_positive := S.product_untouched_positive
  product_disjoint_negativeDisks := S.product_disjoint_negativeDisks
  product_negativeComplete := S.product_negativeComplete

/-- The positive side of any relative Heegaard splitting is nonempty, witnessed
by the center of the compressed three-ball. -/
@[expose]
noncomputable def positivePoint {b g : ℕ} (S : RelativeHeegaardSplitting M b g) :
    S.positive :=
  let p := S.positiveComplete.symm ⟨0, mem_closedBall_self zero_le_one⟩
  ⟨p.val, p.property.1⟩

/-- The positive inclusion, based at an actual point of the positive handlebody
(X l.1513–1518). -/
@[expose]
noncomputable def positiveInclusion {b g : ℕ} (S : RelativeHeegaardSplitting M b g)
    {v : M} (hv : v ∈ S.positive) :
    PathGroup S.positive ⟨v, hv⟩ →* PathGroup M v :=
  PathGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ ⟨v, hv⟩

end RelativeHeegaardSplitting

end ExoticS4.KnotBar
