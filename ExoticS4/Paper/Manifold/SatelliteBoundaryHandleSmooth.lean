import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCut
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-! # Smooth interior coordinates of the actual satellite boundary handle

X l.1445–1451. The native band coordinates give a smooth parametrization
in the actual bar atlas, with injective differential, on an open neighborhood
of the interiors of both feet and of the co-core. The normal parameter
extends beyond both retained feet. This does not round the four corners
of either foot or identify the cut complement with the smooth exterior.
-/

open Set Topology TopologicalSpace Manifold TauCeti
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- Open band coordinates `(arc, height, normal)` extending across both feet
at normal parameters `±1/8` (X l.1445–1451). -/
def interiorDomain : Opens (ℝ × ℝ × ℝ) :=
  ⟨{q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1 ∧
    q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)}, by
    exact (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))⟩

private theorem arc_in_pants {u y : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    1 / 4 ≤ ‖arc u y‖ ∧ 1 / 4 ≤ ‖arc u y - 1‖ ∧ ‖arc u y‖ < 2 := by
  have hl : 0 ≤ lip y := Real.sqrt_nonneg _
  have hs : lip y ^ 2 = 1 / 16 - y ^ 2 := Real.sq_sqrt (by
    nlinarith [mul_pos (show 0 < y + 1 / 4 by linarith [hy.1])
      (show 0 < 1 / 4 - y by linarith [hy.2])])
  have hb : lip y ≤ 1 / 4 :=
    (Real.sqrt_le_sqrt (sub_le_self (1 / 16) (sq_nonneg y))).trans (by norm_num)
  have hg : 0 < 1 - 2 * lip y := by linarith
  have hr₀ : lip y ≤ (arc u y).re := by
    change lip y ≤ lip y + u * (1 - 2 * lip y)
    nlinarith [hu.1]
  have hr₁ : (arc u y).re ≤ 1 - lip y := by
    change lip y + u * (1 - 2 * lip y) ≤ 1 - lip y
    nlinarith [hu.2]
  have hn₀ : ‖arc u y‖ ^ 2 = (arc u y).re ^ 2 + y ^ 2 := by
    simpa [arc] using (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (arc u y))).trans
      (add_comm _ _)
  have hn₁ : ‖arc u y - 1‖ ^ 2 = ((arc u y).re - 1) ^ 2 + y ^ 2 := by
    simpa [arc] using
      (sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_re (arc u y - 1))).trans (add_comm _ _)
  have h₀ := pow_le_pow_left₀ hl hr₀ 2
  have h₁ := pow_le_pow_left₀ hl (show lip y ≤ 1 - (arc u y).re by linarith) 2
  have h₂ := pow_le_pow_left₀ (hl.trans hr₀)
    (show (arc u y).re ≤ (1 : ℝ) by linarith) 2
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (arc u y)]
  · nlinarith [norm_nonneg (arc u y - 1)]
  · nlinarith [sq_nonneg (lip y)]

private def interiorPants (q : interiorDomain) : Pants × I :=
  (⟨arc q.val.1 q.val.2.2,
    (arc_in_pants q.property.1 q.property.2.2).1,
    (arc_in_pants q.property.1 q.property.2.2).2.1,
    (arc_in_pants q.property.1 q.property.2.2).2.2.le⟩,
    ⟨q.val.2.1, q.property.2.1.1.le, q.property.2.1.2.le⟩)

private theorem interiorPants_regular (q : interiorDomain) :
    interiorPants q ∈ RegularPants.nativeOpen :=
  (RegularPants.mem_nativeOpen_iff _).mpr
    ⟨(arc_in_pants q.property.1 q.property.2.2).2.2, Or.inr q.property.2.1⟩

private def interiorInBank (q : interiorDomain) : RegularPants.Bank :=
  RegularPants.nativeHomeomorph.symm ⟨interiorPants q, interiorPants_regular q⟩

private abbrev threeModel := 𝓘(ℝ, ℝ × ℝ × ℝ)

private def ambientBand (q : ℝ × ℝ × ℝ) : ℂ × ℝ := (arc q.1 q.2.2, q.2.1)

private theorem ambientBand_smooth :
    ContDiffOn ℝ ∞ ambientBand {q | q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)} := by
  apply (chart_smooth.1.comp (contDiff_fst.prodMk
    (contDiff_snd.comp contDiff_snd)).contDiffOn ?_).prodMk
    (contDiff_fst.comp contDiff_snd).contDiffOn
  intro q hq
  change 0 < 1 / 16 - q.2.2 ^ 2
  nlinarith [mul_pos (show 0 < q.2.2 + 1 / 4 by linarith [hq.1])
    (show 0 < 1 / 4 - q.2.2 by linarith [hq.2])]

private theorem interiorInBank_smooth :
    ContMDiff threeModel (𝓡∂ 3) ∞ interiorInBank := by
  intro q
  apply (RegularPants.contMDiffWithinAt_position_comp_iff (s := univ)).mp
  change ContMDiffWithinAt threeModel RegularPants.ambientModel ∞
    (ambientBand ∘ Subtype.val) univ q
  have hd := ((ambientBand_smooth.contMDiffOn _ q.property.2.2).contMDiffAt
    ((isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      q.property.2.2)).comp q contMDiff_subtypeVal.contMDiffAt
  exact ((contMDiffAt_prod_module_iff _).mp hd).1.prodMk
    ((contMDiffAt_prod_module_iff _).mp hd).2 |>.contMDiffWithinAt

/-- The actual smooth bar parametrization on the open band, extending in the
normal direction beyond each retained foot (X l.1445–1451). -/
def interiorParam (p : ℕ) (hp : Odd p) (q : interiorDomain) : Bar p hp :=
  RegularPants.toBar p hp (interiorInBank q)

/-- Native band coordinates are smooth into the actual bar, rather than
only into Euclidean pants coordinates (X l.1445–1451). -/
theorem interiorParam_smooth (p : ℕ) (hp : Odd p) :
    ContMDiff threeModel (𝓡∂ 3) ∞ (interiorParam p hp) :=
  (show ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (RegularPants.toBar p hp) from
    fun x ↦ (BarAtlas.pants_local p hp x).contMDiffAt).comp interiorInBank_smooth

private def ambientInverse (q : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  ((coordinates q.1).1, q.2, (coordinates q.1).2)

private theorem ambientInverse_smooth : ContDiffOn ℝ ∞ ambientInverse
    {q | 0 < 1 / 16 - q.1.im ^ 2} := by
  have hc : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ ↦ coordinates q.1)
      {q | 0 < 1 / 16 - q.1.im ^ 2} :=
    chart_smooth.2.comp contDiff_fst.contDiffOn (fun _ h ↦ h)
  exact (contDiff_fst.comp_contDiffOn hc).prodMk
    (contDiffOn_snd.prodMk (contDiff_snd.comp_contDiffOn hc))

private theorem interiorInBank_immersive (q : interiorDomain) :
    Function.Injective (mfderiv threeModel (𝓡∂ 3) interiorInBank q) := by
  let inv : RegularPants.Bank → ℝ × ℝ × ℝ := ambientInverse ∘ RegularPants.position
  have hpos : 0 < 1 / 16 -
      (RegularPants.position (interiorInBank q)).1.im ^ 2 := by
    change 0 < 1 / 16 - q.val.2.2 ^ 2
    nlinarith [mul_pos (show 0 < q.val.2.2 + 1 / 4 by linarith [q.property.2.2.1])
      (show 0 < 1 / 4 - q.val.2.2 by linarith [q.property.2.2.2])]
  have hinv : ContMDiffAt (𝓡∂ 3) threeModel ∞ inv (interiorInBank q) := by
    have hopen : IsOpen {x : ℂ × ℝ | 0 < 1 / 16 - x.1.im ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    exact ((ambientInverse_smooth.contMDiffOn _ hpos).contMDiffAt
      (hopen.mem_nhds hpos)).comp _
        (RegularPants.position_smooth.fst.prodMk_space
          RegularPants.position_smooth.snd).contMDiffAt
  have he : inv ∘ interiorInBank = (Subtype.val : interiorDomain → ℝ × ℝ × ℝ) := by
    funext x
    change ((coordinates (arc x.val.1 x.val.2.2)).1, x.val.2.1,
      (coordinates (arc x.val.1 x.val.2.2)).2) = x.val
    rw [coordinates_arc]
  apply injective_mfderiv_of_injective_mfderiv_comp
    (g := inv) (hinv.mdifferentiableAt (by simp))
    (interiorInBank_smooth.mdifferentiableAt (by simp))
  rw [he]
  exact (bijective_mfderiv_subtype_val q).injective

/-- The actual band parametrization has full rank in the bar atlas, on an
open neighborhood of each foot interior (X l.1445–1451). -/
theorem interiorParam_immersive (p : ℕ) (hp : Odd p) (q : interiorDomain) :
    Function.Injective (mfderiv threeModel (𝓡∂ 3) (interiorParam p hp) q) :=
  injective_mfderiv_comp
    ((BarAtlas.pants_local p hp _).mfderivToContinuousLinearEquiv (by simp)).injective
    (interiorInBank_immersive q)

/-- In equal dimensions the full-rank interior band coordinates are local
smooth diffeomorphisms in the original bar (X l.1445–1451). -/
theorem interiorParam_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph threeModel (𝓡∂ 3) ∞ (interiorParam p hp) := by
  intro q
  exact isLocalDiffeomorphAt_of_injective_mfderiv
    (interiorParam_smooth p hp).contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp) (interiorParam_immersive p hp q)
    (by simp [finrank_euclideanSpace])

/-- Exact agreement with the original block inclusion wherever its arc and
height coordinates are interior (X l.1445–1451). -/
theorem interiorParam_eq_thickening (p : ℕ) (hp : Odd p) (u t : I) (y : Normal)
    (hu : u.val ∈ Ioo (0 : ℝ) 1) (ht : t.val ∈ Ioo (0 : ℝ) 1) :
    interiorParam p hp ⟨(u.val, t.val, y.val), hu, ht, by
      constructor <;> linarith [y.property.1, y.property.2]⟩ =
      thickening p hp (u, t, y) := rfl

/-- The native open band embeds as an open subset of the actual smooth bar,
with its original pointwise inclusion (X l.1445–1451). -/
theorem interiorParam_openEmbedding (p : ℕ) (hp : Odd p) :
    IsOpenEmbedding (interiorParam p hp) := by
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(interiorParam_smooth p hp).continuous, ?_, (interiorParam_local p hp).isOpenMap⟩
  intro a b h
  have he : interiorPants a = interiorPants b := (fromPants_closed p hp).injective h
  have hc := congrArg (fun q : Pants × I ↦ coordinates (q.1 : ℂ)) he
  change coordinates (arc a.val.1 a.val.2.2) = coordinates (arc b.val.1 b.val.2.2) at hc
  rw [coordinates_arc, coordinates_arc] at hc
  have ht := congrArg (fun q : Pants × I ↦ q.2.val) he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z : ℝ × ℝ ↦ z.1) hc
  · apply Prod.ext
    · exact ht
    · simpa using congrArg Prod.snd hc

/-- The common open square in the interiors of the two feet and of the
new co-core (X l.1445–1451). -/
def footInteriorDomain : Opens (ℝ × ℝ) :=
  ⟨Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, isOpen_Ioo.prod isOpen_Ioo⟩

private def normalSlice (y : ℝ) (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4))
    (q : footInteriorDomain) : interiorDomain :=
  ⟨(q.val.1, q.val.2, y), q.property.1, q.property.2, hy⟩

private theorem normalSlice_smooth (y : ℝ) (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) threeModel ∞ (normalSlice y hy) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff interiorDomain _).mp
  exact (show ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (q.1, q.2, y)) from by
    fun_prop).contMDiff.comp contMDiff_subtypeVal

private theorem normalSlice_embedding (y : ℝ) (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    IsEmbedding (normalSlice y hy) := by
  have he : IsEmbedding (fun q : ℝ × ℝ ↦ (q.1, q.2, y)) :=
    Function.LeftInverse.isEmbedding (f := fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1))
      (g := fun q : ℝ × ℝ ↦ (q.1, q.2, y)) (fun _ ↦ rfl) (by fun_prop) (by fun_prop)
  exact IsEmbedding.subtypeVal.of_comp_iff.mp (he.comp IsEmbedding.subtypeVal)

private theorem normalSlice_immersive (y : ℝ)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) (q : footInteriorDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) threeModel (normalSlice y hy) q) := by
  let f : ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦ (z.1, z.2, y)
  let proj : ℝ × ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2.1)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hp : ContDiff ℝ ∞ proj := by dsimp [proj]; fun_prop
  have hfi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) threeModel f q.val) :=
    mfderiv_injective_of_leftInverse (hp.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)) (fun _ ↦ rfl)
  have hv : ContMDiff threeModel threeModel ∞
      (Subtype.val : interiorDomain → ℝ × ℝ × ℝ) := contMDiff_subtypeVal
  apply injective_mfderiv_of_injective_mfderiv_comp
    (g := (Subtype.val : interiorDomain → ℝ × ℝ × ℝ))
    (hv.mdifferentiableAt (by simp))
    ((normalSlice_smooth y hy).mdifferentiableAt (by simp))
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) threeModel
    (f ∘ (Subtype.val : footInteriorDomain → ℝ × ℝ)) q)
  exact injective_mfderiv_comp hfi (bijective_mfderiv_subtype_val q).injective

/-- A smooth normal slice of the actual band in the original bar. This
includes both retained foot interiors and the new co-core interior
(X l.1445–1451). -/
def interiorSlice (p : ℕ) (hp : Odd p) (y : ℝ)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) : footInteriorDomain → Bar p hp :=
  interiorParam p hp ∘ normalSlice y hy

/-- Every interior normal slice is smooth into the original bar atlas
(X l.1445–1451). -/
theorem interiorSlice_smooth (p : ℕ) (hp : Odd p) (y : ℝ)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (interiorSlice p hp y hy) :=
  (interiorParam_smooth p hp).comp (normalSlice_smooth y hy)

/-- Every interior normal slice is embedded in the original bar
(X l.1445–1451). -/
theorem interiorSlice_embedding (p : ℕ) (hp : Odd p) (y : ℝ)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    IsEmbedding (interiorSlice p hp y hy) :=
  (interiorParam_openEmbedding p hp).isEmbedding.comp (normalSlice_embedding y hy)

/-- The interior normal slices have rank two in the original bar atlas,
including at the normal parameters of the retained feet (X l.1445–1451). -/
theorem interiorSlice_immersive (p : ℕ) (hp : Odd p) (y : ℝ)
    (hy : y ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) (q : footInteriorDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (interiorSlice p hp y hy) q) :=
  injective_mfderiv_comp (interiorParam_immersive p hp _) (normalSlice_immersive y hy q)

/-- At the two retained normal endpoints these smooth slices agree
pointwise with the original feet (X l.1445–1451). -/
theorem interiorSlice_eq_foot (p : ℕ) (hp : Odd p) (i : Fin 2) (q : footInteriorDomain) :
    interiorSlice p hp (footLevel i).val (by
      have h := (footLevel i).property
      constructor <;> linarith [h.1, h.2]) q =
      foot p hp i
        (⟨q.val.1, q.property.1.1.le, q.property.1.2.le⟩,
          ⟨q.val.2, q.property.2.1.le, q.property.2.2.le⟩) := rfl

/-- At zero normal parameter the same smooth slice agrees pointwise with
the actual new co-core (X l.1445–1451). -/
theorem interiorSlice_eq_coCore (p : ℕ) (hp : Odd p) (q : footInteriorDomain) :
    interiorSlice p hp 0 (by constructor <;> norm_num) q =
      coCore p hp
        (⟨q.val.1, q.property.1.1.le, q.property.1.2.le⟩,
          ⟨q.val.2, q.property.2.1.le, q.property.2.2.le⟩) := rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
