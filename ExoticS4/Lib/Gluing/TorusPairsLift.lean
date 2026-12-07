/- The product and placement of the disk-relative lift (X l.8164–8169). -/
module

public import ExoticS4.Lib.Gluing.TorusPairDisk
import ExoticS4.Lib.Movie.CutLiftTransport

/-!
# Supported lifts of parallel torus pairs

Translate the joining arc for each pair and paste on the disjoint closed
rectangles. The normal projection gives the torus product. Extension by
the vacuum in the ambient manifold preserves the marking at all times.
-/

public noncomputable section

namespace ExoticS4

open Set Filter
open scoped Topology unitInterval

namespace TorusPairsLift

open Classical in
private def pasteValue {W Y J : Type} (A : J → Set W) (f : J → W → Y) (b : Y) (x : W) : Y :=
  if h : ∃ i, x ∈ A i then f h.choose x else b

private theorem pasteValue_off {W Y J : Type} {A : J → Set W} {f : J → W → Y}
    {b : Y} {x : W} (hx : x ∉ ⋃ i, A i) : pasteValue A f b x = b := by
  simp [pasteValue, show ¬ ∃ i, x ∈ A i from mt mem_iUnion.mpr hx]

private theorem pasteValue_on {W Y J : Type} {A : J → Set W} {f : J → W → Y}
    {b : Y} {x : W} {i : J} (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hx : x ∈ A i) : pasteValue A f b x = f i x := by
  have h : ∃ j, x ∈ A j := ⟨i, hx⟩
  have hi : h.choose = i := by
    by_contra hn
    exact (disjoint_left.mp (hA hn)) h.choose_spec hx
  simp [pasteValue, h, hi]

private def paste {W Y J : Type} [TopologicalSpace W] [TopologicalSpace Y] [Finite J]
    (A : J → Set W) (hclosed : ∀ i, IsClosed (A i))
    (hpair : Pairwise fun i j => Disjoint (A i) (A j))
    (f : J → C(W, Y)) (b : Y) (hoff : ∀ i x, x ∉ A i → f i x = b) : C(W, Y) :=
  ⟨pasteValue A (fun i => f i) b, continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hclosed' : IsClosed (⋃ j : {j // j ≠ i}, A j.val) :=
        isClosed_iUnion_of_finite fun j => hclosed j.val
      have hx' : x ∉ ⋃ j : {j // j ≠ i}, A j.val := by
        rintro h
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact (disjoint_left.mp (hpair j.property)) hj hi
      apply (f i).continuous.continuousAt.congr
      filter_upwards [hclosed'.isOpen_compl.mem_nhds hx'] with y hy
      by_cases h : y ∈ A i
      · exact (pasteValue_on (f := fun i => f i) (b := b) hpair h).symm
      · have h' : y ∉ ⋃ j, A j := by
          rintro hm
          obtain ⟨j, hj⟩ := mem_iUnion.mp hm
          by_cases he : j = i
          · exact h (he ▸ hj)
          · exact hy (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
        exact (hoff i y h).trans (pasteValue_off h').symm
    · apply (continuousAt_const (y := b)).congr
      filter_upwards [(isClosed_iUnion_of_finite hclosed).isOpen_compl.mem_nhds hx] with y hy
      exact (pasteValue_off hy).symm⟩

private def shift {j : ℕ} (i : Fin j) : C(E2, E2) :=
  ⟨fun z => z - !₂[2 * (i.val : ℝ), 0], continuous_id.sub continuous_const⟩

private theorem shift_zero {j : ℕ} (i : Fin j) (z : E2) :
    shift i z 0 = z 0 - 2 * (i.val : ℝ) := rfl

private theorem shift_one {j : ℕ} (i : Fin j) (z : E2) : shift i z 1 = z 1 := by
  change z 1 - 0 = z 1
  exact sub_zero _

private theorem germ_shift {j : ℕ} (i : Fin j) (z : E2) :
    torusGerm (shift i z) = torusGerm z := by
  ext k
  fin_cases k
  · change Real.sin (shift i z 0 * Real.pi) = Real.sin (z 0 * Real.pi)
    rw [← Real.sin_add_nat_mul_two_pi (shift i z 0 * Real.pi) i.val, shift_zero]
    congr 1
    ring
  · exact shift_one i z

private def box : Set E2 := {z | |z 0 - 3 / 2| ≤ 3 / 4 ∧ |z 1| ≤ 1 / 4}

private def openBox : Set E2 := {z | |z 0 - 3 / 2| < 3 / 4 ∧ |z 1| < 1 / 4}

private theorem isCompact_box : IsCompact box := by
  let coords : E2 ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 _
  have hb : box = coords ⁻¹' (Set.pi univ fun i : Fin 2 =>
      if i = 0 then Icc (3 / 4 : ℝ) (9 / 4) else Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    ext z
    simp only [box, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, true_implies]
    rw [Fin.forall_fin_two]
    norm_num [coords, PiLp.homeomorph, WithLp.equiv, abs_le]
    intro _ _ _
    constructor <;> intro h <;> linarith
  rw [hb, ← Homeomorph.image_symm]
  exact (isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc).image
    coords.symm.continuous

private theorem isOpen_openBox : IsOpen openBox :=
  (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.sub continuous_const).abs
    continuous_const).inter (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous.abs
      continuous_const)

private theorem openBox_subset_box : openBox ⊆ box := fun _ hz => ⟨hz.1.le, hz.2.le⟩

private theorem tube_subset_openBox : TorusPairDisk.tube ⊆ openBox := by
  intro z hz
  obtain ⟨hx | hx, hy⟩ := TorusPairDisk.mem_tube_iff.mp hz
  · exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, hy⟩
  · exact ⟨abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩, hy⟩

private def boxAt {j : ℕ} (i : Fin j) : Set E2 := shift i ⁻¹' box

private def openBoxAt {j : ℕ} (i : Fin j) : Set E2 := shift i ⁻¹' openBox

private theorem isCompact_boxAt {j : ℕ} (i : Fin j) : IsCompact (boxAt i) := by
  change IsCompact ((Homeomorph.subRight (!₂[2 * (i.val : ℝ), 0] : E2)) ⁻¹' box)
  rw [← Homeomorph.image_symm]
  exact isCompact_box.image (Homeomorph.subRight _).symm.continuous

private theorem boxes_disjoint {j : ℕ} :
    Pairwise fun i k : Fin j => Disjoint (boxAt i) (boxAt k) := by
  have less {i k : Fin j} (hik : i < k) : Disjoint (boxAt i) (boxAt k) := by
    apply disjoint_left.mpr
    intro z hi hk
    have h₁ := abs_le.mp (show |shift i z 0 - 3 / 2| ≤ 3 / 4 from hi.1)
    have h₂ := abs_le.mp (show |shift k z 0 - 3 / 2| ≤ 3 / 4 from hk.1)
    rw [shift_zero] at h₁ h₂
    have hgap : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show i.val + 1 ≤ k.val from hik)
    linarith [h₁.2, h₂.1]
  intro i k hik
  exact (lt_or_gt_of_ne hik).elim less (fun hk => (less hk).symm)

private theorem carrier_eq_union {j : ℕ} :
    torusPoints j = ⋃ i : Fin j, shift i ⁻¹' TorusPairDisk.surface.carrier := by
  ext z
  constructor
  · rintro ⟨hy, m, hm₁, hm₂, hx⟩
    have hi : (m - 1) / 2 < j := by omega
    let i : Fin j := ⟨(m - 1) / 2, hi⟩
    let n := m - 2 * i.val
    have hn₁ : 1 ≤ n := by dsimp [n, i]; omega
    have hn₂ : n ≤ 2 * 1 := by dsimp [n, i]; omega
    have he : m = n + 2 * i.val := by dsimp [n, i]; omega
    refine mem_iUnion.mpr ⟨i, shift_one i z ▸ hy, n, hn₁, hn₂, ?_⟩
    change shift i z 0 = (n : ℝ)
    rw [shift_zero, hx]
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast he)
  · intro hz
    obtain ⟨i, hy, n, hn₁, hn₂, hx⟩ := mem_iUnion.mp hz
    refine ⟨(shift_one i z).symm ▸ hy, n + 2 * i.val, by omega, by omega, ?_⟩
    have hz' : shift i z 0 = (n : ℝ) := hx
    rw [shift_zero] at hz'
    exact_mod_cast sub_eq_iff_eq_add.mp hz'

private def planeSurface (j : ℕ) : SurfaceData E2 := ⟨torusPoints j, torusGerm⟩

private def tubeAt (T : ThomModel) {j : ℕ} (i : Fin j) : Set E2 :=
  shift i ⁻¹' (TorusPairDisk.lift T).tube

private theorem tubeAt_inside (T : ThomModel) {j : ℕ} (i : Fin j) :
    tubeAt T i ⊆ openBoxAt i := fun _ h =>
  tube_subset_openBox (TorusPairDisk.lift_tube T ▸ h)

private theorem tubeAt_subset_box (T : ThomModel) {j : ℕ} (i : Fin j) :
    tubeAt T i ⊆ boxAt i := fun _ h => openBox_subset_box (tubeAt_inside T i h)

private def collapseAt (T : ThomModel) {j : ℕ} (i : Fin j) : C(E2, OnePoint E2) :=
  (TorusPairDisk.lift T).collapse.comp (shift i)

private def planeCollapse (T : ThomModel) (j : ℕ) : C(E2, OnePoint E2) :=
  paste (fun i : Fin j => boxAt i) (fun i => (isCompact_boxAt i).isClosed) boxes_disjoint
    (collapseAt T) OnePoint.infty (fun i z hz =>
      (TorusPairDisk.lift T).outside (shift i z) fun h => hz (tubeAt_subset_box T i h))

private theorem planeCollapse_on (T : ThomModel) {j : ℕ} {i : Fin j} {z : E2}
    (hz : z ∈ boxAt i) : planeCollapse T j z = (TorusPairDisk.lift T).collapse (shift i z) := by
  change pasteValue boxAt (fun i => collapseAt T i) OnePoint.infty z = collapseAt T i z
  exact pasteValue_on (f := fun i => collapseAt T i) (b := OnePoint.infty) boxes_disjoint hz

private theorem planeCollapse_off (T : ThomModel) {j : ℕ} {z : E2}
    (hz : z ∉ ⋃ i : Fin j, boxAt i) : planeCollapse T j z = OnePoint.infty := by
  change pasteValue boxAt (fun i : Fin j => collapseAt T i) OnePoint.infty z = OnePoint.infty
  exact pasteValue_off hz

private theorem planeCollapse_zero_fiber (T : ThomModel) (j : ℕ) :
    (planeCollapse T j) ⁻¹' {↑(0 : E2)} = torusPoints j := by
  let L := TorusPairDisk.lift T
  ext z
  change planeCollapse T j z = ↑(0 : E2) ↔ z ∈ torusPoints j
  rw [carrier_eq_union]
  constructor
  · intro hz
    by_cases hb : z ∈ ⋃ i : Fin j, boxAt i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      have he : shift i z ∈ L.collapse ⁻¹' {↑(0 : E2)} := (planeCollapse_on T hi).symm.trans hz
      have hc : shift i z ∈ TorusPairDisk.surface.carrier := L.zero_fiber ▸ he
      exact mem_iUnion.mpr ⟨i, hc⟩
    · exact (OnePoint.infty_ne_coe _ ((planeCollapse_off T hb).symm.trans hz)).elim
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have hc : shift i z ∈ TorusPairDisk.surface.carrier := hi
    have he : shift i z ∈ L.collapse ⁻¹' {↑(0 : E2)} := L.zero_fiber.symm ▸ hc
    exact (planeCollapse_on T (tubeAt_subset_box T i (L.carrier_subset hc))).trans he

private def timedBoxAt {j : ℕ} (i : Fin j) : Set (unitInterval × E2) := Prod.snd ⁻¹' boxAt i

private theorem timedBoxes_disjoint {j : ℕ} :
    Pairwise fun i k : Fin j => Disjoint (timedBoxAt i) (timedBoxAt k) :=
  fun _ _ h => (boxes_disjoint h).preimage Prod.snd

private def pathAt (T : ThomModel) {j : ℕ} (i : Fin j) : C(unitInterval × E2, T.K) :=
  (TorusPairDisk.lift T).path.toContinuousMap.comp
    ⟨fun z => (z.1, shift i z.2), continuous_fst.prodMk ((shift i).continuous.comp continuous_snd)⟩

private def planePathMap (T : ThomModel) (j : ℕ) : C(unitInterval × E2, T.K) :=
  paste (fun i : Fin j => timedBoxAt i)
    (fun i => (isCompact_boxAt i).isClosed.preimage continuous_snd)
    timedBoxes_disjoint (pathAt T) T.zero (fun i z hz =>
      TorusPairDisk.lift_path_off T z.1 (shift i z.2) fun h => hz (openBox_subset_box h))

private theorem planePathMap_on (T : ThomModel) {j : ℕ} {i : Fin j} {z : unitInterval × E2}
    (hz : z.2 ∈ boxAt i) : planePathMap T j z = (TorusPairDisk.lift T).path (z.1, shift i z.2) := by
  change pasteValue timedBoxAt (fun i => pathAt T i) T.zero z = pathAt T i z
  exact pasteValue_on (f := fun i => pathAt T i) (b := T.zero) timedBoxes_disjoint
    (show z ∈ timedBoxAt i from hz)

private theorem planePathMap_off (T : ThomModel) {j : ℕ} {z : unitInterval × E2}
    (hz : z.2 ∉ ⋃ i : Fin j, boxAt i) : planePathMap T j z = T.zero := by
  change pasteValue timedBoxAt (fun i : Fin j => pathAt T i) T.zero z = T.zero
  apply pasteValue_off
  intro hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact hz (mem_iUnion.mpr ⟨i, hi⟩)

private def planePath (T : ThomModel) (j : ℕ) :
    (ContinuousMap.const E2 T.zero).Homotopy (T.sphere.comp (planeCollapse T j)) where
  toContinuousMap := planePathMap T j
  map_zero_left z := by
    change planePathMap T j (0, z) = T.zero
    by_cases hz : z ∈ ⋃ i : Fin j, boxAt i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact (planePathMap_on T (z := (0, z)) hi).trans
        ((TorusPairDisk.lift T).path.map_zero_left (shift i z))
    · exact planePathMap_off T (z := (0, z)) hz
  map_one_left z := by
    change planePathMap T j (1, z) = T.sphere (planeCollapse T j z)
    by_cases hz : z ∈ ⋃ i : Fin j, boxAt i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact (planePathMap_on T (z := (1, z)) hi).trans
        (((TorusPairDisk.lift T).path.map_one_left (shift i z)).trans
          (congrArg T.sphere (planeCollapse_on T hi).symm))
    · exact (planePathMap_off T (z := (1, z)) hz).trans
        (T.sphere_infty.symm.trans (congrArg T.sphere (planeCollapse_off T hz).symm))

private def planeLift (T : ThomModel) (j : ℕ) : FramedLift T (planeSurface j) where
  collapse := planeCollapse T j
  tube := ⋃ i : Fin j, tubeAt T i
  isOpen_tube := isOpen_iUnion fun i =>
    (TorusPairDisk.lift T).isOpen_tube.preimage (shift i).continuous
  carrier_subset := by
    intro z hz
    change z ∈ torusPoints j at hz
    rw [carrier_eq_union] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i, (TorusPairDisk.lift T).carrier_subset hi⟩
  normal z hz := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨r, hr, he⟩ := (TorusPairDisk.lift T).normal (shift i z) hi
    change (TorusPairDisk.lift T).collapse (shift i z) = ↑(r • torusGerm (shift i z)) at he
    rw [germ_shift] at he
    exact ⟨r, hr, (planeCollapse_on T (tubeAt_subset_box T i hi)).trans he⟩
  zero_fiber := planeCollapse_zero_fiber T j
  outside z hz := by
    by_cases hb : z ∈ ⋃ i : Fin j, boxAt i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact (planeCollapse_on T hi).trans
        ((TorusPairDisk.lift T).outside (shift i z) fun h => hz (mem_iUnion.mpr ⟨i, h⟩))
    · exact planeCollapse_off T hb
  path := planePath T j

private theorem planeLift_tube_inside (T : ThomModel) (j : ℕ) :
    (planeLift T j).tube ⊆ ⋃ i : Fin j, openBoxAt i := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i, tubeAt_inside T i hi⟩

private theorem planeLift_path_off (T : ThomModel) (j : ℕ) (t : unitInterval) (z : E2)
    (hz : z ∉ ⋃ i : Fin j, openBoxAt i) : (planeLift T j).path (t, z) = T.zero := by
  change planePathMap T j (t, z) = T.zero
  by_cases hb : z ∈ ⋃ i : Fin j, boxAt i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    exact (planePathMap_on T (z := (t, z)) hi).trans
      (TorusPairDisk.lift_path_off T t (shift i z) (fun h => hz (mem_iUnion.mpr ⟨i, h⟩)))
  · exact planePathMap_off T (z := (t, z)) hb

private def placed {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ) : Set X :=
  cap.ι '' (univ ×ˢ ⋃ i : Fin j, boxAt i)

private theorem placed_subset_range {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ) :
    placed cap j ⊆ range cap.ι := image_subset_range _ _

private theorem isClosed_placed {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ) :
    IsClosed (placed cap j) :=
  ((isCompact_univ.prod (isCompact_iUnion isCompact_boxAt)).image cap.smooth.continuous).isClosed

private def placedCoord {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ) : C(placed cap j, E2) :=
  let inv := cap.isOpenEmbedding.isEmbedding.toHomeomorph.symm
  ⟨fun x => (inv ⟨x.val, placed_subset_range cap j x.property⟩).2,
    (inv.continuous.comp (continuous_subtypeVal.subtype_mk _)).snd⟩

private theorem placedCoord_apply {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ)
    (p : (Circle × Circle) × E2) (hp : cap.ι p ∈ placed cap j) :
    placedCoord cap j ⟨cap.ι p, hp⟩ = p.2 := by
  simp [placedCoord]

private theorem carrier_subset_placed {X : ClosedSmooth4}
    (cap : TorusCap X) (T : ThomModel) (j : ℕ) :
    (torusSurface cap.ι j).carrier ⊆ placed cap j := by
  rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (carrier_eq_union ▸ hp)
  refine ⟨p, ⟨mem_univ _, mem_iUnion.mpr ⟨i, ?_⟩⟩, rfl⟩
  exact openBox_subset_box (tube_subset_openBox
    (TorusPairDisk.lift_tube T ▸ (TorusPairDisk.lift T).carrier_subset hi))

private theorem placedCoord_surface {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ) :
    (planeSurface j).pullback (placedCoord cap j) =
      (torusSurface cap.ι j).pullback (Subtype.val : placed cap j → X) := by
  have read (x : placed cap j) : ∃ p : (Circle × Circle) × E2, x.val = cap.ι p ∧
      placedCoord cap j x = p.2 := by
    obtain ⟨p, hp⟩ := placed_subset_range cap j x.property
    refine ⟨p, hp.symm, ?_⟩
    have hx : x = ⟨cap.ι p, hp.symm ▸ x.property⟩ := Subtype.ext hp.symm
    rw [hx, placedCoord_apply]
  unfold SurfaceData.pullback
  apply congrArg₂ SurfaceData.mk
  · ext x
    obtain ⟨p, he, hc⟩ := read x
    change placedCoord cap j x ∈ torusPoints j ↔ x.val ∈ (torusSurface cap.ι j).carrier
    rw [hc, he]
    exact ⟨fun hp => ⟨p, ⟨mem_univ _, hp⟩, rfl⟩, fun ⟨q, hq, heq⟩ =>
      (cap.injective heq) ▸ hq.2⟩
  · funext x
    obtain ⟨p, he, hc⟩ := read x
    change torusGerm (placedCoord cap j x) = (torusSurface cap.ι j).f x.val
    rw [hc, he, torusSurface_f_apply cap.injective]

private theorem placedCoord_inside {X : ClosedSmooth4} (cap : TorusCap X) (j : ℕ)
    (x : placed cap j) (hx : placedCoord cap j x ∈ ⋃ i : Fin j, openBoxAt i) :
    x.val ∈ interior (placed cap j) := by
  obtain ⟨p, hp⟩ := placed_subset_range cap j x.property
  have hxp : x = ⟨cap.ι p, hp.symm ▸ x.property⟩ := Subtype.ext hp.symm
  rw [hxp, placedCoord_apply] at hx
  let U : Set ((Circle × Circle) × E2) := univ ×ˢ (⋃ i : Fin j, openBoxAt i)
  have hU : IsOpen U := isOpen_univ.prod
    (isOpen_iUnion fun i => isOpen_openBox.preimage (shift i).continuous)
  have hSub : cap.ι '' U ⊆ placed cap j := image_mono
    (prod_mono_right (iUnion_mono fun _ => preimage_mono openBox_subset_box))
  exact interior_maximal hSub (cap.isOpenEmbedding.isOpenMap U hU)
    ⟨p, ⟨mem_univ _, hx⟩, hp⟩

private theorem recast_tube_eq {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S S' : SurfaceData W} (L : FramedLift T S) (h : S = S') :
    (L.recast h).tube = L.tube := by
  subst S'
  rfl

private def placedLiftInChart {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel) (j : ℕ) :
    {L : FramedLift T (torusSurface cap.ι j) //
      L.tube ⊆ range cap.ι ∧
        ∀ t x, x ∉ range cap.ι → L.path (t, x) = T.zero} := by
  let P := (planeLift T j).pullback (placedCoord cap j)
  let Q := P.recast (placedCoord_surface cap j)
  have hTube : ∀ x ∈ Q.tube, x.val ∈ interior (placed cap j) := by
    intro x hx
    have ht : x ∈ P.tube := recast_tube_eq P (placedCoord_surface cap j) ▸ hx
    exact placedCoord_inside cap j x (planeLift_tube_inside T j ht)
  have hPath : ∀ t (x : placed cap j), x.val ∉ interior (placed cap j) →
      Q.path (t, x) = T.zero := by
    intro t x hx
    rw [FramedLift.recast_path]
    exact planeLift_path_off T j t (placedCoord cap j x)
      (fun h => hx (placedCoord_inside cap j x h))
  let L := FramedLift.extendVacuum (isClosed_placed cap j)
    (carrier_subset_placed cap T j) Q hTube hPath
  refine ⟨L, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact placed_subset_range cap j x.property
  · intro t x hx
    exact FramedLift.extendVacuum_path_off _ _ _ _ _ t
      (fun h => hx (placed_subset_range cap j h))

/-- The product of the disjoint joining rectangles with the torus gives a lift
of the parallel pairs. Its tube and entire path are supported in the closed
radius-one cap used to form the exterior (X l.231–237, 429–434, 8164–8169,
F l.220–228). -/
def placedLift {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel) (j : ℕ) :
    {L : FramedLift T (torusSurface cap.pairsChart.ι j) //
      L.tube ⊆ cap.closedDisk ∧
        ∀ t x, x ∉ cap.closedDisk → L.path (t, x) = T.zero} :=
  let L := placedLiftInChart cap.pairsChart T j
  ⟨L.val, L.property.1.trans cap.pairsChart_range_subset_closedDisk,
    fun t x hx => L.property.2 t x (fun h => hx (cap.pairsChart_range_subset_closedDisk h))⟩

private theorem placed_path_read {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel)
    (j : ℕ) (t : unitInterval) (p : (Circle × Circle) × E2) :
    (placedLiftInChart cap T j).val.path (t, cap.ι p) = (planeLift T j).path (t, p.2) := by
  by_cases hp : cap.ι p ∈ placed cap j
  · unfold placedLiftInChart
    rw [FramedLift.extendVacuum_path_on _ _ _ _ _ _ hp, FramedLift.recast_path]
    exact congrArg (fun z => (planeLift T j).path (t, z)) (placedCoord_apply cap j p hp)
  · have hoff : p.2 ∉ ⋃ i : Fin j, openBoxAt i :=
      fun h => hp ⟨p, ⟨mem_univ _, (iUnion_mono fun i =>
        (show openBoxAt i ⊆ boxAt i from fun _ hx => openBox_subset_box hx)) h⟩, rfl⟩
    unfold placedLiftInChart
    rw [FramedLift.extendVacuum_path_off _ _ _ _ _ _ hp, planeLift_path_off T j t p.2 hoff]

private theorem placed_tube_read {X : ClosedSmooth4} (cap : TorusCap X) (T : ThomModel)
    (j : ℕ) (p : (Circle × Circle) × E2) :
    cap.ι p ∈ (placedLiftInChart cap T j).val.tube ↔ p.2 ∈ (planeLift T j).tube := by
  unfold placedLiftInChart
  rw [FramedLift.extendVacuum_tube, recast_tube_eq]
  constructor
  · rintro ⟨⟨_, hp⟩, hx, rfl⟩
    change placedCoord cap j _ ∈ (planeLift T j).tube at hx
    simpa only [placedCoord_apply] using hx
  · intro hp
    have hb : cap.ι p ∈ placed cap j :=
      ⟨p, ⟨mem_univ _, (iUnion_mono fun i =>
        (show openBoxAt i ⊆ boxAt i from fun _ hx => openBox_subset_box hx))
          (planeLift_tube_inside T j hp)⟩, rfl⟩
    exact ⟨⟨cap.ι p, hb⟩, (show placedCoord cap j _ ∈ (planeLift T j).tube by
      simpa only [placedCoord_apply] using hp), rfl⟩

/-- The tube of the cap-supported lift moves with the marked rectangles
at all points of the product chart (X 8164–8169). -/
theorem placedLift_tube_transport {X X' : ClosedSmooth4} (c : TorusCap X) (c' : TorusCap X')
    (T : ThomModel) (j : ℕ) (p : (Circle × Circle) × E2) :
    c.pairsChart.ι p ∈ (placedLift c T j).val.tube ↔
      c'.pairsChart.ι p ∈ (placedLift c' T j).val.tube :=
  (placed_tube_read c.pairsChart T j p).trans (placed_tube_read c'.pairsChart T j p).symm

/-- In any two framed product tubes the supported lifts read the same
Thom path at every marked point and at every lift time. This includes
boundary points of the joining rectangles (X 8164–8169). -/
theorem placedLift_path_transport {X X' : ClosedSmooth4} (c : TorusCap X) (c' : TorusCap X')
    (T : ThomModel) (j : ℕ) (t : unitInterval) (p : (Circle × Circle) × E2) :
    (placedLift c T j).val.path (t, c.pairsChart.ι p) =
      (placedLift c' T j).val.path (t, c'.pairsChart.ι p) :=
  (placed_path_read c.pairsChart T j t p).trans (placed_path_read c'.pairsChart T j t p).symm

end TorusPairsLift
end ExoticS4
