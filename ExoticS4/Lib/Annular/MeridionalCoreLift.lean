module

public import ExoticS4.Lib.Annular.OppositeCoreCylinder
public import ExoticS4.Lib.Gluing.TorusPairDisk
public import Mathlib.Analysis.Complex.Arg

/-!
# The relative Thom lift on the meridional product cylinder

For two distinct interior feet the ordered defining map of X 1748–1760 is
`(z-p) * conj (z-q)`. Its negative real locus lies on the segment from
`p` to `q`. This allows the straight homotopy from the positive real
constant to that polynomial to be used in a normal collapse supported
away from the boundary. The endpoint has separate tubes at the two feet.
The construction keeps the whole path prescribed in F 220–228.
-/

public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set
open scoped unitInterval ComplexConjugate

/-- The sweep from the positive real axis to the signed normal equation can
hit zero only over the joining segment (F 220–228, X 1748–1756). -/
theorem mem_segment_of_pairEquation {p q z : ℂ} {a : ℝ}
    (ha : 0 ≤ a) (eqn : pairEquation p q z = -(a : ℂ)) : z ∈ segment ℝ p q :=
  have e : (z - p) * conj (q - z) = (a : ℂ) := by
    rw [show q - z = -(z - q) from (neg_sub ..).symm, map_neg, mul_neg,
      ← pairEquation, eqn, neg_neg]
  have ratio : (z - p) / (q - z) = ((a * (Complex.normSq (q - z))⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, e, Complex.ofReal_mul]
  mem_segment_iff_sameRay.mpr (Complex.sameRay_iff_arg_div_eq_zero.mpr
    (ratio ▸ Complex.arg_ofReal_of_nonneg
      (mul_nonneg ha (inv_nonneg.mpr (Complex.normSq_nonneg _)))))

namespace CoreLift

private def sweep (t : I) (p q z : ℂ) : ℂ :=
  (1 - (t : ℝ) : ℝ) + (t : ℝ) * pairEquation p q z

private theorem segment_of_sweep_zero {t : I} {p q z : ℂ} (h : sweep t p q z = 0) :
    0 < (t : ℝ) ∧ z ∈ segment ℝ p q :=
  have ht : (t : ℝ) ≠ 0 := fun e => by simp [sweep, e] at h
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have eqn : pairEquation p q z = -(((1 - (t : ℝ)) / t : ℝ) : ℂ) := by
    linear_combination (norm := (dsimp [sweep]; push_cast; field_simp; ring)) h / (t : ℂ)
  ⟨lt_of_le_of_ne t.property.1 ht.symm, mem_segment_of_pairEquation
    (div_nonneg (sub_nonneg.mpr t.property.2) t.property.1) eqn⟩

private def footWidth (p q z : ℂ) : ℝ :=
  max 0 (‖p - q‖ / 3 - min ‖z - p‖ ‖z - q‖)

private def width (R : ℝ) (t : I) (p q z : ℂ) : ℝ :=
  t * max 0 (R - ‖z‖) * (1 - (t : ℝ) + footWidth p q z)

private theorem footWidth_pos {p q z : ℂ} (hne : p ≠ q) (hz : z = p ∨ z = q) :
    0 < footWidth p q z := by
  rcases hz with rfl | rfl <;> simp [footWidth, norm_nonneg, norm_pos_iff, sub_ne_zero.mpr hne]

private theorem width_pos_of_sweep_zero {R : ℝ} {t : I} {p q z : ℂ}
    (hp : ‖p‖ < R) (hq : ‖q‖ < R) (hne : p ≠ q) (h : sweep t p q z = 0) :
    0 < width R t p q z :=
  let ⟨ht, hm⟩ := segment_of_sweep_zero h
  have hz : ‖z‖ < R := mem_ball_zero_iff.mp ((convex_ball (0 : ℂ) R).segment_subset
    (mem_ball_zero_iff.mpr hp) (mem_ball_zero_iff.mpr hq) hm)
  have hd : 0 < 1 - (t : ℝ) + footWidth p q z :=
    if he : (t : ℝ) = 1 then by
      simpa [he] using footWidth_pos hne ((pairEquation_zero ..).mp (by simpa [sweep, he] using h))
    else add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne t.property.2 he))
      (le_max_left ..)
  mul_pos (mul_pos ht (lt_max_of_lt_right (sub_pos.mpr hz))) hd

variable {B : Type} [TopologicalSpace B] (R : ℝ) (p q z : C(B, ℂ))
  (hp : ∀ b, ‖p b‖ < R) (hq : ∀ b, ‖q b‖ < R) (hne : ∀ b, p b ≠ q b)

private def movie : C(I × B, OnePoint E2) where
  toFun w := TorusPairDisk.radialValue
    (Movie.normalComplex.symm (sweep w.1 (p w.2) (q w.2) (z w.2)))
    (width R w.1 (p w.2) (q w.2) (z w.2))
  continuous_toFun := TorusPairDisk.continuous_radialValue
    (Movie.normalComplex.symm.continuous.comp (by unfold sweep pairEquation; fun_prop))
    (by unfold width footWidth; fun_prop)
    (fun w hd hv => (width_pos_of_sweep_zero (hp w.2) (hq w.2) (hne w.2)
      (Movie.normalComplex.symm.map_eq_zero_iff.mp hv)).ne' hd)

/-- The surface and ordered normal equation evaluated in a family of transverse
coordinates (F 220–228, X 1748–1756). -/
@[expose] def surface : SurfaceData B where
  carrier := {b | z b = p b ∨ z b = q b}
  f b := Movie.normalComplex.symm (pairEquation (p b) (q b) (z b))

private theorem width_nonneg (t : I) (b : B) : 0 ≤ width R t (p b) (q b) (z b) :=
  mul_nonneg (mul_nonneg t.property.1 (le_max_left ..))
    (add_nonneg (sub_nonneg.mpr t.property.2) (le_max_left ..))

/-- Relative Thom trivialization in a family of distinct interior feet. The
same normal-sphere homotopy works on the whole parameter space (F 220–228). -/
def lift (T : ThomModel) : FramedLift T (surface p q z) :=
  let M := movie R p q z hp hq hne
  let d (b : B) := width R 1 (p b) (q b) (z b)
  have dpos {b : B} (h : b ∈ (surface p q z).carrier) : 0 < d b :=
    width_pos_of_sweep_zero (hp b) (hq b) (hne b) (by simp [sweep, (pairEquation_zero ..).mpr h])
  have atOne (b : B) : M (1, b) = TorusPairDisk.radialValue ((surface p q z).f b) (d b) := by
    simp [M, movie, sweep, surface, d]
  have eq_zero (b : B) : (surface p q z).f b = 0 ↔ b ∈ (surface p q z).carrier :=
    Movie.normalComplex.symm.map_eq_zero_iff.trans (pairEquation_zero ..)
  { collapse := M.comp ⟨fun b => (1, b), continuous_const.prodMk continuous_id⟩
    tube := {b | 0 < d b}
    isOpen_tube := isOpen_lt continuous_const (by unfold d width footWidth; fun_prop)
    carrier_subset := fun _ h => dpos h
    normal := fun b hb => ⟨(d b)⁻¹, inv_pos.mpr hb, (atOne b).trans (ite_eq_right (ne_of_gt hb))⟩
    zero_fiber := Set.ext fun b =>
      show M (1, b) = ↑(0 : E2) ↔ b ∈ (surface p q z).carrier from
        if h : d b = 0 then by
          simpa [atOne, TorusPairDisk.radialValue, h] using
            (show b ∉ (surface p q z).carrier from fun hb => (dpos hb).ne' h)
        else by simpa [atOne, TorusPairDisk.radialValue, h] using eq_zero b
    outside := fun b h => (atOne b).trans (ite_eq_left (le_antisymm (le_of_not_gt h)
      (width_nonneg R p q z 1 b)))
    path := {
      toContinuousMap := T.sphere.comp M
      map_zero_left := fun b => by simp [M, movie, width, TorusPairDisk.radialValue, T.sphere_infty]
      map_one_left := fun _ => rfl } }

/-- The compact radial cutoff fixes every time of the lift outside the
chosen radius, including the prescribed exterior collar (F 225–228). -/
theorem lift_path_off (T : ThomModel) (t : I) (b : B) (h : R ≤ ‖z b‖) :
    (lift R p q z hp hq hne T).path (t, b) = T.zero :=
  show T.sphere (TorusPairDisk.radialValue _ (width R t (p b) (q b) (z b))) = _ from by
    simp [width, max_eq_left (sub_nonpos.mpr h), TorusPairDisk.radialValue, T.sphere_infty]

/-- Pulling the feet and evaluation point through a geometric placement evaluates
the same collapse and the same whole path at every parameter (F 223–236). -/
theorem reads {A : Type} [TopologicalSpace A] (e : C(A, B)) (T : ThomModel) :
    Cut.Seam.ProductCollar.Reads e (lift R p q z hp hq hne T)
      (lift R (p.comp e) (q.comp e) (z.comp e) (fun a => hp (e a))
        (fun a => hq (e a)) (fun a => hne (e a)) T) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- At the endpoint the tube is the union of the two open foot balls,
truncated by the outer cutoff. Their radii are one third of the separation
(F 220–228, X 1748–1756). -/
theorem mem_tube (T : ThomModel) (b : B) :
    b ∈ (lift R p q z hp hq hne T).tube ↔ ‖z b‖ < R ∧
      (‖z b - p b‖ < ‖p b - q b‖ / 3 ∨ ‖z b - q b‖ < ‖p b - q b‖ / 3) :=
  show 0 < width R 1 (p b) (q b) (z b) ↔ _ from by
    simp [width, footWidth, mul_pos_iff, min_lt_iff]

end CoreLift

variable (p q : Disk) (R : ℝ) (hp : ‖(p : ℂ)‖ < R) (hq : ‖(q : ℂ)‖ < R) (hne : p ≠ q)

/-- The signed pair on the transverse meridional disk (X 1748–1756). -/
@[expose] def footSurface : SurfaceData Disk where
  carrier := {z | z = p ∨ z = q}
  f z := Movie.normalComplex.symm (pairEquation p q z)

/-- The integral lift on that disk, used on both marked meridians (F 223–228). -/
def footLift (T : ThomModel) : FramedLift T (footSurface p q) :=
  let Z : C(Disk, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let L := CoreLift.lift R (ContinuousMap.const Disk (p : ℂ)) (ContinuousMap.const Disk (q : ℂ))
    Z (fun _ => hp) (fun _ => hq) (fun _ => Subtype.coe_ne_coe.mpr hne) T
  have h : (CoreLift.surface (ContinuousMap.const Disk (p : ℂ))
      (ContinuousMap.const Disk (q : ℂ)) Z).carrier = (footSurface p q).carrier :=
    Set.ext fun _ => or_congr Subtype.coe_inj Subtype.coe_inj
  { L with carrier_subset := h ▸ L.carrier_subset, zero_fiber := L.zero_fiber.trans h }

/-- The four-foot product cylinder with its relative integral lift
(X 1748–1760, F 220–228). For interior feet one can take any cutoff
between the larger foot radius and one. -/
@[expose] def coreCylinderLift (T : ThomModel) : FramedLift T (coreCylinder p q) :=
  (footLift p q R hp hq hne T).pullback
    (⟨fun w : I × SolidTorus => w.2.2, continuous_snd.comp continuous_snd⟩
      : C(I × SolidTorus, Disk))

/-- At any parameter the collapse and the full Thom path of the moving feet
are the ones constructed on the individual transverse disk (F 223–236,
X 1748–1760). -/
theorem movingFeet_value {B : Type} [TopologicalSpace B] (u v z : C(B, Disk)) (R : ℝ)
    (hu : ∀ w, ‖(u w : ℂ)‖ < R) (hv : ∀ w, ‖(v w : ℂ)‖ < R) (hne : ∀ w, u w ≠ v w)
    (T : ThomModel) (w : B) :
    let d : C(Disk, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
    let M := CoreLift.lift R (d.comp u) (d.comp v) (d.comp z) hu hv
      (fun b => Subtype.coe_ne_coe.mpr (hne b)) T
    let L := footLift (u w) (v w) R (hu w) (hv w) (hne w) T
    M.collapse w = L.collapse (z w) ∧ ∀ t, M.path (t, w) = L.path (t, z w) :=
  ⟨rfl, fun _ => rfl⟩

/-- The entire trivialization is stationary on the outer collar when the
cutoff is less than one (F 225–228). -/
theorem coreCylinderLift_off (T : ThomModel) (s t : I) (u : Circle) (z : Disk)
    (hz : R ≤ ‖(z : ℂ)‖) :
    (coreCylinderLift p q R hp hq hne T).path (s, t, u, z) = T.zero :=
  CoreLift.lift_path_off R _ _ _ (fun _ => hp) (fun _ => hq)
    (fun _ => Subtype.coe_ne_coe.mpr hne) T s z hz

/-- Independently pulling the same signed transverse germ through either
product slab gives a marked evaluation of the global cylinder. This compares
the ordered equation, collapse and complete nullhomotopy (F 223–228, 574–576). -/
theorem coreCylinderLift_slab (T : ThomModel) (b : Bool) :
    let π : C(I × (I × Disk), Disk) := ⟨fun w => w.2.2, continuous_snd.comp continuous_snd⟩
    Cut.Seam.ProductCollar.Reads ((ContinuousMap.id I).prodMap (slab b))
      (coreCylinderLift p q R hp hq hne T) ((footLift p q R hp hq hne T).pullback π) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Any two distinct interior feet admit a full cylinder lift stationary on
an outer collar; the cutoff is chosen from the feet themselves (F 223–228,
X 1748–1760). -/
theorem exists_relative_coreCylinderLift (T : ThomModel) (hne : p ≠ q)
    (hp' : ‖(p : ℂ)‖ < 1) (hq' : ‖(q : ℂ)‖ < 1) :
    ∃ (L : FramedLift T (coreCylinder p q)) (a : ℝ), a < 1 ∧
      ∀ s t u (z : Disk), a ≤ ‖(z : ℂ)‖ → L.path (s, t, u, z) = T.zero :=
  let m := max ‖(p : ℂ)‖ ‖(q : ℂ)‖
  let a := (m + 1) / 2
  have hm : m < 1 := max_lt hp' hq'
  have hma : m < a := by dsimp [a]; linarith
  have hp₀ := (le_max_left ..).trans_lt hma
  have hq₀ := (le_max_right ..).trans_lt hma
  ⟨coreCylinderLift p q a hp₀ hq₀ hne T, a, by dsimp [a]; linarith,
    coreCylinderLift_off p q a hp₀ hq₀ hne T⟩

end ExoticS4.Annular.MeridionalCut
