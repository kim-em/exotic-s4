module

public import ExoticS4.Lib.Movie.FoamSaddleFunctions
public import ExoticS4.Lib.Movie.FoamCupReflection

/-!
# A saddle with fixed chronological and radial collars

The surface is the regular level `x*y = a(t)*b(‖p‖²)`, cut out inside the
closed thickened disk. The radial coefficient vanishes on the entire
outer annulus. Its side consists of the same four radial segments at
every height; in particular the four endpoints do not move. The time
coefficient is constant near zero and one (BHPW l.597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped ContDiff

/-- The actual defining equation in the thickened disk
(BHPW l.597–620). -/
def equation (z : DiskPlane × ℝ) : ℝ :=
  z.1 0 * z.1 1 - timeCoefficient z.2 * cutoff (‖z.1‖ ^ 2)

/-- The defining function is smooth on the whole ambient space
(BHPW l.597–620). -/
theorem contDiff_equation : ContDiff ℝ ∞ equation := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst)).sub
      ((contDiff_timeCoefficient.comp contDiff_snd).mul
        (contDiff_cutoff.comp ((contDiff_norm_sq ℝ).comp contDiff_fst)))

/-- The compact saddle includes all four side endpoints and both
chronological ends (BHPW l.597–620). -/
def saddle : Set (DiskPlane × ℝ) :=
  {z | equation z = 0} ∩ DiskPlacement.cylinder webDisk 0 1

/-- The entire saddle lies in the prescribed thickened disk
(BHPW l.597–620). -/
theorem saddle_subset : saddle ⊆ DiskPlacement.cylinder webDisk 0 1 := inter_subset_right

/-- No boundary point is discarded in taking the saddle carrier
(BHPW l.597–620). -/
theorem isCompact_saddle : IsCompact saddle := by
  exact ((ProperSpace.isCompact_closedBall (0 : DiskPlane) 1).prod isCompact_Icc).inter_left
    (isClosed_eq contDiff_equation.continuous continuous_const)

/-- The two fixed chronological sections, each a smoothed hyperbola
with four radial ends (BHPW l.597–620). -/
def endSection (upper : Bool) : Set DiskPlane :=
  {p | p ∈ webDisk ∧ p 0 * p 1 = (if upper then 1 / 2 else -(1 / 2)) * cutoff (‖p‖ ^ 2)}

/-- Every section is given by the actual smooth defining equation
(BHPW l.597–620). -/
theorem sectionAt_saddle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DiskPlacement.sectionAt saddle t =
      {p | p ∈ webDisk ∧ p 0 * p 1 = timeCoefficient t * cutoff (‖p‖ ^ 2)} := by
  ext p
  simp only [DiskPlacement.sectionAt, saddle, equation, mem_inter_iff,
    DiskPlacement.cylinder, mem_ofPred_eq, mem_prod, ht, and_true, sub_eq_zero]
  exact and_comm

/-- A whole incoming collar is the fixed lower section
(BHPW l.597–620). -/
theorem sectionAt_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    DiskPlacement.sectionAt saddle t = endSection false := by
  rw [sectionAt_saddle ⟨ht.1, by linarith [ht.2]⟩, timeCoefficient_lower ht.2]
  rfl

/-- A whole outgoing collar is the fixed upper section
(BHPW l.597–620). -/
theorem sectionAt_upper {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) 1) :
    DiskPlacement.sectionAt saddle t = endSection true := by
  rw [sectionAt_saddle ⟨by linarith [ht.1], ht.2⟩, timeCoefficient_upper ht.1]
  rfl

/-- Both chronological collars have the same positive width
(BHPW l.597–620). -/
theorem hasProductEnds_saddle :
    DiskPlacement.HasProductEnds saddle (endSection false) (endSection true) (1 / 4) :=
  ⟨by norm_num, fun _ ht => sectionAt_lower ht,
    fun _ ht => sectionAt_upper ⟨by linarith [ht.1], ht.2⟩⟩

/-- The fixed radial side is the intersection of the two coordinate
axes with the entire outer annulus (BHPW l.597–620). -/
def radialSection : Set DiskPlane := {p | p ∈ radialBand (1 / 8) ∧ p 0 * p 1 = 0}

/-- The cutoff vanishes throughout the chosen radial collar
(BHPW l.597–620). -/
theorem cutoff_radialBand {p : DiskPlane} (hp : p ∈ radialBand (1 / 8)) :
    cutoff (‖p‖ ^ 2) = 0 := by
  apply cutoff_outer
  change 1 - 1 / 8 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 at hp
  nlinarith [hp.1, norm_nonneg p]

/-- The entire side annulus is an exact product at every height,
including its four corners at each end (BHPW l.597–620). -/
theorem saddle_inter_radialBand :
    saddle ∩ (radialBand (1 / 8) ×ˢ univ) =
      DiskPlacement.cylinder radialSection 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨he, hd, ht⟩, hp, _⟩
    refine ⟨⟨hp, ?_⟩, ht⟩
    simpa only [mem_ofPred_eq, equation, cutoff_radialBand hp, mul_zero, sub_zero] using he
  · rintro ⟨⟨hp, he⟩, ht⟩
    refine ⟨⟨?_, ?_, ht⟩, hp, trivial⟩
    · simp only [mem_ofPred_eq, equation, cutoff_radialBand hp, mul_zero, sub_zero, he]
    · simpa only [webDisk, Metric.mem_closedBall, dist_zero_right] using hp.2

/-- The radial side condition is retained under the actual product
extension of every prescribed planar placement (BHPW l.597–620). -/
theorem placed_saddle_inter_radialBand (p : DiskPlacement) :
    p.place saddle ∩ p.place (radialBand (1 / 8) ×ˢ univ) =
      DiskPlacement.cylinder (p '' radialSection) 0 1 := by
  rw [DiskPlacement.place, DiskPlacement.place,
    ← image_inter p.product.isEmbedding.injective, saddle_inter_radialBand]
  exact p.place_cylinder radialSection 0 1

/-- The chronological collars survive all specified planar placements
with unchanged width and actual placed boundary sets (BHPW l.597–620). -/
theorem hasProductEnds_placedSaddle (p : DiskPlacement) :
    DiskPlacement.HasProductEnds (p.place saddle)
      (p '' endSection false) (p '' endSection true) (1 / 4) :=
  hasProductEnds_saddle.place p

/-- Distinct input disks give disjoint entire placed saddles,
including their side and chronological boundaries (BHPW l.597–620). -/
theorem disjoint_placedSaddles {p q : DiskPlacement}
    (h : Disjoint (p '' webDisk) (q '' webDisk)) :
    Disjoint (p.place saddle) (q.place saddle) :=
  DiskPlacement.disjoint_placed h (fun _ hx => (saddle_subset hx).1)
    (fun _ hx => (saddle_subset hx).1)

/-- Squared norm in the two actual disk coordinates
(BHPW l.597–620). -/
theorem norm_sq_coordinates (p : DiskPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The spatial differential of the actual saddle equation, applied
to an arbitrary planar tangent vector (BHPW l.597–620). -/
theorem fderiv_spatial_apply (p v : DiskPlane) (t : ℝ) :
    fderiv ℝ (fun q => equation (q, t)) p v =
      v 0 * p 1 + p 0 * v 1 -
        timeCoefficient t * (deriv cutoff (‖p‖ ^ 2) * (2 * inner ℝ p v)) := by
  have h := (((EuclideanSpace.proj 0).hasFDerivAt (x := p)).mul
    ((EuclideanSpace.proj 1).hasFDerivAt (x := p))).sub
      (((contDiff_cutoff.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp p
        (hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul (timeCoefficient t))
  have heq : (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : DiskPlane → ℝ) *
      (EuclideanSpace.proj 1 : DiskPlane → ℝ)) -
      fun q => timeCoefficient t * (cutoff ∘ fun x : DiskPlane => ‖x‖ ^ 2) q) =
      (fun q => equation (q, t)) := by ext q; rfl
  have he := congrArg (fun d : DiskPlane →L[ℝ] ℝ => d v) h.fderiv
  rw [heq] at he
  simpa [equation, Pi.mul_apply, Pi.sub_apply, mul_comm, mul_left_comm, mul_assoc,
    add_comm, innerSL_apply_apply] using he

/-- The radial cutoff introduces no extra spatial critical points:
on the actual level, the spatial differential vanishes precisely at
the origin (BHPW l.597–620). -/
theorem spatial_critical_iff {p : DiskPlane} {t : ℝ} (he : equation (p, t) = 0) :
    fderiv ℝ (fun q => equation (q, t)) p = 0 ↔ p = 0 := by
  constructor
  · intro hd
    let v : DiskPlane := !₂[p 1, p 0]
    have hv := fderiv_spatial_apply p v t
    rw [hd, zero_apply] at hv
    have hi : inner ℝ p v = 2 * (p 0 * p 1) := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have hm : p 0 * p 1 = timeCoefficient t * cutoff (‖p‖ ^ 2) := sub_eq_zero.mp he
    have hsign := mul_nonpos_of_nonpos_of_nonneg (deriv_cutoff_nonpos (‖p‖ ^ 2))
      (cutoff_nonneg (‖p‖ ^ 2))
    have hsign' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (timeCoefficient t)) hsign
    simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    rw [hi, hm] at hv
    have hn : ‖p‖ ^ 2 ≤ 0 := by rw [norm_sq_coordinates]; nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])
  · rintro rfl
    ext v
    rw [fderiv_spatial_apply]
    simp

/-- The spatial critical point occurs at exactly one height. This
retains the original height coordinate under planar placement
(BHPW l.597–620). -/
theorem spatial_critical_on_level_iff {p : DiskPlane} {t : ℝ}
    (he : equation (p, t) = 0) :
    fderiv ℝ (fun q => equation (q, t)) p = 0 ↔ p = 0 ∧ t = 1 / 2 := by
  rw [spatial_critical_iff he]
  constructor
  · intro hp
    refine ⟨hp, (timeCoefficient_eq_zero_iff t).mp ?_⟩
    simpa [hp, equation, cutoff_inner (by norm_num : (0 : ℝ) ≤ 1 / 4)] using he
  · exact And.left

end ExoticS4.Movie.FoamSaddleModel
