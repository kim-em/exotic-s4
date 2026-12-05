/-
Explicit fiberwise shears over the interior of a pair of pants.
-/
module

public import ExoticS4.Paper.Manifold.SeamData

/-!
# Smooth fiberwise shears for attaching pants

For the pair of pants `ℂ ∖ {0,1}`, normalize the nonvanishing functions `z` and `z−1`
to unit complex numbers. Their integer powers supply explicit circle-valued multipliers,
so changing an attaching map by such a multiplier is a smooth fiberwise shear, with an
exact inverse and with the fiber radius unchanged (X l.644–646).

This file constructs and verifies those diffeomorphisms. The comparison of their winding
numbers with the three *geometrically marked* boundary legs remains a separate obligation.
In particular `boundaryExponent` is an exponent convention, not a proved degree invariant.
-/

@[expose] public section

open Set Topology
open scoped ContDiff

namespace ExoticS4.KnotBar.PantsShear

/-- The unit complex phase, defined by a formula smooth away from zero. -/
noncomputable def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

/-- Normalization lands in the circle. -/
theorem norm_phase {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  simp [phase, norm_ne_zero_iff.mpr hz]

/-- A phase is nonzero wherever it is used. -/
theorem phase_ne_zero {z : ℂ} (hz : z ≠ 0) : phase z ≠ 0 :=
  div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))

/-- Normalization is real smooth off the origin. -/
theorem contDiffOn_phase : ContDiffOn ℝ ∞ phase {z | z ≠ 0} := by
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ ↦ (‖z‖ : ℂ)) {z | z ≠ 0} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_id : ContDiffOn ℝ ∞ (id : ℂ → ℂ) {z | z ≠ 0}).norm ℂ fun _ hz ↦ hz)
  exact (contDiffOn_id.mul (hn.inv fun _ hz ↦
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).congr
      fun _ _ ↦ div_eq_mul_inv _ _

/-- The base pants. -/
def pants : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

/-- The multiplier with integer exponents at the two finite punctures. -/
noncomputable def multiplier (a b : ℤ) (z : ℂ) : ℂ := phase z ^ a * phase (z - 1) ^ b

/-- The multiplier is circle valued on the pants. -/
theorem norm_multiplier (a b : ℤ) {z : ℂ} (hz : z ∈ pants) :
    ‖multiplier a b z‖ = 1 := by
  simp [multiplier, norm_phase hz.1, norm_phase (sub_ne_zero.mpr hz.2)]

/-- All multiplier powers are invertible. -/
theorem multiplier_ne_zero (a b : ℤ) {z : ℂ} (hz : z ∈ pants) : multiplier a b z ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (phase_ne_zero hz.1))
    (zpow_ne_zero _ (phase_ne_zero (sub_ne_zero.mpr hz.2)))

/-- Negating exponents gives the exact inverse multiplier. -/
theorem multiplier_neg (a b : ℤ) (z : ℂ) :
    multiplier (-a) (-b) z = (multiplier a b z)⁻¹ := by
  simp [multiplier, zpow_neg, mul_comm]

/-- The open annulus-times-pants region in the ambient block coordinates. -/
def domain : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ∈ pants}

/-- The shear changes only the fiber angle. -/
noncomputable def shear (a b : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * multiplier a b p.2, p.2)

/-- A shear preserves the fiber radius, so it also restricts to any chosen fiber annulus. -/
theorem norm_shear_fst (a b : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    ‖(shear a b p).1‖ = ‖p.1‖ := by
  simp [shear, norm_multiplier a b hp.2]

/-- A shear maps the gluing domain into itself. -/
theorem shear_mem (a b : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) : shear a b p ∈ domain :=
  ⟨mul_ne_zero hp.1 (multiplier_ne_zero a b hp.2), hp.2⟩

/-- The opposite shear is an exact left inverse. -/
theorem shear_neg_shear (a b : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear (-a) (-b) (shear a b p) = p := by
  simp [shear, multiplier_neg, multiplier_ne_zero a b hp.2]

/-- The opposite shear is an exact right inverse. -/
theorem shear_shear_neg (a b : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear a b (shear (-a) (-b) p) = p := by
  simp [shear, multiplier_neg, multiplier_ne_zero a b hp.2]

/-- The multiplier is smooth on the whole pants. -/
theorem contDiffOn_multiplier (a b : ℤ) : ContDiffOn ℝ ∞ (multiplier a b) pants :=
  (contDiffOn_zpow (contDiffOn_phase.mono (show pants ⊆ {z | z ≠ 0} from fun _ hz ↦ hz.1))
      (fun _ hz ↦ phase_ne_zero hz.1) a).mul
    (contDiffOn_zpow (contDiffOn_phase.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun (z : ℂ) (hz : z ∈ pants) ↦ sub_ne_zero.mpr hz.2)
      (fun _ hz ↦ phase_ne_zero (sub_ne_zero.mpr hz.2)) b)

/-- The ambient shear is smooth on its open domain. -/
theorem contDiffOn_shear (a b : ℤ) : ContDiffOn ℝ ∞ (shear a b) domain :=
  (contDiff_fst.contDiffOn.mul
    ((contDiffOn_multiplier a b).comp contDiff_snd.contDiffOn
      fun (p : ℂ × ℂ) (hp : p ∈ domain) ↦ hp.2)).prodMk
      contDiff_snd.contDiffOn

/-- The base pants is open. -/
theorem isOpen_pants : IsOpen pants :=
  (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)

/-- The shear domain is open. -/
theorem isOpen_domain : IsOpen domain :=
  (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_pants.preimage continuous_snd)

/-- The explicit smooth shear as an open partial homeomorphism.
It restricts to every annular fiber collar by `norm_shear_fst`. -/
noncomputable def shearHomeomorph (a b : ℤ) :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := shear a b
  invFun := shear (-a) (-b)
  source := domain
  target := domain
  map_source' _ hp := shear_mem a b hp
  map_target' _ hp := shear_mem (-a) (-b) hp
  left_inv' _ hp := shear_neg_shear a b hp
  right_inv' _ hp := shear_shear_neg a b hp
  open_source := isOpen_domain
  open_target := isOpen_domain
  continuousOn_toFun := (contDiffOn_shear a b).continuousOn
  continuousOn_invFun := (contDiffOn_shear (-a) (-b)).continuousOn

/-- Both directions of the partial homeomorphism are smooth. -/
theorem shearHomeomorph_smooth (a b : ℤ) :
    ContDiffOn ℝ ∞ (shearHomeomorph a b) (shearHomeomorph a b).source ∧
    ContDiffOn ℝ ∞ (shearHomeomorph a b).symm (shearHomeomorph a b).target :=
  ⟨contDiffOn_shear a b, contDiffOn_shear (-a) (-b)⟩

/-- Addition of integer coefficients multiplies the corresponding circle multipliers. -/
theorem multiplier_add (a b c d : ℤ) {z : ℂ} (hz : z ∈ pants) :
    multiplier (a + c) (b + d) z = multiplier a b z * multiplier c d z := by
  simp only [multiplier, zpow_add₀ (phase_ne_zero hz.1),
    zpow_add₀ (phase_ne_zero (sub_ne_zero.mpr hz.2))]
  ring

/-- Shears compose by adding their two coefficients. -/
theorem shear_add (a b c d : ℤ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    shear a b (shear c d p) = shear (a + c) (b + d) p := by
  simp [shear, multiplier_add a b c d hp.2, mul_comm, mul_left_comm]

/-- The exponent convention at the finite punctures and the puncture at infinity. -/
def boundaryExponent (a b : ℤ) : Fin 3 → ℤ := ![a, b, -a - b]

/-- The three exponents sum to zero, as required for an attaching shear (X l.644–646). -/
theorem boundaryExponent_sum (a b : ℤ) : ∑ r, boundaryExponent a b r = 0 := by
  simp [boundaryExponent, Fin.sum_univ_succ]

end ExoticS4.KnotBar.PantsShear
