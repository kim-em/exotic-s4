module

public import ExoticS4.Lib.Annular.BlowupTransition
public import ExoticS4.Lib.Annular.MovingPolarAttachment
import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Simultaneous transport of signed polar readings

F 386–398. Keep the physical point and a signed polar reading for every labelled
input. One ambient diffeomorphism acts on all readings. The divided displacement
at zero gives the derivative on each exceptional sphere. Away from that sphere
the same formula records the direction from the transported centre, even on a
strand that meets another chart.
-/

@[expose] public noncomputable section

open Set Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.SimultaneousPolarMotion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "Y" => ℝ × S
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "Diff" => E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem secant_eq (f : P × E → E) (hf : ContDiff ℝ ∞ f)
    (p : P) (c : E) (r : ℝ) (u : E) :
    radialSecant (fun x ↦ f (p,x)) c r u =
      hadamardFactor f (p,c) (p,c + r • u) (0,u) := by
  by_cases hr : r = 0 <;>
    simp only [radialSecant, hr, ite_true, ite_false, zero_smul, add_zero, hadamardFactor_self]
  · exact DFunLike.congr_fun (((hf.differentiable (by simp) (p,c)).hasFDerivAt.comp c
      ((hasFDerivAt_const p c).prodMk (hasFDerivAt_id c))).fderiv) u
  · rw [ContDiff.sub_eq_hadamardFactor_apply f (hf.of_le (by simp)) (p,c) (p,c+r • u),
      show (p,c+r • u) - (p,c) = r • (0,u) from Prod.ext (by simp) (by simp),
      map_smul, inv_smul_smul₀ hr]

private theorem smooth_secant {f : P × E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : P × E × ℝ × E ↦ radialSecant (fun x ↦ f (z.1,x))
      z.2.1 z.2.2.1 z.2.2.2) := by
  simp only [secant_eq f hf]
  exact ((ContDiff.contDiff_hadamardFactor_uncurry f hf).comp
    (show ContDiff ℝ ∞ (fun z : P × E × ℝ × E ↦
      ((z.1,z.2.1),(z.1,z.2.1 + z.2.2.1 • z.2.2.2))) by fun_prop)).clm_apply
        (show ContDiff ℝ ∞ (fun z : P × E × ℝ × E ↦ ((0 : P), z.2.2.2)) by fun_prop)

theorem secant_ne (e : Diff) (c : E) (y : Y) :
    radialSecant e c y.1 y.2.val ≠ 0 :=
  radialSecant_ne_zero (s := univ) e.injective.injOn trivial trivial
    (ne_zero_of_mem_unit_sphere _) ((e.fderiv_bijective (by simp) c).injective)

/-- F 387–393. The signed cylinder at one labelled centre transforms by its
full secant, with the derivative acting on its direction sphere at radius zero. -/
def polar (e : Diff) (c : E) (y : Y) : Y :=
  (y.1 * ‖radialSecant e c y.1 y.2.val‖, unitDirection _ (secant_ne e c y))

/-- Both signs of the radius are preserved. Only the nonnegative half is retained
in the real blowup at F 387–390. -/
theorem polar_nonneg (e : Diff) (c : E) (y : Y) :
    0 ≤ (polar e c y).1 ↔ 0 ≤ y.1 :=
  mul_nonneg_iff_of_pos_right (norm_pos_iff.mpr (secant_ne e c y))

/-- F 388–390. The transported reading blows down to the same physical point
for *every* label, including when the strand leaves that input chart. -/
theorem polar_world (e : Diff) (c : E) (y : Y) :
    e c + (polar e c y).1 • (polar e c y).2.val = e (c + y.1 • y.2.val) :=
  polarChange_blowdown e c y.1 y.2.val

theorem polar_inverse (e : Diff) (c : E) (y : Y) :
    polar e.symm (e c) (polar e c y) = y := by
  have h := polarChange_left_inv e.toHomeomorph.toOpenPartialHomeomorph
    (c := c) (r := y.1) (u := y.2.val) trivial trivial
    (by simp) (e.contMDiff.contDiff.differentiable (by simp) c)
    (e.symm.contMDiff.contDiff.differentiable (by simp) (e c))
  exact Prod.ext (congrArg (fun z : E × ℝ × E ↦ z.2.1) h)
    (Subtype.ext (congrArg (fun z : E × ℝ × E ↦ z.2.2) h))

variable (e : P → Diff) (c : P → E)

theorem smooth_family (he : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2))
    (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ,P).prod J) J ∞ (fun z : P × Y ↦ polar (e z.1) (c z.1) z.2) := by
  let v (z : P × Y) := radialSecant (e z.1) (c z.1) z.2.1 z.2.2.val
  have hv : ContMDiff (𝓘(ℝ,P).prod J) 𝓘(ℝ,E) ∞ v :=
    (smooth_secant he).contMDiff.comp (contMDiff_fst.prodMk_space
      ((hc.contMDiff.comp contMDiff_fst).prodMk_space
        ((contMDiff_fst.comp contMDiff_snd).prodMk_space
          (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)))))
  have hn : ContMDiff (𝓘(ℝ,P).prod J) 𝓘(ℝ) ∞ (fun z ↦ ‖v z‖) :=
    fun z ↦ ((contDiffAt_norm ℝ (secant_ne _ _ _)).contMDiffAt.comp z (hv z))
  exact ((contMDiff_fst.comp contMDiff_snd).mul hn).prodMk
    ((hn.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (secant_ne _ _ _))).smul hv |>.codRestrict_sphere
      fun z ↦ (unitDirection _ (secant_ne (e z.1) (c z.1) z.2)).property)

/-- F 387–393. Both directions of the signed polar map are smooth on the
entire cylinder, including the exceptional sphere. -/
def polarDiffeomorph (φ : Diff) (a : E) : Y ≃ₘ⟮J,J⟯ Y where
  toFun := polar φ a
  invFun := polar φ.symm (φ a)
  left_inv := polar_inverse φ a
  right_inv := fun y ↦ by simpa using polar_inverse φ.symm (φ a) y
  contMDiff_toFun := (smooth_family (fun _ : ℝ ↦ φ) (fun _ ↦ a)
    (φ.contMDiff.contDiff.comp contDiff_snd) contDiff_const).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  contMDiff_invFun := (smooth_family (fun _ : ℝ ↦ φ.symm) (fun _ ↦ φ a)
    (φ.symm.contMDiff.contDiff.comp contDiff_snd) contDiff_const).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

universe u
variable {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]

/-- F 319–324 and 387–398. Every reading is a smooth map on the *same* source,
and records both of its tangent representatives. The product topology measures
all of these maps in weak Whitney topology. -/
abbrev Readings (I : ModelWithCorners ℝ ℝ H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] (n : ℕ) :=
  FramedCurveMaps I 𝓘(ℝ,E) M E × (Fin n → FramedCurveMaps I J M Y)

variable {n : ℕ} (a : Fin n → E)

open MovingPolarExterior in
/-- F 388–393. Transport the whole world curve and every signed polar curve,
including both frame representatives in each chart. -/
def push (φ : Diff) (f : Readings I M n) : Readings I M n :=
  (mapCurve φ.toContMDiffMap f.1,
    fun i ↦ mapCurve (polarDiffeomorph φ (a i)).toContMDiffMap (f.2 i))

omit [IsManifold I ∞ M] in
theorem push_inverse (φ : Diff) (f : Readings I M n) :
    push (φ ∘ a) φ.symm (push a φ f) = f :=
  Prod.ext (MovingPolarExterior.mapCurve_leftInverse _ _ φ.left_inv _)
    (funext fun i ↦ MovingPolarExterior.mapCurve_leftInverse
      (polarDiffeomorph φ (a i)).toContMDiffMap
      (polarDiffeomorph φ.symm (φ (a i))).toContMDiffMap (polar_inverse φ (a i)) _)

/-- Weak Whitney topology for the core and its two signed-polar tangent readings. -/
local instance : TopologicalSpace (FramedCurveMaps I J M Y) :=
  inferInstanceAs (TopologicalSpace (_ × (Fin 2 → _)))

/-- The product of the weak Whitney topologies in all readings. -/
instance : TopologicalSpace (Readings I M n) :=
  inferInstanceAs (TopologicalSpace (FramedCurveMaps I 𝓘(ℝ,E) M E ×
    (Fin n → FramedCurveMaps I J M Y)))

/-- F 319–324, 388–398. A jointly smooth family acts continuously on the
weak Whitney data of the whole source, for all labels at once. -/
theorem continuous_push (centers : P → Fin n → E)
    (he : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2))
    (hc : ∀ i, ContDiff ℝ ∞ (fun p ↦ centers p i)) :
    Continuous (fun z : P × Readings I M n ↦ push (centers z.1) (e z.1) z.2) := by
  have world := MovingPolarExterior.continuous_mapCurve (I := I) (M := M) (IP := 𝓘(ℝ,P))
    (fun p ↦ (e p).toContMDiffMap) (he.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))
  have hp (i : Fin n) : Continuous (fun z : P × FramedCurveMaps I J M Y ↦
      MovingPolarExterior.mapCurve (polarDiffeomorph (e z.1) (centers z.1 i)).toContMDiffMap z.2) :=
    MovingPolarExterior.continuous_mapCurve (I := I) (M := M) (IP := 𝓘(ℝ,P))
      («J» := J) (J' := J) (fun p ↦ (polarDiffeomorph (e p) (centers p i)).toContMDiffMap)
      (smooth_family e (fun p ↦ centers p i) he (hc i))
  have ev (i : Fin n) : Continuous (fun z : P × Readings I M n ↦ (z.1,z.2.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have coordinate (i : Fin n) := (hp i).comp (ev i)
  have ew : Continuous (fun z : P × Readings I M n ↦ (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cw := world.comp ew
  unfold push
  exact cw.prodMk (continuous_pi (f := fun z : P × Readings I M n ↦ fun i ↦
    MovingPolarExterior.mapCurve (polarDiffeomorph (e z.1) (centers z.1 i)).toContMDiffMap
      (z.2.2 i)) coordinate)

end ExoticS4.Annular.SimultaneousPolarMotion
