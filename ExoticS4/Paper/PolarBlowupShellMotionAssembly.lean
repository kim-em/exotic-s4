/-
Unified Paper F §1–2 assembly of direction blowups, polar coordinate transitions,
blown-up and product shells, framed and product-germ exterior transport, moving
polar attachments, supported affine motions, and simultaneous polar projections.
-/
module

public import ExoticS4.Lib.Annular.DirectionBlowup
public import ExoticS4.Lib.Annular.BlowupTransition
public import ExoticS4.Lib.Annular.BlownUpShell
public import ExoticS4.Lib.Annular.ProductShell
public import ExoticS4.Lib.Annular.FramedExterior
public import ExoticS4.Lib.Annular.FramedExteriorTransport
public import ExoticS4.Lib.Annular.ProductGermExterior
public import ExoticS4.Lib.Annular.ProductGermTransport
public import ExoticS4.Lib.Annular.PolarExterior
public import ExoticS4.Lib.Annular.MovingPolarExterior
public import ExoticS4.Lib.Annular.MovingPolarAttachment
public import ExoticS4.Lib.Annular.SupportedAffineMotion
public import ExoticS4.Lib.Annular.SimultaneousPolarMotion
public import ExoticS4.Lib.Annular.SimultaneousPolarExterior
public import ExoticS4.Lib.Annular.SimultaneousPolarProjection

/-!
# Polar blowup, framed exterior transport, and simultaneous shell-motion assembly

This module assembles fifteen annular geometric foundation modules of Paper F §1–2
(F l.313–324, 378–398) into four cohesive cross-leaf packages and a master
unifying interface:

1. **Direction blowup, polar transitions & blown-up product shells
   (`DirectionBlowupShellPackage`):**
   Unifies `DirectionBlowup`, `BlowupTransition`, `BlownUpShell`, and `ProductShell`.
   Proves cross-chart compatibilities between `radialHomeomorph`, `exceptionalSphere`,
   and `offCentres`, affine/isometric equivariance of `DirectionBlowup` and `polarChange`,
   sign and exceptional-sphere invariance of `polarChange`, boundary-face and inverse
   identities for `shellHomeomorph` and `productRadius`, and the explicit geometric
   mechanism of `jetShear` (fixing the exceptional sphere while deflecting positive rays).

2. **Framed exterior & product-germ exterior transport
   (`FramedProductGermTransportPackage`):**
   Unifies `FramedExterior`, `FramedExteriorTransport`, `ProductGermExterior`, and
   `ProductGermTransport`. Establishes the equivalence-relation laws for
   `SameGeometricExterior`, strict functoriality of `curveNormalEquiv`,
   `pushFramedCurve`, `framedExteriorHomeomorph`, and `geometricExteriorHomeomorph`,
   exact radial bounds and endpoint distinctness for `ExteriorProductProfile`,
   functoriality and geometric quotient descent of `inputFiberTransport`, and the
   product-germ local trivialization and Serre fibration theorem.

3. **Polar exterior, moving polar attachments & supported affine motions
   (`MovingPolarAttachmentAffinePackage`):**
   Unifies `PolarExterior`, `MovingPolarExterior`, `MovingPolarAttachment`, and
   `SupportedAffineMotion`. Connects `MovingPolarExterior.mapCurve` to
   `pushFramedCurve` and half-incidence to `DirectionBlowup`, proves fiber-preserving
   shell attachment identities (including opening positive walls all the way to radius
   zero), and extracts exact center-evaluation and Fréchet-derivative transport laws
   for `SupportedAffineMotion.exists_configuration_motion`.

4. **Simultaneous polar motion, exterior & projection
   (`SimultaneousPolarProjectionPackage`):**
   Unifies `SimultaneousPolarMotion`, `SimultaneousPolarExterior`, and
   `SimultaneousPolarProjection`, and wires `SupportedAffineMotion` directly into the
   simultaneous projection theory. Proves the cocycle and functoriality laws for `polar`,
   `polarDiffeomorph`, `push`, and `Markings.move`, builds the continuous blowup map
   induced by `Compatible` readings into `DirectionBlowup`, proves equivalence laws for
   `Same`, and constructs the local product trivializations and Serre fibrations over
   neighborhoods in `LinearInputConfiguration`.

5. **Master Polar Blowup & Shell Motion Assembly
   (`PolarBlowupShellMotionMasterAssembly`):**
   Bundles all four pillar packages into one master Paper F §1–2 record and provides
   cross-layer bridge theorems tying direction blowups, shell openings, framed transport,
   and simultaneous configuration projections together.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.PolarBlowupShellMotionAssembly

open CategoryTheory Filter Function Manifold Metric Set TauCeti TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ManifoldWeakWhitney

/-!
## Section 1: Direction blowup, polar transitions, blown-up shell & product shell
-/

section DirectionBlowupShell

open ExoticS4.Annular
open ExoticS4.Annular.BlownUpShell

section BlowupGeometry

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scaling a unit vector by a positive scalar leaves its unit direction unchanged
(F l.386–390). -/
theorem unitDirection_smul_pos {r : ℝ} (hr : 0 < r) (u : sphere (0 : V) 1) :
    unitDirection (r • (u : V)) (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)) = u := by
  apply Subtype.ext
  have hu : ‖(u : V)‖ = 1 := by simp
  simp [unitDirection, norm_smul, Real.norm_of_nonneg hr.le, hu, smul_smul, hr.ne']

/-- Scaling a nonzero vector by a positive scalar preserves its unit direction. -/
theorem unitDirection_smul_pos_vec {r : ℝ} (hr : 0 < r) {v : V} (hv : v ≠ 0) :
    unitDirection (r • v) (smul_ne_zero hr.ne' hv) = unitDirection v hv := by
  apply Subtype.ext
  simp only [unitDirection, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- Negating a nonzero vector negates its unit direction on the unit sphere. -/
theorem unitDirection_neg {v : V} (hv : v ≠ 0) :
    (unitDirection (-v) (neg_ne_zero.mpr hv) : V) = -(unitDirection v hv : V) := by
  simp [unitDirection]

/-- A linear isometry commutes with `unitDirection` on nonzero vectors. -/
theorem unitDirection_linearIsometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V →ₗᵢ[ℝ] W) {v : V} (hv : v ≠ 0) :
    (unitDirection (A v) (A.injective.ne_iff' A.map_zero |>.mpr hv) : W) =
      A (unitDirection v hv : V) := by
  simp [unitDirection, A.norm_map]

/-- On the complement of the centres, `offCentres` agrees with `blowdown`. -/
theorem blowdown_offCentres {c : ι → V} (z : {z : DirectionBlowup c // z.val.1 ∉ range c}) :
    DirectionBlowup.blowdown z.val = (DirectionBlowup.offCentres z).val := rfl

/-- Blowing down the inverse of `offCentres` recovers the spatial point. -/
theorem blowdown_offCentres_symm {c : ι → V} (x : {x : V // x ∉ range c}) :
    DirectionBlowup.blowdown (DirectionBlowup.offCentres (c := c) |>.symm x).val = x.val := rfl

/-- The exceptional sphere over centre `i` projects constantly to `c i` under `blowdown`. -/
theorem blowdown_exceptionalSphere_symm {c : ι → V} (hc : Injective c) (i : ι)
    (u : sphere (0 : V) 1) :
    DirectionBlowup.blowdown ((DirectionBlowup.exceptionalSphere hc i).symm u).val = c i := rfl

/-- Evaluating the `i`-th direction coordinate on the exceptional sphere over `i`
recovers the sphere point itself. -/
theorem exceptionalSphere_symm_dir {c : ι → V} (hc : Injective c) (i : ι)
    (u : sphere (0 : V) 1) :
    ((DirectionBlowup.exceptionalSphere hc i).symm u).val.val.2 i = u :=
  (DirectionBlowup.exceptionalSphere hc i).apply_symm_apply u

/-- Blowing down the radial chart reproduces Euclidean polar coordinates around `c i`
(F l.388–393). -/
theorem blowdown_radialHomeomorph_symm {c : ι → V} (i : ι) {b : ℝ}
    (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j)) (p : Ico (0 : ℝ) b × sphere (0 : V) 1) :
    DirectionBlowup.blowdown ((DirectionBlowup.radialHomeomorph i hsep).symm p).val =
      c i + p.1.val • p.2.val := rfl

/-- The radial coordinate of `radialHomeomorph` is the Euclidean distance to `c i`. -/
theorem radialHomeomorph_radius_eq_dist {c : ι → V} (i : ι) {b : ℝ}
    (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j))
    (z : {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b}) :
    ((DirectionBlowup.radialHomeomorph i hsep) z).1.val = dist z.val.val.1 (c i) := by
  simp [DirectionBlowup.radialHomeomorph, dist_eq_norm]

/-- In the radial chart around `c i`, radius zero characterizes the exceptional fiber
above `c i`. -/
theorem radialHomeomorph_radius_eq_zero_iff {c : ι → V} (i : ι) {b : ℝ}
    (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j))
    (z : {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b}) :
    ((DirectionBlowup.radialHomeomorph i hsep) z).1.val = 0 ↔ z.val.val.1 = c i := by
  rw [radialHomeomorph_radius_eq_dist, dist_eq_zero]

/-- Cross-chart compatibility at radius zero: the `r = 0` face of `radialHomeomorph`
coincides pointwise in `DirectionBlowup c` with `exceptionalSphere` (F l.388–393). -/
theorem radialHomeomorph_zero_eq_exceptionalSphere {c : ι → V} (hc : Injective c) (i : ι) {b : ℝ}
    (hb : 0 < b) (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j)) (u : sphere (0 : V) 1) :
    ((DirectionBlowup.radialHomeomorph i hsep).symm (⟨0, ⟨le_rfl, hb⟩⟩, u)).val =
      ((DirectionBlowup.exceptionalSphere hc i).symm u).val := by
  apply Subtype.ext
  refine Prod.ext (by simp [DirectionBlowup.radialHomeomorph, DirectionBlowup.exceptionalSphere])
    (funext fun j => ?_)
  by_cases h : j = i
  · subst j
    simp [DirectionBlowup.radialHomeomorph, DirectionBlowup.exceptionalSphere]
  · simp [DirectionBlowup.radialHomeomorph, DirectionBlowup.exceptionalSphere, h]

/-- Cross-chart compatibility at positive radius: for `0 < r < b`, the point `c i + r • u`
avoids every centre, and `radialHomeomorph.symm` coincides with `offCentres.symm`
(F l.386–393). -/
theorem radialHomeomorph_pos_eq_offCentres {c : ι → V} (i : ι) {b : ℝ}
    (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j)) {r : ℝ} (hr0 : 0 < r) (hrb : r < b)
    (u : sphere (0 : V) 1) :
    ∃ hmem : c i + r • (u : V) ∉ range c,
      ((DirectionBlowup.radialHomeomorph i hsep).symm (⟨r, ⟨hr0.le, hrb⟩⟩, u)).val =
        (DirectionBlowup.offCentres.symm ⟨c i + r • (u : V), hmem⟩).val := by
  have hu : ‖(u : V)‖ = 1 := by simp
  have hmem : c i + r • (u : V) ∉ range c := by
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst j
      have hru : r • (u : V) = 0 := by simpa using congrArg (· - c i) hj.symm
      exact smul_ne_zero hr0.ne' (ne_zero_of_mem_unit_sphere u) hru
    · have hdist : dist (c i) (c j) < b := by
        rw [hj, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hr0.le, hu, mul_one]
        exact hrb
      exact (not_lt_of_ge (hsep j hji)) hdist
  refine ⟨hmem, ?_⟩
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  exact ((DirectionBlowup.radialHomeomorph i hsep).symm (⟨r, ⟨hr0.le, hrb⟩⟩, u)).val.direction_eq
    j (fun he => hmem ⟨j, he.symm⟩)

/-- Spatial translation acts naturally on `DirectionBlowup` by shifting all centres while
leaving every direction coordinate invariant (F l.386–390). -/
def directionBlowupTranslate (c : ι → V) (v : V) :
    DirectionBlowup c ≃ₜ DirectionBlowup (fun i => c i + v) where
  toFun z := ⟨(z.val.1 + v, z.val.2), fun i => by
    simpa only [add_sub_add_right_eq_sub] using z.property i⟩
  invFun z := ⟨(z.val.1 - v, z.val.2), fun i => by
    have h := z.property i
    simpa only [sub_add_eq_sub_sub, sub_right_comm] using h⟩
  left_inv z := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv z := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).add continuous_const |>.prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).sub continuous_const |>.prodMk
    (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

/-- Translation of `DirectionBlowup` commutes with `blowdown`. -/
theorem blowdown_directionBlowupTranslate (c : ι → V) (v : V) (z : DirectionBlowup c) :
    DirectionBlowup.blowdown (directionBlowupTranslate c v z) =
      DirectionBlowup.blowdown z + v := rfl

/-- A linear isometry equivalence acts naturally on `DirectionBlowup`, transforming both
spatial points and every direction sphere by the isometry (F l.386–390). -/
def directionBlowupIsometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ι → V) (A : V ≃ₗᵢ[ℝ] W) :
    DirectionBlowup c ≃ₜ DirectionBlowup (fun i => A (c i)) where
  toFun z := ⟨(A z.val.1, fun i => ⟨A (z.val.2 i : V), by simp⟩), fun i => by
    change A z.val.1 - A (c i) = ‖A z.val.1 - A (c i)‖ • A (z.val.2 i : V)
    rw [← map_sub, A.norm_map, ← map_smul]
    exact congrArg A (z.property i)⟩
  invFun z := ⟨(A.symm z.val.1, fun i => ⟨A.symm (z.val.2 i : W), by simp⟩), fun i => by
    change A.symm z.val.1 - c i = ‖A.symm z.val.1 - c i‖ • A.symm (z.val.2 i : W)
    have h := z.property i
    have hsub : z.val.1 - A (c i) = A (A.symm z.val.1 - c i) := by simp
    rw [hsub, A.norm_map] at h
    simpa [map_smul] using congrArg A.symm h⟩
  left_inv z := Subtype.ext (Prod.ext (A.symm_apply_apply _) (funext fun i =>
    Subtype.ext (A.symm_apply_apply _)))
  right_inv z := Subtype.ext (Prod.ext (A.apply_symm_apply _) (funext fun i =>
    Subtype.ext (A.apply_symm_apply _)))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun z : DirectionBlowup c => A z.val.1) :=
      A.continuous.comp (continuous_fst.comp continuous_subtypeVal)
    have h2 : Continuous (fun z : DirectionBlowup c =>
        fun i => (⟨A (z.val.2 i : V), by simp⟩ : sphere (0 : W) 1)) :=
      continuous_pi fun i => (A.continuous.comp (continuous_subtypeVal.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _
    exact h1.prodMk h2
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun z : DirectionBlowup (fun i => A (c i)) => A.symm z.val.1) :=
      A.symm.continuous.comp (continuous_fst.comp continuous_subtypeVal)
    have h2 : Continuous (fun z : DirectionBlowup (fun i => A (c i)) =>
        fun i => (⟨A.symm (z.val.2 i : W), by simp⟩ : sphere (0 : V) 1)) :=
      continuous_pi fun i => (A.symm.continuous.comp (continuous_subtypeVal.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)))).subtype_mk _
    exact h1.prodMk h2

/-- Linear isometry action on `DirectionBlowup` commutes with `blowdown`. -/
theorem blowdown_directionBlowupIsometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : ι → V) (A : V ≃ₗᵢ[ℝ] W) (z : DirectionBlowup c) :
    DirectionBlowup.blowdown (directionBlowupIsometry c A z) =
      A (DirectionBlowup.blowdown z) := rfl

end BlowupGeometry

section BlowupTransitionBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The divided displacement of any continuous affine map `x ↦ v + L x` is constantly `L u`
at every signed radius, including `r = 0` (F l.387–390). -/
theorem radialSecant_affine (v : F) (L : E →L[ℝ] F) (c : E) (r : ℝ) (u : E) :
    radialSecant (fun x => v + L x) c r u = L u := by
  have hd : HasFDerivAt (fun x => v + L x) L c := by
    have h : HasFDerivAt (fun x => v + L x) ((0 : E →L[ℝ] F) + L) c :=
      (hasFDerivAt_const v c).add (L.hasFDerivAt (x := c))
    simpa only [zero_add] using h
  by_cases hr : r = 0
  · subst hr
    simp [radialSecant, hd.fderiv]
  · simp [radialSecant, hr, map_add, map_smul, add_sub_add_left_eq_sub, smul_smul]

/-- Explicit polar transition formula for a continuous affine map `x ↦ v + L x`. -/
theorem polarChange_affine (v : F) (L : E →L[ℝ] F) (c : E) (r : ℝ) (u : E) :
    polarChange (fun x => v + L x) (c, r, u) =
      (v + L c, r * ‖L u‖, ‖L u‖⁻¹ • L u) := by
  simp [polarChange, radialSecant_affine]

/-- An affine linear isometry preserves signed radius identically and rotates every unit
direction by the linear isometry (F l.388–390). -/
theorem polarChange_affine_isometry (v : F) (A : E →ₗᵢ[ℝ] F) (c : E) (r : ℝ) {u : E}
    (hu : ‖u‖ = 1) :
    polarChange (fun x => v + A x) (c, r, u) = (v + A c, r, A u) := by
  have h := polarChange_affine v A.toContinuousLinearMap c r u
  simpa [A.norm_map, hu] using h

/-- Whenever the radial secant does not vanish, the angular output of `polarChange` is a unit
vector coinciding with `DirectionBlowup.unitDirection` (bridging `BlowupTransition` and
`DirectionBlowup`, F l.387–390). -/
theorem polarChange_dir_eq_unitDirection (f : E → F) (c : E) (r : ℝ) (u : E)
    (hv : radialSecant f c r u ≠ 0) :
    (polarChange f (c, r, u)).2.2 = (unitDirection (radialSecant f c r u) hv : F) := rfl

/-- Nonvanishing radial secant implies unit norm of the output direction of `polarChange`. -/
theorem polarChange_dir_norm (f : E → F) (c : E) (r : ℝ) (u : E)
    (hv : radialSecant f c r u ≠ 0) :
    ‖(polarChange f (c, r, u)).2.2‖ = 1 := by
  have hn : ‖radialSecant f c r u‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp [polarChange, norm_smul, hn]

/-- Nonvanishing radial secant preserves the nonnegative half-line `0 ≤ r` under `polarChange`
(F l.388–390). -/
theorem polarChange_radius_nonneg_iff (f : E → F) (c : E) (r : ℝ) (u : E)
    (hv : radialSecant f c r u ≠ 0) :
    0 ≤ (polarChange f (c, r, u)).2.1 ↔ 0 ≤ r :=
  mul_nonneg_iff_of_pos_right (norm_pos_iff.mpr hv)

/-- Nonvanishing radial secant preserves the exceptional face `r = 0` under `polarChange`
(F l.388–390). -/
theorem polarChange_radius_eq_zero_iff (f : E → F) (c : E) (r : ℝ) (u : E)
    (hv : radialSecant f c r u ≠ 0) :
    (polarChange f (c, r, u)).2.1 = 0 ↔ r = 0 := by
  simp [polarChange, norm_ne_zero_iff.mpr hv]

/-- Symmetric right-inverse law for `polarChange` on the target of an `OpenPartialHomeomorph`
(F l.388–393). -/
theorem polarChange_right_inv (e : OpenPartialHomeomorph E F) {c u : F} {r : ℝ}
    (hc : c ∈ e.target) (he : c + r • u ∈ e.target) (hu : ‖u‖ = 1)
    (hf : DifferentiableAt ℝ e.symm c) (hg : DifferentiableAt ℝ e (e.symm c)) :
    polarChange e (polarChange e.symm (c, r, u)) = (c, r, u) :=
  polarChange_left_inv e.symm hc he hu hf hg

/-- Cross-leaf compatibility between `DirectionBlowup.radialHomeomorph` and
`BlowupTransition.polarChange`: blowing down a radial chart point and applying `f` matches
blowing down its `polarChange` image (F l.388–393). -/
theorem polarChange_blowdown_radialHomeomorph {ι : Type*} {c : ι → E} (i : ι) {b : ℝ}
    (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j)) (f : E → F)
    (p : Ico (0 : ℝ) b × sphere (0 : E) 1) :
    (polarChange f (c i, p.1.val, p.2.val)).1 +
        (polarChange f (c i, p.1.val, p.2.val)).2.1 •
          (polarChange f (c i, p.1.val, p.2.val)).2.2 =
      f (DirectionBlowup.blowdown ((DirectionBlowup.radialHomeomorph i hsep).symm p).val) :=
  polarChange_blowdown f (c i) p.1.val p.2.val

end BlowupTransitionBridge

section BlownUpProductShellBridge

/-- `moveRadius` sends the closed shell `[a, b]` onto `[d, b]` (F l.388–398). -/
theorem moveRadius_image_Icc {a b d : ℝ} (hd : d ≤ a) (hab : a < b) :
    moveRadius a b d '' Icc a b = Icc d b := by
  have hcont : Continuous (moveRadius a b d) := by unfold moveRadius; fun_prop
  simpa only [moveRadius_inner hab, moveRadius_outer hab le_rfl] using
    hcont.image_Icc_of_strictMono (a := a) (b := b) (strictMono_moveRadius hd hab)

/-- Opening the inner wall all the way to `d = 0` reaches the blowup boundary at `r = a`
while fixing all radii `r ≥ b` (F l.388–393). -/
theorem moveRadius_to_zero_walls {a b : ℝ} (hab : a < b) :
    moveRadius a b 0 a = 0 ∧ ∀ r, b ≤ r → moveRadius a b 0 r = r :=
  ⟨moveRadius_inner hab 0, fun _ hr => moveRadius_outer hab hr 0⟩

/-- The first coordinate of `shellHomeomorph` preserves the remaining inner-wall parameter. -/
theorem shellHomeomorph_fst {a b : ℝ} (hab : a < b) (p : Icc 0 a × Icc a b) :
    (shellHomeomorph hab p).val.1 = p.1.val := rfl

/-- The second coordinate of `shellHomeomorph` evaluates `moveRadius`. -/
theorem shellHomeomorph_snd {a b : ℝ} (hab : a < b) (p : Icc 0 a × Icc a b) :
    (shellHomeomorph hab p).val.2 = moveRadius a b p.1.val p.2.val := rfl

/-- At the initial parameter `d = a`, `shellHomeomorph` acts as the identity on `[a, b]`. -/
theorem shellHomeomorph_start_slice {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (r : Icc a b) :
    (shellHomeomorph hab (⟨a, ⟨ha, le_rfl⟩⟩, r)).val = (a, r.val) :=
  Prod.ext rfl (moveRadius_start a b r.val)

/-- On the inner wall `r = a`, `shellHomeomorph` sends every parameter `d ∈ [0, a]` to the
diagonal `(d, d)`. -/
theorem shellHomeomorph_inner_face {a b : ℝ} (hab : a < b) (d : Icc 0 a) :
    (shellHomeomorph hab (d, ⟨a, ⟨le_rfl, hab.le⟩⟩)).val = (d.val, d.val) :=
  Prod.ext rfl (moveRadius_inner hab d.val)

/-- At `d = 0` and `r = a`, `shellHomeomorph` reaches the corner `(0, 0)` on the exceptional
face. -/
theorem shellHomeomorph_zero_corner {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (shellHomeomorph hab (⟨0, ⟨le_rfl, ha⟩⟩, ⟨a, ⟨le_rfl, hab.le⟩⟩)).val = (0, 0) :=
  shellHomeomorph_inner_face hab ⟨0, ⟨le_rfl, ha⟩⟩

/-- On the outer wall `r = b`, `shellHomeomorph` fixes the radial coordinate at `b` for every
remaining inner radius `d ∈ [0, a]`. -/
theorem shellHomeomorph_outer_face {a b : ℝ} (hab : a < b) (d : Icc 0 a) :
    (shellHomeomorph hab (d, ⟨b, ⟨hab.le, le_rfl⟩⟩)).val = (d.val, b) :=
  Prod.ext rfl (moveRadius_outer hab le_rfl d.val)

/-- Direct formula linking `ProductShell.productRadius` to `BlownUpShell.moveRadius`
(F l.388–393). -/
theorem productRadius_eq_moveRadius {a c b d : ℝ} (hd : d ≤ a) (hcb : c < b) (r : ℝ) :
    productRadius hd hcb r = moveRadius c b (c - (a - d)) r :=
  radiusDiffeomorph_apply (by linarith) hcb r

/-- When `d = a`, `productRadius` is globally the identity on `ℝ`. -/
theorem productRadius_start {a c b : ℝ} (hcb : c < b) (r : ℝ) :
    productRadius (le_refl a) hcb r = r := by
  rw [productRadius_eq_moveRadius, sub_self, sub_zero, moveRadius_start]

/-- For `a ≤ c < b` and `d ≤ a`, `productRadius` moves the marked wall `a` precisely to `d`. -/
theorem productRadius_wall {a c b d : ℝ} (hd : d ≤ a) (hac : a ≤ c) (hcb : c < b) :
    productRadius hd hcb a = d := by
  rw [productRadius_inner hd hcb hac]
  ring

/-- `productRadius` is strictly monotone on the entire doubled radius line `ℝ`. -/
theorem strictMono_productRadius {a c b d : ℝ} (hd : d ≤ a) (hcb : c < b) :
    StrictMono (productRadius hd hcb) := by
  intro x y hxy
  rw [productRadius_eq_moveRadius, productRadius_eq_moveRadius]
  exact strictMono_moveRadius (by linarith) hcb hxy

/-- `productRadius` maps `[a, b]` onto `[d, b]` whenever `d ≤ a ≤ c < b`. -/
theorem productRadius_image_Icc {a c b d : ℝ} (hd : d ≤ a) (hac : a ≤ c) (hcb : c < b) :
    productRadius hd hcb '' Icc a b = Icc d b := by
  have hcont : Continuous (productRadius hd hcb) := (productRadius hd hcb).continuous
  simpa only [productRadius_wall hd hac hcb, productRadius_outer hd hcb le_rfl] using
    hcont.image_Icc_of_strictMono (a := a) (b := b) (strictMono_productRadius hd hcb)

/-- The inverse of `productRadius` fixes every point at or beyond the outer wall `b`. -/
theorem productRadius_symm_outer {a c b d r : ℝ} (hd : d ≤ a) (hcb : c < b) (hr : b ≤ r) :
    (productRadius hd hcb).symm r = r := by
  apply (productRadius hd hcb).injective
  change productRadius hd hcb ((productRadius hd hcb).symm r) = productRadius hd hcb r
  rw [(productRadius hd hcb).apply_symm_apply, productRadius_outer hd hcb hr]

/-- The inverse of `productRadius` translates by `+(a - d)` throughout the shifted inner
collar `r ≤ c - (a - d)`. -/
theorem productRadius_symm_inner {a c b d r : ℝ} (hd : d ≤ a) (hcb : c < b)
    (hr : r ≤ c - (a - d)) :
    (productRadius hd hcb).symm r = r + (a - d) := by
  apply (productRadius hd hcb).injective
  change productRadius hd hcb ((productRadius hd hcb).symm r) = productRadius hd hcb (r + (a - d))
  rw [(productRadius hd hcb).apply_symm_apply, productRadius_inner hd hcb (by linarith)]
  ring

/-- The inverse of `productRadius` carries the shifted product ray `d + t` back to `a + t`
on a neighborhood of `0` (F l.388–393). -/
theorem productRadius_symm_ray {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b) :
    ∀ᶠ t : ℝ in 𝓝 0, (productRadius hd hcb).symm (d + t) = a + t := by
  filter_upwards [gt_mem_nhds (sub_pos.mpr hac)] with t ht
  rw [productRadius_symm_inner hd hcb (by linarith)]
  ring

/-- Smoothness of `productRadius` jointly in all wall parameters and the radial coordinate. -/
theorem contDiffAt_productRadius {a c b d r : ℝ} (hcb : c < b) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => moveRadius p.2.1 p.2.2.1 (p.2.1 - (p.1 - p.2.2.2.1)) p.2.2.2.2)
      (a, c, b, d, r) := by
  have h1 : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
        (p.2.1, p.2.2.1, p.2.1 - (p.1 - p.2.2.2.1), p.2.2.2.2))
      (a, c, b, d, r) := by fun_prop
  exact (contDiffAt_moveRadius (a := c) (b := b) (d := c - (a - d)) (r := r) hcb).comp
    (a, c, b, d, r) h1

/-- Cross-leaf bridge between `ProductShell.jetShear` and `BlowupTransition.polarChange`:
at radius zero, `jetShear` fixes every unit direction on the exceptional sphere because its
first derivative at `0` is the identity (F l.388–390). -/
theorem polarChange_jetShear_zero (u : ℝ × ℝ × ℝ) (hu : ‖u‖ = 1) :
    polarChange jetShear (0, 0, u) = (0, 0, u) := by
  have h0 : jetShear (0 : ℝ × ℝ × ℝ) = 0 := by
    change ((0 : ℝ), (0 : ℝ) + (0 : ℝ) ^ 2, (0 : ℝ)) = (0, 0, 0)
    simp
  have hf : fderiv ℝ jetShear (0 : ℝ × ℝ × ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    jetShear_hasFDerivAt.fderiv
  simp [polarChange_zero, h0, hf, hu]

/-- Cross-leaf bridge between `ProductShell.jetShear` and `BlowupTransition.radialSecant`:
for every radius `r`, the divided displacement of `jetShear` along the first axis `(1, 0, 0)`
is `(1, r, 0)`, which equals `(1, 0, 0)` if and only if `r = 0` (F l.388–390). -/
theorem radialSecant_jetShear_axis (r : ℝ) :
    radialSecant jetShear (0 : ℝ × ℝ × ℝ) r (1, 0, 0) = (1, r, 0) := by
  have hf : fderiv ℝ jetShear (0 : ℝ × ℝ × ℝ) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    jetShear_hasFDerivAt.fderiv
  have hjs : ∀ p : ℝ × ℝ × ℝ, jetShear p = (p.1, p.2.1 + p.1 ^ 2, p.2.2) := fun _ => rfl
  by_cases hr : r = 0
  · subst hr
    simp [radialSecant, hf]
  · simp only [radialSecant, ite_eq_right hr, zero_add, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero, hjs]
    ext <;> simp [hr, sq]

/-- Consequently, even though `jetShear` fixes the entire exceptional sphere at `r = 0`, at
every positive radius `r > 0` its `polarChange` strictly deflects the straight radial ray
`(1, 0, 0)` (F l.388–390). -/
theorem polarChange_jetShear_deflects_axis {r : ℝ} (hr : 0 < r) :
    (polarChange jetShear (0, r, (1, 0, 0))).2.2 ≠ (1, 0, 0) := by
  intro heq
  have hsec := radialSecant_jetShear_axis r
  have hv : radialSecant jetShear (0 : ℝ × ℝ × ℝ) r (1, 0, 0) ≠ 0 := by
    rw [hsec]
    intro h0
    exact one_ne_zero (congrArg Prod.fst h0)
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) heq
  simp only [polarChange, hsec, Prod.smul_mk, smul_eq_mul, mul_zero] at h2
  have hpos : 0 < ‖((1 : ℝ), r, (0 : ℝ))‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hsec ▸ hv))
  exact (mul_pos hpos hr).ne' h2

end BlownUpProductShellBridge

section Section1Package

/-- **Pillar 1 (`DirectionBlowupShellPackage`):**
Unifies `DirectionBlowup`, `BlowupTransition`, `BlownUpShell`, and `ProductShell` for a
separated finite/indexed collection of centres `c : ι → V` in a normed space `V` around a
distinguished centre `i` with radial shell parameters `0 ≤ d ≤ a < c' < b` (F l.385–398). -/
structure DirectionBlowupShellPackage
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ι → V) (i : ι) (a c' b d : ℝ) where
  /-- The global blowdown map `DirectionBlowup c → V`. -/
  blowdown : C(DirectionBlowup c, V)
  /-- Homeomorphism away from all centres. -/
  offCentres : {z : DirectionBlowup c // z.val.1 ∉ range c} ≃ₜ {x : V // x ∉ range c}
  /-- Homeomorphism of the exceptional sphere above centre `i`. -/
  exceptional : {z : DirectionBlowup c // z.val.1 = c i} ≃ₜ sphere (0 : V) 1
  /-- Radial product chart `[0, b) × S(V)` around centre `i`. -/
  radialChart : {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b} ≃ₜ
    Ico (0 : ℝ) b × sphere (0 : V) 1
  /-- Compatibility of the radial chart at `r = 0` with the exceptional sphere. -/
  zero_face_compat : ∀ u : sphere (0 : V) 1,
    ∃ h0 : (0 : ℝ) ∈ Ico 0 b,
      (radialChart.symm (⟨0, h0⟩, u)).val = (exceptional.symm u).val
  /-- Blowdown compatibility with `polarChange` for arbitrary ambient maps `f : V → V`. -/
  polarChange_compat : ∀ (f : V → V) (p : Ico (0 : ℝ) b × sphere (0 : V) 1),
    (polarChange f (c i, p.1.val, p.2.val)).1 +
        (polarChange f (c i, p.1.val, p.2.val)).2.1 •
          (polarChange f (c i, p.1.val, p.2.val)).2.2 =
      f (blowdown (radialChart.symm p).val)
  /-- Shell family homeomorphism over all intermediate inner radii `[0, a]`. -/
  shellFamily : Icc 0 a × Icc a b ≃ₜ {p : ℝ × ℝ // p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc p.1 b}
  /-- Product-germ radial diffeomorphism moving the wall `a` to `d` while translating up to `c'`
  and fixing `[b, ∞)`. -/
  productWallDiffeo : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ
  /-- Exact collar translation of `productWallDiffeo` on `r ≤ c'`. -/
  productWall_inner : ∀ r ≤ c', productWallDiffeo r = r - (a - d)
  /-- Exact outer-wall fixation of `productWallDiffeo` on `b ≤ r`. -/
  productWall_outer : ∀ r, b ≤ r → productWallDiffeo r = r
  /-- Exact ray germ transport `a + t ↦ d + t` near `t = 0`. -/
  productWall_ray : ∀ᶠ t : ℝ in 𝓝 0, productWallDiffeo (a + t) = d + t
  /-- Obstruction witness: `jetShear` fixes the exceptional sphere at `r = 0` yet deflects
  positive radial rays. -/
  jetShear_dichotomy :
    (∀ u : ℝ × ℝ × ℝ, ‖u‖ = 1 → polarChange jetShear (0, 0, u) = (0, 0, u)) ∧
    (∀ r : ℝ, 0 < r → (polarChange jetShear (0, r, (1, 0, 0))).2.2 ≠ (1, 0, 0))

/-- Construct `DirectionBlowupShellPackage` from centre injectivity, clearance `b`, and
nested wall inequalities `d ≤ a < c' < b` with `0 < b` (F l.385–398). -/
def mkDirectionBlowupShellPackage
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ι → V) (hc : Injective c) (i : ι) {a c' b d : ℝ}
    (hb : 0 < b) (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j))
    (hd : d ≤ a) (hac : a < c') (hcb : c' < b) :
    DirectionBlowupShellPackage c i a c' b d where
  blowdown := DirectionBlowup.blowdown
  offCentres := DirectionBlowup.offCentres
  exceptional := DirectionBlowup.exceptionalSphere hc i
  radialChart := DirectionBlowup.radialHomeomorph i hsep
  zero_face_compat u := ⟨⟨le_rfl, hb⟩,
    radialHomeomorph_zero_eq_exceptionalSphere hc i hb hsep u⟩
  polarChange_compat f p := polarChange_blowdown_radialHomeomorph i hsep f p
  shellFamily := shellHomeomorph (hac.trans hcb)
  productWallDiffeo := productRadius hd hcb
  productWall_inner _ hr := productRadius_inner hd hcb hr
  productWall_outer _ hr := productRadius_outer hd hcb hr
  productWall_ray := productRadius_ray hd hac hcb
  jetShear_dichotomy :=
    ⟨polarChange_jetShear_zero, fun _ hr => polarChange_jetShear_deflects_axis hr⟩

end Section1Package

end DirectionBlowupShell

/-!
## Section 2: Framed exterior & product-germ exterior transport
-/

section FramedProductGermTransport

open ExoticS4.Annular

section FramedExteriorFunctoriality

variable {H K M N N' N'' V : Type*} [TopologicalSpace H] [TopologicalSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {I : ModelWithCorners ℝ ℝ H} {J : ModelWithCorners ℝ V K}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [TopologicalSpace N'] [ChartedSpace K N'] [IsManifold J ∞ N']
  [TopologicalSpace N''] [ChartedSpace K N''] [IsManifold J ∞ N'']

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Two tangent representatives determine the same normal class iff their difference lies in the
tangent line of the curve (F l.317–320, 382). -/
theorem normalClass_eq_iff_sub_mem (f : M → N) (x : M) {v w : TangentBundle J N}
    (hv : v.proj = f x) (hw : w.proj = f x) :
    normalClass I f x v hv = normalClass I f x w hw ↔
      (hv ▸ v.snd) - (hw ▸ w.snd) ∈ curveTangent I J f x :=
  Submodule.Quotient.eq (curveTangent I J f x)

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Source reparametrization by a diffeomorphism preserves the tangent line of a smooth curve
(F l.317–324). -/
theorem curveTangent_comp_diffeomorph (g : M → N) (d : M ≃ₘ⟮I, I⟯ M) (x : M)
    (hg : MDifferentiableAt I J g (d x)) :
    curveTangent I J (g ∘ d) x = curveTangent I J g (d x) := by
  unfold curveTangent
  rw [mfderiv_comp x hg (d.mdifferentiable (by simp) x)]
  ext v
  simp only [LinearMap.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨mfderiv I I d x w, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨mfderiv I I d.symm (d x) w, ?_⟩
    have hcomp : (mfderiv I I d x).comp (mfderiv I I d.symm (d x)) =
        ContinuousLinearMap.id ℝ (TangentSpace I (d x)) := by
      have hid : ⇑d ∘ ⇑d.symm = id := funext d.apply_symm_apply
      have hc := mfderiv_comp (d x) (d.mdifferentiable (by simp) (d.symm (d x)))
        (d.symm.mdifferentiable (by simp) (d x))
      rw [d.symm_apply_apply] at hc
      rw [← hc, hid, mfderiv_id]
    have hval : mfderiv I I d x (mfderiv I I d.symm (d x) w) = w :=
      DFunLike.congr_fun hcomp w
    change mfderiv I J g (d x) (mfderiv I I d x (mfderiv I I d.symm (d x) w)) =
      mfderiv I J g (d x) w
    rw [hval]

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Normal classes are invariant under precomposing the base curve by a source diffeomorphism
(F l.317–324). -/
theorem normalClass_comp_diffeomorph {f g : M → N} (d : M ≃ₘ⟮I, I⟯ M)
    (hfg : f = g ∘ d) (hg : ∀ x, MDifferentiableAt I J g x)
    (x : M) {v w : TangentBundle J N}
    (hv : v.proj = f x) (hw : w.proj = f x) :
    normalClass I f x v hv = normalClass I f x w hw ↔
      normalClass I g (d x) v (hv.trans (congrFun hfg x)) =
        normalClass I g (d x) w (hw.trans (congrFun hfg x)) := by
  subst hfg
  simp only [normalClass_eq_iff_sub_mem, curveTangent_comp_diffeomorph g d x (hg (d x))]

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- Transporting an equality of normal classes along an equality of source points. -/
theorem normalClass_eq_of_eq_point {g : M → N} {x₁ x₂ : M} (hx : x₁ = x₂)
    {v w : TangentBundle J N} (hv₁ : v.proj = g x₁) (hw₁ : w.proj = g x₁)
    (hv₂ : v.proj = g x₂) (hw₂ : w.proj = g x₂)
    (h : normalClass I g x₁ v hv₁ = normalClass I g x₁ w hw₁) :
    normalClass I g x₂ v hv₂ = normalClass I g x₂ w hw₂ := by
  subst hx
  exact h

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Reflexivity of `SameGeometricExterior` via the identity source diffeomorphism
(F l.317–324). -/
theorem sameGeometricExterior_refl {ι : Type*} {source : SourceCollars I M ι}
    {target : TargetCollars J N ι} {R S : Set N}
    (f : FramedExterior source target R S) :
    SameGeometricExterior f f :=
  ⟨Diffeomorph.refl I M ∞, fun _ => ⟨rfl, fun _ => rfl⟩⟩

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Symmetry of `SameGeometricExterior` via the inverse source diffeomorphism and tangent-line
invariance under reparametrization (F l.317–324). -/
theorem sameGeometricExterior_symm {ι : Type*} {source : SourceCollars I M ι}
    {target : TargetCollars J N ι} {R S : Set N}
    {f g : FramedExterior source target R S} (hfg : SameGeometricExterior f g) :
    SameGeometricExterior g f := by
  obtain ⟨d, hd⟩ := hfg
  have hfn : ⇑f.val.1 = ⇑g.val.1 ∘ ⇑d := funext fun x => (hd x).choose.symm
  refine ⟨d.symm, fun y => ?_⟩
  have he : f.val.1 (d.symm y) = g.val.1 y := by
    simpa only [d.apply_symm_apply] using (hd (d.symm y)).choose.symm
  refine ⟨he, fun j => ?_⟩
  have horig := (hd (d.symm y)).choose_spec j
  have htr := ((normalClass_comp_diffeomorph (I := I) d hfn
    (fun _ => g.val.1.mdifferentiableAt) (d.symm y) _ _).mp horig).symm
  have hpt := normalClass_eq_of_eq_point (I := I) (g := g.val.1) (d.apply_symm_apply y)
    _ _ ((g.property.1.2.choose j (d (d.symm y))).trans (congrArg g.val.1 (d.apply_symm_apply y)))
    ((f.property.1.2.choose j (d.symm y)).trans he) htr
  exact (normalClass_congr (I := I) g.val.1 y (g.val.2 j y)
    (congrArg (g.val.2 j) (d.apply_symm_apply y).symm) _ _).trans hpt

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Transitivity of `SameGeometricExterior` via composition of source diffeomorphisms
(F l.317–324). -/
theorem sameGeometricExterior_trans {ι : Type*} {source : SourceCollars I M ι}
    {target : TargetCollars J N ι} {R S : Set N}
    {f g h : FramedExterior source target R S}
    (hfg : SameGeometricExterior f g) (hgh : SameGeometricExterior g h) :
    SameGeometricExterior f h := by
  obtain ⟨d₁, hd₁⟩ := hfg
  obtain ⟨d₂, hd₂⟩ := hgh
  have hfn : ⇑f.val.1 = ⇑g.val.1 ∘ ⇑d₁ := funext fun x => (hd₁ x).choose.symm
  refine ⟨d₁.trans d₂, fun x => ?_⟩
  have he1 : g.val.1 (d₁ x) = f.val.1 x := (hd₁ x).choose
  have he2 : h.val.1 (d₂ (d₁ x)) = g.val.1 (d₁ x) := (hd₂ (d₁ x)).choose
  refine ⟨he2.trans he1, fun j => ?_⟩
  have h1 := (normalClass_comp_diffeomorph (I := I) d₁ hfn
    (fun _ => g.val.1.mdifferentiableAt) x _ _).mp ((hd₁ x).choose_spec j)
  have h2 := (hd₂ (d₁ x)).choose_spec j
  exact (normalClass_comp_diffeomorph (I := I) d₁ hfn
    (fun _ => g.val.1.mdifferentiableAt) x _ _).mpr (h1.trans h2)

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The identity diffeomorphism induces the identity linear equivalence on normal quotients. -/
theorem curveNormalEquiv_refl (f : M → N) (x : M)
    (v : TangentSpace J (f x) ⧸ curveTangent I J f x) :
    curveNormalEquiv (I := I) (Diffeomorph.refl J N ∞) f x v = v := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    change (curveTangent I J (id ∘ f) x).mkQ
      ((Diffeomorph.refl J N ∞).mfderivToContinuousLinearEquiv (by simp) (f x) w) = _
    rw [(Diffeomorph.refl J N ∞).mfderivToContinuousLinearEquiv_apply]
    change (curveTangent I J f x).mkQ (mfderiv J J id (f x) w) = _
    rw [mfderiv_id]
    rfl

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M]
  [IsManifold J ∞ N] [IsManifold J ∞ N'] [IsManifold J ∞ N''] in
/-- Strict functoriality of `curveNormalEquiv` under composition of ambient diffeomorphisms
(F l.382, 392–393). -/
theorem curveNormalEquiv_trans (φ : N ≃ₘ⟮J, J⟯ N') (ψ : N' ≃ₘ⟮J, J⟯ N'')
    (f : M → N) (x : M) (v : TangentSpace J (f x) ⧸ curveTangent I J f x) :
    curveNormalEquiv (I := I) (φ.trans ψ) f x v =
      curveNormalEquiv (I := I) ψ (φ ∘ f) x (curveNormalEquiv (I := I) φ f x v) := by
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    have hw : (⟨f x, w⟩ : TangentBundle J N).proj = f x := rfl
    have h1 := curveNormalEquiv_normalClass (I := I) (φ.trans ψ) f x ⟨f x, w⟩ hw
    have h2 := curveNormalEquiv_normalClass (I := I) φ f x ⟨f x, w⟩ hw
    have h3 := curveNormalEquiv_normalClass (I := I) ψ (φ ∘ f) x (tangentMap J J φ ⟨f x, w⟩)
      (congrArg φ hw)
    change curveNormalEquiv (I := I) (φ.trans ψ) f x (normalClass I f x ⟨f x, w⟩ hw) =
      curveNormalEquiv (I := I) ψ (φ ∘ f) x
        (curveNormalEquiv (I := I) φ f x (normalClass I f x ⟨f x, w⟩ hw))
    rw [h1, h2, h3]
    apply normalClass_congr
    exact tangentMap_comp_at (⟨f x, w⟩ : TangentBundle J N)
      (ψ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Pushing a framed curve by the identity diffeomorphism leaves it unchanged. -/
theorem pushFramedCurve_refl (f : FramedCurveMaps I J M N) :
    pushFramedCurve (Diffeomorph.refl J N ∞) f = f := by
  apply Prod.ext
  · exact ContMDiffMap.ext fun _ => rfl
  · exact funext fun j => ContMDiffMap.ext fun x => by
      change tangentMap J J id (f.2 j x) = f.2 j x
      rw [tangentMap_id]
      rfl

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
/-- Pushing a framed curve is strictly functorial under diffeomorphism composition
(F l.392–393). -/
theorem pushFramedCurve_trans (φ : N ≃ₘ⟮J, J⟯ N') (ψ : N' ≃ₘ⟮J, J⟯ N'')
    (f : FramedCurveMaps I J M N) :
    pushFramedCurve (φ.trans ψ) f = pushFramedCurve ψ (pushFramedCurve φ f) := by
  apply Prod.ext
  · exact ContMDiffMap.ext fun _ => rfl
  · exact funext fun j => ContMDiffMap.ext fun x =>
      tangentMap_comp_at (f.2 j x)
        (ψ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)

omit [FiniteDimensional ℝ V] in
/-- Reflexivity of `CarriesCollars` for the identity diffeomorphism. -/
theorem carriesCollars_refl {ι : Type*} (p : TargetCollars J N ι) :
    CarriesCollars (Diffeomorph.refl J N ∞) p p := fun _ =>
  Eventually.of_forall fun _ => ⟨rfl, fun _ => by
    change tangentMap J J id _ = _
    rw [tangentMap_id]
    rfl⟩

omit [FiniteDimensional ℝ V] in
/-- Transitivity of `CarriesCollars` under composition of ambient diffeomorphisms. -/
theorem carriesCollars_trans {ι : Type*} {p : TargetCollars J N ι}
    {q : TargetCollars J N' ι} {r : TargetCollars J N'' ι}
    {φ : N ≃ₘ⟮J, J⟯ N'} {ψ : N' ≃ₘ⟮J, J⟯ N''}
    (hφ : CarriesCollars φ p q) (hψ : CarriesCollars ψ q r) :
    CarriesCollars (φ.trans ψ) p r := by
  intro i
  filter_upwards [hφ i, hψ i] with t ht1 ht2
  refine ⟨by change ψ (φ (p.ray i t)) = r.ray i t; rw [ht1.1, ht2.1], fun j => ?_⟩
  change tangentMap J J (ψ ∘ φ) (p.frame i j t) = r.frame i j t
  rw [tangentMap_comp_at (p.frame i j t) (ψ.mdifferentiable (by simp) _)
    (φ.mdifferentiable (by simp) _), ht1.2 j, ht2.2 j]

omit [FiniteDimensional ℝ V] in
/-- Functoriality of `framedExteriorHomeomorph` on the identity diffeomorphism. -/
theorem framedExteriorHomeomorph_refl {ι : Type*} {source : SourceCollars I M ι}
    {p : TargetCollars J N ι} {R S : Set N} (f : FramedExterior source p R S) :
    framedExteriorHomeomorph (Diffeomorph.refl J N ∞) (carriesCollars_refl p)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) f = f :=
  Subtype.ext (pushFramedCurve_refl f.val)

omit [FiniteDimensional ℝ V] in
/-- Functoriality of `framedExteriorHomeomorph` under composition of ambient diffeomorphisms
(F l.392–393). -/
theorem framedExteriorHomeomorph_trans {ι : Type*} {source : SourceCollars I M ι}
    {p : TargetCollars J N ι} {q : TargetCollars J N' ι} {r : TargetCollars J N'' ι}
    {R S : Set N} {R' S' : Set N'} {R'' S'' : Set N''}
    (φ : N ≃ₘ⟮J, J⟯ N') (ψ : N' ≃ₘ⟮J, J⟯ N'')
    (hφ : CarriesCollars φ p q) (hψ : CarriesCollars ψ q r)
    (hR1 : ∀ x, φ x ∈ R' ↔ x ∈ R) (hS1 : ∀ x, φ x ∈ S' ↔ x ∈ S)
    (hR2 : ∀ x, ψ x ∈ R'' ↔ x ∈ R') (hS2 : ∀ x, ψ x ∈ S'' ↔ x ∈ S')
    (f : FramedExterior source p R S) :
    framedExteriorHomeomorph (φ.trans ψ) (carriesCollars_trans hφ hψ)
      (fun x => (hR2 (φ x)).trans (hR1 x)) (fun x => (hS2 (φ x)).trans (hS1 x)) f =
      framedExteriorHomeomorph ψ hψ hR2 hS2 (framedExteriorHomeomorph φ hφ hR1 hS1 f) :=
  Subtype.ext (pushFramedCurve_trans φ ψ f.val)

omit [FiniteDimensional ℝ V] in
/-- Naturality of the quotient projection with respect to `geometricExteriorHomeomorph`
(F l.392–393). -/
theorem geometricExteriorHomeomorph_mk {ι : Type*} {source : SourceCollars I M ι}
    {p : TargetCollars J N ι} {q : TargetCollars J N' ι}
    {R S : Set N} {R' S' : Set N'}
    (φ : N ≃ₘ⟮J, J⟯ N') (h : CarriesCollars φ p q)
    (hR : ∀ x, φ x ∈ R' ↔ x ∈ R) (hS : ∀ x, φ x ∈ S' ↔ x ∈ S)
    (f : FramedExterior source p R S) :
    geometricExteriorHomeomorph φ h hR hS (Quot.mk _ f) =
      Quot.mk _ (framedExteriorHomeomorph φ h hR hS f) := rfl

omit [FiniteDimensional ℝ V] in
/-- Functoriality of `geometricExteriorHomeomorph` on the identity diffeomorphism. -/
theorem geometricExteriorHomeomorph_refl {ι : Type*} {source : SourceCollars I M ι}
    {p : TargetCollars J N ι} {R S : Set N}
    (z : GeometricFramedExterior source p R S) :
    geometricExteriorHomeomorph (Diffeomorph.refl J N ∞) (carriesCollars_refl p)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) z = z := by
  induction z using Quot.ind with
  | _ f => exact congrArg (Quot.mk _) (framedExteriorHomeomorph_refl f)

omit [FiniteDimensional ℝ V] in
/-- Functoriality of `geometricExteriorHomeomorph` under composition of ambient
diffeomorphisms (F l.392–393). -/
theorem geometricExteriorHomeomorph_trans {ι : Type*} {source : SourceCollars I M ι}
    {p : TargetCollars J N ι} {q : TargetCollars J N' ι} {r : TargetCollars J N'' ι}
    {R S : Set N} {R' S' : Set N'} {R'' S'' : Set N''}
    (φ : N ≃ₘ⟮J, J⟯ N') (ψ : N' ≃ₘ⟮J, J⟯ N'')
    (hφ : CarriesCollars φ p q) (hψ : CarriesCollars ψ q r)
    (hR1 : ∀ x, φ x ∈ R' ↔ x ∈ R) (hS1 : ∀ x, φ x ∈ S' ↔ x ∈ S)
    (hR2 : ∀ x, ψ x ∈ R'' ↔ x ∈ R') (hS2 : ∀ x, ψ x ∈ S'' ↔ x ∈ S')
    (z : GeometricFramedExterior source p R S) :
    geometricExteriorHomeomorph (φ.trans ψ) (carriesCollars_trans hφ hψ)
      (fun x => (hR2 (φ x)).trans (hR1 x)) (fun x => (hS2 (φ x)).trans (hS1 x)) z =
      geometricExteriorHomeomorph ψ hψ hR2 hS2 (geometricExteriorHomeomorph φ hφ hR1 hS1 z) := by
  induction z using Quot.ind with
  | _ f =>
    exact congrArg (Quot.mk _)
      (framedExteriorHomeomorph_trans φ ψ hφ hψ hR1 hS1 hR2 hS2 f)

end FramedExteriorFunctoriality

section ProductGermGeometry

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1
local notation "P₂" => Fin 2 → ℝ

/-- The radial norm of `InputAngularChart.product (x, t)` is `(2 + t) / 4` (F l.317–324). -/
theorem inputAngularChart_product_norm (a : InputAngularChart) (p : P₂ × unitInterval) :
    ‖(a.product p : V₃)‖ = (2 + (p.2 : ℝ)) / 4 := by
  have hnn : 0 ≤ (2 + (p.2 : ℝ)) * (4 : ℝ)⁻¹ := by linarith [p.2.property.1]
  change ‖((2 + (p.2 : ℝ)) * (4 : ℝ)⁻¹) • a.angle p.1‖ = (2 + (p.2 : ℝ)) / 4
  rw [norm_smul, Real.norm_of_nonneg hnn, a.unit, mul_one, div_eq_mul_inv]

/-- At `t = 0`, the product chart `InputAngularChart.product` lies on the half-radius sphere
`‖z‖ = 1 / 2` (F l.317–324). -/
theorem inputAngularChart_product_norm_zero (a : InputAngularChart) (x : P₂) :
    ‖(a.product (x, 0) : V₃)‖ = 1 / 2 := by
  rw [inputAngularChart_product_norm]
  norm_num

/-- At `t = 1`, the product chart `InputAngularChart.product` lies on the three-quarters sphere
`‖z‖ = 3 / 4`, strictly inside the unit ball `D₃`. -/
theorem inputAngularChart_product_norm_one (a : InputAngularChart) (x : P₂) :
    ‖(a.product (x, 1) : V₃)‖ = 3 / 4 := by
  rw [inputAngularChart_product_norm]
  norm_num

/-- Every point of `InputAngularChart.product` lies in the closed annulus `[1 / 2, 3 / 4]`
inside the open unit ball `‖z‖ < 1`. -/
theorem inputAngularChart_product_norm_bounds (a : InputAngularChart) (p : P₂ × unitInterval) :
    1 / 2 ≤ ‖(a.product p : V₃)‖ ∧ ‖(a.product p : V₃)‖ ≤ 3 / 4 := by
  rw [inputAngularChart_product_norm]
  constructor <;> linarith [p.2.property.1, p.2.property.2]

variable {K N : Type} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ V₃ K} [IsManifold J ∞ N]

/-- Restricting an open set `W` via `InteriorInputRegion.ofOpens` produces a chamber inside
both `W` and the manifold interior `J.interior N`. -/
theorem interiorInputRegion_ofOpens_subset (W : Opens N) :
    ((InteriorInputRegion.ofOpens (J := J) W).chamber : Set N) ⊆ W ∧
    ((InteriorInputRegion.ofOpens (J := J) W).chamber : Set N) ⊆ J.interior N :=
  ⟨inter_subset_left, inter_subset_right⟩

/-- The positive exterior projection sends the fiber homeomorphism's inverse back to the chosen
input configuration `e` (F l.392–393). -/
theorem positiveInputs_fiber_symm {H M : Type*} [TopologicalSpace H]
    {IM : ModelWithCorners ℝ ℝ H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {n : ℕ} {U : Set N} {ι : Type*}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    (source : SourceCollars IM M ι)
    (ports : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι)
    (e : PositiveInputConfiguration n U disc ambient)
    (f : FramedExterior source (ports e) e.complementRegion e.complementBank) :
    positiveInputs source ports ((positiveExteriorFiber source ports e).symm f).val = e := rfl

/-- The centres extracted by `positiveInputJet` lie in `U` and are pairwise distinct
(F l.387–390). -/
theorem positiveInputJet_centers {n : ℕ} {U : Set N}
    {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    (balls : PositiveInputConfiguration n U disc ambient) :
    (∀ i, ((positiveInputJet frame hframe balls).val i).proj = balls.val i inputDiscOrigin) ∧
    (∀ i, ((positiveInputJet frame hframe balls).val i).proj ∈ U) ∧
    Injective (fun i => ((positiveInputJet frame hframe balls).val i).proj) :=
  ⟨fun _ => rfl, fun i => ((positiveInputJet frame hframe balls).property.1 i).1,
    (positiveInputJet frame hframe balls).property.2⟩

variable {n : ℕ} {U : InteriorInputRegion J N} {ι : Type}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
  (q : ExteriorProductProfile n U ι)

local notation "Balls" => PositiveInputConfiguration n U.chamber disc ambient

/-- On an input port, the endpoint `t = 0` of `q.markings e` lies on the half-radius sphere
`inputImages e {z | ‖z‖ = 1 / 2}` (F l.317–324). -/
theorem markings_ray_zero_mem_inputSphere (e : Balls) {i : ι} {k : Fin n}
    {a : InputAngularChart} (hi : q.port i = Sum.inl (k, a)) :
    (q.markings e).ray i 0 ∈
      ExteriorProductProfile.inputImages e {z : D₃ | ‖(z : V₃)‖ = 1 / 2} := by
  refine mem_iUnion.mpr ⟨k, a.product (0, 0), inputAngularChart_product_norm_zero a 0, ?_⟩
  change e.val k (a.product (0, 0)) = q.chart e i (0, 0)
  simp [ExteriorProductProfile.chart, hi]

/-- On a fixed boundary port, the endpoint `t = 0` of `q.markings e` lies in `J.boundary N`
and outside the open input chamber `U.chamber` (F l.319–324). -/
theorem markings_ray_zero_mem_fixedBank (e : Balls) {i : ι} {b : FixedBankChart U}
    (hi : q.port i = Sum.inr b) :
    (q.markings e).ray i 0 ∈ J.boundary N ∧ (q.markings e).ray i 0 ∉ (U.chamber : Set N) := by
  have heq : (q.markings e).ray i 0 = b.chart (0, 0) := by
    change q.chart e i (0, 0) = b.chart (0, 0)
    simp [ExteriorProductProfile.chart, hi]
  rw [heq]
  exact ⟨(b.bank 0 0).mpr rfl, fun hmem =>
    Set.disjoint_left.mp b.disjoint_chamber ⟨(0, 0), rfl⟩ hmem⟩

/-- Distinctness of the marked endpoints `i ↦ (q.markings e).ray i 0` for any enlarged ball
configuration `e`, combining profile distinctness, ball disjointness, and chamber separation
(F l.315–324). -/
theorem markings_ray_zero_injective (e : Balls) :
    Injective (fun i => (q.markings e).ray i 0) := by
  intro i₁ i₂ heq
  change q.chart e i₁ (0, 0) = q.chart e i₂ (0, 0) at heq
  apply q.distinct
  cases h₁ : q.port i₁ with
  | inl ka₁ =>
    rcases ka₁ with ⟨k₁, a₁⟩
    cases h₂ : q.port i₂ with
    | inl ka₂ =>
      rcases ka₂ with ⟨k₂, a₂⟩
      simp only [ExteriorProductProfile.chart, h₁, h₂, ContMDiffMap.comp_apply] at heq
      have hk : k₁ = k₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (e.property.2 hne) ⟨a₁.product (0, 0), rfl⟩
          ⟨a₂.product (0, 0), heq.symm⟩
      subst hk
      have hprod : a₁.product (0, 0) = a₂.product (0, 0) :=
        (e.property.1 k₁).1.isEmbedding.injective heq
      have hvec : (((2 + (0 : ℝ)) * (4 : ℝ)⁻¹) • a₁.angle 0) =
          (((2 + (0 : ℝ)) * (4 : ℝ)⁻¹) • a₂.angle 0) := congrArg Subtype.val hprod
      have hne0 : ((2 + (0 : ℝ)) * (4 : ℝ)⁻¹) ≠ 0 := by norm_num
      have hang : a₁.angle 0 = a₂.angle 0 := smul_right_injective V₃ hne0 hvec
      simp [h₁, h₂, hang]
    | inr b₂ =>
      simp only [ExteriorProductProfile.chart, h₁, h₂, ContMDiffMap.comp_apply] at heq
      have hmem : e.val k₁ (a₁.product (0, 0)) ∈ (U.chamber : Set N) :=
        (e.property.1 k₁).2.1 ⟨a₁.product (0, 0), rfl⟩
      rw [heq] at hmem
      exact (Set.disjoint_left.mp b₂.disjoint_chamber ⟨(0, 0), rfl⟩ hmem).elim
  | inr b₁ =>
    cases h₂ : q.port i₂ with
    | inl ka₂ =>
      rcases ka₂ with ⟨k₂, a₂⟩
      simp only [ExteriorProductProfile.chart, h₁, h₂, ContMDiffMap.comp_apply] at heq
      have hmem : e.val k₂ (a₂.product (0, 0)) ∈ (U.chamber : Set N) :=
        (e.property.1 k₂).2.1 ⟨a₂.product (0, 0), rfl⟩
      rw [← heq] at hmem
      exact (Set.disjoint_left.mp b₁.disjoint_chamber ⟨(0, 0), rfl⟩ hmem).elim
    | inr b₂ =>
      simp only [ExteriorProductProfile.chart, h₁, h₂] at heq
      simp [h₁, h₂, heq]

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)

/-- The topological fiber of `q.inputs source` over a ball configuration `b` is canonically
homeomorphic to `q.Fiber source b` (F l.317–324, 392–393). -/
def productGermFiberHomeomorph (b : Balls) :
    {a : q.Exterior (disc := disc) (ambient := ambient) source // a.val.1 = b} ≃ₜ
      q.Fiber source b := by
  let toF (a : {a : q.Exterior (disc := disc) (ambient := ambient) source // a.val.1 = b}) :
      q.Fiber source b :=
    ⟨a.val.val.2, by
      have ha : a.val.val.1 = b := a.property
      have hp := a.val.property
      rw [ha] at hp
      exact hp⟩
  let invF (f : q.Fiber source b) :
      {a : q.Exterior (disc := disc) (ambient := ambient) source // a.val.1 = b} :=
    ⟨⟨(b, f.val), f.property⟩, rfl⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    exact Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl))
  · intro _
    rfl
  · exact ((continuous_snd.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _
  · exact ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- Functoriality of `inputFiberTransport` on the identity diffeomorphism. -/
theorem inputFiberTransport_refl (b : Balls) (f : q.Fiber source b) :
    ExteriorProductProfile.inputFiberTransport (q := q) (source := source)
      (Diffeomorph.refl J N ∞) (fun _ _ => rfl) (fun _ _ => rfl) f = f :=
  Subtype.ext (pushFramedCurve_refl f.val)

/-- Functoriality of `inputFiberTransport` under composition of supported ambient
diffeomorphisms (F l.392–398). -/
theorem inputFiberTransport_trans {b₁ b₂ b₃ : Balls}
    (φ ψ : N ≃ₘ⟮J, J⟯ N)
    (carry₁ : ∀ k x, φ (b₁.val k x) = b₂.val k x) (fixes₁ : ∀ x ∉ U.chamber, φ x = x)
    (carry₂ : ∀ k x, ψ (b₂.val k x) = b₃.val k x) (fixes₂ : ∀ x ∉ U.chamber, ψ x = x)
    (f : q.Fiber source b₁) :
    ExteriorProductProfile.inputFiberTransport (q := q) (source := source) (φ.trans ψ)
      (fun k x => by change ψ (φ (b₁.val k x)) = b₃.val k x; rw [carry₁, carry₂])
      (fun x hx => by change ψ (φ x) = x; rw [fixes₁ x hx, fixes₂ x hx]) f =
      ExteriorProductProfile.inputFiberTransport (q := q) (source := source) ψ carry₂ fixes₂
        (ExteriorProductProfile.inputFiberTransport (q := q) (source := source)
          φ carry₁ fixes₁ f) :=
  Subtype.ext (pushFramedCurve_trans φ ψ f.val)

/-- Descent of `ProductGermTransport.inputFiberTransport` to a homeomorphism of geometric
framed exteriors `GeometricFramedExterior` (bridging `ProductGermTransport` with
`FramedExteriorTransport`, F l.392–398). -/
def inputGeometricFiberTransport {b b' : Balls} (φ : N ≃ₘ⟮J, J⟯ N)
    (carry : ∀ k x, φ (b.val k x) = b'.val k x) (fixes : ∀ x ∉ U.chamber, φ x = x) :
    GeometricFramedExterior source (q.markings b)
        (ExteriorProductProfile.inputImages b {z : D₃ | ‖(z : V₃)‖ < 1 / 2})ᶜ
        (J.boundary N ∪ ExteriorProductProfile.inputImages b {z : D₃ | ‖(z : V₃)‖ = 1 / 2}) ≃ₜ
      GeometricFramedExterior source (q.markings b')
        (ExteriorProductProfile.inputImages b' {z : D₃ | ‖(z : V₃)‖ < 1 / 2})ᶜ
        (J.boundary N ∪ ExteriorProductProfile.inputImages b' {z : D₃ | ‖(z : V₃)‖ = 1 / 2}) :=
  geometricExteriorHomeomorph φ (ExteriorProductProfile.carries_markings φ carry fixes)
    (fun x => not_congr (ExteriorProductProfile.mem_inputImages φ carry _ x))
    (fun x => or_congr (φ.isLocalDiffeomorph x |>.isBoundaryPoint_iff (by simp)).symm
      (ExteriorProductProfile.mem_inputImages φ carry _ x))

/-- The local trivialization `sectionProduct` strictly intertwines the projection `q.inputs`
with `Prod.fst` (F l.391–398). -/
theorem sectionProduct_fst (b : Balls) (W : Opens Balls) (s : W → N ≃ₘ⟮J, J⟯ N)
    (carry : ∀ (z : W) (k : Fin n) (x : D₃), s z (b.val k x) = z.val.val k x)
    (fixes : ∀ (z : W) x, x ∉ U.chamber → s z x = x)
    (hs : Continuous (fun z => (s z).toContMDiffMap))
    (ht : Continuous (fun z => exteriorTangentMap (s z)))
    (hsi : Continuous (fun z => (s z).symm.toContMDiffMap))
    (hti : Continuous (fun z => exteriorTangentMap (s z).symm))
    (a : {a : q.Exterior (disc := disc) (ambient := ambient) source // a.val.1 ∈ W}) :
    ((q.sectionProduct source b W s carry fixes hs ht hsi hti) a).1.val =
      q.inputs source a.val := rfl

/-- The inverse of `sectionProduct` strictly preserves the base ball configuration `p.1`. -/
theorem sectionProduct_symm_inputs (b : Balls) (W : Opens Balls) (s : W → N ≃ₘ⟮J, J⟯ N)
    (carry : ∀ (z : W) (k : Fin n) (x : D₃), s z (b.val k x) = z.val.val k x)
    (fixes : ∀ (z : W) x, x ∉ U.chamber → s z x = x)
    (hs : Continuous (fun z => (s z).toContMDiffMap))
    (ht : Continuous (fun z => exteriorTangentMap (s z)))
    (hsi : Continuous (fun z => (s z).symm.toContMDiffMap))
    (hti : Continuous (fun z => exteriorTangentMap (s z).symm))
    (p : W × q.Fiber source b) :
    q.inputs source ((q.sectionProduct source b W s carry fixes hs ht hsi hti).symm p).val =
      p.1.val := rfl

/-- Strict functoriality of `ambientTangentLift` under identity and composition of smooth
ambient maps. -/
theorem ambientTangentLift_id :
    ExteriorProductProfile.ambientTangentLift (J := J) (N := N) ContMDiffMap.id =
      ContMDiffMap.id := by
  apply ContMDiffMap.ext
  intro v
  change tangentMap J J id v = v
  rw [tangentMap_id]
  rfl

/-- Composition law for `ambientTangentLift` (chain rule on `TangentBundle J N`). -/
theorem ambientTangentLift_comp (f g : C^∞⟮J, N; J, N⟯) :
    ExteriorProductProfile.ambientTangentLift (g.comp f) =
      (ExteriorProductProfile.ambientTangentLift g).comp
        (ExteriorProductProfile.ambientTangentLift f) := by
  apply ContMDiffMap.ext
  intro v
  exact tangentMap_comp_at v g.mdifferentiableAt f.mdifferentiableAt

/-- **Pillar 2 (`FramedProductGermTransportPackage`):**
Unifies `FramedExterior`, `FramedExteriorTransport`, `ProductGermExterior`, and
`ProductGermTransport` for an enlarged-chart exterior profile `q` over a manifold `N`
(F l.313–324, 381–398). -/
structure FramedProductGermTransportPackage where
  /-- The enlarged-chart positive exterior projection. -/
  inputsProj : C(q.Exterior (disc := disc) (ambient := ambient) source, Balls)
  /-- Distinctness of all marked endpoints at every ball configuration. -/
  endpoints_injective : ∀ e : Balls, Injective (fun i => (q.markings e).ray i 0)
  /-- Canonical fiber identification over every ball configuration `b`. -/
  fiberEquiv : ∀ b : Balls,
    {a : q.Exterior (disc := disc) (ambient := ambient) source // a.val.1 = b} ≃ₜ
      q.Fiber source b
  /-- Parametrized fiber transport along any supported diffeomorphism carrying the balls. -/
  fiberTransport : ∀ {b b' : Balls} (φ : N ≃ₘ⟮J, J⟯ N),
    (∀ k x, φ (b.val k x) = b'.val k x) → (∀ x ∉ U.chamber, φ x = x) →
      q.Fiber source b ≃ₜ q.Fiber source b'
  /-- Geometric quotient fiber transport descending from `fiberTransport`. -/
  geometricTransport : ∀ {b b' : Balls} (φ : N ≃ₘ⟮J, J⟯ N),
    (∀ k x, φ (b.val k x) = b'.val k x) → (∀ x ∉ U.chamber, φ x = x) →
      GeometricFramedExterior source (q.markings b)
          (ExteriorProductProfile.inputImages b {z : D₃ | ‖(z : V₃)‖ < 1 / 2})ᶜ
          (J.boundary N ∪ ExteriorProductProfile.inputImages b {z : D₃ | ‖(z : V₃)‖ = 1 / 2}) ≃ₜ
        GeometricFramedExterior source (q.markings b')
          (ExteriorProductProfile.inputImages b' {z : D₃ | ‖(z : V₃)‖ < 1 / 2})ᶜ
          (J.boundary N ∪ ExteriorProductProfile.inputImages b' {z : D₃ | ‖(z : V₃)‖ = 1 / 2})
  /-- Serre fibration property of `inputsProj` over `PositiveInputConfiguration`. -/
  serreFibration : TopCat.serreFibrations (_root_.TopCat.ofHom inputsProj)

/-- Construct `FramedProductGermTransportPackage` from supported ball sections and continuity
of ambient tangent prolongation (F l.391–398). -/
def mkFramedProductGermTransportPackage
    (hsec : HasSupportedBallSections n U.chamber disc ambient)
    (hT : Continuous (fun f : Set.range (fun e : N ≃ₘ⟮J, J⟯ N => e.toContMDiffMap) =>
      ExteriorProductProfile.ambientTangentLift f.val)) :
    FramedProductGermTransportPackage (disc := disc) (ambient := ambient) q source where
  inputsProj := q.inputs source
  endpoints_injective := markings_ray_zero_injective q
  fiberEquiv := productGermFiberHomeomorph q source
  fiberTransport φ hc hf :=
    ExteriorProductProfile.inputFiberTransport (q := q) (source := source) φ hc hf
  geometricTransport φ hc hf := inputGeometricFiberTransport q source φ hc hf
  serreFibration := q.serreFibration_inputs source hsec hT

end ProductGermGeometry

end FramedProductGermTransport

/-!
## Section 3: Polar exterior, moving polar attachments & supported affine motion
-/

section MovingPolarAttachmentAffine

open ExoticS4.Annular
open ExoticS4.Annular.BlownUpShell
open ExoticS4.Annular.MovingPolarExterior

section PolarCylinderBridge

variable {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace A] [ChartedSpace H A] [IsManifold J ∞ A]
  {ι : Type*} (u : ι → A) (v : ∀ i : ι, Fin 2 → TangentSpace J (u i))

omit [FiniteDimensional ℝ E] in
/-- At `t = 0`, the polar marking ray `polarMarkings u v a` starts at the wall point
`(a, u i)` (F l.388–393). -/
theorem polarMarkings_ray_zero (a : ℝ) (i : ι) :
    (polarMarkings u v a).ray i 0 = (a, u i) := by
  change (a + (0 : ℝ), u i) = (a, u i)
  simp

omit [FiniteDimensional ℝ E] in
/-- At `a = 0`, the polar marking ray starts directly on the exceptional sphere `{0} × A`. -/
theorem polarMarkings_zero_exceptional (i : ι) :
    (polarMarkings u v 0).ray i 0 = (0, u i) :=
  polarMarkings_ray_zero u v 0 i

variable {K M : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ ℝ K}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M] (source : SourceCollars I M ι)

omit [FiniteDimensional ℝ E] in
/-- When `d = a`, the parametrized polar comparison `parametrizedPolarComparison` is the
identity homeomorphism (F l.388–393). -/
theorem parametrizedPolarComparison_start {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (f : FramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a}) :
    parametrizedPolarComparison u v (le_refl a) hac hcb source f = f := by
  apply Subtype.ext
  have hprod : (productRadius (le_refl a) hcb : ℝ → ℝ) = id :=
    funext (productRadius_start hcb)
  have hφ : ⇑(Diffeomorph.prodCongr (productRadius (le_refl a) hcb)
      (Diffeomorph.refl J A ∞)) = id := by
    funext ⟨r, y⟩
    exact Prod.ext (productRadius_start hcb r) rfl
  apply Prod.ext
  · apply ContMDiffMap.ext
    intro x
    exact congrFun hφ (f.val.1 x)
  · apply funext
    intro j
    apply ContMDiffMap.ext
    intro x
    change tangentMap (𝓘(ℝ).prod J) (𝓘(ℝ).prod J)
      ⇑(Diffeomorph.prodCongr (productRadius (le_refl a) hcb) (Diffeomorph.refl J A ∞))
        (f.val.2 j x) = f.val.2 j x
    rw [hφ, tangentMap_id]
    rfl

omit [FiniteDimensional ℝ E] in
/-- Naturality square relating `polarExteriorComparison` and `parametrizedPolarComparison`
through the geometric quotient projection (F l.388–393). -/
theorem polarExteriorComparison_mk {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)
    (f : FramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a}) :
    polarExteriorComparison u v hd hac hcb source (Quot.mk _ f) =
      Quot.mk _ (parametrizedPolarComparison u v hd hac hcb source f) := rfl

omit [FiniteDimensional ℝ E] in
/-- When `d = a`, the geometric polar comparison `polarExteriorComparison` is the identity
homeomorphism. -/
theorem polarExteriorComparison_start {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (z : GeometricFramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a}) :
    polarExteriorComparison u v (le_refl a) hac hcb source z = z := by
  induction z using Quot.ind with
  | _ f => exact congrArg (Quot.mk _) (parametrizedPolarComparison_start u v source hac hcb f)

/-- Opening a positive polar wall `a ≥ 0` all the way to `d = 0` identifies the positive
geometric exterior with the blown-up exterior reaching the exceptional sphere `{z | z.1 = 0}`
(F l.388–393). -/
def polarExteriorToExceptional {a c b : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) :
    GeometricFramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a} ≃ₜ
      GeometricFramedExterior source (polarMarkings u v 0) {z | 0 ≤ z.1} {z | z.1 = 0} :=
  polarExteriorComparison u v ha hac hcb source

end PolarCylinderBridge

section MovingPolarGeometry

variable {H M K N K' N' K'' N'' V V' V'' : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ V K} [IsManifold J ∞ N]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace K']
  [TopologicalSpace N'] [ChartedSpace K' N'] {J' : ModelWithCorners ℝ V' K'} [IsManifold J' ∞ N']
  [NormedAddCommGroup V''] [NormedSpace ℝ V''] [TopologicalSpace K'']
  [TopologicalSpace N''] [ChartedSpace K'' N''] {J'' : ModelWithCorners ℝ V'' K''}
  [IsManifold J'' ∞ N'']

omit [IsManifold I ∞ M] in
/-- Mapping a framed curve by the identity smooth map leaves it unchanged. -/
theorem mapCurve_id (f : FramedCurveMaps I J M N) :
    mapCurve (ContMDiffMap.id : C^∞⟮J, N; J, N⟯) f = f := by
  apply Prod.ext
  · exact ContMDiffMap.ext fun _ => rfl
  · exact funext fun j => ContMDiffMap.ext fun x => by
      change tangentMap J J id (f.2 j x) = f.2 j x
      rw [tangentMap_id]
      rfl

omit [IsManifold I ∞ M] in
/-- Strict functoriality of `MovingPolarExterior.mapCurve` under composition of smooth ambient
maps (F l.385–393). -/
theorem mapCurve_comp (g : C^∞⟮J, N; J', N'⟯) (h : C^∞⟮J', N'; J'', N''⟯)
    (f : FramedCurveMaps I J M N) :
    mapCurve (h.comp g) f = mapCurve h (mapCurve g f) := by
  apply Prod.ext
  · exact ContMDiffMap.ext fun _ => rfl
  · exact funext fun j => ContMDiffMap.ext fun x =>
      tangentMap_comp_at (f.2 j x) h.mdifferentiableAt g.mdifferentiableAt

omit [IsManifold I ∞ M] in
/-- Direct bridge between `MovingPolarExterior.mapCurve` and
`FramedExteriorTransport.pushFramedCurve`: for an ambient diffeomorphism `φ`, both actions on
`FramedCurveMaps` are identical (F l.385–393). -/
theorem mapCurve_diffeomorph_eq_pushFramedCurve
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace K N₁] [IsManifold J ∞ N₁]
    (φ : N ≃ₘ⟮J, J⟯ N₁) (f : FramedCurveMaps I J M N) :
    mapCurve φ.toContMDiffMap f = pushFramedCurve φ f := rfl

end MovingPolarGeometry

section IncidenceAndAttachments

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "Y₃" => ℝ × S₂
local notation "JY₃" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "X₃" => E₃ × S₂
local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- At radius zero, `MovingPolarExterior.incidence` maps the entire exceptional sphere
`{0} × S²` identically to `{c} × S²` (F l.386–390). -/
theorem incidence_zero (c : E₃) (A : E₃ →L[ℝ] E₃) (u : S₂) :
    incidence (c, A) (0, u) = (c, u) := by
  simp [incidence]

/-- For a constant centre and frame, `ContinuousFrame` holds trivially. -/
theorem continuousFrame_const {B : Type*} [TopologicalSpace B] (c : E₃) (A : E₃ ≃L[ℝ] E₃) :
    ContinuousFrame (fun _ : B => c) (fun _ : B => A) :=
  ⟨continuous_const, continuous_const, continuous_const⟩

/-- Pulling back a `ContinuousFrame` along any continuous base map preserves `ContinuousFrame`
(F l.386–393). -/
theorem continuousFrame_comp {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
    {center : B → E₃} {frame : B → E₃ ≃L[ℝ] E₃}
    (h : ContinuousFrame center frame) {g : B' → B} (hg : Continuous g) :
    ContinuousFrame (center ∘ g) (frame ∘ g) :=
  ⟨h.center_cont.comp hg, h.forward_cont.comp hg, h.inverse_cont.comp hg⟩

/-- Cross-leaf bridge between `MovingPolarExterior.incidence` and `DirectionBlowup`:
at the identity frame `ContinuousLinearEquiv.refl ℝ E₃`, the nonnegative half-incidence image
is canonically homeomorphic to the single-centre `DirectionBlowup` (F l.386–390). -/
def halfIncidenceEquivDirectionBlowup (c : E₃) :
    {x : X₃ // ∃ y : Y₃, 0 ≤ y.1 ∧
      incidence (c, (ContinuousLinearEquiv.refl ℝ E₃ : E₃ →L[ℝ] E₃)) y = x} ≃ₜ
      DirectionBlowup (fun _ : Unit => c) where
  toFun x := ⟨(x.val.1, fun _ => x.val.2), fun _ => by
    have h := (mem_half_incidence_iff c (ContinuousLinearEquiv.refl ℝ E₃) x.val).mp x.property
    simpa using h⟩
  invFun z := ⟨(z.val.1, z.val.2 ()),
    (mem_half_incidence_iff c (ContinuousLinearEquiv.refl ℝ E₃) (z.val.1, z.val.2 ())).mpr
      (by simpa using z.property ())⟩
  left_inv x := Subtype.ext (Prod.ext rfl rfl)
  right_inv z := Subtype.ext (Prod.ext rfl (funext fun u => by cases u; rfl))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_pi fun _ => continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_apply ()).comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

/-- `halfIncidenceEquivDirectionBlowup` commutes with projection to physical space `E₃`. -/
theorem blowdown_halfIncidenceEquiv (c : E₃)
    (x : {x : X₃ // ∃ y : Y₃, 0 ≤ y.1 ∧
      incidence (c, (ContinuousLinearEquiv.refl ℝ E₃ : E₃ →L[ℝ] E₃)) y = x}) :
    DirectionBlowup.blowdown (halfIncidenceEquivDirectionBlowup c x) = x.val.1 := rfl

universe u

variable {B M : Type u} [TopologicalSpace B] {center : B → E₃} {frame : B → E₃ ≃L[ℝ] E₃}
  {H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] {ι : Type*}
  (source : SourceCollars I M ι)

/-- The product trivialization `exteriorProduct` strictly intertwines `projection` with
`Prod.fst` (F l.388–393). -/
theorem exteriorProduct_fst (target : TargetCollars JY₃ Y₃ ι) (region bank : Set Y₃)
    (h : ContinuousFrame center frame)
    (z : Exterior center frame source target region bank) :
    (exteriorProduct source target region bank h z).1 =
      projection source target region bank z := rfl

/-- The geometric product trivialization `geometricProduct` strictly intertwines
`geometricProjection` with `Prod.fst` (F l.392–393). -/
theorem geometricProduct_fst [LocallyCompactSpace B]
    (target : TargetCollars JY₃ Y₃ ι) (region bank : Set Y₃)
    (h : ContinuousFrame center frame)
    (z : Geometric center frame source target region bank) :
    (geometricProduct source target region bank h z).1 =
      geometricProjection source target region bank z := by
  induction z using Quot.ind with
  | _ w => rfl

/-- Naturality of `geometricProjection` with respect to the quotient map `Quot.mk`. -/
theorem geometricProjection_mk (target : TargetCollars JY₃ Y₃ ι) (region bank : Set Y₃)
    (z : Exterior center frame source target region bank) :
    geometricProjection source target region bank (Quot.mk _ z) =
      projection source target region bank z := rfl

/-- The parametrized moving-polar shell attachment `attachParametrized` is strictly
fiber-preserving over the base `B` (F l.388–393). -/
theorem attachParametrized_projection (h : ContinuousFrame center frame)
    (u : ι → S₂) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)
    (z : Exterior center frame source (polarMarkings u v a)
      (Set.ofPred (fun w : Y₃ => a ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = a))) :
    projection source (polarMarkings u v d) _ _ (attachParametrized source h u v hd hac hcb z) =
      projection source (polarMarkings u v a) _ _ z := rfl

/-- The geometric moving-polar shell attachment `attachShell` is strictly fiber-preserving over
the locally compact base `B` (F l.388–393). -/
theorem attachShell_projection [LocallyCompactSpace B] (h : ContinuousFrame center frame)
    (u : ι → S₂) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)
    (z : Geometric center frame source (polarMarkings u v a)
      (Set.ofPred (fun w : Y₃ => a ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = a))) :
    geometricProjection source (polarMarkings u v d) _ _
        (attachShell source h u v hd hac hcb z) =
      geometricProjection source (polarMarkings u v a) _ _ z := by
  have h1 := geometricProduct_fst (center := center) (frame := frame) source
    (polarMarkings u v d) _ _ h (attachShell source h u v hd hac hcb z)
  have h2 := attachShell_reading source h u v hd hac hcb z
  have h3 := geometricProduct_fst (center := center) (frame := frame) source
    (polarMarkings u v a) _ _ h z
  rw [← h1, h2]
  exact h3

/-- At `d = a`, the parametrized moving-polar attachment `attachParametrized` is the identity. -/
theorem attachParametrized_start (h : ContinuousFrame center frame)
    (u : ι → S₂) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (z : Exterior center frame source (polarMarkings u v a)
      (Set.ofPred (fun w : Y₃ => a ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = a))) :
    attachParametrized source h u v (le_refl a) hac hcb z = z := by
  have hread : exteriorProduct source (polarMarkings u v a) _ _ h
      (attachParametrized source h u v (le_refl a) hac hcb z) =
      exteriorProduct source (polarMarkings u v a) _ _ h z := by
    have hstep := (exteriorProduct source (polarMarkings u v a) _ _ h).apply_symm_apply
      (((Homeomorph.refl B).prodCongr (parametrizedPolarComparison u v (le_refl a) hac hcb source))
        (exteriorProduct source (polarMarkings u v a) _ _ h z))
    refine hstep.trans ?_
    exact Prod.ext rfl (parametrizedPolarComparison_start u v source hac hcb _)
  exact (exteriorProduct source (polarMarkings u v a) _ _ h).injective hread

/-- At `d = a`, the geometric moving-polar attachment `attachShell` is the identity. -/
theorem attachShell_start [LocallyCompactSpace B] (h : ContinuousFrame center frame)
    (u : ι → S₂) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (z : Geometric center frame source (polarMarkings u v a)
      (Set.ofPred (fun w : Y₃ => a ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = a))) :
    attachShell source h u v (le_refl a) hac hcb z = z := by
  have hread := attachShell_reading source h u v (le_refl a) hac hcb z
  have heq : geometricProduct source (polarMarkings u v a) _ _ h
      (attachShell source h u v (le_refl a) hac hcb z) =
      geometricProduct source (polarMarkings u v a) _ _ h z := by
    rw [hread]
    exact Prod.ext rfl (polarExteriorComparison_start u v source hac hcb _)
  exact (geometricProduct source (polarMarkings u v a) _ _ h).injective heq

/-- Opening the moving positive polar wall `a ≥ 0` all the way to the exceptional sphere
`d = 0` over any locally compact base `B` with a continuous moving frame (F l.388–398). -/
def attachShellToExceptional [LocallyCompactSpace B] (h : ContinuousFrame center frame)
    (u : ι → S₂) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) :
    Geometric center frame source (polarMarkings u v a)
        (Set.ofPred (fun w : Y₃ => a ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = a)) ≃ₜ
      Geometric center frame source (polarMarkings u v 0)
        (Set.ofPred (fun w : Y₃ => 0 ≤ w.1)) (Set.ofPred (fun w : Y₃ => w.1 = 0)) :=
  attachShell source h u v ha hac hcb

end IncidenceAndAttachments

section SupportedAffineBridge

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Diff₃" => E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃

/-- If a diffeomorphism fixes a set `S` pointwise, its inverse also fixes `S` pointwise. -/
theorem eqOn_symm_of_eqOn_id (φ : Diff₃) {S : Set E₃} (h : EqOn φ id S) :
    EqOn φ.symm id S := fun x hx => by
  have hx' : φ x = x := h hx
  calc φ.symm x = φ.symm (φ x) := congrArg φ.symm hx'.symm
    _ = x := φ.symm_apply_apply x

/-- On any open patch where a map agrees with an affine map `x ↦ q + L (x - p)`, its value at
`p` is `q` and its Fréchet derivative at `p` is `L` (F l.387–393). -/
theorem hasFDerivAt_of_eqOn_affine {φ : E₃ → E₃} {O : Set E₃} (hO : IsOpen O)
    {p q : E₃} (hp : p ∈ O) (L : E₃ →L[ℝ] E₃)
    (haff : ∀ x ∈ O, φ x = q + L (x - p)) :
    φ p = q ∧ HasFDerivAt φ L p ∧ fderiv ℝ φ p = L := by
  have hval : φ p = q := by simpa using haff p hp
  have hlin : HasFDerivAt (fun x : E₃ => q + L (x - p)) L p := by
    have hsub : HasFDerivAt (fun x : E₃ => x - p) (ContinuousLinearMap.id ℝ E₃) p :=
      (hasFDerivAt_id p).sub_const p
    have hcomp : HasFDerivAt (fun x : E₃ => L (x - p)) L p := by
      have hc := HasFDerivAt.comp (f := fun x : E₃ => x - p) (g := L) p L.hasFDerivAt hsub
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    have hadd : HasFDerivAt (fun x : E₃ => q + L (x - p)) ((0 : E₃ →L[ℝ] E₃) + L) p :=
      (hasFDerivAt_const q p).add hcomp
    simpa only [zero_add] using hadd
  have hev : φ =ᶠ[𝓝 p] fun x => q + L (x - p) :=
    Filter.mem_of_superset (hO.mem_nhds hp) haff
  have hd : HasFDerivAt φ L p := hlin.congr_of_eventuallyEq hev
  exact ⟨hval, hd, hd.fderiv⟩

/-- Exact center-transport and Fréchet-derivative transport theorem for
`SupportedAffineMotion.exists_configuration_motion`: on the neighborhood `W` of a reference
configuration `b` in `LinearInputConfiguration`, the supported ambient diffeomorphism
`e (change b z)` maps every center `(b.val i).proj` to `(z.val i).proj` and pushes the
reference linear frame `inputFrame i b` strictly onto `inputFrame i z` (F l.387–398). -/
theorem configuration_motion_centers_and_frames {n : ℕ} {U : Set E₃}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (hU : IsOpen U) (b : LinearInputConfiguration n U coordinates ambient) :
    ∃ (W : Opens (LinearInputConfiguration n U coordinates ambient))
      (e : SupportedAffineMotion.Changes n → Diff₃) (K : Set E₃),
      b ∈ W ∧ IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E₃ => e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E₃ => (e z.1).symm z.2) ∧
      (∀ p, EqOn (e p) id Kᶜ) ∧ (∀ p, EqOn (e p).symm id Kᶜ) ∧
      (∀ z ∈ W, ∀ i, e (SupportedAffineMotion.change b z) (b.val i).proj = (z.val i).proj) ∧
      (∀ z ∈ W, ∀ i, ∀ v : E₃,
        fderiv ℝ (e (SupportedAffineMotion.change b z)) (b.val i).proj (inputFrame i b v) =
          inputFrame i z v) := by
  obtain ⟨W, e, K, O, hb, hK, hKU, hO, hfw, hbw, hout, haff⟩ :=
    SupportedAffineMotion.exists_configuration_motion hU b
  refine ⟨W, e, K, hb, hK, hKU, hfw, hbw, hout, fun p => eqOn_symm_of_eqOn_id (e p) (hout p),
    ?_, ?_⟩
  · intro z hz i
    let L : E₃ →L[ℝ] E₃ :=
      (inputFrame i z : E₃ →L[ℝ] E₃).comp ((inputFrame i b).symm : E₃ →L[ℝ] E₃)
    exact (hasFDerivAt_of_eqOn_affine (hO i).1 (hO i).2 L (haff z hz i)).1
  · intro z hz i v
    let L : E₃ →L[ℝ] E₃ :=
      (inputFrame i z : E₃ →L[ℝ] E₃).comp ((inputFrame i b).symm : E₃ →L[ℝ] E₃)
    have hfd := (hasFDerivAt_of_eqOn_affine (hO i).1 (hO i).2 L (haff z hz i)).2.2
    rw [hfd]
    change inputFrame i z ((inputFrame i b).symm (inputFrame i b v)) = inputFrame i z v
    simp

/-- **Pillar 3 (`MovingPolarAttachmentAffinePackage`):**
Unifies `PolarExterior`, `MovingPolarExterior`, `MovingPolarAttachment`, and
`SupportedAffineMotion` for a single distinguished input index `k : Fin n` over a Euclidean
open chamber `U ⊆ E₃` with nested polar shell walls `0 ≤ d ≤ a < c < b` (F l.385–398). -/
structure MovingPolarAttachmentAffinePackage
    {n : ℕ} {U : Set E₃}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (k : Fin n) {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {ι : Type*} (source : SourceCollars I M ι)
    (u : ι → sphere (0 : E₃) 1)
    (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    (a c b d : ℝ) where
  /-- Continuity of the `k`-th input center and linear frame on `LinearInputConfiguration`. -/
  frameCont : ContinuousFrame
    (fun z : LinearInputConfiguration n U coordinates ambient => (z.val k).proj)
    (inputFrame k)
  /-- Fixed-fiber geometric polar exterior comparison moving the wall `a` to `d`. -/
  fiberPolarComparison :
    GeometricFramedExterior source (polarMarkings u v a)
        {z : ℝ × sphere (0 : E₃) 1 | a ≤ z.1} {z : ℝ × sphere (0 : E₃) 1 | z.1 = a} ≃ₜ
      GeometricFramedExterior source (polarMarkings u v d)
        {z : ℝ × sphere (0 : E₃) 1 | d ≤ z.1} {z : ℝ × sphere (0 : E₃) 1 | z.1 = d}
  /-- Global moving product trivialization over `LinearInputConfiguration` at wall `a`. -/
  movingProduct :
    Exterior (fun z : LinearInputConfiguration n U coordinates ambient => (z.val k).proj)
        (inputFrame k) source (polarMarkings u v a)
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => a ≤ w.1))
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => w.1 = a)) ≃ₜ
      LinearInputConfiguration n U coordinates ambient ×
        FramedExterior source (polarMarkings u v a)
          (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => a ≤ w.1))
          (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => w.1 = a))
  /-- Serre fibration property of the moving one-centre projection over
  `LinearInputConfiguration`. -/
  movingSerre :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (projection source (polarMarkings u v a)
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => a ≤ w.1))
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => w.1 = a))
        (center := fun z : LinearInputConfiguration n U coordinates ambient => (z.val k).proj)
        (frame := inputFrame k)))
  /-- Fiber-preserving parametrized shell attachment moving the wall `a` to `d` over
  `LinearInputConfiguration`. -/
  movingAttach :
    Exterior (fun z : LinearInputConfiguration n U coordinates ambient => (z.val k).proj)
        (inputFrame k) source (polarMarkings u v a)
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => a ≤ w.1))
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => w.1 = a)) ≃ₜ
      Exterior (fun z : LinearInputConfiguration n U coordinates ambient => (z.val k).proj)
        (inputFrame k) source (polarMarkings u v d)
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => d ≤ w.1))
        (Set.ofPred (fun w : ℝ × sphere (0 : E₃) 1 => w.1 = d))
  /-- Local supported affine motion around every configuration `b`, transporting all centers
  and linear frames simultaneously inside `U`. -/
  localAffineMotions : ∀ b : LinearInputConfiguration n U coordinates ambient,
    ∃ (W : Opens (LinearInputConfiguration n U coordinates ambient))
      (e : SupportedAffineMotion.Changes n → Diff₃) (K : Set E₃),
      b ∈ W ∧ IsCompact K ∧ K ⊆ U ∧
      ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E₃ => e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E₃ => (e z.1).symm z.2) ∧
      (∀ p, EqOn (e p) id Kᶜ) ∧
      (∀ z ∈ W, ∀ i, e (SupportedAffineMotion.change b z) (b.val i).proj = (z.val i).proj) ∧
      (∀ z ∈ W, ∀ i, ∀ w : E₃,
        fderiv ℝ (e (SupportedAffineMotion.change b z)) (b.val i).proj (inputFrame i b w) =
          inputFrame i z w)

/-- Construct `MovingPolarAttachmentAffinePackage` from openness of `U` and nested wall
inequalities `d ≤ a < c < b` (F l.385–398). -/
def mkMovingPolarAttachmentAffinePackage
    {n : ℕ} {U : Set E₃}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (hU : IsOpen U) (k : Fin n) {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {ι : Type*} (source : SourceCollars I M ι)
    (u : ι → sphere (0 : E₃) 1)
    (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
    {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b) :
    MovingPolarAttachmentAffinePackage (U := U) (coordinates := coordinates) (ambient := ambient)
      k source u v a c b d where
  frameCont := continuous_inputFrame k
  fiberPolarComparison := polarExteriorComparison u v hd hac hcb source
  movingProduct := exteriorProduct source (polarMarkings u v a) _ _ (continuous_inputFrame k)
  movingSerre :=
    serreFibration_projection source (polarMarkings u v a) _ _ (continuous_inputFrame k)
  movingAttach := attachParametrized source (continuous_inputFrame k) u v hd hac hcb
  localAffineMotions b := by
    obtain ⟨W, e, K, hb, hK, hKU, hfw, hbw, hout, _, hctr, hfrm⟩ :=
      configuration_motion_centers_and_frames hU b
    exact ⟨W, e, K, hb, hK, hKU, hfw, hbw, hout, hctr, hfrm⟩

end SupportedAffineBridge

end MovingPolarAttachmentAffine

/-!
## Section 4: Simultaneous polar motion, exterior & projection package
-/

section SimultaneousPolarProjectionAssembly

open ExoticS4.Annular
open ExoticS4.Annular.SimultaneousPolarMotion

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "Y₃" => ℝ × S₂
local notation "JY₃" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "Diff₃" => E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃
local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

section SimultaneousMotionAlgebra

/-- At radius zero, `SimultaneousPolarMotion.polar` preserves radius zero and acts on the
exceptional sphere by the normalized Fréchet derivative `fderiv ℝ e c` (F l.387–393). -/
theorem polar_zero (e : Diff₃) (c : E₃) (u : S₂) :
    polar e c (0, u) = (0, unitDirection (fderiv ℝ e c u.val)
      (by simpa [radialSecant_zero] using secant_ne e c (0, u))) := by
  apply Prod.ext
  · simp [polar]
  · apply Subtype.ext
    simp [polar, unitDirection, radialSecant_zero]

/-- The exceptional sphere `y.1 = 0` is strictly invariant under `SimultaneousPolarMotion.polar`
(F l.387–390). -/
theorem polar_radius_eq_zero_iff (e : Diff₃) (c : E₃) (y : Y₃) :
    (polar e c y).1 = 0 ↔ y.1 = 0 := by
  simp [polar, norm_ne_zero_iff.mpr (secant_ne e c y)]

/-- Strict positivity of the signed radius is strictly preserved by
`SimultaneousPolarMotion.polar`. -/
theorem polar_radius_pos_iff (e : Diff₃) (c : E₃) (y : Y₃) :
    0 < (polar e c y).1 ↔ 0 < y.1 :=
  mul_pos_iff_of_pos_right (norm_pos_iff.mpr (secant_ne e c y))

/-- The identity ambient diffeomorphism acts as the identity on every signed polar cylinder. -/
theorem polar_refl (c : E₃) (y : Y₃) :
    polar (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) c y = y := by
  have hu : ‖(y.2 : E₃)‖ = 1 := by simp
  have h := polarChange_id c y.1 hu
  apply Prod.ext
  · exact congrArg (fun z : E₃ × ℝ × E₃ => z.2.1) h
  · apply Subtype.ext
    exact congrArg (fun z : E₃ × ℝ × E₃ => z.2.2) h

/-- Transition cocycle for `SimultaneousPolarMotion.polar` under composition of ambient
diffeomorphisms, lifted directly from `BlowupTransition.polarChange_comp` (F l.388–393). -/
theorem polar_trans (φ ψ : Diff₃) (c : E₃) (y : Y₃) :
    polar (φ.trans ψ) c y = polar ψ (φ c) (polar φ c y) := by
  have hφ : DifferentiableAt ℝ φ c := φ.contMDiff.contDiff.differentiable (by simp) c
  have hψ : DifferentiableAt ℝ ψ (φ c) := ψ.contMDiff.contDiff.differentiable (by simp) (φ c)
  have hcomp := polarChange_comp hφ hψ (secant_ne φ c y)
  apply Prod.ext
  · exact (congrArg (fun z : E₃ × ℝ × E₃ => z.2.1) hcomp).symm
  · apply Subtype.ext
    exact (congrArg (fun z : E₃ × ℝ × E₃ => z.2.2) hcomp).symm

/-- `polarDiffeomorph` sends the identity diffeomorphism to the identity on `ℝ × S²`. -/
theorem polarDiffeomorph_refl_apply (c : E₃) (y : Y₃) :
    polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) c y = y :=
  polar_refl c y

/-- Strict cocycle functoriality of `polarDiffeomorph` under composition of ambient
diffeomorphisms (F l.388–393). -/
theorem polarDiffeomorph_trans_apply (φ ψ : Diff₃) (c : E₃) (y : Y₃) :
    polarDiffeomorph (φ.trans ψ) c y =
      polarDiffeomorph ψ (φ c) (polarDiffeomorph φ c y) :=
  polar_trans φ ψ c y

/-- The inverse of `polarDiffeomorph φ c` is `polarDiffeomorph φ.symm (φ c)`. -/
theorem polarDiffeomorph_symm_apply (φ : Diff₃) (c : E₃) (y : Y₃) :
    (polarDiffeomorph φ c).symm y = polarDiffeomorph φ.symm (φ c) y := rfl

universe u
variable {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Pushing simultaneous readings by the identity diffeomorphism leaves them unchanged. -/
theorem push_refl {n : ℕ} (a : Fin n → E₃) (f : Readings I M n) :
    push a (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) f = f := by
  apply Prod.ext
  · exact pushFramedCurve_refl f.1
  · apply funext
    intro i
    have hpol : ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i)) = id :=
      funext (polar_refl (a i))
    apply Prod.ext
    · apply ContMDiffMap.ext
      intro x
      exact polar_refl (a i) ((f.2 i).1 x)
    · apply funext
      intro j
      apply ContMDiffMap.ext
      intro x
      change tangentMap JY₃ JY₃ ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i))
        ((f.2 i).2 j x) = (f.2 i).2 j x
      rw [hpol, tangentMap_id]
      rfl

omit [IsManifold I ∞ M] in
/-- Strict functoriality of `SimultaneousPolarMotion.push` under composition of ambient
diffeomorphisms (F l.388–393). -/
theorem push_trans {n : ℕ} (a : Fin n → E₃) (φ ψ : Diff₃) (f : Readings I M n) :
    push a (φ.trans ψ) f = push (φ ∘ a) ψ (push a φ f) := by
  apply Prod.ext
  · exact pushFramedCurve_trans φ ψ f.1
  · apply funext
    intro i
    have hpol : ⇑(polarDiffeomorph (φ.trans ψ) (a i)) =
        ⇑(polarDiffeomorph ψ (φ (a i))) ∘ ⇑(polarDiffeomorph φ (a i)) :=
      funext (polar_trans φ ψ (a i))
    apply Prod.ext
    · apply ContMDiffMap.ext
      intro x
      exact polar_trans φ ψ (a i) ((f.2 i).1 x)
    · apply funext
      intro j
      apply ContMDiffMap.ext
      intro x
      change tangentMap JY₃ JY₃ ⇑(polarDiffeomorph (φ.trans ψ) (a i)) ((f.2 i).2 j x) =
        tangentMap JY₃ JY₃ ⇑(polarDiffeomorph ψ (φ (a i)))
          (tangentMap JY₃ JY₃ ⇑(polarDiffeomorph φ (a i)) ((f.2 i).2 j x))
      rw [hpol]
      exact tangentMap_comp_at ((f.2 i).2 j x)
        ((polarDiffeomorph ψ (φ (a i))).mdifferentiable (by simp) _)
        ((polarDiffeomorph φ (a i)).mdifferentiable (by simp) _)

end SimultaneousMotionAlgebra

section SimultaneousExteriorBridge

universe u
variable {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]

/-- At radius zero, `SimultaneousPolarMotion.world c` blows down the entire exceptional sphere
to the centre `c`. -/
theorem world_zero (c : E₃) (u : S₂) : world c (0, u) = c := by
  change c + (0 : ℝ) • (u : E₃) = c
  simp

omit [IsManifold I ∞ M] in
/-- Cross-leaf bridge from `SimultaneousPolarExterior.Compatible` back to `DirectionBlowup`:
every compatible simultaneous reading satisfies the exact `DirectionBlowup` incidence equation
at every labelled centre and every point of the source manifold (F l.386–393). -/
theorem compatible_directionBlowup_eq {n : ℕ} {a : Fin n → E₃} {f : Readings I M n}
    (hf : Compatible a f) (x : M) (i : Fin n) :
    f.1.1 x - a i = ‖f.1.1 x - a i‖ • (((f.2 i).1 x).2 : E₃) := by
  have hpt : a i + ((f.2 i).1 x).1 • (((f.2 i).1 x).2 : E₃) = f.1.1 x :=
    congrArg (fun g : FramedCurveMaps I 𝓘(ℝ, E₃) M E₃ => g.1 x) (hf i).1
  have hsub : f.1.1 x - a i = ((f.2 i).1 x).1 • (((f.2 i).1 x).2 : E₃) := by
    rw [← hpt, add_sub_cancel_left]
  have hu : ‖(((f.2 i).1 x).2 : E₃)‖ = 1 := by simp
  have hnorm : ‖f.1.1 x - a i‖ = ((f.2 i).1 x).1 := by
    rw [hsub, norm_smul, hu, mul_one, Real.norm_of_nonneg ((hf i).2 x)]
  rw [hnorm, hsub]

omit [IsManifold I ∞ M] in
/-- Every compatible simultaneous reading `f` canonically induces a continuous map into the
simultaneous `DirectionBlowup a` whose blowdown is the physical core `f.1.1` (bridging
`SimultaneousPolarExterior` and `DirectionBlowup`, F l.386–393). -/
def compatibleToDirectionBlowup {n : ℕ} (a : Fin n → E₃) (f : Readings I M n)
    (hf : Compatible a f) : C(M, DirectionBlowup a) where
  toFun x := ⟨(f.1.1 x, fun i => ((f.2 i).1 x).2), compatible_directionBlowup_eq hf x⟩
  continuous_toFun :=
    (f.1.1.contMDiff.continuous.prodMk (continuous_pi fun i =>
      continuous_snd.comp (f.2 i).1.contMDiff.continuous)).subtype_mk _

omit [IsManifold I ∞ M] in
/-- Blowing down `compatibleToDirectionBlowup` recovers the physical core curve `f.1.1`. -/
theorem blowdown_compatibleToDirectionBlowup {n : ℕ} (a : Fin n → E₃) (f : Readings I M n)
    (hf : Compatible a f) (x : M) :
    DirectionBlowup.blowdown (compatibleToDirectionBlowup a f hf x) = f.1.1 x := rfl

/-- Reflexivity of `SimultaneousPolarMotion.Carries` for the identity diffeomorphism. -/
theorem carries_refl {n : ℕ} {ι : Type*} (a : Fin n → E₃) (v : Markings n ι) :
    Carries a (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) v v := by
  refine ⟨carriesCollars_refl v.physical, fun i => ?_⟩
  intro k
  refine Eventually.of_forall fun t => ?_
  refine ⟨polar_refl (a i) _, fun j => ?_⟩
  have hpol : ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i)) = id :=
    funext (polar_refl (a i))
  change tangentMap JY₃ JY₃ ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i)) _ = _
  rw [hpol, tangentMap_id]
  rfl

/-- Transitivity of `SimultaneousPolarMotion.Carries` under composition of ambient
diffeomorphisms (F l.388–393). -/
theorem carries_trans {n : ℕ} {ι : Type*} {a : Fin n → E₃} {φ ψ : Diff₃}
    {v w u : Markings n ι} (hφ : Carries a φ v w) (hψ : Carries (φ ∘ a) ψ w u) :
    Carries a (φ.trans ψ) v u := by
  refine ⟨carriesCollars_trans hφ.physical hψ.physical, fun i => ?_⟩
  intro k
  filter_upwards [hφ.radial i k, hψ.radial i k] with t ht1 ht2
  have hpol : ⇑(polarDiffeomorph (φ.trans ψ) (a i)) =
      ⇑(polarDiffeomorph ψ (φ (a i))) ∘ ⇑(polarDiffeomorph φ (a i)) :=
    funext (polar_trans φ ψ (a i))
  refine ⟨by rw [polarDiffeomorph_trans_apply, ht1.1]; exact ht2.1, fun j => ?_⟩
  rw [hpol, tangentMap_comp_at _
    ((polarDiffeomorph ψ (φ (a i))).mdifferentiable (by simp) _)
    ((polarDiffeomorph φ (a i)).mdifferentiable (by simp) _), ht1.2 j]
  exact ht2.2 j

/-- Strict identity law for `SimultaneousPolarMotion.moveRays`. -/
theorem moveRays_refl {D L N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N]
    {A : ModelWithCorners ℝ D L} [IsManifold A ∞ N] {ι : Type*}
    (m : TargetCollars A N ι) :
    moveRays (Diffeomorph.refl A N ∞) m = m := by
  cases m with
  | mk ray frame frame_base =>
    dsimp only [moveRays]
    have hray : (fun i => (Diffeomorph.refl A N ∞).toContMDiffMap.comp (ray i)) = ray := by
      funext i
      exact ContMDiffMap.ext fun _ => rfl
    have hframe :
        (fun i j => (exteriorTangentMap (Diffeomorph.refl A N ∞)).comp (frame i j)) = frame := by
      funext i j
      apply ContMDiffMap.ext
      intro t
      change tangentMap A A id (frame i j t) = frame i j t
      rw [tangentMap_id]
      rfl
    simp only [hray, hframe]

/-- Strict composition law for `SimultaneousPolarMotion.moveRays`. -/
theorem moveRays_trans {D L N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N]
    {A : ModelWithCorners ℝ D L} [IsManifold A ∞ N] {ι : Type*}
    (φ ψ : N ≃ₘ⟮A, A⟯ N) (m : TargetCollars A N ι) :
    moveRays (φ.trans ψ) m = moveRays ψ (moveRays φ m) := by
  cases m with
  | mk ray frame frame_base =>
    dsimp only [moveRays]
    have hray : (fun i => (φ.trans ψ).toContMDiffMap.comp (ray i)) =
        (fun i => ψ.toContMDiffMap.comp (φ.toContMDiffMap.comp (ray i))) := by
      funext i
      exact ContMDiffMap.ext fun _ => rfl
    have hframe : (fun i j => (exteriorTangentMap (φ.trans ψ)).comp (frame i j)) =
        (fun i j => (exteriorTangentMap ψ).comp ((exteriorTangentMap φ).comp (frame i j))) := by
      funext i j
      apply ContMDiffMap.ext
      intro t
      exact tangentMap_comp_at (frame i j t)
        (ψ.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _)
    simp only [hray, hframe]

/-- Strict identity law for `Markings.move`. -/
theorem markings_move_refl {n : ℕ} {ι : Type*} (a : Fin n → E₃) (v : Markings n ι) :
    v.move a (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) = v := by
  cases v with
  | mk phys rad =>
    simp only [Markings.move]
    congr 1
    · exact moveRays_refl phys
    · funext i
      have hpol : ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i)) = id :=
        funext (polar_refl (a i))
      cases hri : rad i with
      | mk ray frame frame_base =>
        simp only [moveRays]
        congr 1
        · funext k
          exact ContMDiffMap.ext fun t => polar_refl (a i) (ray k t)
        · funext k j
          apply ContMDiffMap.ext
          intro t
          change tangentMap JY₃ JY₃ ⇑(polarDiffeomorph (Diffeomorph.refl 𝓘(ℝ, E₃) E₃ ∞) (a i))
            (frame k j t) = frame k j t
          rw [hpol, tangentMap_id]
          rfl

/-- Strict composition law for `Markings.move` under ambient diffeomorphism composition
(F l.388–398). -/
theorem markings_move_trans {n : ℕ} {ι : Type*} (a : Fin n → E₃) (φ ψ : Diff₃)
    (v : Markings n ι) :
    v.move a (φ.trans ψ) = (v.move a φ).move (φ ∘ a) ψ := by
  cases v with
  | mk phys rad =>
    simp only [Markings.move]
    congr 1
    · exact moveRays_trans φ ψ phys
    · funext i
      have hpol : ⇑(polarDiffeomorph (φ.trans ψ) (a i)) =
          ⇑(polarDiffeomorph ψ (φ (a i))) ∘ ⇑(polarDiffeomorph φ (a i)) :=
        funext (polar_trans φ ψ (a i))
      cases hri : rad i with
      | mk ray frame frame_base =>
        simp only [moveRays]
        congr 1
        · funext k
          exact ContMDiffMap.ext fun t => polar_trans φ ψ (a i) (ray k t)
        · funext k j
          apply ContMDiffMap.ext
          intro t
          change tangentMap JY₃ JY₃ ⇑(polarDiffeomorph (φ.trans ψ) (a i)) (frame k j t) =
            tangentMap JY₃ JY₃ ⇑(polarDiffeomorph ψ (φ (a i)))
              (tangentMap JY₃ JY₃ ⇑(polarDiffeomorph φ (a i)) (frame k j t))
          rw [hpol]
          exact tangentMap_comp_at (frame k j t)
            ((polarDiffeomorph ψ (φ (a i))).mdifferentiable (by simp) _)
            ((polarDiffeomorph φ (a i)).mdifferentiable (by simp) _)

/-- If an ambient diffeomorphism `φ` fixes an open set `O` containing the starting endpoint
`v.physical.ray i 0` of a cut or output collar, then `v.move a φ` reproduces both the
physical ray and its two tangent frame vectors on an entire germ near `t = 0` (F l.397–398). -/
theorem markings_move_fixed_open_germ {n : ℕ} {ι : Type*} (a : Fin n → E₃)
    (v : Markings n ι) (φ : Diff₃) {O : Set E₃} (hO : IsOpen O)
    (hfix : EqOn φ id O) (i : ι) (hi : v.physical.ray i 0 ∈ O) :
    ∀ᶠ t : unitInterval in 𝓝 0,
      (v.move a φ).physical.ray i t = v.physical.ray i t ∧
      ∀ j, (v.move a φ).physical.frame i j t = v.physical.frame i j t := by
  have hmem : ∀ᶠ t : unitInterval in 𝓝 0, v.physical.ray i t ∈ O :=
    ((v.physical.ray i).contMDiff.continuous.tendsto 0).eventually (hO.mem_nhds hi)
  filter_upwards [hmem] with t ht
  exact v.fixed_bank a φ i t (Filter.mem_of_superset (hO.mem_nhds ht) hfix)

end SimultaneousExteriorBridge

section SimultaneousProjectionAndConfigurationBundle

universe u
variable {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]

section EquivalenceRelations

variable {D L N : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace L] [TopologicalSpace N] [ChartedSpace L N]
  {A : ModelWithCorners ℝ D L} [IsManifold A ∞ N]

omit [IsManifold I ∞ M] in
/-- Reflexivity of `AgreesAlong` for the identity source diffeomorphism when tangent lifts
project to the base curve (F l.319–324). -/
theorem agreesAlong_refl {f : FramedCurveMaps I A M N}
    (hbase : ∀ j x, (f.2 j x).proj = f.1 x) :
    AgreesAlong (Diffeomorph.refl I M ∞) f f :=
  fun x => ⟨rfl, fun j => ⟨hbase j x, hbase j x, rfl⟩⟩

omit [IsManifold I ∞ M] in
/-- Symmetry of `AgreesAlong` via the inverse source diffeomorphism. -/
theorem agreesAlong_symm {d : M ≃ₘ⟮I, I⟯ M} {f g : FramedCurveMaps I A M N}
    (hfg : AgreesAlong d f g) :
    AgreesAlong d.symm g f := by
  have hfn : ⇑f.1 = ⇑g.1 ∘ ⇑d := funext fun x => (hfg x).choose.symm
  intro y
  have he : f.1 (d.symm y) = g.1 y := by
    simpa only [d.apply_symm_apply] using (hfg (d.symm y)).choose.symm
  refine ⟨he, fun j => ?_⟩
  obtain ⟨hf, hg, hn⟩ := (hfg (d.symm y)).choose_spec j
  have htr := ((normalClass_comp_diffeomorph (I := I) d hfn
    (fun _ => g.1.mdifferentiableAt) (d.symm y) hf (hg.trans (hfg (d.symm y)).choose)).mp hn).symm
  have hgy : (g.2 j y).proj = g.1 y := by
    simpa only [d.apply_symm_apply] using hg
  have hpt := normalClass_eq_of_eq_point (I := I) (g := g.1) (d.apply_symm_apply y)
    _ _ (hg.trans (congrArg g.1 (d.apply_symm_apply y))) (hf.trans he) htr
  refine ⟨hgy, hf, ?_⟩
  exact (normalClass_congr (I := I) g.1 y (g.2 j y)
    (congrArg (g.2 j) (d.apply_symm_apply y).symm) hgy _).trans hpt

omit [IsManifold I ∞ M] in
/-- Transitivity of `AgreesAlong` under composition of source diffeomorphisms. -/
theorem agreesAlong_trans {d₁ d₂ : M ≃ₘ⟮I, I⟯ M} {f g h : FramedCurveMaps I A M N}
    (hfg : AgreesAlong d₁ f g) (hgh : AgreesAlong d₂ g h) :
    AgreesAlong (d₁.trans d₂) f h := by
  have hfn : ⇑f.1 = ⇑g.1 ∘ ⇑d₁ := funext fun x => (hfg x).choose.symm
  intro x
  have he1 : g.1 (d₁ x) = f.1 x := (hfg x).choose
  have he2 : h.1 (d₂ (d₁ x)) = g.1 (d₁ x) := (hgh (d₁ x)).choose
  refine ⟨he2.trans he1, fun j => ?_⟩
  obtain ⟨hf, hg1, hn1⟩ := (hfg x).choose_spec j
  obtain ⟨hg2, hh, hn2⟩ := (hgh (d₁ x)).choose_spec j
  have h1 := (normalClass_comp_diffeomorph (I := I) d₁ hfn
    (fun _ => g.1.mdifferentiableAt) x hf (hg1.trans he1)).mp hn1
  refine ⟨hf, hh, ?_⟩
  exact (normalClass_comp_diffeomorph (I := I) d₁ hfn
    (fun _ => g.1.mdifferentiableAt) x hf (hh.trans (he2.trans he1))).mpr (h1.trans hn2)

end EquivalenceRelations

omit [IsManifold I ∞ M] in
/-- Reflexivity of `SimultaneousPolarMotion.Same` on any `Framed` simultaneous reading
(F l.319–324). -/
theorem same_refl {n : ℕ} {a : Fin n → E₃} {f : Readings I M n} (hf : Framed a f) :
    Same f f :=
  ⟨Diffeomorph.refl I M ∞, agreesAlong_refl hf.world_base,
    fun i => agreesAlong_refl (hf.polar_base i)⟩

omit [IsManifold I ∞ M] in
/-- Symmetry of `SimultaneousPolarMotion.Same`. -/
theorem same_symm {n : ℕ} {f g : Readings I M n} (hfg : Same f g) :
    Same g f :=
  let ⟨d, hw, hp⟩ := hfg
  ⟨d.symm, agreesAlong_symm hw, fun i => agreesAlong_symm (hp i)⟩

omit [IsManifold I ∞ M] in
/-- Transitivity of `SimultaneousPolarMotion.Same`. -/
theorem same_trans {n : ℕ} {f g h : Readings I M n}
    (hfg : Same f g) (hgh : Same g h) :
    Same f h :=
  let ⟨d₁, hw₁, hp₁⟩ := hfg
  let ⟨d₂, hw₂, hp₂⟩ := hgh
  ⟨d₁.trans d₂, agreesAlong_trans hw₁ hw₂, fun i => agreesAlong_trans (hp₁ i) (hp₂ i)⟩

section ProjectionCompatibility

variable {B : Type u} [TopologicalSpace B] {n : ℕ} (a : Fin n → E₃)
  {ι : Type*} (source : SourceCollars I M ι) (v : Markings n ι) (R K : Set E₃)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (e : P → Diff₃) (k : C(B, P)) (w : B → Markings n ι)

/-- The simultaneous product trivialization strictly intertwines `projection` with `Prod.fst`
(F l.391–398). -/
theorem simultaneousProduct_fst (h : Preserves a v R K e k w)
    (z : Total a source R K e k w) :
    (SimultaneousPolarMotion.product a source v R K e k w h z).1 =
      SimultaneousPolarMotion.projection a source R K e k w z := rfl

/-- The geometric simultaneous product trivialization strictly intertwines
`geometricProjection` with `Prod.fst` (F l.392–398). -/
theorem simultaneousGeometricProduct_fst [LocallyCompactSpace B]
    (h : Preserves a v R K e k w) (z : Geometric a source R K e k w) :
    (SimultaneousPolarMotion.geometricProduct a source v R K e k w h z).1 =
      SimultaneousPolarMotion.geometricProjection a source R K e k w z := by
  induction z using Quot.ind with
  | _ x => rfl

omit [NormedSpace ℝ P] in
/-- Naturality of `SimultaneousPolarMotion.geometricProjection` with respect to `Quot.mk`. -/
theorem simultaneousGeometricProjection_mk (z : Total a source R K e k w) :
    SimultaneousPolarMotion.geometricProjection a source R K e k w (Quot.mk _ z) =
      SimultaneousPolarMotion.projection a source R K e k w z := rfl

end ProjectionCompatibility

/-- **Flagship Cross-Leaf Wiring Theorem (`configuration_neighborhood_simultaneous_bundle`):**
Wires `SupportedAffineMotion.exists_configuration_motion` directly into
`SimultaneousPolarMotion.preserves_of_supported`, `product`, and `serreFibration_projection`
(F l.381–398).

Given an open input chamber `U ⊆ R` disjoint from the cut boundary faces `K` and any reference
framed configuration `b : LinearInputConfiguration n U coordinates ambient`, there is an open
neighborhood `W` of `b` and a jointly smooth supported ambient motion `e` parametrized by
`k : C(W, Changes n)` such that:
1. For every `z ∈ W`, the moved centres `e (k z) ∘ b.proj` coincide identically with `z.proj`,
   and the Fréchet derivative of `e (k z)` carries `inputFrame i b` onto `inputFrame i z`.
2. `Preserves` holds with transported markings `fun z => v.move _ (e (k z))`.
3. The total simultaneous exterior `Total` over `W` is homeomorphic to `W × Fibre`, and its
   projection to `W` is a Serre fibration. -/
theorem configuration_neighborhood_simultaneous_bundle
    {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {n : ℕ} {U R K : Set E₃}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (hU : IsOpen U) (inside : U ⊆ R) (clear : Disjoint U K)
    (b : LinearInputConfiguration n U coordinates ambient)
    {ι : Type*} (source : SourceCollars I M ι) (v : Markings n ι) :
    ∃ (W : Opens (LinearInputConfiguration n U coordinates ambient))
      (e : SupportedAffineMotion.Changes n → Diff₃)
      (k : C(W, SupportedAffineMotion.Changes n)),
      b ∈ W ∧
      (∀ z : W, ∀ i, e (k z) (b.val i).proj = (z.val.val i).proj) ∧
      (∀ z : W, ∀ i, ∀ u : E₃,
        fderiv ℝ (e (k z)) (b.val i).proj (MovingPolarExterior.inputFrame i b u) =
          MovingPolarExterior.inputFrame i z.val u) ∧
      Preserves (fun i => (b.val i).proj) v R K e k
        (fun z => v.move (fun i => (b.val i).proj) (e (k z))) ∧
      Nonempty (Total (fun i => (b.val i).proj) source R K e k
          (fun z => v.move (fun i => (b.val i).proj) (e (k z))) ≃ₜ
        W × {f : Readings I M n // Prescribed (fun i => (b.val i).proj) source v R K f}) ∧
      TopCat.serreFibrations (_root_.TopCat.ofHom
        (SimultaneousPolarMotion.projection (fun i => (b.val i).proj) source R K e k
          (fun z => v.move (fun i => (b.val i).proj) (e (k z))))) := by
  obtain ⟨W, e, K₀, hb, _, hK₀U, hfw, hbw, hout, _, hctr, hfrm⟩ :=
    configuration_motion_centers_and_frames hU b
  let k : C(W, SupportedAffineMotion.Changes n) :=
    ⟨fun z => SupportedAffineMotion.change b z.val,
      (SupportedAffineMotion.continuous_change b).comp continuous_subtypeVal⟩
  have hfix : ∀ z : W, EqOn (e (k z)) id Uᶜ := fun z x hx =>
    hout (k z) (fun hxK => hx (hK₀U hxK))
  have hpres : Preserves (fun i => (b.val i).proj) v R K e k
      (fun z => v.move (fun i => (b.val i).proj) (e (k z))) :=
    preserves_of_supported (fun i => (b.val i).proj) v R K e k U inside clear hfix hfw hbw
  exact ⟨W, e, k, hb, fun z => hctr z.val z.property, fun z => hfrm z.val z.property, hpres,
    ⟨SimultaneousPolarMotion.product (fun i => (b.val i).proj) source v R K e k _ hpres⟩,
    SimultaneousPolarMotion.serreFibration_projection (fun i => (b.val i).proj)
      source v R K e k _ hpres⟩

/-- **Pillar 4 (`SimultaneousPolarProjectionPackage`):**
Unifies `SimultaneousPolarMotion`, `SimultaneousPolarExterior`,
`SimultaneousPolarProjection`, `SupportedAffineMotion`, and `DirectionBlowup` for a
simultaneous supported ambient motion family over a locally compact base `B`
(F l.315–324, 381–398). -/
structure SimultaneousPolarProjectionPackage
    {H : Type*} {M B : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] [TopologicalSpace B] [LocallyCompactSpace B]
    {n : ℕ} (a : Fin n → E₃) {ι : Type*} (source : SourceCollars I M ι)
    (v : Markings n ι) (R K : Set E₃)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : P → Diff₃) (k : C(B, P)) where
  /-- Transported markings along the simultaneous motion `fun b => e (k b)`. -/
  movedMarkings : B → Markings n ι
  /-- Preservation certificate for region `R`, boundary bank `K`, and collar markings. -/
  preserves : Preserves a v R K e k movedMarkings
  /-- Parametrized product trivialization `Total ≃ₜ B × Fibre`. -/
  totalProduct :
    Total a source R K e k movedMarkings ≃ₜ
      B × {f : Readings I M n // Prescribed a source v R K f}
  /-- Geometric quotient product trivialization `Geometric ≃ₜ B × GF`. -/
  geometricProduct :
    Geometric a source R K e k movedMarkings ≃ₜ
      B × Quot (fun f g : {f : Readings I M n // Prescribed a source v R K f} =>
        Same f.val g.val)
  /-- Parametrized simultaneous projection is a Serre fibration. -/
  serreProjection :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (SimultaneousPolarMotion.projection a source R K e k movedMarkings))
  /-- Geometric quotient simultaneous projection is a Serre fibration. -/
  serreGeometricProjection :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (SimultaneousPolarMotion.geometricProjection a source R K e k movedMarkings))
  /-- Every prescribed fiber element maps continuously into `DirectionBlowup a` commuting with
  `DirectionBlowup.blowdown`. -/
  fiberToDirectionBlowup :
    ∀ f : {f : Readings I M n // Prescribed a source v R K f},
      ∃ g : C(M, DirectionBlowup a), ∀ x, DirectionBlowup.blowdown (g x) = f.val.1.1 x
  /-- `Same` is a reflexive, symmetric, transitive relation on prescribed fiber readings. -/
  sameEquiv :
    (∀ f : {f : Readings I M n // Prescribed a source v R K f}, Same f.val f.val) ∧
    (∀ f g : Readings I M n, Same f g → Same g f) ∧
    (∀ f g h : Readings I M n, Same f g → Same g h → Same f h)

/-- Construct `SimultaneousPolarProjectionPackage` unconditionally from a chamber `U ⊆ R`
disjoint from `K` and a jointly smooth ambient motion family supported inside `U`
(F l.381–398). -/
def mkSimultaneousPolarProjectionPackage
    {H : Type*} {M B : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] [TopologicalSpace B] [LocallyCompactSpace B]
    {n : ℕ} (a : Fin n → E₃) {ι : Type*} (source : SourceCollars I M ι)
    (v : Markings n ι) (R K U : Set E₃)
    (inside : U ⊆ R) (clear : Disjoint U K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : P → Diff₃) (k : C(B, P))
    (fixed : ∀ b, EqOn (e (k b)) id Uᶜ)
    (fw : ContDiff ℝ ∞ (fun z : P × E₃ => e z.1 z.2))
    (bw : ContDiff ℝ ∞ (fun z : P × E₃ => (e z.1).symm z.2)) :
    SimultaneousPolarProjectionPackage a source v R K e k := by
  let w : B → Markings n ι := fun b => v.move a (e (k b))
  have hpres : Preserves a v R K e k w :=
    preserves_of_supported a v R K e k U inside clear fixed fw bw
  exact
    { movedMarkings := w
      preserves := hpres
      totalProduct := SimultaneousPolarMotion.product a source v R K e k w hpres
      geometricProduct := SimultaneousPolarMotion.geometricProduct a source v R K e k w hpres
      serreProjection :=
        SimultaneousPolarMotion.serreFibration_projection a source v R K e k w hpres
      serreGeometricProjection :=
        SimultaneousPolarMotion.serreFibration_geometricProjection a source v R K e k w hpres
      fiberToDirectionBlowup := fun f =>
        ⟨compatibleToDirectionBlowup a f.val f.property.compatible,
          blowdown_compatibleToDirectionBlowup a f.val f.property.compatible⟩
      sameEquiv := ⟨fun f => same_refl f.property.toFramed, fun _ _ => same_symm,
        fun _ _ _ => same_trans⟩ }

end SimultaneousProjectionAndConfigurationBundle

end SimultaneousPolarProjectionAssembly

/-!
## Section 5: Master polar blowup & shell motion unifying assembly
-/

section MasterAssembly

open ExoticS4.Annular
open ExoticS4.Annular.BlownUpShell
open ExoticS4.Annular.MovingPolarExterior
open ExoticS4.Annular.SimultaneousPolarMotion

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1
local notation "S₂" => sphere (0 : E₃) 1
local notation "Diff₃" => E₃ ≃ₘ⟮𝓘(ℝ, E₃), 𝓘(ℝ, E₃)⟯ E₃
local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- **Master Paper F §1–2 Polar Blowup & Shell Motion Assembly
(`PolarBlowupShellMotionMasterAssembly`):**
Unifies all fifteen annular blowup, shell, framed-exterior, product-germ, polar-attachment,
affine-motion, and simultaneous-projection modules into one cohesive four-pillar interface:
1. `blowupShell : DirectionBlowupShellPackage`
   (`DirectionBlowup`, `BlowupTransition`, `BlownUpShell`, `ProductShell`)
2. `productGerm : FramedProductGermTransportPackage`
   (`FramedExterior`, `FramedExteriorTransport`, `ProductGermExterior`, `ProductGermTransport`)
3. `movingPolar : MovingPolarAttachmentAffinePackage`
   (`PolarExterior`, `MovingPolarExterior`, `MovingPolarAttachment`, `SupportedAffineMotion`)
4. `simultaneous : SimultaneousPolarProjectionPackage`
   (`SimultaneousPolarMotion`, `SimultaneousPolarExterior`, `SimultaneousPolarProjection`) -/
structure PolarBlowupShellMotionMasterAssembly
    {V₁ ι₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    (c₁ : ι₁ → V₁) (i₁ : ι₁) (a₁ c₁' b₁ d₁ : ℝ)
    {K₂ N₂ : Type} [TopologicalSpace K₂] [TopologicalSpace N₂] [ChartedSpace K₂ N₂]
    {J₂ : ModelWithCorners ℝ E₃ K₂} [IsManifold J₂ ∞ N₂]
    {n₂ : ℕ} {U₂ : InteriorInputRegion J₂ N₂} {ι₂ : Type}
    {disc₂ : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient₂ : TauCeti.Manifold.Orientation J₂ N₂ (Fin 3)}
    (q₂ : ExteriorProductProfile n₂ U₂ ι₂)
    {H₂ M₂ : Type} [TopologicalSpace H₂] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {I₂ : ModelWithCorners ℝ ℝ H₂} [IsManifold I₂ ∞ M₂] (source₂ : SourceCollars I₂ M₂ ι₂)
    {n₃ : ℕ} {U₃ : Set E₃}
    {coordinates₃ : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient₃ : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (k₃ : Fin n₃) {H₃ : Type*} {M₃ : Type} [TopologicalSpace H₃] [TopologicalSpace M₃]
    [ChartedSpace H₃ M₃] {I₃ : ModelWithCorners ℝ ℝ H₃} [IsManifold I₃ ∞ M₃]
    {ι₃ : Type*} (source₃ : SourceCollars I₃ M₃ ι₃)
    (u₃ : ι₃ → S₂) (v₃ : ∀ i : ι₃, Fin 2 → TangentSpace (𝓡 2) (u₃ i))
    (a₃ c₃ b₃ d₃ : ℝ)
    {H₄ : Type*} {M₄ B₄ : Type} [TopologicalSpace H₄] [TopologicalSpace M₄] [ChartedSpace H₄ M₄]
    {I₄ : ModelWithCorners ℝ ℝ H₄} [IsManifold I₄ ∞ M₄] [TopologicalSpace B₄]
    [LocallyCompactSpace B₄]
    {n₄ : ℕ} (a₄ : Fin n₄ → E₃) {ι₄ : Type*} (source₄ : SourceCollars I₄ M₄ ι₄)
    (v₄ : Markings n₄ ι₄) (R₄ K₄ : Set E₃)
    {P₄ : Type*} [NormedAddCommGroup P₄] [NormedSpace ℝ P₄]
    (e₄ : P₄ → Diff₃) (k₄ : C(B₄, P₄)) where
  /-- Pillar 1: Direction blowup, polar transitions, blown-up shell & product shell. -/
  blowupShell : DirectionBlowupShellPackage c₁ i₁ a₁ c₁' b₁ d₁
  /-- Pillar 2: Framed exterior & product-germ exterior transport. -/
  productGerm :
    FramedProductGermTransportPackage (disc := disc₂) (ambient := ambient₂) q₂ source₂
  /-- Pillar 3: Polar exterior, moving polar attachments & supported affine motion. -/
  movingPolar :
    MovingPolarAttachmentAffinePackage (U := U₃) (coordinates := coordinates₃)
      (ambient := ambient₃) k₃ source₃ u₃ v₃ a₃ c₃ b₃ d₃
  /-- Pillar 4: Simultaneous polar motion, exterior & projection. -/
  simultaneous : SimultaneousPolarProjectionPackage a₄ source₄ v₄ R₄ K₄ e₄ k₄

/-- Unconditional construction of `PolarBlowupShellMotionMasterAssembly` from the natural
separation, wall-nesting, supported-section, and chamber-clearance hypotheses across all
fifteen annular leaf modules (F l.313–324, 378–398). -/
def mkPolarBlowupShellMotionMasterAssembly
    {V₁ ι₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    (c₁ : ι₁ → V₁) (hc₁ : Injective c₁) (i₁ : ι₁) {a₁ c₁' b₁ d₁ : ℝ}
    (hb₁ : 0 < b₁) (hsep₁ : ∀ j ≠ i₁, b₁ ≤ dist (c₁ i₁) (c₁ j))
    (hd₁ : d₁ ≤ a₁) (hac₁ : a₁ < c₁') (hcb₁ : c₁' < b₁)
    {K₂ N₂ : Type} [TopologicalSpace K₂] [TopologicalSpace N₂] [ChartedSpace K₂ N₂]
    {J₂ : ModelWithCorners ℝ E₃ K₂} [IsManifold J₂ ∞ N₂]
    {n₂ : ℕ} {U₂ : InteriorInputRegion J₂ N₂} {ι₂ : Type}
    {disc₂ : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
    {ambient₂ : TauCeti.Manifold.Orientation J₂ N₂ (Fin 3)}
    (q₂ : ExteriorProductProfile n₂ U₂ ι₂)
    {H₂ M₂ : Type} [TopologicalSpace H₂] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {I₂ : ModelWithCorners ℝ ℝ H₂} [IsManifold I₂ ∞ M₂] (source₂ : SourceCollars I₂ M₂ ι₂)
    (hsec₂ : HasSupportedBallSections n₂ U₂.chamber disc₂ ambient₂)
    (hT₂ : Continuous (fun f : Set.range (fun e : N₂ ≃ₘ⟮J₂, J₂⟯ N₂ => e.toContMDiffMap) =>
      ExteriorProductProfile.ambientTangentLift f.val))
    {n₃ : ℕ} {U₃ : Set E₃}
    {coordinates₃ : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient₃ : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (hU₃ : IsOpen U₃) (k₃ : Fin n₃) {H₃ : Type*} {M₃ : Type} [TopologicalSpace H₃]
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃] {I₃ : ModelWithCorners ℝ ℝ H₃}
    [IsManifold I₃ ∞ M₃] {ι₃ : Type*} (source₃ : SourceCollars I₃ M₃ ι₃)
    (u₃ : ι₃ → S₂) (v₃ : ∀ i : ι₃, Fin 2 → TangentSpace (𝓡 2) (u₃ i))
    {a₃ c₃ b₃ d₃ : ℝ} (hd₃ : d₃ ≤ a₃) (hac₃ : a₃ < c₃) (hcb₃ : c₃ < b₃)
    {H₄ : Type*} {M₄ B₄ : Type} [TopologicalSpace H₄] [TopologicalSpace M₄] [ChartedSpace H₄ M₄]
    {I₄ : ModelWithCorners ℝ ℝ H₄} [IsManifold I₄ ∞ M₄] [TopologicalSpace B₄]
    [LocallyCompactSpace B₄]
    {n₄ : ℕ} (a₄ : Fin n₄ → E₃) {ι₄ : Type*} (source₄ : SourceCollars I₄ M₄ ι₄)
    (v₄ : Markings n₄ ι₄) (R₄ K₄ U₄ : Set E₃)
    (inside₄ : U₄ ⊆ R₄) (clear₄ : Disjoint U₄ K₄)
    {P₄ : Type*} [NormedAddCommGroup P₄] [NormedSpace ℝ P₄]
    (e₄ : P₄ → Diff₃) (k₄ : C(B₄, P₄))
    (fixed₄ : ∀ b, EqOn (e₄ (k₄ b)) id U₄ᶜ)
    (fw₄ : ContDiff ℝ ∞ (fun z : P₄ × E₃ => e₄ z.1 z.2))
    (bw₄ : ContDiff ℝ ∞ (fun z : P₄ × E₃ => (e₄ z.1).symm z.2)) :
    PolarBlowupShellMotionMasterAssembly
      c₁ i₁ a₁ c₁' b₁ d₁ (disc₂ := disc₂) (ambient₂ := ambient₂) q₂ source₂
      (U₃ := U₃) (coordinates₃ := coordinates₃) (ambient₃ := ambient₃)
      k₃ source₃ u₃ v₃ a₃ c₃ b₃ d₃ a₄ source₄ v₄ R₄ K₄ e₄ k₄ where
  blowupShell := mkDirectionBlowupShellPackage c₁ hc₁ i₁ hb₁ hsep₁ hd₁ hac₁ hcb₁
  productGerm := mkFramedProductGermTransportPackage q₂ source₂ hsec₂ hT₂
  movingPolar := mkMovingPolarAttachmentAffinePackage hU₃ k₃ source₃ u₃ v₃ hd₃ hac₃ hcb₃
  simultaneous :=
    mkSimultaneousPolarProjectionPackage a₄ source₄ v₄ R₄ K₄ U₄ inside₄ clear₄
      e₄ k₄ fixed₄ fw₄ bw₄

/-- **Master Cross-Layer Coherence Theorem:**
For any Euclidean framed configuration `b` in an open chamber `U ⊆ R` disjoint from the cut
boundary faces `K`, the local supported affine motion around `b` simultaneously:
1. moves every centre `(b.val i).proj` to `(z.val i).proj` and pushes every linear frame
   `inputFrame i b` onto `inputFrame i z` via its Fréchet derivative,
2. trivializes the simultaneous multi-centre polar exterior as a product over the open
   neighborhood `W` of `b` and yields a Serre fibration, and
3. identifies every prescribed fiber reading with a continuous curve in `DirectionBlowup`
   whose blowdown is the physical core curve (F l.313–324, 381–398). -/
theorem master_configuration_blowup_serre_coherence
    {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {n : ℕ} {U R K : Set E₃}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E₃) E₃ (Fin 3)}
    (hU : IsOpen U) (inside : U ⊆ R) (clear : Disjoint U K)
    (b : LinearInputConfiguration n U coordinates ambient)
    {ι : Type*} (source : SourceCollars I M ι) (v : Markings n ι) :
    ∃ (W : Opens (LinearInputConfiguration n U coordinates ambient))
      (e : SupportedAffineMotion.Changes n → Diff₃)
      (k : C(W, SupportedAffineMotion.Changes n)),
      b ∈ W ∧
      (∀ z : W, ∀ i, e (k z) (b.val i).proj = (z.val.val i).proj) ∧
      (∀ z : W, ∀ i, ∀ u : E₃,
        fderiv ℝ (e (k z)) (b.val i).proj (MovingPolarExterior.inputFrame i b u) =
          MovingPolarExterior.inputFrame i z.val u) ∧
      TopCat.serreFibrations (_root_.TopCat.ofHom
        (SimultaneousPolarMotion.projection (fun i => (b.val i).proj) source R K e k
          (fun z => v.move (fun i => (b.val i).proj) (e (k z))))) ∧
      (∀ f : {f : Readings I M n // Prescribed (fun i => (b.val i).proj) source v R K f},
        ∃ g : C(M, DirectionBlowup (fun i => (b.val i).proj)),
          ∀ x, DirectionBlowup.blowdown (g x) = f.val.1.1 x) := by
  obtain ⟨W, e, k, hb, hctr, hfrm, _, _, hserre⟩ :=
    configuration_neighborhood_simultaneous_bundle hU inside clear b source v
  exact ⟨W, e, k, hb, hctr, hfrm, hserre, fun f =>
    ⟨compatibleToDirectionBlowup (fun i => (b.val i).proj) f.val f.property.compatible,
      blowdown_compatibleToDirectionBlowup (fun i => (b.val i).proj) f.val f.property.compatible⟩⟩

end MasterAssembly

end ExoticS4.Paper.PolarBlowupShellMotionAssembly
