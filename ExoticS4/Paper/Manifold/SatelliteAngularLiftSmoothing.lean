import Batteries.Tactic.OpenPrivate
import ExoticS4.Paper.Manifold.SatelliteSignedDepthSmoothing

/-!
# Relative smoothing of angular lifts on a signed strip

The cutoff depends only on signed depth, so each angular derivative is a
convex combination of the old angular derivative and one. Pairing this lift
with a scalar depth of positive derivative gives an invertible triangular
differential (X l.652–656, 864–883).
-/

open TauCeti Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

open private weight weight_smooth weight_zero weight_one from
  ExoticS4.Paper.Manifold.SatelliteSignedDepthSmoothing

/-- Smooth angular interpolation on the two banks of the lifted collar. -/
def angularSplice (a : ℝ) (L U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  p.1 + weight a p.2 * (U p-p.1) + weight a (-p.2) * (L p-p.1)

/-- The central band has the identity angular coordinate. -/
theorem angularSplice_center {a : ℝ} (ha : 0 < a) (L U : ℝ × ℝ → ℝ)
    (x t : ℝ) (ht : |t| ≤ a) : angularSplice a L U (x,t) = x := by
  simp [angularSplice, weight_zero ha (abs_le.mp ht).2,
    weight_zero ha (by linarith [(abs_le.mp ht).1] : -t ≤ a)]

/-- Exact old angular lift on the positive bank. -/
theorem angularSplice_right {a : ℝ} (ha : 0 < a) (L U : ℝ × ℝ → ℝ)
    (x t : ℝ) (ht : 2 * a ≤ t) : angularSplice a L U (x, t) = U (x, t) := by
  simp [angularSplice,weight_one ha ht,weight_zero ha (by linarith : -t ≤ a)]

/-- Exact old angular lift on the negative bank. -/
theorem angularSplice_left {a : ℝ} (ha : 0 < a) (L U : ℝ × ℝ → ℝ)
    (x t : ℝ) (ht : t ≤ -(2 * a)) : angularSplice a L U (x, t) = L (x, t) := by
  simp [angularSplice,weight_zero ha (by linarith : t ≤ a),weight_one ha (by linarith : 2*a ≤ -t)]

/-- Unit deck translation is preserved on each horizontal line. -/
theorem angularSplice_deck (a : ℝ) (L U : ℝ × ℝ → ℝ) (x t : ℝ)
    (hL : L (x + 1, t) = L (x, t) + 1) (hU : U (x + 1, t) = U (x, t) + 1) :
    angularSplice a L U (x+1,t) = angularSplice a L U (x,t)+1 := by
  simp only [angularSplice,hL,hU]
  ring

/-- The angular splice is jointly smooth on the common extension domain. -/
theorem angularSplice_smooth {S : Set (ℝ × ℝ)} {L U : ℝ × ℝ → ℝ} (a : ℝ)
    (hL : ContDiffOn ℝ ∞ L S) (hU : ContDiffOn ℝ ∞ U S) :
    ContDiffOn ℝ ∞ (angularSplice a L U) S :=
  (contDiff_fst.contDiffOn.add (((weight_smooth a).comp contDiff_snd).contDiffOn.mul
    (hU.sub contDiff_fst.contDiffOn))).add (((weight_smooth a).comp contDiff_snd.neg).contDiffOn.mul
      (hL.sub contDiff_fst.contDiffOn))

/-- The angular partial derivative stays strictly positive on each horizontal
line where the two original angular derivatives are positive. -/
theorem angularSplice_deriv_pos {a : ℝ} (ha : 0 < a) (L U : ℝ × ℝ → ℝ) (x t : ℝ)
    (hL : 0 < deriv (fun z ↦ L (z, t)) x) (hU : 0 < deriv (fun z ↦ U (z, t)) x) :
    0 < deriv (fun z ↦ angularSplice a L U (z,t)) x := by
  have H := (hasDerivAt_id x).add
    ((((differentiableAt_of_deriv_ne_zero hU.ne').hasDerivAt).sub
      (hasDerivAt_id x)).const_mul (weight a t))
  have K := H.add
    ((((differentiableAt_of_deriv_ne_zero hL.ne').hasDerivAt).sub
      (hasDerivAt_id x)).const_mul (weight a (-t)))
  rw [show deriv (fun z ↦ angularSplice a L U (z,t)) x = _ from K.deriv]
  have convex_pos (v w : ℝ) (hv : 0 < v) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 < 1+w*(v-1) := by
    rcases hw₀.eq_or_lt with h|h
    · simp [← h]
    · nlinarith [mul_pos h hv]
  rcases le_total 0 t with hh|hh
  · rw [weight_zero ha (by linarith : -t ≤ a),zero_mul,add_zero]
    exact convex_pos _ _ hU (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [weight_zero ha (by linarith : t ≤ a),zero_mul,add_zero]
    exact convex_pos _ _ hL (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private abbrev plane := 𝓘(ℝ,ℝ × ℝ)

/-- A jointly smooth angular coordinate with positive angular derivative,
paired with a positive-derivative scalar depth, is a smooth local chart. -/
theorem triangular_local {S : Set ℝ} (hS : IsOpen S) {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S)) (hg : ContDiffOn ℝ ∞ g S)
    (x t : ℝ) (ht : t ∈ S) (hθ : 0 < deriv (fun z ↦ F (z, t)) x) (hd : 0 < deriv g t) :
    IsLocalDiffeomorphAt plane plane ∞ (fun p : ℝ × ℝ ↦ (F p,g p.2)) (x,t) := by
  let V : Set (ℝ × ℝ) := Prod.snd ⁻¹' S
  have hV : IsOpen V := hS.preimage continuous_snd
  have hp : (x,t) ∈ V := ht
  have hG := hg.comp contDiff_snd.contDiffOn (s := V) (fun _ h ↦ h)
  have hf := (hF.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hgd := (hg.contDiffAt (hS.mem_nhds ht)).differentiableAt (by simp)
  have hrow := hgd.hasFDerivAt.comp (x,t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,t)))
  have hpair := hf.hasFDerivAt.prodMk hrow
  have hangle := hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  apply isLocalDiffeomorphAt_of_injective_mfderiv (hF.prodMk hG).contMDiffOn hV hp
    BoundarylessManifold.isInteriorPoint (by simp) _ rfl
  rw [mfderiv_eq_fderiv]
  change Function.Injective (fderiv ℝ (fun p : ℝ × ℝ ↦ (F p,(g ∘ Prod.snd) p)) (x,t))
  rw [hpair.fderiv]
  intro v w h
  have hy := congrArg Prod.snd h
  change (fderiv ℝ g t) v.2 = (fderiv ℝ g t) w.2 at hy
  rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv] at hy
  have h₂ : v.2 = w.2 := mul_right_cancel₀ hd.ne' hy
  have hx := congrArg Prod.fst h
  change (fderiv ℝ F (x,t)) v = (fderiv ℝ F (x,t)) w at hx
  have he : v-w = (v.1-w.1) • ((1,0) : ℝ × ℝ) := by ext <;> simp [h₂]
  have hz : (fderiv ℝ F (x,t)) (v-w) = 0 := by rw [map_sub,hx,sub_self]
  rw [he,map_smul] at hz
  have hfirst : deriv (fun z ↦ F (z,t)) x = (fderiv ℝ F (x,t)) (1,0) := hangle.deriv
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hfirst ▸ hθ.ne'))) h₂

/-- Simultaneous relative angular and signed-depth smoothing. The two
coordinates have the same transition band. The central chart keeps the
angle and scales the depth by a positive constant; all points beyond the
transition retain the literal old triangular chart. -/
theorem exists_triangular_smoothing {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S)
    {L U : ℝ × ℝ → ℝ} (hL : ContDiffOn ℝ ∞ L (Prod.snd ⁻¹' S))
    (hU : ContDiffOn ℝ ∞ U (Prod.snd ⁻¹' S))
    (hLd : ∀ x t, t ∈ S → L (x + 1, t) = L (x, t) + 1)
    (hUd : ∀ x t, t ∈ S → U (x + 1, t) = U (x, t) + 1)
    (hL' : ∀ x t, t ∈ S → 0 < deriv (fun z ↦ L (z, t)) x)
    (hU' : ∀ x t, t ∈ S → 0 < deriv (fun z ↦ U (z, t)) x)
    {left right : ℝ → ℝ} (hl : ContDiffOn ℝ ∞ left S) (hr : ContDiffOn ℝ ∞ right S)
    (hl₀ : left 0 = 0) (hr₀ : right 0 = 0) (hl' : 0 < deriv left 0)
    (hr' : 0 < deriv right 0) {R : ℝ} (hR : 0 < R) :
    ∃ (F : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (c a d : ℝ), 0 < c ∧ 0 < a ∧ 2*a < d ∧ d < R ∧
      Ioo (-d) d ⊆ S ∧ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (F p,g p.2)) (Prod.snd ⁻¹' S) ∧
      (∀ x t, |t| ≤ a → (F (x,t),g t) = (x,c*t)) ∧
      (∀ x t, t ≤ -(2*a) → (F (x,t),g t) = (L (x,t),left t)) ∧
      (∀ x t, 2*a ≤ t → (F (x,t),g t) = (U (x,t),right t)) ∧
      (∀ x t, t ∈ S → F (x+1,t) = F (x,t)+1 ∧ 0 < deriv (fun z ↦ F (z,t)) x) ∧
      ∀ x t, t ∈ Ioo (-d) d → 0 < deriv g t ∧
        IsLocalDiffeomorphAt plane plane ∞ (fun p : ℝ × ℝ ↦ (F p,g p.2)) (x,t) := by
  obtain ⟨g,c,a,d,hc,ha,had,hd,hsub,hcenter,hleft,hright,hg,_,hpos⟩ :=
    exists_relative_smoothing hS h₀ hl hr hl₀ hr₀ hl' hr' hR
  let F := angularSplice a L U
  have hf : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) := angularSplice_smooth a hL hU
  have hp (x t : ℝ) (ht : t ∈ S) : 0 < deriv (fun z ↦ F (z,t)) x :=
    angularSplice_deriv_pos ha L U x t (hL' x t ht) (hU' x t ht)
  exact ⟨F,g,c,a,d,hc,ha,had,hd,hsub,hf.prodMk (hg.comp contDiff_snd.contDiffOn fun _ h ↦ h),
    fun x t ht ↦ Prod.ext (angularSplice_center ha L U x t ht) (hcenter t ht),
    fun x t ht ↦ Prod.ext (angularSplice_left ha L U x t ht) (hleft t ht),
    fun x t ht ↦ Prod.ext (angularSplice_right ha L U x t ht) (hright t ht),
    fun x t ht ↦ ⟨angularSplice_deck a L U x t (hLd x t ht) (hUd x t ht),hp x t ht⟩,
    fun x t ht ↦ ⟨(hpos t ht).1,triangular_local hS hf hg x t (hsub ht)
      (hp x t (hsub ht)) (hpos t ht).1⟩⟩

end ExoticS4.KnotBar.SignedDepth
