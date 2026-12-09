module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import ExoticS4.Lib.Topology.CurveRounding

/-! # Relative rounding of a four-corner curve in a smooth surface -/

public noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.External.DiffTop

/-! ### The analytic heart of the rounding

Wall's smoothing (Wall, *Differential Topology*, §2.6, immediately after Proposition 2.6.4,
p. 62) replaces, near each of the four corners, the two axis rays by the graph of a smooth
function that coincides with `|x|` away from the origin and is `C^∞` at the origin. The model
profile is `fun x ↦ √(x² + ε² · H (1 - x² / ε²))`, where `H = Real.smoothTransition`. We record
the two facts needed downstream: the profile is `C^∞`, and it agrees with `|x|` for `|x| ≥ ε`.
The rounding itself is `ExoticS4.CurveRound.exists_round`. -/

/-- Model smoothing of `|x|` at the scale `ε`: the graph of this function rounds a corner
inside the band `|x| ≤ ε` and agrees with `|x|` outside it. -/
def cornerModel (ε x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2))

/-- The corner model is `C^∞` for a positive rounding radius: the smooth cutoff vanishes where
`x²` is small, so the radicand is everywhere positive and `ContDiff.sqrt` applies. -/
theorem contDiff_cornerModel {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (cornerModel ε) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (1 : ℝ) - x ^ 2 / ε ^ 2) :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const _)
  have h2 : ContDiff ℝ ∞
      (fun x : ℝ => x ^ 2 + ε ^ 2 * Real.smoothTransition (1 - x ^ 2 / ε ^ 2)) :=
    (contDiff_id.pow 2).add (contDiff_const.mul (Real.smoothTransition.contDiff.comp h1))
  apply h2.sqrt
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [pow_two]
    rw [zero_mul, zero_div, sub_zero, Real.smoothTransition.one_of_one_le le_rfl, mul_one,
      zero_add]
    exact mul_ne_zero (ne_of_gt hε) (ne_of_gt hε)
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _))).ne'

/-- Outside the rounding band the model coincides with the absolute value, so the spliced
curve agrees with the original corner arcs outside the corner disk. -/
theorem cornerModel_eq_abs {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    cornerModel ε x = |x| := by
  have hsq : ε ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hε.le hx 2
  have harg : 1 - x ^ 2 / ε ^ 2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa [one_mul] using hsq))
  rw [cornerModel, Real.smoothTransition.zero_of_nonpos harg, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]

/-- The open parameter interval of an edge of the curve (X l.1619–1624). -/
abbrev edgeInterior : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- Restrict a closed parametrized arc to its regular open part (X l.1619–1624). -/
def edgeInteriorMap {S : Type*} [TopologicalSpace S] (γ : C(I,S)) (t : edgeInterior) : S :=
  γ ⟨t.val,t.property.1.le,t.property.2.le⟩

/-- Surface-curve application of the graph smoothing construction in C. T. C. Wall,
*Differential Topology*, §2.6, immediately after Proposition 2.6.4 (p. 62).
Used at X l.1619–1624.
The embedded circle is covered by four arcs with regular smooth interiors. At each
vertex the curve is carried into the two coordinate axes by a local diffeomorphism.
In a sufficiently small disk its two incident arms occupy two distinct half axes.
Round adjacent half axes by a smooth graph over the diagonal, interpolating from
the absolute value and keeping the ends fixed. Opposite half axes already form a line.
The disks can be chosen inside the four supplied neighborhoods. The resulting compact
smooth circle admits a smooth regular parametrization in the original orientation
(Milnor, *Topology from the Differentiable Viewpoint*, Appendix, classification of
one-manifolds). Any orientation-preserving change of circle parameter is isotopic to
the identity. The exterior equality is therefore on images throughout the isotopy. -/
theorem exists_round_fourCornerCircle {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (c : C(Circle,S)) (hc : IsEmbedding c)
    (v : Bool × Bool → S) (_hv : Function.Injective v) (hvertices : range v ⊆ range c)
    (γ : Bool × Bool → C(I,S)) (hemb : ∀ i, IsEmbedding (γ i))
    (hcover : range c = ⋃ i, range (γ i))
    (hends : ∀ i, γ i 0 ∈ range v ∧ γ i 1 ∈ range v)
    (hreg : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (edgeInteriorMap (γ i)))
    (himm : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ) (𝓡 2) (edgeInteriorMap (γ i)) t))
    (hcross : ∀ i, ∃ f : S → Circle × Circle,
      IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ f (v i) ∧
      ∀ᶠ q in 𝓝[range c] (v i), (f q).1 = (f (v i)).1 ∨ (f q).2 = (f (v i)).2)
    (U : Bool × Bool → Opens S) (hU : ∀ i, v i ∈ U i)
    (hdisj : Pairwise fun i j => Disjoint (U i : Set S) (U j)) :
    ∃ d : C(Circle,S), IsEmbedding d ∧ ContMDiff (𝓡 1) (𝓡 2) ∞ d ∧
      (∀ z, Function.Injective (mfderiv (𝓡 1) (𝓡 2) d z)) ∧
      ∃ H : c.Homotopy d, ∀ t : I, IsEmbedding (fun z => H (t,z)) ∧
        range (fun z => H (t,z)) \ (⋃ i, (U i : Set S)) = range c \ (⋃ i, (U i : Set S)) :=
  CurveRound.exists_round c hc v hvertices γ hemb hcover hends hreg himm hcross U hU hdisj

end ExoticS4.External.DiffTop
