module

public import ExoticS4.Lib.Annular.ProductShell
public import ExoticS4.Lib.Annular.FramedExteriorTransport
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed tangles on the polar collar of a genuine input

The product-radius diffeomorphism, including its final zero radius, carries an
actual geometric framed exterior in the polar cylinder to the one with the new
wall. The angular factor can be the whole sphere of directions. All radii at
and beyond the outer wall stay fixed.
-/

@[expose] public noncomputable section

open Set Filter Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.BlownUpShell

variable {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace A] [ChartedSpace H A] [IsManifold J ∞ A]
  {ι : Type*} (u : ι → A) (v : ∀ i : ι, Fin 2 → TangentSpace J (u i))

local notation "JP" => ModelWithCorners.prod 𝓘(ℝ) J

/-- Genuine angular marks and tangent representatives on a polar cylinder. -/
def polarMarkings (a : ℝ) : TargetCollars JP (ℝ × A) ι where
  ray i := ⟨fun t => (a + (t : ℝ), u i),
    (contMDiff_const.add contMDiff_subtypeVal_Icc).prodMk contMDiff_const⟩
  frame i j := ⟨fun t => ⟨(a + (t : ℝ), u i), (0, v i j)⟩,
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)).comp
        (contMDiff_const.add contMDiff_subtypeVal_Icc)).prodMk
        (contMDiff_const (c := (⟨u i, v i j⟩ : TangentBundle J A))))⟩
  frame_base _ _ _ := rfl

variable {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)

local notation "φ" => Diffeomorph.prodCongr (productRadius hd hcb) (Diffeomorph.refl J A ∞)

include hac in
omit [FiniteDimensional ℝ E] in
/-- The marked ray and its two angular vectors transport at every point
of a germ, including the endpoint at radius zero (F l.388–393). -/
theorem polar_carries : CarriesCollars φ (polarMarkings u v a) (polarMarkings u v d) := by
  intro i
  have ht : ∀ᶠ t : unitInterval in 𝓝 0, productRadius hd hcb (a + (t : ℝ)) = d + t :=
    (continuous_subtypeVal.tendsto (0 : unitInterval)).eventually (productRadius_ray hd hac hcb)
  filter_upwards [ht] with t hr
  refine ⟨Prod.ext hr rfl, fun j => ?_⟩
  let w : TangentBundle J A := ⟨u i, v i j⟩
  have he : φ ∘ (fun y : A => (a + (t : ℝ), y)) = fun y => (d + (t : ℝ), y) :=
    funext fun _ => Prod.ext hr rfl
  have chain := tangentMap_comp_at (f := fun y : A => (a + (t : ℝ), y)) (g := φ) w
    ((φ).contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [he] at chain
  simp only [tangentMap_prod_right] at chain
  exact chain.symm

variable {K M : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ ℝ K}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold I ∞ M] (source : SourceCollars I M ι)

include hac in
omit [FiniteDimensional ℝ E] [IsManifold J ∞ A] in
/-- Membership in the retained side and the wall after the shell translation. -/
theorem polarWallTests :
    (∀ z : ℝ × A, d ≤ (φ z).1 ↔ a ≤ z.1) ∧
      (∀ z : ℝ × A, (φ z).1 = d ↔ z.1 = a) := by
  have ha : productRadius hd hcb a = d := by
    rw [productRadius_inner hd hcb hac.le]
    ring
  have mono : StrictMono (productRadius hd hcb) := by
    intro x y hxy
    simp only [productRadius, radiusDiffeomorph_apply]
    exact strictMono_moveRadius (by linarith) hcb hxy
  constructor
  · intro z
    change d ≤ productRadius hd hcb z.1 ↔ a ≤ z.1
    exact (congrArg (fun r => r ≤ productRadius hd hcb z.1) ha).symm.to_iff.trans mono.le_iff_le
  · intro z
    change productRadius hd hcb z.1 = d ↔ z.1 = a
    exact (congrArg (fun r => productRadius hd hcb z.1 = r) ha).symm.to_iff.trans
      mono.injective.eq_iff

/-- F 388–393. The shell translation on the parametrized curve and both
tangent representatives before quotienting source or framing choices. -/
def parametrizedPolarComparison :
    FramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a} ≃ₜ
      FramedExterior source (polarMarkings u v d) {z | d ≤ z.1} {z | z.1 = d} :=
  framedExteriorHomeomorph φ (polar_carries u v hd hac hcb)
    (polarWallTests (J := J) hd hac hcb).1 (polarWallTests (J := J) hd hac hcb).2

/-- F l.388–393. The geometric tangle spaces of the doubled polar cylinder,
restricted to the retained side of each wall, are homeomorphic. The case
d = 0 compares the positive input wall to its whole sphere of directions. -/
def polarExteriorComparison :
    GeometricFramedExterior source (polarMarkings u v a) {z | a ≤ z.1} {z | z.1 = a} ≃ₜ
      GeometricFramedExterior source (polarMarkings u v d) {z | d ≤ z.1} {z | z.1 = d} :=
  geometricExteriorHomeomorph φ (polar_carries u v hd hac hcb)
    (polarWallTests (J := J) hd hac hcb).1 (polarWallTests (J := J) hd hac hcb).2

end ExoticS4.Annular.BlownUpShell
