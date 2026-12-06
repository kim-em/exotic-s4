/-
Smooth descent to squared half-separation (F l.599–601, S8 §5, T4).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDividedDifference
public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Shear
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Squared separation of an even smooth germ

A signed even function descends jointly in its parameters and the squared
separation. The smooth even representative of its derivative allows iteration
at the closed half-space boundary.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open ContinuousLinearMap Filter Function ProjectionDividedDifference Set
open scoped ContDiff Topology

universe u

variable {P W : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Replace the signed separation by the nonnegative square-root representative
of the unordered pair. The physical reduced domain is the closed half-space. -/
def squareSeparation (g : P × ℝ → W) (z : P × ℝ) : W := g (z.1, Real.sqrt z.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] in
/-- Pulling back by the square recovers the signed function on either sheet. -/
theorem squareSeparation_sq {g : P × ℝ → W}
    (hEven : ∀ p u, g (p, -u) = g (p, u)) (p : P) (u : ℝ) :
    squareSeparation g (p, u ^ 2) = g (p, u) := by
  rw [squareSeparation, Real.sqrt_sq_eq_abs]
  obtain hu | hu := le_total 0 u
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, hEven]

omit [NormedSpace ℝ P] [NormedSpace ℝ W] [CompleteSpace W] in
theorem continuous_squareSeparation {g : P × ℝ → W} (hg : Continuous g) :
    Continuous (squareSeparation g) :=
  hg.comp (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd))

omit [CompleteSpace W] in
private theorem fderiv_even_normal (g : P × ℝ → W) (hg : ContDiff ℝ ∞ g)
    (hEven : ∀ p u, g (p, -u) = g (p, u)) (p : P) (u : ℝ) (v : P × ℝ) :
    fderiv ℝ g (p, u) v = fderiv ℝ g (p, -u) (v.1, -v.2) := by
  let flip := (fst ℝ P ℝ).prod (-snd ℝ P ℝ)
  have heq : g ∘ flip = g := funext fun z => hEven z.1 z.2
  have h := ((hg.differentiable (by simp) (p, -u)).hasFDerivAt.comp (p, u)
    flip.hasFDerivAt)
  rw [heq] at h
  exact congrArg (fun L : P × ℝ →L[ℝ] W => L v) h.fderiv

/-- The inward scalar derivative of the descended function, evaluated in
the signed chart. It has a smooth value at zero by Hadamard division. -/
def squareNormalDerivative (g : P × ℝ → W) (z : P × ℝ) : W :=
  (1 / 2 : ℝ) • dividedDifference (fun q => fderiv ℝ g q (0, 1)) ((z.1, 0), z.2)

/-- Smooth even representative of the differential in the reduced coordinates.
The parameter derivative stays unchanged. The separation derivative is
computed by applying the signed divided difference to the normal derivative. -/
def squareSeparationDifferential (g : P × ℝ → W) (z : P × ℝ) : (P × ℝ) →L[ℝ] W :=
  (fderiv ℝ g z).comp ((inl ℝ P ℝ).comp (fst ℝ P ℝ)) +
    ((toSpanSingletonLIE ℝ W) (squareNormalDerivative g z)).comp (snd ℝ P ℝ)

/-- On the diagonal the ordinary second signed derivative contributes with
the factor one half to the first inward derivative. -/
theorem squareSeparationDifferential_apply_zero (g : P × ℝ → W) (p v : P) (r : ℝ) :
    squareSeparationDifferential g (p, 0) (v, r) =
      fderiv ℝ g (p, 0) (v, 0) +
        (r / 2) • fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) (p, 0) (0, 1) := by
  change _ + r • ((1 / 2 : ℝ) • dividedDifference (fun z => fderiv ℝ g z (0, 1))
    ((p, 0), 0)) = _
  rw [dividedDifference_diagonal, smul_smul, one_div, div_eq_mul_inv]
  rfl

omit [CompleteSpace W] in
theorem contDiff_squareSeparationDifferential {g : P × ℝ → W} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (squareSeparationDifferential g) := by
  have hDeriv : ContDiff ℝ ∞ (fun z => fderiv ℝ g z) := hg.fderiv_right (by simp)
  have hSlice : ContDiff ℝ ∞ (fun z => fderiv ℝ g z (0, 1)) :=
    (ContinuousLinearMap.apply ℝ W ((0, 1) : P × ℝ)).contDiff.comp hDeriv
  have hNormal : ContDiff ℝ ∞ (squareNormalDerivative g) :=
    contDiff_const.smul ((smooth_dividedDifference hSlice).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
  exact (hDeriv.clm_comp (contDiff_const (c := (inl ℝ P ℝ).comp (fst ℝ P ℝ)))).add
    (((toSpanSingletonLIE ℝ W).toContinuousLinearEquiv.contDiff.comp hNormal).clm_comp
      (contDiff_const (c := snd ℝ P ℝ)))

theorem even_squareSeparationDifferential {g : P × ℝ → W} (hg : ContDiff ℝ ∞ g)
    (hEven : ∀ p u, g (p, -u) = g (p, u)) (p : P) (u : ℝ) :
    squareSeparationDifferential g (p, -u) = squareSeparationDifferential g (p, u) := by
  have hSlice : ContDiff ℝ ∞ (fun z => fderiv ℝ g z (0, 1)) :=
    (ContinuousLinearMap.apply ℝ W ((0, 1) : P × ℝ)).contDiff.comp
      (hg.fderiv_right (by simp))
  have hNormal : squareNormalDerivative g (p, -u) = squareNormalDerivative g (p, u) :=
    congrArg ((1 / 2 : ℝ) • ·) (dividedDifference_even hSlice p 0 u)
  apply ContinuousLinearMap.ext
  intro v
  have hTangential := fderiv_even_normal g hg hEven p u (v.1, 0)
  simpa [squareSeparationDifferential, hNormal] using
    congrArg (fun w => w + v.2 • squareNormalDerivative g (p, u)) hTangential.symm

private theorem squareNormalDerivative_of_ne {g : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u))
    (p : P) {u : ℝ} (hu : u ≠ 0) :
    squareNormalDerivative g (p, u) = (1 / (2 * u) : ℝ) • fderiv ℝ g (p, u) (0, 1) := by
  let d : P × ℝ → W := fun q => fderiv ℝ g q (0, 1)
  have hd : ContDiff ℝ ∞ d :=
    (ContinuousLinearMap.apply ℝ W ((0, 1) : P × ℝ)).contDiff.comp
      (hg.fderiv_right (by simp))
  have hNeg : ((0 : P), -(1 : ℝ)) = -((0, 1) : P × ℝ) := by simp
  have hOdd : d (p, -u) = -d (p, u) := by
    have h := fderiv_even_normal g hg hEven p u (0, 1)
    change d (p, u) = fderiv ℝ g (p, -u) (0, -1) at h
    rw [hNeg, map_neg] at h
    exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)
  have h := centeredDifference_eq hd p 0 u
  have hScaled : (2 : ℝ) • d (p, u) =
      (2 * u) • dividedDifference d ((p, 0), u) := by
    simpa only [centeredDifference, zero_add, zero_sub, hOdd, sub_neg_eq_add, two_smul] using h
  have hCancel : d (p, u) = u • dividedDifference d ((p, 0), u) :=
    smul_right_injective W (by norm_num : (2 : ℝ) ≠ 0) (hScaled.trans (smul_smul _ _ _).symm)
  change (1 / 2 : ℝ) • dividedDifference d ((p, 0), u) = _ • d (p, u)
  rw [hCancel, smul_smul]
  congr 1
  field_simp

theorem hasFDerivAt_squareSeparation {g : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u))
    {z : P × ℝ} (hz : 0 < z.2) :
    HasFDerivAt (squareSeparation g) (squareSeparation (squareSeparationDifferential g) z) z := by
  let u := Real.sqrt z.2
  let k := (1 / (2 * u) : ℝ)
  let L := (fst ℝ P ℝ).prod ((toSpanSingleton ℝ k).comp (snd ℝ P ℝ))
  have hu : u ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hRoot : HasFDerivAt (fun t : P × ℝ => (t.1, Real.sqrt t.2)) L z :=
    hasFDerivAt_fst.prodMk
      ((Real.hasDerivAt_sqrt hz.ne').hasFDerivAt.comp z hasFDerivAt_snd)
  have h := (hg.differentiable (by simp) (z.1, u)).hasFDerivAt.comp z hRoot
  have hEq : (fderiv ℝ g (z.1, u)).comp L =
      squareSeparation (squareSeparationDifferential g) z := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.prod_apply,
      coe_fst', coe_snd',
      toSpanSingleton_apply, smul_eq_mul, squareSeparation, squareSeparationDifferential,
      add_apply, inl_apply, toSpanSingletonLIE_apply]
    change fderiv ℝ g (z.1, u) (v.1, v.2 * k) =
      fderiv ℝ g (z.1, u) (v.1, 0) + v.2 • squareNormalDerivative g (z.1, u)
    rw [squareNormalDerivative_of_ne hg hEven _ hu, smul_smul]
    change _ = _ + (v.2 * k) • fderiv ℝ g (z.1, u) (0, 1)
    rw [← map_smul, ← map_add]
    congr 1
    simp
  exact hEq ▸ h

/-- The same differential extends to the diagonal from the convex physical
side, with no singular division by the half-separation. -/
theorem hasFDerivWithinAt_squareSeparation {g : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u)) (z : P × ℝ) :
    HasFDerivWithinAt (squareSeparation g) (squareSeparation (squareSeparationDifferential g) z)
      (univ ×ˢ Ici 0) z := by
  let inside : Set (P × ℝ) := univ ×ˢ Ioi 0
  have hInside : IsOpen inside := isOpen_univ.prod isOpen_Ioi
  have hConvex : Convex ℝ inside := convex_univ.prod (convex_Ioi _)
  have hClosure : closure inside = univ ×ˢ Ici 0 := by
    simp [inside, closure_prod_eq, closure_Ioi]
  have hDiff : DifferentiableOn ℝ (squareSeparation g) inside :=
    fun _ hy => (hasFDerivAt_squareSeparation hg hEven hy.2).differentiableAt.differentiableWithinAt
  have hCont := continuous_squareSeparation hg.continuous
  have hDerivativeCont :=
    continuous_squareSeparation (contDiff_squareSeparationDifferential hg).continuous
  have hDeriv : Tendsto (fderiv ℝ (squareSeparation g)) (𝓝[inside] z)
      (𝓝 (squareSeparation (squareSeparationDifferential g) z)) :=
    hDerivativeCont.continuousWithinAt.congr'
      ((show ∀ᶠ y in 𝓝[inside] z, y ∈ inside from self_mem_nhdsWithin).mono
        fun _ hy => (hasFDerivAt_squareSeparation hg hEven hy.2).fderiv.symm)
  rw [← hClosure]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hDiff hConvex hInside
    (fun _ _ => hCont.continuousWithinAt) hDeriv

private theorem contDiffOn_squareSeparation_nat (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {g : P × ℝ → W}, ContDiff ℝ ∞ g → (∀ p u, g (p, -u) = g (p, u)) →
      ContDiffOn ℝ n (squareSeparation g) (univ ×ˢ Ici 0) := by
  induction n with
  | zero =>
    intro W _ _ _ g hg _
    exact contDiffOn_zero.mpr (continuous_squareSeparation hg.continuous).continuousOn
  | succ n ih =>
    intro W _ _ _ g hg hEven
    have hUnique : UniqueDiffOn ℝ ((univ : Set P) ×ˢ Ici (0 : ℝ)) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderivWithin hUnique).mpr
      ⟨fun z _ => (hasFDerivWithinAt_squareSeparation hg hEven z).differentiableWithinAt,
        fun hn => (WithTop.coe_ne_top hn).elim, ?_⟩
    exact (ih (contDiff_squareSeparationDifferential hg)
      (even_squareSeparationDifferential hg hEven)).congr
        (fun z hz => (hasFDerivWithinAt_squareSeparation hg hEven z).fderivWithin
          (hUnique z hz))

/-- Smooth joint descent on the closed unordered half-space. This applies to
the even signed charts of S8 §5, including their time and height functions. -/
theorem contDiffOn_squareSeparation {g : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u)) :
    ContDiffOn ℝ ∞ (squareSeparation g) (univ ×ˢ Ici 0) :=
  contDiffOn_infty.mpr fun n => contDiffOn_squareSeparation_nat n hg hEven

/-- Seeley extension with the half-space coordinate last, as in the unordered
double-incidence coordinates of S8 l.125–136. -/
theorem exists_contDiff_eqOn_nonnegativeSeparation {f : P × ℝ → W}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Ici 0)) :
    ∃ F : P × ℝ → W, ContDiff ℝ ∞ F ∧ EqOn F f (univ ×ˢ Ici 0) := by
  let fSwap : ℝ × P → W := fun z => f z.swap
  have hSwap : ContDiffOn ℝ ∞ fSwap (TauCeti.HalfSpaceExtension.upperHalfSpace P) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun z hz =>
      ⟨mem_univ _, TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz⟩
  exact ⟨fun z => TauCeti.HalfSpaceExtension.seeleyExtension fSwap z.swap,
    (TauCeti.HalfSpaceExtension.contDiff_seeleyExtension hSwap).comp
      (contDiff_snd.prodMk contDiff_fst),
    fun z hz => TauCeti.HalfSpaceExtension.seeleyExtension_eqOn_upperHalfSpace fSwap
      (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr hz.2)⟩

/-- The first derivative of any smooth extension is determined on the closed
physical half-space, in particular in the inward direction on the diagonal
(S8 l.129–136). -/
theorem fderiv_squareSeparation_extension {g F : P × ℝ → W}
    (hg : ContDiff ℝ ∞ g) (hEven : ∀ p u, g (p, -u) = g (p, u))
    {z : P × ℝ} (hz : 0 ≤ z.2) (hF : DifferentiableAt ℝ F z)
    (hEq : EqOn F (squareSeparation g) (univ ×ˢ Ici 0)) :
    fderiv ℝ F z = squareSeparation (squareSeparationDifferential g) z := by
  have hmem : z ∈ (univ : Set P) ×ˢ Ici (0 : ℝ) := ⟨mem_univ _, hz⟩
  have hUnique := (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)) z hmem
  exact (hF.hasFDerivAt.hasFDerivWithinAt.fderivWithin hUnique).symm.trans
    (((hasFDerivWithinAt_squareSeparation hg hEven z).congr' hEq hmem).fderivWithin hUnique)

/-- A smooth signed chart near a fixed point of the sheet involution has
a smooth representative on the closed half-space. Only the local symmetry
and local smoothness of the signed chart are needed (S8 §§3, 5). -/
theorem exists_squareSeparation_of_even_germ [FiniteDimensional ℝ P]
    {g : P × ℝ → W} {p : P} {U : Set (P × ℝ)}
    (hU : IsOpen U) (hp : (p, 0) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hEven : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), g (z.1, -z.2) = g z) :
    ∃ H : P × ℝ → W, ContDiffOn ℝ ∞ H (univ ×ˢ Ici 0) ∧
      ∀ᶠ z in 𝓝 (p, (0 : ℝ)), H (z.1, z.2 ^ 2) = g z := by
  obtain ⟨f, hf, -, hfEq⟩ := exists_contDiff_extension_near_compact hg hU
    (isCompact_singleton (x := (p, (0 : ℝ)))) (singleton_subset_iff.mpr hp)
  let flip : P × ℝ → P × ℝ := fun z => (z.1, -z.2)
  have hFlip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
  let evenPart (z : P × ℝ) := (1 / 2 : ℝ) • (f z + f (flip z))
  have hSmooth : ContDiff ℝ ∞ evenPart :=
    contDiff_const.smul (hf.add (hf.comp hFlip))
  have hSymm (q : P) (u : ℝ) : evenPart (q, -u) = evenPart (q, u) := by
    simp [evenPart, flip, add_comm]
  refine ⟨squareSeparation evenPart, contDiffOn_squareSeparation hSmooth hSymm, ?_⟩
  have hNear := hfEq (p, 0) (mem_singleton (p, (0 : ℝ)))
  have hTendsto : Tendsto flip (𝓝 (p, (0 : ℝ))) (𝓝 (p, (0 : ℝ))) := by
    simpa [flip] using (hFlip.continuous.continuousAt (x := (p, (0 : ℝ)))).tendsto
  filter_upwards [hNear, hNear.comp_tendsto hTendsto, hEven] with z hz hzFlip hzEven
  rw [squareSeparation_sq hSymm]
  change (1 / 2 : ℝ) • (f z + f (flip z)) = g z
  change f (flip z) = g (flip z) at hzFlip
  rw [hz, hzFlip, show g (flip z) = g z from hzEven, ← two_smul ℝ, smul_smul]
  norm_num

/-- An even signed germ has a smooth representative across the entire
squared-separation boundary, agreeing with the signed germ after pullback.
The variables in `P` can include perturbation parameters (S8 §§3, 5). -/
theorem exists_smooth_squareSeparation_of_even_germ [FiniteDimensional ℝ P]
    {g : P × ℝ → W} {p : P} {U : Set (P × ℝ)}
    (hU : IsOpen U) (hp : (p, 0) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hEven : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), g (z.1, -z.2) = g z) :
    ∃ H : P × ℝ → W, ContDiff ℝ ∞ H ∧
      ∀ᶠ z in 𝓝 (p, (0 : ℝ)), H (z.1, z.2 ^ 2) = g z := by
  obtain ⟨f, hf, hfg⟩ := exists_squareSeparation_of_even_germ hU hp hg hEven
  obtain ⟨H, hH, hHf⟩ := exists_contDiff_eqOn_nonnegativeSeparation hf
  exact ⟨H, hH, hfg.mono fun z hz => (hHf ⟨mem_univ _, sq_nonneg _⟩).trans hz⟩

omit [CompleteSpace W] in
/-- In the transverse partial-diagonal incidence of S8 l.158, a rank-one
change of the separate sheet's derivative preserves transversality and
shifts the inward time slope by the perturbation size. Here `A` is the
boundary derivative in time and the separate sheet variables. -/
theorem mixedSeparateSheet_shear_slope (A : (ℝ × P) ≃L[ℝ] W)
    (inward : W) (read : P →L[ℝ] ℝ) (ε : ℝ) (hread : read (A.symm (-inward)).2 = 1) :
    let perturbed := (ε • read).shearEquiv.trans A
    (∀ z, perturbed z = A z + (ε * read z.2) • A (1, 0)) ∧
      (perturbed.symm (-inward)).1 = (A.symm (-inward)).1 - ε := by
  refine ⟨fun z => ?_, ?_⟩
  · have hShear : (ε • read).shearEquiv z = z + (ε * read z.2) • ((1, 0) : ℝ × P) := by
      ext <;> simp [smul_eq_mul]
    change A ((ε • read).shearEquiv z) = _
    rw [hShear, map_add, map_smul]
  · change ((ε • read).shearEquiv.symm (A.symm (-inward))).1 = _
    simp only [shearEquiv_symm_apply, smul_apply, smul_eq_mul, hread, mul_one]

end ExoticS4.Movie
