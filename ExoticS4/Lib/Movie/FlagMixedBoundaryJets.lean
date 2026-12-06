module

public import ExoticS4.Lib.Movie.FlagMixedBranch

/-! # Separate-sheet jets on the partial diagonal

F l.599–601 and S8 l.158. On the resolved boundary the paired sheets supply
the common projection. The separate sheet is evaluated in its own space-time
chart. Regular outer time on the branch makes those evaluation coordinates
invertible on the boundary.
-/

@[expose] public section

namespace ExoticS4.Movie.FlagBranchChart

open Function
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
  {A : FlagFamily M} {s : ℝ} {p : M}

/-- With the paired projection fixed and regular outer time on the branch,
separate-sheet jets independently prescribe the value and the derivative of
the boundary incidence equation (F l.599–601, S8 l.158). -/
theorem exists_separateSheet_boundaryJet (b : FlagBranchChart A s p) (q : M)
    {γ : FlagSourcePlane → FlagProjectionSpace} (hγ : ContDiffAt ℝ ∞ γ 0)
    (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0)
    (v : FlagProjectionSpace) (L : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace) :
    let C (z : ℝ × FlagSourcePlane) :=
      (b.reduced.time (z.1, 0), chartAt FlagSourcePlane q q + z.2)
    let I (z : ℝ × FlagSourcePlane) := b.sheetIncidence q γ (z, 0)
    ∃ a : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace,
      ∀ δ : (ℝ × FlagSourcePlane) → FlagProjectionSpace,
        δ (C 0) = v → HasFDerivAt δ a (C 0) →
        (I 0 - δ (C 0) = I 0 - v) ∧
          fderiv ℝ (fun z => I z - δ (C z)) 0 = fderiv ℝ I 0 - L := by
  dsimp only
  let K := fderiv ℝ b.reduced.time 0 ∘L ContinuousLinearMap.inl ℝ ℝ ℝ
  let D := K.prodMap (ContinuousLinearMap.id ℝ FlagSourcePlane)
  let R := ((K 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ContinuousLinearMap.id ℝ FlagSourcePlane)
  have hK (r : ℝ) : K r = r * K 1 := by
    simpa only [smul_eq_mul, mul_one] using K.map_smul r 1
  have hRD : R ∘L D = ContinuousLinearMap.id ℝ (ℝ × FlagSourcePlane) :=
    ContinuousLinearMap.ext fun z => Prod.ext
      ((congrArg ((K 1)⁻¹ * ·) ((hK z.1).trans (mul_comm z.1 (K 1)))).trans
        (inv_mul_cancel_left₀ ht z.1)) rfl
  have hT : HasFDerivAt (fun σ : ℝ => b.reduced.time (σ, 0)) K 0 :=
    (b.reduced.smooth_time.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun σ : ℝ => (σ, (0 : ℝ))) 0 (hasFDerivAt_prodMk_left (0 : ℝ) (0 : ℝ))
  have hC : HasFDerivAt (fun z : ℝ × FlagSourcePlane =>
      (b.reduced.time (z.1, 0), chartAt FlagSourcePlane q q + z.2)) D 0 :=
    (hT.comp (f := Prod.fst) 0 (ContinuousLinearMap.fst ℝ ℝ FlagSourcePlane).hasFDerivAt).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ FlagSourcePlane).hasFDerivAt.const_add
        (chartAt FlagSourcePlane q q))
  have hI : DifferentiableAt ℝ (fun z : ℝ × FlagSourcePlane => b.sheetIncidence q γ (z, 0)) 0 :=
    ((b.contDiffAt_sheetIncidence hγ).differentiableAt (by simp)).comp
      (f := fun z : ℝ × FlagSourcePlane => (z, (0 : ℝ))) 0
      (hasFDerivAt_prodMk_left (0 : ℝ × FlagSourcePlane) (0 : ℝ)).differentiableAt
  exact ⟨L ∘L R, fun δ hδ hd =>
    ⟨congrArg (b.sheetIncidence q γ (0, 0) - ·) hδ,
      (hI.hasFDerivAt.sub (hd.comp 0 hC)).fderiv.trans
        (by rw [ContinuousLinearMap.comp_assoc, hRD, ContinuousLinearMap.comp_id])⟩⟩

/-- An affine separate-sheet jet can make the boundary equation vanish at
the center with any prescribed differential there (F l.599–601, S8 l.158). -/
theorem exists_affine_boundaryIncidence (b : FlagBranchChart A s p) (q : M)
    {γ : FlagSourcePlane → FlagProjectionSpace} (hγ : ContDiffAt ℝ ∞ γ 0)
    (ht : fderiv ℝ b.reduced.time 0 (1, 0) ≠ 0)
    (D : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace) :
    let I (z : ℝ × FlagSourcePlane) := b.sheetIncidence q γ (z, 0)
    let C (z : ℝ × FlagSourcePlane) :=
      (b.reduced.time (z.1, 0), chartAt FlagSourcePlane q q + z.2)
    ∃ (v : FlagProjectionSpace) (a : (ℝ × FlagSourcePlane) →L[ℝ] FlagProjectionSpace),
      let η (z : ℝ × FlagSourcePlane) := I z - (v + a (C z - C 0))
      η 0 = 0 ∧ fderiv ℝ η 0 = D := by
  dsimp only
  exact
    let c := (b.reduced.time ((0 : ℝ × FlagSourcePlane).1, 0),
      chartAt FlagSourcePlane q q + (0 : ℝ × FlagSourcePlane).2)
    let I (z : ℝ × FlagSourcePlane) := b.sheetIncidence q γ (z, 0)
    let v := I 0
    let ⟨a, ha⟩ := b.exists_separateSheet_boundaryJet q hγ ht v (fderiv ℝ I 0 - D)
    let δ (z : ℝ × FlagSourcePlane) := v + a (z - c)
    have hδ : δ c = v := by simp [δ]
    have hd : HasFDerivAt δ a c := by
      simpa only [δ, Function.comp_apply, ContinuousLinearMap.comp_id] using
        ((a.hasFDerivAt.comp (f := fun z => z - c) c
          ((hasFDerivAt_id c).sub_const c)).const_add v)
    ⟨v, a, by simpa only [I, c, v, δ, sub_self, sub_sub_cancel] using ha δ hδ hd⟩

end ExoticS4.Movie.FlagBranchChart
