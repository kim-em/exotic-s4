module

public import ExoticS4.Lib.Movie.MM6GeometricIncidence
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation

/-!
# Height collisions at a constrained Morse point

F l.587–601. On the MM7 reduced half-plane the constrained site is the endpoint.
For MM12/13 put the branch at the origin of each source slice, with depth the
last coordinate. For MM14/15 straighten the double to the line `x = 0`, with
its tangent the last coordinate. In both cases eliminating that last variable
by its critical equation compares two values of the same physical height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped ContDiff Topology

/-- In a time-normalized MM7 chart the R2 is the unique fiber critical point
and has different height from the R1 endpoint away from the collision.
Only positive values of its coordinate represent actual pairs (F l.599–601). -/
theorem exists_boundary_critical_gap {H : ℝ × ℝ → ℝ} (hH : ContDiffAt ℝ ∞ H 0)
    (hm : FlagConfiguration.IsMorseDoubleHeight H)
    (hp : deriv (fun s => deriv (fun x => H (s, x)) 0) 0 ≠ 0) :
    ∃ a : ℝ → ℝ, a 0 = 0 ∧
      (∀ᶠ z : ℝ × ℝ in 𝓝 0, deriv (fun x => H (z.1, x)) z.2 = 0 ↔ z.2 = a z.1) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), H (s, 0) = H (s, a s) → s = 0) ∧
      deriv a 0 ≠ 0 :=
  let ⟨c, hc, ht, ha, hgraph⟩ := exists_mm6Chart_of_passage (r := fun _ => 0)
    hH contDiffAt_const rfl hm hp
  have hs : c.speed ≠ 0 := fun hz => c.transverse (by simp [c.slope_deriv_eq, hz])
  ⟨c.pair, ha, by simpa only [hc] using hgraph,
    by simpa only [hc, ht] using c.eventually_height_eq_imp,
    by simpa [MM6HeightChart.speed, ht] using hs⟩

namespace MorseCollision

/-- Actual height derivatives in a centered, time-preserving chart with
coordinates `((s,x),v)` (F l.599–601). -/
def xSlope (H : (ℝ × ℝ) × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  fderiv ℝ H z ((0, 1), 0)

/-- The vertical equation eliminated before comparing heights (F l.599–601). -/
def vSlope (H : (ℝ × ℝ) × ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  deriv (fun v => H (z.1, v)) z.2

/-- The determinant after eliminating the vertical equation. Taking the
direction `(0,1)` gives the spatial Hessian determinant. Taking `(1,0)` gives
the passage minor at the constrained site (F l.599–601, MM12–15). -/
def minor (H : (ℝ × ℝ) × ℝ → ℝ) (d : ℝ × ℝ) : ℝ :=
  fderiv ℝ (xSlope H) 0 (d, 0) * fderiv ℝ (vSlope H) 0 (0, 1) -
    fderiv ℝ (xSlope H) 0 (0, 1) * fderiv ℝ (vSlope H) 0 (d, 0)

private theorem split_apply {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ} (d : ℝ × ℝ) (k : ℝ) :
    L (d, k) = L (d, 0) + k * L (0, 1) :=
  have e : (d, k) = (d, 0) + k • ((0, 1) : (ℝ × ℝ) × ℝ) := by simp
  (congrArg L e).trans (by rw [map_add, map_smul, smul_eq_mul])

/-- The reduced slope is the original horizontal slope on the vertical
critical graph. Its derivatives satisfy the undivided Schur complement
identity in every base direction (F l.599–601). -/
theorem exists_critical_reduction {H : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hHW : ContDiffOn ℝ ∞ H W)
    (hv : vSlope H 0 = 0)
    (hpiv : iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0) :
    ∃ u : (ℝ × ℝ) → ℝ, u 0 = 0 ∧ ContDiffAt ℝ ∞ u 0 ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), vSlope H z = 0 ↔ z.2 = u z.1) ∧
      let g (z : ℝ × ℝ) := H (z, u z)
      let G (z : ℝ × ℝ) := deriv (fun x => g (z.1, x)) z.2
      (∀ᶠ z in 𝓝 (0 : ℝ × ℝ), G z = xSlope H (z, u z)) ∧
      ∀ d, fderiv ℝ G 0 d * fderiv ℝ (vSlope H) 0 (0, 1) = minor H d :=
  have hH := hHW.contDiffAt hW
  have hdv : deriv (fun v : ℝ => H (0, v)) 0 = 0 := hv
  have hcrit : fderiv ℝ (fun v : ℝ => H (0, v)) 0 = 0 :=
    ContinuousLinearMap.ext fun v => by simp [hdv]
  let ⟨u, U, hU, hU0, hu0, huU, _, _, hgraph⟩ := exists_vertical_critical_section_of_contDiffOn
    (n := ∞) (a := (0 : ℝ × ℝ)) (c := (0 : ℝ)) hW (by simpa using hHW) hcrit
    (isInvertible_fderiv_fderiv_iff_iteratedDeriv_two_ne_zero.mpr hpiv) (by simp)
  have hu := huU.contDiffAt (hU.mem_nhds hU0)
  let graph (z : ℝ × ℝ) := (z, u z)
  have hg0 : graph 0 = 0 := Prod.ext rfl hu0
  have hg : ContDiffAt ℝ ∞ graph 0 := contDiffAt_id.prodMk hu
  have hp : ∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), vSlope H z = 0 ↔ z.2 = u z.1 :=
    hgraph.mono fun z hz => (show vSlope H z = 0 ↔ fderiv ℝ (fun v => H (z.1, v)) z.2 = 0 from
      ⟨fun hd => ContinuousLinearMap.ext fun v => by simp [vSlope] at hd; simp [hd],
        fun hd => by simp [vSlope, ← fderiv_apply_one_eq_deriv, hd]⟩).trans hz
  have tg : Tendsto graph (𝓝 0) (𝓝 0) := hg0 ▸ hg.continuousAt.tendsto
  have zero : (fun z => vSlope H (graph z)) =ᶠ[𝓝 0] fun _ => 0 :=
    (tg.eventually hp).mono fun _ hz => hz.mpr rfl
  let G (z : ℝ × ℝ) := deriv (fun x => H (graph (z.1, x))) z.2
  have slope : G =ᶠ[𝓝 0] fun z => xSlope H (graph z) :=
    ((tg.eventually (hH.eventually_differentiableAt (by simp))).and
      ((hu.eventually_differentiableAt (by simp)).and zero)).mono fun z ⟨hd, du, hzero⟩ =>
        let dx := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
        let k := fderiv ℝ u z (0, 1)
        have line : HasDerivAt (fun x => graph (z.1, x)) ((0, 1), k) z.2 :=
          dx.prodMk (du.hasFDerivAt.comp_hasDerivAt z.2 dx)
        have vert := hd.hasFDerivAt.comp_hasDerivAt (graph z).2
          (hasDerivAt_const (graph z).2 z |>.prodMk
          (hasDerivAt_id (graph z).2))
        have dv : fderiv ℝ H (graph z) (0, 1) = 0 := vert.deriv.symm.trans hzero
        (hd.hasFDerivAt.comp_hasDerivAt z.2 line).deriv.trans
          (by simp [split_apply (0, 1) k, dv, xSlope])
  have hX : DifferentiableAt ℝ (xSlope H) 0 :=
    ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hV : DifferentiableAt ℝ (vSlope H) 0 :=
    (hH.contDiffAt_deriv_snd (m := ∞) (by simp)).differentiableAt (by simp)
  have graphD := hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ)
    |>.prodMk (hu.differentiableAt (by simp)).hasFDerivAt
  have hXD := ((hg0.symm ▸ hX.hasFDerivAt).comp 0 graphD).congr_of_eventuallyEq slope
  have hVD := ((hg0.symm ▸ hV.hasFDerivAt).comp 0 graphD).congr_of_eventuallyEq zero.symm
  ⟨u, hu0, hu, hp, slope, fun d =>
    let k := fderiv ℝ u 0 d
    have eqX : fderiv ℝ G 0 d = fderiv ℝ (xSlope H) 0 (d, k) := by
      simpa [graph, G, k, hu0, Prod.mk_zero_zero] using
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d) hXD.fderiv
    have eqV : fderiv ℝ (vSlope H) 0 (d, k) = 0 := by
      simpa [graph, G, k, hu0, Prod.mk_zero_zero] using
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L d)
          (hVD.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)))
    calc
      fderiv ℝ G 0 d * _ = _ := congrArg (· * fderiv ℝ (vSlope H) 0 (0, 1))
        (eqX.trans (split_apply d k))
      _ = minor H d := by
        unfold minor; linear_combination fderiv ℝ (xSlope H) 0 (0, 1) *
          ((split_apply (L := fderiv ℝ (vSlope H) 0) d k).symm.trans eqV)⟩

/-- Rank of the two raw gradient rows restricted to a base direction and
the vertical direction forces the corresponding elimination minor to be
nonzero. Spatial source rank uses `d=(0,1)`. Passage rank on a straightened
double uses `d=(1,0)` (F l.599–601, MM14/15). -/
theorem minor_ne_of_gradient_rank {H : (ℝ × ℝ) × ℝ → ℝ} (d : ℝ × ℝ)
    (hp : fderiv ℝ (vSlope H) 0 (0, 1) ≠ 0)
    (hr : Function.Surjective (fun k : ℝ × ℝ =>
      (fderiv ℝ (xSlope H) 0 (k.1 • d, k.2), fderiv ℝ (vSlope H) 0 (k.1 • d, k.2)))) :
    minor H d ≠ 0 :=
  let X := fderiv ℝ (xSlope H) 0
  let V := fderiv ℝ (vSlope H) 0
  let ⟨k, hk⟩ := hr (1, 0)
  have rows (L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) :
      L (k.1 • d, k.2) = k.1 * L (d, 0) + k.2 * L (0, 1) :=
    have e : (k.1 • d, k.2) = k.1 • (d, (0 : ℝ)) + k.2 • (0, 1) := by simp
    (congrArg L e).trans (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul])
  have hx := (rows X).symm.trans (congrArg Prod.fst hk)
  have hv := (rows V).symm.trans (congrArg Prod.snd hk)
  have elim : k.1 * minor H d = V (0, 1) := by
    change k.1 * (X (d, 0) * V (0, 1) - X (0, 1) * V (d, 0)) = _
    linear_combination V (0, 1) * hx - X (0, 1) * hv
  fun he => hp (by simpa only [he, mul_zero] using elim.symm)

/-- On the straightened chart, construct both tracks from derivatives of the
physical height. Every nearby source critical point belongs to the second
track, and its value meets the constrained critical value only at time zero
(F l.599–601, MM12–15). -/
theorem exists_morse_height_gap {H : (ℝ × ℝ) × ℝ → ℝ}
    {W : Set ((ℝ × ℝ) × ℝ)} (hW : W ∈ 𝓝 0) (hHW : ContDiffOn ℝ ∞ H W)
    (hx : xSlope H 0 = 0) (hv : vSlope H 0 = 0)
    (hpiv : iteratedDeriv 2 (fun v : ℝ => H (0, v)) 0 ≠ 0)
    (hdet : minor H (0, 1) ≠ 0) (hpass : minor H (1, 0) ≠ 0) :
    ∃ (u : ℝ × ℝ → ℝ) (a : ℝ → ℝ), u 0 = 0 ∧ a 0 = 0 ∧ deriv a 0 ≠ 0 ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), vSlope H z = 0 ↔ z.2 = u z.1) ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × ℝ) × ℝ), vSlope H z = 0 ∧ xSlope H z = 0 ↔
        z.2 = u z.1 ∧ z.1.2 = a z.1.1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), H ((s, 0), u (s, 0)) = H ((s, a s), u (s, a s)) → s = 0 :=
  let ⟨u, hu0, hu, hgph, slope, minors⟩ := exists_critical_reduction hW hHW hv hpiv
  let g (z : ℝ × ℝ) := H (z, u z)
  let G (z : ℝ × ℝ) := deriv (fun x => g (z.1, x)) z.2
  have hg : ContDiffAt ℝ ∞ g 0 :=
    (show (0, u 0) = (0 : (ℝ × ℝ) × ℝ) from Prod.ext rfl hu0).symm ▸ hHW.contDiffAt hW
      |>.comp 0 (contDiffAt_id.prodMk hu)
  have hD := (hg.contDiffAt_deriv_snd (m := ∞) (by simp)).differentiableAt (by simp)
  have nz {d} (hd : minor H d ≠ 0) : fderiv ℝ G 0 d ≠ 0 :=
    fun hz => hd ((minors d).symm.trans (by rw [hz, zero_mul]))
  have hval : G 0 = 0 := slope.self_of_nhds.trans (by simpa [hu0, Prod.mk_zero_zero] using hx)
  have hxx := hD.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsx := hD.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hm : FlagConfiguration.IsMorseDoubleHeight g :=
    ⟨hval, by simpa [G, Function.comp_def, iteratedDeriv_succ] using hxx.deriv.trans_ne (nz hdet)⟩
  let ⟨a, ha, hgraph, hgap, hspeed⟩ :=
    exists_boundary_critical_gap hg hm (hsx.deriv.trans_ne (nz hpass))
  have lift := (continuous_fst (X := ℝ × ℝ) (Y := ℝ)).continuousAt (x := (0 : (ℝ × ℝ) × ℝ))
    |>.tendsto.eventually (slope.and hgraph)
  ⟨u, a, hu0, ha, hspeed, hgph, (hgph.and lift).mono fun z ⟨h₁, he, h₂⟩ =>
    have h : z.2 = u z.1 → (xSlope H z = 0 ↔ z.1.2 = a z.1.1) := fun hz =>
      (congrArg (· = 0) ((congrArg (fun v => xSlope H (z.1, v)) hz).trans he.symm)).to_iff.trans h₂
    ⟨fun ⟨a₁, a₂⟩ => ⟨h₁.mp a₁, (h (h₁.mp a₁)).mp a₂⟩,
      fun ⟨a₁, a₂⟩ => ⟨h₁.mpr a₁, (h a₁).mpr a₂⟩⟩, hgap⟩

end MorseCollision

end ExoticS4.Movie
