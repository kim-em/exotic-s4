import ExoticS4.Paper.Manifold.SatelliteThreeCollarTargets

/-!
# The indexed self-leg conventions on the two physical satellite pants

Conjugating the planar marking reverses both finite leg loops about their real
punctures. Reversing the depth on each self collar realizes the prescribed signed
levels and leaves its parametrized central meridian fixed (X l.652–656, 864–883).
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit PantsShear

private def markingDepth (e : Fin 3) : (Circle × ℝ) ≃ₜ (Circle × ℝ) :=
  if e = 2 then Homeomorph.refl _ else (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Give the two self-collar depths the signs of the genus-two marking; retain the
entire signed external collar with its specified angular and axial coordinates. -/
def markingCollars (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (markingDepth e).toOpenPartialHomeomorph.trans (threeCollars p hp n s k hk e)

@[simp] theorem markingCollars_source (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    (markingCollars p hp n s k hk e).source = univ := by simp [markingCollars]

theorem markingCollars_target (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) :
    (markingCollars p hp n s k hk e).target = (threeCollars p hp n s k hk e).target := by
  simp [markingCollars]

theorem markingCollars_zero (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (e : Fin 3) (w : Circle) :
    markingCollars p hp n s k hk e (w,0) = threeCuffs p hp n s e w := by
  rw [← threeCollars_zero p hp n s k hk]
  change threeCollars p hp n s k hk e (markingDepth e (w,0)) = _
  congr 1
  by_cases h : e=2 <;> simp [markingDepth,h]

theorem markingCollars_disjoint (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) :
    Pairwise fun i j ↦ Disjoint (markingCollars p hp n s k hk i).target
      (markingCollars p hp n s k hk j).target := by
  simpa only [markingCollars_target] using threeCollars_disjoint p hp n s k hk

theorem markingCollars_external (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (w : Circle) (v : ℝ) :
    markingCollars p hp n s k hk 2 (w,v) = roundedSectorCollar p hp n s (w,v) := rfl

theorem markingCollars_self (s : I) (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (i : Fin 2) (w : Circle) (v : ℝ) :
    markingCollars p hp n s k hk i.castSucc (w,v) =
      realSelfCollar p hp n (decide (i = 1)) (k (decide (i = 1))) (hk (decide (i = 1))) (w,-v) := by
  fin_cases i <;> rfl

private theorem conj_finiteLeg (upper : Bool) (t : I) :
    star (legLoop (if upper then 0 else 1) t) = legLoop (if upper then 0 else 1) (unitInterval.symm t) := by
  cases upper
  · change star (1+((1/4:ℝ):ℂ)*(Circle.expLoop t : ℂ)) =
      1+((1/4:ℝ):ℂ)*(Circle.expLoop.symm t:ℂ)
    rw [StandardMarking.expLoop_reverse,Circle.coe_inv_eq_conj]
    simp
  · change star (0+((1/4:ℝ):ℂ)*(Circle.expLoop t : ℂ)) =
      0+((1/4:ℝ):ℂ)*(Circle.expLoop.symm t:ℂ)
    rw [StandardMarking.expLoop_reverse,Circle.coe_inv_eq_conj]
    simp

private abbrev PlaneDiffeo := ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ

private theorem normalized_conj (s : I) (b : Bool) (e : PlaneDiffeo) (z : ℂ) :
    (normalizedChart p hp n s b (e.trans Complex.conjCLE.toDiffeomorph)).symm z =
      (normalizedChart p hp n s b e).symm (star z) := by
  simp only [normalizedChart,OpenPartialHomeomorph.coe_trans_symm,Function.comp_apply]
  apply congrArg (roundedChart p hp n s b).symm
  rfl

/-- On both physical pants, both finite legs obey the actual indexed cuff, reversal, and
height equations of the genus-two marking, pointwise along the whole based path. The
same smooth planar changes and positive collar speeds serve every rounding time. -/
theorem exists_canonicalSelfLegs :
    ∃ (k : Bool → ℝ) (hk : ∀ b, 0 < k b) (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ)),
      (∀ b, E b 0 = 0 ∧ E b 1 = 1 ∧ EqOn (E b) (star : ℂ → ℂ) (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ) ∧
      ∀ (s : I) (i : Fin 2) (r : Fin 3), r ≠ 2 → ∀ t : I,
        (normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm (legLoop r t) =
          markingCollars p hp n s k hk (pantsLegCuff i r)
            ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r) := by
  choose k hk e h₀ h₁ hfix hl using exists_strictSelfLegs p hp n
  let E := fun b ↦ (e b).trans Complex.conjCLE.toDiffeomorph
  refine ⟨k,hk,E,?_,?_⟩
  · intro b
    change star (e b 0) = 0 ∧ star (e b 1) = 1 ∧ _
    refine ⟨by rw [h₀]; simp, by rw [h₁]; simp,?_⟩
    intro x hx
    exact congrArg star (hfix b hx)
  have h (s : I) (b upper : Bool) (t : I) :
      (normalizedChart p hp n s b (E b)).symm (legLoop (if upper then 0 else 1) t) =
        realSelfCollar p hp n b (k b) (hk b)
          ((if upper then Circle.expLoop t else Circle.expLoop.symm t),if upper then 1 else -1) := by
    rw [show E b = _ from rfl, normalized_conj, conj_finiteLeg,hl]
    apply congrArg (realSelfCollar p hp n b (k b) (hk b))
    cases upper <;> simp [Path.symm_apply]
  intro s i r hr t
  rw [pantsLegCuff,ite_eq_right hr,markingCollars_self]
  fin_cases r
  · simpa [pantsLegHeight,pantsLegReversed] using h s (decide (i = 1)) true t
  · simpa [pantsLegHeight,pantsLegReversed] using h s (decide (i = 1)) false t
  · exact (hr rfl).elim

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
