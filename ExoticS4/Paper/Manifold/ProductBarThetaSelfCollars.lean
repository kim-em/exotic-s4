module

public import ExoticS4.Paper.Manifold.ProductBarThetaCorners
import all ExoticS4.Paper.Manifold.ProductBarThetaCorners
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-! # The two thin self collars for the bar-45 theta marking (X l.1619–1624) -/

public noncomputable section

open Set Topology
open scoped Manifold ContDiff
open TauCeti.OpenInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private abbrev collarModel := (𝓡 1).prod 𝓘(ℝ)

private def thinHeight (δ : ℝ) (hδ : 0 < δ) : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
  (tanPartialDiffeomorph ∞).symm.trans (affinePartialDiffeomorph ∞ (neg_lt_self hδ))

private theorem thinHeight_apply {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    thinHeight δ hδ s = δ * (2 / Real.pi * Real.arctan s) := by
  rw [thinHeight, PartialDiffeomorph.coe_trans, Function.comp_apply,
    tanPartialDiffeomorph_symm_apply, affinePartialDiffeomorph_apply]
  ring

private theorem thinHeight_source {δ : ℝ} (hδ : 0 < δ) : (thinHeight δ hδ).source = univ := by
  apply eq_univ_of_forall
  intro x
  rw [thinHeight, PartialDiffeomorph.trans_source]
  have hx : x ∈ (tanPartialDiffeomorph ∞).target := by simp
  refine ⟨hx, ?_⟩
  exact (affinePartialDiffeomorph_source _).symm ▸ (tanPartialDiffeomorph_source ▸
    (tanPartialDiffeomorph ∞).toPartialEquiv.map_target hx)

private theorem thinHeight_lt {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    thinHeight δ hδ x ∈ Ioo (-δ) δ := by
  have hx := (thinHeight δ hδ).toPartialEquiv.map_source (thinHeight_source hδ ▸ mem_univ x)
  exact (affinePartialDiffeomorph_target _ ▸ hx.1)

private def narrowCylinder (δ : ℝ) (hδ : 0 < δ) :
    PartialDiffeomorph collarModel collarModel (Circle × ℝ) (Circle × ℝ) ∞ :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).toPartialDiffeomorph.prod (thinHeight δ hδ)

/-- The original self annulus, squeezed to physical half-width δ and retaining
the whole cylinder as its smooth parameter domain (X l.1619–1624). -/
def thinSelfCollar (b : Bool) (δ : ℝ) (hδ : 0 < δ) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (Circle × ℝ) RoundedBoundary ∞ :=
  (narrowCylinder δ hδ).trans (selfCuffCollar b)

@[simp] theorem thinSelfCollar_source (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    (thinSelfCollar b δ hδ).source = univ := by
  simp [thinSelfCollar, narrowCylinder, thinHeight_source, Diffeomorph.toPartialDiffeomorph]

/-- The angular parameter is unchanged at every height (X l.1619–1624). -/
theorem thinSelfCollar_apply (b : Bool) {δ : ℝ} (hδ : 0 < δ) (z : Circle) (s : ℝ) :
    thinSelfCollar b δ hδ (z, s) = selfCuffCollar b (z, δ * (2 / Real.pi * Real.arctan s)) := by
  simp [thinSelfCollar, narrowCylinder,
    thinHeight_apply, Diffeomorph.toPartialDiffeomorph]

@[simp] theorem thinSelfCollar_zero (b : Bool) {δ : ℝ} (hδ : 0 < δ) (z : Circle) :
    thinSelfCollar b δ hδ (z, 0) = selfCuff b z := by
  simp [thinSelfCollar_apply]

/-- The two parametrized circles at signed unit levels lie exactly at signed
half-widths in the original collar, for both choices of self cuff (X l.1619–1624). -/
theorem thinSelfCollar_levels (b : Bool) {δ : ℝ} (hδ : 0 < δ) (z : Circle) :
    thinSelfCollar b δ hδ (z, 1) = selfCuffCollar b (z, δ / 2) ∧
    thinSelfCollar b δ hδ (z, -1) = selfCuffCollar b (z, -(δ / 2)) := by
  simp only [thinSelfCollar_apply, Real.arctan_neg, Real.arctan_one]
  constructor <;> congr 2 <;> field_simp <;> ring

/-- The whole target is protected by the same closed subcollar used in the
relative rounding theorem (X l.1619–1624). -/
theorem thinSelfCollar_target_subset (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    (thinSelfCollar b δ hδ).target ⊆ closedSelfCollar b δ := by
  intro q hq
  let e := thinSelfCollar b δ hδ
  let p := e.symm q
  have he : e.symm q = p := rfl
  have h := e.toPartialEquiv.right_inv hq
  change e (e.symm q) = q at h
  rw [he] at h
  rcases p with ⟨u, t⟩
  change thinSelfCollar b δ hδ (u, t) = q at h
  rw [thinSelfCollar_apply, ← thinHeight_apply hδ] at h
  refine ⟨(u, thinHeight δ hδ t), ⟨mem_univ _, ?_⟩, h⟩
  exact ⟨(thinHeight_lt hδ t).1.le, (thinHeight_lt hδ t).2.le⟩

private theorem thin_target_strip (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
    (thinSelfCollar b δ hδ).target ⊆ selfStrip b := by
  rw [thinSelfCollar, PartialDiffeomorph.trans_target, selfCuffCollar_target]
  exact inter_subset_left

/-- Independently variable widths for the two self collars always produce disjoint
open target annuli (X l.1619–1624). -/
theorem thinSelfCollars_disjoint {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b) :
    Pairwise fun b c => Disjoint (thinSelfCollar b (δ b) (hδ b)).target
      (thinSelfCollar c (δ c) (hδ c)).target := by
  intro b c hne
  cases b <;> cases c
  · exact (hne rfl).elim
  · exact selfStrips_disjoint.symm.mono (thin_target_strip _ _) (thin_target_strip _ _)
  · exact selfStrips_disjoint.mono (thin_target_strip _ _) (thin_target_strip _ _)
  · exact (hne rfl).elim

private def legHeight (side : Bool) : ℝ := if side then 1 else -1

private theorem legHeight_injective : Function.Injective legHeight := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [legHeight] at h

/-- The four signed level circles have pairwise disjoint images. This fixes both
sides of both self cuffs before constructing the complementary charts (X l.1619–1624). -/
theorem thinSelfCollar_legs_disjoint {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b) :
    Pairwise fun (p q : Bool × Bool) =>
      Disjoint (range (fun z : Circle => thinSelfCollar p.1 (δ p.1) (hδ p.1)
        (z, if p.2 then 1 else -1)))
        (range (fun z : Circle => thinSelfCollar q.1 (δ q.1) (hδ q.1)
          (z, if q.2 then 1 else -1))) := by
  rintro ⟨b, r⟩ ⟨c, s⟩ hne
  apply disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  let e (b : Bool) := thinSelfCollar b (δ b) (hδ b)
  have hsrc (b : Bool) (q : Circle × ℝ) : q ∈ (e b).source :=
    thinSelfCollar_source b (hδ b) ▸ mem_univ q
  change e c (v, legHeight s) = e b (u, legHeight r) at hv
  by_cases h : b = c
  · subst c
    have he := (e b).toPartialEquiv.injOn (hsrc _ _) (hsrc _ _) hv
    exact hne (Prod.ext rfl (legHeight_injective (congrArg Prod.snd he).symm))
  · exact disjoint_left.mp (thinSelfCollars_disjoint hδ h)
      ((e b).toPartialEquiv.map_source (hsrc _ _))
      (hv ▸ (e c).toPartialEquiv.map_source (hsrc _ _))

/-- Choose both full-source smooth annuli disjoint from the original four-arc
circle. Any isotopy avoiding the protected closed subcollars avoids these
same annuli throughout (X l.1619–1624). -/
theorem exists_thinSelfCollars_avoiding_outer :
    ∃ (δ : Bool → ℝ) (hδ : ∀ b, 0 < δ b),
      ∀ b, Disjoint (range outerCuff) (thinSelfCollar b (δ b) (hδ b)).target := by
  obtain ⟨δ, hδ, h⟩ := exists_protectedCollars
  exact ⟨δ, hδ, fun b => (h b).mono_right (thinSelfCollar_target_subset b (hδ b))⟩

end ExoticS4.KnotBar.ProductBar.ThetaBand
