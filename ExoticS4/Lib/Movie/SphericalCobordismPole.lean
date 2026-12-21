/- Pole avoidance for a collared spherical cobordism (F l.587–605). -/
module

public import ExoticS4.Lib.Gluing.SmallDiskMovieLaws
public import ExoticS4.Lib.Movie.ConnectingPoles
import ExoticS4.Lib.Movie.Continuation

/-!
# Pole avoidance in a spherical shell

The radial lines through the continued two-dimensional surface form a null
subset of four-space. A direction outside these lines works at every radius.
In the collars, paths in the two link complements connect this direction to
the prescribed endpoint poles.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1

/-- One direction misses the entire carrier at positive radii, by Sard's
theorem on the regular continuation (F l.587–598). -/
theorem exists_radial_pole {source target : FramedLink}
    (S : SphericalCobordism source target) :
    ∃ p : Sphere, ∀ r > (0 : ℝ), r • (p : E4) ∉ S.filling.surface.carrier := by
  obtain ⟨C⟩ := exists_regularContinuation S.filling.isFramedSurface
  let := C.chartedSpace
  let := C.isManifold
  let radial : ℝ × C.sheet.carrier → E4 := fun z => z.1 • (z.2 : E4)
  have hsmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin 2 → ℝ)) (𝓡 4) ∞ radial :=
    contMDiff_fst.smul (C.isSmoothEmbedding.contMDiff.comp contMDiff_snd)
  have hnull := (hsmooth.mdifferentiable (by simp)).isNullSet_range_of_finrank_lt_finrank (by simp)
  obtain ⟨z, hz, hzne⟩ := hnull.dense_compl.exists_mem_open
    (isClosed_singleton (x := (0 : E4))).isOpen_compl
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hz₀ : z ≠ 0 := hzne
  let p : Sphere := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz₀)⟩
  refine ⟨p, fun r hr hrmem => hz ⟨(‖z‖ / r, ⟨r • (p : E4), ?_⟩), ?_⟩⟩
  · exact ⟨C.cover hrmem, S.filling.isFramedSurface.f_eq_zero _ hrmem⟩
  · change (‖z‖ / r) • (r • (‖z‖⁻¹ • z)) = z
    rw [smul_smul, div_mul_cancel₀ _ hr.ne', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz₀),
      one_smul]

/-- Join the prescribed poles on the radial collars and use a single pole
on a compact middle interval. At each radius from `1/2` to `1`, the moving
pole misses the original framed carrier (F l.587–605). -/
theorem exists_relative_pole {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (a₀ a b b₀ : ℝ) (m : Sphere) (γ : ℝ → Sphere),
      1 / 2 < a₀ ∧ a₀ < a ∧ a < b ∧ b < b₀ ∧ b₀ < 1 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
      (∀ r ≤ a₀, γ r = p.point) ∧ (∀ r ≥ b₀, γ r = q.point) ∧
      (∀ r ∈ Icc a b, γ r = m) ∧
      ∀ r ∈ Icc (1 / 2 : ℝ) 1, r • (γ r : E4) ∉ S.filling.surface.carrier := by
  obtain ⟨m, hmiss⟩ := S.exists_radial_pole
  obtain ⟨δ, hδ, hδmax, _, hinner, _⟩ := S.exists_inner_collar_data
  obtain ⟨ρ, hρ, houter⟩ := S.inUnitBall.2
  let a := 1 / 2 + δ / 2
  let b := max (3 / 4 : ℝ) ρ
  let a₀ := (1 / 2 + a) / 2
  let b₀ := (b + 1) / 2
  have hlo : 1 / 2 < a₀ := by dsimp [a₀, a]; linarith
  have ha : a₀ < a := by dsimp [a₀, a]; linarith
  have hab : a < b := lt_of_lt_of_le (by dsimp [a]; linarith) (le_max_left _ _)
  have hb₁ : b < 1 := max_lt (by norm_num) hρ
  have hb : b < b₀ := by dsimp [b₀]; linarith
  have hhi : b₀ < 1 := by dsimp [b₀]; linarith
  have source_mem (r : ℝ) (hr : 1 / 2 ≤ r) (hra : r ≤ a) (u : Sphere) :
      r • (u : E4) ∈ S.filling.surface.carrier ↔ (u : E4) ∈ linkSupport source := by
    have hrpos : 0 < r := by linarith
    have hn : ‖r • (u : E4)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
    have hc := hinner (z := r • (u : E4)) (by rw [hn]; linarith)
      (by rw [hn]; dsimp [a] at hra; linarith)
    simpa only [linkSupport, mem_inter_iff, u.property, and_true] using
      (hc.2 (by simpa only [hn] using hr)).trans (source.smul_mem_cone r hrpos u)
  have target_mem (r : ℝ) (hbr : b ≤ r) (u : Sphere) :
      r • (u : E4) ∈ S.filling.surface.carrier ↔ (u : E4) ∈ linkSupport target := by
    have hrpos : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4)
      ((le_max_left _ _).trans hbr)
    have hn : ‖r • (u : E4)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
    have hρr : ρ ≤ r := (le_max_right (3 / 4) ρ).trans hbr
    simpa only [linkSupport, mem_inter_iff, u.property, and_true] using
      (houter _ (by simpa only [hn] using hρr)).2.trans (target.smul_mem_cone r hrpos u)
  let m₀ : LinkPole source := ⟨m, (source_mem (1 / 2) le_rfl (hlo.trans ha).le m).not.mp
    (hmiss (1 / 2) (by norm_num))⟩
  let m₁ : LinkPole target := ⟨m, (target_mem 1 hb₁.le m).not.mp (hmiss 1 one_pos)⟩
  obtain ⟨γ₀, hs₀, hstart₀, hend₀, havoid₀⟩ := p.exists_smooth_path m₀
  obtain ⟨γ₁, hs₁, hstart₁, hend₁, havoid₁⟩ := m₁.exists_smooth_path q
  let t₀ (r : ℝ) := (r - a₀) / (a - a₀)
  let t₁ (r : ℝ) := (r - b) / (b₀ - b)
  have ht₀ : ContDiff ℝ ∞ t₀ := (contDiff_id.sub contDiff_const).div_const _
  have ht₁ : ContDiff ℝ ∞ t₁ := (contDiff_id.sub contDiff_const).div_const _
  let g (r : ℝ) : E4 := (γ₀ (t₀ r) : E4) + (γ₁ (t₁ r) : E4) - (m : E4)
  have g_left (r : ℝ) (hr : r ≤ b) : g r = γ₀ (t₀ r) := by
    have ht : t₁ r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_pos.mpr hb).le
    simp only [g, hstart₁ _ ht, m₁, add_sub_cancel_right]
  have g_right (r : ℝ) (hr : a ≤ r) : g r = γ₁ (t₁ r) := by
    have ht : 1 ≤ t₀ r := (le_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith [show a ≤ r from hr])
    simp only [g, hend₀ _ ht, m₀, add_comm (m : E4), add_sub_cancel_right]
  let γ (r : ℝ) : Sphere := ⟨g r, by
    rcases le_total r b with h | h
    · exact g_left r h ▸ (γ₀ (t₀ r)).property
    · exact g_right r (hab.le.trans h) ▸ (γ₁ (t₁ r)).property⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    (((contMDiff_coe_sphere.comp (hs₀.comp ht₀.contMDiff)).add
      (contMDiff_coe_sphere.comp (hs₁.comp ht₁.contMDiff))).sub contMDiff_const).codRestrict_sphere
        (fun r => (γ r).property)
  refine ⟨a₀, a, b, b₀, m, γ, hlo, ha, hab, hb, hhi, hγ, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact Subtype.ext ((g_left r (hr.trans (ha.le.trans hab.le))).trans
      (congrArg Subtype.val (hstart₀ _ (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hr) (sub_pos.mpr ha).le))))
  · intro r hr
    exact Subtype.ext ((g_right r (hab.le.trans (hb.le.trans hr))).trans
      (congrArg Subtype.val (hend₁ _ ((le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)))))
  · intro r hr
    exact Subtype.ext ((g_right r hr.1).trans
      (congrArg Subtype.val (hstart₁ _ (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hr.2) (sub_pos.mpr hb).le))))
  · intro r hr
    by_cases hra : r ≤ a
    · change r • g r ∉ S.filling.surface.carrier
      rw [g_left r (hra.trans hab.le)]
      exact (source_mem r hr.1 hra _).not.mpr (havoid₀ _)
    by_cases hrb : b ≤ r
    · change r • g r ∉ S.filling.surface.carrier
      rw [g_right r (hab.le.trans hrb)]
      exact (target_mem r hrb _).not.mpr (havoid₁ _)
    · change r • g r ∉ S.filling.surface.carrier
      rw [g_right r (le_of_not_ge hra), hstart₁ _
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hrb)) (sub_pos.mpr hb).le)]
      exact hmiss r (by linarith [hr.1])

end ExoticS4.Movie.SphericalCobordism
