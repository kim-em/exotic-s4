module

public import ExoticS4.Lib.Gluing.CutGeometry
public import ExoticS4.Lib.Movie.GraphRounding
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# Straightening the two product bend graphs

F l.2669–2687 compares each triangle movie with the transport of its entering
parallel. The source is the short annulus in its product collar. Its time graph
has two normal coordinates, the spatial displacement and the displacement in
movie time. A fibre translation carries both framed tubes to the monotone graph.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry.AnnularBendGraph

open TauCeti
open scoped Manifold ContDiff

/-- Angular core and longitudinal coordinate of the short annulus. -/
abbrev Annulus := Circle × ℝ

/-- Smooth product coordinates on the short annulus. -/
abbrev annulusModel := (𝓡 1).prod 𝓘(ℝ)

/-- The two normal coordinates are spatial displacement and movie time. -/
abbrev Ambient := (Annulus × ℝ) × ℝ

/-- The model on the normal tube of the graph. -/
abbrev ambientModel := (annulusModel.prod 𝓘(ℝ)).prod 𝓘(ℝ)

/-- A graph and its full product framing, including nonzero normal coordinates. -/
def tube (h : Annulus → ℝ) (z : Annulus) (v : ℝ × ℝ) : Ambient :=
  ((z, v.1), h z + v.2)

/-- The family moves only movie time. At parameter one the profile is the
longitudinal coordinate, which gives ordinary untwisted transport (F l.2669–2675). -/
def straighten (h : Annulus → ℝ) (hh : ContMDiff annulusModel 𝓘(ℝ) ∞ h) (t : ℝ) :
    Ambient ≃ₘ⟮ambientModel, ambientModel⟯ Ambient where
  toFun p := (p.1, p.2 + t * (p.1.1.2 - h p.1.1))
  invFun p := (p.1, p.2 - t * (p.1.1.2 - h p.1.1))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    exact contMDiff_fst.prodMk <| contMDiff_snd.add <| contMDiff_const.mul <|
      (contMDiff_snd.sub hh).comp contMDiff_fst.fst
  contMDiff_invFun := by
    exact contMDiff_fst.prodMk <| contMDiff_snd.sub <| contMDiff_const.mul <|
      (contMDiff_snd.sub hh).comp contMDiff_fst.fst

variable {h : Annulus → ℝ} (hh : ContMDiff annulusModel 𝓘(ℝ) ∞ h)

/-- The isotopy is jointly smooth in the time parameter and in the tube coordinates. -/
theorem smooth_family : ContMDiff (𝓘(ℝ).prod ambientModel) ambientModel ∞
    (fun p : ℝ × Ambient => straighten h hh p.1 p.2) := by
  change ContMDiff _ _ ∞ (fun p : ℝ × Ambient =>
    (p.2.1, p.2.2 + p.1 * (p.2.1.1.2 - h p.2.1.1)))
  exact contMDiff_snd.fst.prodMk <| contMDiff_snd.snd.add <| contMDiff_fst.mul <|
    (contMDiff_snd.sub hh).comp contMDiff_snd.fst.fst

/-- The path starts at the identity on the entire framed neighbourhood. -/
@[simp] theorem straighten_zero (p : Ambient) : straighten h hh 0 p = p := by
  change (p.1, p.2 + 0 * _) = p
  simp

/-- Wherever the prescribed entering or exiting profile is the product profile,
the whole normal fibre stays fixed throughout the isotopy (F l.2670–2675). -/
theorem straighten_relative {z : Annulus} (hz : h z = z.2) (t : ℝ) (v : ℝ × ℝ) :
    straighten h hh t ((z, v.1), v.2) = ((z, v.1), v.2) := by
  change ((z, v.1), v.2 + t * (z.2 - h z)) = ((z, v.1), v.2)
  simp [hz]

/-- The parametrized transport acts as the identity on both framing coordinates.
In particular a marked parallel is transported with its original displacement. -/
theorem straighten_tube (t : ℝ) (z : Annulus) (v : ℝ × ℝ) :
    straighten h hh t (tube h z v) =
      tube (fun a => h a + t * (a.2 - h a)) z v := by
  change ((z, v.1), h z + v.2 + t * (z.2 - h z)) =
    ((z, v.1), h z + t * (z.2 - h z) + v.2)
  rw [add_right_comm]

/-- Localize the entire marked tube motion to a chosen open gap containing its
compact track. Product ends are fixed at every normal offset (F l.2665–2678). -/
theorem exists_supported_straighten {A U : Set Ambient} (hA : IsCompact A) (hU : IsOpen U)
    (htrack : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ A, straighten h hh t p ∈ U) :
    ∃ Φ : Diffeotopy ambientModel ∞ Ambient, ∃ K : Set Ambient, IsCompact K ∧ K ⊆ U ∧
      (∀ t p, p ∉ K → Φ (t, p) = p) ∧
      (∀ t p, (Φ (t, p)).1 = p.1) ∧
      (∀ t p, h p.1.1 = p.1.1.2 → Φ (t, p) = p) ∧
      ∀ t : unitInterval, ∀ p ∈ A, Φ (t, p) = straighten h hh t p := by
  obtain ⟨Φ, K, hK, hKU, hout, hbase, hfixed, hmove⟩ :=
    Movie.exists_supportedProductFiberTranslation (I := annulusModel.prod 𝓘(ℝ))
      (fun p : Annulus × ℝ => p.1.2 - h p.1) ((contMDiff_snd.sub hh).comp contMDiff_fst)
      hA hU htrack
  exact ⟨Φ, K, hK, hKU, hout, hbase, fun t p hp => hfixed t p (sub_eq_zero.mpr hp.symm), hmove⟩

/-- Reverse the angular core of the short annulus, retaining its longitudinal
parameter and both marked normals (F l.2676–2684). -/
def reflect (p : Ambient) : Ambient := (((p.1.1.1⁻¹, p.1.1.2), p.1.2), p.2)

/-- Reversing the angular parameter of the annulus is smooth. -/
theorem smooth_reverse :
    ContMDiff annulusModel annulusModel ∞ (fun z : Annulus => (z.1⁻¹, z.2)) :=
  contMDiff_fst.inv.prodMk contMDiff_snd

/-- Recutting along the reflected parallel commutes pointwise with the whole
straightening family, including the specified framing. -/
theorem reflect_straighten (t : ℝ) (p : Ambient) :
    reflect (straighten h hh t p) =
      straighten (fun z => h (z.1⁻¹, z.2)) (hh.comp smooth_reverse) t (reflect p) := by
  change (((p.1.1.1⁻¹, p.1.1.2), p.1.2), p.2 + t * (p.1.1.2 - h p.1.1)) =
    (((p.1.1.1⁻¹, p.1.1.2), p.1.2), p.2 + t * (p.1.1.2 - h (p.1.1.1⁻¹⁻¹, p.1.1.2)))
  simp

/-- Both triangle graphs end at ordinary transport. The second is expressed on
the same reflected core and may use an independently perturbed Morse profile.
This comparison is relative to each graph's product collars by
`straighten_relative` (F l.2669–2687). -/
theorem both_triangles {h' : Annulus → ℝ} (hh' : ContMDiff annulusModel 𝓘(ℝ) ∞ h')
    (z : Annulus) (v : ℝ × ℝ) :
    straighten h hh 1 (tube h z v) = tube Prod.snd z v ∧
    straighten (fun a => h' (a.1⁻¹, a.2)) (hh'.comp smooth_reverse) 1
      (reflect (tube h' z v)) = reflect (tube Prod.snd z v) := by
  have finish (g : Annulus → ℝ) (hg : ContMDiff annulusModel 𝓘(ℝ) ∞ g) :
      straighten g hg 1 (tube g z v) = tube Prod.snd z v := by
    rw [straighten_tube]
    simp [tube]
  exact ⟨finish h hh, (reflect_straighten hh' _ _).symm.trans (congrArg reflect (finish h' hh'))⟩

/-- Pull back a specified framed lift along the entire graph comparison. This gives
one nullhomotopy on the parameterized tube (F l.2670–2675), including all of the
input lift's values at intermediate nullhomotopy time. -/
def familyLift {T : ThomModel} {S : SurfaceData Ambient} (L : FramedLift T S) :
    FramedLift T (S.pullback (fun p : ℝ × Ambient => straighten h hh p.1 p.2)) :=
  L.pullback ⟨_, (smooth_family hh).continuous⟩

/-- Both the normal collapse and the prescribed lift path remain pointwise fixed
on the entering and exiting product collars during every stage of straightening. -/
theorem familyLift_relative {T : ThomModel} {S : SurfaceData Ambient} (L : FramedLift T S)
    {z : Annulus} (hz : h z = z.2) (v : ℝ × ℝ) (t : ℝ) :
    (familyLift hh L).collapse (t, (z, v.1), v.2) = L.collapse ((z, v.1), v.2) ∧
    ∀ u, (familyLift hh L).path (u, t, (z, v.1), v.2) = L.path (u, (z, v.1), v.2) := by
  change L.collapse (straighten h hh t ((z, v.1), v.2)) = _ ∧
    ∀ u, L.path (u, straighten h hh t ((z, v.1), v.2)) = _
  simp only [straighten_relative hh hz, implies_true, and_self]

end ExoticS4.SweepGeometry.AnnularBendGraph
