import ExoticS4.Paper.Manifold.SatelliteCompanionExterior
import TauCeti.Topology.Circle.Loop

/-!
# The geometric companion on its splitting torus

The curve of X (3.1), l.980–989 lies on the unit Clifford torus.
In unimodular coordinates a parallel circle of slope (2,p) is a regular fiber,
and the complement of the knot in this torus is an open annulus.
-/

noncomputable section

open TauCeti Metric Set Topology
open scoped Real

namespace ExoticS4.KnotBar.Satellite

private def scaledPair (q : Circle × Circle) : EuclideanSpace ℝ (Fin 4) :=
  ((√2)⁻¹ : ℝ) • complexProdToEuclideanFour (WithLp.toLp 2 ((q.1 : ℂ), (q.2 : ℂ)))

private theorem norm_scaledPair (q : Circle × Circle) : ‖scaledPair q‖ = 1 := by
  have h : ‖WithLp.toLp 2 ((q.1 : ℂ), (q.2 : ℂ))‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    norm_num
  simp [scaledPair, norm_smul, h, -complexProdToEuclideanFour_apply, abs_of_nonneg]

/-- Positive angular coordinates of the Clifford torus in the round companion sphere. -/
def cliffordPoint : C(Circle × Circle, CompanionSphere) :=
  ⟨fun q ↦ ⟨scaledPair q, mem_sphere_zero_iff_norm.mpr (norm_scaledPair q)⟩, by
    apply Continuous.subtype_mk
    unfold scaledPair
    fun_prop⟩

theorem cliffordPoint_embedding : IsEmbedding cliffordPoint :=
  cliffordPoint.continuous.isClosedEmbedding (fun x y he ↦ by
    have h := congrArg Subtype.val he
    change scaledPair x = scaledPair y at h
    have heq := WithLp.toLp_injective 2 <| complexProdToEuclideanFour.injective <|
      smul_right_injective _ (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
  ) |>.isEmbedding

/-- The actual smooth companion is the slope (2,p) in these angular coordinates. -/
theorem cliffordPoint_knot (p : ℕ) (hp : Odd p) (z : Circle) :
    cliffordPoint (z ^ (2 : ℕ), z ^ p) = companionKnot p hp z :=
  Subtype.ext (by simp [companionKnot, cliffordPoint, scaledPair, -complexProdToEuclideanFour_apply])

/-- Oriented fiber and transverse coordinates on the companion splitting torus. -/
def companionSlopeChange (p : ℕ) (hp : Odd p) : Circle × Circle ≃ₜ Circle × Circle :=
  torusGluing 2 p (-(p / 2 : ℕ) : ℤ) 1 (by
    obtain ⟨m, rfl⟩ := hp
    have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm]
    push_cast
    ring)

theorem companionSlopeChange_one (p : ℕ) (hp : Odd p) (z : Circle) :
    companionSlopeChange p hp (z, 1) = (z ^ (2 : ℕ), z ^ p) := by
  simp [companionSlopeChange]

theorem companionSlopeChange_apply (p : ℕ) (hp : Odd p) (z v : Circle) :
    companionSlopeChange p hp (z, v) =
      (z ^ (2 : ℕ) * v⁻¹, z ^ p * v ^ (-(p / 2 : ℕ) : ℤ)) := by
  simp [companionSlopeChange]

/-- The fiber coordinate ranges over the circle, the transverse coordinate over the
circle punctured at 1. The removed fiber is the geometric knot itself. -/
abbrev CompanionAnnulus := Circle × {v : Circle // v ≠ 1}

private def annulusIn (p : ℕ) (hp : Odd p) (x : CompanionAnnulus) : CompanionSphere :=
  cliffordPoint (companionSlopeChange p hp (x.1, x.2.val))

private theorem annulusIn_embedding (p : ℕ) (hp : Odd p) : IsEmbedding (annulusIn p hp) :=
  cliffordPoint_embedding.comp ((companionSlopeChange p hp).isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal (p := fun v : Circle ↦ v ≠ 1))))

private theorem annulusIn_range (p : ℕ) (hp : Odd p) :
    range (annulusIn p hp) = range cliffordPoint \ range (companionKnot p hp) := by
  ext x
  constructor
  · rintro ⟨⟨z, v⟩, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    rintro ⟨w, hw⟩
    rw [← cliffordPoint_knot, ← companionSlopeChange_one p hp] at hw
    exact v.property (congrArg Prod.snd
      ((companionSlopeChange p hp).injective (cliffordPoint_embedding.injective hw))).symm
  · rintro ⟨⟨q, rfl⟩, h⟩
    obtain ⟨⟨z, v⟩, rfl⟩ := (companionSlopeChange p hp).surjective q
    refine ⟨⟨z, ⟨v, ?_⟩⟩, rfl⟩
    rintro rfl
    exact h ⟨z, by rw [companionSlopeChange_one, cliffordPoint_knot]⟩

/-- The actual Clifford torus minus T(2,p) is an open annulus (X l.980–989). -/
def companionAnnulusChart (p : ℕ) (hp : Odd p) :
    CompanionAnnulus ≃ₜ ↥(range cliffordPoint \ range (companionKnot p hp)) :=
  (annulusIn_embedding p hp).toHomeomorph.trans (.setCongr (annulusIn_range p hp))

/-- On each circle of the annulus the two solid-torus angular coordinates wind
respectively twice and p times. The second coordinate of the annulus sets the phase. -/
theorem companionAnnulusChart_fiber (p : ℕ) (hp : Odd p) (v : {v : Circle // v ≠ 1})
    (z : Circle) : (companionAnnulusChart p hp (z, v) : CompanionSphere) =
      cliffordPoint (z ^ (2 : ℕ) * v.val⁻¹, z ^ p * v.val ^ (-(p / 2 : ℕ) : ℤ)) := by
  change cliffordPoint (companionSlopeChange p hp (z, v.val)) = _
  rw [companionSlopeChange_apply]

end ExoticS4.KnotBar.Satellite
