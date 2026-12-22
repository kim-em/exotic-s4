module

public import ExoticS4.Lib.Movie.FoamSaddleModel
public import ExoticS4.Lib.Movie.FoamSaddleBoundaryFunction
public import ExoticS4.Lib.Gl2.Blanchet.MatchingChord

/-!
# Marked disk-web ends of the collared saddle

An ambient diffeomorphism takes a straight compact interval to each
end arc. Both arcs are smooth and disjoint, their interiors lie in the
open disk, and their four endpoints are fixed on the boundary circle
(BHPW l.597–620).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped ContDiff Manifold

/-- The sign distinguishing the two disjoint end arcs
(BHPW l.597–620). -/
def branchSign (negative : Bool) : ℝ := if negative then -1 else 1

/-- Reflection of the second coordinate exchanges the two saddle ends
(BHPW l.597–620). -/
def endSign (upper : Bool) : ℝ := if upper then 1 else -1

/-- The actual smoothly parametrized end arcs (BHPW l.597–620). -/
def endArc (upper negative : Bool) (u : ℝ) : DiskPlane :=
  !₂[branchSign negative * (arcSum u + u) / 2,
     branchSign negative * endSign upper * (arcSum u - u) / 2]

/-- An ambient shear followed by a fixed linear coordinate change
carries the parameter axis to the chosen end arc (BHPW l.597–620). -/
def endDiffeomorph (upper negative : Bool) :
    DiskPlane ≃ₘ^∞⟮𝓘(ℝ, DiskPlane), 𝓘(ℝ, DiskPlane)⟯ DiskPlane where
  toEquiv :=
    { toFun p := !₂[branchSign negative * (arcSum (p 0) + p 0 + p 1) / 2,
        branchSign negative * endSign upper * (arcSum (p 0) - p 0 + p 1) / 2]
      invFun p := !₂[branchSign negative * (p 0 - endSign upper * p 1),
        branchSign negative * (p 0 + endSign upper * p 1) -
          arcSum (branchSign negative * (p 0 - endSign upper * p 1))]
      left_inv p := by
        have hu : branchSign negative *
            (branchSign negative * (arcSum (p 0) + p 0 + p 1) / 2 -
              endSign upper * (branchSign negative * endSign upper *
                (arcSum (p 0) - p 0 + p 1) / 2)) = p 0 := by
          cases upper <;> cases negative <;> dsimp [branchSign, endSign] <;> ring
        ext i
        fin_cases i
        · exact hu
        · change branchSign negative *
            (branchSign negative * (arcSum (p 0) + p 0 + p 1) / 2 +
              endSign upper * (branchSign negative * endSign upper *
                (arcSum (p 0) - p 0 + p 1) / 2)) - arcSum _ = p 1
          dsimp only
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hu]
          cases upper <;> cases negative <;> dsimp [branchSign, endSign] <;> ring
      right_inv p := by
        ext i
        fin_cases i <;> cases upper <;> cases negative <;>
          dsimp [branchSign, endSign] <;> ring }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact (contDiff_const.mul (((contDiff_arcSum.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).div_const 2
    · exact (contDiff_const.mul (((contDiff_arcSum.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).div_const 2
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply contDiff_euclidean.mpr
    intro i
    let h : ContDiff ℝ ∞ (fun p : DiskPlane =>
        branchSign negative * (p 0 - endSign upper * p 1)) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
    fin_cases i
    · exact h
    · exact (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).sub
          (contDiff_arcSum.comp h)

/-- The axis is sent pointwise to the prescribed arc
(BHPW l.597–620). -/
theorem endDiffeomorph_axis (upper negative : Bool) (u : ℝ) :
    endDiffeomorph upper negative !₂[u, 0] = endArc upper negative u := by
  change !₂[branchSign negative * (arcSum u + u + 0) / 2,
    branchSign negative * endSign upper * (arcSum u - u + 0) / 2] = _
  simp only [add_zero]
  rfl

/-- The end arc, including both boundary endpoints, as a smooth
embedding of the compact interval (BHPW l.597–620). -/
def arcEmbedding (upper negative : Bool) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  (MatchingChord.segmentEmbedding !₂[-1, 0] !₂[1, 0]
    (by intro h; have := congrArg (fun p : DiskPlane => p 0) h; norm_num at this)).transDiffeomorph
      (endDiffeomorph upper negative)

/-- The compact marking retains the full explicit arc parametrization
(BHPW l.597–620). -/
theorem arcEmbedding_apply (upper negative : Bool) (s : unitInterval) :
    arcEmbedding upper negative s = endArc upper negative (2 * (s : ℝ) - 1) := by
  rw [arcEmbedding, TauCeti.SmoothEmbedding.transDiffeomorph_apply,
    MatchingChord.segmentEmbedding_apply]
  have h : MatchingChord.segmentPoint !₂[-1, 0] !₂[1, 0] (s : ℝ) =
      !₂[2 * (s : ℝ) - 1, 0] := by
    ext i
    fin_cases i
    · simp [MatchingChord.segmentPoint]
      ring
    · simp [MatchingChord.segmentPoint]
  rw [h, endDiffeomorph_axis]

/-- The end-arc radius is exactly the radius solved by the scalar
inverse, for either branch and either end (BHPW l.597–620). -/
theorem norm_sq_endArc (upper negative : Bool) (u : ℝ) :
    ‖endArc upper negative u‖ ^ 2 = arcRadiusSq u := by
  rw [norm_sq_coordinates]
  have h := arcSum_sq u
  cases upper <;> cases negative <;> simp [endArc, branchSign, endSign] <;> nlinarith

/-- The signed sum distinguishes the two entire arcs
(BHPW l.597–620). -/
theorem endArc_sum (upper negative : Bool) (u : ℝ) :
    (endArc upper negative u) 0 + endSign upper * (endArc upper negative u) 1 =
      branchSign negative * arcSum u := by
  cases upper <;> cases negative <;> simp [endArc, branchSign, endSign] <;> ring

/-- The signed difference recovers the arc parameter
(BHPW l.597–620). -/
theorem endArc_difference (upper negative : Bool) (u : ℝ) :
    (endArc upper negative u) 0 - endSign upper * (endArc upper negative u) 1 =
      branchSign negative * u := by
  cases upper <;> cases negative <;> simp [endArc, branchSign, endSign] <;> ring

/-- Distinct branches are disjoint, including their boundary endpoints
(BHPW l.597–620). -/
theorem disjoint_endArcs (upper : Bool) :
    Disjoint (range (endArc upper false)) (range (endArc upper true)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨u, rfl⟩ ⟨v, hv⟩
  have h := congrArg (fun p : DiskPlane => p 0 + endSign upper * p 1) hv
  rw [endArc_sum, endArc_sum] at h
  simp only [branchSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at h
  linarith [arcSum_pos u, arcSum_pos v]

/-- Interior interval parameters lie strictly inside the disk
(BHPW l.597–620). -/
theorem norm_arcEmbedding_lt (upper negative : Bool) (s : unitInterval)
    (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) : ‖arcEmbedding upper negative s‖ < 1 := by
  have h := arcRadiusSq_lt_one (u := 2 * (s : ℝ) - 1) (by nlinarith)
  rw [← norm_sq_endArc upper negative, ← arcEmbedding_apply] at h
  nlinarith [norm_nonneg (arcEmbedding upper negative s)]

/-- Both endpoints lie on the fixed boundary circle
(BHPW l.597–620). -/
theorem norm_arcEmbedding_endpoints (upper negative : Bool) :
    ‖arcEmbedding upper negative 0‖ = 1 ∧ ‖arcEmbedding upper negative 1‖ = 1 := by
  constructor
  all_goals
    rw [arcEmbedding_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [norm_sq_endArc, arcRadiusSq_outer (by norm_num)]
    norm_num

/-- The two smooth arcs at each end form an actual disk-web object
(BHPW l.597–600). -/
def endTangle (upper : Bool) : EmbeddedBlueTangle 2 0 where
  arc i := arcEmbedding upper (i == 1)
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (disjoint_endArcs upper).mono
        (by rintro _ ⟨s, rfl⟩; exact ⟨_, arcEmbedding_apply upper false s |>.symm⟩)
        (by rintro _ ⟨s, rfl⟩; exact ⟨_, arcEmbedding_apply upper true s |>.symm⟩)
    · exact (disjoint_endArcs upper).symm.mono
        (by rintro _ ⟨s, rfl⟩; exact ⟨_, arcEmbedding_apply upper true s |>.symm⟩)
        (by rintro _ ⟨s, rfl⟩; exact ⟨_, arcEmbedding_apply upper false s |>.symm⟩)
    · exact (hij rfl).elim
  arc_circle_disjoint := fun _ j => j.elim0
  arc_interior := fun i => norm_arcEmbedding_lt upper (i == 1)
  arc_boundary := fun i => norm_arcEmbedding_endpoints upper (i == 1)
  circle_interior := fun j => j.elim0

end ExoticS4.Movie.FoamSaddleModel
