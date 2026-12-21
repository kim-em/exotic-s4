import ExoticS4.Paper.Manifold.PlanarHandlebodyHelicalLoopClasses

/-! # Access paths for the doubled C7 cap arcs

For X 1493–1496, both caps already have the same planar arc. The
resulting vertical rectangle is nullhomotopic in the solid. Comparing
the helical cuff with the fixed disk-dual basis additionally requires
a comparison of the actual basing paths.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- Both cap arcs have exactly the same planar projection, including
their parametrizations and endpoints (X 1493–1496). -/
theorem drawingCapSolidPath_projection {n : ℕ} (e : Pants.Edge n) (top : Bool) (t : I) :
    (drawingCapSolidPath top e t).val.1 = (drawingPath e t).val := by
  rfl

/-- The boundary of the vertical rectangle over the common planar
arc, before inserting the two wall turns (X 1493–1496). -/
def drawingVerticalLoop {n : ℕ} (e : Pants.Edge n) :=
  (((drawingVerticalSolidPath e false).trans (drawingCapSolidPath true e)).trans
    (drawingVerticalSolidPath e true).symm).trans (drawingCapSolidPath false e).symm

/-- Matching planar projections make the vertical rectangle
nullhomotopic; the helical cuff has two additional turns
(X 1493–1496). -/
theorem drawingVerticalLoop_nullhomotopic {n : ℕ} (e : Pants.Edge n) :
    (drawingVerticalLoop e).Homotopic (Path.refl _) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [drawingVerticalLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.eq.mpr (drawingCapSolidPath_square e),
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl]

/-- In the displayed basing convention the required exact difference
word is equivalent to centralization of the left generator by the
actual access class. Nullity of that class is stronger
(X 1493–1496). -/
theorem drawingHelicalBasedLoop_eq_difference_iff {n : ℕ} (e : Pants.Edge n)
    (i : Fin (Pants.genus n)) (h : drawingLeftWall e = some i) :
    pathClass (drawingHelicalBasedLoop e) =
        cutDualLoop i * (cutDualLoop (drawingRightHole e))⁻¹ ↔
      Commute (pathClass (drawingLeftAccessLoop e i h)) (cutDualLoop i) := by
  simp only [drawingHelicalBasedLoop_class_some e i h, mul_right_cancel_iff,
    mul_inv_eq_iff_eq_mul, Commute, SemiconjBy]

/-- The lower half-plane arcs lie in the actual contractible planar
core, at every path parameter (X 1493–1496). -/
theorem drawingPath_mem_core_of_lower {n : ℕ} (e : Pants.Edge n)
    (hp : Pants.edgePage e = false) (t : I) :
    drawingPath e t ∈ PlanarCore (Pants.genus n) := by
  exact fun _ => Or.inr (by simp [drawingPath, drawingPoint, semicirclePoint, hp])

/-- A point of the upper-page arc with seed edge index `16`. Its
imaginary part is three, above the intermediate hole
(X 1493–1496). -/
def drawingUpperAccessPoint (n : ℕ) : Region (Pants.genus n) :=
  ⟨⟨12, 3⟩, ⟨(show ‖(⟨12, 3⟩ : ℂ)‖ ≤ 15 from by
    nlinarith [norm_nonneg (⟨12, 3⟩ : ℂ),
      show ‖(⟨12, 3⟩ : ℂ)‖ ^ 2 = 153 from by
        norm_num [Complex.sq_norm, Complex.normSq_apply]]).trans
      (show (15 : ℝ) ≤ 3 * (Pants.genus n : ℝ) + 3 from by
        nlinarith [show (27 : ℝ) ≤ (Pants.genus n : ℝ) from by
          exact_mod_cast Nat.le_add_right 27 n]),
    fun j => (show (1 : ℝ) ≤ 3 from by norm_num).trans (by
      simpa [holeCenter] using
        Complex.abs_im_le_norm ((⟨12, 3⟩ : ℂ) - holeCenter j))⟩⟩

/-- This fixed upper seed edge has diameter endpoints at nine and
fifteen, for every refinement (X 1493–1504). -/
theorem drawingUpperAccessEdge_diameter (n : ℕ) :
    drawingDiameter (Sum.inl 16 : Pants.Edge n) = (9, 15) := by
  norm_num [drawingDiameter, drawingVertex, Pants.hamiltonianRank, Pants.insertPositions,
    Pants.Seed.hamiltonianPosition, Pants.edge, Pants.Seed.edge, drawingAbscissa]

/-- The chosen point belongs to the full upper-page arc for every
refinement (X 1493–1504). -/
theorem drawingUpperAccessPoint_mem_arc (n : ℕ) :
    drawingUpperAccessPoint n ∈ drawingArc (Sum.inl 16 : Pants.Edge n) := by
  norm_num [drawingArc, drawingSemicircle, Pants.edgePage, Pants.Seed.edgePage,
    drawingUpperAccessEdge_diameter, openSemicircle, drawingUpperAccessPoint]

/-- This actual upper-page arc point is outside the planar core: it
lies above the intermediate hole centre at twelve (X 1493–1496). -/
theorem drawingUpperAccessPoint_not_mem_core (n : ℕ) :
    drawingUpperAccessPoint n ∉ PlanarCore (Pants.genus n) := by
  exact fun hc => (by
    have hh := hc (⟨3, by simp only [Pants.genus]; omega⟩ : Fin (Pants.genus n))
    norm_num [drawingUpperAccessPoint, cutAbscissa] at hh)

/-- The existing upper-page arcs cannot all be contracted by retaining
them inside the original planar core (X 1493–1496). -/
theorem drawingUpperArc_not_subset_core (n : ℕ) :
    ¬ drawingArc (Sum.inl 16 : Pants.Edge n) ⊆ PlanarCore (Pants.genus n) :=
  fun h => drawingUpperAccessPoint_not_mem_core n (h (drawingUpperAccessPoint_mem_arc n))

end ExoticS4.KnotBar.PlanarHandlebody
