/-
The geometric puncture word of the product handle bar.
-/
module

public import ExoticS4.Paper.Manifold.ProductBarTorus
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# The product-bar puncture

X l.624–632 describes the external match by the boundary of the punctured torus.
In square coordinates the positive outer edge path is horizontal, vertical,
reverse horizontal, reverse vertical. Radial contraction toward the missing
center moves this path to the boundary of a small square around the puncture.
-/

public section

open Set Topology
open scoped unitInterval commutatorElement

namespace ExoticS4.KnotBar.ProductBar

noncomputable section

private abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem expLoop_eq_neg_one (t : I) : Circle.expLoop t = -1 ↔ t = half := by
  have hhalf : Circle.expLoop half = -1 := by
    rw [Circle.expLoop_apply, show 2 * Real.pi * half = Real.pi by
      change 2 * Real.pi * (1 / 2) = Real.pi
      ring]
    exact Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ hhalf⟩
  have hpos : 0 < (t : ℝ) := by
    refine lt_of_le_of_ne t.property.1 fun he ↦ ?_
    have hz : t = 0 := Subtype.ext he.symm
    rw [hz, Path.source] at ht
    have hc := congrArg (fun z : Circle ↦ (z : ℂ).re) ht
    norm_num at hc
  have h₁ : 2 * Real.pi * t ∈ Ioc 0 (2 * Real.pi) :=
    ⟨by positivity, mul_le_of_le_one_right (by positivity) t.property.2⟩
  have h₂ : 2 * Real.pi * half ∈ Ioc 0 (2 * Real.pi) := by
    change 2 * Real.pi * (1 / 2) ∈ Ioc 0 (2 * Real.pi)
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have he := Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp) h₁ h₂
    (by
      rw [← Circle.expLoop_apply, ← Circle.expLoop_apply]
      exact ht.trans hhalf.symm)
  exact Subtype.ext ((mul_right_inj' (by positivity : (2 * Real.pi) ≠ 0)).mp he)

private abbrev square := ({(half, half)}ᶜ : Set (I × I))

private def project (x : square) : puncturedTorus :=
  ⟨(Circle.expLoop x.val.1, Circle.expLoop x.val.2), fun h ↦
    x.property (Prod.ext ((expLoop_eq_neg_one _).mp (congrArg Prod.fst h))
      ((expLoop_eq_neg_one _).mp (congrArg Prod.snd h)))⟩

@[fun_prop] private theorem continuous_project : Continuous project := by
  unfold project
  fun_prop

private theorem zero_ne_half : (0 : I) ≠ half := fun h ↦ by
  have hc := congrArg Subtype.val h
  norm_num at hc

private theorem one_ne_half : (1 : I) ≠ half := fun h ↦ by
  have hc := congrArg Subtype.val h
  norm_num at hc

private abbrev bl : square := ⟨(0, 0), fun h ↦ zero_ne_half (congrArg Prod.fst h)⟩
private abbrev br : square := ⟨(1, 0), fun h ↦ one_ne_half (congrArg Prod.fst h)⟩
private abbrev tr : square := ⟨(1, 1), fun h ↦ one_ne_half (congrArg Prod.fst h)⟩
private abbrev tl : square := ⟨(0, 1), fun h ↦ zero_ne_half (congrArg Prod.fst h)⟩

private def edge (γ : Path (0 : I) 1) (c : I) (hc : c ≠ half) :
    Path (⟨(0, c), fun h ↦ hc (congrArg Prod.snd h)⟩ : square)
      ⟨(1, c), fun h ↦ hc (congrArg Prod.snd h)⟩ where
  toFun t := ⟨(γ t, c), fun h ↦ hc (congrArg Prod.snd h)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext γ.source rfl)
  target' := Subtype.ext (Prod.ext γ.target rfl)

private def swap (x : square) : square :=
  ⟨x.val.swap, fun h ↦ x.property (congrArg Prod.swap h)⟩

@[fun_prop] private theorem continuous_swap : Continuous swap := by
  unfold swap
  fun_prop

private def bottom : Path bl br := edge Path.id 0 zero_ne_half

private def right : Path br tr := (edge Path.id 1 one_ne_half).map continuous_swap

private def top : Path tl tr := edge Path.id 1 one_ne_half

private def left : Path bl tl := (edge Path.id 0 zero_ne_half).map continuous_swap

private def squareBoundary : Path bl bl :=
  bottom.trans (right.trans (top.symm.trans left.symm))

private theorem project_corner (a b : I) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : (a, b) ∈ square) : project ⟨(a, b), h⟩ = torusBase := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    exact Subtype.ext (Prod.ext (by simp [project, torusBase]) (by simp [project, torusBase]))

private theorem project_bl : project bl = torusBase :=
  project_corner 0 0 (.inl rfl) (.inl rfl) bl.property

private theorem project_br : project br = torusBase :=
  project_corner 1 0 (.inr rfl) (.inl rfl) br.property

private theorem project_tr : project tr = torusBase :=
  project_corner 1 1 (.inr rfl) (.inr rfl) tr.property

private theorem project_tl : project tl = torusBase :=
  project_corner 0 1 (.inl rfl) (.inr rfl) tl.property

/-- The positive boundary of the square mapped to the punctured torus, with the
four corners at the intersection of the two cutting circles (X l.624–632). -/
def squareLoop : Path torusBase torusBase :=
  (squareBoundary.map continuous_project).cast project_bl.symm project_bl.symm

private theorem squareLoop_edges : squareLoop =
    horizontalLoop.trans (verticalLoop.trans (horizontalLoop.symm.trans verticalLoop.symm)) := by
  have hb : (bottom.map continuous_project).cast project_bl.symm project_br.symm =
      horizontalLoop := by
    exact Path.ext (funext fun t ↦ Subtype.ext (show (Circle.expLoop t, Circle.expLoop 0) =
      (horizontalLoop t).val by simp))
  have hr : (right.map continuous_project).cast project_br.symm project_tr.symm =
      verticalLoop := by
    exact Path.ext (funext fun t ↦ Subtype.ext (show (Circle.expLoop 1, Circle.expLoop t) =
      (verticalLoop t).val by simp))
  have ht : (top.map continuous_project).cast project_tl.symm project_tr.symm =
      horizontalLoop := by
    exact Path.ext (funext fun t ↦ Subtype.ext (show (Circle.expLoop t, Circle.expLoop 1) =
      (horizontalLoop t).val by simp))
  have hl : (left.map continuous_project).cast project_bl.symm project_tl.symm =
      verticalLoop := by
    exact Path.ext (funext fun t ↦ Subtype.ext (show (Circle.expLoop 0, Circle.expLoop t) =
      (verticalLoop t).val by simp))
  rw [squareLoop, squareBoundary, Path.map_trans, Path.map_trans, Path.map_trans,
    ← Path.map_symm, ← Path.map_symm, Path.cast_trans _ _ _ project_br.symm,
    Path.cast_trans _ _ _ project_tr.symm, Path.cast_trans _ _ _ project_tl.symm,
    Path.cast_symm, Path.cast_symm, hb, hr, ht, hl]

/-- The boundary of the square reads as the commutator in the marked free group
of X l.624–632 and l.720–721. -/
theorem torusGroupEquiv_squareLoop :
    torusGroupEquiv (pathClass squareLoop) = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ := by
  simp [squareLoop_edges, commutatorElement_def, mul_assoc]

/-- Shrink about the center by the factor `1 - s/2`, from one to one half. -/
private def shrinkCoord (s t : I) : I :=
  ⟨(1 - (s : ℝ) / 2) * (t : ℝ) + (s : ℝ) / 4, by
    have hcoef : 0 ≤ 1 - (s : ℝ) / 2 := by linarith [s.property.2]
    exact ⟨by nlinarith [s.property.1, mul_nonneg hcoef t.property.1],
      by nlinarith [s.property.1, mul_nonneg hcoef (sub_nonneg.mpr t.property.2)]⟩⟩

private theorem shrinkCoord_eq_half (s t : I) (h : shrinkCoord s t = half) : t = half := by
  have h' := congrArg Subtype.val h
  change (1 - (s : ℝ) / 2) * (t : ℝ) + (s : ℝ) / 4 = 1 / 2 at h'
  have hprod : (1 - (s : ℝ) / 2) * ((t : ℝ) - 1 / 2) = 0 := by linarith
  have hpos : 0 < 1 - (s : ℝ) / 2 := by linarith [s.property.2]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hpos.ne'))

private def shrink (p : I × square) : square :=
  ⟨(shrinkCoord p.1 p.2.val.1, shrinkCoord p.1 p.2.val.2), fun h ↦ p.2.property
    (Prod.ext (shrinkCoord_eq_half _ _ (congrArg Prod.fst h))
      (shrinkCoord_eq_half _ _ (congrArg Prod.snd h)))⟩

@[fun_prop] private theorem continuous_shrink : Continuous shrink := by
  unfold shrink shrinkCoord
  fun_prop

private theorem shrink_zero (p : square) : shrink (0, p) = p := by
  exact Subtype.ext (Prod.ext (Subtype.ext (by simp [shrink, shrinkCoord]))
    (Subtype.ext (by simp [shrink, shrinkCoord])))

/-- The start of the small positive square encircling the puncture, with radius
one quarter in each real angular coordinate (X l.624–632). -/
def smallSquareBase : puncturedTorus := project (shrink (1, bl))

/-- The small positive square encircling the puncture (X l.624–632). -/
def smallSquareLoop : Path smallSquareBase smallSquareBase :=
  squareBoundary.map (show Continuous (fun p ↦ project (shrink (1, p))) by fun_prop)

/-- The diagonal from the intersection of the two cutting circles to the small square. -/
def smallSquareTail : Path torusBase smallSquareBase where
  toFun t := project (shrink (t, bl))
  continuous_toFun := by fun_prop
  source' := (congrArg project (shrink_zero bl)).trans project_bl
  target' := rfl

/-- The based positive puncture meridian, represented by a small square (X l.624–632). -/
def basedSmallSquareLoop : Path torusBase torusBase :=
  (smallSquareTail.trans smallSquareLoop).trans smallSquareTail.symm

/-- The radial square homotopy moves the full boundary to the small puncture meridian,
with the diagonal path recording the change of basepoint (X l.624–632). -/
theorem squareLoop_homotopic_basedSmallSquareLoop :
    squareLoop.Homotopic basedSmallSquareLoop := by
  let H : C(I × I, puncturedTorus) :=
    ⟨fun p ↦ project (shrink (p.2, squareBoundary p.1)), by fun_prop⟩
  have hh := homotopic_of_square H squareLoop smallSquareTail smallSquareTail smallSquareLoop
    (fun t ↦ (congrArg project (shrink_zero (squareBoundary t))).symm)
    (fun t ↦ congrArg (fun q ↦ project (shrink (t, q))) squareBoundary.target.symm)
    (fun t ↦ congrArg (fun q ↦ project (shrink (t, q))) squareBoundary.source.symm)
    (fun _ ↦ rfl)
  rw [← Path.Homotopic.Quotient.eq] at hh ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at hh
  simp only [basedSmallSquareLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  rw [← hh, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- The geometric puncture meridian has the external product-bar commutator word
(X l.624–632, l.720–721). -/
theorem torusGroupEquiv_basedSmallSquareLoop :
    torusGroupEquiv (pathClass basedSmallSquareLoop) = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆ :=
  (congrArg torusGroupEquiv (pathClass_eq squareLoop_homotopic_basedSmallSquareLoop).symm).trans
    torusGroupEquiv_squareLoop

end

end ExoticS4.KnotBar.ProductBar
