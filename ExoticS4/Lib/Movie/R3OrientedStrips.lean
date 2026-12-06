module

public import ExoticS4.Lib.Movie.R3Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3PlacedBlocks
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometric product test for both uniformly signed braid R3 maps

ETW Example 3.21 (1622–1626) reads the equal-label R3+ simple foam as the
identity web cylinder. The checkerboard middle strand has opposite direction
to the physical blue arrow. For the primitive algebraic block we retain
*all* pigment functions. Three separated graph strips determine that block
directly, including inadmissible and off-diagonal entries.
-/

@[expose] public noncomputable section
namespace ExoticS4.Movie.R3Placement

open CategoryTheory Gl2.Tangle Gl2.Tangle.ReidemeisterThree Gl2.Tangle.MovieTool.R3Input
open ExceptionalQuadruple (Plane)
open scoped ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The physical order on a horizontal line; the checkerboard cuts at its
left, middle, and right points are numbered 0, 2, and 1. -/
def code : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

/-- Smooth radius that rounds the two outer graphs inside the disk. -/
def radius (y : ℝ) : ℝ := Real.sqrt (y ^ 2 + cutoff y ^ 2)

theorem radius_arg_pos (y : ℝ) : 0 < y ^ 2 + cutoff y ^ 2 := by
  rcases eq_or_ne y 0 with rfl | h
  · norm_num [cutoff_core (y := 0) (by norm_num)]
  · positivity

/-- A smoothed braid consists of three ordered graphs with the actual fixed
end collars. The height parameter orients every graph upwards. -/
structure Smoothing where
  /-- Horizontal coordinate at each physical rank and height. -/
  x : Fin 3 → ℝ → ℝ
  /-- The rounded curves are smooth. -/
  smooth : ∀ i, ContDiff ℝ ∞ (x i)
  /-- Distinct ranks never meet. -/
  ordered : ∀ y, StrictMono (fun i => x i y)
  /-- Outside the central disk use the three original strands in spatial order. -/
  collar : ∀ i y, 1 / 8 ≤ y ^ 2 → x i y = ((i.val : ℝ) - 1) * |y|

/-- Explicit straightening of both all-oriented resolutions. -/
def standard : Smoothing where
  x i y := ((i.val : ℝ) - 1) * radius y
  smooth i := contDiff_const.mul ((show ContDiff ℝ ∞ (fun y : ℝ => y ^ 2 + cutoff y ^ 2) by
    fun_prop [cutoff]).sqrt (fun y => (radius_arg_pos y).ne'))
  ordered y _ _ h := mul_lt_mul_of_pos_right (sub_lt_sub_right (by exact_mod_cast h) 1)
    (Real.sqrt_pos.mpr (radius_arg_pos y))
  collar i y h := by simp [radius, cutoff_exterior h, Real.sqrt_sq_eq_abs]

/-- Interpolate any two graph smoothings with their six end germs fixed. -/
def trace (A B : Smoothing) (t : unitInterval) (i : Fin 3) (y : ℝ) : Plane :=
  ((1 - (t : ℝ)) * A.x i y + (t : ℝ) * B.x i y, y)

theorem trace_ordered (A B : Smoothing) (t : unitInterval) (y : ℝ) :
    StrictMono fun i => (trace A B t i y).1 := by
  intro i j h
  have hA := A.ordered y h
  have hB := B.ordered y h
  change (1 - (t : ℝ)) * _ + (t : ℝ) * _ < (1 - (t : ℝ)) * _ + (t : ℝ) * _
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simpa [← ht] using hA
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left hB ht)

theorem trace_collar (A B : Smoothing) (t : unitInterval) (i : Fin 3) (y : ℝ) (h : 1 / 8 ≤ y ^ 2) :
    trace A B t i y = (((i.val : ℝ) - 1) * |y|, y) := by
  simp only [trace, A.collar i y h, B.collar i y h, Prod.mk.injEq, and_true]
  ring

/-- Three independent regular height marks on each of the physical strips. -/
def markHeight : Arcs → ℝ
  | .inl (.inl _) => 1 / 2
  | .inl (.inr _) => 0
  | .inr _ => -1 / 2

/-- Read the physical rank in any of the three stacked rectangles. -/
def rank : Arcs → Fin 3 := Sum.elim (Sum.elim code code) code

/-- A material point in the placed smoothing. The embedding allows any
smooth change of planar chart, and injectivity suffices for this test. -/
def mark {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) (t : unitInterval) (a : Arcs) : Z :=
  place (trace A B t (rank a) (markHeight a))

/-- Two marked points lie on the same placed graph cylinder. -/
def sameStrip {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) (a b : Arcs) : Prop :=
  ∃ i u v, mark place A B 0 a = place (trace A B 0 i u) ∧
    mark place A B 1 b = place (trace A B 1 i v)

private theorem mark_rank {Z : Type} (place : Plane ↪ Z) (A B : Smoothing)
    (t : unitInterval) (a : Arcs) (i : Fin 3) (y : ℝ)
    (h : mark place A B t a = place (trace A B t i y)) : rank a = i := by
  have hp := place.injective h
  have hy : markHeight a = y := congrArg Prod.snd hp
  subst y
  exact (trace_ordered A B t _).injective (congrArg Prod.fst hp)

theorem sameStrip_iff {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) (a b : Arcs) :
    sameStrip place A B a b ↔ rank a = rank b := by
  constructor
  · rintro ⟨i, u, v, h, h'⟩
    exact (mark_rank place A B 0 a i u h).trans (mark_rank place A B 1 b i v h').symm
  · intro h
    exact ⟨rank a, markHeight a, markHeight b, rfl, by simp only [mark, h]⟩

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Direct BHPW product matrix. The shared completion and its inverse
cancel on each oriented strip; the product has no elementary critical point. -/
def entry {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) (σ τ : Arcs → Bool) : R :=
  Web.chi (∀ a b, sameStrip place A B a b → σ a = τ b)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem regular_adm (σ : Arcs → Bool) :
    (orientedObject (P := P) (k := k)).web.Adm σ ↔
      ∀ a b, rank a = rank b → σ a = σ b := by
  change (resolution true false false false).Adm σ ↔ _
  simp [Web.Adm, resolution_next, resolution_out, successor, smoothing,
    Set.mem_range, Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, rank, code]
  grind

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem entry_eq {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) :
    (entry place A B : Matrix _ _ R) = (orientedObject (P := P) (k := k)).web.proj := by
  funext σ τ
  change entry place A B σ τ = (resolution true false false false).proj σ τ
  by_cases h : σ = τ
  · subst τ
    rw [Web.proj_apply_self]
    exact Web.chi_congr ((forall_congr' fun a => forall_congr' fun b =>
      imp_congr_left (sameStrip_iff place A B a b)).trans (regular_adm (P := P) (k := k) σ).symm)
  · rw [Web.proj_apply_ne _ h]
    apply Web.chi_neg
    intro ha
    exact h (funext fun a => ha a a ((sameStrip_iff place A B a a).mpr rfl))

/-- Placed oriented strips reproduce both actual Gaussian primitive blocks.
The reverse reading uses the reversed path as well as the inverse chain map. -/
theorem uniform_entries {Z : Type} (place : Plane ↪ Z) (A B : Smoothing) (b : Bool) :
    entry place A B = (forwardEntry (p := b) (q := b) (r := b)
      (MovieTool.R3Placement.braidEquiv (P := P) (k := k) b).hom).val ∧
    entry place B A = (backwardEntry (p := b) (q := b) (r := b)
      (MovieTool.R3Placement.braidEquiv (P := P) (k := k) b).inv).val := by
  cases b
  · exact ⟨(entry_eq place A B).trans (congrArg Subtype.val negative_forwardEntry_id).symm,
      (entry_eq place B A).trans (congrArg Subtype.val negative_backwardEntry_id).symm⟩
  · exact ⟨(entry_eq place A B).trans (congrArg Subtype.val positive_forwardEntry_id).symm,
      (entry_eq place B A).trans (congrArg Subtype.val positive_backwardEntry_id).symm⟩

end ExoticS4.Movie.R3Placement
