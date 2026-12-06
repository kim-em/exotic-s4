module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The two passages in a balanced torus sweep

Bare endpoint calculation for F, Figure 3 (2874–2878, 2896–2905), and extraction
of the inverse at the opposite deck displacement (2963–2970).
-/

@[expose] public section

namespace ExoticS4.Spikes.BalancedSweep

open DirectSum

/-- The two resolutions at a passage in F 2849–2855. -/
inductive Smoothing | selected | other

/-- The ends of a vertical wire on the two faces of the band in F 2874–2878. -/
inductive Face | bottom | top
  deriving DecidableEq

/-- Local attachment of the two hoop half-edges, listed outgoing first, then incoming.
The selected smoothing attaches the bottom foot to the outgoing half-edge (F 2874–2876,
choosing the direction of reading the bare hoop). -/
def feet : Smoothing → Face × Face
  | .selected => (.bottom, .top)
  | .other => (.top, .bottom)

/-- Follow each of the two hoop arcs from site i to site j. The outgoing half-edge
at either site meets the incoming half-edge at the other (F 2874–2878). -/
def arcEndpoints (i j : Smoothing) : (Face × Face) × (Face × Face) :=
  (((feet i).1, (feet j).2), ((feet i).2, (feet j).1))

/-- The double selection has two through strands. Each of the two mixed cones in
F 2896–2905 has a bottom arc and a top arc on complementary parts of the hoop. -/
theorem twoSiteEndpoints :
    arcEndpoints .selected .selected = ((.bottom, .top), (.top, .bottom)) ∧
    arcEndpoints .selected .other = ((.bottom, .bottom), (.top, .top)) ∧
    arcEndpoints .other .selected = ((.top, .top), (.bottom, .bottom)) := by decide

open CategoryTheory

/-- Eliminate the common selected summand from the cone of the lower route in
F 2864–2873, 2896–2901. The row and column operations act on maps from any test
object. The remaining entry is the composite of the two saddles. -/
theorem mixedConeCancellation {C : Type*} [Category* C] [Preadditive C]
    {W S U V : C} (i : U ⟶ S) (j : S ⟶ V) (s : W ⟶ S) (u : W ⟶ U) :
    let col (p : (W ⟶ S) × (W ⟶ U)) := (p.1 - p.2 ≫ i, p.2)
    let d (p : (W ⟶ S) × (W ⟶ U)) := (p.1 + p.2 ≫ i, -(p.1 ≫ j))
    let row (p : (W ⟶ S) × (W ⟶ V)) := (p.1, p.2 + p.1 ≫ j)
    row (d (col (s, u))) = (s, u ≫ i ≫ j) := by
  simp [Preadditive.sub_comp]

/-- Projecting a candidate inverse to deck degree `-t` preserves both composites
when they have degree zero (F 2963–2970). The two composites may be the identity
idempotents of different summands in the endomorphism ring of a biproduct. -/
theorem oppositeComponent {A : Type*} [Semiring A] (G : ℤ → AddSubmonoid A)
    [GradedRing G] {t : ℤ} {a b : A} (ha : a ∈ G t)
    (hab : a * b ∈ G 0) (hba : b * a ∈ G 0) :
    a * (decompose G b (-t) : A) = a * b ∧
    (decompose G b (-t) : A) * a = b * a := by
  rw [← coe_decompose_mul_add_of_left_mem G (j := -t) ha,
    ← coe_decompose_mul_add_of_right_mem G (i := -t) ha,
    add_neg_cancel, neg_add_cancel, decompose_of_mem_same G hab, decompose_of_mem_same G hba]
  exact ⟨rfl, rfl⟩

end ExoticS4.Spikes.BalancedSweep
