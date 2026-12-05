/-
Finite obstruction tests for the nonempty torus-band acceptance test, K.5b.
X l.1988-1990, 2026-2030, 2711-2713; F l.1346-1383, 2591-2595.
-/
module

public import ExoticS4.Lib.Homological.GComplex
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# What planar composition does not supply at a nonempty torus face

These are obstruction certificates, **not** a construction of the geometric torus band.
They isolate three logically different gaps in blueprint-F §5.9:

* the cap-and-through-wire routing has alternating endpoints, so it is not a crossingless
  planar routing in the chosen chart;
* planar stacking alone need not admit a front/back interchange, even at a marked wire;
* an invertible, natural, unit-normalized comparison need not satisfy either stacking
  relation, even with morphism complexes concentrated in bidegree `(0, 0)`.

The abstract inputs below deliberately retain only the boundary-routing or composition
operation used by the relevant test. No gl₂ evaluation, geometric descent, or compatibility
with a torus trace is assumed or constructed. In particular the first test does not exclude
crossing complexes, and the second is a countermodel to deriving slides from composition
alone, not a counterexample to K.4 or to the signed disk theory of F.
-/

@[expose] public section

namespace ExoticS4.Strict.TorusBand

/-- The part of a crossingless planar input needed by the local routing test: disjoint
arcs cannot join alternating endpoints on the boundary of one disk. No evaluation is used.
This is the obstruction pictured in blueprint-F §5.9(3). -/
structure PlanarRouting (n : ℕ) where
  /-- Unoriented connectivity of boundary endpoints. -/
  joins : Fin n → Fin n → Prop
  /-- The necessary nonalternation condition for disjoint planar arcs. -/
  nonalternating : ∀ i j k l, i < j → j < k → k < l → joins i k → ¬ joins j l

/-- The front cap joins positions `0, 2`; the back through-wire joins positions `1, 3`.
The fourth endpoint is the other end of the wire, outside the three-point edge picture.
X l.2026-2030 requires such wires before width reduction. -/
def CapAndWire (D : PlanarRouting 4) : Prop := D.joins 0 2 ∧ D.joins 1 3

/-- No crossingless planar chart realizes the interleaved cap and through-wire. This
does not say that their crossing complex is zero, or that no dg replacement exists. -/
theorem not_capAndWire (D : PlanarRouting 4) : ¬ CapAndWire D :=
  fun h => D.nonalternating 0 1 2 3 (by decide) (by decide) (by decide) h.1 h.2

/-- The same local test with two through-wires, so their orientations can cancel at the
cutting face. The cap is `(0, 2)`, and the wires are `(1, 4)` and `(3, 5)`. -/
def CapAndTwoWires (D : PlanarRouting 6) : Prop :=
  D.joins 0 2 ∧ D.joins 1 4 ∧ D.joins 3 5

/-- Adding an oppositely oriented through-wire does not remove the planar obstruction. -/
theorem not_capAndTwoWires (D : PlanarRouting 6) : ¬ CapAndTwoWires D :=
  fun h => D.nonalternating 0 1 2 4 (by decide) (by decide) (by decide) h.1 h.2.1

/-- Boundary signs for the cap and two wires. At the input face the two through-wires
have opposite signs, as required for a balanced nonempty configuration. This is local
combinatorial data, not a geometric torus-band realization. -/
def balancedSigns : Fin 6 → ℤ := ![1, 1, -1, -1, -1, 1]

/-- The two input wires are balanced. -/
theorem balancedSigns_input : balancedSigns 1 + balancedSigns 3 = 0 := rfl

/-- All three routed pairs carry opposite endpoint signs. -/
theorem balancedSigns_pairs :
    balancedSigns 0 + balancedSigns 2 = 0 ∧
      balancedSigns 1 + balancedSigns 4 = 0 ∧
        balancedSigns 3 + balancedSigns 5 = 0 := ⟨rfl, rfl, rfl⟩

/-! ## Composition does not imply an interchange -/

/-- Distinguishable layers and a retained nonempty boundary wire. -/
inductive Layer where
  | front
  | back
  | wire
  deriving DecidableEq

/-- The free ordered layer words. Multiplication is planar juxtaposition; it is associative
and unital, without any exchange of layers. -/
abbrev LayerWord := FreeMonoid Layer

/-- The free monoidal category with only identity arrows on ordered layer words.
It is a countermodel to obtaining a slide from monoidal composition alone. -/
abbrev OrderedLayers := CategoryTheory.Discrete LayerWord

open CategoryTheory

/-- Insert a layer word on the left. This is the individual action available from planar
composition; asking two such actions to exchange needs additional information. -/
def insertLayers (a : LayerWord) : OrderedLayers ⥤ OrderedLayers :=
  Discrete.functor fun w => Discrete.mk (a * w)

/-- The nonempty wire object on which the two orders will be compared. -/
def wireObject : OrderedLayers := Discrete.mk (FreeMonoid.of Layer.wire)

/-- The front face action in the free composition test. -/
def frontAction : OrderedLayers ⥤ OrderedLayers := insertLayers (FreeMonoid.of Layer.front)

/-- The back face action in the free composition test. -/
def backAction : OrderedLayers ⥤ OrderedLayers := insertLayers (FreeMonoid.of Layer.back)

/-- Each individual action respects stacking at the object level. The full maps are
functorial by construction. The order reflects that `⋙` applies the left functor first. -/
theorem insertLayers_stack (a b : LayerWord) (x : OrderedLayers) :
    (insertLayers b ⋙ insertLayers a).obj x = (insertLayers (a * b)).obj x :=
  congrArg Discrete.mk (mul_assoc a b x.as).symm

/-- Inserting the empty band is the identity at every object. -/
theorem insertLayers_unit (x : OrderedLayers) : (insertLayers 1).obj x = x :=
  (congrArg Discrete.mk (one_mul x.as)).trans (Discrete.mk_as x)

/-- There is not even a component of a slide at the marked wire in the free planar
composition input. Hence a natural interchange cannot follow from composition alone. -/
theorem no_ordered_slide_component :
    ¬ Nonempty ((frontAction ⋙ backAction).obj wireObject ⟶
      (backAction ⋙ frontAction).obj wireObject) := by
  rintro ⟨f⟩
  have hf := Discrete.eq_of_hom f
  simp [frontAction, backAction, insertLayers, wireObject, FreeMonoid.ext_iff] at hf

/-- Consequently no natural transformation exchanges the actions in this abstract planar
input. This conclusion is stronger than failure of strict equality. -/
theorem no_ordered_slide :
    ¬ Nonempty (frontAction ⋙ backAction ⟶ backAction ⋙ frontAction) :=
  fun ⟨s⟩ => no_ordered_slide_component ⟨s.app wireObject⟩

/-! ## Naturality and negative-Hom vanishing do not imply pasting -/

/-- A scalar comparison for two independently stacked band indices. In the one-object
linear category with endomorphisms `ℚ`, both face actions can be the identity, and the
three-variable planar operation is multiplication. Such a family is automatically natural.
Pasting is a separate multiplicativity condition in each index (F l.1355-1383). -/
abbrev ScalarComparison := ℕ → ℕ → ℚ

/-- Stacking the front bands in this scalar test. Whiskering is trivial since the actions
are identity functors. This is one of the two distributive-law hexagons. -/
def FrontPasting (s : ScalarComparison) : Prop :=
  ∀ m m' n, s (m + m') n = s m n * s m' n

/-- Stacking the back bands; the second independent hexagon. -/
def BackPasting (s : ScalarComparison) : Prop :=
  ∀ m n n', s m (n + n') = s m n * s m n'

/-- A unit-normalized, invertible natural comparison which fails both pastings. -/
def badComparison (m n : ℕ) : ℚ := if m = 0 ∨ n = 0 then 1 else -1

/-- All scalar comparison components have bidegree `(0, 0)`. -/
theorem comparison_degree (s : ScalarComparison) (m n : ℕ) :
    s m n ∈ (GComplex.ofModule (k := ℚ) ℚ).deg 0 0 :=
  GComplex.mem_ofModule_deg_zero ℚ _

/-- Every component is closed in the scalar dg model. -/
theorem comparison_closed (s : ScalarComparison) (m n : ℕ) :
    (GComplex.ofModule (k := ℚ) ℚ).d (s m n) = 0 := rfl

/-- Naturality simultaneously in front, back, and the argument: the planar map on arrows
is the product `f * g * h`. This holds for *every* scalar comparison, so cannot imply
either stacking relation. -/
theorem comparison_natural (s : ScalarComparison) (m n : ℕ) (f g h : ℚ) :
    s m n * (f * g * h) = (f * g * h) * s m n := mul_comm _ _

/-- The scalar Hom complex has no negative-degree chains, a stronger statement than the
negative cohomology vanishing used in K.2. -/
theorem scalar_no_negative_chains {t q : ℤ} (ht : t < 0) {x : ℚ}
    (hx : x ∈ (GComplex.ofModule (k := ℚ) ℚ).deg t q) : x = 0 := by
  exact GComplex.eq_zero_of_mem_ofModule_deg ℚ (by omega) hx

/-- The empty front band comparison is the identity. -/
theorem badComparison_front_unit (n : ℕ) : badComparison 0 n = 1 := by
  simp [badComparison]

/-- The empty back band comparison is the identity. -/
theorem badComparison_back_unit (m : ℕ) : badComparison m 0 = 1 := by
  simp [badComparison]

/-- Every component is its own inverse. -/
theorem badComparison_invertible (m n : ℕ) : badComparison m n * badComparison m n = 1 := by
  grind [badComparison]

/-- Naturality, invertibility, both unit laws and negative-Hom vanishing do not force
front stacking: at `(m, m', n) = (1, 1, 1)` the two sides are `-1` and `1`. -/
theorem badComparison_not_frontPasting : ¬ FrontPasting badComparison := by
  intro h
  have hh := h 1 1 1
  norm_num [badComparison] at hh

/-- Back stacking fails independently at the same positive indices. -/
theorem badComparison_not_backPasting : ¬ BackPasting badComparison := by
  intro h
  have hh := h 1 1 1
  norm_num [badComparison] at hh

/-! The scalar test is realized by actual functors and natural isomorphisms below.
The dg enhancement of its only Hom space is the `ofModule ℚ` already tested above. -/

/-- The one-object rational linear category underlying the scalar test. Composition is
multiplication; its Hom complex is concentrated in bidegree `(0, 0)`. -/
abbrev ScalarCategory := SingleObj ℚ

/-- Each face acts by the identity, indexed by the number of stacked elementary bands. -/
def scalarFaceAction (_ : ℕ) : ScalarCategory ⥤ ScalarCategory := 𝟭 _

/-- Individual face actions are strictly compatible with stacking. -/
theorem scalarFaceAction_stack (m n : ℕ) :
    scalarFaceAction (m + n) = scalarFaceAction m ⋙ scalarFaceAction n := rfl

/-- Individual face units are strict. -/
theorem scalarFaceAction_unit : scalarFaceAction 0 = 𝟭 ScalarCategory := rfl

/-- An actual natural isomorphism between the two composite face functors. Its components
are invertible and natural, but the family does not paste. The face-index categories are
discrete, so naturality in those indices is automatic; scalar naturality is also verified
in `comparison_natural`. No geometric marking is imposed in this countermodel. -/
def badSlide (m n : ℕ) :
    scalarFaceAction m ⋙ scalarFaceAction n ≅ scalarFaceAction n ⋙ scalarFaceAction m :=
  NatIso.ofComponents
    (fun _ =>
      { hom := badComparison m n
        inv := badComparison m n
        hom_inv_id := badComparison_invertible m n
        inv_hom_id := badComparison_invertible m n })
    (fun {_ _} (f : ℚ) => mul_comm (badComparison m n) f)

/-- Even actual natural isomorphisms with strict individual actions need not paste.
Since all actions are identities, the whiskering in the front hexagon is trivial. -/
theorem badSlide_not_front_pasting :
    ¬ (∀ m m' n, (badSlide (m + m') n).hom =
      (badSlide m n).hom ≫ (badSlide m' n).hom) := by
  intro h
  have hh := congrArg (fun φ => φ.app (SingleObj.star ℚ)) (h 1 1 1)
  norm_num [badSlide, badComparison, SingleObj.comp_as_mul] at hh

end ExoticS4.Strict.TorusBand
