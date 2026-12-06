/-
Compact parameter stability for geometric cuts (F l.698-708).
-/
module

public import TauCeti.Analysis.Normed.Operator.Surjective
public import Mathlib.Topology.Compactness.Compact

/-!
# The compactness step in parameter-relative cut descent

We retain explicit continuous height and differential families on a fixed compact
reference carrier. Good cuts form an open set in parameter and level jointly.
This proves local stability, not the existence of cut graphs relative to a protected
boundary, and does not identify the intervening portion with a product cylinder.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter
open scoped Topology

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- The tube lemma in the form needed for a compact moving reference carrier. -/
theorem isOpen_compact_uniform {K : Set X} (hK : IsCompact K)
    {good : Set (P × X)} (hg : IsOpen good) :
    IsOpen {p | ∀ x ∈ K, (p, x) ∈ good} := by
  exact isOpen_iff_mem_nhds.mpr fun p hp =>
    hK.eventually_forall_of_forall_eventually fun x hx => hg.mem_nhds (hp x hx)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Regularity of a cut on a compact reference carrier, with the actual joint
framing/height differential supplied in fixed tangent coordinates. -/
def RegularCutOn (height : P × X → ℝ) (joint : P × X → E →L[ℝ] F)
    (carrier : Set X) (p : P) (a : ℝ) : Prop :=
  ∀ x ∈ carrier, height (p, x) = a → Function.Surjective (joint (p, x))

/-- F l.698-700: regular cuts are stable jointly in the isotopy parameter and the
level. Compactness is applied to the *whole* reference carrier, not just the old
level set, so new nontransverse intersection points cannot enter from elsewhere. -/
theorem isOpen_regularCutOn (height : P × X → ℝ) (joint : P × X → E →L[ℝ] F)
    (hh : Continuous height) (hj : Continuous joint) {K : Set X} (hK : IsCompact K) :
    IsOpen {z : P × ℝ | RegularCutOn height joint K z.1 z.2} := by
  simpa only [RegularCutOn, mem_union, mem_ofPred_eq, mem_preimage,
    Function.comp_apply, or_iff_not_imp_left, not_not] using
    isOpen_compact_uniform hK
      ((isOpen_ne_fun (hh.comp (continuous_fst.fst.prodMk continuous_snd))
        continuous_fst.snd).union
        (TauCeti.isOpen_setOf_surjective.preimage
          (hj.comp (continuous_fst.fst.prodMk continuous_snd))))

/-- Every point of a compact input region lies off the cut, so no label is split. -/
def AvoidsCutOn (height : P × X → ℝ) (balls : Set X) (p : P) (a : ℝ) : Prop :=
  ∀ x ∈ balls, height (p, x) ≠ a

/-- F l.700-701: avoiding compact closed input balls is an open condition in
parameter and cut level. The parameter may already include several cut choices. -/
theorem isOpen_avoidsCutOn (height : P × X → ℝ) (hh : Continuous height)
    {B : Set X} (hB : IsCompact B) :
    IsOpen {z : P × ℝ | AvoidsCutOn height B z.1 z.2} := by
  exact isOpen_compact_uniform hB
    (isOpen_ne_fun (hh.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd)

/-- F l.698-701: a regular cut off all input balls remains so in a product
neighborhood of the parameter and level. A boundary-relative application must
fix the level and separately require the height family to be fixed on its collar. -/
theorem eventually_regularCutOn_avoids
    (height : P × X → ℝ) (joint : P × X → E →L[ℝ] F)
    (hh : Continuous height) (hj : Continuous joint)
    {K B : Set X} (hK : IsCompact K) (hB : IsCompact B) {p : P} {a : ℝ}
    (hr : RegularCutOn height joint K p a) (hb : AvoidsCutOn height B p a) :
    ∀ᶠ z : P × ℝ in 𝓝 (p, a),
      RegularCutOn height joint K z.1 z.2 ∧ AvoidsCutOn height B z.1 z.2 := by
  exact ((isOpen_regularCutOn height joint hh hj hK).inter
    (isOpen_avoidsCutOn height hh hB)).mem_nhds ⟨hr, hb⟩

/-- F l.700: a compact parameter set needs only finitely many of the supplied
relative cut functions. Existence at every parameter is an explicit prerequisite;
this theorem does not turn Sard for parallel constants into relative cut selection.
Any protected-collar equality of these functions is retained because the functions
and their levels are not modified. -/
theorem exists_finite_regularCut_cover {ι : Type*}
    (height : ι → P × X → ℝ) (joint : ι → P × X → E →L[ℝ] F)
    (level : ι → ℝ) (hh : ∀ i, Continuous (height i)) (hj : ∀ i, Continuous (joint i))
    {K B : Set X} (hK : IsCompact K) (hB : IsCompact B)
    {T : Set P} (hT : IsCompact T)
    (hex : ∀ p ∈ T, ∃ i, RegularCutOn (height i) (joint i) K p (level i) ∧
      AvoidsCutOn (height i) B p (level i)) :
    ∃ I : Finset ι, ∀ p ∈ T, ∃ i ∈ I,
      RegularCutOn (height i) (joint i) K p (level i) ∧
        AvoidsCutOn (height i) B p (level i) := by
  simpa only [subset_def, mem_iUnion, mem_ofPred_eq, exists_prop] using
    hT.elim_finite_subcover
      (fun i => {p | RegularCutOn (height i) (joint i) K p (level i) ∧
        AvoidsCutOn (height i) B p (level i)})
      (fun i => ((isOpen_regularCutOn (height i) (joint i) (hh i) (hj i) hK).inter
        (isOpen_avoidsCutOn (height i) (hh i) hB)).preimage
        (continuous_id.prodMk continuous_const))
      (fun p hp => mem_iUnion.mpr (hex p hp))

end ExoticS4.Movie
