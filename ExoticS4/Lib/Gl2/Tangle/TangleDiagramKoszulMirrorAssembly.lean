/-
Unified tangle diagram, Koszul reordering, and mirror duality assembly bridging all 15 pure
diagram, table, canonical-state, Koszul-cube, and mirror leaves: diagram syntax & contexts,
crossing cubes & surgery smoothings, diagonal cube differentials, decidable diagram tables,
canonical state paths, Koszul sign cocycles & crossing-reordering isomorphisms, and mirror
diagrams, matched resolutions & transposed state duality (Paper F §§2.2–2.3, l.1190–1200,
1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Diagram
public import ExoticS4.Lib.Gl2.Tangle.DiagramCrossings
public import ExoticS4.Lib.Gl2.Tangle.DiagramSmoothing
public import ExoticS4.Lib.Gl2.Tangle.DiagramDifferential
public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.DiagramReorderStates
public import ExoticS4.Lib.Gl2.Tangle.DiagramTable
public import ExoticS4.Lib.Gl2.Tangle.TableStates
public import ExoticS4.Lib.Gl2.Tangle.CanonicalStates
public import ExoticS4.Lib.Gl2.Tangle.CanonicalPaths
public import ExoticS4.Lib.Gl2.Tangle.DiagramMirror
public import ExoticS4.Lib.Gl2.Tangle.MirrorMatch
public import ExoticS4.Lib.Gl2.Tangle.MirrorStates
public import ExoticS4.Lib.Gl2.Tangle.KoszulCube
public import ExoticS4.Lib.Gl2.Tangle.KoszulReorder

/-!
# Unified Tangle Diagram, Koszul Reordering, and Mirror Duality Assembly

This module bridges all fifteen pure diagram, table, canonical-state, Koszul-cube, and mirror
leaves under `ExoticS4.Lib.Gl2.Tangle.*` into four interlocking packages and a top-level master
assembly for Paper F §§2.2–2.3:

1. **Section 1 — Tangle Diagrams, Crossings, Smoothings & Cube Differentials Package**
   (`Diagram`, `DiagramCrossings`, `DiagramSmoothing`, `DiagramDifferential`):
   Proves context functoriality (`map_id`, `map_comp`, `map_iso`, `map_hequiv`, context
   composition and exterior crossing additivity), surgery list laws (`surgeries_append`,
   `surgeries_perm_comm`, `surgeries_reindex`), crossing/resolution cardinalities
   (`Fintype.card D.Crossing = D.crossings`, `Fintype.card D.complex.X.ι = 2 ^ D.crossings`),
   degree-shift and `Raises` uniqueness/degree-jump laws, and sharp single-crossing / vanishing
   cube differential entry formulas; bundled in `DiagramCubePackage`.

2. **Section 2 — Diagram Tables, Canonical States & Canonical Paths Package**
   (`DiagramTable`, `TableStates`, `CanonicalStates`, `CanonicalPaths`):
   Establishes `Numbering` finiteness and `IsIndexing` cardinality/reflexivity laws, reflexive
   table reorderings, composite tables for `Diagram.compose`, exact modular bijections for table
   colourings and resolutions, oriented degree-zero vanishing, tensor/reglue/close
   characterizations of `Canonical` and `IsState`, canonical-state entry algebra and homotopy
   invariance, uniqueness and invertibility of `Carries` coefficients, and exterior
   `DiagramContext` extension of canonical paths; bundled in `TableCanonicalPathsPackage`.

3. **Section 3 — Crossing Reordering, Koszul Cube Signs & Reorder Isomorphisms Package**
   (`DiagramReorder`, `DiagramReorderStates`, `KoszulCube`, `KoszulReorder`):
   Proves the algebraic laws of `Koszul.edgeSign`, `Koszul.crossSign`, and `Koszul.reorderSign`
   — including even-degree triviality, sign-negation invariance, symmetry, and the three-order
   cocycle identity `reorderSign r s d * reorderSign s t d = reorderSign r t d` — plus 2-face
   anticommutativity and reordering invariance of Koszul cubes; constructs reflexive and
   symmetric `Diagram.Reordering` groupoid operations (`Reordering.refl`, `Reordering.symm`);
   and proves preservation of crossings, shifts, canonicality, admissibility, even-degree unit
   signs, and symmetric `Matches`; bundled in `KoszulReorderPackage`.

4. **Section 4 — Mirror Diagrams, Mirror Matching & Mirror State Duality Package**
   (`DiagramMirror`, `MirrorMatch`, `MirrorStates`):
   Constructs the explicit order-preserving crossing bijection `mirrorCrossing`, proves exact
   mirror degree/bit/base/raises/weight laws (`mirror.degrees = -degrees`,
   `mirror.weight (mirrorVertex j) (mirrorVertex i) = weight i j`), proves contravariant
   functoriality and homotopy preservation of `mirrorMap`, establishes mirror preservation of
   canonicality, admissibility, and boundary colours via `mirrorMatch`, and gives explicit
   inverse entry/match formulas for `mirrorEquiv`; bundled in `MirrorDualityPackage`.

5. **Section 5 — Master Tangle Diagram, Koszul Reordering & Mirror Duality Assembly**:
   Proves cross-package coherence theorems (reordering–mirror sign invariance and transposed
   canonical transport, table–reordering–canonical-path homotopy pipeline, full
   cube–Koszul–canonical–mirror duality, and context–HEquiv–mirror transport) and assembles all
   four packages into `TangleDiagramKoszulMirrorAssemblyPackage`.

References: Paper F, Sections 2.2–2.3 (l.1190–1200, 1272–1283).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.TangleDiagramKoszulMirrorAssembly

open CategoryTheory Equiv Finset
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Diagram
open ExoticS4.Gl2.Tangle.FoamCat
open ExoticS4.Gl2.Tangle.Koszul
open ExoticS4.Gl2.Tangle.MovieTool
open scoped Web

/-! ## Section 1: Tangle Diagrams, Crossings, Smoothings & Cube Differentials -/

section DiagramCube

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### 1.1 One-hole diagram contexts: composition, functoriality, and homotopy invariance -/

/-- Number of crossings lying strictly in the exterior of a one-hole diagram context. -/
def contextExtCrossings {C D : Type} : DiagramContext P k C D → ℕ
  | .hole => 0
  | .left H E => contextExtCrossings H + E.crossings
  | .right E H => E.crossings + contextExtCrossings H
  | .reglue _ H => contextExtCrossings H
  | .close _ H => contextExtCrossings H

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Plugging a diagram into a one-hole context adds the interior and exterior crossing counts. -/
theorem crossings_plug {C D : Type} (H : DiagramContext P k C D) (X : Diagram P k C) :
    (H.plug X).crossings = contextExtCrossings H + X.crossings := by
  induction H with
  | hole => simp [DiagramContext.plug, contextExtCrossings]
  | left H E ih =>
    simp only [DiagramContext.plug, Diagram.crossings, contextExtCrossings, ih]
    omega
  | right E H ih =>
    simp only [DiagramContext.plug, Diagram.crossings, contextExtCrossings, ih]
    omega
  | reglue θ H ih => exact ih
  | close f H ih => exact ih

/-- Composition of two one-hole diagram contexts, placing the inner context into the outer hole. -/
def contextComp {C D E : Type} :
    DiagramContext P k D E → DiagramContext P k C D → DiagramContext P k C E
  | .hole, H₂ => H₂
  | .left H₁ G, H₂ => .left (contextComp H₁ H₂) G
  | .right G H₁, H₂ => .right G (contextComp H₁ H₂)
  | .reglue θ H₁, H₂ => .reglue θ (contextComp H₁ H₂)
  | .close f H₁, H₂ => .close f (contextComp H₁ H₂)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Plugging into a composite context agrees with iterated plugging. -/
theorem plug_contextComp {C D E : Type} (H₁ : DiagramContext P k D E)
    (H₂ : DiagramContext P k C D) (X : Diagram P k C) :
    (contextComp H₁ H₂).plug X = H₁.plug (H₂.plug X) := by
  induction H₁ with
  | hole => rfl
  | left H₁ G ih => exact congrArg (Diagram.tensor · G) ih
  | right G H₁ ih => exact congrArg (Diagram.tensor G ·) ih
  | reglue θ H₁ ih => exact congrArg (Diagram.reglue θ) ih
  | close f H₁ ih => exact congrArg (Diagram.close f) ih

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Exterior crossing counts are additive under context composition. -/
theorem extCrossings_contextComp {C D E : Type} (H₁ : DiagramContext P k D E)
    (H₂ : DiagramContext P k C D) :
    contextExtCrossings (contextComp H₁ H₂) =
      contextExtCrossings H₁ + contextExtCrossings H₂ := by
  induction H₁ with
  | hole => simp [contextComp, contextExtCrossings]
  | left H₁ G ih =>
    simp only [contextComp, contextExtCrossings, ih]
    omega
  | right G H₁ ih =>
    simp only [contextComp, contextExtCrossings, ih]
    omega
  | reglue θ H₁ ih => exact ih
  | close f H₁ ih => exact ih

/-- Extending the identity chain map through any one-hole context yields the identity. -/
theorem contextMap_id {C D : Type} (H : DiagramContext P k C D) (X : Diagram P k C) :
    H.map (𝟙 X.complex) = 𝟙 (H.plug X).complex := by
  induction H with
  | hole => rfl
  | left H E ih =>
    change FoamCat.tensor.tensorMap (H.map (𝟙 X.complex)) (𝟙 E.complex) = _
    rw [ih, Pairing.tensorMap_id]
    rfl
  | right E H ih =>
    change FoamCat.tensor.tensorMap (𝟙 E.complex) (H.map (𝟙 X.complex)) = _
    rw [ih, Pairing.tensorMap_id]
    rfl
  | reglue θ H ih =>
    change (Cx.map (FoamCat.reglue θ)).map (H.map (𝟙 X.complex)) = _
    rw [ih, CategoryTheory.Functor.map_id]
    rfl
  | close f H ih =>
    change (Cx.map (FoamCat.reindex f)).map (H.map (𝟙 X.complex)) = _
    rw [ih, CategoryTheory.Functor.map_id]
    rfl

/-- Extending chain maps through any one-hole context respects composition. -/
theorem contextMap_comp {C D : Type} (H : DiagramContext P k C D) {X Y Z : Diagram P k C}
    (φ : X.complex ⟶ Y.complex) (ψ : Y.complex ⟶ Z.complex) :
    H.map (φ ≫ ψ) = H.map φ ≫ H.map ψ := by
  induction H with
  | hole => rfl
  | left H E ih =>
    change FoamCat.tensor.tensorMap (H.map (φ ≫ ψ)) (𝟙 E.complex) = _
    rw [ih, ← Category.id_comp (𝟙 E.complex), Pairing.tensorMap_comp]
    rfl
  | right E H ih =>
    change FoamCat.tensor.tensorMap (𝟙 E.complex) (H.map (φ ≫ ψ)) = _
    rw [ih, ← Category.id_comp (𝟙 E.complex), Pairing.tensorMap_comp]
    rfl
  | reglue θ H ih =>
    change (Cx.map (FoamCat.reglue θ)).map (H.map (φ ≫ ψ)) = _
    rw [ih, Functor.map_comp]
    rfl
  | close f H ih =>
    change (Cx.map (FoamCat.reindex f)).map (H.map (φ ≫ ψ)) = _
    rw [ih, Functor.map_comp]
    rfl

/-- Extending a chain isomorphism through any one-hole context yields a chain isomorphism. -/
def contextMapIso {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : X.complex ≅ Y.complex) : (H.plug X).complex ≅ (H.plug Y).complex where
  hom := H.map e.hom
  inv := H.map e.inv
  hom_inv_id := by rw [← contextMap_comp, e.hom_inv_id, contextMap_id]
  inv_hom_id := by rw [← contextMap_comp, e.inv_hom_id, contextMap_id]

/-- Extending a homotopy equivalence through any one-hole context yields a homotopy equivalence. -/
def contextMapHEquiv {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : Cx.HEquiv X.complex Y.complex) :
    Cx.HEquiv (H.plug X).complex (H.plug Y).complex where
  hom := H.map e.hom
  inv := H.map e.inv
  hom_inv := by
    rw [← contextMap_comp, ← contextMap_id]
    exact H.map_homotopic e.hom_inv
  inv_hom := by
    rw [← contextMap_comp, ← contextMap_id]
    exact H.map_homotopic e.inv_hom

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Binary planar composition adds the crossing counts of its two factors. -/
theorem crossings_compose {C C₁ C₂ : Type} (θ : Perm (C₁ ⊕ C₂)) (f : C ↪ C₁ ⊕ C₂)
    (D : Diagram P k C₁) (E : Diagram P k C₂) :
    (Diagram.compose θ f D E).crossings = D.crossings + E.crossings := rfl

/-! ### 1.2 Surgery list algebra, crossing cardinalities, and resolution shifts -/

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Performing two lists of surgeries sequentially equals performing their concatenated list. -/
theorem surgeries_append {C : Type} (X : FoamCat P k C)
    (l m : List (X.E × X.E)) :
    (X.surgeries l).surgeries m = X.surgeries (m ++ l) := by
  obtain ⟨E, ⟨next, out⟩, n⟩ := X
  simp only [FoamCat.surgeries, List.map_append, List.prod_append, mul_assoc, List.length_append]
  congr 1
  push_cast
  ring

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Pairwise commuting surgeries in any permuted order produce the exact same object. -/
theorem surgeries_perm_comm {C : Type} (X : FoamCat P k C) {l m : List (X.E × X.E)}
    (hp : l.Perm m) (hc : (m.map fun p => swap p.1 p.2).Pairwise Commute) :
    X.surgeries l = X.surgeries m := by
  obtain ⟨E, ⟨next, out⟩, n⟩ := X
  simp only [FoamCat.surgeries]
  have hprod : (l.map fun p => swap p.1 p.2).prod = (m.map fun p => swap p.1 p.2).prod :=
    ((hp.map _).symm.prod_eq' hc).symm
  rw [hprod, hp.length_eq]

/-- Reindexing (closing) boundary ends commutes with iterated surgery. -/
theorem surgeries_reindex {C D : Type} (X : FoamCat P k C) (f : D ↪ C)
    (l : List (X.E × X.E)) :
    (FoamCat.reindex f).obj (X.surgeries l) = ((FoamCat.reindex f).obj X).surgeries l := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The length of `crossingList` equals the crossing count `D.crossings`. -/
theorem length_crossingList {C : Type} : (D : Diagram P k C) →
    D.crossingList.length = D.crossings
  | .flat _ => rfl
  | .positive _ _ _ _ => rfl
  | .negative _ _ _ _ => rfl
  | .tensor D E => by
    simp only [Diagram.crossingList, Diagram.crossings, List.length_append, List.length_map,
      length_crossingList D, length_crossingList E]
  | .reglue _ D => length_crossingList D
  | .close _ D => length_crossingList D

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The cardinality of the crossing index type equals `D.crossings`. -/
theorem card_crossing_eq_crossings {C : Type} : (D : Diagram P k C) →
    Fintype.card D.Crossing = D.crossings
  | .flat _ => rfl
  | .positive _ _ _ _ => rfl
  | .negative _ _ _ _ => rfl
  | .tensor D E => by
    change Fintype.card (D.Crossing ⊕ E.Crossing) = D.crossings + E.crossings
    rw [Fintype.card_sum, card_crossing_eq_crossings D, card_crossing_eq_crossings E]
  | .reglue _ D => card_crossing_eq_crossings D
  | .close _ D => card_crossing_eq_crossings D

/-- The number of resolutions in the cube of `D` is `2 ^ D.crossings`. -/
theorem card_resolutions_eq_two_pow {C : Type} (D : Diagram P k C) :
    Fintype.card D.complex.X.ι = 2 ^ D.crossings := by
  classical
  rw [Fintype.card_congr D.bits, Fintype.card_fun, Fintype.card_bool, card_crossing_eq_crossings]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every crossing of a diagram connects two distinct arcs of the first smoothing. -/
theorem crossing_pair_ne {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    (D.pair c).1 ≠ (D.pair c).2
  | .flat _, c => Empty.elim c
  | .positive _ _ _ h, _ => h
  | .negative _ _ _ h, _ => h
  | .tensor D E, c => match c with
    | .inl c => fun h => crossing_pair_ne D c (Sum.inl_injective h)
    | .inr c => fun h => crossing_pair_ne E c (Sum.inr_injective h)
  | .reglue _ D, c => crossing_pair_ne D c
  | .close _ D, c => crossing_pair_ne D c

/-- The number of surgery sites at a resolution equals the number of `true` crossing bits. -/
theorem sites_length_eq_card_true {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    (D.sites i).length = (Finset.univ.filter fun c : D.Crossing => D.bits i c = true).card := by
  classical
  rw [D.sites_eq, List.length_map]
  have hnodup : (D.crossingList.filter (D.bits i)).Nodup := D.nodup_crossingList.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext c
  simp [List.mem_toFinset, D.mem_crossingList c]

/-- The quantum shift of resolution `i` is the first-smoothing shift plus the number of sites. -/
theorem resolution_shift_eq {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    (D.complex.X.X i).shift = D.smoothing.shift + (D.sites i).length := by
  rw [D.resolution_eq i]
  rfl

/-- The homological degree of a resolution is the sum of base degrees plus the site count. -/
theorem deg_eq_sum_base_add_sites {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    D.complex.deg i = (∑ c : D.Crossing, D.base c) + (D.sites i).length := by
  classical
  rw [D.deg_eq_sum, sites_length_eq_card_true]
  simp only [Diagram.degrees, Finset.sum_add_distrib]
  congr 1
  have hbit (c : D.Crossing) : (D.bits i c).toInt = if D.bits i c = true then (1 : ℤ) else 0 := by
    cases D.bits i c <;> rfl
  simp_rw [hbit]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### 1.3 Structure of `Diagram.Raises` and single-crossing differential formulas -/

/-- Raising at a crossing increases that crossing's degree by `1` and preserves all others. -/
theorem degrees_of_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c : D.Crossing}
    (h : D.Raises i j c) :
    D.degrees j c = D.degrees i c + 1 ∧ ∀ x, x ≠ c → D.degrees j x = D.degrees i x := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp [Diagram.degrees, h.1, h.2.1]
  · simp [Diagram.degrees, h.2.2 x hx]

/-- Raising at any crossing increases the total homological degree by `1`. -/
theorem deg_of_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c : D.Crossing}
    (h : D.Raises i j c) : D.complex.deg j = D.complex.deg i + 1 := by
  classical
  obtain ⟨hc, hne⟩ := degrees_of_raises h
  rw [D.deg_eq_sum, D.deg_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase Finset.univ (D.degrees i) (Finset.mem_univ c)]
  have hsum : ∑ x ∈ Finset.univ.erase c, D.degrees j x =
      ∑ x ∈ Finset.univ.erase c, D.degrees i x :=
    Finset.sum_congr rfl fun x hx => hne x (Finset.ne_of_mem_erase hx)
  rw [hc, hsum]
  ring

/-- At most one crossing can witness `D.Raises i j c`. -/
theorem raises_unique_crossing {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι}
    {c₁ c₂ : D.Crossing} (h₁ : D.Raises i j c₁) (h₂ : D.Raises i j c₂) : c₁ = c₂ := by
  by_contra hne
  have := h₁.2.2 c₂ (Ne.symm hne)
  rw [h₂.1, h₂.2.1] at this
  exact Bool.false_ne_true this.symm

/-- Given `i` and `c`, the raised resolution `j` is unique. -/
theorem raises_unique_target {C : Type} {D : Diagram P k C} {i j₁ j₂ : D.complex.X.ι}
    {c : D.Crossing} (h₁ : D.Raises i j₁ c) (h₂ : D.Raises i j₂ c) : j₁ = j₂ := by
  refine D.bits.injective (funext fun x => ?_)
  by_cases hx : x = c
  · subst hx
    rw [h₁.2.1, h₂.2.1]
  · rw [h₁.2.2 x hx, h₂.2.2 x hx]

/-- Given `j` and `c`, the pre-raised resolution `i` is unique. -/
theorem raises_unique_source {C : Type} {D : Diagram P k C} {i₁ i₂ j : D.complex.X.ι}
    {c : D.Crossing} (h₁ : D.Raises i₁ j c) (h₂ : D.Raises i₂ j c) : i₁ = i₂ := by
  refine D.bits.injective (funext fun x => ?_)
  by_cases hx : x = c
  · subst hx
    rw [h₁.1, h₂.1]
  · rw [← h₁.2.2 x hx, h₂.2.2 x hx]

/-- `Raises` is irreflexive and asymmetric. -/
theorem raises_irrefl {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) (c : D.Crossing) :
    ¬ D.Raises i i c := fun h => Bool.false_ne_true (h.1.symm.trans h.2.1)

/-- `Raises` is asymmetric in the two resolutions. -/
theorem raises_asymm {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c₁ c₂ : D.Crossing}
    (h₁ : D.Raises i j c₁) (h₂ : D.Raises j i c₂) : False := by
  have hd₁ := deg_of_raises h₁
  have hd₂ := deg_of_raises h₂
  omega

/-- Whenever crossing `c` has first smoothing in `i`, there exists a unique raised resolution. -/
theorem exists_raise_of_bits_false {C : Type} (D : Diagram P k C) {i : D.complex.X.ι}
    {c : D.Crossing} (h : D.bits i c = false) : ∃! j, D.Raises i j c := by
  classical
  refine ⟨D.bits.symm (Function.update (D.bits i) c true), ?_, fun j hj => ?_⟩
  · refine ⟨h, ?_, fun x hx => ?_⟩
    · simp
    · simp [Function.update_of_ne hx]
  · exact raises_unique_target hj ⟨h, by simp, fun x hx => by simp [Function.update_of_ne hx]⟩

/-- Whenever crossing `c` has second smoothing in `j`, there exists a unique pre-raised vertex. -/
theorem exists_lower_of_bits_true {C : Type} (D : Diagram P k C) {j : D.complex.X.ι}
    {c : D.Crossing} (h : D.bits j c = true) : ∃! i, D.Raises i j c := by
  classical
  refine ⟨D.bits.symm (Function.update (D.bits j) c false), ?_, fun i hi => ?_⟩
  · refine ⟨by simp, h, fun x hx => ?_⟩
    simp [Function.update_of_ne hx]
  · exact raises_unique_source hi ⟨by simp, h, fun x hx => by simp [Function.update_of_ne hx]⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The saddle weight is symmetric in its two arcs. -/
theorem saddleWeight_symm {E : Type} (P : Pigments R) (a b : E) (σ : E → Bool) :
    saddleWeight P a b σ = saddleWeight P b a σ := by
  unfold saddleWeight
  by_cases h : σ a = σ b
  · rw [Web.chi_pos h, Web.chi_pos h.symm, h]
  · rw [Web.chi_neg h, Web.chi_neg (Ne.symm h), zero_mul, zero_mul]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The saddle weight vanishes when the two arcs have different colours. -/
theorem saddleWeight_eq_zero_of_ne {E : Type} (P : Pigments R) {a b : E} {σ : E → Bool}
    (h : σ a ≠ σ b) : saddleWeight P a b σ = 0 := by
  rw [saddleWeight, Web.chi_neg h, zero_mul]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- When the two arcs have the same colour, the saddle weight is the invertible pigment scalar. -/
theorem saddleWeight_of_eq {E : Type} (P : Pigments R) {a b : E} {σ : E → Bool}
    (h : σ a = σ b) : saddleWeight P a b σ = (P.r (σ a) : R) := by
  rw [saddleWeight, Web.chi_pos h, one_mul]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Equal-colour saddle weights are units in `R`. -/
theorem isUnit_saddleWeight_of_eq {E : Type} (P : Pigments R) {a b : E} {σ : E → Bool}
    (h : σ a = σ b) : IsUnit (saddleWeight P a b σ) := by
  rw [saddleWeight_of_eq P h]
  exact Units.isUnit _

/-- On a single-crossing cube edge `D.Raises i j c`, the differential weight collapses to the
single term at `c`. -/
theorem weight_of_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c : D.Crossing}
    (h : D.Raises i j c) (σ : D.smoothing.E → Bool) :
    D.weight i j σ =
      (((Koszul.edgeSign D.Before (D.degrees i) c : ℤˣ) : ℤ) : R) *
        saddleWeight P (D.pair c).1 (D.pair c).2 σ := by
  classical
  rw [D.weight_eq_sum, Finset.sum_eq_single c]
  · rw [Diagram.term, Web.chi_pos h, one_mul]
  · intro c' _ hne
    rw [Diagram.term, Web.chi_neg fun h' => hne (raises_unique_crossing h' h), zero_mul, zero_mul]
  · simp

/-- Off single-crossing cube edges, the differential weight vanishes identically. -/
theorem weight_eq_zero_of_not_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι}
    (h : ∀ c, ¬ D.Raises i j c) (σ : D.smoothing.E → Bool) : D.weight i j σ = 0 := by
  rw [D.weight_eq_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Diagram.term, Web.chi_neg (h c), zero_mul, zero_mul]

/-- The differential weight vanishes whenever `deg j ≠ deg i + 1`. -/
theorem weight_eq_zero_of_deg_ne {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι}
    (h : D.complex.deg j ≠ D.complex.deg i + 1) (σ : D.smoothing.E → Bool) :
    D.weight i j σ = 0 :=
  weight_eq_zero_of_not_raises (fun _ hr => h (deg_of_raises hr)) σ

/-- Explicit entry formula for `D.complex.d i j` along a single-crossing edge `D.Raises i j c`. -/
theorem d_entry_of_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c : D.Crossing}
    (h : D.Raises i j c) (σ : (D.complex.X.X i).E → Bool) (τ : (D.complex.X.X j).E → Bool)
    (hσ : (D.complex.X.X i).web.Adm σ) :
    (D.complex.d i j).val σ τ =
      Web.chi (σ ∘ (D.arcs i).symm = τ ∘ (D.arcs j).symm) *
        ((((Koszul.edgeSign D.Before (D.degrees i) c : ℤˣ) : ℤ) : R) *
          saddleWeight P (D.pair c).1 (D.pair c).2 (σ ∘ (D.arcs i).symm)) := by
  rw [D.d_entry i j σ τ hσ, weight_of_raises h]

/-- The foam block `D.complex.d i j` vanishes whenever `i` and `j` do not differ by a single
raised crossing. -/
theorem d_eq_zero_of_not_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι}
    (h : ∀ c, ¬ D.Raises i j c) : D.complex.d i j = 0 := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hσ : (D.complex.X.X i).web.Adm σ
  · rw [D.d_entry i j σ τ hσ, weight_eq_zero_of_not_raises h, mul_zero]
    rfl
  · by_contra hne
    exact hσ ((D.complex.d i j).property.supported σ τ hne).1

/-! ### 1.4 Bundled Package 1: `DiagramCubePackage` -/

/-- Bundled interface unifying `Diagram`, `DiagramCrossings`, `DiagramSmoothing`, and
`DiagramDifferential`: one-hole context functoriality and homotopy extension, surgery list laws,
cube resolution cardinalities and shifts, and single-crossing differential formulas. -/
structure DiagramCubePackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Context crossing additivity. -/
  crossings_plug : ∀ {C D : Type} (H : DiagramContext P k C D) (X : Diagram P k C),
    (H.plug X).crossings = contextExtCrossings H + X.crossings
  /-- Context functoriality on identities. -/
  contextMap_id : ∀ {C D : Type} (H : DiagramContext P k C D) (X : Diagram P k C),
    H.map (𝟙 X.complex) = 𝟙 (H.plug X).complex
  /-- Context functoriality on composites. -/
  contextMap_comp : ∀ {C D : Type} (H : DiagramContext P k C D) {X Y Z : Diagram P k C}
    (φ : X.complex ⟶ Y.complex) (ψ : Y.complex ⟶ Z.complex),
    H.map (φ ≫ ψ) = H.map φ ≫ H.map ψ
  /-- Homotopy equivalence extension into arbitrary exteriors. -/
  contextMapHEquiv : ∀ {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C},
    Cx.HEquiv X.complex Y.complex → Cx.HEquiv (H.plug X).complex (H.plug Y).complex
  /-- Resolution cardinality is `2 ^ crossings`. -/
  card_resolutions : ∀ {C : Type} (D : Diagram P k C),
    Fintype.card D.complex.X.ι = 2 ^ D.crossings
  /-- Surgery presentation of every resolution. -/
  resolution_eq : ∀ {C : Type} (D : Diagram P k C) (i : D.complex.X.ι),
    D.complex.X.X i = D.smoothing.surgeries (D.sites i)
  /-- Shift formula in terms of surgery site counts. -/
  resolution_shift : ∀ {C : Type} (D : Diagram P k C) (i : D.complex.X.ι),
    (D.complex.X.X i).shift = D.smoothing.shift + (D.sites i).length
  /-- Homological degree as base sum plus site count. -/
  deg_base_sites : ∀ {C : Type} (D : Diagram P k C) (i : D.complex.X.ι),
    D.complex.deg i = (∑ c : D.Crossing, D.base c) + (D.sites i).length
  /-- Single-crossing differential entry formula. -/
  d_entry_raises : ∀ {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι} {c : D.Crossing},
    D.Raises i j c → ∀ σ τ, (D.complex.X.X i).web.Adm σ →
      (D.complex.d i j).val σ τ =
        Web.chi (σ ∘ (D.arcs i).symm = τ ∘ (D.arcs j).symm) *
          ((((Koszul.edgeSign D.Before (D.degrees i) c : ℤˣ) : ℤ) : R) *
            saddleWeight P (D.pair c).1 (D.pair c).2 (σ ∘ (D.arcs i).symm))
  /-- Vanishing of differential blocks off single-crossing edges. -/
  d_zero_off_edge : ∀ {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι},
    (∀ c, ¬ D.Raises i j c) → D.complex.d i j = 0

/-- Constructive builder for `DiagramCubePackage`. -/
def DiagramCubePackage.build (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    DiagramCubePackage R P k where
  crossings_plug := TangleDiagramKoszulMirrorAssembly.crossings_plug
  contextMap_id := TangleDiagramKoszulMirrorAssembly.contextMap_id
  contextMap_comp := TangleDiagramKoszulMirrorAssembly.contextMap_comp
  contextMapHEquiv := TangleDiagramKoszulMirrorAssembly.contextMapHEquiv
  card_resolutions := TangleDiagramKoszulMirrorAssembly.card_resolutions_eq_two_pow
  resolution_eq := Diagram.resolution_eq
  resolution_shift := TangleDiagramKoszulMirrorAssembly.resolution_shift_eq
  deg_base_sites := TangleDiagramKoszulMirrorAssembly.deg_eq_sum_base_add_sites
  d_entry_raises := TangleDiagramKoszulMirrorAssembly.d_entry_of_raises
  d_zero_off_edge := TangleDiagramKoszulMirrorAssembly.d_eq_zero_of_not_raises

end DiagramCube

/-! ## Section 2: Diagram Tables, Canonical States & Canonical Paths -/

section TableCanonicalPaths

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-! ### 2.1 Numberings, indexings, and table algebra -/

/-- A `Numbering A n` induces an explicit bijection `A ≃ Fin n`. -/
def numberingToEquivFin {A : Type} {n : ℕ} (a : Numbering A n) : A ≃ Fin n :=
  Equiv.ofBijective (fun x => ⟨a.code x, a.lt x⟩)
    ⟨fun _ _ h => a.injective (congrArg Fin.val h),
     fun i => let ⟨x, hx⟩ := a.surjective i.val i.isLt; ⟨x, Fin.ext hx⟩⟩

/-- Any numbered finite type has cardinality equal to its numbering bound `n`. -/
theorem numbering_card_eq {A : Type} [Fintype A] {n : ℕ} (a : Numbering A n) :
    Fintype.card A = n := by
  rw [Fintype.card_congr (numberingToEquivFin a), Fintype.card_fin]

/-- The identity list `List.range n` is an indexing of `n` onto `n`. -/
theorem isIndexing_range (n : ℕ) : IsIndexing n n (List.range n) := by
  have hget {i : ℕ} (hi : i < n) : (List.range n).getD i 0 = i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
  have hidx {i : ℕ} (hi : i < n) : (List.range n).idxOf i = i := by
    have hnd : (List.range n).Nodup := List.nodup_range
    have := hnd.idxOf_getElem i (by simpa using hi)
    simpa [List.getElem_range] using this
  exact ⟨fun i hi => ⟨by rwa [hget hi], by rw [hget hi, hidx hi]⟩,
    fun j hj => ⟨by rwa [hidx hj], by rw [hidx hj, hget hj]⟩⟩

/-- An indexing `IsIndexing n m p` forces `n = m`. -/
theorem isIndexing_eq_card {n m : ℕ} {p : List ℕ} (h : IsIndexing n m p) : n = m := by
  have e : Fin n ≃ Fin m := (Numbering.fin n).equiv (Numbering.fin m) h
  simpa [Fintype.card_fin] using Fintype.card_congr e

/-- Every arc-successor entry of a diagram table is strictly below `d.next.length`. -/
theorem table_next_lt {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {i : ℕ} (hi : i < d.next.length) : d.next.getD i 0 < d.next.length := by
  obtain ⟨x, hx⟩ := T.arc.surjective i hi
  rw [← hx, ← T.next_eq]
  exact T.arc.lt _

/-- Every outgoing-port entry of a diagram table is strictly below `d.next.length`. -/
theorem table_out_lt {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {j : ℕ} (hj : j < d.out.length) : d.out.getD j 0 < d.next.length := by
  obtain ⟨c, hc⟩ := T.port.surjective j hj
  rw [← hc, ← T.out_eq]
  exact T.arc.lt _

/-- Every first-crossing-arc entry of a diagram table is strictly below `d.next.length`. -/
theorem table_fst_lt {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {c : ℕ} (hc : c < d.fst.length) : d.fst.getD c 0 < d.next.length := by
  obtain ⟨x, hx⟩ := T.crossing.surjective c hc
  rw [← hx, ← T.fst_eq]
  exact T.arc.lt _

/-- Every second-crossing-arc entry of a diagram table is strictly below `d.next.length`. -/
theorem table_snd_lt {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {c : ℕ} (hc : c < d.fst.length) : d.snd.getD c 0 < d.next.length := by
  obtain ⟨x, hx⟩ := T.crossing.surjective c hc
  rw [← hx, ← T.snd_eq]
  exact T.arc.lt _

/-- Any table realized by a diagram reflexively reorders to itself via empty subdivisions and
identity range indexings. -/
theorem table_reorders_refl {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d) :
    d.Reorders d [] [] (List.range d.next.length) (List.range d.fst.length) := by
  have hgetN {i : ℕ} (hi : i < d.next.length) :
      (List.range d.next.length).getD i 0 = i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
  have hgetC {c : ℕ} (hc : c < d.fst.length) :
      (List.range d.fst.length).getD c 0 = c := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_range]
  unfold TableData.Reorders
  dsimp only
  refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), ?_, isIndexing_range d.fst.length,
    ?_, ?_, rfl, ?_, ?_⟩
  · simpa [TableData.fine, TableData.Fine.insertAll] using isIndexing_range d.next.length
  · intro i hi
    simp only [TableData.fine, TableData.Fine.insertAll, List.foldl_nil] at hi ⊢
    rw [hgetN hi, hgetN (table_next_lt T hi)]
  · simp only [TableData.fine, TableData.Fine.insertAll, List.foldl_nil]
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [List.getElem_map]
    have hlt : d.out[j] < d.next.length := by
      have := table_out_lt T hj₁
      rwa [List.getD_eq_getElem _ _ hj₁] at this
    exact (hgetN hlt).symm
  · intro c hc
    simp only [TableData.fine, TableData.Fine.insertAll, List.foldl_nil,
      hgetC hc, hgetN (table_fst_lt T hc), hgetN (table_snd_lt T hc)]
  · intro c hc
    rw [hgetC hc]

/-- A diagram table computes the exact number of crossings of `D`. -/
theorem table_crossings_eq {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d) :
    D.crossings = d.fst.length := by
  rw [← card_crossing_eq_crossings, numbering_card_eq T.crossing]

/-- A diagram table computes the exact number of arcs in the first smoothing of `D`. -/
theorem table_card_arcs_eq {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d) :
    Fintype.card D.smoothing.E = d.next.length :=
  numbering_card_eq T.arc

/-- A diagram table computes the exact number of boundary ports of `D`. -/
theorem table_card_ports_eq {C : Type} [Fintype C] {D : Diagram P k C} {d : TableData}
    (T : D.Table d) : Fintype.card C = d.out.length :=
  numbering_card_eq T.port

/-- Table for binary planar composition `Diagram.compose θ f D E`, assembled from tables for `D`
and `E` together with the port permutation list `p` and retained-port list `q`. -/
def tableCompose {C C₁ C₂ : Type} {D : Diagram P k C₁} {E : Diagram P k C₂} {d e : TableData}
    (T : D.Table d) (U : E.Table e) (θ : Perm (C₁ ⊕ C₂)) (p : List ℕ)
    (hp : ∀ c, (T.tensor U).port.code (θ c) = p.getD ((T.tensor U).port.code c) 0)
    (f : C ↪ C₁ ⊕ C₂) (q : List ℕ) (a : Numbering C q.length)
    (hq : ∀ c, (T.tensor U).port.code (f c) = q.getD (a.code c) 0) :
    (Diagram.compose θ f D E).Table (((d.tensor e).reglue p).close q) :=
  ((T.tensor U).reglue θ p hp).close f q a hq

/-! ### 2.2 Table colourings, resolutions, oriented vanishing, and canonical states -/

/-- Two numeric arc colourings define the same Boolean colouring iff they agree modulo
`2 ^ d.next.length`. -/
theorem table_colour_eq_iff {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    (M M' : ℕ) : T.colour M = T.colour M' ↔ M % 2 ^ d.next.length = M' % 2 ^ d.next.length := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < d.next.length
    · obtain ⟨x, hx⟩ := T.arc.surjective i hi
      have hx' := congrFun h x
      simp only [Diagram.Table.colour, hx] at hx'
      simp [hi, hx']
    · simp [hi]
  · intro h
    rw [← T.colour_mod M, ← T.colour_mod M', h]

section RingOps

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Two numeric resolutions define the same cube vertex iff they agree modulo `2 ^ d.fst.length`. -/
theorem table_resolution_eq_iff {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    (A A' : ℕ) :
    T.resolution A = T.resolution A' ↔ A % 2 ^ d.fst.length = A' % 2 ^ d.fst.length := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < d.fst.length
    · obtain ⟨c, hc⟩ := T.crossing.surjective i hi
      have hc' := congrFun (congrArg D.bits h) c
      simp only [Diagram.Table.resolution, Equiv.apply_symm_apply, hc] at hc'
      simp [hi, hc']
    · simp [hi]
  · intro h
    rw [← T.resolution_mod A, ← T.resolution_mod A', h]

/-- An oriented table resolution has homological degree `0`. -/
theorem table_deg_resolution_eq_zero {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {A : ℕ} (hA : d.Oriented A) : D.complex.deg (T.resolution A) = 0 := by
  rw [D.deg_eq_sum]
  exact Finset.sum_eq_zero fun c _ => T.degrees_resolution hA c

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Any colouring of a flat diagram is canonical (there are no crossings). -/
theorem canonical_flat {C : Type} (X : FoamCat P k C) (σ : X.E → Bool) :
    (Diagram.flat X).Canonical σ := fun c => Empty.elim c

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- A colouring of a tensor diagram is canonical iff both factor restrictions are canonical. -/
theorem canonical_tensor_iff {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (σ : (D.tensor E).smoothing.E → Bool) :
    (D.tensor E).Canonical σ ↔ D.Canonical (σ ∘ Sum.inl) ∧ E.Canonical (σ ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨fun c => h (.inl c), fun c => h (.inr c)⟩
  · rintro ⟨hD, hE⟩ (c | c)
    · exact hD c
    · exact hE c

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Regluing boundary ends does not change canonicality of arc colourings. -/
theorem canonical_reglue_iff {C : Type} (θ : Perm C) (D : Diagram P k C)
    (σ : D.smoothing.E → Bool) : (Diagram.reglue θ D).Canonical σ ↔ D.Canonical σ :=
  Iff.rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Closing boundary ends does not change canonicality of arc colourings. -/
theorem canonical_close_iff {C C' : Type} (f : C' ↪ C) (D : Diagram P k C)
    (σ : D.smoothing.E → Bool) : (Diagram.close f D).Canonical σ ↔ D.Canonical σ :=
  Iff.rfl

/-- Admissibility on a tensor diagram splits into admissibility on its two factors. -/
theorem isState_tensor_iff {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i : (D.tensor E).complex.X.ι) (σ : (D.tensor E).smoothing.E → Bool) :
    (D.tensor E).IsState i σ ↔ D.IsState i.1 (σ ∘ Sum.inl) ∧ E.IsState i.2 (σ ∘ Sum.inr) :=
  Web.tensor_adm

/-- Admissibility is invariant under regluing boundary ends. -/
theorem isState_reglue_iff {C : Type} (θ : Perm C) (D : Diagram P k C)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) :
    (Diagram.reglue θ D).IsState i σ ↔ D.IsState i σ :=
  Web.reglue_adm θ

/-- Admissibility on a closed diagram implies admissibility on the underlying diagram. -/
theorem isState_close_imp {C C' : Type} (f : C' ↪ C) (D : Diagram P k C)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) (h : (Diagram.close f D).IsState i σ) :
    D.IsState i σ :=
  ((Web.reindex_adm f).mp h).1

/-- Entries of a matrix vanish whenever the source colouring is not an admissible state. -/
theorem entry_eq_zero_of_not_isState_left {C : Type} {D E : Diagram P k C}
    (f : D.complex.X ⟶ E.complex.X) {i : D.complex.X.ι} {σ : D.smoothing.E → Bool}
    (h : ¬ D.IsState i σ) (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) :
    entry f i σ j τ = 0 := by
  by_contra hne
  exact h (isState_left hne)

/-- Entries of a matrix vanish whenever the target colouring is not an admissible state. -/
theorem entry_eq_zero_of_not_isState_right {C : Type} {D E : Diagram P k C}
    (f : D.complex.X ⟶ E.complex.X) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    {j : E.complex.X.ι} {τ : E.smoothing.E → Bool} (h : ¬ E.IsState j τ) :
    entry f i σ j τ = 0 := by
  by_contra hne
  exact h (isState_right hne)

/-- On canonical states, every individual crossing term of the cube differential vanishes. -/
theorem canonical_term_eq_zero {C : Type} {D : Diagram P k C} {σ : D.smoothing.E → Bool}
    (h : D.Canonical σ) (i j : D.complex.X.ι) (c : D.Crossing) : D.term i j σ c = 0 := by
  rw [Diagram.term, saddleWeight_eq_zero_of_ne P (h c), mul_zero]

open scoped Classical in
/-- For a homotopy equivalence `e : Cx.HEquiv D.complex E.complex`, the canonical-state product of
`e.hom` and `e.inv` is the Kronecker delta on admissible canonical states. -/
theorem entry_hequiv_hom_inv_canonical {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) {i l : D.complex.X.ι}
    {σ υ : D.smoothing.E → Bool} (hσ : D.Canonical σ) (hυ : D.Canonical υ)
    (hs : D.IsState i σ) :
    ∑ τ with E.Canonical τ, ∑ j, entry e.hom.f i σ j τ * entry e.inv.f j τ l υ =
      Web.chi (l = i ∧ υ = σ) := by
  rw [← entry_comp_canonical e.hom e.inv hσ hυ i l,
    entry_eq_of_homotopic e.hom_inv hσ hυ i l]
  exact Carries.entry_id hs l υ

open scoped Classical in
/-- Symmetric version of `entry_hequiv_hom_inv_canonical` for `e.inv ≫ e.hom`. -/
theorem entry_hequiv_inv_hom_canonical {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) {i l : E.complex.X.ι}
    {σ υ : E.smoothing.E → Bool} (hσ : E.Canonical σ) (hυ : E.Canonical υ)
    (hs : E.IsState i σ) :
    ∑ τ with D.Canonical τ, ∑ j, entry e.inv.f i σ j τ * entry e.hom.f j τ l υ =
      Web.chi (l = i ∧ υ = σ) :=
  entry_hequiv_hom_inv_canonical e.symm hσ hυ hs

/-! ### 2.3 Canonical paths (`Carries`): uniqueness, invertibility, and context extension -/

/-- The identity chain map carries every admissible state to itself with coefficient `1`. -/
theorem carries_id {C : Type} {D : Diagram P k C} {i : D.complex.X.ι}
    {σ : D.smoothing.E → Bool} (hs : D.IsState i σ) :
    Carries (𝟙 D.complex) i σ i σ 1 := by
  intro j' τ' _
  rw [mul_one]
  exact Carries.entry_id hs j' τ'

/-- The coefficient of a canonical path is unique whenever the target colouring is canonical. -/
theorem carries_unique_coeff {C : Type} {D E : Diagram P k C} {φ : D.complex ⟶ E.complex}
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} {j : E.complex.X.ι}
    {τ : E.smoothing.E → Bool} {a b : R} (hτ : E.Canonical τ)
    (ha : Carries φ i σ j τ a) (hb : Carries φ i σ j τ b) : a = b :=
  (ha.entry_eq hτ).symm.trans (hb.entry_eq hτ)

/-- A nonzero canonical path has a uniquely determined target resolution, colouring, and scalar. -/
theorem carries_unique_target {C : Type} {D E : Diagram P k C} {φ : D.complex ⟶ E.complex}
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} {j₁ j₂ : E.complex.X.ι}
    {τ₁ τ₂ : E.smoothing.E → Bool} {a b : R} (ha0 : a ≠ 0)
    (hτ₁ : E.Canonical τ₁)
    (h₁ : Carries φ i σ j₁ τ₁ a) (h₂ : Carries φ i σ j₂ τ₂ b) :
    j₁ = j₂ ∧ τ₁ = τ₂ ∧ a = b := by
  have heq : a = Web.chi (j₁ = j₂ ∧ τ₁ = τ₂) * b :=
    (h₁.entry_eq hτ₁).symm.trans (h₂ j₁ τ₁ hτ₁)
  by_cases hjt : j₁ = j₂ ∧ τ₁ = τ₂
  · rw [Web.chi_pos hjt, one_mul] at heq
    exact ⟨hjt.1, hjt.2, heq⟩
  · rw [Web.chi_neg hjt, zero_mul] at heq
    exact (ha0 heq).elim

/-- Placing a chain map on the right of a diagram preserves canonical paths with the same scalar. -/
theorem carries_tensor_right {C C' : Type} {D E : Diagram P k C} {φ : D.complex ⟶ E.complex}
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} {j : E.complex.X.ι}
    {τ : E.smoothing.E → Bool} {a : R} (h : Carries φ i σ j τ a) (G : Diagram P k C')
    {o : G.complex.X.ι} {ρ : G.smoothing.E → Bool} (ho : G.IsState o ρ) :
    Carries (D := G.tensor D) (E := G.tensor E) (FoamCat.tensor.tensorMap (𝟙 G.complex) φ)
      (o, i) (Sum.elim ρ σ) (o, j) (Sum.elim ρ τ) a := by
  rintro ⟨o', j'⟩ τ' hτ'
  have hE : E.Canonical (τ' ∘ Sum.inr) := fun c => hτ' (.inr c)
  change entry (𝟙 G.complex.X) o ρ o' (τ' ∘ Sum.inl) *
    entry φ.f i σ j' (τ' ∘ Sum.inr) = _
  rw [Carries.entry_id ho, h j' _ hE, ← mul_assoc, Web.chi_mul_chi]
  refine congrArg (· * a) (Web.chi_congr ⟨?_, ?_⟩)
  · rintro ⟨⟨rfl, h₁⟩, rfl, h₂⟩
    exact ⟨rfl, (Sum.elim_comp_inl_inr τ').symm.trans (congrArg₂ Sum.elim h₁ h₂)⟩
  · rintro ⟨h₁, rfl⟩
    exact ⟨⟨congrArg Prod.fst h₁, rfl⟩, congrArg Prod.snd h₁, rfl⟩

/-- If a homotopy equivalence `e` carries an admissible canonical state `(i, σ)` to `(j, τ)` with
coefficient `a` and its inverse carries `(j, τ)` back to `(i, σ)` with coefficient `b`, then
`a * b = 1` (hence `a` and `b` are units in `R`). -/
theorem carries_hequiv_mul_eq_one {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) {i : D.complex.X.ι} {σ : D.smoothing.E → Bool}
    {j : E.complex.X.ι} {τ : E.smoothing.E → Bool} {a b : R}
    (hσ : D.Canonical σ) (hτ : E.Canonical τ) (hs : D.IsState i σ)
    (hf : Carries e.hom i σ j τ a) (hb : Carries e.inv j τ i σ b) :
    a * b = 1 ∧ IsUnit a ∧ IsUnit b := by
  have hcomp : Carries (e.hom ≫ e.inv) i σ i σ (a * b) := hf.comp hσ hτ hb
  have hid : Carries (𝟙 D.complex) i σ i σ (a * b) :=
    hcomp.of_homotopic e.hom_inv hσ
  have hab : a * b = 1 := carries_unique_coeff hσ hid (carries_id hs)
  exact ⟨hab, IsUnit.of_mul_eq_one b hab, IsUnit.of_mul_eq_one a (mul_comm a b ▸ hab)⟩

/-- Choice of resolution and admissible colouring on every exterior factor of a one-hole
`DiagramContext`. -/
inductive ContextExteriorState {C : Type} : {D : Type} → DiagramContext P k C D → Type _
  | hole : ContextExteriorState .hole
  | left {D E : Type} {H : DiagramContext P k C D} {G : Diagram P k E}
      (s : ContextExteriorState H) (o : G.complex.X.ι) (ρ : G.smoothing.E → Bool)
      (ho : G.IsState o ρ) : ContextExteriorState (.left H G)
  | right {D E : Type} {G : Diagram P k D} {H : DiagramContext P k C E}
      (o : G.complex.X.ι) (ρ : G.smoothing.E → Bool) (ho : G.IsState o ρ)
      (s : ContextExteriorState H) : ContextExteriorState (.right G H)
  | reglue {D : Type} {θ : Perm D} {H : DiagramContext P k C D}
      (s : ContextExteriorState H) : ContextExteriorState (.reglue θ H)
  | close {D E : Type} {f : E ↪ D} {H : DiagramContext P k C D}
      (s : ContextExteriorState H) : ContextExteriorState (.close f H)

/-- Plug an interior resolution `i` into an exterior resolution assignment. -/
def ContextExteriorState.plugIndex {C D : Type} {H : DiagramContext P k C D}
    (s : ContextExteriorState H) {X : Diagram P k C} (i : X.complex.X.ι) :
    (H.plug X).complex.X.ι :=
  match s with
  | .hole => i
  | .left s o _ _ => (s.plugIndex i, o)
  | .right o _ _ s => (o, s.plugIndex i)
  | .reglue s => s.plugIndex i
  | .close s => s.plugIndex i

/-- Plug an interior colouring `σ` into an exterior colouring assignment. -/
def ContextExteriorState.plugColour {C D : Type} {H : DiagramContext P k C D}
    (s : ContextExteriorState H) {X : Diagram P k C} (σ : X.smoothing.E → Bool) :
    (H.plug X).smoothing.E → Bool :=
  match s with
  | .hole => σ
  | .left s _ ρ _ => Sum.elim (s.plugColour σ) ρ
  | .right _ ρ _ s => Sum.elim ρ (s.plugColour σ)
  | .reglue s => s.plugColour σ
  | .close s => s.plugColour σ

/-- Compatibility predicate ensuring that every `close` step along the context preserves
admissibility of the plugged source state. -/
def ContextExteriorState.Compatible {C D : Type} {H : DiagramContext P k C D}
    (s : ContextExteriorState H) {X : Diagram P k C} (i : X.complex.X.ι)
    (σ : X.smoothing.E → Bool) : Prop :=
  match s with
  | .hole => True
  | .left s _ _ _ => s.Compatible i σ
  | .right _ _ _ s => s.Compatible i σ
  | .reglue s => s.Compatible i σ
  | .close (H := H) (f := f) s =>
      s.Compatible i σ ∧ (Diagram.close f (H.plug X)).IsState (s.plugIndex i) (s.plugColour σ)

/-- Canonical paths extend through arbitrary one-hole diagram contexts with unchanged scalar. -/
theorem carries_context {C D : Type} {H : DiagramContext P k C D}
    (s : ContextExteriorState H) {X Y : Diagram P k C} {φ : X.complex ⟶ Y.complex}
    {i : X.complex.X.ι} {σ : X.smoothing.E → Bool} {j : Y.complex.X.ι}
    {τ : Y.smoothing.E → Bool} {a : R}
    (h : Carries φ i σ j τ a) (hc : s.Compatible i σ) :
    Carries (H.map φ) (s.plugIndex i) (s.plugColour σ) (s.plugIndex j) (s.plugColour τ) a := by
  induction s with
  | hole => exact h
  | left s o ρ ho ih =>
    exact (ih hc).tensor _ ho
  | right o ρ ho s ih =>
    exact carries_tensor_right (ih hc) _ ho
  | reglue s ih =>
    exact (ih hc).reglue _
  | close s ih =>
    exact (ih hc.1).close _ hc.2

/-- Composing a decidable table reordering with a table-determined subsequent chain map carries
the oriented canonical state with the exact entry of the subsequent map. -/
theorem table_reordering_determines_carries {C : Type} {D E F : Diagram P k C}
    {d e f : TableData} (T : D.Table d) (U : E.Table e) (V : F.Table f)
    (hportDE : ∀ c, T.port.code c = U.port.code c)
    (hportEF : ∀ c, U.port.code c = V.port.code c)
    {l r p q : List ℕ} (hreord : d.Reorders e l r p q)
    {A M B N G K : ℕ} (hA : d.Oriented A) (hB : e.Oriented B)
    (hM : d.Agree e l r p M N) (hs : d.State A M) (hcanM : d.Canonical M)
    (hcanN : e.Canonical N) (hdet : e.Determines f B N G K)
    (ψ : E.complex ⟶ F.complex) :
    Carries ((T.reordering U hportDE hreord).iso.hom ≫ ψ)
      (T.resolution A) (T.colour M) (V.resolution G) (V.colour K)
      (entry ψ.f (U.resolution B) (U.colour N) (V.resolution G) (V.colour K)) := by
  have h1 := T.carries_reordering U hportDE hreord hA hB hM ((T.isState_iff A M).mpr hs)
  have h2 := U.carries V hportEF hdet ψ
  have hcomp := h1.comp ((T.canonical_iff M).mpr hcanM) ((U.canonical_iff N).mpr hcanN) h2
  rwa [one_mul] at hcomp

/-! ### 2.4 Bundled Package 2: `TableCanonicalPathsPackage` -/

open scoped Classical in
/-- Bundled interface unifying `DiagramTable`, `TableStates`, `CanonicalStates`, and
`CanonicalPaths`: numbering bijections and cardinalities, reflexive table reorderings, table
state/resolution bijections, canonical differential vanishing, intermediate non-canonical
cancellation, homotopy invariance, `Carries` uniqueness/invertibility, and context extension. -/
structure TableCanonicalPathsPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Explicit finite bijection induced by any numbering. -/
  numberingEquiv : ∀ {A : Type} {n : ℕ}, Numbering A n → (A ≃ Fin n)
  /-- Cardinality of any numbered finite type. -/
  numbering_card : ∀ {A : Type} [Fintype A] {n : ℕ}, Numbering A n → Fintype.card A = n
  /-- Reflexive table reordering for every realized diagram table. -/
  table_reorders_refl : ∀ {C : Type} {D : Diagram P k C} {d : TableData}, D.Table d →
    d.Reorders d [] [] (List.range d.next.length) (List.range d.fst.length)
  /-- Reordering constructed from decidable table conditions. -/
  tableReordering : ∀ {C : Type} {D E : Diagram P k C} {d e : TableData}
    (T : D.Table d) (U : E.Table e), (∀ c, T.port.code c = U.port.code c) →
    ∀ {l r p q : List ℕ}, d.Reorders e l r p q → D.Reordering E
  /-- Crossing count computed from a diagram table. -/
  table_crossings : ∀ {C : Type} {D : Diagram P k C} {d : TableData}, D.Table d →
    D.crossings = d.fst.length
  /-- Oriented table resolutions lie in homological degree `0`. -/
  table_oriented_deg : ∀ {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    {A : ℕ}, d.Oriented A → D.complex.deg (T.resolution A) = 0
  /-- Table state/canonicality equivalences. -/
  table_state_canonical : ∀ {C : Type} {D : Diagram P k C} {d : TableData} (T : D.Table d)
    (A M : ℕ), (D.IsState (T.resolution A) (T.colour M) ↔ d.State A M) ∧
      (D.Canonical (T.colour M) ↔ d.Canonical M)
  /-- Differential vanishes on canonical states (both left and right). -/
  canonical_d_zero : ∀ {C : Type} {D : Diagram P k C} {σ : D.smoothing.E → Bool},
    D.Canonical σ → ∀ i j τ, entry D.complex.d i σ j τ = 0 ∧ entry D.complex.d i τ j σ = 0
  /-- Non-canonical intermediate states cancel between canonical endpoints. -/
  canonical_comp : ∀ {C : Type} {D E F : Diagram P k C}
    (φ : D.complex ⟶ E.complex) (ψ : E.complex ⟶ F.complex)
    {σ : D.smoothing.E → Bool} {υ : F.smoothing.E → Bool},
    D.Canonical σ → F.Canonical υ → ∀ i l,
      entry (φ ≫ ψ).f i σ l υ =
        ∑ τ with E.Canonical τ, ∑ j, entry φ.f i σ j τ * entry ψ.f j τ l υ
  /-- Homotopic maps have identical canonical-state entries. -/
  homotopic_entries : ∀ {C : Type} {D E : Diagram P k C} {φ ψ : D.complex ⟶ E.complex},
    Cx.Homotopic φ ψ → ∀ {σ τ}, D.Canonical σ → E.Canonical τ →
      ∀ i j, entry φ.f i σ j τ = entry ψ.f i σ j τ
  /-- Invertibility of canonical-path coefficients along homotopy equivalences. -/
  carries_hequiv_unit : ∀ {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    {i σ j τ} {a b : R}, D.Canonical σ → E.Canonical τ → D.IsState i σ →
    Carries e.hom i σ j τ a → Carries e.inv j τ i σ b → a * b = 1 ∧ IsUnit a ∧ IsUnit b
  /-- Context extension of canonical paths. -/
  carries_context : ∀ {C D : Type} {H : DiagramContext P k C D}
    (s : ContextExteriorState H) {X Y : Diagram P k C} {φ : X.complex ⟶ Y.complex}
    {i σ j τ} {a : R}, Carries φ i σ j τ a → s.Compatible i σ →
    Carries (H.map φ) (s.plugIndex i) (s.plugColour σ) (s.plugIndex j) (s.plugColour τ) a

/-- Constructive builder for `TableCanonicalPathsPackage`. -/
def TableCanonicalPathsPackage.build (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    TableCanonicalPathsPackage R P k where
  numberingEquiv := TangleDiagramKoszulMirrorAssembly.numberingToEquivFin
  numbering_card := TangleDiagramKoszulMirrorAssembly.numbering_card_eq
  table_reorders_refl := TangleDiagramKoszulMirrorAssembly.table_reorders_refl
  tableReordering := fun {_ _ _ _ _} T U hport {_ _ _ _} h => T.reordering U hport h
  table_crossings := TangleDiagramKoszulMirrorAssembly.table_crossings_eq
  table_oriented_deg := TangleDiagramKoszulMirrorAssembly.table_deg_resolution_eq_zero
  table_state_canonical := fun T A M => ⟨T.isState_iff A M, T.canonical_iff M⟩
  canonical_d_zero := fun hσ i j τ => ⟨hσ.d_left i j τ, hσ.d_right i j τ⟩
  canonical_comp := entry_comp_canonical
  homotopic_entries := entry_eq_of_homotopic
  carries_hequiv_unit := TangleDiagramKoszulMirrorAssembly.carries_hequiv_mul_eq_one
  carries_context := TangleDiagramKoszulMirrorAssembly.carries_context

end RingOps

end TableCanonicalPaths

/-! ## Section 3: Crossing Reordering, Koszul Cube Signs & Reorder Isomorphisms -/

section KoszulReorderSection

/-! ### 3.1 Algebraic laws and three-order cocycle identity for Koszul signs -/

section KoszulAlgebra

variable {S : Type*} [Fintype S]

/-- `Koszul.edgeSign` is self-inverse in `ℤˣ`. -/
theorem edgeSign_mul_self (r : S → S → Prop) (d : S → ℤ) (c : S) :
    Koszul.edgeSign r d c * Koszul.edgeSign r d c = 1 :=
  Int.units_mul_self _

/-- `Koszul.edgeSign` is invariant under negating all degrees. -/
theorem edgeSign_neg (r : S → S → Prop) (d : S → ℤ) (c : S) :
    Koszul.edgeSign r (fun x => -d x) c = Koszul.edgeSign r d c := by
  classical
  unfold Koszul.edgeSign
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : r x c
  · simp [h, Int.negOnePow_neg]
  · simp [h]

/-- `Koszul.edgeSign` is multiplicative in the degree vector. -/
theorem edgeSign_add (r : S → S → Prop) (d₁ d₂ : S → ℤ) (c : S) :
    Koszul.edgeSign r (fun x => d₁ x + d₂ x) c =
      Koszul.edgeSign r d₁ c * Koszul.edgeSign r d₂ c := by
  classical
  unfold Koszul.edgeSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : r x c
  · simp [h, Int.negOnePow_add]
  · simp [h]

/-- `Koszul.edgeSign` is `1` when all degrees are even. -/
theorem edgeSign_eq_one_of_even (r : S → S → Prop) {d : S → ℤ} (h : ∀ x, Even (d x)) (c : S) :
    Koszul.edgeSign r d c = 1 := by
  classical
  unfold Koszul.edgeSign
  refine Finset.prod_eq_one fun x _ => ?_
  by_cases hr : r x c
  · simp [hr, Int.negOnePow_even _ (h x)]
  · simp [hr]

/-- `Koszul.edgeSign` is `1` when all degrees are zero. -/
theorem edgeSign_eq_one_of_zero (r : S → S → Prop) {d : S → ℤ} (h : ∀ x, d x = 0) (c : S) :
    Koszul.edgeSign r d c = 1 :=
  edgeSign_eq_one_of_even r (fun x => by rw [h x]; exact ⟨0, rfl⟩) c

omit [Fintype S] in
/-- For a strict total order, `crossSign r x x = 1`. -/
theorem crossSign_self (r : S → S → Prop) [IsStrictTotalOrder S r] (x : S) :
    Koszul.crossSign r x x = 1 := by
  simp [Koszul.crossSign, irrefl_of r x]

omit [Fintype S] in
/-- `crossSign` is self-inverse in `ℤˣ`. -/
theorem crossSign_mul_self (r : S → S → Prop) (x y : S) :
    Koszul.crossSign r x y * Koszul.crossSign r x y = 1 :=
  Int.units_mul_self _

/-- `Koszul.reorderSign` is self-inverse in `ℤˣ`. -/
theorem reorderSign_mul_self (r t : S → S → Prop) (d : S → ℤ) :
    Koszul.reorderSign r t d * Koszul.reorderSign r t d = 1 :=
  Int.units_mul_self _

/-- Reordering an order to itself always gives Koszul sign `1`. -/
theorem reorderSign_refl (r : S → S → Prop) [IsStrictTotalOrder S r] (d : S → ℤ) :
    Koszul.reorderSign r r d = 1 := by
  classical
  unfold Koszul.reorderSign
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  have h : ¬ (r x y ∧ r y x) := fun ⟨h₁, h₂⟩ => asymm_of r h₁ h₂
  simp [h]

/-- `Koszul.reorderSign` is symmetric in its two orders. -/
theorem reorderSign_symm (r t : S → S → Prop) (d : S → ℤ) :
    Koszul.reorderSign r t d = Koszul.reorderSign t r d := by
  classical
  unfold Koszul.reorderSign
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  by_cases h : r y x ∧ t x y
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, mul_comm]
  · have h' : ¬ (t x y ∧ r y x) := fun ⟨h₁, h₂⟩ => h ⟨h₂, h₁⟩
    rw [ite_eq_right h, ite_eq_right h']

/-- Negating all degrees preserves `Koszul.reorderSign` (since `(-a) * (-b) = a * b`). -/
theorem reorderSign_neg (r t : S → S → Prop) (d : S → ℤ) :
    Koszul.reorderSign r t (fun x => -d x) = Koszul.reorderSign r t d := by
  classical
  unfold Koszul.reorderSign
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
  simp

/-- `Koszul.reorderSign` is `1` whenever every degree is even. -/
theorem reorderSign_eq_one_of_even (r t : S → S → Prop) {d : S → ℤ} (h : ∀ x, Even (d x)) :
    Koszul.reorderSign r t d = 1 := by
  classical
  unfold Koszul.reorderSign
  refine Finset.prod_eq_one fun x _ => Finset.prod_eq_one fun y _ => ?_
  by_cases hrt : r x y ∧ t y x
  · rw [ite_eq_left hrt, Int.negOnePow_even _ ((h x).mul_right (d y))]
  · rw [ite_eq_right hrt]

/-- Three-order cocycle identity for Koszul reordering signs: for any three strict total orders
`r, s, t` on `S`, `reorderSign r s d * reorderSign s t d = reorderSign r t d`. -/
theorem reorderSign_cocycle (r s t : S → S → Prop)
    [IsStrictTotalOrder S r] [IsStrictTotalOrder S s] [IsStrictTotalOrder S t] (d : S → ℤ) :
    Koszul.reorderSign r s d * Koszul.reorderSign s t d = Koszul.reorderSign r t d := by
  classical
  -- Rewrite each double product as a product over unordered pairs via ordered `r`-pairs.
  have toR (u v : S → S → Prop) [IsStrictTotalOrder S u] [IsStrictTotalOrder S v] :
      Koszul.reorderSign u v d =
        ∏ x : S, ∏ y : S,
          if r x y ∧ ((u x y ∧ v y x) ∨ (u y x ∧ v x y)) then (d x * d y).negOnePow else 1 := by
    unfold Koszul.reorderSign
    have hsplit (x y : S) :
        (if u x y ∧ v y x then (d x * d y).negOnePow else 1) =
          (if r x y ∧ u x y ∧ v y x then (d x * d y).negOnePow else 1) *
            (if r y x ∧ u x y ∧ v y x then (d x * d y).negOnePow else 1) := by
      rcases trichotomous_of r x y with hxy | rfl | hyx
      · simp [hxy, asymm_of r hxy]
      · simp [irrefl_of u x]
      · simp [hyx, asymm_of r hyx]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (f := fun x y => if r y x ∧ u x y ∧ v y x then (d x * d y).negOnePow
      else 1)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : r x y
    · by_cases h1 : u x y ∧ v y x
      · have h2 : ¬ (u y x ∧ v x y) := fun g => asymm_of u h1.1 g.1
        simp [hxy, h1, h2]
      · by_cases h2 : u y x ∧ v x y
        · simp [hxy, h1, h2, mul_comm]
        · simp [hxy, h1, h2]
    · simp [hxy]
  rw [toR r s, toR s t, toR r t, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun y _ => ?_
  by_cases hxy : r x y
  · have hne : x ≠ y := fun h => irrefl_of r x (h ▸ hxy)
    have hrn : ¬ r y x := asymm_of r hxy
    rcases trichotomous_of s x y with hs | hse | hs
    · have hsn : ¬ s y x := asymm_of s hs
      rcases trichotomous_of t x y with ht | hte | ht
      · simp [hxy, hrn, hs, hsn, ht, asymm_of t ht]
      · exact (hne hte).elim
      · simp [hxy, hrn, hs, hsn, ht, asymm_of t ht]
    · exact (hne hse).elim
    · have hsn : ¬ s x y := asymm_of s hs
      rcases trichotomous_of t x y with ht | hte | ht
      · simp [hxy, hrn, hs, hsn, ht, asymm_of t ht, Int.units_mul_self]
      · exact (hne hte).elim
      · simp [hxy, hrn, hs, hsn, ht, asymm_of t ht]
  · simp [hxy]

open scoped Classical in
/-- Two-face anticommutativity in a Koszul cube: the two paths around a face `(x, y)` with `x ≠ y`
sum to zero. -/
theorem koszul_edge_square_anticomm {R : Type*} [CommRing R] (r : S → S → Prop)
    [IsStrictTotalOrder S r] (b : S → ℤ) (w : S → R) {i : S → Bool} {x y : S}
    (hne : x ≠ y) (hx : i x = false) (hy : i y = false) :
    Koszul.edge r b w i x * Koszul.edge r b w (Function.update i x true) y +
      Koszul.edge r b w i y * Koszul.edge r b w (Function.update i y true) x = 0 := by
  have h1 : Koszul.edgeSign r (Koszul.cubeDegree b (Function.update i x true)) y =
      Koszul.crossSign r x y * Koszul.edgeSign r (Koszul.cubeDegree b i) y :=
    Koszul.edgeSign_raise r (by simp [Koszul.cubeDegree, hx])
      (fun z hz => by simp [Koszul.cubeDegree, hz]) y
  have h2 : Koszul.edgeSign r (Koszul.cubeDegree b (Function.update i y true)) x =
      Koszul.crossSign r y x * Koszul.edgeSign r (Koszul.cubeDegree b i) x :=
    Koszul.edgeSign_raise r (by simp [Koszul.cubeDegree, hy])
      (fun z hz => by simp [Koszul.cubeDegree, hz]) x
  have hcross : ((Koszul.crossSign r x y : ℤ) : R) + ((Koszul.crossSign r y x : ℤ) : R) = 0 := by
    rcases trichotomous_of r x y with h | h | h
    · simp [Koszul.crossSign, h, asymm_of r h]
    · exact (hne h).elim
    · simp [Koszul.crossSign, h, asymm_of r h]
  unfold Koszul.edge
  rw [h1, h2]
  push_cast
  linear_combination ((Koszul.edgeSign r (Koszul.cubeDegree b i) x : ℤ) : R) *
    ((Koszul.edgeSign r (Koszul.cubeDegree b i) y : ℤ) : R) * w x * w y * hcross

open scoped Classical in
/-- Reordering compatibility of Koszul cube edges: multiplying an edge in order `t` by the two
endpoint reordering signs recovers the edge in order `r`. -/
theorem koszul_edge_reorder_compat {R : Type*} [CommRing R] (r t : S → S → Prop)
    [IsStrictTotalOrder S r] [IsStrictTotalOrder S t] (b : S → ℤ) (w : S → R)
    {i : S → Bool} {c : S} (hc : i c = false) :
    (((Koszul.reorderSign r t (Koszul.cubeDegree b i) *
        Koszul.reorderSign r t (Koszul.cubeDegree b (Function.update i c true)) : ℤˣ) : ℤ) : R) *
      Koszul.edge t b w i c = Koszul.edge r b w i c := by
  have hm := Koszul.reorderSign_mul r t (c := c)
    (d := Koszul.cubeDegree b i) (d' := Koszul.cubeDegree b (Function.update i c true))
    (by simp [Koszul.cubeDegree, hc]) (fun x hx => by simp [Koszul.cubeDegree, hx])
  unfold Koszul.edge
  rw [hm]
  have hsq : ((Koszul.edgeSign t (Koszul.cubeDegree b i) c : ℤ) : R) *
      ((Koszul.edgeSign t (Koszul.cubeDegree b i) c : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  push_cast
  linear_combination ((Koszul.edgeSign r (Koszul.cubeDegree b i) c : ℤ) : R) * w c * hsq

end KoszulAlgebra

/-! ### 3.2 Reordering groupoid structure, invariants, and state preservation -/

section ReorderingGroupoid

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Reflexive reordering of any diagram to itself. -/
def reorderingRefl {C : Type} (D : Diagram P k C) : D.Reordering D where
  left := FoamCat.Refinement.refl D.smoothing
  right := FoamCat.Refinement.refl D.smoothing
  arc := Equiv.refl _
  smoothing := (relabel_eq_iff _).mpr ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  crossing := Equiv.refl _
  pair _ := rfl
  base _ := rfl

/-- Symmetric inverse of a diagram reordering. -/
def reorderingSymm {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) : E.Reordering D where
  left := ρ.right
  right := ρ.left
  arc := ρ.arc.symm
  smoothing := by
    obtain ⟨h₁, h₂, h₃⟩ := (relabel_eq_iff ρ.arc).mp ρ.smoothing
    refine (relabel_eq_iff ρ.arc.symm).mpr ⟨fun x => ?_, fun c => ?_, h₃.symm⟩
    · apply ρ.arc.injective
      rw [Equiv.apply_symm_apply, ← h₁ (ρ.arc.symm x), Equiv.apply_symm_apply]
    · apply ρ.arc.injective
      rw [Equiv.apply_symm_apply, h₂]
  crossing := ρ.crossing.symm
  pair c := by
    have h := ρ.pair (ρ.crossing.symm c)
    rw [Equiv.apply_symm_apply] at h
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [h₁, h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]
  base c := by
    have h := ρ.base (ρ.crossing.symm c)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- The vertex bijection of `reorderingRefl` is the identity. -/
theorem reorderingRefl_vertex {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    (reorderingRefl D).vertex i = i :=
  D.bits.injective (funext fun c => (reorderingRefl D).bits_vertex i c)

/-- The Koszul sign of `reorderingRefl` is identically `1`. -/
theorem reorderingRefl_sign {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    (reorderingRefl D).sign i = 1 :=
  reorderSign_refl D.Before _

/-- The vertex bijection of `reorderingSymm` is the inverse of `ρ.vertex`. -/
theorem reorderingSymm_vertex {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    (j : E.complex.X.ι) : (reorderingSymm ρ).vertex j = ρ.vertex.symm j := by
  refine D.bits.injective (funext fun c => ?_)
  have h1 := (reorderingSymm ρ).bits_vertex j (ρ.crossing c)
  have h2 := ρ.bits_vertex (ρ.vertex.symm j) c
  simp only [reorderingSymm, Equiv.symm_apply_apply] at h1
  rw [Equiv.apply_symm_apply] at h2
  exact h1.trans h2

/-- The Koszul sign of `reorderingSymm ρ` at `i` equals `ρ.sign (ρ.vertex i)`. -/
theorem reorderingSymm_sign {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    (i : D.complex.X.ι) : (reorderingSymm ρ).sign i = ρ.sign (ρ.vertex i) := by
  classical
  have h1 : (reorderingSymm ρ).sign i =
      Koszul.reorderSign ρ.order D.Before (fun c => E.degrees (ρ.vertex i) (ρ.crossing c)) := by
    unfold Diagram.Reordering.sign Koszul.reorderSign
    rw [← ρ.crossing.prod_comp]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← ρ.crossing.prod_comp]
    refine Finset.prod_congr rfl fun y _ => ?_
    have hd (z : D.Crossing) : D.degrees i ((reorderingSymm ρ).crossing (ρ.crossing z)) =
        E.degrees (ρ.vertex i) (ρ.crossing z) := by
      simp [reorderingSymm, ρ.degrees_vertex]
    dsimp only
    rw [hd x, hd y]
    simp only [Diagram.Reordering.order, reorderingSymm, Equiv.symm_apply_apply]
  exact h1.trans (reorderSign_symm ρ.order D.Before _)

/-- Two reorderable diagrams have the exact same crossing count. -/
theorem reordering_crossings_eq {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) :
    D.crossings = E.crossings := by
  rw [← card_crossing_eq_crossings, ← card_crossing_eq_crossings]
  exact Fintype.card_congr ρ.crossing

/-- Two reorderable diagrams have the same first-smoothing quantum shift. -/
theorem reordering_smoothing_shift_eq {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) :
    D.smoothing.shift = E.smoothing.shift := by
  have h := ((relabel_eq_iff ρ.arc).mp ρ.smoothing).2.2
  rw [ρ.left.shift_obj, ρ.right.shift_obj] at h
  exact h

/-- Reordering preserves the number of surgery sites at corresponding resolutions. -/
theorem reordering_sites_length {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    (i : D.complex.X.ι) : (E.sites (ρ.vertex i)).length = (D.sites i).length := by
  classical
  rw [sites_length_eq_card_true, sites_length_eq_card_true]
  refine Finset.card_bij (fun c _ => ρ.crossing.symm c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [← ρ.bits_vertex i (ρ.crossing.symm c), Equiv.apply_symm_apply]
    exact hc
  · intro _ _ _ _ h
    exact ρ.crossing.symm.injective h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨ρ.crossing c, ?_, Equiv.symm_apply_apply _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ρ.bits_vertex]
    exact hc

/-- Generalization of `Reordering.sign_eq_one`: the reordering sign is `1` whenever all crossing
degrees at `i` are even. -/
theorem reordering_sign_eq_one_of_even {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    {i : D.complex.X.ι} (h : ∀ c, Even (D.degrees i c)) :
    ρ.sign (ρ.vertex i) = 1 :=
  reorderSign_eq_one_of_even D.Before ρ.order fun c => by
    rw [ρ.degrees_vertex]
    exact h c

/-- Matching arc colourings on a common subdivision preserve canonicality across a reordering. -/
theorem reordering_canonical_iff {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool}
    (h : (σ ∘ ρ.left.source) ∘ ρ.arc.symm = τ ∘ ρ.right.source) :
    D.Canonical σ ↔ E.Canonical τ := by
  have hc {a : D.smoothing.E} {b : E.smoothing.E}
      (g : ρ.right.tail b = ρ.arc (ρ.left.tail a)) : τ b = σ a := by
    have h' := congrFun h (ρ.right.tail b)
    simp only [Function.comp_apply, ρ.right.source_tail] at h'
    rw [← h', g, Equiv.symm_apply_apply, ρ.left.source_tail]
  have hpair (c : D.Crossing) :
      (σ (D.pair c).1 ≠ σ (D.pair c).2) ↔
        (τ (E.pair (ρ.crossing c)).1 ≠ τ (E.pair (ρ.crossing c)).2) := by
    rcases Sym2.eq_iff.mp (ρ.pair c) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [hc h₁, hc h₂]
    · rw [hc h₁, hc h₂, ne_comm]
  constructor
  · intro hD c
    obtain ⟨c, rfl⟩ := ρ.crossing.surjective c
    exact (hpair c).mp (hD c)
  · intro hE c
    exact (hpair c).mpr (hE (ρ.crossing c))

/-- Matching arc colourings on a common subdivision preserve admissibility at corresponding
resolutions (for nontrivial `R`). -/
theorem reordering_isState_iff [Nontrivial R] {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool}
    (h : (σ ∘ ρ.left.source) ∘ ρ.arc.symm = τ ∘ ρ.right.source) :
    D.IsState i σ ↔ E.IsState (ρ.vertex i) τ := by
  have hfwd {D' E' : Diagram P k C} (ρ' : D'.Reordering E') {i' : D'.complex.X.ι}
      {σ' : D'.smoothing.E → Bool} {τ' : E'.smoothing.E → Bool}
      (h' : (σ' ∘ ρ'.left.source) ∘ ρ'.arc.symm = τ' ∘ ρ'.right.source)
      (hs : D'.IsState i' σ') : E'.IsState (ρ'.vertex i') τ' := by
    have h1 : ((ρ'.term i').iso.hom ≫ (ρ'.term i').iso.inv).val
        (σ' ∘ D'.arcs i') (σ' ∘ D'.arcs i') = 1 := by
      rw [(ρ'.term i').iso.hom_inv_id]
      exact ((D'.complex.X.X i').web.proj_apply_self _).trans (Web.chi_pos hs)
    rw [FoamCat.comp_val, Matrix.mul_apply] at h1
    obtain ⟨ρ₀, -, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    have hnz := left_ne_zero_of_mul hmul
    have hadm : (E'.complex.X.X (ρ'.vertex i')).web.Adm ρ₀ :=
      ((ρ'.term i').iso.hom.property.supported _ _ hnz).2.1
    rw [ρ'.term_val i' _ _ hadm] at hnz
    have hcomp : ((σ' ∘ D'.arcs i') ∘ (D'.arcs i').symm) ∘ (ρ'.left.source ∘ ρ'.arc.symm) =
        (ρ₀ ∘ (E'.arcs (ρ'.vertex i')).symm) ∘ ρ'.right.source := by
      by_contra hne
      exact hnz (Web.chi_neg fun g => hne g.2)
    have hsimp : (σ' ∘ D'.arcs i') ∘ (D'.arcs i').symm = σ' := by
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rw [hsimp] at hcomp
    have heq : ρ₀ ∘ (E'.arcs (ρ'.vertex i')).symm = τ' :=
      ρ'.right.source_surjective.injective_comp_right (hcomp.symm.trans h')
    have hρ₀ : ρ₀ = τ' ∘ E'.arcs (ρ'.vertex i') := by
      rw [← heq, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rwa [hρ₀] at hadm
  constructor
  · exact hfwd ρ h
  · intro hE
    have h' : (τ ∘ (reorderingSymm ρ).left.source) ∘ (reorderingSymm ρ).arc.symm =
        σ ∘ (reorderingSymm ρ).right.source := by
      change (τ ∘ ρ.right.source) ∘ ρ.arc = σ ∘ ρ.left.source
      rw [← h, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    have hres := hfwd (reorderingSymm ρ) h' hE
    rwa [reorderingSymm_vertex, Equiv.symm_apply_apply] at hres

/-- A reordering isomorphism gives a `Cx.HEquiv` between the diagram complexes. -/
def reorderingHEquiv {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) :
    Cx.HEquiv D.complex E.complex :=
  Cx.HEquiv.ofIso ρ.iso

/-- At a resolution where every crossing has degree zero, both `ρ.iso` and `(reorderingSymm ρ).iso`
send states to states with coefficient one. -/
theorem reordering_matches_both [Nontrivial R] {C : Type} {D E : Diagram P k C}
    (ρ : D.Reordering E) {i : D.complex.X.ι} (h : ∀ c, D.degrees i c = 0) :
    Matches ρ.iso i (ρ.vertex i) ∧
      Matches (reorderingSymm ρ).iso (ρ.vertex i) ((reorderingSymm ρ).vertex (ρ.vertex i)) := by
  refine ⟨ρ.matches_iso h, (reorderingSymm ρ).matches_iso fun c => ?_⟩
  obtain ⟨c, rfl⟩ := ρ.crossing.surjective c
  rw [ρ.degrees_vertex]
  exact h c

/-! ### 3.3 Bundled Package 3: `KoszulReorderPackage` -/

open scoped Classical in
/-- Bundled interface unifying `DiagramReorder`, `DiagramReorderStates`, `KoszulCube`, and
`KoszulReorder`: Koszul sign laws and three-order cocycle identity, 2-face anticommutativity,
`Koszul.pairing_eq_zero`, reflexive/symmetric `Diagram.Reordering` groupoid operations,
differential weight conjugation, and degree-zero state matching. -/
structure KoszulReorderPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Three-order cocycle identity for `Koszul.reorderSign`. -/
  reorderSign_cocycle : ∀ {S : Type} [Fintype S] (r s t : S → S → Prop)
    [IsStrictTotalOrder S r] [IsStrictTotalOrder S s] [IsStrictTotalOrder S t] (d : S → ℤ),
    Koszul.reorderSign r s d * Koszul.reorderSign s t d = Koszul.reorderSign r t d
  /-- Negation invariance of `Koszul.edgeSign` and `Koszul.reorderSign`. -/
  signs_neg : ∀ {S : Type} [Fintype S] (r t : S → S → Prop) (d : S → ℤ) (c : S),
    Koszul.edgeSign r (fun x => -d x) c = Koszul.edgeSign r d c ∧
      Koszul.reorderSign r t (fun x => -d x) = Koszul.reorderSign r t d
  /-- 2-face anticommutativity in a Koszul cube. -/
  edge_square_anticomm : ∀ {S : Type} [Fintype S] (r : S → S → Prop)
    [IsStrictTotalOrder S r] (b : S → ℤ) (w : S → R) {i : S → Bool} {x y : S},
    x ≠ y → i x = false → i y = false →
    Koszul.edge r b w i x * Koszul.edge r b w (Function.update i x true) y +
      Koszul.edge r b w i y * Koszul.edge r b w (Function.update i y true) x = 0
  /-- Cycle–cocycle pairing vanishing in a Koszul cube with an invertible edge. -/
  pairing_eq_zero : ∀ {S : Type} [Fintype S] (r : S → S → Prop)
    [IsStrictTotalOrder S r] (b : S → ℤ) (w : S → R) {a : S}, IsUnit (w a) →
    ∀ (v u : (S → Bool) → R),
      (∀ j : S → Bool, ∑ c, (if j c then v (Function.update j c false) *
        Koszul.edge r b w (Function.update j c false) c else 0) = 0) →
      (∀ i : S → Bool, ∑ c, (if i c then 0 else
        Koszul.edge r b w i c * u (Function.update i c true)) = 0) →
      ∑ i : S → Bool, v i * u i = 0
  /-- Reflexive reordering of any diagram to itself. -/
  refl : ∀ {C : Type} (D : Diagram P k C), D.Reordering D
  /-- Symmetric inverse of any diagram reordering. -/
  symm : ∀ {C : Type} {D E : Diagram P k C}, D.Reordering E → E.Reordering D
  /-- Crossing count, shift, degree, and canonicality invariance under reordering. -/
  invariants : ∀ {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) (i : D.complex.X.ι),
    D.crossings = E.crossings ∧ D.smoothing.shift = E.smoothing.shift ∧
      E.complex.deg (ρ.vertex i) = D.complex.deg i
  /-- Reordering conjugates differential weights by endpoint Koszul signs. -/
  weight_vertex : ∀ {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    (i j : D.complex.X.ι) {σ : D.smoothing.E → Bool} {τ : E.smoothing.E → Bool},
    (σ ∘ ρ.left.source) ∘ ρ.arc.symm = τ ∘ ρ.right.source →
    D.weight i j σ = (((ρ.sign (ρ.vertex i) * ρ.sign (ρ.vertex j) : ℤˣ) : ℤ) : R) *
      E.weight (ρ.vertex i) (ρ.vertex j) τ
  /-- Complex isomorphism induced by any reordering. -/
  iso : ∀ {C : Type} {D E : Diagram P k C}, D.Reordering E → (D.complex ≅ E.complex)
  /-- Even-degree unit Koszul sign. -/
  sign_even : ∀ {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) {i : D.complex.X.ι},
    (∀ c, Even (D.degrees i c)) → ρ.sign (ρ.vertex i) = 1
  /-- Degree-zero state matching under reordering (when `R` is nontrivial). -/
  matches_deg_zero : [Nontrivial R] → ∀ {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    {i : D.complex.X.ι}, (∀ c, D.degrees i c = 0) → Matches ρ.iso i (ρ.vertex i)

/-- Constructive builder for `KoszulReorderPackage`. -/
def KoszulReorderPackage.build (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    KoszulReorderPackage R P k where
  reorderSign_cocycle := TangleDiagramKoszulMirrorAssembly.reorderSign_cocycle
  signs_neg := fun r t d c => ⟨edgeSign_neg r d c, reorderSign_neg r t d⟩
  edge_square_anticomm := fun r _ b w _ _ _ hne hx hy =>
    koszul_edge_square_anticomm r b w hne hx hy
  pairing_eq_zero := fun r _ b w _ ha v u hv hu => Koszul.pairing_eq_zero r b w ha v u hv hu
  refl := reorderingRefl
  symm := reorderingSymm
  invariants := fun ρ i =>
    ⟨reordering_crossings_eq ρ, reordering_smoothing_shift_eq ρ, ρ.deg_vertex i⟩
  weight_vertex := fun ρ i j _ _ h => ρ.weight_vertex i j h
  iso := fun ρ => ρ.iso
  sign_even := fun ρ _ h => reordering_sign_eq_one_of_even ρ h
  matches_deg_zero := fun _ {_ _ _} ρ {_} h => ρ.matches_iso h

end ReorderingGroupoid

end KoszulReorderSection

/-! ## Section 4: Mirror Diagrams, Mirror Matching & Mirror State Duality -/

section MirrorDuality

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-! ### 4.1 Mirror crossings, degrees, bits, raises, and differential weights -/

/-- Mirroring preserves the crossing count of a diagram. -/
theorem mirror_crossings {C : Type} : (D : Diagram P k C) → D.mirror.crossings = D.crossings
  | .flat _ => rfl
  | .positive _ _ _ _ => rfl
  | .negative _ _ _ _ => rfl
  | .tensor D E => congrArg₂ (· + ·) (mirror_crossings D) (mirror_crossings E)
  | .reglue _ D => mirror_crossings D
  | .close _ D => mirror_crossings D

/-- Explicit bijection between the crossings of a diagram and those of its mirror image. -/
def mirrorCrossing {C : Type} : (D : Diagram P k C) → D.Crossing ≃ D.mirror.Crossing
  | .flat _ => Equiv.refl Empty
  | .positive _ _ _ _ => Equiv.refl Unit
  | .negative _ _ _ _ => Equiv.refl Unit
  | .tensor D E => (mirrorCrossing D).sumCongr (mirrorCrossing E)
  | .reglue _ D => mirrorCrossing D
  | .close _ D => mirrorCrossing D

/-- `mirrorCrossing` preserves the strict total order `Before` on crossings. -/
theorem mirror_before_iff {C : Type} : (D : Diagram P k C) → (x y : D.Crossing) →
    (D.mirror.Before (mirrorCrossing D x) (mirrorCrossing D y) ↔ D.Before x y)
  | .flat _, x, _ => Empty.elim x
  | .positive _ _ _ _, _, _ => Iff.rfl
  | .negative _ _ _ _, _, _ => Iff.rfl
  | .tensor D E, x, y => by
    rcases x with x | x <;> rcases y with y | y
    · exact ⟨fun h => by cases h with | inl h => exact .inl ((mirror_before_iff D x y).mp h),
        fun h => by cases h with | inl h => exact .inl ((mirror_before_iff D x y).mpr h)⟩
    · exact ⟨fun _ => Sum.Lex.sep _ _, fun _ => Sum.Lex.sep _ _⟩
    · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    · exact ⟨fun h => by cases h with | inr h => exact .inr ((mirror_before_iff E x y).mp h),
        fun h => by cases h with | inr h => exact .inr ((mirror_before_iff E x y).mpr h)⟩
  | .reglue _ D, x, y => mirror_before_iff D x y
  | .close _ D, x, y => mirror_before_iff D x y

/-- Mirroring exchanges positive (`base = -1`) and negative (`base = 0`) crossings, satisfying
`D.mirror.base (mirrorCrossing D c) = -1 - D.base c`. -/
theorem mirror_base {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.mirror.base (mirrorCrossing D c) = -1 - D.base c
  | .flat _, c => Empty.elim c
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D E, c => match c with
    | .inl c => mirror_base D c
    | .inr c => mirror_base E c
  | .reglue _ D, c => mirror_base D c
  | .close _ D, c => mirror_base D c

/-- Corresponding crossings in `D` and `D.mirror` sit on the corresponding arc pairs. -/
theorem mirror_pair {C : Type} : (D : Diagram P k C) → (c : D.Crossing) →
    D.mirror.pair (mirrorCrossing D c) = Prod.map D.mirrorArc D.mirrorArc (D.pair c)
  | .flat _, c => Empty.elim c
  | .positive _ _ _ _, _ => rfl
  | .negative _ _ _ _, _ => rfl
  | .tensor D E, c => match c with
    | .inl c => by
      change Prod.map Sum.inl Sum.inl (D.mirror.pair (mirrorCrossing D c)) = _
      rw [mirror_pair D c]
      rfl
    | .inr c => by
      change Prod.map Sum.inr Sum.inr (E.mirror.pair (mirrorCrossing E c)) = _
      rw [mirror_pair E c]
      rfl
  | .reglue _ D, c => mirror_pair D c
  | .close _ D, c => mirror_pair D c

/-- Mirroring preserves canonicality of arc colourings under `D.mirrorArc`. -/
theorem mirror_canonical_iff {C : Type} (D : Diagram P k C) (σ : D.smoothing.E → Bool) :
    D.mirror.Canonical (σ ∘ D.mirrorArc.symm) ↔ D.Canonical σ := by
  have hpair (c : D.Crossing) :
      ((σ ∘ D.mirrorArc.symm) (D.mirror.pair (mirrorCrossing D c)).1 ≠
        (σ ∘ D.mirrorArc.symm) (D.mirror.pair (mirrorCrossing D c)).2) ↔
      (σ (D.pair c).1 ≠ σ (D.pair c).2) := by
    rw [mirror_pair]
    simp [Prod.map]
  constructor
  · intro h c
    exact (hpair c).mp (h (mirrorCrossing D c))
  · intro h c
    obtain ⟨c, rfl⟩ := (mirrorCrossing D).surjective c
    exact (hpair c).mpr (h c)

/-- Mirroring a one-hole diagram context mirrors all exterior diagram factors. -/
def mirrorContext {C D : Type} : DiagramContext P k C D → DiagramContext P k C D
  | .hole => .hole
  | .left H E => .left (mirrorContext H) E.mirror
  | .right E H => .right E.mirror (mirrorContext H)
  | .reglue θ H => .reglue θ (mirrorContext H)
  | .close f H => .close f (mirrorContext H)

/-- Mirroring commutes with plugging a diagram into a one-hole context. -/
theorem mirror_plug {C D : Type} (H : DiagramContext P k C D) (X : Diagram P k C) :
    (H.plug X).mirror = (mirrorContext H).plug X.mirror := by
  induction H with
  | hole => rfl
  | left H E ih => exact congrArg (Diagram.tensor · E.mirror) ih
  | right E H ih => exact congrArg (Diagram.tensor E.mirror ·) ih
  | reglue θ H ih => exact congrArg (Diagram.reglue θ) ih
  | close f H ih => exact congrArg (Diagram.close f) ih

/-- Mirroring a context preserves its exterior crossing count. -/
theorem extCrossings_mirrorContext {C D : Type} (H : DiagramContext P k C D) :
    contextExtCrossings (mirrorContext H) = contextExtCrossings H := by
  induction H with
  | hole => rfl
  | left H E ih => simp [mirrorContext, contextExtCrossings, ih, mirror_crossings]
  | right E H ih => simp [mirrorContext, contextExtCrossings, ih, mirror_crossings]
  | reglue θ H ih => exact ih
  | close f H ih => exact ih

section MirrorComplexOps

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- `mirrorVertex` flips every crossing bit. -/
theorem mirror_bits_vertex {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    (c : D.Crossing) →
    D.mirror.bits (D.mirrorVertex i) (mirrorCrossing D c) = !(D.bits i c)
  | .flat _, _, c => Empty.elim c
  | .positive _ _ _ _, i, _ => by cases i <;> rfl
  | .negative _ _ _ _, i, _ => by cases i <;> rfl
  | .tensor D E, i, c => match c with
    | .inl c => mirror_bits_vertex D i.1 c
    | .inr c => mirror_bits_vertex E i.2 c
  | .reglue _ D, i, c => mirror_bits_vertex D i c
  | .close _ D, i, c => mirror_bits_vertex D i c

/-- `mirrorVertex` negates every individual crossing degree. -/
theorem mirror_degrees_vertex {C : Type} (D : Diagram P k C) (i : D.complex.X.ι)
    (c : D.Crossing) :
    D.mirror.degrees (D.mirrorVertex i) (mirrorCrossing D c) = -D.degrees i c := by
  rw [Diagram.degrees, Diagram.degrees, mirror_base, mirror_bits_vertex]
  cases D.bits i c <;> simp <;> omega

/-- `mirrorVertex` negates the total homological degree of every resolution. -/
theorem mirror_deg_vertex {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) :
    D.mirror.complex.deg (D.mirrorVertex i) = -D.complex.deg i := by
  rw [D.mirror.deg_eq_sum, D.deg_eq_sum, ← (mirrorCrossing D).sum_comp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => mirror_degrees_vertex D i c

/-- Mirroring reverses every single-crossing cube edge (`i → j` becomes `mirrorVertex j →
mirrorVertex i`). -/
theorem mirror_raises_iff {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι) (c : D.Crossing) :
    D.mirror.Raises (D.mirrorVertex j) (D.mirrorVertex i) (mirrorCrossing D c) ↔
      D.Raises i j c := by
  unfold Diagram.Raises
  rw [mirror_bits_vertex, mirror_bits_vertex]
  have hnot1 : ((!D.bits j c) = false) ↔ (D.bits j c = true) := by cases D.bits j c <;> simp
  have hnot2 : ((!D.bits i c) = true) ↔ (D.bits i c = false) := by cases D.bits i c <;> simp
  rw [hnot1, hnot2]
  constructor
  · rintro ⟨hj, hi, hall⟩
    refine ⟨hi, hj, fun x hx => ?_⟩
    have hx' := hall (mirrorCrossing D x) ((mirrorCrossing D).injective.ne hx)
    rw [mirror_bits_vertex, mirror_bits_vertex] at hx'
    cases h1 : D.bits i x <;> cases h2 : D.bits j x <;> simp_all
  · rintro ⟨hi, hj, hall⟩
    refine ⟨hj, hi, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := (mirrorCrossing D).surjective x
    rw [mirror_bits_vertex, mirror_bits_vertex]
    exact congrArg (!·) (hall x fun h => hx (congrArg _ h)).symm

/-- Along any single-crossing edge `D.Raises i j c`, the Koszul edge sign in `D.mirror` at
`mirrorVertex j` agrees identically with the Koszul edge sign in `D` at `i`. -/
theorem mirror_edgeSign_of_raises {C : Type} {D : Diagram P k C} {i j : D.complex.X.ι}
    {c : D.Crossing} (h : D.Raises i j c) :
    Koszul.edgeSign D.mirror.Before (D.mirror.degrees (D.mirrorVertex j)) (mirrorCrossing D c) =
      Koszul.edgeSign D.Before (D.degrees i) c := by
  classical
  unfold Koszul.edgeSign
  rw [← (mirrorCrossing D).prod_comp]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [mirror_before_iff, mirror_degrees_vertex, Int.negOnePow_neg]
  by_cases hxc : x = c
  · subst hxc
    simp [irrefl_of D.Before x]
  · rw [(degrees_of_raises h).2 x hxc]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Mirroring preserves saddle weights under `D.mirrorArc`. -/
theorem mirror_saddleWeight {C : Type} (D : Diagram P k C) (c : D.Crossing)
    (σ : D.smoothing.E → Bool) :
    saddleWeight P (D.mirror.pair (mirrorCrossing D c)).1
      (D.mirror.pair (mirrorCrossing D c)).2 (σ ∘ D.mirrorArc.symm) =
      saddleWeight P (D.pair c).1 (D.pair c).2 σ := by
  rw [mirror_pair]
  simp [saddleWeight, Prod.map]

/-- Exact mirror weight transposition: `D.mirror.weight` at `(mirrorVertex j, mirrorVertex i)`
equals `D.weight` at `(i, j)` with no sign change. -/
theorem mirror_weight_vertex {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι)
    (σ : D.smoothing.E → Bool) :
    D.mirror.weight (D.mirrorVertex j) (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) =
      D.weight i j σ := by
  rw [D.mirror.weight_eq_sum, D.weight_eq_sum, ← (mirrorCrossing D).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold Diagram.term
  rw [Web.chi_congr (mirror_raises_iff D i j c), mirror_saddleWeight]
  by_cases hr : D.Raises i j c
  · rw [Web.chi_pos hr, one_mul, one_mul, mirror_edgeSign_of_raises hr]
  · simp [Web.chi_neg hr]

/-- Mirroring preserves admissibility of arc colourings at matched resolutions (bridging
`MirrorMatch`, `MirrorStates`, and `CanonicalStates`). -/
theorem mirror_isState_iff {C : Type} (D : Diagram P k C) (i : D.complex.X.ι)
    (σ : D.smoothing.E → Bool) :
    D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) ↔ D.IsState i σ := by
  have hcomp : ((σ ∘ D.mirrorArc.symm) ∘ D.mirror.arcs (D.mirrorVertex i)) ∘
      (D.mirrorWeb i).arc = σ ∘ D.arcs i := by
    funext x
    simp only [Function.comp_apply, D.mirrorWeb_arc, Equiv.symm_apply_apply]
  unfold Diagram.IsState
  rw [← (D.mirrorWeb i).adm, hcomp]

/-- Boundary outgoing and incoming colours agree across `D.mirrorMatch`. -/
theorem mirrorMatch_boundary_colours {C : Type} (D : Diagram P k C) (i : D.complex.X.ι)
    (σ : (D.complex.X.X i).E → Bool) :
    (D.mirror.complex.X.X (D.mirrorMatch.index i)).web.bdOut (σ ∘ (D.mirrorMatch.web i).arc.symm) =
      (D.complex.X.X i).web.bdOut σ ∧
    (D.mirror.complex.X.X (D.mirrorMatch.index i)).web.bdIn (σ ∘ (D.mirrorMatch.web i).arc.symm) =
      (D.complex.X.X i).web.bdIn σ :=
  ⟨(D.mirrorMatch.web i).bdOut σ, (D.mirrorMatch.web i).bdIn σ⟩

/-! ### 4.2 Contravariant functoriality, homotopy invariance, and entry transposition -/

/-- `mirrorMap` sends the identity chain map to the identity chain map. -/
theorem mirrorMap_id {C : Type} (D : Diagram P k C) :
    Diagram.mirrorMap (𝟙 D.complex) = 𝟙 D.mirror.complex := by
  have hid : Cx.dualHom FoamCat.dualFunctor (𝟙 D.complex) = 𝟙 (dualCx D.complex) :=
    Cx.dualHom_id FoamCat.dualFunctor D.complex
  rw [Diagram.mirrorMap, hid, Category.id_comp, D.mirrorIso.inv_hom_id]

/-- `mirrorMap` is contravariantly functorial on compositions of chain maps. -/
theorem mirrorMap_comp {C : Type} {D E F : Diagram P k C}
    (φ : D.complex ⟶ E.complex) (ψ : E.complex ⟶ F.complex) :
    Diagram.mirrorMap (φ ≫ ψ) = Diagram.mirrorMap ψ ≫ Diagram.mirrorMap φ := by
  simp [Diagram.mirrorMap, Category.assoc]

/-- `mirrorMap` preserves chain homotopy. -/
theorem mirrorMap_homotopic {C : Type} {D E : Diagram P k C} {φ ψ : D.complex ⟶ E.complex}
    (h : Cx.Homotopic φ ψ) : Cx.Homotopic (Diagram.mirrorMap φ) (Diagram.mirrorMap ψ) :=
  ((h.dual FoamCat.dualFunctor).comp_left D.mirrorIso.hom).comp_right E.mirrorIso.inv

/-- `mirrorMap` sends any chain isomorphism `D.complex ≅ E.complex` to the contravariant chain
isomorphism `E.mirror.complex ≅ D.mirror.complex`. -/
def mirrorMapIso {C : Type} {D E : Diagram P k C} (e : D.complex ≅ E.complex) :
    E.mirror.complex ≅ D.mirror.complex where
  hom := Diagram.mirrorMap e.hom
  inv := Diagram.mirrorMap e.inv
  hom_inv_id := by rw [← mirrorMap_comp, e.inv_hom_id, mirrorMap_id]
  inv_hom_id := by rw [← mirrorMap_comp, e.hom_inv_id, mirrorMap_id]

/-- Entry transposition for `mirrorMap` for all state labelings `σ, τ` (without requiring
`D.IsState i σ`, via `mirror_isState_iff`). -/
theorem mirrorMap_entry_uncond {C : Type} {D E : Diagram P k C} (φ : E.complex ⟶ D.complex)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) (j : E.complex.X.ι)
    (τ : E.smoothing.E → Bool) :
    entry (Diagram.mirrorMap φ).f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) (E.mirrorVertex j)
      (τ ∘ E.mirrorArc.symm) = entry φ.f j τ i σ := by
  by_cases hσ : D.IsState i σ
  · exact Diagram.mirrorMap_entry φ hσ j τ
  · have hσm : ¬ D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) :=
      fun h => hσ ((mirror_isState_iff D i σ).mp h)
    rw [entry_eq_zero_of_not_isState_left _ hσm, entry_eq_zero_of_not_isState_right _ _ _ hσ]

/-- The forward map of `Diagram.mirrorEquiv e` is `Diagram.mirrorMap e.inv`. -/
theorem mirrorEquiv_hom_eq {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex) :
    (Diagram.mirrorEquiv e).hom = Diagram.mirrorMap e.inv := rfl

/-- The backward map of `Diagram.mirrorEquiv e` is `Diagram.mirrorMap e.hom`. -/
theorem mirrorEquiv_inv_eq {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex) :
    (Diagram.mirrorEquiv e).inv = Diagram.mirrorMap e.hom :=
  Category.assoc _ _ _

/-- Forward entry transposition for `Diagram.mirrorEquiv` for all state labelings `σ, τ`. -/
theorem mirrorEquiv_entry_uncond {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) :
    entry (Diagram.mirrorEquiv e).hom.f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm)
      (E.mirrorVertex j) (τ ∘ E.mirrorArc.symm) = entry e.inv.f j τ i σ :=
  mirrorMap_entry_uncond e.inv i σ j τ

/-- Inverse entry transposition for `Diagram.mirrorEquiv` for all state labelings `σ, τ`. -/
theorem mirrorEquiv_inv_entry_uncond {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) (j : E.complex.X.ι) (τ : E.smoothing.E → Bool)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) :
    entry (Diagram.mirrorEquiv e).inv.f (E.mirrorVertex j) (τ ∘ E.mirrorArc.symm)
      (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) = entry e.hom.f i σ j τ := by
  rw [mirrorEquiv_inv_eq]
  exact mirrorMap_entry_uncond e.hom j τ i σ

/-- Matched-resolution inverse entry transposition for `Diagram.mirrorEquiv`. -/
theorem mirrorEquiv_inv_match {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    (j : E.complex.X.ι) (i : D.complex.X.ι) (τ σ) :
    ((Diagram.mirrorEquiv e).inv.f (E.mirrorMatch.index j) (D.mirrorMatch.index i)).val τ σ =
      (e.hom.f i j).val (σ ∘ (D.mirrorMatch.web i).arc) (τ ∘ (E.mirrorMatch.web j).arc) := by
  rw [mirrorEquiv_inv_eq]
  exact Diagram.mirrorMap_match e.hom j i τ σ

/-- If a chain map `φ : E.complex ⟶ D.complex` has a unique canonical source `(j, τ)` with
coefficient `a` mapping into `(i, σ)`, then `mirrorMap φ` carries `(D.mirrorVertex i,
σ ∘ D.mirrorArc.symm)` to `(E.mirrorVertex j, τ ∘ E.mirrorArc.symm)` with coefficient `a`. -/
theorem mirrorMap_carries {C : Type} {D E : Diagram P k C} {φ : E.complex ⟶ D.complex}
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} {j : E.complex.X.ι}
    {τ : E.smoothing.E → Bool} {a : R}
    (h : ∀ j' τ', E.Canonical τ' → entry φ.f j' τ' i σ = Web.chi (j' = j ∧ τ' = τ) * a) :
    Carries (Diagram.mirrorMap φ) (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm)
      (E.mirrorVertex j) (τ ∘ E.mirrorArc.symm) a := by
  intro j' τ' hτ'
  obtain ⟨j₀, rfl⟩ := E.mirrorVertex.surjective j'
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : E.smoothing.E → Bool, τ' = τ₀ ∘ E.mirrorArc.symm :=
    ⟨τ' ∘ E.mirrorArc, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
  subst hτ₀
  have hcan : E.Canonical τ₀ := (mirror_canonical_iff E τ₀).mp hτ'
  rw [mirrorMap_entry_uncond, h j₀ τ₀ hcan]
  refine congrArg (· * a) (Web.chi_congr ?_)
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hj, hτ⟩
    exact ⟨E.mirrorVertex.injective hj, E.mirrorArc.symm.surjective.injective_comp_right hτ⟩

/-! ### 4.3 Bundled Package 4: `MirrorDualityPackage` -/

/-- Bundled interface unifying `DiagramMirror`, `MirrorMatch`, and `MirrorStates`:
order-preserving crossing bijection, negated degrees and reversed edges, sign-free differential
weight transposition, admissibility/canonicality/boundary preservation, contravariant functoriality
and homotopy invariance of `mirrorMap`, and entry & matched-resolution transposition (for all
state labelings) for both `mirrorMap` and `mirrorEquiv`. -/
structure MirrorDualityPackage (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Explicit order-preserving crossing bijection `D.Crossing ≃ D.mirror.Crossing`. -/
  mirrorCrossing : ∀ {C : Type} (D : Diagram P k C), D.Crossing ≃ D.mirror.Crossing
  /-- Mirror isomorphism `dualCx D.complex ≅ D.mirror.complex`. -/
  mirrorIso : ∀ {C : Type} (D : Diagram P k C), dualCx D.complex ≅ D.mirror.complex
  /-- Resolution matching `D.Match D.mirror`. -/
  mirrorMatch : ∀ {C : Type} (D : Diagram P k C), D.Match D.mirror
  /-- Mirror crossing order, degree negation, and sign-free differential weight transposition. -/
  cube_mirror : ∀ {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι) (σ : D.smoothing.E → Bool),
    D.mirror.complex.deg (D.mirrorVertex i) = -D.complex.deg i ∧
      D.mirror.weight (D.mirrorVertex j) (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) =
        D.weight i j σ
  /-- Preservation of canonicality and admissibility across mirroring. -/
  state_canonical : ∀ {C : Type} (D : Diagram P k C) (i : D.complex.X.ι)
    (σ : D.smoothing.E → Bool),
    (D.mirror.Canonical (σ ∘ D.mirrorArc.symm) ↔ D.Canonical σ) ∧
      (D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) ↔ D.IsState i σ)
  /-- Contravariant functoriality and homotopy invariance of `mirrorMap`. -/
  mirrorMap_functor :
    (∀ {C : Type} (D : Diagram P k C), Diagram.mirrorMap (𝟙 D.complex) = 𝟙 D.mirror.complex) ∧
    (∀ {C : Type} {D E F : Diagram P k C} (φ : D.complex ⟶ E.complex)
      (ψ : E.complex ⟶ F.complex),
      Diagram.mirrorMap (φ ≫ ψ) = Diagram.mirrorMap ψ ≫ Diagram.mirrorMap φ) ∧
    (∀ {C : Type} {D E : Diagram P k C} {φ ψ : D.complex ⟶ E.complex},
      Cx.Homotopic φ ψ → Cx.Homotopic (Diagram.mirrorMap φ) (Diagram.mirrorMap ψ))
  /-- Entry transposition for `mirrorMap` for all state labelings `σ, τ`. -/
  mirrorMap_entry : ∀ {C : Type} {D E : Diagram P k C} (φ : E.complex ⟶ D.complex)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) (j : E.complex.X.ι)
    (τ : E.smoothing.E → Bool),
    entry (Diagram.mirrorMap φ).f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) (E.mirrorVertex j)
      (τ ∘ E.mirrorArc.symm) = entry φ.f j τ i σ
  /-- Matched-resolution transposition for both directions of `mirrorEquiv`. -/
  mirrorEquiv_match_both : ∀ {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) (i : D.complex.X.ι) (j : E.complex.X.ι) (σ τ),
    ((Diagram.mirrorEquiv e).hom.f (D.mirrorMatch.index i) (E.mirrorMatch.index j)).val σ τ =
      (e.inv.f j i).val (τ ∘ (E.mirrorMatch.web j).arc) (σ ∘ (D.mirrorMatch.web i).arc) ∧
    ((Diagram.mirrorEquiv e).inv.f (E.mirrorMatch.index j) (D.mirrorMatch.index i)).val τ σ =
      (e.hom.f i j).val (σ ∘ (D.mirrorMatch.web i).arc) (τ ∘ (E.mirrorMatch.web j).arc)

/-- Constructive builder for `MirrorDualityPackage`. -/
def MirrorDualityPackage.build (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    MirrorDualityPackage R P k where
  mirrorCrossing := TangleDiagramKoszulMirrorAssembly.mirrorCrossing
  mirrorIso := Diagram.mirrorIso
  mirrorMatch := Diagram.mirrorMatch
  cube_mirror := fun D i j σ => ⟨mirror_deg_vertex D i, mirror_weight_vertex D i j σ⟩
  state_canonical := fun D i σ => ⟨mirror_canonical_iff D σ, mirror_isState_iff D i σ⟩
  mirrorMap_functor := ⟨mirrorMap_id, mirrorMap_comp, mirrorMap_homotopic⟩
  mirrorMap_entry := mirrorMap_entry_uncond
  mirrorEquiv_match_both := fun e i j σ τ =>
    ⟨Diagram.mirrorEquiv_match e i j σ τ, mirrorEquiv_inv_match e j i τ σ⟩

end MirrorComplexOps

end MirrorDuality

/-! ## Section 5: Master Tangle Diagram, Koszul Reordering & Mirror Duality Assembly -/

section MasterAssembly

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### 5.1 Cross-package coherence theorems -/

/-- **Cross-package Coherence 1 (Reordering × Koszul × Mirror Duality):**
For any crossing reordering `ρ : D.Reordering E`, the mirror-transferred crossing bijection
preserves `base`, negates degrees at `mirrorVertex`, preserves the exact Koszul reordering sign
(`(-a) * (-b) = a * b`), and produces an isomorphism `mirrorMapIso ρ.iso` whose entries transpose
`ρ.iso.hom` both in first-smoothing coordinates and at matched resolutions. -/
theorem reordering_mirror_coherence {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E)
    (i : D.complex.X.ι) :
    let cM : D.mirror.Crossing ≃ E.mirror.Crossing :=
      (mirrorCrossing D).symm.trans (ρ.crossing.trans (mirrorCrossing E))
    (∀ c, E.mirror.base (cM c) = D.mirror.base c) ∧
    (∀ c, E.mirror.degrees (E.mirrorVertex (ρ.vertex i)) (cM c) =
      D.mirror.degrees (D.mirrorVertex i) c) ∧
    Koszul.reorderSign D.mirror.Before (fun x y => E.mirror.Before (cM x) (cM y))
      (D.mirror.degrees (D.mirrorVertex i)) = ρ.sign (ρ.vertex i) ∧
    (∀ σ τ, entry (Diagram.mirrorMap ρ.iso.hom).f
        (E.mirrorVertex (ρ.vertex i)) (τ ∘ E.mirrorArc.symm)
        (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) =
      entry ρ.iso.hom.f i σ (ρ.vertex i) τ) ∧
    (∀ σ τ, ((Diagram.mirrorEquiv (reorderingHEquiv ρ)).inv.f
        (E.mirrorMatch.index (ρ.vertex i)) (D.mirrorMatch.index i)).val τ σ =
      (ρ.iso.hom.f i (ρ.vertex i)).val
        (σ ∘ (D.mirrorMatch.web i).arc) (τ ∘ (E.mirrorMatch.web (ρ.vertex i)).arc)) := by
  classical
  dsimp only
  let cM : D.mirror.Crossing ≃ E.mirror.Crossing :=
    (mirrorCrossing D).symm.trans (ρ.crossing.trans (mirrorCrossing E))
  have hcM (c : D.Crossing) : cM (mirrorCrossing D c) = mirrorCrossing E (ρ.crossing c) := by
    simp [cM]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨c, rfl⟩ := (mirrorCrossing D).surjective c
    rw [hcM, mirror_base, mirror_base, ρ.base]
  · intro c
    obtain ⟨c, rfl⟩ := (mirrorCrossing D).surjective c
    rw [hcM, mirror_degrees_vertex, mirror_degrees_vertex, ρ.degrees_vertex]
  · unfold Diagram.Reordering.sign Koszul.reorderSign
    rw [← (mirrorCrossing D).prod_comp]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← (mirrorCrossing D).prod_comp]
    refine Finset.prod_congr rfl fun y _ => ?_
    dsimp only
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, mirror_before_iff,
      mirror_degrees_vertex, ρ.degrees_vertex, Diagram.Reordering.order, neg_mul_neg]
  · intro σ τ
    exact mirrorMap_entry_uncond ρ.iso.hom (ρ.vertex i) τ i σ
  · intro σ τ
    exact mirrorEquiv_inv_match (reorderingHEquiv ρ) (ρ.vertex i) i τ σ

/-- **Cross-package Coherence 2 (Table × Reordering × Canonical Paths × Homotopy Pipeline):**
Given diagram tables `T : D.Table d`, `U : E.Table e`, a decidable reordering
`hreord : d.Reorders e l r p q`, oriented resolution codes `A, B` with agreeing canonical
admissible colourings `M, N`, and any two homotopic chain maps `ψ, ψ' : E.complex ⟶ F.complex`,
the reordering isomorphism lies in degree `0`, sends states to states (when `[Nontrivial R]`),
transports `(T.resolution A, T.colour M)` to `(U.resolution B, U.colour N)` with coefficient `1`,
and yields homotopy-invariant composite canonical entries equal to those of `ψ` and `ψ'`. -/
theorem table_reordering_canonical_pipeline [Nontrivial R] {C : Type}
    {D E F : Diagram P k C} {d e : TableData} (T : D.Table d) (U : E.Table e)
    (hport : ∀ c, T.port.code c = U.port.code c) {l r p q : List ℕ}
    (hreord : d.Reorders e l r p q) {A M B N : ℕ} (hA : d.Oriented A) (hB : e.Oriented B)
    (hM : d.Agree e l r p M N) (hs : d.State A M) (hcanM : d.Canonical M) (hcanN : e.Canonical N)
    {ψ ψ' : E.complex ⟶ F.complex} (hψ : Cx.Homotopic ψ ψ') :
    let ρ := T.reordering U hport hreord
    D.complex.deg (T.resolution A) = 0 ∧
    E.complex.deg (U.resolution B) = 0 ∧
    ρ.sign (ρ.vertex (T.resolution A)) = 1 ∧
    Matches ρ.iso (T.resolution A) (ρ.vertex (T.resolution A)) ∧
    Carries ρ.iso.hom (T.resolution A) (T.colour M) (U.resolution B) (U.colour N) 1 ∧
    (∀ (w : F.complex.X.ι) {υ : F.smoothing.E → Bool}, F.Canonical υ →
      entry (ρ.iso.hom ≫ ψ).f (T.resolution A) (T.colour M) w υ =
        entry ψ'.f (U.resolution B) (U.colour N) w υ) := by
  dsimp only
  let ρ := T.reordering U hport hreord
  have hdegA : ∀ c, D.degrees (T.resolution A) c = 0 := T.degrees_resolution hA
  have hcar : Carries ρ.iso.hom (T.resolution A) (T.colour M) (U.resolution B) (U.colour N) 1 :=
    T.carries_reordering U hport hreord hA hB hM ((T.isState_iff A M).mpr hs)
  refine ⟨table_deg_resolution_eq_zero T hA, table_deg_resolution_eq_zero U hB,
    ρ.sign_eq_one hdegA, ρ.matches_iso hdegA, hcar, fun w υ hυ => ?_⟩
  have h1 := hcar.entry_comp ((T.canonical_iff M).mpr hcanM) ((U.canonical_iff N).mpr hcanN) ψ w hυ
  rw [one_mul] at h1
  exact h1.trans (entry_eq_of_homotopic hψ ((U.canonical_iff N).mpr hcanN) hυ (U.resolution B) w)

open scoped Classical in
/-- **Cross-package Coherence 3 (Cube × Koszul × Canonical States × Mirror Duality):**
For any diagram `D`, its resolution cube has `2 ^ D.crossings` vertices whose shifts and degrees
are determined by surgery site counts; its differential vanishes on canonical states and is given
on edges by `Koszul.edgeSign * saddleWeight`; any homotopy equivalence `e : D.complex ≃ₕ E.complex`
induces mutually inverse canonical-state matrices (via `Koszul.pairing_eq_zero` cancellation of
non-canonical intermediate states); and mirroring preserves resolution count, canonicality,
admissibility, and differential weights while transposing all entries of `e`. -/
theorem cube_koszul_canonical_mirror_coherence {C : Type} {D E : Diagram P k C}
    (e : Cx.HEquiv D.complex E.complex) (i : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    (hσ : D.Canonical σ) (hs : D.IsState i σ) :
    Fintype.card D.complex.X.ι = 2 ^ D.crossings ∧
    Fintype.card D.mirror.complex.X.ι = 2 ^ D.crossings ∧
    D.mirror.Canonical (σ ∘ D.mirrorArc.symm) ∧
    D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) ∧
    (∀ j τ, entry D.complex.d i σ j τ = 0) ∧
    (∀ j τ, entry D.mirror.complex.d (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) j τ = 0) ∧
    (∑ τ with E.Canonical τ, ∑ j, entry e.hom.f i σ j τ * entry e.inv.f j τ i σ = 1) ∧
    (∑ τ with E.mirror.Canonical τ, ∑ j,
      entry (Diagram.mirrorEquiv e).hom.f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) j τ *
        entry (Diagram.mirrorEquiv e).inv.f j τ (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) = 1) := by
  have hcanM : D.mirror.Canonical (σ ∘ D.mirrorArc.symm) := (mirror_canonical_iff D σ).mpr hσ
  have hsM : D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) :=
    (mirror_isState_iff D i σ).mpr hs
  refine ⟨card_resolutions_eq_two_pow D,
    (card_resolutions_eq_two_pow D.mirror).trans (by rw [mirror_crossings]),
    hcanM, hsM, fun j τ => hσ.d_left i j τ, fun j τ => hcanM.d_left (D.mirrorVertex i) j τ, ?_, ?_⟩
  · exact (entry_hequiv_hom_inv_canonical e hσ hσ hs).trans (Web.chi_pos ⟨rfl, rfl⟩)
  · exact (entry_hequiv_hom_inv_canonical (Diagram.mirrorEquiv e) hcanM hcanM hsM).trans
      (Web.chi_pos ⟨rfl, rfl⟩)

/-- **Cross-package Coherence 4 (One-Hole Context × HEquiv × Canonical Path × Mirror Transport):**
Any local homotopy equivalence `e : X.complex ≃ₕ Y.complex` extends through any one-hole context
`H` to a homotopy equivalence `contextMapHEquiv H e` on `(H.plug X).complex ≃ₕ (H.plug Y).complex`
whose mirror equivalence `Diagram.mirrorEquiv (contextMapHEquiv H e)` simultaneously preserves
crossing counts, transposes all matched-resolution entries, and extends any local `Carries`
witness with unchanged scalar. -/
theorem context_hequiv_mirror_coherence {C D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (e : Cx.HEquiv X.complex Y.complex)
    (s : ContextExteriorState H) {i : X.complex.X.ι} {σ : X.smoothing.E → Bool}
    {j : Y.complex.X.ι} {τ : Y.smoothing.E → Bool} {a : R}
    (hcar : Carries e.hom i σ j τ a) (hc : s.Compatible i σ) :
    let eH := contextMapHEquiv H e
    (H.plug X).mirror.crossings = contextExtCrossings H + X.crossings ∧
    (H.plug X).mirror = (mirrorContext H).plug X.mirror ∧
    Carries eH.hom (s.plugIndex i) (s.plugColour σ) (s.plugIndex j) (s.plugColour τ) a ∧
    (∀ (p : (H.plug X).complex.X.ι) (q : (H.plug Y).complex.X.ι) α β,
      ((Diagram.mirrorEquiv eH).inv.f ((H.plug Y).mirrorMatch.index q)
        ((H.plug X).mirrorMatch.index p)).val β α =
        ((H.map e.hom).f p q).val
          (α ∘ ((H.plug X).mirrorMatch.web p).arc)
          (β ∘ ((H.plug Y).mirrorMatch.web q).arc)) :=
  ⟨(mirror_crossings (H.plug X)).trans (crossings_plug H X),
   mirror_plug H X,
   carries_context s hcar hc,
   fun p q α β => mirrorEquiv_inv_match (contextMapHEquiv H e) q p β α⟩

/-! ### 5.2 Combined Summary Structure, Builder, and Existence Theorem -/

open scoped Classical in
/-- Combined summary structure collecting all four packages (`DiagramCubePackage`,
`TableCanonicalPathsPackage`, `KoszulReorderPackage`, and `MirrorDualityPackage`) together with
cross-package coherence theorems over `(R, P, k)` with `Invertible (2 : R)` across fifteen
diagram, table, canonical-state, Koszul-cube, and mirror modules of `ExoticS4.Lib.Gl2.Tangle`
(Paper F, Sections 2.2–2.3, l.1190–1200, 1272–1283). -/
structure TangleDiagramKoszulMirrorAssemblyPackage
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] where
  /-- Package 1: diagram syntax, contexts, crossings, smoothings, and cube differentials. -/
  diagramCube : DiagramCubePackage R P k
  /-- Package 2: diagram tables, numeric states, canonical states, and canonical paths. -/
  tableCanonicalPaths : TableCanonicalPathsPackage R P k
  /-- Package 3: Koszul sign cocycles, signed cubes, and crossing-reordering isomorphisms. -/
  koszulReorder : KoszulReorderPackage R P k
  /-- Package 4: mirror diagrams, matched resolutions, and transposed state duality. -/
  mirrorDuality : MirrorDualityPackage R P k
  /-- Cross-package bridge 1: reordering–Koszul–mirror sign invariance and transposition. -/
  reordering_mirror : ∀ {C : Type} {D E : Diagram P k C} (ρ : D.Reordering E) (i : D.complex.X.ι),
    let cM : D.mirror.Crossing ≃ E.mirror.Crossing :=
      (mirrorCrossing D).symm.trans (ρ.crossing.trans (mirrorCrossing E))
    (∀ c, E.mirror.base (cM c) = D.mirror.base c) ∧
    (∀ c, E.mirror.degrees (E.mirrorVertex (ρ.vertex i)) (cM c) =
      D.mirror.degrees (D.mirrorVertex i) c) ∧
    Koszul.reorderSign D.mirror.Before (fun x y => E.mirror.Before (cM x) (cM y))
      (D.mirror.degrees (D.mirrorVertex i)) = ρ.sign (ρ.vertex i) ∧
    (∀ σ τ, entry (Diagram.mirrorMap ρ.iso.hom).f
        (E.mirrorVertex (ρ.vertex i)) (τ ∘ E.mirrorArc.symm)
        (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) =
      entry ρ.iso.hom.f i σ (ρ.vertex i) τ) ∧
    (∀ σ τ, ((Diagram.mirrorEquiv (reorderingHEquiv ρ)).inv.f
        (E.mirrorMatch.index (ρ.vertex i)) (D.mirrorMatch.index i)).val τ σ =
      (ρ.iso.hom.f i (ρ.vertex i)).val
        (σ ∘ (D.mirrorMatch.web i).arc) (τ ∘ (E.mirrorMatch.web (ρ.vertex i)).arc))
  /-- Cross-package bridge 2: table–reordering–canonical-path homotopy pipeline. -/
  table_reordering_pipeline : [Nontrivial R] → ∀ {C : Type} {D E F : Diagram P k C}
    {d e : TableData} (T : D.Table d) (U : E.Table e)
    (hport : ∀ c, T.port.code c = U.port.code c) {l r p q : List ℕ}
    (hreord : d.Reorders e l r p q) {A M B N : ℕ},
    d.Oriented A → e.Oriented B → d.Agree e l r p M N → d.State A M →
    d.Canonical M → e.Canonical N → ∀ {ψ ψ' : E.complex ⟶ F.complex}, Cx.Homotopic ψ ψ' →
    let ρ := T.reordering U hport hreord
    D.complex.deg (T.resolution A) = 0 ∧
    E.complex.deg (U.resolution B) = 0 ∧
    ρ.sign (ρ.vertex (T.resolution A)) = 1 ∧
    Matches ρ.iso (T.resolution A) (ρ.vertex (T.resolution A)) ∧
    Carries ρ.iso.hom (T.resolution A) (T.colour M) (U.resolution B) (U.colour N) 1 ∧
    (∀ (w : F.complex.X.ι) {υ : F.smoothing.E → Bool}, F.Canonical υ →
      entry (ρ.iso.hom ≫ ψ).f (T.resolution A) (T.colour M) w υ =
        entry ψ'.f (U.resolution B) (U.colour N) w υ)
  /-- Cross-package bridge 3: cube–Koszul–canonical-state–mirror coherence. -/
  cube_koszul_mirror : ∀ {C : Type} {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    (i : D.complex.X.ι) (σ : D.smoothing.E → Bool), D.Canonical σ → D.IsState i σ →
    Fintype.card D.complex.X.ι = 2 ^ D.crossings ∧
    Fintype.card D.mirror.complex.X.ι = 2 ^ D.crossings ∧
    D.mirror.Canonical (σ ∘ D.mirrorArc.symm) ∧
    D.mirror.IsState (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) ∧
    (∀ j τ, entry D.complex.d i σ j τ = 0) ∧
    (∀ j τ, entry D.mirror.complex.d (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) j τ = 0) ∧
    (∑ τ with E.Canonical τ, ∑ j, entry e.hom.f i σ j τ * entry e.inv.f j τ i σ = 1) ∧
    (∑ τ with E.mirror.Canonical τ, ∑ j,
      entry (Diagram.mirrorEquiv e).hom.f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) j τ *
        entry (Diagram.mirrorEquiv e).inv.f j τ (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) = 1)
  /-- Cross-package bridge 4: context–HEquiv–canonical-path–mirror transport. -/
  context_mirror : ∀ {C D : Type} (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : Cx.HEquiv X.complex Y.complex) (s : ContextExteriorState H)
    {i : X.complex.X.ι} {σ : X.smoothing.E → Bool} {j : Y.complex.X.ι}
    {τ : Y.smoothing.E → Bool} {a : R}, Carries e.hom i σ j τ a → s.Compatible i σ →
    let eH := contextMapHEquiv H e
    (H.plug X).mirror.crossings = contextExtCrossings H + X.crossings ∧
    (H.plug X).mirror = (mirrorContext H).plug X.mirror ∧
    Carries eH.hom (s.plugIndex i) (s.plugColour σ) (s.plugIndex j) (s.plugColour τ) a ∧
    (∀ (p : (H.plug X).complex.X.ι) (q : (H.plug Y).complex.X.ι) α β,
      ((Diagram.mirrorEquiv eH).inv.f ((H.plug Y).mirrorMatch.index q)
        ((H.plug X).mirrorMatch.index p)).val β α =
        ((H.map e.hom).f p q).val
          (α ∘ ((H.plug X).mirrorMatch.web p).arc)
          (β ∘ ((H.plug Y).mirrorMatch.web q).arc))

/-- Constructive master assembly builder across all fifteen diagram, table, canonical-state,
Koszul-cube, and mirror leaves. -/
def tangleDiagramKoszulMirrorAssemblyMaster
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    TangleDiagramKoszulMirrorAssemblyPackage R P k where
  diagramCube := DiagramCubePackage.build R P k
  tableCanonicalPaths := TableCanonicalPathsPackage.build R P k
  koszulReorder := KoszulReorderPackage.build R P k
  mirrorDuality := MirrorDualityPackage.build R P k
  reordering_mirror := reordering_mirror_coherence
  table_reordering_pipeline := fun _ {_ _ _ _ _ _} T U hport {_ _ _ _} hreord {_ _ _ _}
      hA hB hM hs hcanM hcanN {_ _} hψ =>
    table_reordering_canonical_pipeline T U hport hreord hA hB hM hs hcanM hcanN hψ
  cube_koszul_mirror := cube_koszul_canonical_mirror_coherence
  context_mirror := context_hequiv_mirror_coherence

/-- Existence theorem for the unified tangle diagram, Koszul reordering, and mirror duality
assembly package across all fifteen pure `ExoticS4.Lib.Gl2.Tangle` leaves. -/
theorem tangleDiagramKoszulMirrorAssembly_master
    (R : Type) [CommRing R] (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    Nonempty (TangleDiagramKoszulMirrorAssemblyPackage R P k) :=
  ⟨tangleDiagramKoszulMirrorAssemblyMaster R P k⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.TangleDiagramKoszulMirrorAssembly

