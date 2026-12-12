/- The sign-normalized comparison of MM6 (ETW Lemma 4.12, l.1900–1924; F l.1212–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.PairColumn
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackColumn
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.PairColumn

/-!
# The two sides of MM6 are homotopic

Both R3 maps are the identity between the parallel resolutions. All later maps have a unit column
at the parallel resolution when the third strand has a different colour from the other two. The
parallel entries of both sides are therefore equal to one, and so is the unit comparing them.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM6
open CategoryTheory ReidemeisterThree MovieTool ReidemeisterDiagram MovieTool.R3Placement

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The parallel resolution of `2- 1-`, coloured strand by strand. -/
theorem surviving_through (σ : Fin 3 → Bool) :
    Through ((survivingPair (P := P) (k := k)).complex.X.X (false, false)).web
      (Sum.elim σ σ) σ :=
  (crossing_through (P := P) (k := k) false false σ).stack
    (crossing_through (P := P) (k := k) true false σ)

/-- The parallel resolution of a pair of opposite crossings, coloured strand by strand. -/
theorem pair_through (front : Bool) (σ : Fin 3 → Bool) :
    Through ((stack (braidCrossing (P := P) (k := k) front true)
      (braidCrossing front false)).complex.X.X
        (braidIndex front true true, braidIndex front false false)).web (pairState front σ) σ :=
  (crossing_through (P := P) (k := k) front true σ).stack
    (crossing_through (P := P) (k := k) front false σ)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Parallel strands, coloured strand by strand. -/
theorem strands_through (σ : Fin 3 → Bool) :
    Through (strands (P := P) (k := k)).web σ σ := ⟨fun _ => rfl, fun _ => rfl⟩

/-- Removing `2+ 2-` below `2- 1-`, as one map. -/
def mixedTail : (stack survivingPair (stack (second (P := P) (k := k) true)
    (second false))).complex ⟶ survivingPair.complex :=
  (below survivingPair).map (X := stack (second true) (second false)) (Y := .flat strands)
    (positiveNegative false).hom ≫ (stackBelow survivingPair).iso.inv

/-- Removing `1+ 1-` above `2- 1-`, as one map. -/
def uniformTail : (stack (stack (first (P := P) (k := k) true) (first false))
    survivingPair).complex ⟶ survivingPair.complex :=
  (above survivingPair).map (X := stack (first true) (first false)) (Y := .flat strands)
    (positiveNegative true).hom ≫ (stackAbove survivingPair).iso.inv

private theorem regroup {A : Type*} [Category A] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ : A} (m : X₁ ⟶ X₂)
    (a : X₂ ⟶ X₃) (p : X₃ ⟶ X₄) (b : X₄ ⟶ X₅) (d : X₅ ⟶ X₆) (t : X₆ ⟶ X₇) :
    ((m ≫ a ≫ p) ≫ b) ≫ d ≫ t = m ≫ a ≫ ((p ≫ b) ≫ d) ≫ t := by
  simp only [Category.assoc]

/-- The removal of the pair at the second site, step by step. -/
theorem below_positiveNegative : (below (survivingPair (P := P) (k := k))).map
    (X := stack (second true) (second false)) (Y := .flat strands) (positiveNegative false).hom =
    ((below survivingPair).map (X := stack (second true) (second false))
      (Y := (pairDisk false).plug parallelBigon) (pairRecut false).iso.inv ≫
      (pairEquiv false).hom) ≫
      (below survivingPair).map (X := (pairDisk false).plug r2Strands) (Y := .flat strands)
        (diskStrandsRecut false).iso.hom :=
  ((below (survivingPair (P := P) (k := k))).map_comp (X := stack (second true) (second false))
    (Y := (pairDisk false).plug r2Strands) (Z := .flat strands)
    ((pairRecut false).iso.inv ≫ ((pairDisk false).mapHEquiv bigonEquiv).hom)
    (diskStrandsRecut false).iso.hom).trans
  (congrArg (· ≫ (below (survivingPair (P := P) (k := k))).map
      (X := (pairDisk false).plug r2Strands) (Y := .flat strands) (diskStrandsRecut false).iso.hom)
    ((below (survivingPair (P := P) (k := k))).map_comp (X := stack (second true) (second false))
      (Y := (pairDisk false).plug parallelBigon) (Z := (pairDisk false).plug r2Strands)
      (pairRecut false).iso.inv ((pairDisk false).mapHEquiv bigonEquiv).hom))

/-- The removal of the pair at the first site, step by step. -/
theorem above_positiveNegative : (above (survivingPair (P := P) (k := k))).map
    (X := stack (first true) (first false)) (Y := .flat strands) (positiveNegative true).hom =
    ((above survivingPair).map (X := stack (first true) (first false))
      (Y := (pairDisk true).plug parallelBigon) (pairRecut true).iso.inv ≫
      (pairEquiv true).hom) ≫
      (above survivingPair).map (X := (pairDisk true).plug r2Strands) (Y := .flat strands)
        (diskStrandsRecut true).iso.hom :=
  ((above (survivingPair (P := P) (k := k))).map_comp (X := stack (first true) (first false))
    (Y := (pairDisk true).plug r2Strands) (Z := .flat strands)
    ((pairRecut true).iso.inv ≫ ((pairDisk true).mapHEquiv bigonEquiv).hom)
    (diskStrandsRecut true).iso.hom).trans
  (congrArg (· ≫ (above (survivingPair (P := P) (k := k))).map
      (X := (pairDisk true).plug r2Strands) (Y := .flat strands) (diskStrandsRecut true).iso.hom)
    ((above (survivingPair (P := P) (k := k))).map_comp (X := stack (first true) (first false))
      (Y := (pairDisk true).plug parallelBigon) (Z := (pairDisk true).plug r2Strands)
      (pairRecut true).iso.inv ((pairDisk true).mapHEquiv bigonEquiv).hom))

/-- The mixed side is the R3 map, a reassociation and the removal of `2+ 2-`. -/
theorem mixedEquivalence_hom : (mixedEquivalence (P := P) (k := k)).hom =
    mixedStep.hom ≫ (stackAssoc survivingPair (second true) (second false)).iso.hom ≫
      mixedTail := by
  rw [mixedTail, below_positiveNegative]
  exact regroup (mixedStep (P := P) (k := k)).hom
    (stackAssoc survivingPair (second true) (second false)).iso.hom
    ((below survivingPair).map (X := stack (second true) (second false))
      (Y := (pairDisk false).plug parallelBigon) (pairRecut false).iso.inv)
    (pairEquiv false).hom
    ((below survivingPair).map (X := (pairDisk false).plug r2Strands) (Y := .flat strands)
      (diskStrandsRecut false).iso.hom) (stackBelow survivingPair).iso.inv

/-- Reassociate `1+ 1- 2- 1-` after the uniform R3 map. -/
def uniformAssoc : ((tripleExterior (P := P) (k := k) false).plug
    (R3Input.leftSigned false false false)).complex ⟶
      (stack (stack (first true) (first false)) survivingPair).complex :=
  (below (first true)).map (X := stack (stack (first false) (second false)) (first false))
    (Y := stack (first false) survivingPair)
      (stackAssoc (first false) (second false) (first false)).iso.hom ≫
    (stackAssoc (first true) (first false) survivingPair).iso.inv

/-- The uniform side is the source comparison, the R3 map, a reassociation and the removal of
`1+ 1-`. -/
theorem uniformEquivalence_hom : (uniformEquivalence (P := P) (k := k)).hom =
    (sourceIso.hom ≫ negativeStep.hom) ≫ uniformAssoc ≫ uniformTail := by
  rw [uniformTail, above_positiveNegative]
  refine Eq.trans ?_ (regroup (sourceIso.hom ≫ (negativeStep (P := P) (k := k)).hom) uniformAssoc
    ((above survivingPair).map (X := stack (first true) (first false))
      (Y := (pairDisk true).plug parallelBigon) (pairRecut true).iso.inv)
    (pairEquiv true).hom
    ((above survivingPair).map (X := (pairDisk true).plug r2Strands) (Y := .flat strands)
      (diskStrandsRecut true).iso.hom) (stackAbove survivingPair).iso.inv)
  refine congrArg (· ≫ (targetRecut (P := P) (k := k) true).iso.hom) ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pairEquiv true).hom)
    (Category.assoc _ _ _).symm))

/-- The tail of the mixed side has a unit column at parallel strands. -/
theorem mixedTail_column (σ : Fin 3 → Bool) (h : σ 1 ≠ σ 2) :
    UnitColumn (mixedTail (P := P) (k := k)) ((false, false), (true, false))
      (Sum.elim (Sum.elim σ σ) (Sum.elim σ σ)) (false, false) (Sum.elim σ σ) :=
  (UnitColumn.below (survivingPair (P := P) (k := k))
    (B := stack (second true) (second false)) (B' := .flat strands)
    (positiveNegative_column false σ h) (false, false) (Sum.elim σ σ)
    ((surviving_through σ).stack (pair_through false σ)).adm (surviving_through σ).adm).comp
  (UnitColumn.inv (stackBelow (survivingPair (P := P) (k := k))).iso
    (UnitColumn.unitBelow (survivingPair (P := P) (k := k)) (false, false) (surviving_through σ))
    ((surviving_through σ).stack (strands_through (P := P) (k := k) σ)).adm)

/-- The tail of the uniform side has a unit column at parallel strands. -/
theorem uniformTail_column (σ : Fin 3 → Bool) (h : σ 0 ≠ σ 2) :
    UnitColumn (uniformTail (P := P) (k := k)) ((true, false), (false, false))
      (Sum.elim (Sum.elim σ σ) (Sum.elim σ σ)) (false, false) (Sum.elim σ σ) :=
  (UnitColumn.above (survivingPair (P := P) (k := k))
    (A := stack (first true) (first false)) (A' := .flat strands)
    (positiveNegative_column true σ h) (false, false) (Sum.elim σ σ)
    ((pair_through true σ).stack (surviving_through σ)).adm (surviving_through σ).adm).comp
  (UnitColumn.inv (stackAbove (survivingPair (P := P) (k := k))).iso
    (UnitColumn.unitAbove (survivingPair (P := P) (k := k)) (false, false) (surviving_through σ))
    ((strands_through (P := P) (k := k) σ).stack (surviving_through σ)).adm)

/-- A product block has entry one at every admissible state. -/
private theorem product_entry {X Y : FoamCat P k (Fin 3)} {f : X ⟶ Y} (hf : ProductBlock f)
    {σ : X.E → Bool} {τ : Y.E → Bool} (h : HEq σ τ) (hσ : X.web.Adm σ) : f.val σ τ = 1 := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain rfl := eq_of_heq h
  rw [eqToHom_refl, FoamCat.id_val, Web.proj_apply_self, Web.chi_pos hσ]

/-- The parallel resolution of the source, coloured strand by strand. -/
theorem source_through (σ : Fin 3 → Bool) :
    Through ((sourceDiagram (P := P) (k := k) true).complex.X.X
      (((true, false), false), false)).web (sourceState σ) σ :=
  (((crossing_through (P := P) (k := k) true true σ).stack
    (crossing_through (P := P) (k := k) false false σ)).stack
      (crossing_through (P := P) (k := k) true false σ)).stack
        (crossing_through (P := P) (k := k) false false σ)

private theorem mixedEquiv_block : ProductBlock ((mixedEquiv (P := P) (k := k) true false).hom.f
    (R3Input.leftOriented true false false) (R3Input.rightOriented true false false)) :=
  (ExoticS4.Movie.R3Placement.mixed_contextual_blocks (P := P) (k := k) true false .hole ()).1

/-- The parallel resolution of `1+ 2- 1- 2-`, before the mixed R3 map. -/
def mixedIn : ((tripleExterior (P := P) (k := k) true).plug
    (R3Input.leftSigned true false false)).complex.X.ι :=
  vertex (X := R3Input.leftSigned true false false) (tripleExterior true)
    (R3Input.leftOriented true false false) ((), false)

/-- The parallel resolution of `2- 1- 2+ 2-`, after the mixed R3 map. -/
def mixedOut : ((tripleExterior (P := P) (k := k) true).plug
    (R3Input.rightSigned true false false)).complex.X.ι :=
  vertex (X := R3Input.rightSigned true false false) (tripleExterior true)
    (R3Input.rightOriented true false false) ((), false)

/-- Strands coloured `σ`, before the mixed R3 map. -/
def mixedInState (σ : Fin 3 → Bool) : (((tripleExterior (P := P) (k := k) true).plug
    (R3Input.leftSigned true false false)).complex.X.X mixedIn).E → Bool := sourceState σ

/-- Strands coloured `σ`, after the mixed R3 map. -/
def mixedOutState (σ : Fin 3 → Bool) : (((tripleExterior (P := P) (k := k) true).plug
    (R3Input.rightSigned true false false)).complex.X.X mixedOut).E → Bool := sourceState σ

private theorem mixedStep_blocks (s : Spectators (tripleExterior (P := P) (k := k) true)) :
    ProductBlock ((mixedStep (P := P) (k := k)).hom.f
      (vertex (X := R3Input.leftSigned true false false) (tripleExterior true)
        (R3Input.leftOriented true false false) s)
      (vertex (X := R3Input.rightSigned true false false) (tripleExterior true)
        (R3Input.rightOriented true false false) s)) :=
  contextual_block (X := R3Input.leftSigned true false false)
    (Y := R3Input.rightSigned true false false) (mixedEquiv true false).hom mixedEquiv_block _ s

private theorem mixedStep_block :
    ProductBlock ((mixedStep (P := P) (k := k)).hom.f mixedIn mixedOut) := by
  unfold mixedIn mixedOut
  exact mixedStep_blocks _

private theorem parallelEntry_eq (σ : Fin 3 → Bool)
    (φ : (sourceDiagram (P := P) (k := k) true).complex ⟶ survivingPair.complex) :
    parallelEntry σ φ = (φ.f mixedIn (false, false)).val (mixedInState σ) (Sum.elim σ σ) := rfl

private theorem mixedIn_heq (σ : Fin 3 → Bool) :
    HEq (mixedInState (P := P) (k := k) σ) (sourceState σ) := heq_of_eq rfl

private theorem mixedOut_heq (σ : Fin 3 → Bool) :
    HEq (mixedOutState (P := P) (k := k) σ) (sourceState σ) := heq_of_eq rfl

/-- The mixed R3 map has entry one between the parallel resolutions. -/
theorem mixedStep_entry (σ : Fin 3 → Bool) :
    ((mixedStep (P := P) (k := k)).hom.f mixedIn mixedOut).val
      (mixedInState σ) (mixedOutState σ) = 1 :=
  product_entry mixedStep_block ((mixedIn_heq σ).trans (mixedOut_heq σ).symm)
    (source_through σ).adm

private theorem mixedAssoc_column (σ : Fin 3 → Bool) :
    UnitColumn (stackAssoc (survivingPair (P := P) (k := k)) (second true) (second false)).iso.hom
      mixedOut (mixedOutState σ) ((false, false), (true, false))
      (Sum.elim (Sum.elim σ σ) (Sum.elim σ σ)) :=
  UnitColumn.assoc (survivingPair (P := P) (k := k)) (second true) (second false) (false, false)
    true false (Sum.elim σ σ) σ σ
    (((surviving_through (P := P) (k := k) σ).stack
      (crossing_through (P := P) (k := k) false true σ)).stack
        (crossing_through (P := P) (k := k) false false σ)).adm

/-- The parallel entry of the mixed side is one. -/
theorem parallelEntry_mixed (σ : Fin 3 → Bool) (h : σ 1 ≠ σ 2) :
    parallelEntry σ (mixedEquivalence (P := P) (k := k)).hom = 1 := by
  have hc := ((mixedAssoc_column σ).comp (mixedTail_column σ h)).comp_entry
    (φ := (mixedStep (P := P) (k := k)).hom) mixedIn (mixedInState σ)
  rw [← mixedEquivalence_hom] at hc
  exact (parallelEntry_eq σ _).trans (hc.trans (mixedStep_entry σ))

/-- The state of the uniform source with parallel strands. -/
def uniformState (σ : Fin 3 → Bool) : Fin 3 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) → Bool :=
  Sum.elim σ (Sum.elim (Sum.elim σ σ) σ)

/-- The parallel resolution of the uniform source, coloured strand by strand. -/
theorem uniformSource_through (σ : Fin 3 → Bool) :
    Through ((sourceDiagram (P := P) (k := k) false).complex.X.X
      (true, ((false, false), false))).web (uniformState σ) σ :=
  (crossing_through (P := P) (k := k) true true σ).stack
    (((crossing_through (P := P) (k := k) false false σ).stack
      (crossing_through (P := P) (k := k) true false σ)).stack
        (crossing_through (P := P) (k := k) false false σ))

/-- The parallel resolution of `1+ 2- 1- 2-`, before the uniform R3 map. -/
def uniformIn : ((tripleExterior (P := P) (k := k) false).plug
    (R3Input.rightSigned false false false)).complex.X.ι :=
  vertex (X := R3Input.rightSigned false false false) (tripleExterior false)
    (R3Input.rightOriented false false false) (true, ())

/-- The parallel resolution of `1+ 1- 2- 1-`, after the uniform R3 map. -/
def uniformOut : ((tripleExterior (P := P) (k := k) false).plug
    (R3Input.leftSigned false false false)).complex.X.ι :=
  vertex (X := R3Input.leftSigned false false false) (tripleExterior false)
    (R3Input.leftOriented false false false) (true, ())

/-- Strands coloured `σ`, before the uniform R3 map. -/
def uniformInState (σ : Fin 3 → Bool) : (((tripleExterior (P := P) (k := k) false).plug
    (R3Input.rightSigned false false false)).complex.X.X uniformIn).E → Bool := uniformState σ

/-- Strands coloured `σ`, after the uniform R3 map. -/
def uniformOutState (σ : Fin 3 → Bool) : (((tripleExterior (P := P) (k := k) false).plug
    (R3Input.leftSigned false false false)).complex.X.X uniformOut).E → Bool := uniformState σ

private theorem negativeStep_block :
    ProductBlock ((negativeStep (P := P) (k := k)).hom.f uniformIn uniformOut) := by
  unfold uniformIn uniformOut
  exact (negative_blocks _).1

private theorem uniformIn_heq (σ : Fin 3 → Bool) :
    HEq (uniformInState (P := P) (k := k) σ) (uniformState σ) := heq_of_eq rfl

private theorem uniformOut_heq (σ : Fin 3 → Bool) :
    HEq (uniformOutState (P := P) (k := k) σ) (uniformState σ) := heq_of_eq rfl

/-- The uniform R3 map has entry one between the parallel resolutions. -/
theorem negativeStep_entry (σ : Fin 3 → Bool) :
    ((negativeStep (P := P) (k := k)).hom.f uniformIn uniformOut).val
      (uniformInState σ) (uniformOutState σ) = 1 :=
  product_entry negativeStep_block ((uniformIn_heq σ).trans (uniformOut_heq σ).symm)
    (uniformSource_through σ).adm

private theorem sourceState_labels (σ : Fin 3 → Bool) (τ) :
    τ ∘ sourceArcs (P := P) (k := k) true false false false = sourceState σ ↔
      τ = uniformState σ := by
  have h : uniformState σ ∘ sourceArcs (P := P) (k := k) true false false false =
      sourceState σ := by
    funext x
    rcases x with ((x | x) | x) | x <;> rfl
  refine ⟨fun hτ => ?_, fun hτ => hτ ▸ h⟩
  funext x
  obtain ⟨y, rfl⟩ := (sourceArcs (P := P) (k := k) true false false false).surjective x
  exact (congrFun hτ y).trans (congrFun h y).symm

private theorem sourceTerm_row (σ : Fin 3 → Bool)
    (τ : ((sourceDiagram (P := P) (k := k) false).complex.X.X
      (true, ((false, false), false))).E → Bool) :
    (sourceTerm (P := P) (k := k) (((true, false), false), false)).iso.hom.val
      (sourceState σ) τ = Web.chi (τ = uniformState σ) :=
  (sourceTerm_val (P := P) (k := k) true false false false _ _).trans
    (Web.chi_congr ((and_iff_right (source_through σ).adm).trans (sourceState_labels σ τ)))

/-- The block of a recut at a resolution, for a target index known up to equality. -/
private theorem recut_block {K L : Cx (FoamCat P k (Fin 3))} (r : CubeRecut K L) (e : K ≅ L)
    (he : e = r.iso) {i : K.X.ι} {j : L.X.ι} (hj : r.vertex i = j)
    (t : FoamCat.WebRecut (K.X.X i) (L.X.X j)) (ht : HEq (r.term i) t) :
    e.hom.f i j = t.iso.hom := by
  subst he hj
  obtain rfl := eq_of_heq ht
  exact r.matrix_vertex i

private theorem sourceIso_eq : sourceIso (P := P) (k := k) = sourceRecut.iso := rfl

private theorem sourceRecut_vertex (i) :
    (sourceRecut (P := P) (k := k)).vertex i = sourceIndex i := rfl

private theorem sourceRecut_term (i) :
    HEq ((sourceRecut (P := P) (k := k)).term i) (sourceTerm (P := P) (k := k) i) := HEq.rfl

/-- The recut of the parallel resolution of the source, with its target index evaluated. -/
private def parallelTerm : FoamCat.WebRecut
    ((sourceDiagram (P := P) (k := k) true).complex.X.X (((true, false), false), false))
    ((sourceDiagram (P := P) (k := k) false).complex.X.X (true, ((false, false), false))) :=
  sourceTerm (P := P) (k := k) (((true, false), false), false)

private theorem parallelTerm_heq :
    HEq (sourceTerm (P := P) (k := k) (((true, false), false), false))
      (parallelTerm (P := P) (k := k)) := HEq.rfl

private theorem sourceIndex_parallel :
    sourceIndex (P := P) (k := k) (((true, false), false), false) =
      (true, ((false, false), false)) := rfl

private theorem sourceIso_block : (sourceIso (P := P) (k := k)).hom.f
    (((true, false), false), false) (true, ((false, false), false)) = parallelTerm.iso.hom :=
  recut_block (sourceRecut (P := P) (k := k)) (sourceIso (P := P) (k := k)) sourceIso_eq
    ((sourceRecut_vertex _).trans sourceIndex_parallel) parallelTerm
    ((sourceRecut_term _).trans parallelTerm_heq)

private theorem parallelTerm_row (σ : Fin 3 → Bool)
    (τ : ((sourceDiagram (P := P) (k := k) false).complex.X.X
      (true, ((false, false), false))).E → Bool) :
    (parallelTerm (P := P) (k := k)).iso.hom.val (sourceState σ) τ =
      Web.chi (τ = uniformState σ) := by
  unfold parallelTerm
  exact sourceTerm_row σ τ

private theorem sourceIso_block_ne (t : (sourceDiagram (P := P) (k := k) false).complex.X.ι)
    (ht : t ≠ (true, ((false, false), false))) : (sourceIso (P := P) (k := k)).hom.f
      (((true, false), false), false) t = 0 :=
  dite_eq_right fun he => ht he.symm

private theorem sourceIso_select (σ : Fin 3 → Bool) {L : Cx (FoamCat P k (Fin 3))}
    (ψ : (sourceDiagram (P := P) (k := k) false).complex ⟶ L) (l : L.X.ι)
    (ρ : (L.X.X l).E → Bool) :
    ((sourceIso.hom ≫ ψ).f (((true, false), false), false) l).val (sourceState σ) ρ =
      (ψ.f (true, ((false, false), false)) l).val (uniformState σ) ρ :=
  UnitColumn.row_entry ψ _ sourceIso_block sourceIso_block_ne (parallelTerm_row σ) l ρ

private theorem targetIndex_eq (σ : Fin 3 → Bool) {L : Cx (FoamCat P k (Fin 3))}
    (ψ : ((tripleExterior (P := P) (k := k) false).plug
      (R3Input.rightSigned false false false)).complex ⟶ L) (l : L.X.ι)
    (ρ : (L.X.X l).E → Bool) :
    (Cx.Hom.f (K := (sourceDiagram (P := P) (k := k) false).complex) ψ
      (true, ((false, false), false)) l).val (uniformState σ) ρ =
      (ψ.f uniformIn l).val (uniformInState σ) ρ := rfl

/-- Comparing the sources does not change the parallel entry. -/
theorem sourceIso_entry (σ : Fin 3 → Bool) {L : Cx (FoamCat P k (Fin 3))}
    (ψ : ((tripleExterior (P := P) (k := k) false).plug
      (R3Input.rightSigned false false false)).complex ⟶ L) (l : L.X.ι)
    (ρ : (L.X.X l).E → Bool) :
    ((sourceIso.hom ≫ ψ).f (((true, false), false), false) l).val (sourceState σ) ρ =
      (ψ.f uniformIn l).val (uniformInState σ) ρ :=
  (sourceIso_select σ ψ l ρ).trans (targetIndex_eq σ ψ l ρ)

/-- The reassociation on the uniform side has a unit column at parallel strands. -/
theorem uniformAssoc_column (σ : Fin 3 → Bool) :
    UnitColumn (uniformAssoc (P := P) (k := k)) uniformOut (uniformOutState σ)
      ((true, false), (false, false)) (Sum.elim (Sum.elim σ σ) (Sum.elim σ σ)) := by
  have a₁ := crossing_through (P := P) (k := k) true true σ
  have a₂ := crossing_through (P := P) (k := k) true false σ
  have b := crossing_through (P := P) (k := k) false false σ
  have h₁ : UnitColumn (stackAssoc (first (P := P) (k := k) false) (second false)
      (first false)).iso.hom ((false, false), false) (Sum.elim (Sum.elim σ σ) σ)
      (false, (false, false)) (Sum.elim σ (Sum.elim σ σ)) :=
    UnitColumn.assoc (first (P := P) (k := k) false) (second false) (first false) false false false
      σ σ σ ((a₂.stack b).stack a₂).adm
  have h₂ : UnitColumn (stackAssoc (first (P := P) (k := k) true) (first false)
      survivingPair).iso.hom ((true, false), (false, false))
      (Sum.elim (Sum.elim σ σ) (Sum.elim σ σ)) (true, (false, (false, false)))
      (Sum.elim σ (Sum.elim σ (Sum.elim σ σ))) :=
    UnitColumn.assoc (first (P := P) (k := k) true) (first false) survivingPair true false
      (false, false) σ σ (Sum.elim σ σ) ((a₁.stack a₂).stack (b.stack a₂)).adm
  exact (UnitColumn.below (first (P := P) (k := k) true)
    (B := stack (stack (first false) (second false)) (first false))
    (B' := stack (first false) survivingPair) h₁ true σ
    (a₁.stack ((a₂.stack b).stack a₂)).adm a₁.adm).comp
      (UnitColumn.inv (stackAssoc (first true) (first false) survivingPair).iso h₂
        (a₁.stack (a₂.stack (b.stack a₂))).adm)

/-- The parallel entry of the uniform side is one. -/
theorem parallelEntry_uniform (σ : Fin 3 → Bool) (h : σ 0 ≠ σ 2) :
    parallelEntry σ (uniformEquivalence (P := P) (k := k)).hom = 1 := by
  have hc := ((uniformAssoc_column σ).comp (uniformTail_column σ h)).comp_entry
    (φ := (negativeStep (P := P) (k := k)).hom) uniformIn (uniformInState σ)
  have hs := sourceIso_entry σ ((negativeStep (P := P) (k := k)).hom ≫ uniformAssoc ≫ uniformTail)
    (false, false) (Sum.elim σ σ)
  rw [← Category.assoc, ← uniformEquivalence_hom] at hs
  exact hs.trans (hc.trans (negativeStep_entry σ))

/-- The two sides of MM6 are homotopic, with coefficient one (ETW Lemma 4.12, l.1900–1924). -/
theorem comparison (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (uniformEquivalence (P := P) (k := k)).hom mixedEquivalence.hom := by
  obtain ⟨u, hu, -⟩ := uniform_homotopic_mixed (P := P) hinj
  have h₀ : (![false, false, true] : Fin 3 → Bool) 0 ≠ ![false, false, true] 2 := by decide
  have h₁ : (![false, false, true] : Fin 3 → Bool) 1 ≠ ![false, false, true] 2 := by decide
  have h := unit_parallelEntry _ h₀ h₁ u hu
  rw [parallelEntry_uniform _ h₀, parallelEntry_mixed _ h₁, mul_one] at h
  have h' : (u : k) = 1 := hinj (h.symm.trans (map_one _).symm)
  rw [h'] at hu
  exact hu.trans (.of_eq (Cx.hom_ext (funext fun i => funext fun j =>
    one_smul k ((mixedEquivalence (P := P) (k := k)).hom.f i j))))

end ExoticS4.Gl2.Tangle.Movie.MM6
