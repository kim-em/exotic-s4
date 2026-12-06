module

public import ExoticS4.Lib.Movie.ExceptionalModel
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exceptional model families and their boundary comparisons

F l.599–601. A fixed decorated variant has a connected space of models. The
normalization chooses a member of that space. The two induced movies are
compared to the reference sides using only planar isotopies and recuts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalModel

open Filter Set
open scoped ContDiff Topology

/-- A family with a fixed sheet indexing for one decorated variant. The parameter
is independent of the outer isotopy parameter and the movie height. -/
structure Family where
  /-- Continuous moduli for this variant. -/
  Parameter : Type
  /-- The topology used for variation of the modulus and the boundary reading. -/
  topology : TopologicalSpace Parameter
  preconnected : @PreconnectedSpace Parameter topology
  /-- A reference model at which to verify the decorated move sides. -/
  reference : Parameter
  /-- The common number of charted sheets. -/
  count : ℕ
  /-- Each sheet in modulus, outer time and source coordinates. -/
  sheet : Parameter → ℝ → Fin count → FlagSourcePlane → FlagAmbientSpace
  smooth : ∀ p i, ContDiff ℝ ∞ (fun z : ℝ × FlagSourcePlane => sheet p z.1 i z.2)
  continuous : ∀ i, @Continuous (Parameter × (ℝ × FlagSourcePlane)) _
    (@instTopologicalSpaceProd Parameter _ topology _) _
    (fun z => sheet z.1 z.2.1 i z.2.2)

namespace Family

instance (F : Family) : TopologicalSpace F.Parameter := F.topology
instance (F : Family) : PreconnectedSpace F.Parameter := F.preconnected

/-- The sheet charts of the particular model selected by normalization. -/
def charts (F : Family) (p : F.Parameter) : Charts := ⟨F.count, F.sheet p⟩

/-- The ordered MM10 slope chamber of PR #346, based at slope 2. -/
def quadruple : Family where
  Parameter := {m : ℝ // 1 < m}
  topology := inferInstance
  preconnected := (isPreconnected_iff_preconnectedSpace (s := Ioi (1 : ℝ))).mp
    isConnected_Ioi.isPreconnected
  reference := ⟨2, by norm_num⟩
  count := 4
  sheet p s i z := pack (ExceptionalQuadruple.sheet p.val s i z)
  smooth p i := smooth_charts .quadruple p i
  continuous i := by
    fin_cases i <;> simp only [ExceptionalQuadruple.sheet, pack] <;> fun_prop

/-- The slope chamber contracts inside the family. -/
theorem contractible_quadruple : ContractibleSpace quadruple.Parameter :=
  (convex_Ioi (𝕜 := ℝ) (1 : ℝ)).contractibleSpace ⟨2, by norm_num⟩

end Family

variable {Presentation : Type*}

/-- Compare both sides in outer-parameter order. Each edge of `recut` is a
planar-isotopy or recut comparison of the chosen relative movie language. -/
def SameSides (recut : Presentation → Presentation → Prop)
    (a b : Presentation × Presentation) : Prop :=
  Relation.EqvGen recut a.1 b.1 ∧ Relation.EqvGen recut a.2 b.2

/-- The geometric reader is supplied by the relative movie language. It must
read both sides of the actual charts with the fixed decorations and collars.
The local hypothesis gives a finite geometric comparison on each side, near
every member of the family. -/
structure BoundaryReading (F : Family) (recut : Presentation → Presentation → Prop)
    (reads : Charts → Presentation × Presentation → Prop) where
  /-- The pair of actual decorated movies for each model. -/
  sides : F.Parameter → Presentation × Presentation
  realizes : ∀ p, reads (F.charts p) (sides p)
  locally_same : ∀ p, ∀ᶠ u in 𝓝 p, SameSides recut (sides u) (sides p)

/-- Local comparisons of actual boundary movies along the family give a
comparison with the reference move on both sides, at every parameter. -/
theorem BoundaryReading.same_reference {F : Family}
    {recut : Presentation → Presentation → Prop}
    {reads : Charts → Presentation × Presentation → Prop}
    (B : BoundaryReading F recut reads) (p : F.Parameter) :
    SameSides recut (B.sides p) (B.sides F.reference) := by
  let f (u : F.Parameter) : Quot recut × Quot recut :=
    (Quot.mk recut (B.sides u).1, Quot.mk recut (B.sides u).2)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun u =>
    (B.locally_same u).mono fun _ h => Prod.ext (Quot.eqvGen_sound h.1) (Quot.eqvGen_sound h.2)
  have h := hloc.apply_eq_of_preconnectedSpace p F.reference
  exact ⟨Quot.eqvGen_exact (congrArg Prod.fst h), Quot.eqvGen_exact (congrArg Prod.snd h)⟩

/-- F l.599–601, step 3 given supported normalization and local geometric
readings. The normalization selects the model parameter and compares the
actual germ's two decorated movies with that member. The theorem gives the
comparison with the reference move for the chosen variant.
`normalizes` checks the local relative chart and its continuous invariants.
`recut` implements the planar-isotopy and recut edges of the geometric reader. -/
theorem exceptional_germ_has_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} (hA : FlagGeneric A) (q : ExceptionalPoint A)
    {families : ExceptionalKind → Family}
    {recut : Presentation → Presentation → Prop}
    {reads : Charts → Presentation × Presentation → Prop}
    (B : BoundaryReading (families q.kind) recut reads)
    (normalizes : ExceptionalPoint A → Charts → Prop) (actual : Presentation × Presentation)
    (h : FlagGeneric A → ∃ p, normalizes q ((families q.kind).charts p) ∧
      SameSides recut actual (B.sides p)) :
    ∃ p, normalizes q ((families q.kind).charts p) ∧
      reads ((families q.kind).charts p) (B.sides p) ∧
      SameSides recut actual (B.sides (families q.kind).reference) := by
  exact (h hA).imp fun p ⟨hp, hm⟩ =>
    ⟨hp, B.realizes p,
      let hr := B.same_reference p
      ⟨Relation.EqvGen.trans _ _ _ hm.1 hr.1, Relation.EqvGen.trans _ _ _ hm.2 hr.2⟩⟩

end ExoticS4.Movie.ExceptionalModel
