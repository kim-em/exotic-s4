module

public import ExoticS4.Lib.Movie.ExceptionalModel
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exceptional model families and their boundary comparisons

F l.599–601. A fixed decorated variant has a connected space of models. The
normalization deforms the actual charted germ to a member of that space
through germs with the same event data. The two induced movies are compared
to the reference sides using planar isotopies and recuts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalModel

open Filter Set
open scoped ContDiff Topology unitInterval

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

/-- A deformation in one chamber of exceptional germs (F l.599–601). The
chamber predicate concerns the sheet charts, such as their crossing orders,
signs and R3 order for MM10. Every slice has the same sheet indexing. Only
the endpoint at `1` is required to have the model formulas. -/
structure ChamberPath (chamber : Charts → Prop) (model : Charts) where
  /-- The lifted sheet maps in deformation parameter, outer time and source. -/
  sheet : I → ℝ → Fin model.count → FlagSourcePlane → FlagAmbientSpace
  smooth : ∀ u i, ContDiff ℝ ∞ (fun z : ℝ × FlagSourcePlane => sheet u z.1 i z.2)
  continuous : ∀ i, Continuous (fun z : I × (ℝ × FlagSourcePlane) => sheet z.1 z.2.1 i z.2.2)
  stays : ∀ u, chamber ⟨model.count, sheet u⟩
  at_model : sheet 1 = model.sheet

namespace ChamberPath

variable {chamber : Charts → Prop} {model : Charts}

/-- The charts at a fixed deformation parameter. -/
def charts (D : ChamberPath chamber model) (u : I) : Charts := ⟨model.count, D.sheet u⟩

@[simp] theorem charts_one (D : ChamberPath chamber model) : D.charts 1 = model :=
  congrArg (Charts.mk model.count) D.at_model

end ChamberPath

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

/-- Local recuts on a connected parameter space compare any two readings.
F l.599–601. Both sides use the same chosen recut relation. -/
theorem sameSides_of_locallySame {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {recut : Presentation → Presentation → Prop} (sides : P → Presentation × Presentation)
    (nearby : ∀ p, ∀ᶠ u in 𝓝 p, SameSides recut (sides u) (sides p)) (p q : P) :
    SameSides recut (sides p) (sides q) := by
  let f (u : P) : Quot recut × Quot recut :=
    (Quot.mk recut (sides u).1, Quot.mk recut (sides u).2)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun u =>
    (nearby u).mono fun _ h => Prod.ext (Quot.eqvGen_sound h.1) (Quot.eqvGen_sound h.2)
  have h := hloc.apply_eq_of_preconnectedSpace p q
  exact ⟨Quot.eqvGen_exact (congrArg Prod.fst h), Quot.eqvGen_exact (congrArg Prod.snd h)⟩

/-- Local comparisons of actual boundary movies along the family give a
comparison with the reference move on both sides, at every parameter. -/
theorem BoundaryReading.same_reference {F : Family}
    {recut : Presentation → Presentation → Prop}
    {reads : Charts → Presentation × Presentation → Prop}
    (B : BoundaryReading F recut reads) (p : F.Parameter) :
    SameSides recut (B.sides p) (B.sides F.reference) :=
  sameSides_of_locallySame B.sides B.locally_same p F.reference

/-- A geometric reading of both sides of each germ in a chamber deformation.
The endpoint readings are specified by the actual chart and the independently
read model. `locally_same` supplies finite recuts and planar isotopies of
nearby decorated readings, with the same relative boundary data. -/
structure ChamberReading {chamber : Charts → Prop} {model : Charts} (D : ChamberPath chamber model)
    (recut : Presentation → Presentation → Prop)
    (reads : Charts → Presentation × Presentation → Prop)
    (actual standard : Presentation × Presentation) where
  /-- Both actual decorated boundary movies at each deformation parameter. -/
  sides : I → Presentation × Presentation
  realizes : ∀ u, reads (D.charts u) (sides u)
  at_actual : sides 0 = actual
  at_model : sides 1 = standard
  locally_same : ∀ p, ∀ᶠ u in 𝓝 p, SameSides recut (sides u) (sides p)

/-- A path of germs with locally equivalent decorated readings gives a
comparison of the two endpoint readings (F l.599–601). -/
theorem ChamberReading.same_model {chamber : Charts → Prop} {model : Charts}
    {D : ChamberPath chamber model} {recut : Presentation → Presentation → Prop}
    {reads : Charts → Presentation × Presentation → Prop}
    {actual standard : Presentation × Presentation}
    (R : ChamberReading D recut reads actual standard) : SameSides recut actual standard := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  simpa only [R.at_actual, R.at_model] using sameSides_of_locallySame R.sides R.locally_same 0 1

/-- F l.599–601, step 3 given a charted deformation in the chosen chamber and
geometric readings. The actual chart is `D.charts 0`. Reading the deformation
and then the connected model family compares both movies to the reference.
This conclusion is uniform in the exceptional kind and in the model moduli. -/
theorem exceptional_germ_has_model {F : Family} {chamber : Charts → Prop}
    {recut : Presentation → Presentation → Prop}
    {reads : Charts → Presentation × Presentation → Prop}
    (B : BoundaryReading F recut reads) (p : F.Parameter)
    (D : ChamberPath chamber (F.charts p)) (actual : Presentation × Presentation)
    (R : ChamberReading D recut reads actual (B.sides p)) :
    reads (D.charts 0) actual ∧ reads (F.charts p) (B.sides p) ∧
      SameSides recut actual (B.sides F.reference) :=
  ⟨R.at_actual ▸ R.realizes 0, B.realizes p,
    let h := R.same_model
    let hr := B.same_reference p
    ⟨Relation.EqvGen.trans _ _ _ h.1 hr.1, Relation.EqvGen.trans _ _ _ h.2 hr.2⟩⟩

end ExoticS4.Movie.ExceptionalModel
