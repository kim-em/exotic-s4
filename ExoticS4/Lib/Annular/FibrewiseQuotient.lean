module

public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable
public import Mathlib.Topology.CompactOpen

/-!
# Fibrewise quotients of locally trivial families

F 319–324, 392–398. The geometric tangle space has the quotient topology on
the total space of representatives. Product charts respecting the geometric
relation give Serre lifting after quotienting. The only locally compact
parameters used in descent are open subsets of the test cylinder.
-/

@[expose] public noncomputable section

open Set Function TauCeti Topology
open scoped Topology

namespace ExoticS4.Annular.FibrewiseQuotient

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (p : C(X, B)) (r : X → X → Prop) (over : ∀ x y, r x y → p x = p y)

/-- Forget the geometric representative while retaining its base point. -/
def projection : C(Quot r, B) :=
  ⟨Quot.lift p over, continuous_quot_lift _ p.continuous⟩

variable {p r over} {W : TopologicalSpace.Opens B} {F : Type} [TopologicalSpace F]
  {s : F → F → Prop}

/-- A local product on representatives compares the geometric relation using
the base coordinate and one fixed relation on the reference fibre. -/
structure Chart (p : C(X, B)) (r : X → X → Prop) (W : TopologicalSpace.Opens B)
    (F : Type) [TopologicalSpace F] (s : F → F → Prop) where
  /-- Product chart for representatives above the open set. -/
  chart : (p ⁻¹' (W : Set B)) ≃ₜ W × F
  base : ∀ x, (chart x).1.val = p x.val
  agrees : ∀ x y : p ⁻¹' (W : Set B), r x.val y.val ↔
    (chart x).1 = (chart y).1 ∧ s (chart x).2 (chart y).2

namespace Chart

variable (c : Chart p r W F s) (over)

private theorem base_inv (x : W × F) : p (c.chart.symm x).val = x.1.val := by
  simpa using (c.base (c.chart.symm x)).symm

/-- The reference-fibre coordinate on a quotient of the unrestricted total. -/
def coord : (projection p r over ⁻¹' (W : Set B)) → Quot s := by
  classical
  let record (x : X) : Option (Quot s) :=
    if h : p x ∈ W then some (Quot.mk s (c.chart ⟨x, h⟩).2) else none
  let read : Quot r → Option (Quot s) := Quot.lift record (by
    intro x y h
    by_cases hx : p x ∈ W
    · have hy : p y ∈ W := over x y h ▸ hx
      simpa [record, hx, hy] using (Quot.sound ((c.agrees ⟨x, hx⟩ ⟨y, hy⟩).mp h).2)
    · have hy : p y ∉ W := fun h' ↦ hx ((over x y h).symm ▸ h')
      simp [record, hx, hy])
  have defined : ∀ q : Quot r, projection p r over q ∈ W → (read q).isSome := by
    intro q
    induction q using Quot.ind with
    | _ x => intro hx; simp [read, record, show p x ∈ W from hx]
  exact fun q ↦ (read q.val).get (defined q.val q.property)

private theorem coord_mk (x : X) (hx : p x ∈ W) :
    c.coord over ⟨Quot.mk r x, hx⟩ = Quot.mk s (c.chart ⟨x, hx⟩).2 := by
  classical
  simp [coord, hx]

private theorem continuous_coord : Continuous (c.coord over) := by
  let Q := projection p r over ⁻¹' (W : Set B)
  have quotient := (isQuotientMap_quot_mk (r := r)).restrictPreimage_isOpen
    (W.isOpen.preimage (projection p r over).continuous)
  apply quotient.continuous_iff.mpr
  have eqn : (c.coord over) ∘ Q.restrictPreimage (Quot.mk r) =
      (fun x : p ⁻¹' (W : Set B) ↦ Quot.mk s (c.chart x).2) :=
    funext fun x ↦ c.coord_mk over x.val x.property
  rw [eqn]
  exact continuous_quot_mk.comp (continuous_snd.comp c.chart.continuous)

/-- Place a reference geometric tangle above a new point of this chart. -/
def place (b : W) : Quot s → Quot r := Quot.lift
  (fun f ↦ Quot.mk r (c.chart.symm (b, f)).val) (fun f g h ↦ Quot.sound <|
    (c.agrees _ _).mpr (by simp [h]))

private theorem projection_place (b : W) (q : Quot s) :
    projection p r over (c.place b q) = b.val :=
  Quot.inductionOn q fun f ↦ c.base_inv (b, f)

private theorem place_coord (q : projection p r over ⁻¹' (W : Set B)) :
    c.place ⟨projection p r over q.val, q.property⟩ (c.coord over q) = q.val := by
  rcases q with ⟨q, hq⟩
  induction q using Quot.ind with
  | _ x =>
    rw [c.coord_mk over x hq]
    change Quot.mk r (c.chart.symm (⟨p x, hq⟩, (c.chart ⟨x, hq⟩).2)).val = _
    rw [show (⟨p x, hq⟩ : W) = (c.chart ⟨x, hq⟩).1 from Subtype.ext (c.base ⟨x, hq⟩).symm]
    simp

/-- Place classes continuously along a locally compact parameter family. -/
private theorem continuous_place {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    (b : C(T, W)) : Continuous (fun z : T × Quot s ↦ c.place (b z.1) z.2) :=
  isQuotientMap_quot_mk.continuous_lift_prod_right (g := fun z : T × Quot s ↦ c.place (b z.1) z.2)
    (continuous_quot_mk.comp (continuous_subtypeVal.comp
      (c.chart.symm.continuous.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))))

end Chart

variable (p r over)

/-- F 392–398. Fibrewise relations admitting common product charts on their
representatives give a Serre projection on the geometric total quotient. -/
theorem serreFibration_projection (W : B → TopologicalSpace.Opens B) (hb : ∀ b, b ∈ W b)
    (F : B → Type) [∀ b, TopologicalSpace (F b)] (rel : ∀ b, F b → F b → Prop)
    (charts : ∀ b, Chart p r (W b) (F b) (rel b)) :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom (projection p r over)) := by
  let π := projection p r over
  refine TauCeti.TopCat.mem_serreFibrations_iff_cube.mpr fun k f H hH ↦ ?_
  let A := Fin k → unitInterval
  let Cylinder := unitInterval × A
  let Pull := {z : Cylinder × Quot r // H z.1 = π z.2}
  let pr : Pull → Cylinder := fun z ↦ z.val.1
  let V (b : B) : Set Cylinder := H ⁻¹' (W b : Set B)
  have hop (b : B) : IsOpen (V b) := (W b).isOpen.preimage H.continuous
  have hp : IsHurewiczFibration.{0} pr := by
    refine isHurewiczFibration_of_isOpenCover (U := V)
      (continuous_fst.comp continuous_subtypeVal) hop (fun z ↦ ⟨H z, hb _⟩) ?_
    intro b
    let c := charts b
    let : LocallyCompactSpace (V b) := (hop b).locallyCompactSpace
    let input : C(V b, W b) := ⟨fun v ↦ ⟨H v.val, v.property⟩,
      (H.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    let read (z : pr ⁻¹' V b) : projection p r over ⁻¹' (W b : Set B) :=
      ⟨z.val.val.2, show π z.val.val.2 ∈ W b from z.val.property ▸ z.property⟩
    have cr : Continuous read := (continuous_snd.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
    refine isHurewiczFibration_iff.mpr
      ⟨((continuous_fst.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _,
        fun Test _ start h hstart ↦ ?_⟩
    let value (z : unitInterval × Test) := c.place (input (h z)) (c.coord over (read (start z.2)))
    have cv : Continuous value := (c.continuous_place input).comp (h.continuous.prodMk
      (((c.continuous_coord over).comp (cr.comp start.continuous)).comp continuous_snd))
    have atBase (z : unitInterval × Test) : H (h z).val = π (value z) :=
      (c.projection_place over (input (h z)) (c.coord over (read (start z.2)))).symm
    refine ⟨⟨fun z ↦ ⟨⟨((h z).val, value z), atBase z⟩, (h z).property⟩,
      (((continuous_subtypeVal.comp h.continuous).prodMk cv).subtype_mk _).subtype_mk _⟩,
      funext fun _ ↦ rfl, fun x ↦ Subtype.ext (Subtype.ext (Prod.ext
        (congrArg Subtype.val (hstart x)) ?_))⟩
    have base : input (h (0, x)) = ⟨π (start x).val.val.2, (read (start x)).property⟩ :=
      Subtype.ext ((congrArg (fun v : V b ↦ H v.val) (hstart x)).trans (start x).val.property)
    exact (congrArg (fun v ↦ c.place v (c.coord over (read (start x)))) base).trans
      (c.place_coord over (read (start x)))
  let start : C(A, Pull) := ⟨fun x ↦ ⟨((0, x), f x), hH x⟩, by fun_prop⟩
  obtain ⟨g, hg, hg₀⟩ := hp.hasHomotopyLiftingProperty A start (ContinuousMap.id Cylinder)
    (fun _ ↦ rfl)
  let forget : C(Pull, Quot r) := ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtypeVal⟩
  exact ⟨forget.comp g, funext fun z ↦ (g z).property.symm.trans (congrArg H (congrFun hg z)),
    fun x ↦ congrArg forget (hg₀ x)⟩

/-- Before taking geometric classes the same product charts give a Serre
projection on the space of representatives (F 392–398). -/
theorem serreFibration_representatives (W : B → TopologicalSpace.Opens B) (hb : ∀ b, b ∈ W b)
    (F : B → Type) [∀ b, TopologicalSpace (F b)]
    (charts : ∀ b, (p ⁻¹' (W b : Set B)) ≃ₜ W b × F b)
    (base : ∀ b x, ((charts b) x).1.val = p x.val) :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom p) := by
  let overEq : ∀ x y : X, x = y → p x = p y := fun _ _ ↦ congrArg p
  have h := serreFibration_projection p Eq overEq W hb F (fun _ ↦ Eq)
    (fun b ↦ ⟨charts b, base b, fun x y ↦ by
      rw [← Prod.ext_iff, (charts b).injective.eq_iff, Subtype.ext_iff]⟩)
  let put : C(X, Quot (@Eq X)) := ⟨Quot.mk Eq, continuous_quot_mk⟩
  let get : C(Quot (@Eq X), X) :=
    ⟨Quot.lift id (fun _ _ h ↦ h), continuous_quot_lift _ continuous_id⟩
  have comm (z : Quot (@Eq X)) : p (get z) = projection p Eq overEq z :=
    Quot.inductionOn z (fun _ ↦ rfl)
  refine TauCeti.TopCat.mem_serreFibrations_iff_cube.mpr fun k f H hH ↦ ?_
  obtain ⟨g, hg, hg₀⟩ := TauCeti.TopCat.mem_serreFibrations_iff_cube.mp h k (put.comp f) H hH
  exact ⟨get.comp g, funext fun z ↦ (comm _).trans (congrFun hg z),
    fun x ↦ congrArg get (hg₀ x)⟩

end ExoticS4.Annular.FibrewiseQuotient
