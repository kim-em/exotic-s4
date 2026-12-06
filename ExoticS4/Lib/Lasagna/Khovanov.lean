/- Signed Khovanov evaluation of ball fillings (MWW Theorem 5.2, F l.1287–1302). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumHomology
public import ExoticS4.Lib.Lasagna.Module
public import ExoticS4.Lib.Movie.SphericalLasagna

/-!
# Khovanov lasagna evaluation from split spherical readings

A reading uses the spherical movie of the exterior of the joined input
balls. Its source is the split link, with the Künneth map in the given order.
The geometric reading and graft comparisons enter as hypotheses.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Gl2.Tangle Movie
open scoped TensorProduct

namespace Filling

/-- Forget the label values while retaining the input charts, links, and framed
surface of the lasagna filling (MWW lines 1064–1088). -/
def withoutLabels {H : FramedLink → Type} {ℓ : FramedLink} (F : BallFilling H ℓ) :
    BallFilling (fun _ => Unit) ℓ where
  n := F.n
  chart := F.chart
  link := F.link
  label _ := ()
  surface := F.surface
  isBallChart := F.isBallChart
  disjoint := F.disjoint
  isFramedSurface := F.isFramedSurface
  collar := F.collar
  end_eq := F.end_eq

end Filling

variable {k : Type} [Field k]

namespace FunctorialGl2Theory

variable (T : FunctorialGl2Theory k)

/-- The empty-link identification taking `1` to the reduced vacuum class
(F l.1196–1206, 1294–1302). -/
def emptyLinkUnit
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    k ≃ₗ[k] T.linkHomology FramedLink.empty :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k T.vacuumComplex.H T.vacuumClass)
    ⟨smul_left_injective k T.vacuumClass_ne_zero,
      fun v => (T.vacuumClass_spans v).imp fun _ h => h.symm⟩).trans
    (T.emptyLinkEquivVacuum normalization).symm

@[simp] theorem emptyLinkUnit_one
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.emptyLinkUnit normalization 1 = (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass :=
  congrArg (T.emptyLinkEquivVacuum normalization).symm (one_smul k T.vacuumClass)

/-- The nullary tensor maps to the empty incoming link. This supplies the unit
when there are no input spheres to join (MWW lines 1024–1027, 1070–1076). -/
def nullarySplit {ℓ : FramedLink} (F : BallFilling (fun _ => Unit) ℓ) (h : F.n = 0)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    (⨂[k] i : Fin F.n, T.linkHomology (F.link i)) ≃ₗ[k] T.linkHomology FramedLink.empty := by
  letI : IsEmpty (Fin F.n) := ⟨fun i => by have := i.isLt; omega⟩
  exact (PiTensorProduct.isEmptyEquiv (Fin F.n)).trans (T.emptyLinkUnit normalization)

/-- The pure tensor of no labels represents the reduced vacuum. -/
theorem nullarySplit_tprod {ℓ : FramedLink} (F : BallFilling (fun _ => Unit) ℓ) (h : F.n = 0)
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (x : ∀ i : Fin F.n, T.linkHomology (F.link i)) :
    T.nullarySplit F h normalization (PiTensorProduct.tprod k x) =
      (T.emptyLinkEquivVacuum normalization).symm T.vacuumClass := by
  let : IsEmpty (Fin F.n) := ⟨fun i => by have := i.isLt; omega⟩
  simp only [nullarySplit, LinearEquiv.trans_apply, PiTensorProduct.isEmptyEquiv_apply_tprod,
    emptyLinkUnit_one]

end FunctorialGl2Theory

/-- A reading of a ball filling after joining its input balls (MWW lines 1070–1088).
The geometric comparison relates the spherical shell to the original filling.
The split map retains the given order of the input tensor. -/
structure KhovanovBallReading (T : FunctorialGl2Theory k) {ℓ : FramedLink}
    (F : BallFilling (fun _ => Unit) ℓ) where
  /-- The split link on the incoming sphere after joining the input balls. -/
  incoming : FramedLink
  /-- The exterior surface after the tree neighbourhood is cut out. -/
  shell : SphericalCobordism incoming ℓ
  /-- The split Künneth coordinates in the order of the original input balls. -/
  split : (⨂[k] i : Fin F.n, T.linkHomology (F.link i)) ≃ₗ[k] T.linkHomology incoming
  split_mem_grade : ∀ (degree : Fin F.n → ℤ) (x : ∀ i, T.linkHomology (F.link i)),
    (∀ i, x i ∈ T.linkGrade (F.link i) (degree i)) →
    split (PiTensorProduct.tprod k x) ∈ T.linkGrade incoming (∑ i, degree i)

namespace KhovanovBallReading

variable {T : FunctorialGl2Theory k} {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}

/-- Apply the exterior movie to the split tensor of input classes (F l.1294–1302). -/
def evaluate (r : KhovanovBallReading T F) :
    (⨂[k] i : Fin F.n, T.linkHomology (F.link i)) →ₗ[k] T.linkHomology ℓ :=
  (T.cobordismMap r.shell).comp r.split.toLinearMap

/-- An isotopy of the exterior shell with the same split comparison preserves the
operation (MWW lines 1089–1095). -/
theorem evaluate_eq_of_isotopic {r r' : KhovanovBallReading T F}
    (h : r.incoming = r'.incoming)
    (hs : (h ▸ r.shell).Isotopic r'.shell) (hSplit : (h ▸ r.split) = r'.split) :
    r.evaluate = r'.evaluate := by
  cases r
  cases r'
  cases h
  exact congrArg₂ LinearMap.comp (T.cobordismMap_eq_of_isotopic hs)
    (congrArg LinearEquiv.toLinearMap hSplit)

end KhovanovBallReading

/-- Geometric coverage by split readings and agreement of the resulting tensor
maps (MWW lines 1070–1095). `represents` keeps the actual tree neighbourhood,
input charts and exterior trace. Completeness generates global changes from
individual moves such as changing an edge or moving it across the sheet. -/
structure KhovanovBallReadings (T : FunctorialGl2Theory k) where
  /-- Realization by a tree neighbourhood and its collared exterior surface. -/
  represents : ∀ {ℓ : FramedLink} (F : BallFilling (fun _ => Unit) ℓ),
    KhovanovBallReading T F → Prop
  presents : ∀ {ℓ : FramedLink} (F : BallFilling (fun _ => Unit) ℓ), ∃ r, represents F r
  /-- An individual geometric change of the tree or its reading. -/
  move : ∀ {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ},
    KhovanovBallReading T F → KhovanovBallReading T F → Prop
  complete : ∀ {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}
    {r r' : KhovanovBallReading T F}, represents F r → represents F r' → Relation.EqvGen move r r'
  move_eval : ∀ {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}
    {r r' : KhovanovBallReading T F}, move r r' → r.evaluate = r'.evaluate

namespace KhovanovBallReadings

variable {T : FunctorialGl2Theory k} (R : KhovanovBallReadings T) {ℓ : FramedLink}

/-- Individual signed tree comparisons imply independence of the reading whenever
geometric completeness joins the realized trees (MWW lines 1089–1095). -/
theorem agree {F : BallFilling (fun _ => Unit) ℓ} {r r' : KhovanovBallReading T F}
    (hr : R.represents F r) (hr' : R.represents F r') : r.evaluate = r'.evaluate :=
  let readings : Syntax Unit :=
    ⟨KhovanovBallReading T F, fun p _ => R.represents F p, R.move⟩
  readings.eval_eq_of_moves KhovanovBallReading.evaluate (fun _ _ => R.move_eval)
    (R.complete hr hr')

/-- Evaluate the tensor in any certified reading of the underlying filling. -/
def operation (F : BallFilling (fun _ => Unit) ℓ) :
    (⨂[k] i : Fin F.n, T.linkHomology (F.link i)) →ₗ[k] T.linkHomology ℓ :=
  (R.presents F).choose.evaluate

/-- Coverage and the geometric tree comparison identify the chosen evaluation
with the calculation in each realized reading (MWW lines 1089–1095). -/
theorem operation_eq_of_represents {F : BallFilling (fun _ => Unit) ℓ} {r : KhovanovBallReading T F}
    (h : R.represents F r) : R.operation F = r.evaluate :=
  R.agree (R.presents F).choose_spec h

/-- Evaluate the pure tensor of the actual labels in the input order (F l.203–210). -/
def eval (F : BallFilling T.linkHomology ℓ) : T.linkHomology ℓ :=
  R.operation F.withoutLabels (PiTensorProduct.tprod k F.label)

/-- Replacing a label does not affect the choice of geometric reading (F l.203–210). -/
theorem eval_update_add (F : BallFilling T.linkHomology ℓ) (i : Fin F.n)
    (v w : T.linkHomology (F.link i)) :
    R.eval (F.updateLabel i (v + w)) = R.eval (F.updateLabel i v) + R.eval (F.updateLabel i w) :=
  (congrArg (R.operation F.withoutLabels)
    ((PiTensorProduct.tprod k).map_update_add F.label i v w)).trans (map_add _ _ _)

/-- The evaluation is linear in the scalar of each label (F l.203–210). -/
theorem eval_update_smul (F : BallFilling T.linkHomology ℓ) (i : Fin F.n) (a : k)
    (v : T.linkHomology (F.link i)) :
    R.eval (F.updateLabel i (a • v)) = a • R.eval (F.updateLabel i v) :=
  (congrArg (R.operation F.withoutLabels)
    ((PiTensorProduct.tprod k).map_update_smul F.label i a v)).trans (map_smul _ _ _)

/-- The split comparison adds the input homological degrees, and the outer
movie preserves their sum (F l.203–207). -/
theorem eval_mem_grade (F : BallFilling T.linkHomology ℓ) (degree : Fin F.n → ℤ)
    (hx : ∀ i, F.label i ∈ T.linkGrade (F.link i) (degree i)) :
    R.eval F ∈ T.linkGrade ℓ (∑ i, degree i) :=
  let r := (R.presents F.withoutLabels).choose
  T.cobordismMap_mem_linkGrade r.shell (r.split_mem_grade degree F.label hx)

end KhovanovBallReadings

/-- The comparison of realized split readings with ambient isotopy, grafting,
the one-input movie and the nullary vacuum (MWW lines 1035–1052, 1089–1125).
The signed relations use the input order already fixed by `Filling`. -/
structure KhovanovLasagnaLaws {T : FunctorialGl2Theory k} (R : KhovanovBallReadings T) where
  isotopic : ∀ {ℓ : FramedLink} (F F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ},
    F.SignedIsotopy T.linkGrade F' ε → R.eval F = ((ε : ℤ) : k) • R.eval F'
  radial : ∀ {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (v : T.linkHomology ℓ),
    F.IsRadial v → R.eval F = v
  graft : ∀ {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) (i : Fin F.n)
    (G : BallFilling T.linkHomology (F.link i)) (F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ},
    G.IsInUnitBall → F.SignedSubst T.linkGrade i G F' ε → R.eval G = F.label i →
    R.eval F = ((ε : ℤ) : k) • R.eval F'
  shell : ∀ {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') (v : T.linkHomology ℓ),
    R.eval (S.labelled v) = T.cobordismMap S v
  emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum
  empty_eval : R.eval (Filling.emptyBall T.linkHomology) =
    (T.emptyLinkEquivVacuum emptyDiagram).symm T.vacuumClass

variable {T : FunctorialGl2Theory k} (R : KhovanovBallReadings T) (L : KhovanovLasagnaLaws R)

/-- The empty filling spans the link homology by the reduced vacuum comparison. -/
theorem KhovanovLasagnaLaws.span_empty (L : KhovanovLasagnaLaws R)
    (v : T.linkHomology FramedLink.empty) :
    ∃ a : k, v = a • R.eval (Filling.emptyBall T.linkHomology) := by
  let e := T.emptyLinkEquivVacuum L.emptyDiagram
  obtain ⟨a, ha⟩ := T.vacuumClass_spans (e v)
  exact ⟨a, (e.symm_apply_apply v).symm.trans ((congrArg e.symm ha).trans
    ((map_smul e.symm a T.vacuumClass).trans (congrArg (a • ·) L.empty_eval.symm)))⟩

/-- The empty filling represents the nonzero identity of the reduced vacuum. -/
theorem KhovanovLasagnaLaws.empty_ne_zero (L : KhovanovLasagnaLaws R) :
    R.eval (Filling.emptyBall T.linkHomology) ≠ 0 :=
  fun h => T.vacuumClass_ne_zero ((T.emptyLinkEquivVacuum L.emptyDiagram).symm.injective
    (L.empty_eval.symm.trans (h.trans (map_zero _).symm)))

/-- The signed Khovanov lasagna theory, with its empty-link line generated by
actual vacuum evaluation (F l.1196–1206, 1294–1302). -/
def khovanovLasagnaTheory : LasagnaTheory k where
  algebra := {
    H := T.linkHomology
    addCommGroup := fun ℓ => inferInstanceAs (AddCommGroup (T.linkHomology ℓ))
    module := fun ℓ => inferInstanceAs (Module k (T.linkHomology ℓ))
    grade := T.linkGrade
    grade_internal := T.linkGrade_internal
    ev := R.eval
    ev_update_add := R.eval_update_add
    ev_update_smul := R.eval_update_smul
    ev_mem_grade := R.eval_mem_grade
    ev_isotopic := L.isotopic
    ev_radial := L.radial
    ev_subst := L.graft
  }
  span_empty v := by
    dsimp only at v ⊢
    exact KhovanovLasagnaLaws.span_empty R L v
  empty_ne_zero := by
    intro h
    dsimp only at h
    exact KhovanovLasagnaLaws.empty_ne_zero R L h

/-- The signed lasagna algebra computed with the Khovanov movie and split readings
(MWW Theorem 5.2, F l.1287–1302). -/
abbrev khovanovLasagnaAlgebra : LasagnaAlgebra k := (khovanovLasagnaTheory R L).algebra

/-- On one-input spheres the constructed lasagna map is the signed spherical
Khovanov map (MWW lines 1057–1064, F l.1294–1302). -/
theorem khovanovLasagnaAlgebra_shell {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') :
    S.eval (khovanovLasagnaAlgebra R L) = T.cobordismMap S :=
  LinearMap.ext fun v => (S.eval_apply (khovanovLasagnaAlgebra R L) v).trans (L.shell S v)

end ExoticS4
