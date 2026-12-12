/-
Assembly of `KhovanovBallReadings`, `KhovanovLasagnaLaws`, `khovanovLasagnaTheory`, and
`DerivedGluingTheory` from `SplitLinkPresentation`s and `SmallDiskMovieLaws`
(MWW Theorem 5.2; F Theorem 1.1, l.199–210, 237–287, 1272–1302; nodes C3, C5a).
-/
module

public import ExoticS4.Lib.Gluing.Khovanov
public import ExoticS4.Lib.Gluing.KhovanovInputs
public import ExoticS4.Lib.Gluing.SmallDiskMovieLaws
public import ExoticS4.Lib.Lasagna.KhovanovSplitStates
public import ExoticS4.Lib.Lasagna.Relabel

/-!
# Khovanov lasagna laws and `DerivedGluingTheory` assembly from split presentations

This module connects `ExoticS4.Lib.Lasagna.KhovanovSplitStates` (`SplitLinkPresentation`,
`nullaryPresentation`, `unaryPresentation`, `permIsoMap`, `substHomologyMap`) and
`ExoticS4.Lib.Gluing.SmallDiskMovieLaws` (`SphericalFunctoriality`, `nullaryEval`, `oneInputEval`)
into `ExoticS4.Lib.Lasagna.Khovanov`, `ExoticS4.Lib.Gluing.Khovanov`, and `DerivedGluingTheory`:

1. **Split-presentation families and `ClosedDiskMovies` grading**: `SplitPresentationFamily`
   builds `KhovanovBallReadings` directly via `SplitLinkPresentation.toReading`. A witness
   `ClosedDiskMovies.SplitPresentations` that `D.states` comes from `SplitLinkPresentation`s
   automatically discharges the homological grading obligation of `ClosedDiskMovies.splitReading`
   and `DiskBallEvaluator.markingOfKhovanov`.
2. **Discharging `KhovanovLasagnaLaws`**: `SplitPresentationCoherence` combines
   `SphericalFunctoriality` (which handles `empty_eval`, `radial`, `shell`, and the `n ≤ 1`
   sectors of `isotopic` and `graft`) with multi-input exterior isotopy and grafting
   compatibility (`n ≥ 2`), discharging all five `KhovanovLasagnaLaws` with exact
   `Lasagna.SignedInputs.sign` and `Filling.graftPosition` Koszul signs.
3. **Conditional `DerivedGluingTheory` assembly**:
   `DerivedGluingTheory.ofDiskEvaluatorSplitPresentations` combines
   `DiskBallEvaluator.markingOfKhovanov`, `KhovanovLasagnaLaws.ofSplitPresentations`, and
   `DerivedGluingTheory.ofKhovanov` into a single constructor of `DerivedGluingTheory k`
   (nodes C3 and C5a), together with its evaluation, shell, vacuum, isotopy, graft, and
   `SignedBallMarking.reindex_ball` theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Gl2.Tangle Movie FunctorialGl2Theory
open scoped TensorProduct Manifold ContDiff

section FillingHelpers

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Link identification extracted from a geometric filling isotopy. -/
theorem Filling.IsotopicAlong.link_eq {F F' : Filling H W o c}
    {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ W} {e : Fin F.n ≃ Fin F'.n}
    (hiso : F.IsotopicAlong F' Φ e) (j : Fin F.n) :
    F.link j = F'.link (e j) :=
  (congrArg Sigma.fst (hiso.2.1 j)).symm

/-- Link identification extracted from a geometric ball substitution. -/
theorem Filling.IsSubstAlong.link_eq {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} {p : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n}
    (hs : F.IsSubstAlong i G F' p) (q : Fin F'.n) :
    F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q) := by
  cases hq : p q with
  | inl j =>
    have htag := (hs.1 j).1
    have hidx : p.symm (.inl j) = q := by rw [← hq, p.symm_apply_apply]
    rw [hidx] at htag
    exact congrArg Sigma.fst htag
  | inr a =>
    have htag := (hs.2.1 a).1
    have hidx : p.symm (.inr a) = q := by rw [← hq, p.symm_apply_apply]
    rw [hidx] at htag
    exact congrArg Sigma.fst htag

end FillingHelpers

/-! ### Part 1: Unifying `SplitLinkPresentation` into `KhovanovBallReadings` & `ClosedDiskMovies` -/

section SplitPresentationReadings

variable {k : Type} [Field k]

/-- A family of split-link presentations and exterior spherical cobordisms assigning a certified
`KhovanovBallReading` to every geometric ball filling
(MWW Theorem 5.2, l.1070–1095; F l.1272–1302). -/
structure SplitPresentationFamily (T : FunctorialGl2Theory k) where
  /-- The split incoming link assigned to a geometric ball filling. -/
  incoming : ∀ {ℓ : FramedLink}, BallFilling (fun _ => Unit) ℓ → FramedLink
  /-- Split-link diagram presentation identifying the input links with `incoming B`. -/
  pres : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    T.SplitLinkPresentation B.link (incoming B)
  /-- Exterior spherical cobordism from `incoming B` to the boundary link `ℓ`. -/
  shell : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    SphericalCobordism (incoming B) ℓ

namespace SplitPresentationFamily

variable {T : FunctorialGl2Theory k} (P : SplitPresentationFamily T)

/-- The `KhovanovBallReading` of a geometric ball filling induced by its split-link presentation
and exterior spherical cobordism. -/
def reading {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) : KhovanovBallReading T B :=
  (P.pres B).toReading (P.shell B)

@[simp] theorem reading_evaluate {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) :
    (P.reading B).evaluate = (T.cobordismMap (P.shell B)).comp (P.pres B).states.toLinearMap :=
  rfl

end SplitPresentationFamily

namespace KhovanovBallReadings

variable {T : FunctorialGl2Theory k}

/-- Construct `KhovanovBallReadings T` directly from a family of `SplitLinkPresentation`s and
exterior spherical cobordisms (MWW Theorem 5.2; F l.1287–1302). -/
def ofSplitPresentations (P : SplitPresentationFamily T) : KhovanovBallReadings T where
  represents B r := r = P.reading B
  presents B := ⟨P.reading B, rfl⟩
  move r r' := r = r'
  complete hr hr' := by rw [hr, hr']; exact Relation.EqvGen.refl _
  move_eval h := congrArg KhovanovBallReading.evaluate h

end KhovanovBallReadings

namespace SplitPresentationFamily

variable {T : FunctorialGl2Theory k} (P : SplitPresentationFamily T)

/-- The `KhovanovBallReadings` packaged by a `SplitPresentationFamily`. -/
abbrev toBallReadings : KhovanovBallReadings T :=
  KhovanovBallReadings.ofSplitPresentations P

theorem toBallReadings_represents {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) :
    P.toBallReadings.represents B (P.reading B) :=
  rfl

@[simp] theorem toBallReadings_operation {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) :
    P.toBallReadings.operation B =
      (T.cobordismMap (P.shell B)).comp (P.pres B).states.toLinearMap :=
  (P.toBallReadings.operation_eq_of_represents (r := P.reading B) rfl).trans (P.reading_evaluate B)

@[simp] theorem toBallReadings_eval {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) :
    P.toBallReadings.eval F =
      T.cobordismMap (P.shell F.geometry)
        ((P.pres F.geometry).states (PiTensorProduct.tprod k F.label)) :=
  LinearMap.congr_fun (P.toBallReadings_operation F.geometry) (PiTensorProduct.tprod k F.label)

theorem toBallReadings_eval_eq_evalFilling {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ) :
    P.toBallReadings.eval F = KhovanovBallReading.evalFilling F (P.reading F.geometry) :=
  P.toBallReadings_eval F

theorem toBallReadings_eval_update_add {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (i : Fin F.n) (v w : T.linkHomology (F.link i)) :
    P.toBallReadings.eval (F.updateLabel i (v + w)) =
      P.toBallReadings.eval (F.updateLabel i v) + P.toBallReadings.eval (F.updateLabel i w) :=
  P.toBallReadings.eval_update_add F i v w

theorem toBallReadings_eval_update_smul {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (i : Fin F.n) (a : k) (v : T.linkHomology (F.link i)) :
    P.toBallReadings.eval (F.updateLabel i (a • v)) =
      a • P.toBallReadings.eval (F.updateLabel i v) :=
  P.toBallReadings.eval_update_smul F i a v

theorem toBallReadings_eval_mem_grade {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (degree : Fin F.n → ℤ) (hx : ∀ i, F.label i ∈ T.linkGrade (F.link i) (degree i)) :
    P.toBallReadings.eval F ∈ T.linkGrade ℓ (∑ i, degree i) :=
  P.toBallReadings.eval_mem_grade F degree hx

end SplitPresentationFamily

/-- The nullary split-link presentation automatically satisfies the `ClosedDiskMovies.empty_states`
vacuum normalization (MWW l.1024–1027). -/
theorem nullaryPresentation_empty_states (T : FunctorialGl2Theory k)
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    HEq ((T.nullaryPresentation emptyDiagram).states (⨂ₜ[k] i : Fin 0, Fin.elim0 i))
      ((T.emptyLinkEquivVacuum emptyDiagram).symm T.vacuumClass) :=
  heq_of_eq (T.nullaryPresentation_states_tprod emptyDiagram (fun i => Fin.elim0 i))

/-- Witness that the split state equivalences `D.states` of a `ClosedDiskMovies` are induced by
`SplitLinkPresentation`s (MWW Theorem 5.2, Proposition 4.15; F l.1287–1302). -/
structure ClosedDiskMovies.SplitPresentations {T : Gl2DiskTheory k} (D : ClosedDiskMovies T) where
  /-- Split-link presentation realizing `D.inputs links`. -/
  pres : ∀ {n : ℕ} (links : Fin n → FramedLink),
    D.signed.SplitLinkPresentation links (D.inputs links)
  /-- `D.states` agrees with `SplitLinkPresentation.states`. -/
  states_eq : ∀ {n : ℕ} (links : Fin n → FramedLink), D.states links = (pres links).states

namespace ClosedDiskMovies.SplitPresentations

variable {T : Gl2DiskTheory k} {D : ClosedDiskMovies T}

/-- Exact `(h, q)` bidegree additivity of `D.states` from split presentations. -/
theorem states_mem_Hdeg (S : D.SplitPresentations) {n : ℕ} (links : Fin n → FramedLink)
    (h q : Fin n → ℤ) (x : ∀ i, D.signed.linkHomology (links i))
    (hx : ∀ i, x i ∈ (D.signed.linkComplex (links i)).Hdeg (h i) (q i)) :
    D.states links (PiTensorProduct.tprod k x) ∈
      (D.signed.linkComplex (D.inputs links)).Hdeg (∑ i, h i) (∑ i, q i) := by
  rw [S.states_eq links]
  exact (S.pres links).states_mem_Hdeg h q x hx

/-- Automatic homological degree additivity of `D.states`, discharging the manual `grade`
obligation of `ClosedDiskMovies.splitReading` and `DiskBallEvaluator.markingOfKhovanov`
(F l.203–207, 1294–1302). -/
theorem states_mem_grade (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ)
    (degree : Fin B.n → ℤ) (x : ∀ i, D.signed.linkHomology (B.link i))
    (hx : ∀ i, x i ∈ D.signed.linkGrade (B.link i) (degree i)) :
    D.states B.link (PiTensorProduct.tprod k x) ∈
      D.signed.linkGrade (D.inputs B.link) (∑ i, degree i) := by
  rw [S.states_eq B.link]
  exact (S.pres B.link).states_mem_linkGrade degree x hx

/-- The `KhovanovBallReading` of `D` with its grading obligation discharged automatically. -/
def splitReading (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) : KhovanovBallReading D.signed B :=
  D.splitReading B (S.states_mem_grade B)

/-- The `SplitPresentationFamily` underlying a `ClosedDiskMovies` with split presentations. -/
def toFamily (S : D.SplitPresentations) : SplitPresentationFamily D.signed where
  incoming B := D.inputs B.link
  pres B := S.pres B.link
  shell B := D.exterior B

/-- `ClosedDiskMovies.splitReading` coincides with `toFamily.reading`. -/
theorem splitReading_eq_reading (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    S.splitReading B = S.toFamily.reading B := by
  simp only [splitReading, ClosedDiskMovies.splitReading, SplitPresentationFamily.reading,
    SplitLinkPresentation.toReading, toFamily, S.states_eq B.link]

/-- The `KhovanovBallReadings` canonically induced by `D` and its split presentations. -/
abbrev toBallReadings (S : D.SplitPresentations) : KhovanovBallReadings D.signed :=
  S.toFamily.toBallReadings

/-- Every `ClosedDiskMovies.splitReading` is automatically certified by `S.toBallReadings`. -/
theorem represents_splitReading (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    S.toBallReadings.represents B (S.splitReading B) :=
  S.splitReading_eq_reading B

theorem toBallReadings_operation_eq_op (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling (fun _ => Unit) ℓ) :
    S.toBallReadings.operation B = D.op B := by
  rw [S.toFamily.toBallReadings_operation B]
  simp only [toFamily, ClosedDiskMovies.op, S.states_eq B.link]
  rfl

theorem toBallReadings_eval_eq_op (S : D.SplitPresentations) {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) :
    S.toBallReadings.eval B = D.op B.geometry (⨂ₜ[k] i, B.label i) :=
  LinearMap.congr_fun (S.toBallReadings_operation_eq_op B.geometry) _

end ClosedDiskMovies.SplitPresentations

/-- Build a `SignedBallMarking` from `DiskBallEvaluator.markingOfKhovanov` without a manual
grading proof when the evaluator's states come from `SplitLinkPresentation`s. -/
def DiskBallEvaluator.markingOfKhovanovOfSplitPresentations {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} (D : DiskBallEvaluator U)
    (S : D.toClosedDiskMovies.SplitPresentations)
    (R : KhovanovBallReadings D.signed) (L : KhovanovLasagnaLaws R)
    (represents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
      R.represents B (S.splitReading B)) :
    SignedBallMarking U (khovanovLasagnaTheory R L) :=
  D.markingOfKhovanov R L S.states_mem_grade represents

/-- Build a `SignedBallMarking` for `S.toBallReadings` with both the grading and representation
obligations discharged automatically from `SplitLinkPresentation`s. -/
def DiskBallEvaluator.markingOfSplitPresentations {T : Gl2DiskTheory k}
    {U : CoherentDiskAlgebra k T} (D : DiskBallEvaluator U)
    (S : D.toClosedDiskMovies.SplitPresentations)
    (L : KhovanovLasagnaLaws S.toBallReadings) :
    SignedBallMarking U (khovanovLasagnaTheory S.toBallReadings L) :=
  D.markingOfKhovanov S.toBallReadings L S.states_mem_grade S.represents_splitReading

end SplitPresentationReadings

/-! ### Part 2: Discharging `KhovanovLasagnaLaws` from split presentations & `SmallDiskMovieLaws` -/

section LasagnaLawsAssembly

variable {k : Type} [Field k]

namespace KhovanovBallReading

variable {T : FunctorialGl2Theory k}

/-- **Geometrically conditioned signed isotopy law** (`KhovanovLasagnaLaws.isotopic`;
MWW Theorem 5.2, F l.203–209, 1294–1302): exterior shell compatibility is required only along
the actual geometric isotopy `F.geometry.IsotopicAlong F'.geometry Φ e`, and produces the exact
`Lasagna.SignedInputs.signOfPositions` Koszul sign. -/
theorem evaluate_signedIsotopy_along {ℓ incoming incoming' : FramedLink}
    (F F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hiso : F.SignedIsotopy T.linkGrade F' ε)
    (pF : T.SplitLinkPresentation F.link incoming)
    (shellF : SphericalCobordism incoming ℓ)
    (pF' : T.SplitLinkPresentation F'.link incoming')
    (shellF' : SphericalCobordism incoming' ℓ)
    (hcomp : ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin F.n ≃ Fin F'.n}
      (h : F.geometry.IsotopicAlong F'.geometry Φ e),
      T.cobordismMap shellF =
        (T.cobordismMap shellF').comp (SplitLinkPresentation.permIsoMap e h.link_eq pF pF')) :
    evalFilling F (pF.toReading (F := F.geometry) shellF) =
      ((ε : ℤ) : k) • evalFilling F' (pF'.toReading (F := F'.geometry) shellF') := by
  change T.cobordismMap shellF (pF.states (PiTensorProduct.tprod k F.label)) =
    ((ε : ℤ) : k) • T.cobordismMap shellF' (pF'.states (PiTensorProduct.tprod k F'.label))
  cases hiso with
  | ordered h he =>
    rename_i Φ e
    have hgeom : F.geometry.IsotopicAlong F'.geometry Φ e := h.mapLabels (fun _ _ => ())
    have hmap : T.cobordismMap shellF =
        (T.cobordismMap shellF').comp (SplitLinkPresentation.permIsoMap e h.link_eq pF pF') :=
      hcomp hgeom
    have hlabel : ∀ j : Fin F.n, HEq (F.label j) (F'.label (e j)) := fun j =>
      (Sigma.ext_iff.mp (h.2.1 j)).2.symm
    simp only [Units.val_one, Int.cast_one, one_smul, hmap, LinearMap.comp_apply]
    exact congrArg (T.cobordismMap shellF')
      (SplitLinkPresentation.permIsoMap_states_of_strictMono e he h.link_eq pF pF'
        F.label F'.label hlabel)
  | homogeneous h degree hd =>
    rename_i Φ e
    have hgeom : F.geometry.IsotopicAlong F'.geometry Φ e := h.mapLabels (fun _ _ => ())
    have hmap : T.cobordismMap shellF =
        (T.cobordismMap shellF').comp (SplitLinkPresentation.permIsoMap e h.link_eq pF pF') :=
      hcomp hgeom
    have hlabel : ∀ j : Fin F.n, HEq (F.label j) (F'.label (e j)) := fun j =>
      (Sigma.ext_iff.mp (h.2.1 j)).2.symm
    have hd' : ∀ j : Fin F.n, F'.label (e j) ∈ T.linkGrade (F'.link (e j)) (degree j) :=
      fun j => by
        have htr : ∀ {a b : FramedLink} (hab : a = b) {u : T.linkHomology a}
            {v : T.linkHomology b} (_ : HEq u v),
            u ∈ T.linkGrade a (degree j) → v ∈ T.linkGrade b (degree j) := by
          intro a b hab u v huv hu
          subst hab
          cases eq_of_heq huv
          exact hu
        exact htr (h.link_eq j) (hlabel j) (hd j)
    rw [hmap, LinearMap.comp_apply,
      SplitLinkPresentation.permIsoMap_states_perm e h.link_eq pF pF' degree
        F.label F'.label hlabel hd',
      map_smul]

/-- **Geometrically conditioned signed ball-substitution law** (`KhovanovLasagnaLaws.graft`;
MWW Theorem 5.2, F l.207–210, 1294–1302): exterior shell compatibility is required only along
the actual geometric substitution `F.geometry.IsSubstAlong i G.geometry F'.geometry p`, and
produces the exact `Filling.graftPosition` Koszul sign. -/
theorem evaluate_signedSubst_along {ℓ incomingOuter incomingInner incomingGrafted : FramedLink}
    (F : BallFilling T.linkHomology ℓ) (i : Fin F.n)
    (G : BallFilling T.linkHomology (F.link i))
    (F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hsubst : F.SignedSubst T.linkGrade i G F' ε)
    (pOuter : T.SplitLinkPresentation F.link incomingOuter)
    (shellOuter : SphericalCobordism incomingOuter ℓ)
    (pInner : T.SplitLinkPresentation G.link incomingInner)
    (shellInner : SphericalCobordism incomingInner (F.link i))
    (pGrafted : T.SplitLinkPresentation F'.link incomingGrafted)
    (shellGrafted : SphericalCobordism incomingGrafted ℓ)
    (hv : evalFilling G (pInner.toReading (F := G.geometry) shellInner) = F.label i)
    (hcomp : ∀ {p : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n}
      (hs : F.geometry.IsSubstAlong i G.geometry F'.geometry p),
      T.cobordismMap shellGrafted =
        (T.cobordismMap shellOuter).comp
          (SplitLinkPresentation.substHomologyMap i p hs.link_eq
            pOuter pInner shellInner pGrafted)) :
    evalFilling F (pOuter.toReading (F := F.geometry) shellOuter) =
      ((ε : ℤ) : k) • evalFilling F' (pGrafted.toReading (F := F'.geometry) shellGrafted) := by
  have hv' : T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k G.label)) =
      F.label i := hv
  have hFlabel : insertAt T.linkHomology i (fun j : {j : Fin F.n // j ≠ i} => F.label j.val)
      (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k G.label))) = F.label := by
    rw [hv', insertAt_eq_update, Function.update_eq_self]
  change T.cobordismMap shellOuter (pOuter.states (PiTensorProduct.tprod k F.label)) =
    ((ε : ℤ) : k) •
      T.cobordismMap shellGrafted (pGrafted.states (PiTensorProduct.tprod k F'.label))
  cases hsubst with
  | ordered hord =>
    obtain ⟨p, hp, hsalong⟩ := hord
    have hgeom : F.geometry.IsSubstAlong i G.geometry F'.geometry p :=
      hsalong.mapLabels (fun _ _ => ())
    have hmap : T.cobordismMap shellGrafted =
        (T.cobordismMap shellOuter).comp
          (SplitLinkPresentation.substHomologyMap i p hsalong.link_eq
            pOuter pInner shellInner pGrafted) :=
      hcomp hgeom
    have hzLeft : ∀ j : {j : Fin F.n // j ≠ i},
        HEq (F'.label (p.symm (.inl j))) (F.label j.val) :=
      fun j => (Sigma.ext_iff.mp (hsalong.1 j).1).2
    have hzRight : ∀ a : Fin G.n, HEq (F'.label (p.symm (.inr a))) (G.label a) :=
      fun a => (Sigma.ext_iff.mp (hsalong.2.1 a).1).2
    rw [Units.val_one, Int.cast_one, one_smul, hmap, LinearMap.comp_apply,
      SplitLinkPresentation.states_subst_unsigned i p hp hsalong.link_eq pOuter pInner shellInner
        pGrafted (fun j => F.label j.val) G.label F'.label hzLeft hzRight,
      hFlabel]
  | homogeneous hsalong outer inner ho hi =>
    rename_i p
    have hgeom : F.geometry.IsSubstAlong i G.geometry F'.geometry p :=
      hsalong.mapLabels (fun _ _ => ())
    have hmap : T.cobordismMap shellGrafted =
        (T.cobordismMap shellOuter).comp
          (SplitLinkPresentation.substHomologyMap i p hsalong.link_eq
            pOuter pInner shellInner pGrafted) :=
      hcomp hgeom
    have hzLeft : ∀ j : {j : Fin F.n // j ≠ i},
        HEq (F'.label (p.symm (.inl j))) (F.label j.val) :=
      fun j => (Sigma.ext_iff.mp (hsalong.1 j).1).2
    have hzRight : ∀ a : Fin G.n, HEq (F'.label (p.symm (.inr a))) (G.label a) :=
      fun a => (Sigma.ext_iff.mp (hsalong.2.1 a).1).2
    let ε₀ : ℤˣ := Lasagna.SignedInputs.signOfPositions
      (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => outer j.val) inner)
      (Filling.graftPosition i) (Fin.val ∘ p.symm)
    have hsq : ((ε₀ : ℤ) : k) * ((ε₀ : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or ε₀ with hε | hε <;> rw [hε] <;> simp
    have hfwd :
        T.cobordismMap shellGrafted (pGrafted.states (PiTensorProduct.tprod k F'.label)) =
          ((ε₀ : ℤ) : k) •
            T.cobordismMap shellOuter (pOuter.states (PiTensorProduct.tprod k F.label)) := by
      rw [hmap, LinearMap.comp_apply,
        SplitLinkPresentation.states_subst i p hsalong.link_eq pOuter pInner shellInner pGrafted
          outer inner (fun j => F.label j.val) G.label F'.label hzLeft hzRight
          (fun j => ho j.val) hi,
        hFlabel, map_smul]
    have hmul := congrArg (((ε₀ : ℤ) : k) • ·) hfwd
    rw [smul_smul, hsq, one_smul] at hmul
    exact hmul.symm

end KhovanovBallReading

/-- Minimal geometric coherence hypotheses on a `SplitPresentationFamily` over a
`SphericalFunctoriality` that discharge all five `KhovanovLasagnaLaws`:

* For `n = 0` and `n = 1`, agreement with `nullaryPresentation` / `unaryPresentation` and
  `presentsBall` lets `SmallDiskMovieLaws` prove `empty_eval`, `radial`, `shell`, and the
  `n ≤ 1` cases of `isotopic` and `graft` from the supplied inputs.
* For `n ≥ 2`, exterior cobordism compatibility with `permIsoMap` and `substHomologyMap`
  discharges the multi-input `isotopic` and `graft` laws with exact Koszul signs
  (MWW Theorem 5.2; F l.199–210, 1287–1302). -/
structure SplitPresentationCoherence {T : FunctorialGl2Theory k}
    (F : SphericalFunctoriality T) (P : SplitPresentationFamily T) where
  /-- Nullary incoming link is the empty link. -/
  nullary_incoming : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ),
    B.n = 0 → P.incoming B = FramedLink.empty
  /-- Nullary split states send the empty pure tensor to the reduced vacuum class. -/
  nullary_states : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ), B.n = 0 →
    ∀ (x : ∀ i : Fin B.n, T.linkHomology (B.link i)),
      HEq ((P.pres B).states (PiTensorProduct.tprod k x))
        ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass)
  /-- Nullary exterior shell presents the nullary ball filling. -/
  nullary_presents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 0),
    (nullary_incoming B hn ▸ P.shell B).presentsBall
      (Filling.emptyBall (fun _ => Option (Fin B.n))) { B with label := fun i => some i }
  /-- Unary incoming link is the sole input link. -/
  unary_incoming : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1),
    P.incoming B = B.link ⟨0, by omega⟩
  /-- Unary split states extract the sole input label. -/
  unary_states : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1)
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i)),
    HEq ((P.pres B).states (PiTensorProduct.tprod k x)) (x ⟨0, by omega⟩)
  /-- Unary exterior shell presents the one-input ball filling via the radial ball. -/
  unary_presents : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (hn : B.n = 1),
    (unary_incoming B hn ▸ P.shell B).presentsBall
      ((SphericalCobordism.radial (B.link ⟨0, by omega⟩)).labelled
        (H := fun _ => Option (Fin B.n)) (some ⟨0, by omega⟩))
      { B with label := fun i => some i }
  /-- Multi-input (`n ≥ 2`) exterior cobordism compatibility with geometric ball isotopies. -/
  isotopy_compat : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
    ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
      (h : B.IsotopicAlong B' Φ e),
      T.cobordismMap (P.shell B) =
        (T.cobordismMap (P.shell B')).comp
          (SplitLinkPresentation.permIsoMap e h.link_eq (P.pres B) (P.pres B'))
  /-- Multi-input (`2 ≤ B.n ∨ 2 ≤ G.n`) exterior cobordism compatibility with ball grafting. -/
  graft_compat : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
    (G : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
    (2 ≤ B.n ∨ 2 ≤ G.n) → G.IsInUnitBall →
    ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
      (hs : B.IsSubstAlong i G B' p),
      T.cobordismMap (P.shell B') =
        (T.cobordismMap (P.shell B)).comp
          (SplitLinkPresentation.substHomologyMap i p hs.link_eq
            (P.pres B) (P.pres G) (P.shell G) (P.pres B'))

private theorem cobordismMap_cast_apply {T : FunctorialGl2Theory k} {src src' dst : FramedLink}
    (h : src = src') (S : SphericalCobordism src dst)
    (v : T.linkHomology src) (w : T.linkHomology src') (hvw : HEq v w) :
    T.cobordismMap S v = T.cobordismMap (h ▸ S) w := by
  subst h
  cases eq_of_heq hvw
  rfl

private theorem presentsBall_cast_src {n : ℕ} {src src' dst : FramedLink}
    (h : src = src') (c : SphericalCobordism src dst)
    {inner : BallFilling (fun _ => Option (Fin n)) src}
    {inner' : BallFilling (fun _ => Option (Fin n)) src'}
    (hinner : HEq inner inner')
    {target : BallFilling (fun _ => Option (Fin n)) dst}
    (hp : c.presentsBall inner target) :
    (h ▸ c).presentsBall inner' target := by
  subst h
  cases eq_of_heq hinner
  exact hp

namespace SplitPresentationCoherence

variable {T : FunctorialGl2Theory k} {F : SphericalFunctoriality T}
  {P : SplitPresentationFamily T} (C : SplitPresentationCoherence F P)

include C in
/-- On every nullary ball filling, split-presentation evaluation equals `SmallDiskMovieLaws`'s
`nullaryEval` (MWW l.1070–1087; F l.1294–1302). -/
theorem eval_eq_nullaryEval {ℓ : FramedLink} (G : BallFilling T.linkHomology ℓ) (hn : G.n = 0) :
    P.toBallReadings.eval G = KhovanovBallReading.nullaryEval T F.emptyDiagram G hn := by
  rw [P.toBallReadings_eval G]
  let hinc := C.nullary_incoming G.geometry hn
  let S : SphericalCobordism FramedLink.empty ℓ := hinc ▸ P.shell G.geometry
  have hcast :
      T.cobordismMap (P.shell G.geometry)
          ((P.pres G.geometry).states (PiTensorProduct.tprod k G.label)) =
        T.cobordismMap S ((T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass) :=
    cobordismMap_cast_apply hinc (P.shell G.geometry) _ _ (C.nullary_states G.geometry hn G.label)
  have heq := F.ofNullaryShell_evaluate_eq (B := G.geometry) hn
    (C.nullary_presents G.geometry hn)
    (ClosedDiskMovies.nullaryExteriorUnnormalized_presents G.geometry hn)
  exact hcast.trans
    ((KhovanovBallReading.ofNullaryShell_evaluate_tprod T hn S F.emptyDiagram G.label).symm.trans
      (LinearMap.congr_fun heq (PiTensorProduct.tprod k G.label)))

include C in
/-- On every one-input ball filling, split-presentation evaluation equals `SmallDiskMovieLaws`'s
`oneInputEval` (MWW l.1045–1087; F l.1294–1302). -/
theorem eval_eq_oneInputEval {ℓ : FramedLink} (G : BallFilling T.linkHomology ℓ) (hn : G.n = 1) :
    P.toBallReadings.eval G = KhovanovBallReading.oneInputEval T G hn := by
  rw [P.toBallReadings_eval G]
  have hgn : G.geometry.n = 1 := hn
  let hinc := C.unary_incoming G.geometry hgn
  let S : SphericalCobordism (G.geometry.link ⟨0, by omega⟩) ℓ := hinc ▸ P.shell G.geometry
  have hcast :
      T.cobordismMap (P.shell G.geometry)
          ((P.pres G.geometry).states (PiTensorProduct.tprod k G.label)) =
        T.cobordismMap S (G.label ⟨0, by omega⟩) :=
    cobordismMap_cast_apply hinc (P.shell G.geometry) _ _ (C.unary_states G.geometry hgn G.label)
  have heq := F.ofOneInputShell_evaluate_eq (B := G.geometry) hgn
    (C.unary_presents G.geometry hgn)
    (ClosedDiskMovies.oneInputExterior_presents G.geometry hgn)
  exact hcast.trans
    ((KhovanovBallReading.ofOneInputShell_evaluate_tprod T hgn S G.label).symm.trans
      (LinearMap.congr_fun heq (PiTensorProduct.tprod k G.label)))

include C in
/-- **Empty vacuum law** (`KhovanovLasagnaLaws.empty_eval`), discharged from
`SphericalFunctoriality.nullaryEval_emptyBall`. -/
theorem eval_emptyBall :
    P.toBallReadings.eval (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass :=
  (C.eval_eq_nullaryEval (Filling.emptyBall T.linkHomology) rfl).trans F.nullaryEval_emptyBall

include C in
/-- **One-input shell law** (`KhovanovLasagnaLaws.shell`), discharged from
`SphericalFunctoriality.oneInputEval_labelled`. -/
theorem eval_labelled {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ')
    (v : T.linkHomology ℓ) :
    P.toBallReadings.eval (S.labelled v) = T.cobordismMap S v :=
  (C.eval_eq_oneInputEval (S.labelled v) S.one).trans (F.oneInputEval_labelled S v)

include C in
/-- **Radial unit law** (`KhovanovLasagnaLaws.radial`), discharged from
`SphericalFunctoriality.oneInputEval_of_isRadial`. -/
theorem eval_isRadial {ℓ : FramedLink} (G : BallFilling T.linkHomology ℓ)
    (v : T.linkHomology ℓ) (h : G.IsRadial v) :
    P.toBallReadings.eval G = v :=
  (C.eval_eq_oneInputEval G h.1).trans (F.oneInputEval_of_isRadial G v h)

private theorem card_eq_of_signedIsotopy {ℓ : FramedLink}
    {G G' : BallFilling T.linkHomology ℓ} {ε : ℤˣ}
    (h : G.SignedIsotopy T.linkGrade G' ε) : G.n = G'.n := by
  cases h with
  | @ordered _ e _ _ =>
    simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  | @homogeneous _ e _ _ _ =>
    simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩

include C in
/-- **Signed isotopy law** (`KhovanovLasagnaLaws.isotopic`): uses `SmallDiskMovieLaws` for
`n ≤ 1` and `KhovanovBallReading.evaluate_signedIsotopy_along` for `n ≥ 2`. -/
theorem eval_signedIsotopy {ℓ : FramedLink} (G G' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (h : G.SignedIsotopy T.linkGrade G' ε) :
    P.toBallReadings.eval G = ((ε : ℤ) : k) • P.toBallReadings.eval G' := by
  have hcard : G.n = G'.n := card_eq_of_signedIsotopy h
  by_cases h2 : 2 ≤ G.n
  · rw [P.toBallReadings_eval_eq_evalFilling G, P.toBallReadings_eval_eq_evalFilling G']
    exact KhovanovBallReading.evaluate_signedIsotopy_along G G' h
      (P.pres G.geometry) (P.shell G.geometry) (P.pres G'.geometry) (P.shell G'.geometry)
      (fun hiso => C.isotopy_compat G.geometry G'.geometry h2 hiso)
  · by_cases h0 : G.n = 0
    · have h0' : G'.n = 0 := hcard.symm.trans h0
      rw [C.eval_eq_nullaryEval G h0, C.eval_eq_nullaryEval G' h0']
      exact F.nullaryEval_signedIsotopy G G' h0 h0' h
    · have h1 : G.n = 1 := by omega
      have h1' : G'.n = 1 := hcard.symm.trans h1
      rw [C.eval_eq_oneInputEval G h1, C.eval_eq_oneInputEval G' h1']
      exact F.oneInputEval_signedIsotopy G G' h1 h1' h

private theorem card_eq_of_signedSubst_one {ℓ : FramedLink}
    {G : BallFilling T.linkHomology ℓ} {i : Fin G.n}
    {G₀ : BallFilling T.linkHomology (G.link i)} {G' : BallFilling T.linkHomology ℓ} {ε : ℤˣ}
    (hnG : G.n = 1) (h : G.SignedSubst T.linkGrade i G₀ G' ε) : G'.n = G₀.n := by
  have hE : IsEmpty {j : Fin G.n // j ≠ i} :=
    ⟨fun j => j.property (Fin.ext (by have := j.val.isLt; have := i.isLt; omega))⟩
  cases h with
  | ordered hord =>
    obtain ⟨e, _, _⟩ := hord
    have hc := Fintype.card_eq.mpr ⟨e⟩
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_eq_zero, zero_add] at hc
    exact hc
  | @homogeneous e _ _ _ _ _ =>
    have hc := Fintype.card_eq.mpr ⟨e⟩
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_eq_zero, zero_add] at hc
    exact hc

include C in
/-- **Signed grafting law** (`KhovanovLasagnaLaws.graft`): uses `SmallDiskMovieLaws` for
`0 → 1` and `1 → 1`, and `KhovanovBallReading.evaluate_signedSubst_along` whenever
`2 ≤ G.n ∨ 2 ≤ G₀.n`. -/
theorem eval_signedSubst {ℓ : FramedLink} (G : BallFilling T.linkHomology ℓ) (i : Fin G.n)
    (G₀ : BallFilling T.linkHomology (G.link i)) (G' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hG₀ : G₀.IsInUnitBall) (h : G.SignedSubst T.linkGrade i G₀ G' ε)
    (hv : P.toBallReadings.eval G₀ = G.label i) :
    P.toBallReadings.eval G = ((ε : ℤ) : k) • P.toBallReadings.eval G' := by
  by_cases hmulti : 2 ≤ G.n ∨ 2 ≤ G₀.n
  · rw [P.toBallReadings_eval_eq_evalFilling G, P.toBallReadings_eval_eq_evalFilling G']
    rw [P.toBallReadings_eval_eq_evalFilling G₀] at hv
    exact KhovanovBallReading.evaluate_signedSubst_along G i G₀ G' h
      (P.pres G.geometry) (P.shell G.geometry) (P.pres G₀.geometry) (P.shell G₀.geometry)
      (P.pres G'.geometry) (P.shell G'.geometry) hv
      (fun hs => C.graft_compat G.geometry i G₀.geometry G'.geometry hmulti
        (hG₀.mapLabels (fun _ _ => ())) hs)
  · have hG_pos : 1 ≤ G.n := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
    have hG1 : G.n = 1 := by omega
    have hres_n : G'.n = G₀.n := card_eq_of_signedSubst_one hG1 h
    by_cases h0 : G₀.n = 0
    · have h0' : G'.n = 0 := hres_n.trans h0
      rw [C.eval_eq_nullaryEval G₀ h0] at hv
      rw [C.eval_eq_oneInputEval G hG1, C.eval_eq_nullaryEval G' h0']
      exact F.oneInputEval_signedSubst_nullary G hG1 i G₀ h0 G' h0' hG₀ h hv
    · have h1 : G₀.n = 1 := by omega
      have h1' : G'.n = 1 := hres_n.trans h1
      rw [C.eval_eq_oneInputEval G₀ h1] at hv
      rw [C.eval_eq_oneInputEval G hG1, C.eval_eq_oneInputEval G' h1']
      exact F.oneInputEval_signedSubst_oneInput G hG1 i G₀ h1 G' h1' hG₀ h hv

/-- Construct `SplitPresentationCoherence` for a `ClosedDiskMovies` with split presentations:
nullary incoming link and states come directly from `D.empty_inputs` and `D.empty_states`,
and both `nullary_presents` and `unary_presents` come from `D.presents`. -/
theorem ofClosedDiskMovies {T₀ : Gl2DiskTheory k} (D : ClosedDiskMovies T₀)
    (S : D.SplitPresentations) (F : SphericalFunctoriality D.signed)
    (inner_zero : HEq (D.inner (n := 0) Fin.elim0)
      (Filling.emptyBall (fun _ => Option (Fin 0))))
    (inputs_one : ∀ links : Fin 1 → FramedLink, D.inputs links = links 0)
    (pres_one : ∀ (links : Fin 1 → FramedLink) (x : ∀ i : Fin 1, D.signed.linkHomology (links i)),
      HEq ((S.pres links).states (PiTensorProduct.tprod k x)) (x 0))
    (inner_one : ∀ links : Fin 1 → FramedLink,
      HEq (D.inner links) (ClosedDiskMovies.oneInputInner links))
    (isotopy_compat : ∀ {ℓ : FramedLink} (B B' : BallFilling (fun _ => Unit) ℓ), 2 ≤ B.n →
      ∀ {Φ : TauCeti.Diffeotopy (𝓡 4) ∞ E4} {e : Fin B.n ≃ Fin B'.n}
        (h : B.IsotopicAlong B' Φ e),
        D.signed.cobordismMap (D.exterior B) =
          (D.signed.cobordismMap (D.exterior B')).comp
            (SplitLinkPresentation.permIsoMap e h.link_eq (S.pres B.link) (S.pres B'.link)))
    (graft_compat : ∀ {ℓ : FramedLink} (B : BallFilling (fun _ => Unit) ℓ) (i : Fin B.n)
      (G : BallFilling (fun _ => Unit) (B.link i)) (B' : BallFilling (fun _ => Unit) ℓ),
      (2 ≤ B.n ∨ 2 ≤ G.n) → G.IsInUnitBall →
      ∀ {p : Fin B'.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
        (hs : B.IsSubstAlong i G B' p),
        D.signed.cobordismMap (D.exterior B') =
          (D.signed.cobordismMap (D.exterior B)).comp
            (SplitLinkPresentation.substHomologyMap i p hs.link_eq
              (S.pres B.link) (S.pres G.link) (D.exterior G) (S.pres B'.link))) :
    SplitPresentationCoherence F S.toFamily where
  nullary_incoming B hn := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only at hn ⊢
    subst hn
    have hl : link = Fin.elim0 := funext fun i => i.elim0
    subst hl
    exact D.empty_inputs
  nullary_states B hn x := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only [ClosedDiskMovies.SplitPresentations.toFamily] at hn x ⊢
    subst hn
    have hl : link = Fin.elim0 := funext fun i => i.elim0
    subst hl
    have hx : x = fun i => Fin.elim0 i := funext fun i => i.elim0
    rw [hx, ← S.states_eq]
    exact D.empty_states
  nullary_presents B hn := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only [ClosedDiskMovies.SplitPresentations.toFamily] at hn ⊢
    subst hn
    have hl : link = Fin.elim0 := funext fun i => i.elim0
    subst hl
    exact presentsBall_cast_src _ _ inner_zero
      (D.presents ⟨0, chart, Fin.elim0, label, surface, hball, hdisj, hsurf, hcol, hend⟩)
  unary_incoming B hn := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only at hn ⊢
    subst hn
    exact inputs_one link
  unary_states B hn x := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only [ClosedDiskMovies.SplitPresentations.toFamily] at hn x ⊢
    subst hn
    exact pres_one link x
  unary_presents B hn := by
    rcases B with ⟨m, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
    dsimp only [ClosedDiskMovies.SplitPresentations.toFamily] at hn ⊢
    subst hn
    exact presentsBall_cast_src _ _ (inner_one link)
      (D.presents ⟨1, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩)
  isotopy_compat := isotopy_compat
  graft_compat := graft_compat

/-- When a unary `SplitLinkPresentation` is `T.unaryPresentation`, the `pres_one` hypothesis of
`ofClosedDiskMovies` holds automatically. -/
theorem unary_states_of_unaryPresentation (T : FunctorialGl2Theory k)
    (links : Fin 1 → FramedLink) {inc : FramedLink}
    (hinc : inc = links 0) (p : T.SplitLinkPresentation links inc)
    (hp : HEq p (T.unaryPresentation links))
    (x : ∀ i : Fin 1, T.linkHomology (links i)) :
    HEq (p.states (PiTensorProduct.tprod k x)) (x 0) := by
  subst hinc
  cases eq_of_heq hp
  exact heq_of_eq (T.unaryPresentation_states_tprod links x)

end SplitPresentationCoherence

/-- **Constructor of `KhovanovLasagnaLaws` from split-link presentations and `SmallDiskMovieLaws`**
(MWW Theorem 5.2; F l.199–210, 1287–1302). -/
theorem KhovanovLasagnaLaws.ofSplitPresentations {T : FunctorialGl2Theory k}
    {P : SplitPresentationFamily T} (F : SphericalFunctoriality T)
    (C : SplitPresentationCoherence F P) :
    KhovanovLasagnaLaws P.toBallReadings where
  isotopic := fun {_} G G' {_} h => C.eval_signedIsotopy G G' h
  radial := fun {_} G v h => C.eval_isRadial G v h
  graft := fun {_} G i G₀ G' {_} hG₀ h hv => C.eval_signedSubst G i G₀ G' hG₀ h hv
  shell := fun {_ _} S v => C.eval_labelled S v
  emptyDiagram := F.emptyDiagram
  empty_eval := C.eval_emptyBall

/-- **Signed Khovanov lasagna theory assembled from split presentations and `SmallDiskMovieLaws`**
(MWW Theorem 5.2; F l.1196–1206, 1287–1302). -/
def khovanovLasagnaTheoryOfSplitPresentations {T : FunctorialGl2Theory k}
    {P : SplitPresentationFamily T} (F : SphericalFunctoriality T)
    (C : SplitPresentationCoherence F P) : LasagnaTheory k :=
  khovanovLasagnaTheory P.toBallReadings (KhovanovLasagnaLaws.ofSplitPresentations F C)

section TheoryLemmas

variable {T : FunctorialGl2Theory k} {P : SplitPresentationFamily T}
  (F : SphericalFunctoriality T) (C : SplitPresentationCoherence F P)

theorem khovanovLasagnaTheoryOfSplitPresentations_ev {ℓ : FramedLink}
    (B : BallFilling T.linkHomology ℓ) :
    (khovanovLasagnaTheoryOfSplitPresentations F C).algebra.ev B =
      T.cobordismMap (P.shell B.geometry)
        ((P.pres B.geometry).states (PiTensorProduct.tprod k B.label)) :=
  P.toBallReadings_eval B

@[simp] theorem khovanovLasagnaTheoryOfSplitPresentations_emptyBall :
    (khovanovLasagnaTheoryOfSplitPresentations F C).algebra.ev
        (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum F.emptyDiagram).symm T.vacuumClass :=
  C.eval_emptyBall

@[simp] theorem khovanovLasagnaTheoryOfSplitPresentations_shell {ℓ ℓ' : FramedLink}
    (S : SphericalCobordism ℓ ℓ') :
    S.eval (khovanovLasagnaTheoryOfSplitPresentations F C).algebra = T.cobordismMap S :=
  khovanovLasagnaAlgebra_shell P.toBallReadings (KhovanovLasagnaLaws.ofSplitPresentations F C) S

@[simp] theorem khovanovLasagnaTheoryOfSplitPresentations_eval_labelled {ℓ ℓ' : FramedLink}
    (S : SphericalCobordism ℓ ℓ') (v : T.linkHomology ℓ) :
    (khovanovLasagnaTheoryOfSplitPresentations F C).algebra.ev (S.labelled v) =
      T.cobordismMap S v :=
  C.eval_labelled S v

end TheoryLemmas

end LasagnaLawsAssembly

/-! ### Part 3: Conditional `DerivedGluingTheory k` assembly (nodes C3 and C5a) -/

section DerivedGluingAssembly

variable {k : Type} [Field k]

/-- Assemble `KhovanovGluingInputs k` from a `ClosedDiskMovies` backed by
`SplitLinkPresentation`s, `SphericalFunctoriality`, and `SplitPresentationCoherence`,
discharging `states_grade`, `readings`, `laws`, and `represents` automatically. -/
def KhovanovGluingInputs.ofSplitPresentations
    (gl2 : Gl2DiskTheory k) (movies : ClosedDiskMovies gl2)
    (S : movies.SplitPresentations)
    (F : SphericalFunctoriality movies.signed)
    (C : SplitPresentationCoherence F S.toFamily)
    (round : ∀ {m}, Matching m → Matching m → FramedLink)
    (unknot_cone : (round Matching.oneArc Matching.oneArc).cone =
      {x | x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0})
    (unknot_frame : ∀ᶠ x in nhdsSet (round Matching.oneArc Matching.oneArc).cone,
      (round Matching.oneArc Matching.oneArc).f x = ‖x‖⁻¹ • (WithLp.toLp 2 ![x 2, x 3] : E2))
    (bend : ∀ {m} (a b : Matching m),
      ((gl2.disk m).Hom (gl2.web a) (gl2.web b)).H ≃ₗ[k] movies.signed.linkHomology (round a b))
    (roundShift : ∀ {m}, Matching m → Matching m → ℤ)
    (bend_grade : ∀ {m} (a b : Matching m) h q,
      (((gl2.disk m).Hom (gl2.web a) (gl2.web b)).Hdeg h q).map (bend a b).toLinearMap =
        (movies.signed.linkComplex (round a b)).Hdeg h (q + roundShift a b)) :
    KhovanovGluingInputs k where
  gl2 := gl2
  movies := movies
  round := round
  unknot_cone := unknot_cone
  unknot_frame := unknot_frame
  bend := bend
  roundShift := roundShift
  bend_grade := bend_grade
  states_grade := S.states_mem_grade
  readings := S.toBallReadings
  laws := KhovanovLasagnaLaws.ofSplitPresentations F C
  represents := S.represents_splitReading

namespace DerivedGluingTheory

/-- Direct assembly via `DerivedGluingTheory.ofKhovanov` from a `SplitPresentationFamily`,
`SphericalFunctoriality`, `SplitPresentationCoherence`, and a `SignedBallMarking`
(F Theorem 1.1, l.237–287, 1287–1302). -/
def ofKhovanovSplitPresentations {T : FunctorialGl2Theory.{0, 0, 0} k}
    (disks : CoherentDiskAlgebra k T.toGl2DiskTheory)
    (P : SplitPresentationFamily T)
    (F : SphericalFunctoriality T)
    (C : SplitPresentationCoherence F P)
    (marking : SignedBallMarking disks (khovanovLasagnaTheoryOfSplitPresentations F C)) :
    DerivedGluingTheory k :=
  DerivedGluingTheory.ofKhovanov disks P.toBallReadings
    (KhovanovLasagnaLaws.ofSplitPresentations F C) marking

/-- Conditional `DerivedGluingTheory k` assembly (nodes C3 and C5a; F Theorem 1.1,
l.237–287, 1272–1302): given `DiskBallEvaluator`, `SplitPresentations`,
`SphericalFunctoriality`, and `SplitPresentationCoherence`, combines
`DiskBallEvaluator.markingOfKhovanov`,
`KhovanovLasagnaLaws.ofSplitPresentations`, and `DerivedGluingTheory.ofKhovanov` into a single
constructor from a `DiskBallEvaluator` backed by `SplitLinkPresentation`s. -/
def ofDiskEvaluatorSplitPresentations {T : Gl2DiskTheory k}
    {disks : CoherentDiskAlgebra k T} (D : DiskBallEvaluator disks)
    (S : D.toClosedDiskMovies.SplitPresentations)
    (F : SphericalFunctoriality D.signed)
    (C : SplitPresentationCoherence F S.toFamily) :
    DerivedGluingTheory k where
  gl2 := T
  disks := disks
  lasagna := khovanovLasagnaTheoryOfSplitPresentations F C
  marking := D.markingOfKhovanov S.toBallReadings
    (KhovanovLasagnaLaws.ofSplitPresentations F C)
    S.states_mem_grade S.represents_splitReading

private theorem eq_ofKhovanov_of_eq {T : Gl2DiskTheory k} {T' : FunctorialGl2Theory.{0, 0, 0} k}
    (hT : T'.toGl2DiskTheory = T) (disks : CoherentDiskAlgebra k T)
    (R : KhovanovBallReadings T') (L : KhovanovLasagnaLaws R)
    (marking : SignedBallMarking disks (khovanovLasagnaTheory R L)) :
    ∃ (disks' : CoherentDiskAlgebra k T'.toGl2DiskTheory)
      (marking' : SignedBallMarking disks' (khovanovLasagnaTheory R L)),
      ({ gl2 := T
         disks := disks
         lasagna := khovanovLasagnaTheory R L
         marking := marking } : DerivedGluingTheory k) =
        DerivedGluingTheory.ofKhovanov disks' R L marking' := by
  subst hT
  exact ⟨disks, marking, rfl⟩

/-- `ofDiskEvaluatorSplitPresentations` coincides with `DerivedGluingTheory.ofKhovanov` after
identifying `T` with `D.signed.toGl2DiskTheory` along `D.disks_eq`. -/
theorem ofDiskEvaluatorSplitPresentations_eq_ofKhovanov {T : Gl2DiskTheory k}
    {disks : CoherentDiskAlgebra k T} (D : DiskBallEvaluator disks)
    (S : D.toClosedDiskMovies.SplitPresentations)
    (F : SphericalFunctoriality D.signed)
    (C : SplitPresentationCoherence F S.toFamily) :
    ∃ (disks' : CoherentDiskAlgebra k D.signed.toGl2DiskTheory)
      (marking' : SignedBallMarking disks' (khovanovLasagnaTheoryOfSplitPresentations F C)),
      ofDiskEvaluatorSplitPresentations D S F C =
        DerivedGluingTheory.ofKhovanov disks' S.toBallReadings
          (KhovanovLasagnaLaws.ofSplitPresentations F C) marking' :=
  eq_ofKhovanov_of_eq D.disks_eq disks S.toBallReadings
    (KhovanovLasagnaLaws.ofSplitPresentations F C)
    (D.markingOfKhovanov S.toBallReadings
      (KhovanovLasagnaLaws.ofSplitPresentations F C)
      S.states_mem_grade S.represents_splitReading)

section EvalTheorems

variable {T : Gl2DiskTheory k} {disks : CoherentDiskAlgebra k T}
  (D : DiskBallEvaluator disks) (S : D.toClosedDiskMovies.SplitPresentations)
  (F : SphericalFunctoriality D.signed) (C : SplitPresentationCoherence F S.toFamily)

@[simp] theorem ofDiskEvaluatorSplitPresentations_gl2 :
    (ofDiskEvaluatorSplitPresentations D S F C).gl2 = T :=
  rfl

@[simp] theorem ofDiskEvaluatorSplitPresentations_disks :
    (ofDiskEvaluatorSplitPresentations D S F C).disks = disks :=
  rfl

@[simp] theorem ofDiskEvaluatorSplitPresentations_lasagna :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna =
      khovanovLasagnaTheoryOfSplitPresentations F C :=
  rfl

@[simp] theorem ofDiskEvaluatorSplitPresentations_marking :
    (ofDiskEvaluatorSplitPresentations D S F C).marking =
      D.markingOfSplitPresentations S (KhovanovLasagnaLaws.ofSplitPresentations F C) :=
  rfl

theorem ofDiskEvaluatorSplitPresentations_eval {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B =
      D.signed.cobordismMap (D.exterior B.geometry)
        ((S.pres B.geometry.link).states (PiTensorProduct.tprod k B.label)) :=
  S.toFamily.toBallReadings_eval B

theorem ofDiskEvaluatorSplitPresentations_eval_eq_op {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B =
      D.toClosedDiskMovies.op B.geometry (⨂ₜ[k] i, B.label i) :=
  S.toBallReadings_eval_eq_op B

/-- Empty ball evaluation in the assembled derived gluing theory equals the reduced vacuum class. -/
theorem ofDiskEvaluatorSplitPresentations_eval_emptyBall :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev
        (Filling.emptyBall D.signed.linkHomology) =
      (D.signed.emptyLinkEquivVacuum F.emptyDiagram).symm D.signed.vacuumClass :=
  C.eval_emptyBall

/-- One-input shell evaluation in the assembled derived gluing theory equals
`D.signed.cobordismMap`. -/
theorem ofDiskEvaluatorSplitPresentations_shell {ℓ ℓ' : FramedLink}
    (c : SphericalCobordism ℓ ℓ') :
    c.eval (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra =
      D.signed.cobordismMap c :=
  khovanovLasagnaTheoryOfSplitPresentations_shell F C c

theorem ofDiskEvaluatorSplitPresentations_eval_labelled {ℓ ℓ' : FramedLink}
    (c : SphericalCobordism ℓ ℓ') (v : D.signed.linkHomology ℓ) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev (c.labelled v) =
      D.signed.cobordismMap c v :=
  C.eval_labelled c v

/-- Radial filling evaluation in the assembled derived gluing theory recovers the input label. -/
theorem ofDiskEvaluatorSplitPresentations_radial {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) (v : D.signed.linkHomology ℓ)
    (h : B.IsRadial v) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B = v :=
  C.eval_isRadial B v h

/-- Signed isotopy law in the assembled derived gluing theory. -/
theorem ofDiskEvaluatorSplitPresentations_isotopic {ℓ : FramedLink}
    (B B' : BallFilling D.signed.linkHomology ℓ) {ε : ℤˣ}
    (h : B.SignedIsotopy D.signed.linkGrade B' ε) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B =
      ((ε : ℤ) : k) • (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B' :=
  C.eval_signedIsotopy B B' h

/-- Signed ball-substitution (graft) law in the assembled derived gluing theory. -/
theorem ofDiskEvaluatorSplitPresentations_graft {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) (i : Fin B.n)
    (B₀ : BallFilling D.signed.linkHomology (B.link i))
    (B' : BallFilling D.signed.linkHomology ℓ) {ε : ℤˣ}
    (hB₀ : B₀.IsInUnitBall) (h : B.SignedSubst D.signed.linkGrade i B₀ B' ε)
    (hv : (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B₀ = B.label i) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B =
      ((ε : ℤ) : k) • (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B' :=
  C.eval_signedSubst B i B₀ B' hB₀ h hv

/-- Permutation reindexing law (`SignedBallMarking.reindex_ball`) in the assembled derived
gluing theory. -/
theorem ofDiskEvaluatorSplitPresentations_reindex_ball {ℓ : FramedLink}
    (B : BallFilling D.signed.linkHomology ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i, B.label i ∈ (D.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) •
        (ofDiskEvaluatorSplitPresentations D S F C).lasagna.algebra.ev B :=
  (ofDiskEvaluatorSplitPresentations D S F C).marking.reindex_ball B e h q homogeneous

end EvalTheorems

end DerivedGluingTheory

end DerivedGluingAssembly

end ExoticS4
