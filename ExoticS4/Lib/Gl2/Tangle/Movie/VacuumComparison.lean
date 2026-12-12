/- The zero-endpoint disk category and the reduced foam vacuum (F l.1196–1206, 1287–1298). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Homological.DGCat.ScalarFunctor
public import ExoticS4.Lib.Interfaces.Gl2Movie

/-!
# The vacuum comparison of the arc disk model

`FunctorialGl2Theory` asks for a dg functor from the zero-endpoint disk category to the full
reduced endomorphism category of the empty foam diagram which is a quasi-equivalence on
morphisms (fields `vacuumComparison`, `vacuum_fullyFaithful`). For the arc model of
`exists_gl2DiskTheory` both sides are scalar: with no endpoints there is no circle, and
Lemma F:2.2 (F l.1201–1206) gives the ground field in bidegree `(0, 0)`.

* `Arc₀.finrank_hom_of_isEmpty`: over an empty set of points every `Hom₀` is a line;
* `Arc₀.isScalar_pullback`: the arc dg category on a subsingleton family over an empty set of
  points is scalar;
* `vacuum_cls_span`, `vacuum_cls_ne_zero`: the cohomology of the reduced endomorphisms of the
  foam vacuum is the line spanned by the nonzero identity class;
* `arcVacuumComparison`, `arcVacuumComparison_isQuasiFullyFaithful`: the comparison for the
  noncrossing matchings of zero points.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2

open CategoryTheory Equiv

namespace Arc₀

variable {O : Type} [Fintype O] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- With no points there is no circle: every `Hom₀` is a line (Lemma F:2.2, F l.1201–1206). -/
theorem finrank_hom_of_isEmpty [IsEmpty O] (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    Module.finrank k ((reduce P k O).obj a ⟶ (reduce P k O).obj b) = 1 := by
  classical
  rw [Module.finrank_eq_card_basis (dotted₀Basis hT a b), Fintype.card_finset,
    Fintype.card_eq_zero, pow_zero]

/-- The identity of an object of the reduced arc category over no points is not zero. -/
theorem id_ne_zero_of_isEmpty [IsEmpty O] (hT : Transcendental k P.teeVal) (a : Arc P k O) :
    𝟙 ((reduce P k O).obj a) ≠ 0 := by
  intro h0
  have hall : ∀ f : (reduce P k O).obj a ⟶ (reduce P k O).obj a, f = 0 := fun f => by
    rw [← Category.comp_id f, h0, Limits.comp_zero]
  have hsub : Subsingleton ((reduce P k O).obj a ⟶ (reduce P k O).obj a) :=
    ⟨fun f g => (hall f).trans (hall g).symm⟩
  have := finrank_hom_of_isEmpty hT a a
  rw [Module.finrank_zero_of_subsingleton] at this
  exact zero_ne_one this

/-- Every endomorphism over no points is a multiple of the identity. -/
theorem exists_smul_id_of_isEmpty [IsEmpty O] (hT : Transcendental k P.teeVal) (a : Arc P k O)
    (f : (reduce P k O).obj a ⟶ (reduce P k O).obj a) :
    ∃ c : k, f = c • 𝟙 ((reduce P k O).obj a) := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (id_ne_zero_of_isEmpty hT a)).mp
    (finrank_hom_of_isEmpty hT a a) f
  exact ⟨c, hc.symm⟩

/-- **The arc dg category over no points is scalar** on every family indexed by a
subsingleton (F l.1196–1206). -/
theorem isScalar_pullback [IsEmpty O] (hT : Transcendental k P.teeVal) {X : Type}
    [Subsingleton X] (F : X → Arc P k O) : ((dgCat hT).pullback F).IsScalar where
  subsingleton := (inferInstance : Subsingleton X)
  span x f := exists_smul_id_of_isEmpty hT (F x) f
  id_ne x := id_ne_zero_of_isEmpty hT (F x)
  d_zero _ := rfl

end Arc₀

namespace Tangle

open MatchingModel

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]
  (P : Pigments R)

/-- The arc object over no points. -/
def emptyArc : Arc P k Empty := ⟨1⟩

/-- The matching complex of the arc object over no points is the foam vacuum. -/
theorem matchingCx_emptyArc :
    matchingCx P (emptyArc (k := k) P) = Diagram.vacuum (P := P) (k := k) := rfl

/-- The full reduced endomorphism dg category of the foam vacuum (F l.1287–1298). -/
abbrev vacuumDG : DGCat k :=
  FoamCat.Reduced.dgCatOn fun _ : Unit => Diagram.vacuum (P := P) (k := k)

/-- The reduced endomorphisms of the foam vacuum have zero differential. -/
theorem vacuum_d_zero :
    (FoamCat.Reduced.homComplex (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum).d = 0 :=
  hom_d_zero P (emptyArc P) (emptyArc P)

variable {P}

/-- Every reduced endomorphism of the foam vacuum is a multiple of the identity
(Lemma F:2.2 with no circle, F l.1201–1206). -/
theorem vacuum_span (hT : Transcendental k P.teeVal)
    (x : (FoamCat.Reduced.homComplex (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum).V) :
    ∃ c : k, x = c • FoamCat.Reduced.homId (Diagram.vacuum (P := P) (k := k)) := by
  obtain ⟨c, hc⟩ := Arc₀.exists_smul_id_of_isEmpty hT (emptyArc P)
    (homEquiv P hT (emptyArc P) (emptyArc P) x)
  refine ⟨c, (homEquiv P hT (emptyArc P) (emptyArc P)).injective ?_⟩
  exact hc.trans ((congrArg (c • ·) (homEquiv_id P hT (emptyArc P)).symm).trans
    ((homEquiv P hT (emptyArc P) (emptyArc P)).map_smul c
      (FoamCat.Reduced.homId (matchingCx P (emptyArc P)))).symm)

/-- The reduced identity of the foam vacuum is not zero. -/
theorem vacuum_id_ne_zero (hT : Transcendental k P.teeVal) :
    FoamCat.Reduced.homId (Diagram.vacuum (P := P) (k := k)) ≠ 0 := fun h =>
  Arc₀.id_ne_zero_of_isEmpty hT (emptyArc P)
    ((homEquiv_id P hT (emptyArc P)).symm.trans ((congrArg _ h).trans (map_zero _)))

/-- The cohomology of the reduced endomorphisms of the foam vacuum is spanned by the class
of the identity. -/
theorem vacuum_cls_span (hT : Transcendental k P.teeVal)
    (ξ : ((vacuumDG (k := k) P).Hom () ()).H) :
    ∃ c : k, ξ = c • ((vacuumDG (k := k) P).Hom () ()).cls ((vacuumDG P).id ())
      ((vacuumDG P).id_closed ()) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  obtain ⟨c, rfl⟩ := vacuum_span hT x
  exact ⟨c, rfl⟩

/-- The class of the identity of the foam vacuum is not zero. -/
theorem vacuum_cls_ne_zero (hT : Transcendental k P.teeVal) :
    ((vacuumDG (k := k) P).Hom () ()).cls ((vacuumDG P).id ()) ((vacuumDG P).id_closed ()) ≠
      0 := by
  intro h
  obtain ⟨y, hy⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp h
  rw [show ((vacuumDG (k := k) P).Hom () ()).d = 0 from vacuum_d_zero P,
    LinearMap.zero_apply] at hy
  exact vacuum_id_ne_zero hT hy.symm

/-- **The vacuum comparison** of an arc dg category over no points (fields
`vacuumComparison` of `FunctorialGl2Theory`; F l.1196–1206, 1287–1298). -/
def arcVacuumComparison {O : Type} [Fintype O] [IsEmpty O] (hT : Transcendental k P.teeVal)
    {X : Type} [Subsingleton X] (F : X → Arc P k O) :
    DGCat.DGFunctor ((Arc₀.dgCat hT).pullback F) (vacuumDG P) :=
  (Arc₀.isScalar_pullback hT F).functor (vacuumDG P) ()

/-- The vacuum comparison is a quasi-equivalence on morphisms. -/
theorem arcVacuumComparison_isQuasiFullyFaithful {O : Type} [Fintype O] [IsEmpty O]
    (hT : Transcendental k P.teeVal) {X : Type} [Subsingleton X] (F : X → Arc P k O) :
    (arcVacuumComparison hT F).IsQuasiFullyFaithful :=
  (Arc₀.isScalar_pullback hT F).functor_isQuasiFullyFaithful (vacuumDG P) ()
    (vacuum_cls_span hT) (vacuum_cls_ne_zero hT)

end Tangle

end ExoticS4.Gl2

namespace ExoticS4

open Gl2 Gl2.Tangle

instance : Subsingleton (Matching 0) :=
  ⟨fun a b => by
    obtain ⟨σ, _, _, _⟩ := a
    obtain ⟨τ, _, _, _⟩ := b
    congr
    exact Equiv.ext fun i => i.elim0⟩

instance : IsEmpty (Matching.Evens 0) := ⟨fun i => i.val.elim0⟩

variable {R : Type} [CommRing R] [Invertible (2 : R)] {k : Type} [Field k] [Algebra k R]

/-- **The arc disk theory of a system of pigments** (nodes F.1, F.2; F l.1181–1247): the
construction of `exists_gl2DiskTheory` as data, for any pigments with transcendental `T`. -/
def Gl2DiskTheory.arc (P : Pigments R) (hT : Transcendental k P.teeVal) : Gl2DiskTheory k where
  disk m := (Arc₀.dgCat (O := Matching.Evens m) hT).pullback
    fun a : Matching m => Matching.toArc P k (Classical.choice ⟨a⟩) a
  web a := a
  hom_h _ _ _ _ q hh := Arc₀.homComplex_Hdeg_of_ne hT _ _ hh q
  hom_finite _ _ _ q := Module.Finite.equiv (Arc₀.homDegEquivHdeg hT _ _ q)
  hom_rank _ a b q :=
    (Arc₀.homDegEquivHdeg hT _ _ q).finrank_eq.symm.trans
      (Matching.finrank_homDeg_toArc a b P k hT (Classical.choice ⟨a⟩) q)
  generate _ := DGCat.generates_of_forall_mem _ fun c => ⟨c, rfl⟩

/-- The vacuum comparison of the arc disk theory (F l.1196–1206, 1287–1298). -/
def Gl2DiskTheory.arcVacuumComparison (P : Pigments R) (hT : Transcendental k P.teeVal) :
    DGCat.DGFunctor ((Gl2DiskTheory.arc P hT).disk 0) (vacuumDG (k := k) P) :=
  Gl2.Tangle.arcVacuumComparison hT _

theorem Gl2DiskTheory.arcVacuumComparison_isQuasiFullyFaithful (P : Pigments R)
    (hT : Transcendental k P.teeVal) :
    (Gl2DiskTheory.arcVacuumComparison P hT).IsQuasiFullyFaithful :=
  Gl2.Tangle.arcVacuumComparison_isQuasiFullyFaithful hT _

universe u v w

/-- **The movie extension of the arc disk theory from its geometric and signed inputs**
(C1.movie, F l.1272–1302). The disk theory, its pigments and the vacuum comparison are
constructed; the arguments are the local templates, the spherical movie geometry GM.1–GM.4 and
the signed comparisons K.4, K.7. -/
def FunctorialGl2Theory.ofArc (P : Pigments R) (hT : Transcendental k P.teeVal)
    {Label : Type} (templates : Movie.LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : Movie.DiagramBoundary Empty)
    (realizesLink : Movie.SphericalLinkRealization P k closedBoundary)
    (spherical : Movie.SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : Movie.SignedSphericalMovies spherical) :
    FunctorialGl2Theory.{u, v, w} k where
  toGl2DiskTheory := Gl2DiskTheory.arc P hT
  R := R
  pigments := P
  tee_transcendental := hT
  vacuumComparison := Gl2DiskTheory.arcVacuumComparison P hT
  vacuum_fullyFaithful := Gl2DiskTheory.arcVacuumComparison_isQuasiFullyFaithful P hT
  Label := Label
  templates := templates
  closedBoundary := closedBoundary
  realizesLink := realizesLink
  spherical := spherical
  signedMovies := signedMovies

@[simp] theorem FunctorialGl2Theory.ofArc_toGl2DiskTheory (P : Pigments R)
    (hT : Transcendental k P.teeVal) {Label : Type}
    (templates : Movie.LocalTemplates.{0, 0, 0, u, v, w} P k Label)
    (closedBoundary : Movie.DiagramBoundary Empty)
    (realizesLink : Movie.SphericalLinkRealization P k closedBoundary)
    (spherical : Movie.SphericalMovieGeometry templates closedBoundary realizesLink)
    (signedMovies : Movie.SignedSphericalMovies spherical) :
    (FunctorialGl2Theory.ofArc P hT templates closedBoundary realizesLink spherical
      signedMovies).toGl2DiskTheory = Gl2DiskTheory.arc P hT := rfl

/-- **The algebraic fields of `FunctorialGl2Theory` exist** (C1.movie; F l.1181–1247,
1287–1298): a disk theory, pigments with transcendental `T` over a ring in which `2` is
invertible, and a quasi-fully-faithful comparison of the zero-endpoint disk with the reduced
endomorphisms of the foam vacuum. The remaining fields of `FunctorialGl2Theory` are the
geometric templates, the spherical movie geometry GM.1–GM.4 and the signed comparisons
K.4, K.7. -/
theorem exists_gl2DiskTheory_vacuumComparison (k : Type) [Field k] [CharZero k] :
    ∃ (T : Gl2DiskTheory k) (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (_ : Invertible (2 : R)) (P : Pigments R), Transcendental k P.teeVal ∧
      ∃ F : DGCat.DGFunctor (T.disk 0) (vacuumDG (k := k) P), F.IsQuasiFullyFaithful := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : AlgebraicClosure k, i ^ 2 = -1 :=
    IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)
  have : Invertible (2 : AlgebraicClosure k) := invertibleOfNonzero two_ne_zero
  let inv2 : Invertible (2 : LaurentPolynomial (AlgebraicClosure k)) :=
    (Invertible.map (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).copy _
      (map_ofNat (LaurentPolynomial.C (R := AlgebraicClosure k)) 2).symm
  have hT : Transcendental k (Pigments.laurent i hi).teeVal :=
    Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective
  exact ⟨Gl2DiskTheory.arc (Pigments.laurent i hi) hT, _, inferInstance, inferInstance, inv2,
    Pigments.laurent i hi, hT, Gl2DiskTheory.arcVacuumComparison _ hT,
    Gl2DiskTheory.arcVacuumComparison_isQuasiFullyFaithful _ hT⟩

end ExoticS4
