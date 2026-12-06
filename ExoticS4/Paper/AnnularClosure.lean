/-
Paper X, Section 4: the annular category as the Hochschild coend of the disk categories.
-/
module

public import ExoticS4.Paper.Annular
public import ExoticS4.Lib.Strict.TraceMap

/-!
# The annular category and the local theory

Cutting the two parallel core objects across a meridional disk gives identity bands.
The diagonal disk bimodule therefore computes their Hom by the full normalized
Hochschild complex (X l.1752–1765; F l.262–266). The input disk in this description
has the signed boundary obtained by bending the source and target feet. Incompatible
winding sectors have zero Hom cohomology. For compatible feet the comparison below
uses the alternating matching disk of the local theory.
-/

@[expose] public noncomputable section

namespace ExoticS4

open TensorProduct Strict

variable {k : Type} [Field k]

/-- The signed winding of the parallel blue cores, with positive cores indexed by `true`
(X l.3863–3866). -/
def coreWinding (P : List Bool) : ℤ :=
  (P.map fun sign => if sign then (1 : ℤ) else -1).sum

/-- **Claim 4.0** (node II.1; X l.1752–1765), for a specified local disk theory.
The comparison is oriented by gluing: a Hochschild chain gives an annular arrow.
This specifies its bidegree and includes every cyclic bar length. -/
structure AnnularComparison (T : Gl2DiskTheory k) (A : AnnularTheory k) where
  /-- Gluing at a meridional cut after identifying the bent, signed boundary with
  the alternating disk by transverse braiding (X l.3982–3993). -/
  glue : ∀ (P Q : List Bool) (m : ℕ), P.length + Q.length = 2 * m →
    coreWinding P = coreWinding Q →
    GComplex.Hom (Trace.complex (Bimodule.diagonal (T.disk m))) (A.Ann.Hom (A.core P) (A.core Q))
  /-- The full self-gluing formula. -/
  glue_quasiIso : ∀ P Q m hm hw, (glue P Q m hm hw).QuasiIso
  /-- There are no arrows between incompatible signed windings (X l.1765, 3863–3866). -/
  incompatible : ∀ P Q, coreWinding P ≠ coreWinding Q →
    Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H
  /-- In homological degree zero the closures of the bare matchings span (X l.1758–1765). -/
  closure_span : ∀ (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (q : ℤ),
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 q ≤
      ⨆ a : Matching m, (((T.disk m).Hom (T.web a) (T.web a)).Hdeg 0 q).map
        ((glue P Q m hm hw).comp
          (Trace.insertZeroHom (Bimodule.diagonal (T.disk m)) (T.web a))).mapH

namespace AnnularComparison

variable {T : Gl2DiskTheory k} {A : AnnularTheory k} (C : AnnularComparison T A)

/-- Closing a disk endomorphism inserts it at bar length zero before gluing
(X l.1755–1760; F l.266). -/
def closure (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (a : (T.disk m).Obj) :
    GComplex.Hom ((T.disk m).Hom a a) (A.Ann.Hom (A.core P) (A.core Q)) :=
  (C.glue P Q m hm hw).comp (Trace.insertZeroHom (Bimodule.diagonal (T.disk m)) a)

/-- The length-one cyclic boundary identifies the closures of the two composites
of closed degree-zero arrows (X l.1755–1760). -/
theorem closure_trace (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (a b : (T.disk m).Obj) (q q' : ℤ)
    (f : ((T.disk m).Hom a b).V) (g : ((T.disk m).Hom b a).V)
    (hf : f ∈ ((T.disk m).Hom a b).deg 0 q) (hg : g ∈ ((T.disk m).Hom b a).deg 0 q')
    (hdf : ((T.disk m).Hom a b).d f = 0) (hdg : ((T.disk m).Hom b a).d g = 0) :
    ∃ z, (C.closure P Q m hm hw a).f (((T.disk m).comp a b a).f (g ⊗ₜ f)) -
        (C.closure P Q m hm hw b).f (((T.disk m).comp b a b).f (f ⊗ₜ g)) =
      (A.Ann.Hom (A.core P) (A.core Q)).d z := by
  refine ⟨(C.glue P Q m hm hw).f
    (Trace.insertOne (Bimodule.diagonal (T.disk m)) a b g f), ?_⟩
  refine Eq.trans ?_ ((C.glue P Q m hm hw).comm_apply _)
  have hd := Trace.complex_d_insertOne_of_closed (Bimodule.diagonal (T.disk m)) a b hg hf hdg hdf
  have commutator := congrArg (C.glue P Q m hm hw).f hd.symm
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at commutator
  exact (map_sub (C.glue P Q m hm hw).f _ _).symm.trans commutator

end AnnularComparison

/-- **Construct node C9** (X, Sections 4 and 7): a single geometric gluing and
annular theory supplies both the annular realization and the meridional cut comparison.
The existential quantifier permits constructing the signed disk data and this comparison
together (F l.237–266). -/
theorem exists_annularComparison (k : Type) [Field k] [CharZero k] :
    ∃ (G : DerivedGluingTheory k) (A : AnnularTheory k), Nonempty (AnnularComparison G.gl2 A) := by
  -- The conditional constructor is SignedPowerExcision.exists_annularComparison_of_signedCut
  -- in AnnularComparisonAssembly. The geometric cut, placement and radial inputs remain open.
  sorry

/-- The standalone annular existence assertion follows by forgetting the disk cut of
the same construction (X, Sections 4 and 7). -/
theorem exists_annularTheory (k : Type) [Field k] [CharZero k] :
    Nonempty (AnnularTheory k) :=
  let ⟨_, A, _⟩ := exists_annularComparison k
  ⟨A⟩

end ExoticS4
