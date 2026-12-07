module

public import ExoticS4.Paper.Handles.BoundaryDensity
public import ExoticS4.Paper.Handles.CuffClosureLifts
public import ExoticS4.Paper.Handles.CuffCongruence
public import ExoticS4.Lib.ArcGroup.RationalProjectiveAction
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected

/-!
# The rational cuff coefficient from projective matrix kernels

On a geometric fiber, the reduced closure of the two placed cuff matrices must
contain each successive projective reduction kernel (X 5620–5637). We pass this
condition through the conjugation presentation of the jet group and apply it to
the simultaneous difference on the degree-two annular defect (X 5638–5644).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups Polynomial PowerSeries

namespace ExoticS4.Handles

open ArcGroup Annular.DefectRealization

variable {k : Type} [Field k]

local notation "H" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "J" => jetHopfAlgebra k H
local notation "R[" n "]" => AdjoinRoot (Polynomial.X ^ n : k[X])
local notation "P[" n "]" => PGL(Fin 2, R[n])
local notation "Arc" => PGL(Fin 2, k⟦X⟧)

/-- Convert a projective cuff matrix over the truncated polynomial ring to a
point of the represented jet group. -/
def cuffMatrixJetPoint (n : ℕ) : P[n] →* WithConv (J n →ₐ[k] k) :=
  (jetPointsMulEquiv k H k n).symm.toMonoidHom.comp (projectiveMatrixPoint k _)

/-- The conjugation presentation is bijective over each positive jet ring. -/
theorem cuffMatrixJetPoint_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (cuffMatrixJetPoint (k := k) n) :=
  (jetPointsMulEquiv k H k n).symm.bijective.comp (projectiveMatrixPoint_bijective k _)

/-- Projective matrix reduction modulo one lower power of the cuff parameter. -/
abbrev cuffMatrixReduction (n : ℕ) : P[n + 1] →* P[n] :=
  ProjGenLinGroup.map (n := Fin 2) (cuffTruncation k n).toRingHom

/-- One-step reduction of cuff matrices is the represented projective reduction. -/
theorem cuffMatrixJetPoint_truncate (n : ℕ) (g : P[n + 1]) :
    BialgHom.mapDomain (jetTruncation k H n) (cuffMatrixJetPoint (n + 1) g) =
      cuffMatrixJetPoint n (cuffMatrixReduction (k := k) n g) := by
  apply (jetPointsMulEquiv k H k n).injective
  simp only [jetPointsMulEquiv_mapDomain_jetTruncation, cuffMatrixJetPoint, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact mapValue_projectiveMatrixPoint k ((cuffTruncation k n).restrictScalars k) g

/-- The rational arc-group point attached to a placed cuff matrix. -/
def cuffMatrixArcPoint : Arc →* CuffPoint k :=
  (positiveLoopPointsMulEquiv k H k).symm.toMonoidHom.comp (projectiveMatrixPoint k _)

private theorem cuffMatrixJetPoint_project (n : ℕ) (a : Arc) :
    cuffMatrixJetPoint n (projectiveJet k n a) = jetProjection k H k n
      (projectiveMatrixPoint k _ a) := by
  apply (jetPointsMulEquiv k H k n).injective
  simp only [jetPointsMulEquiv_jetProjection, cuffMatrixJetPoint, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact (mapValue_projectiveMatrixPoint k _ a).symm

private theorem cuffJet_matrixArcPoint (n : ℕ) (a : Arc) :
    cuffJet n (cuffMatrixArcPoint a) = cuffMatrixJetPoint n (projectiveJet k n a) := by
  rw [cuffMatrixJetPoint_project]
  exact mapDomain_of_positiveLoopPointsMulEquiv_symm (projectiveMatrixPoint k _ a) n

/-- The two cuff matrices generate this subgroup of represented jet points. -/
def cuffMatrixJetPair (n : ℕ) (a b : Arc) : Subgroup (WithConv (J n →ₐ[k] k)) :=
  Subgroup.closure {cuffMatrixJetPoint n (projectiveJet k n a),
    cuffMatrixJetPoint n (projectiveJet k n b)}

/-- The matrix cuff pair gives the represented subgroup obtained by jet projection. -/
theorem cuffMatrixJetPair_eq (n : ℕ) (a b : Arc) :
    cuffMatrixJetPair n a b = Subgroup.closure
      {jetProjection k H k n (projectiveMatrixPoint k _ a),
       jetProjection k H k n (projectiveMatrixPoint k _ b)} := by
  unfold cuffMatrixJetPair
  rw [cuffMatrixJetPoint_project n a, cuffMatrixJetPoint_project n b]

/-- From constant density and successive projective matrix kernels in the
reduced cuff closure, obtain separation on the whole rational arc algebra. -/
theorem cuffPairDense_of_matrixKernels [IsAlgClosed k] (a b : Arc)
    (constant : ∀ x : J 1, (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (kernel : ∀ (n : ℕ) (g : P[n + 2]), cuffMatrixReduction (k := k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0) :
    CuffPairDense (cuffMatrixArcPoint a).ofConv (cuffMatrixArcPoint b).ofConv := by
  have hd := cuffJetPairDensity_of_kernels (projectiveMatrixPoint k _ a)
    (projectiveMatrixPoint k _ b)
  have hpos : ∀ n, ∀ x : J (n + 1),
      (∀ g ∈ cuffMatrixJetPair (n + 1) a b, g.ofConv x = 0) → x = 0 := by
    intro n
    rw [cuffMatrixJetPair_eq (n + 1) a b]
    apply hd
    · rwa [← cuffMatrixJetPair_eq 1 a b]
    · intro n q hq
      obtain ⟨g, rfl⟩ := (cuffMatrixJetPoint_bijective (n + 2)).surjective q
      rw [cuffMatrixJetPoint_truncate, ← map_one (cuffMatrixJetPoint (k := k) (n + 1))] at hq
      rw [← cuffMatrixJetPair_eq (n + 2) a b]
      exact kernel n g ((cuffMatrixJetPoint_bijective (n + 1)).injective hq)
  intro f hf
  obtain ⟨⟨n, x⟩, rfl⟩ := Quotient.mk_surjective f
  let inc := DirectLimit.Bialgebra.of J (BialgHom.natLERec (jetTruncation k H))
  have hinc : inc (n + 1) (jetTruncation k H n x) = inc n x := by
    simpa only [BialgHom.comp_apply, BialgHom.natLERec_self_succ] using DFunLike.congr_fun
      (DirectLimit.Bialgebra.of_comp (BialgHom.natLERec (jetTruncation k H)) n.le_succ) x
  rw [← DirectLimit.Bialgebra.of_apply (f := BialgHom.natLERec (jetTruncation k H)) n x]
  change inc n x = 0
  rw [← hinc]
  suffices hx : jetTruncation k H n x = 0 by rw [hx, map_zero]
  apply hpos n
  intro g hg
  have himage : g ∈ (Subgroup.closure ({cuffMatrixArcPoint a, cuffMatrixArcPoint b} :
      Set (CuffPoint k))).map (cuffJet (n + 1)) := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      cuffJet_matrixArcPoint, cuffJet_matrixArcPoint]
    exact hg
  obtain ⟨p, hp, rfl⟩ := himage
  rw [cuffJet, BialgHom.mapDomain_apply_apply]
  change p.ofConv (inc (n + 1) (jetTruncation k H n x)) = 0
  rw [hinc]
  simpa only [inc, DirectLimit.Bialgebra.of_apply] using hf p hp

/-- The simultaneous cuff difference splits on a rational coefficient stage
of the degree-two defect, assuming vanishing of the defect invariants and the
matrix-kernel and constant-density conditions on the placed cuff pair. -/
theorem cuff_split_of_matrixKernels [IsAlgClosed k] {C : DGCat k} {one : C.Obj}
    (D : Annular.DefectRealization C one) (invariants : D.InvariantsVanish)
    (W : ComoduleCat k (PGL2Arc k)) (ι : W ⟶ D.cuffCoefficient) (hι : Function.Injective ι)
    (a b : Arc)
    (constant : ∀ x : J 1, (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (kernel : ∀ (n : ℕ) (g : P[n + 2]), cuffMatrixReduction (k := k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0) :
    ∃ r : W × W →ₗ[k] W, ∀ x : W, r
      (cuffHolonomy W (cuffMatrixArcPoint a).ofConv x - x,
       cuffHolonomy W (cuffMatrixArcPoint b).ofConv x - x) = x :=
  D.cuff_split_on_fiber invariants W ι hι _ _
    (fun _ => cuff_mem_fixed_of_dense W (cuffPairDense_of_matrixKernels a b constant kernel))

end ExoticS4.Handles
