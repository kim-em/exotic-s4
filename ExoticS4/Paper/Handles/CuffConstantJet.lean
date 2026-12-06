module

public import ExoticS4.Paper.Handles.CuffKernelSplitting
public import ExoticS4.Paper.Handles.ProjectiveCuffDensity
public import ExoticS4.Lib.ArcGroup.Reduction.ArcKernel
public import ExoticS4.Lib.ArcGroup.Unipotent.ArcKernelJets

/-!
# Constant cuff density at the first represented jet

Reduction modulo the cuff parameter recovers the constant projective matrix.
Polynomial density of any determinant-one lifts of the two reductions therefore
supplies the order-one hypothesis of the cuff-kernel induction (X 5615–5637).
-/

@[expose] public noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups PowerSeries Polynomial TensorProduct

namespace ExoticS4.Handles

open ArcGroup ArcGroup.Unipotent ArcGroup.Reduction

section FirstJet

variable (k H : Type) [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Restriction of first-jet functions along the constant section. -/
def constantFirstJet : jetHopfAlgebra k H 1 →ₐc[k] H :=
  (constantArc k H).comp
    (DirectLimit.Bialgebra.of _ (BialgHom.natLERec (jetTruncation k H)) 1)

/-- Restricting to constants induces the inverse of first-jet evaluation on
points over every coefficient algebra. -/
theorem firstJetPointsEquiv_constantFirstJet (R : Type) [CommRing R] [Algebra k R]
    (g : WithConv (H →ₐ[k] R)) :
    firstJetPointsEquiv k H R (BialgHom.mapDomain (constantFirstJet k H) g) = g := by
  rw [constantFirstJet, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    constantArc_points k H (CommAlgCat.of k R), mapDomain_of_positiveLoopPointsMulEquiv_symm]
  change AlgHom.mapValue ((firstJetConstantCoeffEquiv R).restrictScalars k).toAlgHom
    (jetPointsMulEquiv k H R 1 (jetProjection k H R 1 (constantPositiveLoop k H R g))) = g
  rw [jetPointsMulEquiv_jetProjection]
  apply ofConv_injective
  ext x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply, AlgHom.restrictScalars_apply,
    ofConv_constantPositiveLoop_apply]
  change truncatedConstantCoeff R 0 (PowerSeries.jet R 1 (PowerSeries.C (g.ofConv x))) = _
  rw [truncatedConstantCoeff_jet, PowerSeries.constantCoeff_C]

/-- First jets have precisely the coordinate algebra of the original group
over an arbitrary base ring. -/
theorem constantFirstJet_bijective : Function.Bijective (constantFirstJet k H) := by
  let J := jetHopfAlgebra k H 1
  let q := toConv (AlgHom.id k J)
  let e := firstJetPointsEquiv k H J
  have hq : BialgHom.mapDomain (constantFirstJet k H) (e q) = q :=
    e.injective (firstJetPointsEquiv_constantFirstJet k H J (e q))
  have hl (x : J) : (e q).ofConv (constantFirstJet k H x) = x := by
    calc
      _ = (BialgHom.mapDomain (constantFirstJet k H) (e q)).ofConv x :=
        (BialgHom.mapDomain_apply_apply _ _ _).symm
      _ = q.ofConv x := congrArg (fun p ↦ p.ofConv x) hq
      _ = x := AlgHom.id_apply (R := k) x
  refine ⟨fun x y h => (hl x).symm.trans ((congrArg (e q).ofConv h).trans (hl y)), ?_⟩
  let F := (constantFirstJet k H).toAlgHom
  let ψ := (e q).ofConv
  let p := toConv (F.comp ψ)
  let onePoint := toConv (AlgHom.id k H)
  have h : BialgHom.mapDomain (constantFirstJet k H) p =
      BialgHom.mapDomain (constantFirstJet k H) onePoint := by
    apply ofConv_injective
    refine AlgHom.ext fun x => ?_
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply]
    exact congrArg F (hl x)
  have he := congrArg (firstJetPointsEquiv k H H) h
  rw [firstJetPointsEquiv_constantFirstJet, firstJetPointsEquiv_constantFirstJet] at he
  exact fun y => ⟨ψ y, congrArg (fun r ↦ r.ofConv y) he⟩

end FirstJet

variable {k : Type} [Field k]
local notation "H" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "Arc" => PGL(Fin 2, k⟦X⟧)
local notation "SL₂" => SpecialLinearGroup (Fin 2) k

/-- The represented projective point of a determinant-one cuff is conjugation
by its projective matrix. -/
theorem projectiveCuffPoint_toPGL (s : SL₂) :
    projectiveCuffPoint s = projectiveMatrixPoint k k (SpecialLinearGroup.toPGL s) := by
  apply (ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k k)).injective
  simp only [projectiveCuffPoint, projectiveMatrixPoint, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, BialgHom.mapDomain_apply,
    ProjGenLinGroup.innerAut_mk]
  simpa only [MulEquiv.apply_symm_apply] using SpecialLinear.pointsMulEquiv_conjugationMap 2
    (CommAlgCat.of k k) ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)

/-- First-jet evaluation of a projective cuff arc is entrywise constant-term
reduction on projective matrices. -/
theorem cuffMatrixJetPoint_first (a : Arc) :
    firstJetPointsEquiv k H k (cuffMatrixJetPoint 1 (projectiveJet k 1 a)) =
      projectiveMatrixPoint k k (ProjGenLinGroup.map PowerSeries.constantCoeff a) := by
  change AlgHom.mapValue ((firstJetConstantCoeffEquiv k).restrictScalars k).toAlgHom
    (jetPointsMulEquiv k H k 1 (cuffMatrixJetPoint 1 (projectiveJet k 1 a))) = _
  simp only [cuffMatrixJetPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [mapValue_projectiveMatrixPoint k _ (projectiveJet k 1 a)]
  apply congrArg (projectiveMatrixPoint k k)
  unfold projectiveJet
  rw [← MonoidHom.comp_apply, ← ProjGenLinGroup.map_comp]
  congr 2
  exact RingHom.ext fun x => truncatedConstantCoeff_jet k 0 x

/-- The polynomial density test for determinant-one lifts of the constant
cuff reductions supplies the exact represented order-one density condition
used by `cuffPairDense_of_matrixKernels`. -/
theorem cuffMatrixJetPair_one_dense [IsAlgClosed k] (a b : Arc) (s t : SL₂)
    (ha : ProjGenLinGroup.map PowerSeries.constantCoeff a = SpecialLinearGroup.toPGL s)
    (hb : ProjGenLinGroup.map PowerSeries.constantCoeff b = SpecialLinearGroup.toPGL t)
    (dense : ∀ P : MvPolynomial (Fin 2 × Fin 2) k,
      (∀ g ∈ Subgroup.closure {s, t}, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0) →
      ∀ g : SL₂, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (x : jetHopfAlgebra k H 1) (hx : ∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) :
    x = 0 := by
  let f := BialgHom.mapDomain (constantFirstJet k H) (A := k)
  have lift (c : Arc) (u : SL₂)
      (h : ProjGenLinGroup.map PowerSeries.constantCoeff c = SpecialLinearGroup.toPGL u) :
      f (projectiveCuffPoint u) = cuffMatrixJetPoint 1 (projectiveJet k 1 c) := by
    apply (firstJetPointsEquiv k H k).injective
    rw [cuffMatrixJetPoint_first, h, ← projectiveCuffPoint_toPGL]
    exact firstJetPointsEquiv_constantFirstJet k H k _
  have hmap : (Subgroup.closure {projectiveCuffPoint s, projectiveCuffPoint t}).map f =
      cuffMatrixJetPair 1 a b := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, lift a s ha, lift b t hb]
    rfl
  apply (constantFirstJet_bijective k H).injective
  rw [map_zero]
  apply projectiveCuffPoint_dense s t dense
  intro g hg
  have hg' : f g ∈ cuffMatrixJetPair 1 a b := by
    rw [← hmap]
    exact ⟨g, hg, rfl⟩
  have hp := hx (f g) hg'
  simpa only [f, BialgHom.mapDomain_apply_apply] using hp

end ExoticS4.Handles
