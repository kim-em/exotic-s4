module

public import ExoticS4.Lib.ArcGroup.Unipotent.PGL2JetComparison
public import ExoticS4.Paper.Handles.CuffKernelSplitting
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing

/-! # Projective cuff congruence kernels -/

@[expose] public noncomputable section

open CategoryTheory Matrix TauCeti WithConv Polynomial
open scoped MatrixGroups PowerSeries TensorProduct

namespace ExoticS4.Handles

variable {k : Type} [Field k]

local notation "S" => SpecialLinear.coordinateHopfAlgebra k 2
local notation "P" => ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k
local notation "J" => HopfAlgebra.jetHopfAlgebra k
local notation "E" => HopfAlgebra.jetPointsMulEquiv k
local notation "trunc" => HopfAlgebra.jetTruncation k
local notation "R[" n "]" => AdjoinRoot (X ^ n : k[X])
local notation "π" => CommHopfAlgCat.Hom.hom (SpecialLinear.conjugationMap 2 k)

/-- Projectivization on the coordinate algebras of the finite cuff jet groups
(X l.5615–5637). -/
def cuffProjectivization (n : ℕ) : J P n →ₐc[k] J S n :=
  Algebra.WeilRestriction.mapBialgHom k R[n]
    (_root_.Bialgebra.TensorProduct.map (BialgHom.id R[n] R[n]) π)

/-- Projectivizing a finite jet point acts coefficientwise by conjugation
(X l.5615–5637). -/
theorem cuffProjectivization_points (n : ℕ) (p : WithConv (J S n →ₐ[k] k)) :
    E P k n (BialgHom.mapDomain (cuffProjectivization n) p) =
      BialgHom.mapDomain π (E S k n p) := by
  apply ofConv_injective
  ext x
  simp only [HopfAlgebra.jetPointsMulEquiv_apply_apply, cuffProjectivization,
    BialgHom.mapDomain_apply, ofConv_toConv,
    Algebra.WeilRestriction.mapBialgHom_toAlgHom,
    Algebra.WeilRestriction.homEquiv_comp_map, AlgHom.comp_apply]
  rfl

private def cuffReduction (n : ℕ) : R[n + 1] →ₐ[k] R[n] :=
  (AdjoinRoot.algHomOfDvd k (X ^ (n + 1) : k[X]) (X ^ n)
    (pow_dvd_pow X n.le_succ)).restrictScalars k

private theorem cuffReduction_surjective (n : ℕ) : Function.Surjective (cuffReduction (k := k) n) :=
  fun x => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    exact ⟨AdjoinRoot.mk _ p, AdjoinRoot.algHomOfDvd_mk (pow_dvd_pow X n.le_succ) p⟩

private theorem cuffReduction_ker_nilpotent (n : ℕ) :
    IsNilpotent (RingHom.ker (cuffReduction (k := k) (n + 1)).toRingHom) := by
  obtain ⟨m, hm⟩ := ArcGroup.Unipotent.truncatedConstantCoeff_ker_nilpotent k (n + 1)
  refine ⟨m, le_antisymm ((pow_le_pow_left' ?_ _).trans (le_of_eq hm)) bot_le⟩
  intro x hx
  have hcomp : (ArcGroup.Unipotent.truncatedConstantCoeff k n).comp (cuffReduction (n + 1)) =
      ArcGroup.Unipotent.truncatedConstantCoeff k (n + 1) := by
    apply AdjoinRoot.algHom_ext
    simp [cuffReduction, ArcGroup.Unipotent.truncatedConstantCoeff]
  rw [RingHom.mem_ker] at hx ⊢
  change (ArcGroup.Unipotent.truncatedConstantCoeff k (n + 1)) x = 0
  rw [← hcomp, AlgHom.comp_apply, show cuffReduction (n + 1) x = 0 from hx, map_zero]

/-- A prescribed determinant-one lift of the lower projective jet extends
through one positive truncation (X l.5620–5637). -/
theorem cuffProjectivization_lift (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (p : WithConv (J P (n + 2) →ₐ[k] k)) (q₀ : WithConv (J S (n + 1) →ₐ[k] k))
    (hp : BialgHom.mapDomain (trunc P (n + 1)) p =
      BialgHom.mapDomain (cuffProjectivization (n + 1)) q₀) :
    ∃ q : WithConv (J S (n + 2) →ₐ[k] k),
      BialgHom.mapDomain (trunc S (n + 1)) q = q₀ ∧
      BialgHom.mapDomain (cuffProjectivization (n + 2)) q = p := by
  let r := cuffReduction (k := k) (n + 1)
  let p' := E P k (n + 2) p
  let q₀' := E S k (n + 1) q₀
  have hp' : r.comp p'.ofConv = q₀'.ofConv.comp (π).toAlgHom := by
    have h := congrArg (E P k (n + 1)) hp
    rw [HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation, cuffProjectivization_points] at h
    simpa only [r, p', q₀', cuffReduction, AlgHom.mapValue_apply, BialgHom.mapDomain_apply,
      ofConv_toConv] using congrArg ofConv h
  obtain ⟨q, hq, -⟩ := ArcGroup.Unipotent.existsUnique_lift_along_formallyEtale (π).toAlgHom
    (ArcGroup.Unipotent.sl2ConjugationMap_etale_of_two_ne_zero k h₂).formallyEtale
    r (cuffReduction_surjective _) (cuffReduction_ker_nilpotent n) p'.ofConv q₀'.ofConv hp'
  refine ⟨(E S k (n + 2)).symm (toConv q), ?_, ?_⟩
  · apply (E S k (n + 1)).injective
    rw [HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation, MulEquiv.apply_symm_apply]
    apply ofConv_injective
    simpa only [r, q₀', cuffReduction, AlgHom.mapValue_apply, ofConv_toConv] using hq.2
  · apply (E P k (n + 2)).injective
    rw [cuffProjectivization_points, MulEquiv.apply_symm_apply]
    apply ofConv_injective
    simpa only [p', BialgHom.mapDomain_apply, ofConv_toConv] using hq.1

/-- Every projective point in a successive positive congruence kernel has a
determinant-one lift in the same congruence kernel (X l.5620–5637). -/
theorem cuffProjectiveKernel_lift (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (p : WithConv (J P (n + 2) →ₐ[k] k))
    (hp : BialgHom.mapDomain (trunc P (n + 1)) p = 1) :
    ∃ q : WithConv (J S (n + 2) →ₐ[k] k),
      BialgHom.mapDomain (trunc S (n + 1)) q = 1 ∧
      BialgHom.mapDomain (cuffProjectivization (n + 2)) q = p :=
  cuffProjectivization_lift h₂ n p 1 (hp.trans (map_one _).symm)

/-- Under the matrix presentation, the finite-jet map is the usual
projectivization of a determinant-one matrix (X l.5620–5637). -/
theorem cuffProjectivization_matrixPoint (n : ℕ) (q : WithConv (J S (n + 1) →ₐ[k] k)) :
    BialgHom.mapDomain (cuffProjectivization (n + 1)) q = cuffMatrixJetPoint (n + 1)
      (Matrix.SpecialLinearGroup.toPGL (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n q)) := by
  apply (E P k (n + 1)).injective
  rw [cuffProjectivization_points]
  apply (ProjectiveGeneralLinear.pointsMulEquiv 2 k (CommAlgCat.of k R[n + 1])).injective
  simp only [cuffMatrixJetPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, ArcGroup.projectiveMatrixPoint, BialgHom.mapDomain_apply,
    ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv, MulEquiv.trans_apply,
    Matrix.SpecialLinearGroup.toPGL, Matrix.ProjGenLinGroup.innerAut_mk]
  exact SpecialLinear.pointsMulEquiv_conjugationMap 2 (CommAlgCat.of k R[n + 1]) (E S k _ q)

/-- The projective congruence kernel has representatives of the form
`1 + t ^ (n + 1) • A` with `A` a traceless residue matrix (X l.5635–5637). -/
theorem cuffMatrixKernel_normalForm (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (g : PGL(Fin 2, R[n + 2])) (hg : cuffMatrixReduction (k := k) (n + 1) g = 1) :
    ∃ (q : SL(2, R[n + 2])) (A : Matrix (Fin 2) (Fin 2) k),
      Matrix.SpecialLinearGroup.toPGL q = g ∧ A.trace = 0 ∧
        q.val = 1 + AdjoinRoot.root (X ^ (n + 2) : k[X]) ^ (n + 1) •
          A.map (algebraMap k R[n + 2]) := by
  let p := cuffMatrixJetPoint (n + 2) g
  have hp : BialgHom.mapDomain (trunc P (n + 1)) p = 1 := by
    dsimp only [p]
    rw [cuffMatrixJetPoint_truncate, hg, map_one]
  obtain ⟨q, hq, hqP⟩ := cuffProjectiveKernel_lift h₂ n p hp
  obtain ⟨A, ⟨htr, hA⟩, -⟩ := (cuffSL2_jetCongruence_iff n.zero_lt_succ q).mp hq
  refine ⟨_, A, ?_, htr, hA⟩
  apply (cuffMatrixJetPoint_bijective (n + 2)).injective
  exact (cuffProjectivization_matrixPoint (n + 1) q).symm.trans hqP

/-- Containment of the determinant-one congruence kernel transfers to the
reduced closure of the projective cuff pair (X l.5620–5637). -/
theorem cuffProjectiveKernel_in_closure (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (a b : WithConv (J S (n + 2) →ₐ[k] k))
    (hS : ∀ q : WithConv (J S (n + 2) →ₐ[k] k),
      BialgHom.mapDomain (trunc S (n + 1)) q = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure {a, b}), q.ofConv x = 0)
    (p : WithConv (J P (n + 2) →ₐ[k] k)) (hp : BialgHom.mapDomain (trunc P (n + 1)) p = 1) :
    ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure
      {BialgHom.mapDomain (cuffProjectivization (n + 2)) a,
        BialgHom.mapDomain (cuffProjectivization (n + 2)) b}), p.ofConv x = 0 := by
  obtain ⟨q, hq, rfl⟩ := cuffProjectiveKernel_lift h₂ n p hp
  intro x hx
  let f := cuffProjectivization (k := k) (n + 2)
  rw [BialgHom.mapDomain_apply_apply]
  apply hS q hq
  refine (HopfIdeal.mem_vanishingIdeal _ _).mpr fun g => ?_
  rw [← BialgHom.mapDomain_apply_apply f]
  exact (HopfIdeal.mem_vanishingIdeal _ _).mp hx
    ⟨BialgHom.mapDomain f g.val, by
      simpa only [f, MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton] using
        Subgroup.mem_map_of_mem (BialgHom.mapDomain f) g.property⟩


private abbrev cuffClosureSL2 (n : ℕ) (U : Subgroup (WithConv (J P n →ₐ[k] k))) :
    Subgroup (SL(2, R[n])) :=
  (TauCeti.CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k (J P n))
    (HopfIdeal.vanishingIdeal U) (CommAlgCat.of k k)).comap
      ((cuffMatrixJetPoint n).comp SpecialLinearGroup.toPGL)

private theorem cuffClosureSL2_mem (n : ℕ) (U : Subgroup (WithConv (J P n →ₐ[k] k)))
    (g : SL(2, R[n])) : g ∈ cuffClosureSL2 n U ↔
      ∀ x ∈ HopfIdeal.vanishingIdeal U,
        (cuffMatrixJetPoint n (SpecialLinearGroup.toPGL g)).ofConv x = 0 :=
  TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff (_root_.CommHopfAlgCat.of k (J P n))
    (HopfIdeal.vanishingIdeal U) (CommAlgCat.of k k) _

private theorem cuffSL2Matrix_truncate (n : ℕ) (q : WithConv (J S (n + 2) →ₐ[k] k)) :
    ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n
        (BialgHom.mapDomain (trunc S (n + 1)) q) =
      SpecialLinearGroup.map (cuffTruncation k (n + 1)).toRingHom
        (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k (n + 1) q) := by
  simp only [ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv, MulEquiv.trans_apply,
    HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation]
  exact SpecialLinear.pointsMulEquiv_mapValue k 2 _ _

private theorem cuffClosureSL2_lift [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (n : ℕ)
    (U : Subgroup (WithConv (J P (n + 2) →ₐ[k] k)))
    (dense : ∀ x : J P (n + 1), (∀ g ∈ U, g.ofConv (trunc P (n + 1) x) = 0) → x = 0)
    (g : SL(2, R[n + 1])) : ∃ h ∈ cuffClosureSL2 (n + 2) U,
      SpecialLinearGroup.map (cuffTruncation k (n + 1)).toRingHom h = g := by
  let q₀ := (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n).symm g
  obtain ⟨p, hp, hp₀⟩ := cuffClosure_lift_of_dense
    (_root_.CommHopfAlgCat.ofHom (trunc P (n + 1))) U dense
    (cuffMatrixJetPoint (n + 1) (SpecialLinearGroup.toPGL g))
  have hcomp : BialgHom.mapDomain (trunc P (n + 1)) p =
      BialgHom.mapDomain (cuffProjectivization (n + 1)) q₀ := by
    rw [cuffProjectivization_matrixPoint, MulEquiv.apply_symm_apply]
    exact hp₀
  obtain ⟨q, hq₀, hq⟩ := cuffProjectivization_lift h₂ n p q₀ hcomp
  refine ⟨ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k (n + 1) q, ?_, ?_⟩
  · apply (cuffClosureSL2_mem (n + 2) U _).mpr
    rw [← cuffProjectivization_matrixPoint, hq]
    exact hp
  · rw [← cuffSL2Matrix_truncate, hq₀, MulEquiv.apply_symm_apply]

/-- Above first order, dense reductions force the entire next projective
congruence kernel into the reduced closure (X l.5624, 5635–5637). -/
theorem cuffProjectiveKernel_of_dense_reduction [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (U : Subgroup (WithConv (J P (n + 2) →ₐ[k] k)))
    (dense : ∀ x : J P (n + 1), (∀ g ∈ U, g.ofConv (trunc P (n + 1) x) = 0) → x = 0)
    (p : WithConv (J P (n + 2) →ₐ[k] k)) (hp : BialgHom.mapDomain (trunc P (n + 1)) p = 1) :
    ∀ x ∈ HopfIdeal.vanishingIdeal U, p.ofConv x = 0 := by
  obtain ⟨q, hq₀, hq⟩ := cuffProjectiveKernel_lift h₂ n p hp
  have hmem := cuffSL2Kernel_mem_of_surjective h₂ hn (cuffClosureSL2 (n + 2) U)
    (cuffClosureSL2_lift h₂ n U dense) (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k (n + 1) q)
    (by rw [← cuffSL2Matrix_truncate, hq₀, map_one])
  have h := (cuffClosureSL2_mem (n + 2) U _).mp hmem
  rw [← cuffProjectivization_matrixPoint, hq] at h
  exact h


/-- The projective first jet of the identity with residue coefficient
`diag(d, -d)` (X l.5631–5635). -/
def cuffFirstDiagonalPoint (d : k) : WithConv (J P 2 →ₐ[k] k) :=
  cuffMatrixJetPoint 2 (SpecialLinearGroup.toPGL (cuffSL2_ofLeading (by decide)
    (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) k) (by simp [Matrix.trace_fin_two])))

/-- A nonzero diagonal first coefficient and dense constant reductions force
all first-order projective kernel points into the reduced closure
(X l.5620–5635). -/
theorem cuffProjectiveFirstKernel_of_diagonal [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    (U : Subgroup (WithConv (J P 2 →ₐ[k] k)))
    (dense : ∀ x : J P 1, (∀ g ∈ U, g.ofConv (trunc P 1 x) = 0) → x = 0)
    (d : k) (hd : d ≠ 0)
    (hdiag : ∀ x ∈ HopfIdeal.vanishingIdeal U, (cuffFirstDiagonalPoint d).ofConv x = 0)
    (p : WithConv (J P 2 →ₐ[k] k)) (hp : BialgHom.mapDomain (trunc P 1) p = 1) :
    ∀ x ∈ HopfIdeal.vanishingIdeal U, p.ofConv x = 0 := by
  obtain ⟨q, hq₀, hq⟩ := cuffProjectiveKernel_lift h₂ 0 p hp
  have hmem := cuffSL2FirstKernel_mem_of_diagonal h₂ (cuffClosureSL2 2 U)
    (cuffClosureSL2_lift h₂ 0 U dense) d hd ((cuffClosureSL2_mem 2 U _).mpr hdiag)
    (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k 1 q)
    (by rw [← cuffSL2Matrix_truncate 0, hq₀, map_one])
  have h := (cuffClosureSL2_mem 2 U _).mp hmem
  rw [← cuffProjectivization_matrixPoint 1, hq] at h
  exact h

/-- Starting with constant density and one nonzero diagonal first coefficient,
all successive projective cuff matrix kernels lie in the reduced cuff closure
(X l.5620–5637). -/
theorem cuffMatrixKernels_of_diagonal [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
    (a b : PGL(Fin 2, k⟦X⟧))
    (constant : ∀ x : J P 1, (∀ g ∈ cuffMatrixJetPair 1 a b, g.ofConv x = 0) → x = 0)
    (d : k) (hd : d ≠ 0)
    (hdiag : ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair 2 a b),
      (cuffFirstDiagonalPoint d).ofConv x = 0) :
    ∀ (n : ℕ) (g : PGL(Fin 2, R[n + 2])), cuffMatrixReduction (k := k) (n + 1) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (cuffMatrixJetPair (n + 2) a b),
        (cuffMatrixJetPoint (n + 2) g).ofConv x = 0 := by
  let U := fun n => cuffMatrixJetPair n a b
  have htrunc (n : ℕ) : (U (n + 2)).map (BialgHom.mapDomain (trunc P (n + 1))) = U (n + 1) := by
    simp only [U, cuffMatrixJetPair_eq, MonoidHom.map_closure, Set.image_insert_eq,
      Set.image_singleton, HopfAlgebra.mapDomain_jetTruncation_jetProjection]
  have hstep (n : ℕ) (dens : ∀ x : J P (n + 1), (∀ g ∈ U (n + 1), g.ofConv x = 0) → x = 0) :
      ∀ x : J P (n + 1), (∀ g ∈ U (n + 2), g.ofConv (trunc P (n + 1) x) = 0) → x = 0 := by
    intro x hx
    apply dens x
    intro g hg
    obtain ⟨q, hq, rfl⟩ := (htrunc n).symm ▸ hg
    exact (BialgHom.mapDomain_apply_apply _ _ _).trans (hx q hq)
  have hker (n : ℕ) (dens : ∀ x : J P (n + 1), (∀ g ∈ U (n + 1), g.ofConv x = 0) → x = 0) :
      ∀ p : WithConv (J P (n + 2) →ₐ[k] k), BialgHom.mapDomain (trunc P (n + 1)) p = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (U (n + 2)), p.ofConv x = 0 := by
    cases n with
    | zero => exact cuffProjectiveFirstKernel_of_diagonal h₂ _ (hstep 0 dens) d hd hdiag
    | succ n =>
      exact cuffProjectiveKernel_of_dense_reduction h₂ (Nat.succ_pos n) _ (hstep (n + 1) dens)
  have hall (n : ℕ) : ∀ x : J P (n + 1), (∀ g ∈ U (n + 1), g.ofConv x = 0) → x = 0 := by
    induction n with
    | zero => exact constant
    | succ n ih => exact cuffJetDensity_step (n + 1) (U (n + 2)) (hstep n ih) (hker n ih)
  intro n g hg
  apply hker n (hall n)
  rw [cuffMatrixJetPoint_truncate, hg, map_one]

end ExoticS4.Handles
