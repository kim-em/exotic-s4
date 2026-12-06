module

public import ExoticS4.Lib.ArcGroup.JetNormalGeneration
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FinCases

/-!
# Congruence density of the constant diagonal torus

In the kernel argument of X §7, the normal closure of the constant torus
maps onto every finite projective jet (X lines 4809–4826). We prove this
on the matrix points of the arc group by lifting invertible matrices to
arcs and applying finite-jet normal generation.

The action consequence is stated for an action on a set: each point has a
stabilizer containing a congruence kernel, and the constant torus fixes
every point. The paper applies density to the rational representation on
the primitive functions of the kernel of `ν`. This requires relating
the finite dependence of matrix coefficients of a rational representation
to the point stabilizers used here.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixGroups Polynomial PowerSeries

namespace ExoticS4.ArcGroup

private lemma gl_map_surjective_of_localHom {A B n : Type*} [CommRing A] [CommRing B]
    [Fintype n] [DecidableEq n] (f : A →+* B) [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (GeneralLinearGroup.map (n := n) f) := by
  intro g
  let M : Matrix n n A := fun i j ↦ (hf (g i j)).choose
  have hM : f.mapMatrix M = g.val := by
    ext i j
    exact (hf (g i j)).choose_spec
  have hdet : IsUnit M.det := (isUnit_map_iff f M.det).mp (by
    rw [RingHom.map_det, hM]
    exact g.det.isUnit)
  let h := M.isUnit_iff_isUnit_det.mpr hdet
  refine ⟨h.unit, Units.ext ?_⟩
  change f.mapMatrix (h.unit : Matrix n n A) = g.val
  rwa [h.unit_spec]

/-- Entrywise projection of projective arc matrices to the jet of order `N`. -/
def projectiveJet (R : Type*) [CommRing R] (N : ℕ) :
    PGL(Fin 2, R⟦X⟧) →* PGL(Fin 2, AdjoinRoot (Polynomial.X ^ N : R[X])) :=
  ProjGenLinGroup.map (↑(PowerSeries.jet R N) : R⟦X⟧ →+* _)

/-- Every invertible projective jet represented by a matrix lifts to an arc. -/
theorem projectiveJet_surjective (R : Type*) [CommRing R] (N : ℕ) [NeZero N] :
    Function.Surjective (projectiveJet R N) := by
  intro y
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective y
  obtain ⟨z, hz⟩ := gl_map_surjective_of_localHom
    (↑(PowerSeries.jet R N) : R⟦X⟧ →+* AdjoinRoot (Polynomial.X ^ N : R[X]))
    PowerSeries.jet_surjective g
  exact ⟨ProjGenLinGroup.mk z, by rw [projectiveJet, ProjGenLinGroup.map_mk, hz]⟩

/-- The point of the projective arc group represented by the constant matrix
`diag(u,u⁻¹)`. -/
def constantArcDiagonal {R : Type*} [CommRing R] (u : Rˣ) : PGL(Fin 2, R⟦X⟧) :=
  SpecialLinearGroup.toPGL (torusDiagonal (Units.map (PowerSeries.C : R →+* R⟦X⟧).toMonoidHom u))

private theorem projectiveJet_constantArcDiagonal {R : Type*} [CommRing R] (N : ℕ) (u : Rˣ) :
    projectiveJet R N (constantArcDiagonal u) = SpecialLinearGroup.toPGL (torusDiagonal
      (Units.map (algebraMap R (AdjoinRoot (Polynomial.X ^ N : R[X]))).toMonoidHom u)) := by
  change ProjGenLinGroup.map _ (ProjGenLinGroup.mk _) = ProjGenLinGroup.mk _
  rw [ProjGenLinGroup.map_mk]
  apply congrArg ProjGenLinGroup.mk
  apply Units.ext
  change (PowerSeries.jet R N).toRingHom.mapMatrix
    !![PowerSeries.C (u : R), 0; 0, PowerSeries.C (↑u⁻¹ : R)] =
    !![algebraMap R _ (u : R), 0; 0, algebraMap R _ (↑u⁻¹ : R)]
  have hc (a : R) : PowerSeries.jet R N (PowerSeries.C a) =
      algebraMap R (AdjoinRoot (Polynomial.X ^ N : R[X])) a := (PowerSeries.jet R N).commutes a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, hc]

/-- The normal closure of the constant diagonal torus projects onto every
positive projective jet on field-valued points. -/
theorem map_normalClosure_constantArcDiagonal {k : Type*} [Field k] [IsAlgClosed k]
    (h2 : (2 : k) ≠ 0) (N : ℕ) [NeZero N] :
    (Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))).map
      (projectiveJet k N) = ⊤ := by
  rw [Subgroup.map_normalClosure _ _ (projectiveJet_surjective k N), ← Set.range_comp]
  simpa only [Function.comp_def, projectiveJet_constantArcDiagonal] using!
    jet_projective_normalClosure_constant_torus h2 N

/-- If the constant torus acts trivially, so does the projective arc group on
any set whose point stabilizers contain congruence kernels. The jet order may
depend on the point. -/
theorem smul_eq_self_of_constant_torus {k X : Type*} [Field k] [IsAlgClosed k]
    [MulAction PGL(Fin 2, k⟦X⟧) X] (h2 : (2 : k) ≠ 0)
    (hcong : ∀ x : X, ∃ N : ℕ, (projectiveJet k (N + 1)).ker ≤
      MulAction.stabilizer PGL(Fin 2, k⟦X⟧) x)
    (htorus : ∀ (u : kˣ) (x : X), constantArcDiagonal u • x = x)
    (g : PGL(Fin 2, k⟦X⟧)) (x : X) : g • x = x := by
  let D := Subgroup.normalClosure (Set.range (constantArcDiagonal (R := k)))
  let ρ := MulAction.toPermHom PGL(Fin 2, k⟦X⟧) X
  have hD : D ≤ ρ.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨u, rfl⟩
    exact Equiv.ext (htorus u)
  obtain ⟨N, hN⟩ := hcong x
  let π := projectiveJet k (N + 1)
  have htop : D.map π = ⊤ := map_normalClosure_constantArcDiagonal h2 (N + 1)
  obtain ⟨d, hd, heq⟩ : π g ∈ D.map π := htop ▸ Subgroup.mem_top _
  have hker : d⁻¹ * g ∈ π.ker := by simp [MonoidHom.mem_ker, heq]
  have hx : (d⁻¹ * g) • x = x := hN hker
  have hd' : d • x = x := congrArg (fun σ : Equiv.Perm X ↦ σ x) (hD hd : ρ d = 1)
  calc
    g • x = d • ((d⁻¹ * g) • x) := by simp [← mul_smul]
    _ = x := by rw [hx, hd']

end ExoticS4.ArcGroup
