import ExoticS4.Paper.Manifold.KnotBarPantsHamiltonian
import ExoticS4.Paper.Manifold.KnotBarModelFreeGroup
import ExoticS4.External.DiffTopKnotBar

/-! # The disk-dual basis in the Hamiltonian hole order

For X 1493–1496, the nonreference vertex labels may be assigned to the
fixed holes in the Hamiltonian order. Construct that actual disk-dual
free basis and incorporate it in the unchanged decision-12 theorem used
at X 1512–1522. This changes no pants incidence or prescribed vertex word
and asserts no source smooth pants or geometric cuff equation.
-/

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- Assign the outer wall to vertex zero and the unit holes in the
Hamiltonian order (X 1493–1495). -/
def hamiltonianWallEquiv (n : ℕ) : Vertex n ≃ PlanarHandlebody.WallLabel (genus n) :=
  (hamiltonianEquiv n).trans (finSuccEquiv' 0)

/-- The relabelling retains face zero on the outer wall (X 1494–1495). -/
@[simp] theorem hamiltonianWallEquiv_zero (n : ℕ) :
    hamiltonianWallEquiv n (.inl 0) = none := by
  simp [hamiltonianWallEquiv]

private def hamiltonianNonreferenceEquiv (n : ℕ) :
    {v : Vertex n // v ≠ .inl 0} ≃ Fin (genus n) :=
  ((hamiltonianEquiv n).subtypeEquiv (fun v => by
    simpa only [hamiltonianEquiv_zero] using
      (not_congr (show hamiltonianEquiv n v = hamiltonianEquiv n (.inl 0) ↔ v = .inl 0 from
        (hamiltonianEquiv n).injective.eq_iff)).symm)).trans
    (finSuccAboveEquiv (0 : Fin (genus n + 1))).symm

/-- Actual fixed hole assigned to each original free-basis label
(X 1493–1495). -/
def hamiltonianHoleEquiv (n : ℕ) : BasisLabel n ≃ Fin (genus n) :=
  (basisVertexEquiv n).trans (hamiltonianNonreferenceEquiv n)

/-- The disk-dual isomorphism with the relabelled holes, retaining the
original based loops in the solid (X 1493–1496). -/
def hamiltonianFreeBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
    PathGroup (ModelHandlebody n) (modelCutBasepoint n) :=
  (FreeGroup.freeGroupCongr (hamiltonianHoleEquiv n)).trans
    (PlanarHandlebody.exists_cutFreeBasis_dual (genus n)).choose

/-- Each original basis label maps to the actual disk-dual class at its
new hole position (X 1493–1496). -/
theorem hamiltonianFreeBasis_of {n : ℕ} (j : BasisLabel n) :
    hamiltonianFreeBasis n (FreeGroup.of j) =
      PlanarHandlebody.cutDualLoop (hamiltonianHoleEquiv n j) := by
  change (PlanarHandlebody.exists_cutFreeBasis_dual (genus n)).choose
    (FreeGroup.map (hamiltonianHoleEquiv n) (FreeGroup.of j)) = _
  rw [FreeGroup.map.of]
  exact (PlanarHandlebody.exists_cutFreeBasis_dual (genus n)).choose_spec _

/-- The actual hole position of a basis vertex is its Hamiltonian
position minus the reference position (X 1493–1495). -/
theorem hamiltonianHoleEquiv_succ {n : ℕ} (j : BasisLabel n) :
    (hamiltonianHoleEquiv n j).succ = hamiltonianEquiv n (basisVertex j) := by
  change ((finSuccAboveEquiv (0 : Fin (genus n + 1)))
    ((finSuccAboveEquiv (0 : Fin (genus n + 1))).symm _)).val = _
  exact congrArg Subtype.val ((finSuccAboveEquiv (0 : Fin (genus n + 1))).apply_symm_apply _)

/-- The inverse wall relabelling retains the actual ordered hole index
(X 1493–1495). -/
theorem hamiltonianWallEquiv_symm_some (n : ℕ) (j : Fin (genus n)) :
    (hamiltonianWallEquiv n).symm (some j) = (hamiltonianEquiv n).symm j.succ := by
  simp [hamiltonianWallEquiv]

/-- Each original basis vertex labels exactly its newly assigned inner
wall (X 1493–1495). -/
theorem hamiltonianWallEquiv_basisVertex {n : ℕ} (j : BasisLabel n) :
    hamiltonianWallEquiv n (basisVertex j) = some (hamiltonianHoleEquiv n j) := by
  apply (hamiltonianWallEquiv n).symm.injective
  rw [Equiv.symm_apply_apply, hamiltonianWallEquiv_symm_some]
  exact (hamiltonianEquiv n).eq_symm_apply.mpr (hamiltonianHoleEquiv_succ j).symm

end ExoticS4.KnotBar.Pants

namespace ExoticS4.KnotBar

/-- The unchanged approved decision-12 theorem realizes the exact based
marking in the Hamiltonian disk-dual basis (X 1512–1522). This is the
relabelling allowed in the direct C7 cap construction, with both actual
basepoint paths retained. It does not assert any source pants or cuffs. -/
theorem exists_smooth_marked_positive_identification_hamiltonian
    {H : CollaredGenusTwoEnd} {n : ℕ}
    (T : BarHeegaardSplitting H (Pants.genus n)) (w : T.positive)
    (β_T : FreeGroup (Pants.BasisLabel n) ≃* PathGroup T.positive w)
    (A : FreeGroup (Pants.BasisLabel n) ≃* FreeGroup (Pants.BasisLabel n)) :
    ∃ F : PlanarPositiveDiffeomorph T,
      ∃ η : Path w (F.toHomeomorph (Pants.modelCutBasepoint n)),
        (F.basedMap η).comp (Pants.hamiltonianFreeBasis n).toMonoidHom =
          β_T.toMonoidHom.comp A.toMonoidHom := by
  obtain ⟨F, η, h⟩ := External.DiffTop.exists_planarPositiveDiffeomorph T
    (Pants.modelCutBasepoint n) w ((Pants.hamiltonianFreeBasis n).symm.trans (A.trans β_T))
  exact ⟨F, η, MonoidHom.ext (fun x => by simp [h])⟩

end ExoticS4.KnotBar
