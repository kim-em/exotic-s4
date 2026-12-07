import ExoticS4.Lib.HomotopySphere.VanKampen.UniversalProperty
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Stable letters after the vertex groups collapse

In the star-cover van Kampen theorem, when the center and side loops have
trivial image in the ambient fundamental group, the nonpreferred stable
letters freely generate that group.
-/

set_option autoImplicit false

namespace OAI.AlgebraicTopology.VanKampen.StarCover

variable {X ι κ : Type*} [TopologicalSpace X] (P : StarCover ι κ X)

/-- If both kinds of vertex group have trivial image, the ambient loop group
is the free group on pairs of a side and a nonpreferred overlap. The
equivalence records the precise based loops coming from the cover paths. -/
theorem exists_mulEquiv_freeGroup (hU : P.fromU = 1) (hV : ∀ i, P.fromV i = 1) :
    ∃ e : Loops X P.basepoint ≃* FreeGroup (ι × {j : κ // j ≠ P.preferred}),
      ∀ i j (hj : j ≠ P.preferred), e (P.stableLetter i j) = FreeGroup.of (i, ⟨j, hj⟩) := by
  classical
  let label (i : ι) (j : κ) : FreeGroup (ι × {j : κ // j ≠ P.preferred}) :=
    if hj : j = P.preferred then 1 else FreeGroup.of (i, ⟨j, hj⟩)
  have hc : P.Compatible 1 (fun _ ↦ 1) label := by
    refine ⟨fun i ↦ ?_, fun _ _ _ ↦ ?_⟩
    · simp [label]
    · simp
  obtain ⟨F, ⟨hF₀, hFᵢ, hFlabel⟩, _⟩ := P.mapping hc
  let R : FreeGroup (ι × {j : κ // j ≠ P.preferred}) →* Loops X P.basepoint :=
    FreeGroup.lift fun x ↦ P.stableLetter x.1 x.2.val
  have hRF : R.comp F = MonoidHom.id _ := by
    apply P.unique_lift
    · apply MonoidHom.ext
      intro z
      change R (F (P.fromU z)) = P.fromU z
      rw [show F (P.fromU z) = 1 from DFunLike.congr_fun hF₀ z, map_one, hU]
      rfl
    · intro i
      apply MonoidHom.ext
      intro z
      change R (F (P.fromV i z)) = P.fromV i z
      rw [show F (P.fromV i z) = 1 from DFunLike.congr_fun (hFᵢ i) z, map_one, hV i]
      rfl
    · intro i j
      change R (F (P.stableLetter i j)) = P.stableLetter i j
      rw [hFlabel]
      by_cases hj : j = P.preferred
      · subst j
        simp [label]
      · simp [label, hj, R]
  have hFR : F.comp R = MonoidHom.id _ := by
    apply FreeGroup.lift.symm.injective
    funext x
    change F (R (FreeGroup.of x)) = FreeGroup.of x
    rw [show R (FreeGroup.of x) = P.stableLetter x.1 x.2.val from FreeGroup.lift_apply_of,
      hFlabel]
    simp [label, x.2.property]
  have hleft : Function.LeftInverse R F := fun z ↦ DFunLike.congr_fun hRF z
  have hright : Function.RightInverse R F := fun z ↦ DFunLike.congr_fun hFR z
  refine ⟨MulEquiv.ofBijective F ⟨hleft.injective, hright.surjective⟩, fun i j hj ↦ ?_⟩
  change F (P.stableLetter i j) = FreeGroup.of (i, ⟨j, hj⟩)
  rw [hFlabel]
  simp [label, hj]

end OAI.AlgebraicTopology.VanKampen.StarCover
