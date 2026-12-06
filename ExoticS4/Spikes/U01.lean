module

public import ExoticS4.Lib.Lasagna.SignedInputs
public import ExoticS4.Lib.Lasagna.Reindex
public import TauCeti.KnotTheory.Khovanov.Adequate
public import TauCeti.KnotTheory.Khovanov.Unlink
public import TauCeti.KnotTheory.PDCode.Trefoil
import all TauCeti.KnotTheory.PDCode.Trefoil
import all TauCeti.KnotTheory.PDCode.Planar
import all TauCeti.KnotTheory.PDCode.Basic
import all TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.PermutationTriple.Decidable
import all TauCeti.Combinatorics.PermutationTriple.Basic

/-!
# Two odd labels at a split output

Finite tests for F l.199–210 and 1272–1302. The two- and three-slot orders name
the same geometric balls. The third slot in the substitution test is a spectator.
-/

public section

namespace ExoticS4.Spikes.U01

open Lasagna.SignedInputs TauCeti

-- The native right-handed diagram is mirrored before taking the homology line.
private abbrev D := rightHandedTrefoilPDCode.toPDCode

-- Face cycles (0 10), (1 5 9), (2 4), (3 11 7), (6 8), decomposed into transpositions.
private def faceForest : List (Fin 12 × Fin 12) :=
  [(0, 10), (1, 5), (1, 9), (2, 4), (3, 11), (3, 7), (6, 8)]

private theorem forest_ok : faceForest.IsSwapForest := by
  simp [faceForest, Equiv.swap_apply_def]

private theorem face_perm :
    D.facePerm = (faceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  decide +kernel

private theorem connected : D.toPermutationTriple.IsConnected :=
  TauCeti.PermutationTriple.isConnected_iff.mpr ⟨by decide,
    (MulAction.isPretransitive_iff_orbit_eq_univ
      (G := D.toPermutationTriple.monodromyGroup) (0 : Fin 12)).mpr
      (by rw [← TauCeti.PermutationTriple.coe_monodromyOrbitFinset,
              show D.toPermutationTriple.monodromyOrbitFinset 0 = Finset.univ by decide +kernel,
              Finset.coe_univ])⟩

private theorem planar : D.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected connected, PDCode.faceCount_def, face_perm]
  have h := forest_ok.orbitCount_add_length
  norm_num [faceForest] at h ⊢
  omega

/-- The mirrored standard trefoil code is planar. -/
theorem mirrorPlanar : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar :=
  OrientedPDCode.mirror_toPDCode _ ▸ (PDCode.isPlanar_mirror _).mpr planar

private theorem mirrorAdequate : rightHandedTrefoilPDCode.mirror.toPDCode.IsAAdequate := by
  rw [OrientedPDCode.mirror_toPDCode, PDCode.isAAdequate_iff]
  intro c
  have h := ((PDCode.isBAdequate_iff D).mp rightHandedTrefoilPDCode_isBAdequate) c
  have he : (fun i => !(Function.update (fun _ : Fin 3 => true) c false i)) =
      Function.update (fun _ : Fin 3 => false) c true := by
    funext i
    by_cases hi : i = c <;> simp [hi]
  simpa only [PDCode.stateLoopCount_mirror, he, Bool.not_true] using h

private theorem mirrorLoops :
    rightHandedTrefoilPDCode.mirror.toPDCode.stateLoopCount (PDCode.cubeState ∅) = 3 := by
  rw [OrientedPDCode.mirror_toPDCode, PDCode.cubeState_empty, PDCode.stateLoopCount_mirror]
  change D.stateLoopCount (fun _ => false) = 3
  rw [← FinVec.etaExpand_eq (fun _ : Fin 3 => false)]
  exact rightHandedTrefoilPDCode_stateLoopCount false false false

/-- Native diagram normalization, before the framed quantum shift of F l.1275–1282. -/
noncomputable def trefoilLine :
    (rightHandedTrefoilPDCode.mirror.khovanovHomology mirrorPlanar ℚ (-3) (-9)) ≃ₗ[ℚ] ℚ := by
  have hn : rightHandedTrefoilPDCode.mirror.negativeCrossingCount = 3 := by
    simp [OrientedPDCode.negativeCrossingCount_mirror, OrientedPDCode.positiveCrossingCount_def]
  have hp : rightHandedTrefoilPDCode.mirror.positiveCrossingCount = 0 := by
    simp [OrientedPDCode.positiveCrossingCount_mirror, OrientedPDCode.negativeCrossingCount_def]
  have e := rightHandedTrefoilPDCode.mirror.khovanovHomologyAllAIso mirrorPlanar ℚ mirrorAdequate
  rw [hn, hp, mirrorLoops] at e
  exact e.toLinearEquiv

open scoped TensorProduct

/-- Interchanging two degree −3 inputs has sign −1 (F l.1281–1283). -/
theorem two_odd_sign :
    sign (fun _ : Fin 2 => -3) (Equiv.refl _) (Equiv.swap 0 1) = -1 := by
  decide +kernel

/-- Move the last ball ahead of the two balls substituted into the first input.
Their degrees in the original order are −3, 0 and −3. -/
theorem subst_block_sign :
    sign ![(-3 : ℤ), 0, -3] (Equiv.refl _) ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) = -1 := by
  decide +kernel

/-- The actual diagram homology piece used for both odd input factors. -/
noncomputable abbrev OddLine :=
  rightHandedTrefoilPDCode.mirror.khovanovHomology mirrorPlanar ℚ (-3) (-9)

/-- A pure tensor of two normalized bottom classes. -/
noncomputable def splitClass : ⨂[ℚ] _ : Fin 2, OddLine :=
  ⨂ₜ[ℚ] _ : Fin 2, trefoilLine.symm 1

/-- Read the split coefficient in the basis supplied by the trefoil computation. -/
noncomputable def splitCoefficient : (⨂[ℚ] _ : Fin 2, OddLine) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
    fun _ => trefoilLine.toLinearMap)

@[simp] theorem splitCoefficient_splitClass : splitCoefficient splitClass = 1 := by
  simp [splitCoefficient, splitClass, MultilinearMap.mkPiAlgebra_apply]

/-- The signed transport of the ordered tensor reads −1 in the new raw coordinates. -/
theorem splitCoefficient_swap :
    splitCoefficient (transport (fun _ => -3) ℚ (fun _ => OddLine)
      (Equiv.refl (Fin 2)) (Equiv.swap 0 1) splitClass) = -1 := by
  simpa [splitClass, splitCoefficient, two_odd_sign, MultilinearMap.mkPiAlgebra_apply] using
    congrArg splitCoefficient
    (transport_tprod (fun _ => -3) ℚ (fun _ => OddLine) (Equiv.refl (Fin 2))
      (Equiv.swap 0 1) (fun _ => trefoilLine.symm 1))

/-- No filling with two enumerated balls with unsigned reindex invariance can read the two
ordered split coefficients of F l.203–209 at a fixed output. The argument uses
the raw unsigned reindex equality from the old interface. -/
theorem no_unsigned_split_reading (A : LasagnaAlgebra ℚ) {ℓ : FramedLink}
    (F : BallFilling A.H ℓ) (a : Fin 2 ≃ Fin F.n) (read : A.H ℓ →ₗ[ℚ] ℚ)
    (unsigned : A.ev (F.reindex a) = A.ev (F.reindex ((Equiv.swap 0 1).trans a))) :
    ¬ (read (A.ev (F.reindex a)) = splitCoefficient splitClass ∧
      read (A.ev (F.reindex ((Equiv.swap 0 1).trans a))) =
        splitCoefficient (transport (fun _ => -3) ℚ (fun _ => OddLine)
          (Equiv.refl (Fin 2)) (Equiv.swap 0 1) splitClass)) := by
  rw [unsigned, splitCoefficient_splitClass, splitCoefficient_swap]
  exact fun ⟨h₁, h₂⟩ => (by decide : (1 : ℚ) ≠ -1) (h₁.symm.trans h₂)

/-- The migrated evaluator gives opposite raw values on the two odd-input orders
(F l.203–209, 1281–1283). -/
theorem ev_two_odd_swap (A : LasagnaAlgebra ℚ) {ℓ : FramedLink}
    (F : BallFilling A.H ℓ) (a : Fin 2 ≃ Fin F.n)
    (odd : ∀ j, F.label (a j) ∈ A.grade (F.link (a j)) (-3)) :
    A.ev ((F.reindex a).reindex (Equiv.swap (0 : Fin 2) (1 : Fin 2))) = -A.ev (F.reindex a) := by
  have h := A.ev_reindex (F.reindex a) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (fun _ => -3)
    (fun j => odd (Equiv.swap (0 : Fin 2) (1 : Fin 2) j))
  change A.ev _ =
    ((sign (fun _ : Fin 2 => -3) (Equiv.refl _) (Equiv.swap 0 1) : ℤ) : ℚ) • A.ev _ at h
  simpa [two_odd_sign] using h

/-- The degree-zero unknot input in native quantum degree +1 (undotted generator). -/
noncomputable abbrev UnknotLine :=
  (OrientedPDCode.unknot true).khovanovHomology (PDCode.isPlanar_of_zero _) ℚ 0 1

/-- Identify the undotted unknot line with its ground-field coordinate. -/
noncomputable def unknotLine : UnknotLine ≃ₗ[ℚ] ℚ :=
  (OrientedPDCode.khovanovComplexHomologyUnknotIso ℚ true (PDCode.isPlanar_of_zero _)
    (Or.inl rfl)).toLinearEquiv

/-- Künneth coordinate on a tensor of chosen rational lines. -/
noncomputable def coefficient {n : ℕ} : (⨂[ℚ] _ : Fin n, ℚ) →ₗ[ℚ] ℚ :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ)

private theorem coefficient_transport {n : ℕ} (h : Fin n → ℤ) (b : Equiv.Perm (Fin n))
    (v : Fin n → ℚ) :
    coefficient (transport h ℚ (fun _ => ℚ) (Equiv.refl _) b (⨂ₜ[ℚ] j, v j)) =
      ((sign h (Equiv.refl _) b : ℤ) : ℚ) * ∏ j, v j := by
  simpa [coefficient, MultilinearMap.mkPiAlgebra_apply, b.prod_comp] using congrArg coefficient
    (transport_tprod h ℚ (fun _ => ℚ) (Equiv.refl _) b v)

/-- On the selected Künneth lines, transporting the outer block and transporting its
three leaves give the same coordinate for every label. Both include the odd minus. -/
theorem graft_coordinate (x y : OddLine) (u : UnknotLine) :
    let X := trefoilLine x
    let Y := trefoilLine y
    let U := unknotLine u
    let outer := coefficient (transport (fun _ => -3) ℚ (fun _ => ℚ) (Equiv.refl (Fin 2))
      (Equiv.swap 0 1) (⨂ₜ[ℚ] j, ![X * U, Y] j))
    let flat := coefficient (transport ![(-3 : ℤ), 0, -3] ℚ (fun _ => ℚ) (Equiv.refl _)
      ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) (⨂ₜ[ℚ] j, ![X, U, Y] j))
    outer = -(X * U * Y) ∧ flat = outer := by
  simp [coefficient_transport, two_odd_sign, subst_block_sign, Fin.prod_univ_succ, mul_assoc]

end ExoticS4.Spikes.U01
