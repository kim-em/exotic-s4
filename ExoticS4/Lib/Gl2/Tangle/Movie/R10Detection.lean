/- Detecting full MM13 crossing maps from the simple resolution. -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10Comparison

/-!
# The local Hom calculation for MM13

At the downward negative crossing of ETW Figure 12 (2288–2320), the
source has one term of degree zero. The degree-zero component of a
chain map lands on the two through strips. It has quantum degree two
(F 1272–1282), so the integral matching normal form allows only the two
single-dot terms. The differential forces their sum to vanish. This
makes the T1 simple-resolution coefficient a detector of the entire map
after comparison into the shaded lattice.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.R10

open CategoryTheory FoamCat Web TauCeti

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Dot degree one allows a single dot and no power of the equivariant parameter. -/
private theorem dotDegreeOne :
    P.dotDeg k 1 ≤ Submodule.span k ({P.dot false, P.dot true} : Set (ColFun Bool R)) := by
  rw [Pigments.dotDeg, Submodule.span_le]
  rintro _ ⟨arcs, power, degree, rfl⟩
  obtain ⟨arc, rfl⟩ := List.length_eq_one_iff.mp (show arcs.length = 1 by omega)
  exact Submodule.subset_span (by
    cases arc <;> simp [show power = 0 by simpa using degree])

/-- The degree-two piece of the endomorphism lattice of a matching has dot degree one. -/
private theorem matchingDegreeTwo (a : Arc P k Bool) :
    MatchingModel.arcDegree P a a 2 ≤ P.gradedHom k (1 : Equiv.Perm Bool) 1 := by
  simp only [MatchingModel.arcDegree, inv_mul_cancel, ← Nat.card_eq_fintype_card,
    ← orbitCount_def, orbitCount_one, sub_self, zero_add, iSup_le_iff]
  exact fun n => by
    split_ifs with h
    · rw [show n = 1 by omega]
    · exact bot_le

/-- A generated degree-two foam between the two-strip matchings has two dot coefficients,
before taking the kernel of the differential. -/
private theorem twoArcs_degreeTwo
    (f : (twoArcs (P := P) (k := k)).shiftBy (-1) ⟶ twoArcs.shiftBy 1) :
    ∃ a b : k, ∀ σ, f.val σ σ =
      algebraMap k R a * P.dot false σ + algebraMap k R b * P.dot true σ := by
  let a : Arc P k Bool := ⟨1⟩
  have hFoam : IsFoam P k (MatchingModel.web a.perm) (MatchingModel.web a.perm) 2 f.val :=
    f.property
  have hDecode := MatchingModel.decode_mem_arcDegree P a a 2 hFoam
  obtain ⟨g, hg, hgen⟩ := P.mem_gradedHom.mp (matchingDegreeTwo a hDecode)
  obtain ⟨left, right, hDots⟩ := Submodule.mem_span_pair.mp (dotDegreeOne hg)
  refine ⟨left, right, fun σ => ?_⟩
  have he := congrArg (P.theta * ·) hgen
  simp only [MatchingModel.decode_apply, ← mul_assoc, mul_comm P.theta (P.lam 1),
    P.lam_one_mul_theta, one_mul] at he
  simpa only [Matrix.diag_apply, ← hDots, Pi.add_apply, Pi.mul_apply, Pi.algebraMap_apply,
    Algebra.smul_def] using (congrFun he (σ : Bool → Bool)).symm

/-- The kernel of the crossing saddle vanishes on the equal-pigment states. -/
private theorem equalPigment_entry_zero
    (f : (twoArcs (P := P) (k := k)).shiftBy (-1) ⟶ twoArcs.shiftBy 1)
    (hf : f ≫ (twoArcs.shiftBy 1).saddle Bool.false_ne_true = 0)
    (σ : Bool → Bool) (hσ : σ false = σ true) : f.val σ σ = 0 := by
  have hAdm : ((twoArcs (P := P) (k := k)).shiftBy 1).web.Adm σ ∧ σ false = σ true :=
    ⟨twoArcs_adm (P := P) (k := k) σ, hσ⟩
  have he : f.val σ σ * (P.r (σ false) : R) = 0 := by
    simpa only [comp_val, saddle, homMk_val, saddleMat, Matrix.mul_diagonal,
      chi_pos hAdm, one_mul, zero_val, Matrix.zero_apply] using
      congrArg (fun g => g.val σ σ) hf
  exact (P.r (σ false)).mul_left_eq_zero.mp he

/-- The all-equal state and the opposite-pigment state detect any degree-two strip foam. -/
private theorem degreeTwo_zero_of_entries
    (f : (twoArcs (P := P) (k := k)).shiftBy (-1) ⟶ twoArcs.shiftBy 1)
    (hEqual : f.val (fun _ => false) (fun _ => false) = 0)
    (hMixed : f.val id id = 0) : f = 0 := by
  obtain ⟨left, right, hDots⟩ := twoArcs_degreeTwo f
  let root := P.dot false (fun _ => false)
  have hRoot : IsUnit root := by
    apply isUnit_of_mul_isUnit_right (x := (2 : R))
    rw [show 2 * root = (P.r false : R) ^ 2 from P.two_mul_dot_apply false (fun _ => false)]
    exact (P.r false).isUnit.pow 2
  have hSum : algebraMap k R left + algebraMap k R right = 0 := hRoot.mul_left_eq_zero.mp <| by
    rw [add_mul]
    exact (hDots (fun _ => false)).symm.trans hEqual
  have hOpp : P.dot true id = -root :=
    eq_neg_of_add_eq_zero_right (P.dot_add_dot_apply_of_ne (σ := id) Bool.false_ne_true)
  have hDiff : algebraMap k R left - algebraMap k R right = 0 :=
    hRoot.mul_left_eq_zero.mp <| by
      simpa only [show P.dot false id = root from rfl, hOpp, mul_neg,
        ← sub_eq_add_neg, ← sub_mul] using (hDots id).symm.trans hMixed
  have hLeft : algebraMap k R left = 0 :=
    (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp (by linear_combination hSum + hDiff)
  have hRight : algebraMap k R right = 0 := by simpa only [hLeft, zero_add] using hSum
  apply hom_ext
  have hSupported : Supported (MatchingModel.web (1 : Equiv.Perm Bool))
      (MatchingModel.web (1 : Equiv.Perm Bool)) f.val := f.property.supported
  rw [zero_val, ← MatchingModel.diagonal_diag hSupported, ← Matrix.diagonal_zero]
  congr 1
  funext σ
  simp only [Matrix.diag_apply, hDots, hLeft, hRight, zero_mul, add_zero]

set_option backward.isDefEq.respectTransparency true in
/-- The degree-zero entry of any downward chain map is in the saddle kernel. -/
private theorem downEntry_kernel {A : Type*} [Category A] [Preadditive A] {S X Y : A}
    (d : X ⟶ Y) (φ : Cx.single S 0 ⟶ Cx.twoTerm d 0) :
    φ.f () false ≫ d = 0 := by
  have h := congrFun (congrFun φ.comm ()) true
  change (∑ j : Unit, (0 : S ⟶ S) ≫ φ.f j true) =
    ∑ j : Bool, φ.f () j ≫ Cx.twoTermD d j true at h
  rw [Fintype.sum_unique, Fintype.sum_bool] at h
  change (0 : S ⟶ S) ≫ φ.f () true = φ.f () true ≫ (0 : Y ⟶ Y) +
    φ.f () false ≫ d at h
  erw [Limits.zero_comp, Limits.comp_zero, zero_add] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency true in
/-- Maps from a single degree-zero term to a two-term degree-zero-start complex
are determined by their first component. -/
private theorem downEntry_ext {A : Type*} [Category A] [Preadditive A] {S X Y : A}
    (d : X ⟶ Y) {φ ψ : Cx.single S 0 ⟶ Cx.twoTerm d 0}
    (h : φ.f () false = ψ.f () false) : φ = ψ := by
  have offDegree (m : Cx.single S 0 ⟶ Cx.twoTerm d 0) : m.f () true = 0 :=
    Classical.byContradiction fun hn => (by decide : (1 : ℤ) ≠ 0 + 0) (m.deg () true hn)
  exact Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ j => by
    cases j
    · exact h
    · rw [offDegree φ, offDegree ψ])

/-- At the downward MM13 endpoints a single opposite-pigment entry determines
the full chain map over the integral lattice. -/
theorem downCoefficient_injective :
    Function.Injective (fun (φ : Cx.single ((twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
      (twoArcs.shiftBy 1).negCrossing Bool.false_ne_true) => (φ.f () false).val id id) := by
  intro φ ψ h
  apply downEntry_ext ((twoArcs (P := P) (k := k)).shiftBy 1 |>.saddle Bool.false_ne_true)
  apply sub_eq_zero.mp
  refine degreeTwo_zero_of_entries _ ?_ ?_
  · refine equalPigment_entry_zero _ ?_ (fun _ => false) rfl
    rw [Preadditive.sub_comp, downEntry_kernel _ φ, downEntry_kernel _ ψ, sub_self]
  · change (φ.f () false).val id id - (ψ.f () false).val id id = 0
    exact sub_eq_zero.mpr h

/-- With the T1 normalization, coefficient one determines the canonical
compared MM13 map on both crossing terms. -/
theorem downComparisonChain_of_coefficient
    (φ : Cx.single ((twoArcs (P := P) (k := k)).shiftBy (-1)) 0 ⟶
      (twoArcs.shiftBy 1).negCrossing Bool.false_ne_true)
    (h : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * (φ.f () false).val id id = 1) :
    φ = downComparisonChain twoArcs Bool.false_ne_true false := by
  apply downCoefficient_injective
  apply (((P.r false)⁻¹).isUnit.pow 2).mul_right_inj.mp
  exact h.trans (downComparisonChain_coefficient (k := k) false id Bool.false_ne_true).symm

set_option backward.isDefEq.respectTransparency true in
/-- Maps from the two-term crossing to a single degree-zero term
are determined by their first component. -/
private theorem upEntry_ext {A : Type*} [Category A] [Preadditive A] {S X Y : A}
    (d : X ⟶ Y) {φ ψ : Cx.twoTerm d 0 ⟶ Cx.single S 0}
    (h : φ.f false () = ψ.f false ()) : φ = ψ := by
  have offDegree (m : Cx.twoTerm d 0 ⟶ Cx.single S 0) : m.f true () = 0 :=
    Classical.byContradiction fun hn => (by decide : (0 : ℤ) ≠ 1 + 0) (m.deg true () hn)
  exact Cx.hom_ext (Mat_.hom_ext _ _ fun i ⟨⟩ => by
    cases i
    · exact h
    · rw [offDegree φ, offDegree ψ])

/-- The corresponding coefficient-one test in the upward direction uses the
degree-zero matching line and also determines the full chain map. -/
theorem upComparisonChain_of_coefficient
    (φ : (twoArcs (P := P) (k := k)).negCrossing Bool.false_ne_true ⟶ Cx.single twoArcs 0)
    (h : (φ.f false ()).val id id = 1) :
    φ = upComparisonChain twoArcs Bool.false_ne_true false := by
  apply upEntry_ext ((twoArcs (P := P) (k := k)).saddle Bool.false_ne_true)
  obtain ⟨coefficient, hSpan⟩ := matching_scalar (⟨1⟩ : Arc P k Bool) 0 (φ.f false ())
  change φ.f false () = coefficient • 𝟙 (twoArcs (P := P) (k := k)) at hSpan
  have hValue := congrArg (fun f : twoArcs (P := P) (k := k) ⟶ twoArcs => f.val id id) hSpan
  have hCoefficient : algebraMap k R coefficient = 1 := by
    simpa only [h, smul_val, Matrix.smul_apply, Algebra.smul_def, id_val, proj_apply_self,
      chi_pos (twoArcs_adm (P := P) (k := k) id), mul_one] using hValue.symm
  rw [hSpan]
  change coefficient • 𝟙 (twoArcs (P := P) (k := k)) = upComparison twoArcs true false
  rw [upComparison_eq]
  apply hom_ext
  ext σ τ
  simp only [smul_val, Matrix.smul_apply, Algebra.smul_def, hCoefficient, one_mul]

end ExoticS4.Gl2.Tangle.MovieMove.R10
