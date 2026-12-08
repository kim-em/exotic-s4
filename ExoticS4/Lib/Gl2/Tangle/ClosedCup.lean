module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import Mathlib.Data.Fintype.Option

/-!
# Integral cups for completely cut circles

The simultaneous birth of the one-arc circles has the normalized row `lam 1`.
This supplies the closed end of the matching bend in F l.1201–1211, 1229–1231,
over the original coefficient ring and before reduction modulo T.
`bendFoamEquiv` and its explicit inverse compare the actual generated
homogeneous lattices.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MatchingModel

open Equiv Web CategoryTheory

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] (P : Pigments R)

open Classical in
/-- Birth all the one-arc circles, retaining the inverse-pigment normalization
and the degree minus the number of circles (F l.1206–1211). -/
theorem isFoam_closedCup (E : Type) [Fintype E] :
    IsFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ) := by
  classical
  refine Fintype.induction_empty_option (P := fun E _ =>
    IsFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ)) ?_ ?_ ?_ E
  · intro α β _ e ih
    let : Fintype α := Fintype.ofEquiv β e.symm
    convert ih.comp (IsFoam.relabel (closedIdentityWeb (E := α)) e) using 1
    · exact Web.ext (Equiv.ext fun x => by
        simp [closedIdentityWeb, Web.relabel, permCongr_apply]) (Subsingleton.elim _ _)
    · simp [Fintype.card_congr e]
    · ext σ τ
      rw [Web.mul_relabelMat_apply]
      simpa only [show e.permCongr (1 : Perm α) = 1 from
          Equiv.ext (fun x => by simp), chi_pos (closedIdentityWeb_adm _), mul_one]
        using P.lam_congr e (1 : Perm α) τ
  · convert IsFoam.relabel (P := P) (k := k) (closedIdentityWeb (E := Empty))
      (Equiv.equivOfIsEmpty Empty PEmpty) using 1
    · exact Web.ext (Equiv.ext fun x => by
        simp [closedIdentityWeb, Web.relabel, permCongr_apply]) (Subsingleton.elim _ _)
    · simp
    · ext σ τ
      simp [Pigments.lam, closedIdentityWeb, Web.relabelMat, Web.Adm,
        Subsingleton.elim (τ ∘ ⇑(equivOfIsEmpty Empty PEmpty)) σ, chi_pos]
  · intro α _ ih
    convert ih.comp (IsFoam.birth (closedIdentityWeb (E := α))) using 1
    · exact Web.ext (by ext x; cases x <;> rfl) (Subsingleton.elim _ _)
    · simp [add_comm]
    · ext σ τ
      simpa [Matrix.mul_apply_eq_vecMul, stateAction, Pigments.colourPull,
        closedIdentityWeb, Web.addCircle,
        show optionCongr (1 : Perm α) = (1 : Perm (Option α)) from
          Equiv.ext (fun x => by cases x <;> rfl)]
        using (congrFun (stateAction_birth (k := k) P (closedIdentityWeb (E := α)) 1) τ).symm

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Closing a matching foam and preceding it with all cups produces its
normalized diagonal as an actual generated closed state (F l.1229–1231). -/
theorem isFoam_bend {a b : Arc P k E} {d : ℤ}
    {M : Matrix (E → Bool) (E → Bool) R}
    (h : IsFoam P k (web a.perm) (web b.perm) d M) :
    IsFoam P k (closedIdentityWeb (E := Empty))
      (⟨b.perm⁻¹ * a.perm, Function.Embedding.ofIsEmpty⟩ : Web Empty E)
      (d - Fintype.card E) (fun _ σ => decode (k := k) P M σ) := by
  classical
  have hc := (h.reglue a.perm).reindex (Function.Embedding.ofIsEmpty : Empty ↪ E)
  rw [close_matching_self, show (closedIdentityWeb (E := E)).proj =
    (1 : Matrix (E → Bool) (E → Bool) R) from by
      simp [Web.proj, chi_pos (closedIdentityWeb_adm _)], Matrix.one_mul] at hc
  have cup : IsFoam P k (closedIdentityWeb (E := Empty)) (closedIdentityWeb (E := E))
      (-(Fintype.card E : ℤ)) (fun _ σ => P.lam (1 : Perm E) σ) := by
    convert isFoam_closedCup P E
  convert cup.comp hc using 1
  · exact Web.ext (reglue_matching_next a.perm b.perm).symm (Subsingleton.elim _ _)
  · omega
  · ext σ τ
    change P.lam 1 τ * M τ τ = Matrix.vecMul (P.lam 1) M τ
    conv_rhs => rw [← diagonal_diag h.supported, Matrix.vecMul_diagonal]
    rfl

/-- Every generated vacuum row lies in the integral closed-state lattice
(F l.1206–1211); arbitrary ambient matrix entries are not allowed. -/
theorem closed_row_mem (W : Web Empty E) {d : ℤ}
    {M : Matrix (Empty → Bool) (E → Bool) R}
    (h : IsFoam P k (closedIdentityWeb (E := Empty)) W d M) :
    M (fun x => nomatch x) ∈ P.closedDegree (k := k) W.next d := by
  classical
  have hl : P.lam (1 : Perm Empty) ∈ P.closedDegree (k := k) (1 : Perm Empty) 0 := by
    simpa [TauCeti.orbitCount_one, Nat.card_eq_fintype_card] using
      (show P.lam (1 : Perm Empty) ∈ P.closedDegree (k := k) (1 : Perm Empty)
        (-(TauCeti.orbitCount (1 : Perm Empty) : ℤ)) from by
          rw [P.closedDegree_low_eq_span]
          exact Submodule.mem_span_singleton_self _)
  have hs := h.closedStates 0 ⟨P.lam 1, hl, rfl⟩
  have he : stateAction (k := k) M (P.lam (1 : Perm Empty)) = M (fun x => nomatch x) := by
    ext τ
    change (∑ σ : Empty → Bool, P.lam (1 : Perm Empty) σ * M σ τ) = _
    have hlam (σ : Empty → Bool) : P.lam (1 : Perm Empty) σ = 1 := by simp [Pigments.lam]
    simp only [Finset.univ_unique, Finset.sum_singleton, hlam, one_mul]
    exact congrArg (fun σ => M σ τ) (Subsingleton.elim _ _)
  simpa only [he, zero_add] using hs

/-- The rounded relative matching in the closed disk (F l.1203–1206). -/
def roundedWeb (a b : Arc P k E) : Web Empty E :=
  ⟨b.perm⁻¹ * a.perm, Function.Embedding.ofIsEmpty⟩

/-- The undeformed bend acts on the actual generated homogeneous lattices,
with quantum shift minus the number of arcs (F l.1229–1231). -/
def bendFoam (a b : Arc P k E) (d : ℤ) :
    foamSub P k (web a.perm) (web b.perm) d →ₗ[k]
      foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
        (d - Fintype.card E) where
  toFun M := ⟨fun _ σ => decode (k := k) P M.val σ, isFoam_bend P M.property⟩
  map_add' M N := Subtype.ext (congrArg (fun f => fun (_ : Empty → Bool) σ => f σ)
    (map_add (decode (k := k) P) M.val N.val))
  map_smul' c M := Subtype.ext (congrArg (fun f => fun (_ : Empty → Bool) σ => f σ)
    (map_smul (decode (k := k) P) c M.val))

/-- A generated rounded row opens to an integral homogeneous matching arrow
(F l.1206–1211). This is the inverse-lattice statement missing from a generic-fibre bend. -/
theorem closed_row_mem_arcDegree (a b : Arc P k E) (d : ℤ)
    (N : foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E)) :
    N.val (fun x => nomatch x) ∈ arcDegree P a b d := by
  rw [← closedDegree_eq_arcDegree]
  simpa only [roundedWeb, sub_eq_add_neg, add_comm] using
    closed_row_mem P (roundedWeb P a b) N.property

/-- Open an actual generated closed row by the seam normalization Θ
(F l.1229–1231). -/
def unbendFoam (a b : Arc P k E) (d : ℤ) :
    foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E) →ₗ[k] foamSub P k (web a.perm) (web b.perm) d where
  toFun N := arcToFoam P a b d ⟨N.val (fun x => nomatch x), closed_row_mem_arcDegree P a b d N⟩
  map_add' _ _ := Subtype.ext (map_add (encode (k := k) P) _ _)
  map_smul' c _ := Subtype.ext (map_smul (encode (k := k) P) c _)

/-- Opening after closing restores the entire supported matching matrix
(F l.1206–1211, 1229–1231). -/
@[simp] theorem unbendFoam_bendFoam (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (web a.perm) (web b.perm) d) :
    unbendFoam P a b d (bendFoam P a b d M) = M :=
  Subtype.ext (encode_decode P M.property.supported)

/-- Closing after opening restores the original signed row
(F l.1206–1211, 1229–1231). -/
@[simp] theorem bendFoam_unbendFoam (a b : Arc P k E) (d : ℤ)
    (N : foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E)) :
    bendFoam P a b d (unbendFoam P a b d N) = N := by
  apply Subtype.ext
  ext σ τ
  exact (congrFun (decode_encode P (N.val (fun x => nomatch x))) τ).trans
    (congrArg (fun x => N.val x τ) (Subsingleton.elim _ _))

/-- The integral undeformed matching bend, in every quantum degree. It is
constructed before setting T to zero (F Lemma 2.2, l.1201–1211, 1229–1231). -/
def bendFoamEquiv (a b : Arc P k E) (d : ℤ) :
    foamSub P k (web a.perm) (web b.perm) d ≃ₗ[k]
      foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
        (d - Fintype.card E) :=
  { bendFoam P a b d with
    invFun := unbendFoam P a b d
    left_inv := unbendFoam_bendFoam P a b d
    right_inv := bendFoam_unbendFoam P a b d }

end ExoticS4.Gl2.Tangle.MatchingModel
