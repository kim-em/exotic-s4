/-
Scalar extension (base change) of lasagna algebras and lasagna theories along a field
extension `K → L`, discharging `RationalFillingComparison` unconditionally for any
base-changed rational lasagna theory.
-/
module

public import ExoticS4.Lib.Homological.MultilinearBaseChange
public import ExoticS4.Paper.DetectionRationalFillings

/-!
# Base change of lasagna algebras and theories

Given a field extension `K → L` (`[Field K] [Field L] [Algebra K L]`), we construct:

* `LasagnaAlgebra.baseChange` and `LasagnaTheory.baseChange`: scalar extension of a lasagna
  algebra and lasagna theory along `K → L`;
* `RationalFillingComparison.ofBaseChange`: unconditional construction of
  `RationalFillingComparison (T.baseChange k) K` for any `T : LasagnaTheory ℚ` and field `k` of
  characteristic zero.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open scoped TensorProduct BigOperators
open TensorProduct

/-! ### 3. Base change of `LasagnaAlgebra` and `LasagnaTheory` -/

/-- Replace the label family of a ball filling while preserving all geometric fields
definitionally. -/
def BallFilling.withLabels {H H' : FramedLink → Type} {ℓ : FramedLink}
    (B : BallFilling H ℓ) (f : ∀ i : Fin B.n, H' (B.link i)) : BallFilling H' ℓ where
  n := B.n
  chart := B.chart
  link := B.link
  label := f
  surface := B.surface
  isBallChart := B.isBallChart
  disjoint := B.disjoint
  isFramedSurface := B.isFramedSurface
  collar := B.collar
  end_eq := B.end_eq

namespace LasagnaAlgebra

variable {K : Type} [Field K]

/-- The `K`-multilinear evaluation map of a fixed ball filling geometry in `A`. -/
def geomEval (A : LasagnaAlgebra K) {ℓ : FramedLink} (G : BallFilling (fun _ => Unit) ℓ) :
    MultilinearMap (RingHom.id K) (fun i : Fin G.n => A.H (G.link i)) (A.H ℓ) where
  toFun v := A.ev (G.withLabels v)
  map_update_add' := @fun inst m i x y => by
    cases Subsingleton.elim inst (instDecidableEqFin G.n)
    exact A.ev_update_add (G.withLabels m) i x y
  map_update_smul' := @fun inst m i a x => by
    cases Subsingleton.elim inst (instDecidableEqFin G.n)
    exact A.ev_update_smul (G.withLabels m) i a x

/-- Scalar extension of the evaluation map of a lasagna algebra along `K → L`. -/
def baseChangeEv (A : LasagnaAlgebra K) (L : Type) [Field L] [Algebra K L]
    {ℓ : FramedLink} (B : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) : L ⊗[K] A.H ℓ :=
  multilinearBaseChange L (A.geomEval B.geometry) B.label

theorem baseChangeEv_one_tmul {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink} (B : BallFilling A.H ℓ) :
    A.baseChangeEv L (B.mapLabels fun _ v => (1 : L) ⊗ₜ[K] v) = (1 : L) ⊗ₜ[K] A.ev B :=
  multilinearBaseChange_one_tmul (L := L) (A.geomEval B.geometry) B.label

theorem baseChangeEv_update_add {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (B : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) (i : Fin B.n)
    (v w : L ⊗[K] A.H (B.link i)) :
    A.baseChangeEv L (B.updateLabel i (v + w)) =
      A.baseChangeEv L (B.updateLabel i v) + A.baseChangeEv L (B.updateLabel i w) :=
  (multilinearBaseChange L (A.geomEval B.geometry)).map_update_add B.label i v w

theorem baseChangeEv_update_smul {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (B : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) (i : Fin B.n) (a : L)
    (v : L ⊗[K] A.H (B.link i)) :
    A.baseChangeEv L (B.updateLabel i (a • v)) = a • A.baseChangeEv L (B.updateLabel i v) :=
  (multilinearBaseChange L (A.geomEval B.geometry)).map_update_smul B.label i a v

private theorem link_eq_of_tag_eq {H : FramedLink → Type} {ℓ₁ ℓ₂ : FramedLink}
    {v₁ : H ℓ₁} {v₂ : H ℓ₂} (h : (⟨ℓ₁, v₁⟩ : Σ ℓ, H ℓ) = ⟨ℓ₂, v₂⟩) : ℓ₁ = ℓ₂ :=
  congrArg Sigma.fst h

private theorem cast_label_of_tag_eq {H : FramedLink → Type} {ℓ₁ ℓ₂ : FramedLink}
    {v₁ : H ℓ₁} {v₂ : H ℓ₂} (h : (⟨ℓ₁, v₁⟩ : Σ ℓ, H ℓ) = ⟨ℓ₂, v₂⟩) :
    v₁ = (link_eq_of_tag_eq h).symm ▸ v₂ := by
  cases h
  rfl

private theorem eqRec_cast_of_tag_eq {H : FramedLink → Type} {ℓ₁ ℓ₂ : FramedLink}
    {v₁ : H ℓ₁} {v₂ : H ℓ₂} (h : (⟨ℓ₁, v₁⟩ : Σ ℓ, H ℓ) = ⟨ℓ₂, v₂⟩) :
    (link_eq_of_tag_eq h) ▸ v₁ = v₂ := by
  cases h
  rfl

private theorem sigma_mk_eqRec {H : FramedLink → Type} {ℓ₁ ℓ₂ : FramedLink}
    (h : ℓ₁ = ℓ₂) (v : H ℓ₁) :
    (⟨ℓ₂, h ▸ v⟩ : Σ ℓ, H ℓ) = ⟨ℓ₁, v⟩ := by
  subst h; rfl

private theorem eqRec_tmul {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂) (c : L) (w : A.H ℓ₁) :
    (h ▸ (c ⊗ₜ[K] w) : L ⊗[K] A.H ℓ₂) = c ⊗ₜ[K] (h ▸ w) := by
  subst h; rfl

private theorem eqRec_smul {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂) (c : L) (z : L ⊗[K] A.H ℓ₁) :
    (h ▸ (c • z) : L ⊗[K] A.H ℓ₂) = c • (h ▸ z) := by
  subst h; rfl

private theorem eqRec_add {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂) (z₁ z₂ : L ⊗[K] A.H ℓ₁) :
    (h ▸ (z₁ + z₂) : L ⊗[K] A.H ℓ₂) = (h ▸ z₁) + (h ▸ z₂) := by
  subst h; rfl

private theorem eqRec_symm_eqRec {α : Type} {P : α → Type} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem mem_eqRec_grade (A : LasagnaAlgebra K) {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂)
    (d : ℤ) {v : A.H ℓ₁} (hv : v ∈ A.grade ℓ₁ d) : (h ▸ v) ∈ A.grade ℓ₂ d := by
  subst h; exact hv

private theorem mem_eqRec_fin (A : LasagnaAlgebra K) {n : ℕ} {link : Fin n → FramedLink}
    {i j : Fin n} (h : j = i) (d : ℤ) {v : A.H (link i)} (hv : v ∈ A.grade (link i) d) :
    (h ▸ v : A.H (link j)) ∈ A.grade (link j) d := by
  subst h; exact hv

private theorem mem_eqRec_range {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ₁ ℓ₂ : FramedLink} (h : ℓ₁ = ℓ₂)
    (d : ℤ) {v : L ⊗[K] A.H ℓ₁}
    (hv : v ∈ LinearMap.range ((A.grade ℓ₁ d).subtype.baseChange L)) :
    (h ▸ v) ∈ LinearMap.range ((A.grade ℓ₂ d).subtype.baseChange L) := by
  subst h; exact hv

/-- Transport a label tuple along a reindexing `e : Fin n ≃ Fin n'` with matching links. -/
def transportIsoLabels (H : FramedLink → Type) {n n' : ℕ}
    {link : Fin n → FramedLink} {link' : Fin n' → FramedLink} {e : Fin n ≃ Fin n'}
    (hlink : ∀ i, link' (e i) = link i)
    (v : ∀ i : Fin n, H (link i)) : ∀ j : Fin n', H (link' j) :=
  fun j =>
    ((hlink (e.symm j)).symm.trans (congrArg link' (Equiv.apply_symm_apply e j))) ▸ v (e.symm j)

private theorem transportIsoLabels_apply_equiv {H : FramedLink → Type} {n n' : ℕ}
    {link : Fin n → FramedLink} {link' : Fin n' → FramedLink} {e : Fin n ≃ Fin n'}
    (hlink : ∀ i, link' (e i) = link i)
    (v : ∀ i : Fin n, H (link i)) (i : Fin n) :
    transportIsoLabels H hlink v (e i) = (hlink i).symm ▸ v i := by
  simp only [transportIsoLabels]
  have hs : e.symm (e i) = i := Equiv.symm_apply_apply e i
  generalize_proofs hp
  revert hp
  rw [hs]
  intro hp
  rfl

private theorem transportIsoLabels_update {H : FramedLink → Type} {n n' : ℕ}
    {link : Fin n → FramedLink} {link' : Fin n' → FramedLink} {e : Fin n ≃ Fin n'}
    (hlink : ∀ i, link' (e i) = link i)
    (v : ∀ i : Fin n, H (link i)) (i : Fin n) (x : H (link i)) :
    transportIsoLabels H hlink (Function.update v i x) =
      Function.update (transportIsoLabels H hlink v) (e i) ((hlink i).symm ▸ x) := by
  funext j
  by_cases hj : j = e i
  · subst hj
    rw [transportIsoLabels_apply_equiv, Function.update_self, Function.update_self]
  · have hne : e.symm j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    simp only [transportIsoLabels, Function.update_of_ne hne, Function.update_of_ne hj]

theorem baseChangeEv_isotopic_aux {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (G G' : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) {ε : ℤˣ}
    (h : G.SignedIsotopy (fun ℓ' d => LinearMap.range ((A.grade ℓ' d).subtype.baseChange L)) G' ε) :
    A.baseChangeEv L G = ((ε : ℤ) : L) • A.baseChangeEv L G' := by
  let HL : FramedLink → Type := fun ℓ' => L ⊗[K] A.H ℓ'
  have hsmul_cast : ∀ (z : ℤ) (x : A.H ℓ),
      ((1 : L) ⊗ₜ[K] ((z : K) • x)) = ((z : L) • ((1 : L) ⊗ₜ[K] x)) := fun z x => by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_intCast]
    symm
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  cases h with
  | @ordered Φ e hiso he =>
    have hlink : ∀ i, G'.link (e i) = G.link i := fun i => link_eq_of_tag_eq (hiso.2.1 i)
    have hG'_eq : G' = (G'.withLabels (transportIsoLabels HL hlink G.label)) := by
      cases G'
      simp only [BallFilling.withLabels]
      congr 1
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [transportIsoLabels_apply_equiv]
      exact cast_label_of_tag_eq (hiso.2.1 i)
    let lhsM : MultilinearMap (RingHom.id L)
        (fun i : Fin G.n => L ⊗[K] A.H (G.link i)) (L ⊗[K] A.H ℓ) :=
      multilinearBaseChange L (A.geomEval G.geometry)
    let rhsM : MultilinearMap (RingHom.id L)
        (fun i : Fin G.n => L ⊗[K] A.H (G.link i)) (L ⊗[K] A.H ℓ) :=
      { toFun := fun v => A.baseChangeEv L (G'.withLabels (transportIsoLabels HL hlink v))
        map_update_add' := @fun inst v i x y => by
          cases Subsingleton.elim inst (instDecidableEqFin G.n)
          rw [transportIsoLabels_update, transportIsoLabels_update, transportIsoLabels_update,
            A.eqRec_add (hlink i).symm]
          exact A.baseChangeEv_update_add (G'.withLabels (transportIsoLabels HL hlink v))
            (e i) _ _
        map_update_smul' := @fun inst v i c x => by
          cases Subsingleton.elim inst (instDecidableEqFin G.n)
          rw [transportIsoLabels_update, transportIsoLabels_update, A.eqRec_smul (hlink i).symm]
          simpa only [Filling.updateLabel, BallFilling.withLabels, RingHom.id_apply] using
            A.baseChangeEv_update_smul (G'.withLabels (transportIsoLabels HL hlink v)) (e i) c _ }
    have heqM : lhsM = rhsM := multilinearMap_baseChange_ext fun v => by
      let GK : BallFilling A.H ℓ := G.withLabels v
      let G'K : BallFilling A.H ℓ := G'.withLabels (transportIsoLabels A.H hlink v)
      have hisoK : GK.IsotopicAlong G'K Φ e := by
        refine ⟨hiso.1, fun i => ?_, hiso.2.2⟩
        change (⟨G'.link (e i), transportIsoLabels A.H hlink v (e i)⟩ : Σ ℓ', A.H ℓ') =
          ⟨G.link i, v i⟩
        rw [transportIsoLabels_apply_equiv]
        exact sigma_mk_eqRec (hlink i).symm (v i)
      have hK := A.ev_isotopic GK G'K (.ordered hisoK he)
      simp only [Units.val_one, Int.cast_one, one_smul] at hK
      have hG'_map :
          (G'.withLabels (transportIsoLabels HL hlink (fun i => (1 : L) ⊗ₜ[K] v i))) =
          G'K.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        rw [transportIsoLabels_apply_equiv]
        change (hlink i).symm ▸ ((1 : L) ⊗ₜ[K] v i) =
          (1 : L) ⊗ₜ[K] (transportIsoLabels A.H hlink v (e i))
        rw [transportIsoLabels_apply_equiv, A.eqRec_tmul]
      change A.baseChangeEv L (GK.mapLabels fun _ x => (1 : L) ⊗ₜ[K] x) =
        A.baseChangeEv L (G'.withLabels (transportIsoLabels HL hlink (fun i => (1 : L) ⊗ₜ[K] v i)))
      rw [hG'_map, A.baseChangeEv_one_tmul, A.baseChangeEv_one_tmul, hK]
    simp only [Units.val_one, Int.cast_one, one_smul]
    rw [hG'_eq]
    exact congrArg (fun φ => φ G.label) heqM
  | @homogeneous Φ e hiso degree hd =>
    have hlink : ∀ i, G'.link (e i) = G.link i := fun i => link_eq_of_tag_eq (hiso.2.1 i)
    have hG'_eq : G' = (G'.withLabels (transportIsoLabels HL hlink G.label)) := by
      cases G'
      simp only [BallFilling.withLabels]
      congr 1
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [transportIsoLabels_apply_equiv]
      exact cast_label_of_tag_eq (hiso.2.1 i)
    let inc : ∀ i : Fin G.n, (L ⊗[K] A.grade (G.link i) (degree i)) →ₗ[L] (L ⊗[K] A.H (G.link i)) :=
      fun i => (A.grade (G.link i) (degree i)).subtype.baseChange L
    let ε₀ : ℤˣ := Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e)
    let lhsM : MultilinearMap (RingHom.id L)
        (fun i : Fin G.n => L ⊗[K] A.grade (G.link i) (degree i)) (L ⊗[K] A.H ℓ) :=
      (multilinearBaseChange L (A.geomEval G.geometry)).compLinearMap inc
    let rhsM : MultilinearMap (RingHom.id L)
        (fun i : Fin G.n => L ⊗[K] A.grade (G.link i) (degree i)) (L ⊗[K] A.H ℓ) :=
      ((ε₀ : ℤ) : L) •
        ({ toFun := fun v => A.baseChangeEv L (G'.withLabels (transportIsoLabels HL hlink v))
           map_update_add' := @fun inst v i x y => by
             cases Subsingleton.elim inst (instDecidableEqFin G.n)
             rw [transportIsoLabels_update, transportIsoLabels_update, transportIsoLabels_update,
               A.eqRec_add (hlink i).symm]
             exact A.baseChangeEv_update_add (G'.withLabels (transportIsoLabels HL hlink v))
               (e i) _ _
           map_update_smul' := @fun inst v i c x => by
             cases Subsingleton.elim inst (instDecidableEqFin G.n)
             rw [transportIsoLabels_update, transportIsoLabels_update, A.eqRec_smul (hlink i).symm]
             simpa only [Filling.updateLabel, BallFilling.withLabels, RingHom.id_apply] using
               A.baseChangeEv_update_smul (G'.withLabels (transportIsoLabels HL hlink v))
                 (e i) c _ } :
          MultilinearMap (RingHom.id L)
            (fun i : Fin G.n => L ⊗[K] A.H (G.link i)) (L ⊗[K] A.H ℓ)).compLinearMap inc
    have heqM : lhsM = rhsM := multilinearMap_baseChange_ext fun v => by
      let GK : BallFilling A.H ℓ := G.withLabels (fun i => (v i).val)
      let G'K : BallFilling A.H ℓ :=
        G'.withLabels (transportIsoLabels A.H hlink (fun i => (v i).val))
      have hisoK : GK.IsotopicAlong G'K Φ e := by
        refine ⟨hiso.1, fun i => ?_, hiso.2.2⟩
        change (⟨G'.link (e i),
            transportIsoLabels A.H hlink (fun i => (v i).val) (e i)⟩ : Σ ℓ', A.H ℓ') =
          ⟨G.link i, (v i).val⟩
        rw [transportIsoLabels_apply_equiv]
        exact sigma_mk_eqRec (hlink i).symm (v i).val
      have hK := A.ev_isotopic GK G'K (.homogeneous hisoK degree fun j => (v j).property)
      have hG'_map :
          (G'.withLabels (transportIsoLabels HL hlink (fun i => (1 : L) ⊗ₜ[K] (v i).val))) =
          G'K.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        rw [transportIsoLabels_apply_equiv]
        change (hlink i).symm ▸ ((1 : L) ⊗ₜ[K] (v i).val) =
          (1 : L) ⊗ₜ[K] (transportIsoLabels A.H hlink (fun i => (v i).val) (e i))
        rw [transportIsoLabels_apply_equiv, A.eqRec_tmul]
      change A.baseChangeEv L (GK.mapLabels fun _ x => (1 : L) ⊗ₜ[K] x) =
        ((ε₀ : ℤ) : L) • A.baseChangeEv L
          (G'.withLabels (transportIsoLabels HL hlink (fun i => (1 : L) ⊗ₜ[K] (v i).val)))
      rw [hG'_map, A.baseChangeEv_one_tmul, A.baseChangeEv_one_tmul, hK, hsmul_cast]
      rfl
    choose t ht using hd
    have hG_label : G.label = fun i => inc i (t i) := funext fun i => (ht i).symm
    have hres := congrArg (fun φ => φ t) heqM
    change A.baseChangeEv L (G.withLabels (fun i => inc i (t i))) =
      ((ε₀ : ℤ) : L) • A.baseChangeEv L
        (G'.withLabels (transportIsoLabels HL hlink (fun i => inc i (t i)))) at hres
    rw [← hG_label] at hres
    change A.baseChangeEv L G =
      ((ε₀ : ℤ) : L) •
        A.baseChangeEv L (G'.withLabels (transportIsoLabels HL hlink G.label)) at hres
    rw [← hG'_eq] at hres
    exact hres

/-- Split a label tuple on a substituted filling `G'` into the inner filling `G₀` and the outer
filling `G` (putting `ev G₀` in slot `i`). -/
def splitSubstInner (H : FramedLink → Type) {n n₀ n' : ℕ} {i : Fin n}
    {link₀ : Fin n₀ → FramedLink} {link' : Fin n' → FramedLink}
    {e : Fin n' ≃ {j : Fin n // j ≠ i} ⊕ Fin n₀}
    (hlink₀ : ∀ j : Fin n₀, link' (e.symm (.inr j)) = link₀ j)
    (v : ∀ k : Fin n', H (link' k)) : ∀ j : Fin n₀, H (link₀ j) :=
  fun j => hlink₀ j ▸ v (e.symm (.inr j))

/-- Build the outer-filling labels from the grafted labels and an inner value in slot `i`. -/
def splitSubstOuter (H : FramedLink → Type) {n n₀ n' : ℕ} {i : Fin n}
    {link : Fin n → FramedLink} {link' : Fin n' → FramedLink}
    {e : Fin n' ≃ {j : Fin n // j ≠ i} ⊕ Fin n₀}
    (hlinkF : ∀ j : {j : Fin n // j ≠ i}, link' (e.symm (.inl j)) = link j.val)
    (innerVal : H (link i))
    (v : ∀ k : Fin n', H (link' k)) : ∀ j : Fin n, H (link j) :=
  fun j => if hji : j = i then hji ▸ innerVal else hlinkF ⟨j, hji⟩ ▸ v (e.symm (.inl ⟨j, hji⟩))

private def substOuterMulti {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (G : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) (i : Fin G.n)
    (G₀ : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') (G.link i))
    (G' : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ)
    {e : Fin G'.n ≃ {j : Fin G.n // j ≠ i} ⊕ Fin G₀.n}
    (hlinkF : ∀ j : {j : Fin G.n // j ≠ i}, G'.link (e.symm (.inl j)) = G.link j.val)
    (hlink₀ : ∀ j : Fin G₀.n, G'.link (e.symm (.inr j)) = G₀.link j) :
    MultilinearMap (RingHom.id L) (fun k : Fin G'.n => L ⊗[K] A.H (G'.link k)) (L ⊗[K] A.H ℓ) :=
  let HL : FramedLink → Type := fun ℓ' => L ⊗[K] A.H ℓ'
  let evalOf := fun (v : ∀ k : Fin G'.n, L ⊗[K] A.H (G'.link k)) =>
    let innerVal := A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))
    A.baseChangeEv L (G.withLabels (splitSubstOuter HL hlinkF innerVal v))
  { toFun := evalOf
    map_update_add' := @fun inst v k x y => by
      cases Subsingleton.elim inst (instDecidableEqFin G'.n)
      cases hek : e k with
      | inl j =>
        have hk : k = e.symm (.inl j) := (e.symm_apply_eq.mpr hek.symm).symm
        have hinner : ∀ u, splitSubstInner HL hlink₀ (Function.update v k u) =
            splitSubstInner HL hlink₀ v := by
          intro u; funext r
          have hne : e.symm (.inr r) ≠ k := fun h => by
            have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
            exact Sum.inr_ne_inl this
          simp [splitSubstInner, Function.update_of_ne hne]
        have houter : ∀ u, splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v)))
            (Function.update v k u) =
            Function.update
              (splitSubstOuter HL hlinkF
                (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)
              j.val (hlinkF j ▸ (hk ▸ u)) := by
          intro u; funext s
          by_cases hsj : s = j.val
          · subst hsj
            simp only [splitSubstOuter, dite_eq_right j.property, Function.update_self]
            subst hk; simp
          · by_cases hsi : s = i
            · simp [splitSubstOuter, hsi, Function.update_of_ne hsj]
            · have hne : e.symm (.inl ⟨s, hsi⟩) ≠ k := fun h => by
                have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
                exact hsj (congrArg Subtype.val (Sum.inl.inj this))
              simp [splitSubstOuter, hsi, Function.update_of_ne hsj, Function.update_of_ne hne]
        have hadd : (hlinkF j ▸ (hk ▸ (x + y)) : L ⊗[K] A.H (G.link j.val)) =
            (hlinkF j ▸ (hk ▸ x)) + (hlinkF j ▸ (hk ▸ y)) := by
          subst hk; exact A.eqRec_add (hlinkF j) x y
        simp only [evalOf, hinner, houter, hadd]
        exact A.baseChangeEv_update_add
          (G.withLabels (splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)) j.val _ _
      | inr r =>
        have hk : k = e.symm (.inr r) := (e.symm_apply_eq.mpr hek.symm).symm
        have hinner : ∀ u, splitSubstInner HL hlink₀ (Function.update v k u) =
            Function.update (splitSubstInner HL hlink₀ v) r (hlink₀ r ▸ (hk ▸ u)) := by
          intro u; funext s
          by_cases hsr : s = r
          · subst hsr; simp only [splitSubstInner, Function.update_self]; subst hk; simp
          · have hne : e.symm (.inr s) ≠ k := fun h => by
              have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
              exact hsr (Sum.inr.inj this)
            simp [splitSubstInner, Function.update_of_ne hsr, Function.update_of_ne hne]
        have houter : ∀ iv u, splitSubstOuter HL hlinkF iv (Function.update v k u) =
            Function.update
              (splitSubstOuter HL hlinkF
                (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)
              i iv := by
          intro iv u; funext s
          by_cases hsi : s = i
          · subst hsi; simp [splitSubstOuter]
          · have hne : e.symm (.inl ⟨s, hsi⟩) ≠ k := fun h => by
              have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
              exact Sum.inl_ne_inr this
            simp [splitSubstOuter, hsi, Function.update_of_ne hne]
        have hadd : (hlink₀ r ▸ (hk ▸ (x + y)) : L ⊗[K] A.H (G₀.link r)) =
            (hlink₀ r ▸ (hk ▸ x)) + (hlink₀ r ▸ (hk ▸ y)) := by
          subst hk; exact A.eqRec_add (hlink₀ r) x y
        simp only [evalOf, hinner, houter, hadd]
        have hG₀_add :
            A.baseChangeEv L
              (G₀.withLabels (Function.update (splitSubstInner HL hlink₀ v) r
                ((hlink₀ r ▸ (hk ▸ x)) + (hlink₀ r ▸ (hk ▸ y))))) =
            A.baseChangeEv L
              (G₀.withLabels (Function.update (splitSubstInner HL hlink₀ v) r
                (hlink₀ r ▸ (hk ▸ x)))) +
            A.baseChangeEv L
              (G₀.withLabels (Function.update (splitSubstInner HL hlink₀ v) r
                (hlink₀ r ▸ (hk ▸ y)))) :=
          A.baseChangeEv_update_add
            (G₀.withLabels (splitSubstInner HL hlink₀ v)) r
            (hlink₀ r ▸ (hk ▸ x)) (hlink₀ r ▸ (hk ▸ y))
        rw [hG₀_add]
        exact A.baseChangeEv_update_add
          (G.withLabels (splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)) i _ _
    map_update_smul' := @fun inst v k c x => by
      cases Subsingleton.elim inst (instDecidableEqFin G'.n)
      cases hek : e k with
      | inl j =>
        have hk : k = e.symm (.inl j) := (e.symm_apply_eq.mpr hek.symm).symm
        have hinner : ∀ u, splitSubstInner HL hlink₀ (Function.update v k u) =
            splitSubstInner HL hlink₀ v := by
          intro u; funext r
          have hne : e.symm (.inr r) ≠ k := fun h => by
            have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
            exact Sum.inr_ne_inl this
          simp [splitSubstInner, Function.update_of_ne hne]
        have houter : ∀ u, splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v)))
            (Function.update v k u) =
            Function.update
              (splitSubstOuter HL hlinkF
                (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)
              j.val (hlinkF j ▸ (hk ▸ u)) := by
          intro u; funext s
          by_cases hsj : s = j.val
          · subst hsj
            simp only [splitSubstOuter, dite_eq_right j.property, Function.update_self]
            subst hk; simp
          · by_cases hsi : s = i
            · simp [splitSubstOuter, hsi, Function.update_of_ne hsj]
            · have hne : e.symm (.inl ⟨s, hsi⟩) ≠ k := fun h => by
                have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
                exact hsj (congrArg Subtype.val (Sum.inl.inj this))
              simp [splitSubstOuter, hsi, Function.update_of_ne hsj, Function.update_of_ne hne]
        have hsm : (hlinkF j ▸ (hk ▸ (c • x)) : L ⊗[K] A.H (G.link j.val)) =
            c • (hlinkF j ▸ (hk ▸ x)) := by
          subst hk; exact A.eqRec_smul (hlinkF j) c x
        simp only [evalOf, hinner, houter, hsm]
        simpa only [Filling.updateLabel, BallFilling.withLabels, RingHom.id_apply] using
          A.baseChangeEv_update_smul
            (G.withLabels (splitSubstOuter HL hlinkF
              (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)) j.val c _
      | inr r =>
        have hk : k = e.symm (.inr r) := (e.symm_apply_eq.mpr hek.symm).symm
        have hinner : ∀ u, splitSubstInner HL hlink₀ (Function.update v k u) =
            Function.update (splitSubstInner HL hlink₀ v) r (hlink₀ r ▸ (hk ▸ u)) := by
          intro u; funext s
          by_cases hsr : s = r
          · subst hsr; simp only [splitSubstInner, Function.update_self]; subst hk; simp
          · have hne : e.symm (.inr s) ≠ k := fun h => by
              have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
              exact hsr (Sum.inr.inj this)
            simp [splitSubstInner, Function.update_of_ne hsr, Function.update_of_ne hne]
        have houter : ∀ iv u, splitSubstOuter HL hlinkF iv (Function.update v k u) =
            Function.update
              (splitSubstOuter HL hlinkF
                (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)
              i iv := by
          intro iv u; funext s
          by_cases hsi : s = i
          · subst hsi; simp [splitSubstOuter]
          · have hne : e.symm (.inl ⟨s, hsi⟩) ≠ k := fun h => by
              have := congrArg e h; rw [Equiv.apply_symm_apply, hek] at this
              exact Sum.inl_ne_inr this
            simp [splitSubstOuter, hsi, Function.update_of_ne hne]
        have hsm : (hlink₀ r ▸ (hk ▸ (c • x)) : L ⊗[K] A.H (G₀.link r)) =
            c • (hlink₀ r ▸ (hk ▸ x)) := by
          subst hk; exact A.eqRec_smul (hlink₀ r) c x
        simp only [evalOf, hinner, houter, hsm]
        have hG₀_sm :
            A.baseChangeEv L
              (G₀.withLabels (Function.update (splitSubstInner HL hlink₀ v) r
                (c • (hlink₀ r ▸ (hk ▸ x))))) =
            c • A.baseChangeEv L
              (G₀.withLabels (Function.update (splitSubstInner HL hlink₀ v) r
                (hlink₀ r ▸ (hk ▸ x)))) :=
          A.baseChangeEv_update_smul
            (G₀.withLabels (splitSubstInner HL hlink₀ v)) r c (hlink₀ r ▸ (hk ▸ x))
        rw [hG₀_sm]
        simpa only [Filling.updateLabel, BallFilling.withLabels, RingHom.id_apply] using
          A.baseChangeEv_update_smul
            (G.withLabels (splitSubstOuter HL hlinkF
              (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ v))) v)) i c _ }

private theorem substRecover {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (G : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) (i : Fin G.n)
    (G₀ : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') (G.link i))
    (G' : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ)
    {e : Fin G'.n ≃ {j : Fin G.n // j ≠ i} ⊕ Fin G₀.n}
    (hsub : G.IsSubstAlong i G₀ G' e)
    (hv : A.baseChangeEv L G₀ = G.label i) :
    let HL : FramedLink → Type := fun ℓ' => L ⊗[K] A.H ℓ'
    let hlinkF := fun j => link_eq_of_tag_eq (hsub.1 j).1
    let hlink₀ := fun j => link_eq_of_tag_eq (hsub.2.1 j).1
    ((G₀.withLabels (splitSubstInner HL hlink₀ G'.label)) = G₀) ∧
    ((G.withLabels (splitSubstOuter HL hlinkF (A.baseChangeEv L G₀) G'.label)) = G) := by
  intro HL hlinkF hlink₀
  constructor
  · cases G₀; simp only [BallFilling.withLabels]; congr 1; funext j
    exact eqRec_cast_of_tag_eq (hsub.2.1 j).1
  · cases G; simp only [BallFilling.withLabels]; congr 1; funext j
    simp only [splitSubstOuter]
    by_cases hji : j = i
    · subst hji; simp [hv]
    · simp only [dite_eq_right hji]
      exact eqRec_cast_of_tag_eq (hsub.1 ⟨j, hji⟩).1

theorem baseChangeEv_subst_aux {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink}
    (G : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) (i : Fin G.n)
    (G₀ : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') (G.link i))
    (G' : BallFilling (fun ℓ' => L ⊗[K] A.H ℓ') ℓ) {ε : ℤˣ}
    (hG₀ : G₀.IsInUnitBall)
    (hs : G.SignedSubst
      (fun ℓ' d => LinearMap.range ((A.grade ℓ' d).subtype.baseChange L)) i G₀ G' ε)
    (hv : A.baseChangeEv L G₀ = G.label i) :
    A.baseChangeEv L G = ((ε : ℤ) : L) • A.baseChangeEv L G' := by
  let HL : FramedLink → Type := fun ℓ' => L ⊗[K] A.H ℓ'
  have hsmul_cast : ∀ (z : ℤ) (x : A.H ℓ),
      ((1 : L) ⊗ₜ[K] ((z : K) • x)) = ((z : L) • ((1 : L) ⊗ₜ[K] x)) := fun z x => by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, map_intCast]
    symm
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  cases hs with
  | ordered hord =>
    obtain ⟨e, hmono, hsub⟩ := hord
    let hlinkF := fun j => link_eq_of_tag_eq (hsub.1 j).1
    let hlink₀ := fun j => link_eq_of_tag_eq (hsub.2.1 j).1
    let lhsM := A.substOuterMulti G i G₀ G' hlinkF hlink₀
    let rhsM := multilinearBaseChange L (A.geomEval G'.geometry)
    have heqM : lhsM = rhsM := multilinearMap_baseChange_ext fun v => by
      let G'K : BallFilling A.H ℓ := G'.withLabels v
      let G₀K : BallFilling A.H (G.link i) :=
        G₀.withLabels (splitSubstInner A.H hlink₀ v)
      let GK : BallFilling A.H ℓ :=
        G.withLabels (splitSubstOuter A.H hlinkF (A.ev G₀K) v)
      have hsubK : GK.IsSubstAlong i G₀K G'K e := by
        refine ⟨fun j => ⟨?_, (hsub.1 j).2⟩, fun j => ⟨?_, (hsub.2.1 j).2⟩, hsub.2.2⟩
        · change (⟨G'.link (e.symm (.inl j)), v (e.symm (.inl j))⟩ : Σ ℓ', A.H ℓ') =
            ⟨G.link j.val, splitSubstOuter A.H hlinkF (A.ev G₀K) v j.val⟩
          simp only [splitSubstOuter, dite_eq_right j.property]
          exact (sigma_mk_eqRec (hlinkF j) (v (e.symm (.inl j)))).symm
        · change (⟨G'.link (e.symm (.inr j)), v (e.symm (.inr j))⟩ : Σ ℓ', A.H ℓ') =
            ⟨G₀.link j, hlink₀ j ▸ v (e.symm (.inr j))⟩
          exact (sigma_mk_eqRec (hlink₀ j) (v (e.symm (.inr j)))).symm
      have hvK : A.ev G₀K = GK.label i := by
        change A.ev G₀K = splitSubstOuter A.H hlinkF (A.ev G₀K) v i
        simp [splitSubstOuter]
      have hK := A.ev_subst GK i G₀K G'K hG₀ (.ordered ⟨e, hmono, hsubK⟩) hvK
      simp only [Units.val_one, Int.cast_one, one_smul] at hK
      have hG₀_map :
          (G₀.withLabels (splitSubstInner HL hlink₀ (fun k => (1 : L) ⊗ₜ[K] v k))) =
          G₀K.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j
        exact A.eqRec_tmul (hlink₀ j) 1 (v (e.symm (.inr j)))
      have hG_map :
          (G.withLabels (splitSubstOuter HL hlinkF
              ((1 : L) ⊗ₜ[K] A.ev G₀K) (fun k => (1 : L) ⊗ₜ[K] v k))) =
          GK.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j; simp only [splitSubstOuter, GK, BallFilling.withLabels]
        by_cases hji : j = i
        · subst hji; simp
        · simp only [dite_eq_right hji]
          exact A.eqRec_tmul (hlinkF ⟨j, hji⟩) 1 (v (e.symm (.inl ⟨j, hji⟩)))
      change A.baseChangeEv L
          (G.withLabels (splitSubstOuter HL hlinkF
              (A.baseChangeEv L
                (G₀.withLabels (splitSubstInner HL hlink₀ (fun k => (1 : L) ⊗ₜ[K] v k))))
              (fun k => (1 : L) ⊗ₜ[K] v k))) =
        A.baseChangeEv L (G'K.mapLabels fun _ x => (1 : L) ⊗ₜ[K] x)
      rw [hG₀_map, A.baseChangeEv_one_tmul, hG_map, A.baseChangeEv_one_tmul,
        A.baseChangeEv_one_tmul, hK]
    obtain ⟨hG₀_rec, hG_rec⟩ := A.substRecover G i G₀ G' hsub hv
    simp only [Units.val_one, Int.cast_one, one_smul]
    have hres := congrArg (fun φ => φ G'.label) heqM
    change A.baseChangeEv L
        (G.withLabels (splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ G'.label)))
            G'.label)) = A.baseChangeEv L G' at hres
    rw [hG₀_rec, hG_rec] at hres
    exact hres
  | @homogeneous e hsub outer inner ho hi =>
    let hlinkF := fun j => link_eq_of_tag_eq (hsub.1 j).1
    let hlink₀ := fun j => link_eq_of_tag_eq (hsub.2.1 j).1
    let deg' : Fin G'.n → ℤ :=
      fun k => Sum.elim (fun j : {j : Fin G.n // j ≠ i} => outer j.val) inner (e k)
    let inc : ∀ k : Fin G'.n,
        (L ⊗[K] A.grade (G'.link k) (deg' k)) →ₗ[L] (L ⊗[K] A.H (G'.link k)) :=
      fun k => (A.grade (G'.link k) (deg' k)).subtype.baseChange L
    let ε₀ : ℤˣ := Lasagna.SignedInputs.signOfPositions
      (Sum.elim (fun j : {j : Fin G.n // j ≠ i} => outer j.val) inner)
      (Filling.graftPosition i) (Fin.val ∘ e.symm)
    let lhsM := (A.substOuterMulti G i G₀ G' hlinkF hlink₀).compLinearMap inc
    let rhsM :=
      ((ε₀ : ℤ) : L) • (multilinearBaseChange L (A.geomEval G'.geometry)).compLinearMap inc
    have heqM : lhsM = rhsM := multilinearMap_baseChange_ext fun v => by
      let G'K : BallFilling A.H ℓ := G'.withLabels (fun k => (v k).val)
      let G₀K : BallFilling A.H (G.link i) :=
        G₀.withLabels (splitSubstInner A.H hlink₀ (fun k => (v k).val))
      let GK : BallFilling A.H ℓ :=
        G.withLabels (splitSubstOuter A.H hlinkF (A.ev G₀K) (fun k => (v k).val))
      have hsubK : GK.IsSubstAlong i G₀K G'K e := by
        refine ⟨fun j => ⟨?_, (hsub.1 j).2⟩, fun j => ⟨?_, (hsub.2.1 j).2⟩, hsub.2.2⟩
        · change (⟨G'.link (e.symm (.inl j)), (v (e.symm (.inl j))).val⟩ : Σ ℓ', A.H ℓ') =
            ⟨G.link j.val, splitSubstOuter A.H hlinkF (A.ev G₀K) (fun k => (v k).val) j.val⟩
          simp only [splitSubstOuter, dite_eq_right j.property]
          exact (sigma_mk_eqRec (hlinkF j) (v (e.symm (.inl j))).val).symm
        · change (⟨G'.link (e.symm (.inr j)), (v (e.symm (.inr j))).val⟩ : Σ ℓ', A.H ℓ') =
            ⟨G₀.link j, hlink₀ j ▸ (v (e.symm (.inr j))).val⟩
          exact (sigma_mk_eqRec (hlink₀ j) (v (e.symm (.inr j))).val).symm
      have hiK : ∀ j : Fin G₀K.n, G₀K.label j ∈ A.grade (G₀K.link j) (inner j) := fun j => by
        change hlink₀ j ▸ (v (e.symm (.inr j))).val ∈ A.grade (G₀.link j) (inner j)
        have hvj : (v (e.symm (.inr j))).val ∈ A.grade (G'.link (e.symm (.inr j))) (inner j) := by
          have hdegj : deg' (e.symm (.inr j)) = inner j := by simp [deg']
          exact hdegj ▸ (v (e.symm (.inr j))).property
        exact A.mem_eqRec_grade (hlink₀ j) (inner j) hvj
      let outer' : Fin GK.n → ℤ := fun j => if j = i then ∑ r : Fin G₀K.n, inner r else outer j
      have hoK : ∀ j : Fin GK.n, GK.label j ∈ A.grade (GK.link j) (outer' j) := fun j => by
        by_cases hji : j = i
        · change splitSubstOuter A.H hlinkF (A.ev G₀K) (fun k => (v k).val) j ∈
            A.grade (G.link j) (outer' j)
          simp only [splitSubstOuter, outer', dite_eq_left hji, ite_eq_left hji]
          exact A.mem_eqRec_fin hji _ (A.ev_mem_grade G₀K inner hiK)
        · change splitSubstOuter A.H hlinkF (A.ev G₀K) (fun k => (v k).val) j ∈
            A.grade (G.link j) (outer' j)
          simp only [splitSubstOuter, outer', dite_eq_right hji, ite_eq_right hji]
          have hvj : (v (e.symm (.inl ⟨j, hji⟩))).val ∈
              A.grade (G'.link (e.symm (.inl ⟨j, hji⟩))) (outer j) := by
            have hdegj : deg' (e.symm (.inl ⟨j, hji⟩)) = outer j := by simp [deg']
            exact hdegj ▸ (v (e.symm (.inl ⟨j, hji⟩))).property
          exact A.mem_eqRec_grade (hlinkF ⟨j, hji⟩) (outer j) hvj
      have hsum_eq : (Sum.elim (fun j : {j : Fin GK.n // j ≠ i} => outer' j.val) inner) =
          (Sum.elim (fun j : {j : Fin G.n // j ≠ i} => outer j.val) inner) := by
        funext x
        cases x with
        | inl j => simp [outer', j.property]
        | inr r => rfl
      have hvK : A.ev G₀K = GK.label i := by
        change A.ev G₀K = splitSubstOuter A.H hlinkF (A.ev G₀K) (fun k => (v k).val) i
        simp [splitSubstOuter]
      have hK := A.ev_subst GK i G₀K G'K hG₀ (.homogeneous hsubK outer' inner hoK hiK) hvK
      rw [hsum_eq] at hK
      have hG₀_map :
          (G₀.withLabels (splitSubstInner HL hlink₀ (fun k => (1 : L) ⊗ₜ[K] (v k).val))) =
          G₀K.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j
        exact A.eqRec_tmul (hlink₀ j) 1 (v (e.symm (.inr j))).val
      have hG_map :
          (G.withLabels (splitSubstOuter HL hlinkF
              ((1 : L) ⊗ₜ[K] A.ev G₀K) (fun k => (1 : L) ⊗ₜ[K] (v k).val))) =
          GK.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j; simp only [splitSubstOuter, GK, BallFilling.withLabels]
        by_cases hji : j = i
        · subst hji; simp
        · simp only [dite_eq_right hji]
          exact A.eqRec_tmul (hlinkF ⟨j, hji⟩) 1 (v (e.symm (.inl ⟨j, hji⟩))).val
      change A.baseChangeEv L
          (G.withLabels (splitSubstOuter HL hlinkF
              (A.baseChangeEv L
                (G₀.withLabels (splitSubstInner HL hlink₀ (fun k => (1 : L) ⊗ₜ[K] (v k).val))))
              (fun k => (1 : L) ⊗ₜ[K] (v k).val))) =
        ((ε₀ : ℤ) : L) • A.baseChangeEv L (G'K.mapLabels fun _ x => (1 : L) ⊗ₜ[K] x)
      rw [hG₀_map, A.baseChangeEv_one_tmul, hG_map, A.baseChangeEv_one_tmul,
        A.baseChangeEv_one_tmul, hK, hsmul_cast]
      rfl
    have hmem : ∀ k : Fin G'.n, G'.label k ∈
        LinearMap.range ((A.grade (G'.link k) (deg' k)).subtype.baseChange L) := fun k => by
      cases hek : e k with
      | inl j =>
        have hk : k = e.symm (.inl j) := (e.symm_apply_eq.mpr hek.symm).symm
        have hdegk : deg' k = outer j.val := by simp [deg', hek]
        rw [hdegk]
        subst hk
        rw [cast_label_of_tag_eq (hsub.1 j).1]
        exact A.mem_eqRec_range (hlinkF j).symm (outer j.val) (ho j.val)
      | inr r =>
        have hk : k = e.symm (.inr r) := (e.symm_apply_eq.mpr hek.symm).symm
        have hdegk : deg' k = inner r := by simp [deg', hek]
        rw [hdegk]
        subst hk
        rw [cast_label_of_tag_eq (hsub.2.1 r).1]
        exact A.mem_eqRec_range (hlink₀ r).symm (inner r) (hi r)
    choose t ht using hmem
    have hG'_label : G'.label = fun k => inc k (t k) := funext fun k => (ht k).symm
    obtain ⟨hG₀_rec, hG_rec⟩ := A.substRecover G i G₀ G' hsub hv
    have hres := congrArg (fun φ => φ t) heqM
    change A.baseChangeEv L
        (G.withLabels (splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ (fun k => inc k (t k)))))
            (fun k => inc k (t k)))) =
      ((ε₀ : ℤ) : L) • A.baseChangeEv L (G'.withLabels (fun k => inc k (t k))) at hres
    rw [← hG'_label] at hres
    change A.baseChangeEv L
        (G.withLabels (splitSubstOuter HL hlinkF
            (A.baseChangeEv L (G₀.withLabels (splitSubstInner HL hlink₀ G'.label)))
            G'.label)) = ((ε₀ : ℤ) : L) • A.baseChangeEv L G' at hres
    rw [hG₀_rec, hG_rec] at hres
    exact hres

/-- Scalar extension `A.baseChange L` of a lasagna algebra along a field extension `K → L`. -/
def baseChange (A : LasagnaAlgebra K) (L : Type) [Field L] [Algebra K L] : LasagnaAlgebra L where
  H ℓ := L ⊗[K] A.H ℓ
  grade ℓ h := LinearMap.range ((A.grade ℓ h).subtype.baseChange L)
  grade_internal ℓ := isInternal_baseChange (A.grade ℓ) (A.grade_internal ℓ)
  ev G := A.baseChangeEv L G
  ev_update_add G i v w := A.baseChangeEv_update_add G i v w
  ev_update_smul G i a v := A.baseChangeEv_update_smul G i a v
  ev_isotopic := fun G G' _ h => A.baseChangeEv_isotopic_aux G G' h
  ev_radial {ℓ} G v hr := by
    let HL : FramedLink → Type := fun ℓ' => L ⊗[K] A.H ℓ'
    rcases hr with ⟨hn, r, hrpos, htag, hchart, hsurf, hf⟩
    let i0 : Fin G.n := ⟨0, by omega⟩
    have hj0 : ∀ j : Fin G.n, j = i0 := fun j => Fin.ext (by omega)
    have hlink0 : G.link i0 = ℓ := link_eq_of_tag_eq htag
    have hval0 : G.label i0 = hlink0.symm ▸ v := cast_label_of_tag_eq htag
    let fillOne : ∀ (H : FramedLink → Type), H (G.link i0) → ∀ j : Fin G.n, H (G.link j) :=
      fun H z j => (congrArg G.link (hj0 j).symm) ▸ z
    have hrad : ∀ w : A.H (G.link i0),
        A.baseChangeEv L (G.withLabels (fillOne HL ((1 : L) ⊗ₜ[K] w))) =
        (1 : L) ⊗ₜ[K] (hlink0 ▸ w) := by
      intro w
      let GK : BallFilling A.H ℓ := G.withLabels (fillOne A.H w)
      have hGK_rad : GK.IsRadial (hlink0 ▸ w) := by
        refine ⟨hn, r, hrpos, ?_, hchart, hsurf, hf⟩
        change (⟨G.link i0, fillOne A.H w i0⟩ : Σ ℓ', A.H ℓ') = ⟨ℓ, hlink0 ▸ w⟩
        have hself : fillOne A.H w i0 = w := rfl
        rw [hself]
        exact (sigma_mk_eqRec hlink0 w).symm
      have hK := A.ev_radial GK (hlink0 ▸ w) hGK_rad
      have hmap : G.withLabels (fillOne HL ((1 : L) ⊗ₜ[K] w)) =
          GK.mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
        congr 1; funext j
        have hj := hj0 j; subst hj; rfl
      rw [hmap, A.baseChangeEv_one_tmul, hK]
    let lin : (L ⊗[K] A.H (G.link i0)) →ₗ[L] (L ⊗[K] A.H ℓ) :=
      { toFun := fun z => A.baseChangeEv L (G.withLabels (fillOne HL z))
        map_add' := fun z₁ z₂ => by
          have hupd : ∀ z, fillOne HL z = Function.update (fillOne HL z₁) i0 z := by
            intro z; funext j; have hj := hj0 j; subst hj; simp [fillOne]
          rw [hupd (z₁ + z₂), hupd z₂]
          have := A.baseChangeEv_update_add (G.withLabels (fillOne HL z₁)) i0 z₁ z₂
          simpa only [Filling.updateLabel, BallFilling.withLabels, ← hupd z₁] using this
        map_smul' := fun c z => by
          have hupd : ∀ u, fillOne HL u = Function.update (fillOne HL z) i0 u := by
            intro u; funext j; have hj := hj0 j; subst hj; simp [fillOne]
          rw [hupd (c • z)]
          have := A.baseChangeEv_update_smul (G.withLabels (fillOne HL z)) i0 c z
          simpa only [Filling.updateLabel, BallFilling.withLabels, RingHom.id_apply,
            ← hupd z] using this }
    have hlin : ∀ z, lin z = hlink0 ▸ z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c w =>
        have hc : c ⊗ₜ[K] w = c • ((1 : L) ⊗ₜ[K] w) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc, map_smul, show lin ((1 : L) ⊗ₜ[K] w) = (1 : L) ⊗ₜ[K] (hlink0 ▸ w) from hrad w,
          A.eqRec_smul hlink0, A.eqRec_tmul hlink0]
      | add z₁ z₂ h₁ h₂ =>
        rw [map_add, h₁, h₂, A.eqRec_add hlink0]
    have hG_eq : G = G.withLabels (fillOne HL (G.label i0)) := by
      cases G; simp only [BallFilling.withLabels]; congr 1; funext j
      have hj := hj0 j; subst hj; rfl
    conv_lhs => rw [hG_eq]
    change lin (G.label i0) = v
    rw [hlin, hval0]
    exact eqRec_symm_eqRec (P := HL) hlink0 v
  ev_subst := fun G i G₀ G' _ hG₀ hs hv => A.baseChangeEv_subst_aux G i G₀ G' hG₀ hs hv
  ev_mem_grade {ℓ} G degree hd := by
    let inc : ∀ i : Fin G.n, (L ⊗[K] A.grade (G.link i) (degree i)) →ₗ[L] (L ⊗[K] A.H (G.link i)) :=
      fun i => (A.grade (G.link i) (degree i)).subtype.baseChange L
    let F := (multilinearBaseChange L (A.geomEval G.geometry)).compLinearMap inc
    choose t ht using hd
    have hG_label : G.label = fun i => inc i (t i) := funext fun i => (ht i).symm
    change (multilinearBaseChange L (A.geomEval G.geometry)) G.label ∈
      LinearMap.range ((A.grade ℓ (∑ i, degree i)).subtype.baseChange L)
    rw [hG_label]
    refine multilinearMap_baseChange_mem F _ (fun v => ?_) t
    let GK : BallFilling A.H ℓ := G.withLabels (fun i => (v i).val)
    have hK := A.ev_mem_grade GK degree fun i => (v i).property
    change A.baseChangeEv L (GK.mapLabels fun _ x => (1 : L) ⊗ₜ[K] x) ∈ _
    rw [A.baseChangeEv_one_tmul]
    exact ⟨(1 : L) ⊗ₜ[K] ⟨A.ev GK, hK⟩, rfl⟩

@[simp] theorem baseChange_ev_one_tmul {L : Type} [Field L] [Algebra K L]
    (A : LasagnaAlgebra K) {ℓ : FramedLink} (B : BallFilling A.H ℓ) :
    (A.baseChange L).ev (B.mapLabels fun _ v => (1 : L) ⊗ₜ[K] v) = (1 : L) ⊗ₜ[K] A.ev B :=
  A.baseChangeEv_one_tmul B

end LasagnaAlgebra

namespace LasagnaTheory

variable {K : Type} [Field K]

/-- Scalar extension `T.baseChange L` of a lasagna theory along a field extension `K → L`. -/
def baseChange (T : LasagnaTheory K) (L : Type) [Field L] [Algebra K L] : LasagnaTheory L where
  algebra := T.algebra.baseChange L
  span_empty v := by
    have hmap : Filling.emptyBall (fun ℓ' => L ⊗[K] T.algebra.H ℓ') =
        (Filling.emptyBall T.algebra.H).mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
      dsimp only [Filling.emptyBall, Filling.empty, Filling.mapLabels]
      congr 1
      funext i
      exact i.elim0
    have hempty : (T.algebra.baseChange L).ev (Filling.emptyBall (T.algebra.baseChange L).H) =
        (1 : L) ⊗ₜ[K] T.algebra.ev (Filling.emptyBall T.algebra.H) := by
      change T.algebra.baseChangeEv L (Filling.emptyBall (fun ℓ' => L ⊗[K] T.algebra.H ℓ')) = _
      rw [hmap]
      exact T.algebra.baseChangeEv_one_tmul _
    rw [hempty]
    let v₀ : L ⊗[K] T.algebra.H FramedLink.empty := v
    change ∃ a : L, v₀ = a • ((1 : L) ⊗ₜ[K] T.algebra.ev (Filling.emptyBall T.algebra.H))
    induction v₀ using TensorProduct.inductionOn with
    | tmul c w =>
      obtain ⟨a, rfl⟩ := T.span_empty w
      refine ⟨c * algebraMap K L a, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm]
    | add v₁ v₂ h₁ h₂ =>
      obtain ⟨a₁, rfl⟩ := h₁
      obtain ⟨a₂, rfl⟩ := h₂
      exact ⟨a₁ + a₂, (add_smul a₁ a₂ _).symm⟩
  empty_ne_zero := by
    have hmap : Filling.emptyBall (fun ℓ' => L ⊗[K] T.algebra.H ℓ') =
        (Filling.emptyBall T.algebra.H).mapLabels (fun _ x => (1 : L) ⊗ₜ[K] x) := by
      dsimp only [Filling.emptyBall, Filling.empty, Filling.mapLabels]
      congr 1
      funext i
      exact i.elim0
    have hempty : (T.algebra.baseChange L).ev (Filling.emptyBall (T.algebra.baseChange L).H) =
        (1 : L) ⊗ₜ[K] T.algebra.ev (Filling.emptyBall T.algebra.H) := by
      change T.algebra.baseChangeEv L (Filling.emptyBall (fun ℓ' => L ⊗[K] T.algebra.H ℓ')) = _
      rw [hmap]
      exact T.algebra.baseChangeEv_one_tmul _
    rw [hempty]
    intro h0
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
    have hφ1 : φ 1 = 1 := by
      have := LinearMap.congr_fun hφ 1
      simpa using this
    let proj : (L ⊗[K] T.algebra.H FramedLink.empty) →ₗ[K] T.algebra.H FramedLink.empty :=
      (TensorProduct.lid K _).toLinearMap.comp (φ.rTensor _)
    have hval : proj ((1 : L) ⊗ₜ[K] T.algebra.ev (Filling.emptyBall T.algebra.H)) =
        T.algebra.ev (Filling.emptyBall T.algebra.H) := by
      change (φ 1) • T.algebra.ev (Filling.emptyBall T.algebra.H) = _
      rw [hφ1, one_smul]
    rw [h0, map_zero] at hval
    exact T.empty_ne_zero hval.symm

end LasagnaTheory

/-! ### 4. Unconditional `RationalFillingComparison` for base-changed rational theories -/

namespace RationalFillingComparison

/-- Any rational lasagna theory extended to a characteristic-zero field `k` via `baseChange`
automatically satisfies `RationalFillingComparison` (X l.273–280, 8156–8159). -/
def ofBaseChange (T : LasagnaTheory ℚ) {k : Type} [Field k] [CharZero k]
    {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) :
    RationalFillingComparison (T.baseChange k) K :=
  ofBallComparison (L := T.baseChange k) (K := K) T
    (fun _ => LinearEquiv.refl k _)
    (fun ℓ h => by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨(1 : k) ⊗ₜ[ℚ] ⟨v, hv⟩, rfl⟩
      · rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | tmul c x =>
          change c ⊗ₜ[ℚ] x.val ∈ _
          have hc : c ⊗ₜ[ℚ] x.val = c • ((1 : k) ⊗ₜ[ℚ] x.val) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hc]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
        | add t₁ t₂ h₁ h₂ =>
          change (T.algebra.grade ℓ h).subtype.baseChange k (t₁ + t₂) ∈ _
          rw [map_add]
          exact Submodule.add_mem _ h₁ h₂)
    (fun B => (T.algebra.baseChange_ev_one_tmul B).symm)

end RationalFillingComparison

end ExoticS4
