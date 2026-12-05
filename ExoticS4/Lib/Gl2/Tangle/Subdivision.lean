/-
Subdivision cylinders for the local Reidemeister diagrams (F l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Relations

/-!
# Subdivision cylinders

Inserting an uncut arc changes only the presentation of a web. The birth-saddle cylinder
realizes the corresponding map in the foam lattice used for F l.1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Web

variable {C E : Type} [Fintype E] [DecidableEq E]

/-- Insert an uncut arc immediately before `a`. This changes the presentation of the web,
not its underlying one-manifold (paper F l.1272-1283). -/
def subdivide (W : Web C E) (a : E) : Web C (Option E) :=
  W.addCircle.surgery (some a) none

omit [Fintype E] in
/-- The new arc has the colour of the arc immediately following it. -/
theorem subdivide_adm (W : Web C E) (a : E) (τ : Option E → Bool) :
    (W.subdivide a).Adm τ ↔ W.Adm (τ ∘ some) ∧ τ none = τ (some a) := by
  refine ⟨fun h => ?_, fun h => (surgery_adm_iff h.2.symm).mpr (addCircle_adm.mpr h.1)⟩
  have hn : τ (some a) = τ none := by
    simpa [subdivide, surgery, addCircle] using h none (by simp [subdivide, surgery, addCircle])
  exact ⟨addCircle_adm.mp ((surgery_adm_iff hn).mp h), hn.symm⟩

variable {R : Type*} [CommRing R] (P : Pigments R)

/-- The insertion cylinder is a birth followed by a saddle; its entries are just the
indicator of the extended state. -/
theorem birth_saddle_subdivide (W : Web C E) (a : E) :
    W.birthMat P ⬝ W.addCircle.saddleMat P (some a) none =
      fun σ τ => chi (W.Adm σ ∧ τ ∘ some = σ ∧ τ none = σ a) := by
  ext σ τ
  by_cases hτ : τ ∘ some = σ
  · have ha : τ (some a) = σ a := congrFun hτ a
    by_cases hσ : W.Adm σ <;> by_cases hcol : τ none = σ a <;>
      simp_all [Matrix.mul_diagonal, saddleMat, birthMat, addCircle_adm, chi, eq_comm]
  · simp [Matrix.mul_diagonal, saddleMat, birthMat, chi, hτ]

omit [Fintype E] [DecidableEq E] in
/-- A colouring is determined by its old colours and its value on the inserted arc. -/
theorem eq_extend_iff (τ : Option E → Bool) (b : Bool) (σ : E → Bool) :
    τ = extend b σ ↔ τ none = b ∧ τ ∘ some = σ := by
  exact ⟨fun h => ⟨congrFun h none, congrArg (· ∘ some) h⟩,
    fun h => funext fun x => match x with
      | none => h.1
      | some x => congrFun h.2 x⟩

/-- The subdivision cylinder as an indicator matrix. -/
def insertMat (W : Web C E) (a : E) : Matrix (E → Bool) (Option E → Bool) R :=
  fun σ τ => chi (W.Adm σ ∧ τ = extend (σ a) σ)

/-- The birth-saddle construction realizes the insertion cylinder. -/
theorem birth_saddle_eq_insertMat (W : Web C E) (a : E) :
    W.birthMat P ⬝ W.addCircle.saddleMat P (some a) none = W.insertMat a := by
  rw [birth_saddle_subdivide]
  ext σ τ
  exact chi_congr (by simp [eq_extend_iff, and_comm, and_left_comm])

/-- Left multiplication by the insertion cylinder extends the source colouring uniquely. -/
theorem insertMat_mul_apply {ι : Type*} (W : Web C E) (a : E)
    (M : Matrix (Option E → Bool) ι R) (σ : E → Bool) (τ : ι) :
    (W.insertMat a ⬝ M) σ τ = chi (W.Adm σ) * M (extend (σ a) σ) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (extend (σ a) σ)]
  · by_cases hA : W.Adm σ <;> simp [insertMat, chi, hA]
  · intro b _ hb
    simp [insertMat, chi, hb]
  · simp

/-- Inserting and then removing a subdivision is the identity cylinder. -/
theorem insertMat_mul_transpose (W : Web C E) (a : E) :
    W.insertMat a ⬝ (W.insertMat a).transpose = (W.proj : Matrix _ _ R) := by
  ext σ υ
  rw [Matrix.mul_apply, Finset.sum_eq_single (extend (σ a) σ)]
  · by_cases h : σ = υ
    · subst h
      by_cases hA : W.Adm σ <;> simp [insertMat, chi, hA, proj_apply_self]
    · simp [Matrix.transpose_apply, insertMat, eq_extend_iff, chi, h, proj_apply_ne W h]
  · intro b _ hb
    simp [insertMat, chi, hb]
  · simp

/-- Removing and reinserting a subdivision is also the identity cylinder. -/
theorem transpose_mul_insertMat (W : Web C E) (a : E) :
    (W.insertMat a).transpose ⬝ W.insertMat a = ((W.subdivide a).proj : Matrix _ _ R) := by
  ext σ υ
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · by_cases h : σ = υ
    · subst h
      simp [Matrix.transpose_apply, insertMat, eq_extend_iff, proj_apply_self,
        subdivide_adm, chi_mul_chi]
    · by_cases hs : σ = extend (σ (some a)) (σ ∘ some)
      · have hu : υ ≠ extend (σ (some a)) (σ ∘ some) := fun ht => h (hs.trans ht.symm)
        simp [Matrix.transpose_apply, insertMat, chi, hu, proj_apply_ne _ h]
      · simp [Matrix.transpose_apply, insertMat, chi, hs, proj_apply_ne _ h]
  · intro b _ hb
    simp [Matrix.transpose_apply, insertMat, eq_extend_iff, chi, Ne.symm hb]
  · simp

omit [Fintype E] in
/-- A second surgery at the same pair restores the web. -/
theorem surgery_surgery (W : Web C E) (a b : E) :
    (W.surgery a b).surgery a b = W := by
  simp [surgery, ← mul_assoc]

/-- The saddle matrix is unchanged when the saddle is traversed in reverse. -/
theorem surgery_saddleMat (W : Web C E) (a b : E) :
    (W.surgery a b).saddleMat P a b = W.saddleMat P a b := by
  apply congrArg Matrix.diagonal
  funext σ
  by_cases h : σ a = σ b
  · rw [surgery_adm_iff h]
  · simp [chi, h]

omit [Fintype E] [DecidableEq E] in
/-- Reversing a birth gives the death of the same circle. -/
theorem transpose_birthMat (W : Web C E) : (W.birthMat P).transpose = W.deathMat P := rfl

/-- The reverse cylinder is a saddle followed by a death. -/
theorem saddle_death_eq_transpose_insertMat (W : Web C E) (a : E) :
    (W.subdivide a).saddleMat P (some a) none ⬝ W.deathMat P = (W.insertMat a).transpose := by
  rw [subdivide, surgery_saddleMat, ← birth_saddle_eq_insertMat P W a, Matrix.transpose_mul,
    transpose_birthMat]
  simp only [saddleMat, Matrix.diagonal_transpose]

variable {E' : Type} [Fintype E'] [DecidableEq E']

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Renaming the arcs and then undoing the renaming restores the web. -/
theorem relabel_relabel_symm (W : Web C E) (e : E ≃ E') :
    (W.relabel e).relabel e.symm = W := by
  ext p <;> simp [relabel]

omit [Fintype E'] [DecidableEq E'] in
/-- Right multiplication by a relabelling evaluates the intermediate colouring uniquely. -/
theorem mul_relabelMat_apply (W : Web C E) (e : E ≃ E')
    (M : Matrix ι (E → Bool) R) (σ : ι) (τ : E' → Bool) :
    (M ⬝ W.relabelMat e) σ τ = M σ (τ ∘ e) * chi (W.Adm (τ ∘ e)) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e)]
  all_goals simp [relabelMat, chi, eq_comm]

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- The matrix of the inverse renaming is the transpose matrix. -/
theorem transpose_relabelMat (W : Web C E) (e : E ≃ E') :
    (W.relabelMat e : Matrix _ _ R).transpose = (W.relabel e).relabelMat e.symm := by
  ext σ τ
  apply chi_congr
  rw [relabel_adm, Equiv.comp_symm_eq]
  exact ⟨fun h => ⟨h.2.symm ▸ h.1, h.2.symm⟩, fun h => ⟨h.2.symm ▸ h.1, h.2.symm⟩⟩

omit [DecidableEq E] in
/-- Renaming followed by its reverse is the identity on states. -/
theorem relabelMat_mul_transpose (W : Web C E) (e : E ≃ E') :
    (W.relabelMat e : Matrix _ _ R) ⬝ (W.relabelMat e).transpose = W.proj := by
  classical
  ext σ υ
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e.symm)]
  · by_cases h : σ = υ
    · subst h
      by_cases hA : W.Adm σ <;> simp [relabelMat, Matrix.transpose_apply, chi, hA,
        Function.comp_def, proj_apply_self]
    · simp [relabelMat, Matrix.transpose_apply, chi, Function.comp_def, h, proj_apply_ne W h]
  · intro b _ hb
    simp [relabelMat, chi, ← e.eq_comp_symm b σ, hb]
  · simp

omit [DecidableEq E'] in
/-- The inverse renaming also cancels in the other order. -/
theorem transpose_mul_relabelMat (W : Web C E) (e : E ≃ E') :
    (W.relabelMat e : Matrix _ _ R).transpose ⬝ W.relabelMat e = (W.relabel e).proj := by
  simpa only [← transpose_relabelMat W e, Matrix.transpose_transpose] using
    relabelMat_mul_transpose (W.relabel e) e.symm

end Web

variable {C E : Type} [Fintype E] [DecidableEq E] {R : Type*} [CommRing R]
  {P : Pigments R} {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The insertion cylinder belongs to the degree-zero foam lattice. -/
theorem IsFoam.insertMat (W : Web C E) (a : E) :
    IsFoam P k W (W.subdivide a) 0 (W.insertMat a) := by
  simpa only [Web.birth_saddle_eq_insertMat, Web.subdivide, neg_add_cancel] using
    (IsFoam.birth (P := P) (k := k) W).comp
      (IsFoam.saddle W.addCircle (some a) none (Option.some_ne_none a))

/-- The removal cylinder belongs to the degree-zero foam lattice. -/
theorem IsFoam.transpose_insertMat (W : Web C E) (a : E) :
    IsFoam P k (W.subdivide a) W 0 (W.insertMat a).transpose := by
  have h := (IsFoam.saddle (P := P) (k := k) (W.subdivide a) (some a) none
    (Option.some_ne_none a)).comp (by
      simpa only [Web.subdivide, Web.surgery_surgery] using (IsFoam.death (P := P) (k := k) W))
  simpa only [Web.saddle_death_eq_transpose_insertMat, add_neg_cancel] using h

namespace FoamCat

/-- A presentation of the same web with one additional uncut arc. -/
def subdivide (X : FoamCat P k C) (a : X.E) : FoamCat P k C :=
  ⟨Option X.E, X.web.subdivide a, X.shift⟩

/-- Inserting a subdivision is a degree-zero foam isomorphism, realized by explicit
birth-saddle and saddle-death cylinders (F l.1272-1283). -/
def subdivisionIso (X : FoamCat P k C) (a : X.E) : X ≅ X.subdivide a where
  hom := homMk (X.web.insertMat a) ((IsFoam.insertMat X.web a).of_eq (sub_self X.shift).symm)
  inv := homMk (X.web.insertMat a).transpose
    ((IsFoam.transpose_insertMat X.web a).of_eq (sub_self X.shift).symm)
  hom_inv_id := hom_ext (X.web.insertMat_mul_transpose a)
  inv_hom_id := hom_ext (X.web.transpose_mul_insertMat a)

/-- The same web with different names for its arcs. -/
def relabel {E' : Type} [Fintype E'] [DecidableEq E'] (X : FoamCat P k C) (e : X.E ≃ E') :
    FoamCat P k C := ⟨E', X.web.relabel e, X.shift⟩

/-- Renaming the arcs is a degree-zero foam isomorphism. -/
def relabelIso {E' : Type} [Fintype E'] [DecidableEq E'] (X : FoamCat P k C) (e : X.E ≃ E') :
    X ≅ X.relabel e where
  hom := homMk (X.web.relabelMat e) ((IsFoam.relabel X.web e).of_eq (sub_self X.shift).symm)
  inv := homMk (X.web.relabelMat e).transpose (by
    simpa only [relabel, Web.transpose_relabelMat, Web.relabel_relabel_symm, sub_self] using
      (IsFoam.relabel (P := P) (k := k) (X.web.relabel e) e.symm))
  hom_inv_id := hom_ext (X.web.relabelMat_mul_transpose e)
  inv_hom_id := hom_ext (X.web.transpose_mul_relabelMat e)

end FoamCat
end ExoticS4.Gl2.Tangle
