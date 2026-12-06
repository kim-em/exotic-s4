module

public import ExoticS4.Lib.Annular.PlanarStack
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-!
# Coherence of the planar cut stacking

X l.1757–1759, 3980–3993: the two orders of gluing three planar generators have the same
successor permutation after the canonical reassociation of their arc labels, and give a
natural degree-zero relabelling isomorphism in `FoamCat`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle
open scoped Web

variable {A B D F E₁ E₂ E₃ : Type}

/-- Stacking at the level of the underlying cut permutations. -/
def web (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂) : Web (A ⊕ D) (E₁ ⊕ E₂) :=
  ((X.tensor Y).reglue seam).reindex exterior

@[simp] theorem obj_web {R : Type} [CommRing R] {P : Gl2.Pigments R}
    {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]
    (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) :
    (obj X Y).web = web X.web Y.web := rfl

/-- The exterior outgoing ends are unchanged on the first generator. -/
@[simp] theorem web_out_left (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂) (a : A) :
    (web X Y).out (.inl a) = .inl (X.out (.inl a)) := rfl

/-- The exterior outgoing ends are unchanged on the second generator. -/
@[simp] theorem web_out_right (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂) (d : D) :
    (web X Y).out (.inr d) = .inr (Y.out (.inr d)) := rfl

/-- Successor at an outgoing end on the first generator. -/
theorem web_next_out_left (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂) (c : A ⊕ B) :
    (web X Y).next (.inl (X.out c)) =
      match c with
      | .inl a => .inl (X.next (X.out (.inl a)))
      | .inr b => .inr (Y.next (Y.out (.inl b))) := by
  cases c <;> exact Web.reglue_next_out (X.tensor Y) seam (.inl _)

/-- Successor at an outgoing end on the second generator. -/
theorem web_next_out_right (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂) (c : B ⊕ D) :
    (web X Y).next (.inr (Y.out c)) =
      match c with
      | .inl b => .inl (X.next (X.out (.inr b)))
      | .inr d => .inr (Y.next (Y.out (.inr d))) := by
  cases c <;> exact Web.reglue_next_out (X.tensor Y) seam (.inr _)

/-- Internal arcs on the first generator do not encounter the seam gluing. -/
theorem web_next_internal_left (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂)
    (p : E₁) (hp : p ∉ Set.range X.out) :
    (web X Y).next (.inl p) = .inl (X.next p) := by
  exact Web.reglue_next_of_notMem (X.tensor Y) seam
    (by simpa [Web.tensor, Function.Embedding.sumMap, Set.mem_range] using hp)

/-- Internal arcs on the second generator do not encounter the seam gluing. -/
theorem web_next_internal_right (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂)
    (p : E₂) (hp : p ∉ Set.range Y.out) :
    (web X Y).next (.inr p) = .inr (Y.next p) := by
  exact Web.reglue_next_of_notMem (X.tensor Y) seam
    (by simpa [Web.tensor, Function.Embedding.sumMap, Set.mem_range] using hp)

/-- An arc away from the first middle cut keeps its original successor. -/
theorem web_next_left_away (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂)
    (p : E₁) (hp : ∀ b, X.out (.inr b) ≠ p) :
    (web X Y).next (.inl p) = .inl (X.next p) := by
  by_cases h : p ∈ Set.range X.out
  · rcases h with ⟨a | b, rfl⟩
    · exact web_next_out_left X Y (.inl a)
    · exact (hp b rfl).elim
  · exact web_next_internal_left X Y p h

/-- An arc away from the second middle cut keeps its original successor. -/
theorem web_next_right_away (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂)
    (p : E₂) (hp : ∀ b, Y.out (.inl b) ≠ p) :
    (web X Y).next (.inr p) = .inr (Y.next p) := by
  by_cases h : p ∈ Set.range Y.out
  · rcases h with ⟨b | d, rfl⟩
    · exact (hp b rfl).elim
    · exact web_next_out_right X Y (.inr d)
  · exact web_next_internal_right X Y p h

/-- Admissibility of a stacked web implies admissibility on the left factor. -/
theorem web_adm_left {X : Web (A ⊕ B) E₁} {Y : Web (B ⊕ D) E₂} {σ : E₁ ⊕ E₂ → Bool}
    (hσ : (web X Y).Adm σ) : X.Adm (σ ∘ Sum.inl) := by
  intro p hp
  have hp' : Sum.inl p ∉ Set.range (web X Y).out := by
    rintro ⟨a | d, h⟩
    · exact hp ⟨.inl a, Sum.inl.inj h⟩
    · exact Sum.inr_ne_inl h
  have hnext := web_next_internal_left X Y p hp
  simpa [Function.comp_def, hnext] using hσ (.inl p) hp'

/-- Admissibility of a stacked web implies admissibility on the right factor. -/
theorem web_adm_right {X : Web (A ⊕ B) E₁} {Y : Web (B ⊕ D) E₂} {σ : E₁ ⊕ E₂ → Bool}
    (hσ : (web X Y).Adm σ) : Y.Adm (σ ∘ Sum.inr) := by
  intro p hp
  have hp' : Sum.inr p ∉ Set.range (web X Y).out := by
    rintro ⟨a | d, h⟩
    · exact Sum.inl_ne_inr h
    · exact hp ⟨.inr d, Sum.inr.inj h⟩
  have hnext := web_next_internal_right X Y p hp
  simpa [Function.comp_def, hnext] using hσ (.inr p) hp'

/-- Reassociating three cut stackings preserves the full glued web. -/
theorem web_assoc (X : Web (A ⊕ B) E₁) (Y : Web (B ⊕ D) E₂)
    (Z : Web (D ⊕ F) E₃) :
    (web (web X Y) Z).relabel (Equiv.sumAssoc E₁ E₂ E₃) = web X (web Y Z) := by
  apply Web.ext
  · apply Equiv.ext
    rintro (x | (y | z))
    · simp only [Web.relabel_next, Equiv.sumAssoc_symm_apply_inl,
        web_next_left_away (web X Y) Z (.inl x) (fun _ => Sum.inr_ne_inl)]
      by_cases hx : ∃ b, X.out (.inr b) = x
      · rcases hx with ⟨b, rfl⟩
        have hy : ∀ d, Y.out (.inr d) ≠ Y.out (.inl b) :=
          fun d h => Sum.inr_ne_inl (Y.out.injective h)
        rw [web_next_out_left X Y (.inr b), Equiv.sumAssoc_apply_inl_inr,
          show (web X (web Y Z)).next (.inl (X.out (.inr b))) =
            .inr ((web Y Z).next ((web Y Z).out (.inl b))) from
            web_next_out_left X (web Y Z) (.inr b),
          web_out_left, web_next_left_away Y Z (Y.out (.inl b)) hy]
      · rw [web_next_left_away X Y x (not_exists.mp hx),
          web_next_left_away X (web Y Z) x (not_exists.mp hx),
          Equiv.sumAssoc_apply_inl_inl]
    · simp only [Web.relabel_next, Equiv.sumAssoc_symm_apply_inr_inl]
      by_cases hd : ∃ d, Y.out (.inr d) = y
      · rcases hd with ⟨d, rfl⟩
        have hb : ∀ b, Y.out (.inl b) ≠ Y.out (.inr d) :=
          fun b h => Sum.inl_ne_inr (Y.out.injective h)
        have hb' : ∀ b, (web Y Z).out (.inl b) ≠ .inl (Y.out (.inr d)) :=
          fun b h => hb b (Sum.inl.inj h)
        rw [show (.inl (.inr (Y.out (.inr d))) : (E₁ ⊕ E₂) ⊕ E₃) =
            .inl ((web X Y).out (.inr d)) from rfl,
          web_next_out_left (web X Y) Z (.inr d), Equiv.sumAssoc_apply_inr,
          web_next_right_away X (web Y Z) (.inl (Y.out (.inr d))) hb',
          web_next_out_left Y Z (.inr d)]
      · have hd' : ∀ d, (web X Y).out (.inr d) ≠ .inr y :=
          fun d h => not_exists.mp hd d (Sum.inr.inj h)
        rw [web_next_left_away (web X Y) Z (.inr y) hd']
        by_cases hb : ∃ b, Y.out (.inl b) = y
        · rcases hb with ⟨b, rfl⟩
          rw [web_next_out_right X Y (.inl b), Equiv.sumAssoc_apply_inl_inl,
            show (.inr (.inl (Y.out (.inl b))) : E₁ ⊕ (E₂ ⊕ E₃)) =
              .inr ((web Y Z).out (.inl b)) from rfl,
            web_next_out_right X (web Y Z) (.inl b)]
        · have hb' : ∀ b, (web Y Z).out (.inl b) ≠ .inl y :=
            fun b h => not_exists.mp hb b (Sum.inl.inj h)
          rw [web_next_right_away X Y y (not_exists.mp hb),
            Equiv.sumAssoc_apply_inl_inr,
            web_next_right_away X (web Y Z) (.inl y) hb',
            web_next_left_away Y Z y (not_exists.mp hd)]
    · simp only [Web.relabel_next, Equiv.sumAssoc_symm_apply_inr_inr,
        web_next_right_away X (web Y Z) (.inr z) (fun _ => Sum.inr_ne_inl.symm)]
      by_cases hz : ∃ d, Z.out (.inl d) = z
      · rcases hz with ⟨d, rfl⟩
        have hy : ∀ b, Y.out (.inl b) ≠ Y.out (.inr d) :=
          fun b h => Sum.inl_ne_inr (Y.out.injective h)
        rw [web_next_out_right (web X Y) Z (.inl d)]
        dsimp only
        rw [web_out_right, web_next_right_away X Y (Y.out (.inr d)) hy,
          Equiv.sumAssoc_apply_inl_inr, web_next_out_right Y Z (.inl d)]
      · rw [web_next_right_away (web X Y) Z z (not_exists.mp hz),
          web_next_right_away Y Z z (not_exists.mp hz),
          Equiv.sumAssoc_apply_inr]
  · ext (a | f) <;> rfl

section Foam

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

omit [Invertible (2 : R)] in
/-- Left multiplication by a relabelling matrix evaluates at the pulled-back colouring. -/
private theorem relabelMat_mul_apply {C E E' ι : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] (W : Web C E) (e : E ≃ E')
    (M : Matrix (E' → Bool) ι R) (σ : E → Bool) (τ : ι) :
    ((W.relabelMat e : Matrix _ _ R) ⬝ M) σ τ = Web.chi (W.Adm σ) * M (σ ∘ e.symm) τ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e.symm)]
  · by_cases hA : W.Adm σ <;> simp [Web.relabelMat, Web.chi, hA, Function.comp_def]
  · intro b _ hb
    have hne : b ∘ e ≠ σ := fun h => hb (by ext x; simpa using congrFun h (e.symm x))
    simp [Web.relabelMat, Web.chi, hne]
  · simp

/-- Matrix entries of `PlanarStack.map`. -/
theorem map_val_apply {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ D)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (map f g).val σ τ =
      Web.chi ((web X.web Y.web).Adm σ) *
        (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) := by
  change ((web X.web Y.web).proj ⬝ Web.tmul f.val g.val) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.tmul_apply]

/-- The explicit degree-zero relabelling isomorphism between the two orders of cut stacking. -/
def objAssocIso (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D))
    (Z : FoamCat P k (D ⊕ F)) :
    obj (obj X Y) Z ≅ obj X (obj Y Z) where
  hom := FoamCat.homMk
    ((web (web X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E))
    (by
      have h := IsFoam.relabel (P := P) (k := k)
        (web (web X.web Y.web) Z.web) (Equiv.sumAssoc X.E Y.E Z.E)
      rw [web_assoc X.web Y.web Z.web] at h
      exact h.of_eq (by
        change (0 : ℤ) = (X.shift + (Y.shift + Z.shift)) - ((X.shift + Y.shift) + Z.shift)
        ring))
  inv := FoamCat.homMk
    ((web (web X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E)).transpose
    (by
      have h := IsFoam.relabel (P := P) (k := k)
        ((web (web X.web Y.web) Z.web).relabel (Equiv.sumAssoc X.E Y.E Z.E))
        (Equiv.sumAssoc X.E Y.E Z.E).symm
      rw [← Web.transpose_relabelMat, Web.relabel_relabel_symm] at h
      rw [web_assoc X.web Y.web Z.web] at h
      exact h.of_eq (by
        change (0 : ℤ) = ((X.shift + Y.shift) + Z.shift) - (X.shift + (Y.shift + Z.shift))
        ring))
  hom_inv_id := FoamCat.hom_ext
    ((web (web X.web Y.web) Z.web).relabelMat_mul_transpose (Equiv.sumAssoc X.E Y.E Z.E))
  inv_hom_id := FoamCat.hom_ext (by
    have h := (web (web X.web Y.web) Z.web).transpose_mul_relabelMat
      (Equiv.sumAssoc X.E Y.E Z.E) (R := R)
    rwa [web_assoc X.web Y.web Z.web] at h)

@[simp] theorem objAssocIso_hom_val (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D))
    (Z : FoamCat P k (D ⊕ F)) :
    (objAssocIso X Y Z).hom.val =
      (web (web X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E) := rfl

@[simp] theorem objAssocIso_inv_val (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D))
    (Z : FoamCat P k (D ⊕ F)) :
    (objAssocIso X Y Z).inv.val =
      ((web (web X.web Y.web) Z.web).relabelMat (Equiv.sumAssoc X.E Y.E Z.E)).transpose := rfl

theorem map_assoc_left_apply {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} {Z Z' : FoamCat P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (σ : X.E ⊕ (Y.E ⊕ Z.E) → Bool) (τ : X'.E ⊕ (Y'.E ⊕ Z'.E) → Bool) :
    (map f (map g h)).val σ τ =
      Web.chi ((web X.web (web Y.web Z.web)).Adm σ) *
        (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          (Web.chi ((web Y.web Z.web).Adm (σ ∘ Sum.inr)) *
            (g.val ((σ ∘ Sum.inr) ∘ Sum.inl) ((τ ∘ Sum.inr) ∘ Sum.inl) *
              h.val ((σ ∘ Sum.inr) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr)))) :=
  (map_val_apply f (map g h) σ τ).trans
    (congrArg _ (congrArg _ (map_val_apply g h _ _)))

theorem map_assoc_right_apply {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} {Z Z' : FoamCat P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : (X'.E ⊕ Y'.E) ⊕ Z'.E → Bool) :
    (map (map f g) h).val σ τ =
      Web.chi ((web (web X.web Y.web) Z.web).Adm σ) *
        ((Web.chi ((web X.web Y.web).Adm (σ ∘ Sum.inl)) *
          (f.val ((σ ∘ Sum.inl) ∘ Sum.inl) ((τ ∘ Sum.inl) ∘ Sum.inl) *
            g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inl) ∘ Sum.inr))) *
          h.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) :=
  (map_val_apply (map f g) h σ τ).trans
    (congrArg _ (congrArg (· * _) (map_val_apply f g _ _)))

/-- Naturality of the associativity isomorphism with respect to stacked foam morphisms. -/
theorem objAssocIso_natural {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} {Z Z' : FoamCat P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (objAssocIso X Y Z).hom ≫ map f (map g h) =
      map (map f g) h ≫ (objAssocIso X' Y' Z').hom := by
  apply FoamCat.hom_ext
  ext (σ : (X.E ⊕ Y.E) ⊕ Z.E → Bool) (τ : X'.E ⊕ (Y'.E ⊕ Z'.E) → Bool)
  let e := Equiv.sumAssoc X.E Y.E Z.E
  let e' := Equiv.sumAssoc X'.E Y'.E Z'.E
  let vf : R := f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl)
  let vg : R := g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl)
  let vh : R := h.val (σ ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr)
  change ((web (web X.web Y.web) Z.web).relabelMat e ⬝ (map f (map g h)).val) σ τ =
    ((map (map f g) h).val ⬝ (web (web X'.web Y'.web) Z'.web).relabelMat e') σ τ
  rw [relabelMat_mul_apply, Web.mul_relabelMat_apply, map_assoc_left_apply, map_assoc_right_apply]
  change Web.chi ((web (web X.web Y.web) Z.web).Adm σ) *
      (Web.chi ((web X.web (web Y.web Z.web)).Adm (σ ∘ e.symm)) *
        (vf * (Web.chi ((web Y.web Z.web).Adm ((σ ∘ e.symm) ∘ Sum.inr)) * (vg * vh)))) =
    Web.chi ((web (web X.web Y.web) Z.web).Adm σ) *
        ((Web.chi ((web X.web Y.web).Adm (σ ∘ Sum.inl)) * (vf * vg)) * vh) *
      Web.chi ((web (web X'.web Y'.web) Z'.web).Adm (τ ∘ e'))
  have hadm₁ : (web X.web (web Y.web Z.web)).Adm (σ ∘ e.symm) ↔
      (web (web X.web Y.web) Z.web).Adm σ := by
    rw [← web_assoc X.web Y.web Z.web, Web.relabel_adm]
    simp [e, Function.comp_def]
  by_cases hA : (web (web X.web Y.web) Z.web).Adm σ
  · have hA' : (web X.web (web Y.web Z.web)).Adm (σ ∘ e.symm) := hadm₁.mpr hA
    have hYZ : (web Y.web Z.web).Adm ((σ ∘ e.symm) ∘ Sum.inr) := web_adm_right hA'
    have hXY : (web X.web Y.web).Adm (σ ∘ Sum.inl) := web_adm_left hA
    rw [Web.chi_pos hA, Web.chi_pos hA', Web.chi_pos hYZ, Web.chi_pos hXY]
    by_cases hval : vf * vg * vh = 0
    · have hval' : vf * (vg * vh) = 0 := by simpa [mul_assoc] using hval
      simp [hval, hval']
    · have hsupp : (map (map f g) h).val σ (τ ∘ e') ≠ 0 := by
        rw [map_assoc_right_apply]
        change Web.chi ((web (web X.web Y.web) Z.web).Adm σ) *
            ((Web.chi ((web X.web Y.web).Adm (σ ∘ Sum.inl)) * (vf * vg)) * vh) ≠ 0
        rw [Web.chi_pos hA, Web.chi_pos hXY]
        simpa [mul_assoc] using hval
      have hB : (web (web X'.web Y'.web) Z'.web).Adm (τ ∘ e') :=
        ((map (map f g) h).property.supported σ (τ ∘ e') hsupp).2.1
      rw [Web.chi_pos hB]
      ring
  · have hA' : ¬ (web X.web (web Y.web Z.web)).Adm (σ ∘ e.symm) := fun h => hA (hadm₁.mp h)
    rw [Web.chi_neg hA, Web.chi_neg hA']
    ring

/-- The two-arc-per-strand parallel cylinder on `B ⊕ B`. -/
def unitWeb (B : Type) : Web (B ⊕ B) (B ⊕ B) :=
  ⟨Equiv.sumComm B B, Function.Embedding.refl (B ⊕ B)⟩

/-- The `FoamCat` object of `unitWeb`. -/
def seamUnit (B : Type) [Fintype B] [DecidableEq B] : FoamCat P k (B ⊕ B) :=
  ⟨B ⊕ B, unitWeb B, 0⟩

@[simp] theorem unitWeb_next_inl (b : B) : (unitWeb B).next (.inl b) = .inr b := rfl
@[simp] theorem unitWeb_next_inr (b : B) : (unitWeb B).next (.inr b) = .inl b := rfl

end Foam

end ExoticS4.Annular.PlanarStack
