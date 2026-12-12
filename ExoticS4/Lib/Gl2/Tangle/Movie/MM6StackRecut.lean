/- General three-strand stacking associator and unit recuts for MM6 (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut

/-!
# General three-strand stacking recuts for MM6

Constructs general `FoamCat.WebRecut` / `MovieTool.CubeRecut` chain isomorphisms for
three-strand vertical stacking (`ReidemeisterThree.stack`):

1. `stackAssocRecut`: strict associator `stack (stack A B) C ≅ stack A (stack B C)`.
2. `stackLeftUnitRecut`: left unit `D ≅ stack (.flat strands) D` via three subdivisions.
3. `stackRightUnitRecut`: right unit `D ≅ stack D (.flat strands)` via three subdivisions.
4. `webRecut_inv_val`: every finite `FoamCat.WebRecut` has inverse matrix equal to the
   transpose of its forward matrix.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM6

open CategoryTheory Equiv ReidemeisterThree ReidemeisterDiagram
open MovieTool MovieTool.R3Input MovieTool.R3Placement
open Movie.MM6 (tripleExterior survivingPair pairBoundary pairDisk pairExterior
  matching_through pairEquiv pair_insert_remove mixedStep negativeStep negative_blocks)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Every finite `FoamCat.WebRecut` has inverse matrix equal to the transpose of its
forward matrix. -/
theorem webRecut_inv_val {C : Type} {X Y : FoamCat P k C} (r : FoamCat.WebRecut X Y) :
    r.iso.inv.val = r.iso.hom.val.transpose := by
  induction r with
  | identity X =>
    change X.web.proj = X.web.proj.transpose
    simp only [Web.proj, Matrix.diagonal_transpose]
  | identify h =>
    cases h
    simp only [FoamCat.WebRecut.iso, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
      FoamCat.id_val, Web.proj, Matrix.diagonal_transpose]
  | relabel _ _ => rfl
  | subdivide _ _ => rfl
  | offset _ _ ih => exact ih
  | reverse r ih =>
    change r.iso.hom.val = r.iso.inv.val.transpose
    rw [ih, Matrix.transpose_transpose]
  | «then» r s ih1 ih2 =>
    simp only [FoamCat.WebRecut.iso_then, Iso.trans_hom, Iso.trans_inv, FoamCat.comp_val,
      Matrix.transpose_mul, ih1, ih2]

/-! ### 1. General stacking associator -/

/-- The underlying three-strand identity web of `strands`. -/
abbrev strandsWeb : Web (Fin 3) (Fin 3) := ⟨1, Function.Embedding.refl (Fin 3)⟩

/-- Stacked object of two three-strand foam objects. -/
abbrev stackObj (X Y : FoamCat P k (Fin 3)) : FoamCat P k (Fin 3) :=
  (FoamCat.reindex stackingBoundary).obj
    ((FoamCat.reglue (sumComm (Fin 3) (Fin 3))).obj (FoamCat.tensorObj X Y))

/-- Stacked morphism of two three-strand foam morphisms. -/
def stackHom {X X' Y Y' : FoamCat P k (Fin 3)} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackObj X Y ⟶ stackObj X' Y' :=
  (FoamCat.reindex stackingBoundary).map
    ((FoamCat.reglue (sumComm (Fin 3) (Fin 3))).map (FoamCat.tensorHom f g))

private theorem stackWeb_next_internal_right {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F)
    (p : F) (hp : p ∉ Set.range V.out) :
    (stackWeb W V).next (.inr p) = .inr (V.next p) :=
  Web.reglue_next_of_notMem (W.tensor V) (sumComm (Fin 3) (Fin 3))
    (by simpa [Web.tensor, Set.mem_range] using hp)

/-- Outgoing ends of a stacked three-strand web. -/
theorem stackWeb_out {E F : Type} (W : Web (Fin 3) E) (V : Web (Fin 3) F) (c : Fin 3) :
    (stackWeb W V).out c = if c = 2 then .inr (V.out c) else .inl (W.out c) := by
  fin_cases c <;> rfl

/-- Left projection of admissibility on a stacked web. -/
theorem stackWeb_adm_left {E F : Type} {U : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) : U.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

/-- Right projection of admissibility on a stacked web. -/
theorem stackWeb_adm_right {E F : Type} {U : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) : V.Adm (σ ∘ Sum.inr) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).2

private theorem notMem_stackWeb_out_inl {E F : Type} (U : Web (Fin 3) E) (V : Web (Fin 3) F)
    {x : E} (h0 : x ≠ U.out 0) (h1 : x ≠ U.out 1) :
    Sum.inl x ∉ Set.range (stackWeb U V).out := by
  rintro ⟨c, hc⟩
  fin_cases c
  · exact h0 (Sum.inl_injective hc).symm
  · exact h1 (Sum.inl_injective hc).symm
  · exact Sum.inr_ne_inl hc

private theorem notMem_stackWeb_out_inr {E F : Type} (U : Web (Fin 3) E) (V : Web (Fin 3) F)
    {y : F} (h2 : y ≠ V.out 2) :
    Sum.inr y ∉ Set.range (stackWeb U V).out := by
  rintro ⟨c, hc⟩
  fin_cases c
  · exact Sum.inl_ne_inr hc
  · exact Sum.inl_ne_inr hc
  · exact h2 (Sum.inr_injective hc).symm

/-- Vertical stacking of three-strand webs is strictly associative up to `Equiv.sumAssoc`. -/
theorem stackWeb_assoc {E₁ E₂ E₃ : Type}
    (U : Web (Fin 3) E₁) (V : Web (Fin 3) E₂) (W : Web (Fin 3) E₃) :
    (stackWeb (stackWeb U V) W).relabel (sumAssoc E₁ E₂ E₃) =
      stackWeb U (stackWeb V W) := by
  apply Web.ext
  · apply Equiv.ext
    rintro (x | y | z)
    · by_cases hx : x ∈ Set.range U.out
      · obtain ⟨c, rfl⟩ := hx
        fin_cases c
        · change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next
            (.inl ((stackWeb U V).out 0))) =
            (stackWeb U (stackWeb V W)).next (.inl (U.out 0))
          rw [stackWeb_next_upper, stackWeb_next_upper]
          exact congrArg Sum.inr (stackWeb_next_upper V W 0).symm
        · change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next
            (.inl ((stackWeb U V).out 1))) =
            (stackWeb U (stackWeb V W)).next (.inl (U.out 1))
          rw [stackWeb_next_upper, stackWeb_next_upper]
          exact congrArg Sum.inr (stackWeb_next_upper V W 1).symm
        · have hm := notMem_stackWeb_out_inl U V
            (fun h => (by decide : (2 : Fin 3) ≠ 0) (U.out.injective h))
            (fun h => (by decide : (2 : Fin 3) ≠ 1) (U.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inl (U.out 2)))) =
            (stackWeb U (stackWeb V W)).next (.inl (U.out 2))
          rw [stackWeb_next_internal _ W _ hm, stackWeb_next_upper U V 2, stackWeb_next_upper]
          exact congrArg Sum.inr (stackWeb_next_lower V W 2).symm
      · have hm := notMem_stackWeb_out_inl U V (fun h => hx ⟨0, h.symm⟩) (fun h => hx ⟨1, h.symm⟩)
        change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inl x))) =
          (stackWeb U (stackWeb V W)).next (.inl x)
        rw [stackWeb_next_internal _ W _ hm, stackWeb_next_internal U V x hx,
          stackWeb_next_internal U _ x hx]
        rfl
    · by_cases hy : y ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hy
        fin_cases c
        · have hm := notMem_stackWeb_out_inr U V
            (fun h => (by decide : (0 : Fin 3) ≠ 2) (V.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inr (V.out 0)))) =
            (stackWeb U (stackWeb V W)).next (.inr ((stackWeb V W).out 0))
          rw [stackWeb_next_internal _ W _ hm, stackWeb_next_lower U V 0, stackWeb_next_lower]
          rfl
        · have hm := notMem_stackWeb_out_inr U V
            (fun h => (by decide : (1 : Fin 3) ≠ 2) (V.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inr (V.out 1)))) =
            (stackWeb U (stackWeb V W)).next (.inr ((stackWeb V W).out 1))
          rw [stackWeb_next_internal _ W _ hm, stackWeb_next_lower U V 1, stackWeb_next_lower]
          rfl
        · have hm := notMem_stackWeb_out_inl V W
            (fun h => (by decide : (2 : Fin 3) ≠ 0) (V.out.injective h))
            (fun h => (by decide : (2 : Fin 3) ≠ 1) (V.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next
            (.inl ((stackWeb U V).out 2))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inl (V.out 2)))
          rw [stackWeb_next_upper, stackWeb_next_internal_right U _ _ hm,
            stackWeb_next_upper V W 2]
          rfl
      · have hm₁ := notMem_stackWeb_out_inr U V (fun h => hy ⟨2, h.symm⟩)
        have hm₂ := notMem_stackWeb_out_inl V W
          (fun h => hy ⟨0, h.symm⟩) (fun h => hy ⟨1, h.symm⟩)
        change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inl (.inr y))) =
          (stackWeb U (stackWeb V W)).next (.inr (.inl y))
        rw [stackWeb_next_internal _ W _ hm₁, stackWeb_next_internal_right U V y hy,
          stackWeb_next_internal_right U _ _ hm₂, stackWeb_next_internal V W y hy]
        rfl
    · by_cases hz : z ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hz
        fin_cases c
        · have hm := notMem_stackWeb_out_inr V W
            (fun h => (by decide : (0 : Fin 3) ≠ 2) (W.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr (W.out 0))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inr (W.out 0)))
          rw [stackWeb_next_lower, stackWeb_next_internal_right U _ _ hm,
            stackWeb_next_lower V W 0]
          exact congrArg (sumAssoc E₁ E₂ E₃ ∘ Sum.inl) (stackWeb_next_upper U V 0)
        · have hm := notMem_stackWeb_out_inr V W
            (fun h => (by decide : (1 : Fin 3) ≠ 2) (W.out.injective h))
          change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr (W.out 1))) =
            (stackWeb U (stackWeb V W)).next (.inr (.inr (W.out 1)))
          rw [stackWeb_next_lower, stackWeb_next_internal_right U _ _ hm,
            stackWeb_next_lower V W 1]
          exact congrArg (sumAssoc E₁ E₂ E₃ ∘ Sum.inl) (stackWeb_next_upper U V 1)
        · change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr (W.out 2))) =
            (stackWeb U (stackWeb V W)).next (.inr ((stackWeb V W).out 2))
          rw [stackWeb_next_lower, stackWeb_next_lower]
          exact congrArg (sumAssoc E₁ E₂ E₃ ∘ Sum.inl) (stackWeb_next_lower U V 2)
      · have hm := notMem_stackWeb_out_inr V W (fun h => hz ⟨2, h.symm⟩)
        change sumAssoc E₁ E₂ E₃ ((stackWeb (stackWeb U V) W).next (.inr z)) =
          (stackWeb U (stackWeb V W)).next (.inr (.inr z))
        rw [stackWeb_next_internal_right _ W z hz, stackWeb_next_internal_right U _ _ hm,
          stackWeb_next_internal_right V W z hz]
        rfl
  · apply Function.Embedding.ext
    intro c
    fin_cases c <;> rfl

/-- Object equality for reassociating three stacked foam objects. -/
theorem stackObj_assoc (X Y Z : FoamCat P k (Fin 3)) :
    (stackObj (stackObj X Y) Z).relabel (sumAssoc X.E Y.E Z.E) =
      stackObj X (stackObj Y Z) := by
  change (⟨X.E ⊕ (Y.E ⊕ Z.E), (stackWeb (stackWeb X.web Y.web) Z.web).relabel _,
    X.shift + Y.shift + Z.shift⟩ : FoamCat P k (Fin 3)) =
    ⟨X.E ⊕ (Y.E ⊕ Z.E), stackWeb X.web (stackWeb Y.web Z.web),
      X.shift + (Y.shift + Z.shift)⟩
  rw [stackWeb_assoc, add_assoc]

/-- The finite web recut reassociating three stacked foam objects. -/
def stackAssocWebRecut (X Y Z : FoamCat P k (Fin 3)) :
    FoamCat.WebRecut (stackObj (stackObj X Y) Z) (stackObj X (stackObj Y Z)) :=
  (FoamCat.WebRecut.relabel (stackObj (stackObj X Y) Z) (sumAssoc X.E Y.E Z.E)).then
    (.identify (stackObj_assoc X Y Z))

/-- Composing with `eqToHom` on the same arc type preserves the underlying matrix. -/
theorem comp_identify_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k (Fin 3)} {W W' : Web (Fin 3) E} {n m : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k (Fin 3)) = ⟨E, W', m⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k (Fin 3))) :
    (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- Matrix of the stacking associator web recut. -/
theorem stackAssocWebRecut_val (X Y Z : FoamCat P k (Fin 3)) :
    (stackAssocWebRecut X Y Z).iso.hom.val =
      (stackWeb (stackWeb X.web Y.web) Z.web).relabelMat (sumAssoc X.E Y.E Z.E) := by
  change (((stackObj (stackObj X Y) Z).relabelIso (sumAssoc X.E Y.E Z.E)).hom ≫
    eqToHom (stackObj_assoc X Y Z)).val = _
  exact comp_identify_val (stackObj_assoc X Y Z) _

/-- Matrix entry formula for `stackHom`. -/
theorem stackHom_val {X X' Y Y' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (stackHom f g).val σ τ =
      Web.chi ((stackWeb X.web Y.web).Adm σ) *
        (f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) := by
  change ((stackWeb X.web Y.web).proj ⬝ Web.tmul f.val g.val) σ τ = _
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul]

private theorem stackAssoc_natural {X X' Y Y' Z Z' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    stackHom (stackHom f g) h ≫ (stackAssocWebRecut X' Y' Z').iso.hom =
      (stackAssocWebRecut X Y Z).iso.hom ≫ stackHom f (stackHom g h) := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val, stackAssocWebRecut_val, stackAssocWebRecut_val]
  ext σ τ
  rw [Web.mul_relabelMat_apply]
  have hrm : ((stackWeb (stackWeb X.web Y.web) Z.web).relabelMat (sumAssoc X.E Y.E Z.E) ⬝
      (stackHom f (stackHom g h)).val) σ τ =
      Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ) *
        (stackHom f (stackHom g h)).val (σ ∘ (sumAssoc X.E Y.E Z.E).symm) τ := by
    classical
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ (sumAssoc X.E Y.E Z.E).symm)]
    · have hself : (σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ sumAssoc X.E Y.E Z.E = σ := by
        funext x; simp
      simp only [Web.relabelMat, hself, and_true]
    · intro b _ hb
      have hne : b ∘ sumAssoc X.E Y.E Z.E ≠ σ := fun he => hb (by funext x; simp [← he])
      simp [Web.relabelMat, Web.chi, hne]
    · simp
  rw [hrm]
  have hAdmR : (stackWeb X.web (stackWeb Y.web Z.web)).Adm (σ ∘ (sumAssoc X.E Y.E Z.E).symm) ↔
      (stackWeb (stackWeb X.web Y.web) Z.web).Adm σ := by
    rw [← stackWeb_assoc, Web.relabel_adm]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
  change (stackHom (stackHom f g) h).val σ (τ ∘ sumAssoc X'.E Y'.E Z'.E) *
      Web.chi ((stackWeb (stackWeb X'.web Y'.web) Z'.web).Adm (τ ∘ sumAssoc X'.E Y'.E Z'.E)) = _
  rw [stackHom_val (stackHom f g) h, stackHom_val f g,
    stackHom_val f (stackHom g h), stackHom_val g h]
  change (Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ) *
      ((Web.chi ((stackWeb X.web Y.web).Adm (σ ∘ Sum.inl)) *
        (f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inl) ∘ Sum.inl) *
         g.val ((σ ∘ Sum.inl) ∘ Sum.inr) (((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inl) ∘ Sum.inr))) *
       h.val (σ ∘ Sum.inr) ((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inr))) *
      Web.chi ((stackWeb (stackWeb X'.web Y'.web) Z'.web).Adm (τ ∘ sumAssoc X'.E Y'.E Z'.E)) =
    Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ) *
      (Web.chi ((stackWeb X.web (stackWeb Y.web Z.web)).Adm (σ ∘ (sumAssoc X.E Y.E Z.E).symm)) *
        (f.val ((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inl) (τ ∘ Sum.inl) *
          (Web.chi ((stackWeb Y.web Z.web).Adm ((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr)) *
            (g.val (((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) ∘ Sum.inl)
              ((τ ∘ Sum.inr) ∘ Sum.inl) *
             h.val (((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) ∘ Sum.inr)
              ((τ ∘ Sum.inr) ∘ Sum.inr)))))
  by_cases hσ : (stackWeb (stackWeb X.web Y.web) Z.web).Adm σ
  · have hXY : (stackWeb X.web Y.web).Adm (σ ∘ Sum.inl) := stackWeb_adm_left hσ
    have hR : (stackWeb X.web (stackWeb Y.web Z.web)).Adm (σ ∘ (sumAssoc X.E Y.E Z.E).symm) :=
      hAdmR.mpr hσ
    have hYZ : (stackWeb Y.web Z.web).Adm ((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) :=
      stackWeb_adm_right hR
    have hcomp :
        f.val ((σ ∘ Sum.inl) ∘ Sum.inl)
            (((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inl) ∘ Sum.inl) *
          g.val ((σ ∘ Sum.inl) ∘ Sum.inr)
            (((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inl) ∘ Sum.inr) *
          h.val (σ ∘ Sum.inr) ((τ ∘ sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inr) =
        f.val ((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inl) (τ ∘ Sum.inl) *
          (g.val (((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) ∘ Sum.inl)
            ((τ ∘ Sum.inr) ∘ Sum.inl) *
           h.val (((σ ∘ (sumAssoc X.E Y.E Z.E).symm) ∘ Sum.inr) ∘ Sum.inr)
            ((τ ∘ Sum.inr) ∘ Sum.inr)) := by
      simp only [Function.comp_def, sumAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Sum.elim_inl, Sum.elim_inr, mul_assoc]
    by_cases hτ : (stackWeb (stackWeb X'.web Y'.web) Z'.web).Adm (τ ∘ sumAssoc X'.E Y'.E Z'.E)
    · rw [Web.chi_pos hσ, Web.chi_pos hXY, Web.chi_pos hR, Web.chi_pos hYZ, Web.chi_pos hτ]
      simp only [one_mul, mul_one]
      exact hcomp
    · have hzero : (stackHom (stackHom f g) h).val σ (τ ∘ sumAssoc X'.E Y'.E Z'.E) = 0 := by
        by_contra hne
        exact hτ ((stackHom (stackHom f g) h).property.supported _ _ hne).2.1
      rw [stackHom_val (stackHom f g) h, stackHom_val f g] at hzero
      change Web.chi ((stackWeb (stackWeb X.web Y.web) Z.web).Adm σ) *
        ((Web.chi ((stackWeb X.web Y.web).Adm (σ ∘ Sum.inl)) * _) * _) = 0 at hzero
      rw [Web.chi_pos hσ, Web.chi_pos hXY, one_mul, one_mul] at hzero
      rw [Web.chi_pos hσ, Web.chi_pos hXY, Web.chi_pos hR, Web.chi_pos hYZ, Web.chi_neg hτ]
      simp only [one_mul, mul_zero]
      rw [← hcomp, hzero]
  · rw [Web.chi_neg hσ]
    simp only [zero_mul]

/-- Differential entry formula for stacked diagrams. -/
theorem stack_d_apply (A B : Diagram P k (Fin 3))
    (i₁ j₁ : A.complex.X.ι) (i₂ j₂ : B.complex.X.ι) :
    (stack A B).complex.d (i₁, i₂) (j₁, j₂) =
      stackHom (A.complex.d i₁ j₁) ((𝟙 B.complex.X) i₂ j₂) +
      stackHom (A.complex.sgn i₁ j₁) (B.complex.d i₂ j₂) := by
  change (FoamCat.reindex stackingBoundary).map
    ((FoamCat.reglue (sumComm (Fin 3) (Fin 3))).map
      (FoamCat.tensor.map (A.complex.d i₁ j₁) ((𝟙 B.complex.X) i₂ j₂) +
       FoamCat.tensor.map (A.complex.sgn i₁ j₁) (B.complex.d i₂ j₂))) = _
  simp only [Functor.map_add]
  rfl

private theorem stack_id_apply (A B : Diagram P k (Fin 3))
    (i₁ j₁ : A.complex.X.ι) (i₂ j₂ : B.complex.X.ι) :
    (𝟙 (stack A B).complex.X) (i₁, i₂) (j₁, j₂) =
      stackHom ((𝟙 A.complex.X) i₁ j₁) ((𝟙 B.complex.X) i₂ j₂) := by
  by_cases h₁ : i₁ = j₁
  · subst j₁
    by_cases h₂ : i₂ = j₂
    · subst j₂
      rw [Mat_.id_apply_self, Mat_.id_apply_self, Mat_.id_apply_self]
      change 𝟙 (stackObj _ _) = (FoamCat.reindex stackingBoundary).map
        ((FoamCat.reglue _).map (FoamCat.tensor.map (𝟙 _) (𝟙 _)))
      rw [FoamCat.tensor.map_id, (FoamCat.reglue _).map_id,
        (FoamCat.reindex stackingBoundary).map_id]
      rfl
    · have hne : (i₁, i₂) ≠ (i₁, j₂) := fun h => h₂ (congrArg Prod.snd h)
      rw [Mat_.id_apply_of_ne _ _ _ hne, Mat_.id_apply_of_ne _ _ _ h₂]
      change 0 = (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
        (FoamCat.tensor.map _ 0))
      simp only [Pairing.map_zero_right, Functor.map_zero]
  · have hne : (i₁, i₂) ≠ (j₁, j₂) := fun h => h₁ (congrArg Prod.fst h)
    rw [Mat_.id_apply_of_ne _ _ _ hne, Mat_.id_apply_of_ne _ _ _ h₁]
    change 0 = (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
      (FoamCat.tensor.map 0 _))
    simp only [Pairing.map_zero_left, Functor.map_zero]

private theorem foam_nsmul_val {C : Type} {X Y : FoamCat P k C} (n : ℕ) (f : X ⟶ Y) :
    (n • f).val = n • f.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, FoamCat.add_val, ih, succ_nsmul]

private theorem foam_zsmul_val {C : Type} {X Y : FoamCat P k C} (z : ℤ) (f : X ⟶ Y) :
    (z • f).val = z • f.val := by
  cases z with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using foam_nsmul_val n f
  | negSucc n =>
    simp only [negSucc_zsmul, FoamCat.neg_val, foam_nsmul_val]

private theorem stackHom_smul_left {X X' Y Y' : FoamCat P k (Fin 3)} (z : ℤ)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom (z • f) g = z • stackHom f g := by
  apply FoamCat.hom_ext
  ext σ τ
  simp only [stackHom_val, foam_zsmul_val, Matrix.smul_apply, zsmul_eq_mul]
  ring

private theorem stackHom_smul_right {X X' Y Y' : FoamCat P k (Fin 3)} (z : ℤ)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    stackHom f (z • g) = z • stackHom f g := by
  apply FoamCat.hom_ext
  ext σ τ
  simp only [stackHom_val, foam_zsmul_val, Matrix.smul_apply, zsmul_eq_mul]
  ring

private theorem stackHom_add_left {X X' Y Y' : FoamCat P k (Fin 3)}
    (f₁ f₂ : X ⟶ X') (g : Y ⟶ Y') :
    stackHom (f₁ + f₂) g = stackHom f₁ g + stackHom f₂ g := by
  change (FoamCat.reindex stackingBoundary).map
    ((FoamCat.reglue _).map (FoamCat.tensor.map (f₁ + f₂) g)) = _
  rw [Pairing.map_add_left, Functor.map_add, Functor.map_add]
  rfl

private theorem stackHom_add_right {X X' Y Y' : FoamCat P k (Fin 3)}
    (f : X ⟶ X') (g₁ g₂ : Y ⟶ Y') :
    stackHom f (g₁ + g₂) = stackHom f g₁ + stackHom f g₂ := by
  change (FoamCat.reindex stackingBoundary).map
    ((FoamCat.reglue _).map (FoamCat.tensor.map f (g₁ + g₂))) = _
  rw [Pairing.map_add_right, Functor.map_add, Functor.map_add]
  rfl

private theorem stack_sgn_apply (A B : Diagram P k (Fin 3))
    (i₁ j₁ : A.complex.X.ι) (i₂ j₂ : B.complex.X.ι) :
    (stack A B).complex.sgn (i₁, i₂) (j₁, j₂) =
      stackHom (A.complex.sgn i₁ j₁) (B.complex.sgn i₂ j₂) := by
  unfold Cx.sgn
  rw [stack_id_apply]
  change ((A.complex.deg i₁ + B.complex.deg i₂).negOnePow : ℤ) •
      stackHom ((𝟙 A.complex.X) i₁ j₁) ((𝟙 B.complex.X) i₂ j₂) =
    stackHom (((A.complex.deg i₁).negOnePow : ℤ) • ((𝟙 A.complex.X) i₁ j₁))
      (((B.complex.deg i₂).negOnePow : ℤ) • ((𝟙 B.complex.X) i₂ j₂))
  rw [Int.negOnePow_add, Units.val_mul, mul_zsmul, stackHom_smul_left, stackHom_smul_right]

/-- Differential commutation for the three-strand stacking associator. -/
theorem stackAssoc_edge (A B C : Diagram P k (Fin 3))
    (i₁ j₁ : A.complex.X.ι) (i₂ j₂ : B.complex.X.ι) (i₃ j₃ : C.complex.X.ι) :
    (stack (stack A B) C).complex.d ((i₁, i₂), i₃) ((j₁, j₂), j₃) ≫
        (stackAssocWebRecut (A.complex.X.X j₁) (B.complex.X.X j₂) (C.complex.X.X j₃)).iso.hom =
      (stackAssocWebRecut (A.complex.X.X i₁) (B.complex.X.X i₂) (C.complex.X.X i₃)).iso.hom ≫
        (stack A (stack B C)).complex.d (i₁, (i₂, i₃)) (j₁, (j₂, j₃)) := by
  rw [stack_d_apply (stack A B) C, stack_d_apply A B, stack_sgn_apply A B,
    stack_d_apply A (stack B C), stack_d_apply B C, stack_id_apply B C,
    stackHom_add_left, stackHom_add_right, Preadditive.add_comp, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add,
    stackAssoc_natural, stackAssoc_natural, stackAssoc_natural, add_assoc]

/-- Associator `CubeRecut` for stacking any three three-strand diagrams. -/
def stackAssocRecut (A B C : Diagram P k (Fin 3)) :
    CubeRecut (stack (stack A B) C).complex (stack A (stack B C)).complex where
  vertex := prodAssoc A.complex.X.ι B.complex.X.ι C.complex.X.ι
  term p := stackAssocWebRecut (A.complex.X.X p.1.1) (B.complex.X.X p.1.2) (C.complex.X.X p.2)
  degree p := by
    change A.complex.deg p.1.1 + (B.complex.deg p.1.2 + C.complex.deg p.2) =
      (A.complex.deg p.1.1 + B.complex.deg p.1.2) + C.complex.deg p.2
    exact (add_assoc _ _ _).symm
  edge := fun ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩ =>
    stackAssoc_edge A B C i₁ j₁ i₂ j₂ i₃ j₃

/-! ### 2. Left and right unit recuts for stacking `strands` -/

/-- State extension for stacking `strands` on top of a three-strand web. -/
def extendStackLeft {E : Type} (W : Web (Fin 3) E) (σ : E → Bool) : Fin 3 ⊕ E → Bool :=
  Sum.elim (fun c => if c = 2 then W.bdIn σ 2 else W.bdOut σ c) σ

/-- State extension for stacking `strands` below a three-strand web. -/
def extendStackRight {E : Type} (W : Web (Fin 3) E) (σ : E → Bool) : E ⊕ Fin 3 → Bool :=
  Sum.elim σ (fun c => if c = 2 then W.bdOut σ 2 else W.bdIn σ c)

/-- Arc relabelling after three subdivisions for `stackWeb strandsWeb W`. -/
def stackLeftUnitEquiv {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Option (Option (Option E)) ≃ Fin 3 ⊕ E where
  toFun
    | none => .inl 2
    | some none => .inr (W.out 1)
    | some (some none) => .inr (W.out 0)
    | some (some (some p)) =>
        if p = W.out 0 then .inl 0 else if p = W.out 1 then .inl 1 else .inr p
  invFun
    | .inl 0 => some (some (some (W.out 0)))
    | .inl 1 => some (some (some (W.out 1)))
    | .inl 2 => none
    | .inr p =>
        if p = W.out 0 then some (some none)
        else if p = W.out 1 then some none
        else some (some (some p))
  left_inv := by
    have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
    rintro (_ | (_ | (_ | p)))
    · rfl
    · simp [h01.symm]
    · simp
    · by_cases h0 : p = W.out 0
      · subst h0; simp
      · by_cases h1 : p = W.out 1
        · subst h1; simp [h0]
        · simp [h0, h1]
  right_inv := by
    have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
    rintro (c | p)
    · fin_cases c
      · simp
      · simp [h01.symm]
      · rfl
    · by_cases h0 : p = W.out 0
      · subst h0; simp
      · by_cases h1 : p = W.out 1
        · subst h1; simp [h0]
        · simp [h0, h1]

/-- Second subdivision stage for `stackLeftUnitWebRecut`. -/
def stackLeftStage2 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Web (Fin 3) (Option (Option E)) :=
  (W.subdivide (W.out 0)).subdivide (some (W.out 1))

/-- Third subdivision site for `stackLeftUnitWebRecut`. -/
def stackLeftSite3 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Option (Option E) :=
  (stackLeftStage2 W).next ((stackLeftStage2 W).out 2)

private theorem stackLeftStage2_next {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    (stackLeftStage2 W).next (some none) = some (some (W.out 0)) ∧
    (stackLeftStage2 W).next none = some (some (W.out 1)) ∧
    ∀ p : E, (stackLeftStage2 W).next (some (some p)) =
      if W.next p = W.out 0 then some none
      else if W.next p = W.out 1 then none
      else some (some (W.next p)) := by
  have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
  refine ⟨?_, ?_, ?_⟩
  · simp [stackLeftStage2, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def, h01]
  · simp [stackLeftStage2, Web.subdivide, Web.surgery, Web.addCircle]
  · intro p
    by_cases h0 : W.next p = W.out 0
    · simp [stackLeftStage2, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def, h0]
    · by_cases h1 : W.next p = W.out 1
      · simp [stackLeftStage2, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def, h1]
      · simp [stackLeftStage2, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def, h0, h1]

private theorem stackLeftWeb_eq {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    ((stackLeftStage2 W).subdivide (stackLeftSite3 W)).relabel (stackLeftUnitEquiv W) =
      stackWeb strandsWeb W := by
  have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
  have h02 : W.out 0 ≠ W.out 2 := fun h => by cases W.out.injective h
  have h12 : W.out 1 ≠ W.out 2 := fun h => by cases W.out.injective h
  have h2 := stackLeftStage2_next W
  let f : E → Option (Option E) := fun p =>
    if p = W.out 0 then some none else if p = W.out 1 then none else some (some p)
  have hf_eq (p : E) : stackLeftUnitEquiv W (some (f p)) = .inr p := by
    by_cases h0 : p = W.out 0
    · subst h0; simp [f, stackLeftUnitEquiv]
    · by_cases h1 : p = W.out 1
      · subst h1; simp [f, stackLeftUnitEquiv, h0]
      · simp [f, stackLeftUnitEquiv, h0, h1]
  have hf_inj : Function.Injective f := fun x y h => by
    have := congrArg (fun t => stackLeftUnitEquiv W (some t)) h
    rw [hf_eq, hf_eq] at this
    exact Sum.inr_injective this
  have hsite : stackLeftSite3 W = f (W.next (W.out 2)) := h2.2.2 (W.out 2)
  have hswap (x : Option (Option E)) (hx : x ≠ stackLeftSite3 W) :
      swap (some (stackLeftSite3 W)) none (some x) = some x :=
    swap_apply_of_ne_of_ne (fun h => hx (Option.some_injective _ h)) (Option.some_ne_none x)
  apply Web.ext
  · apply Equiv.ext
    rintro (c | p)
    · fin_cases c
      · rw [Web.relabel_next]
        erw [stackWeb_next_upper strandsWeb W 0]
        have hne : f (W.next (W.out 0)) ≠ stackLeftSite3 W := by
          rw [hsite]; exact fun h => h02 (W.next.injective (hf_inj h))
        change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
          (some ((stackLeftStage2 W).next (some (some (W.out 0)))))) = _
        rw [h2.2.2 (W.out 0)]; change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
          (some (f (W.next (W.out 0))))) = _
        rw [hswap _ hne, hf_eq]
      · rw [Web.relabel_next]
        erw [stackWeb_next_upper strandsWeb W 1]
        have hne : f (W.next (W.out 1)) ≠ stackLeftSite3 W := by
          rw [hsite]; exact fun h => h12 (W.next.injective (hf_inj h))
        change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
          (some ((stackLeftStage2 W).next (some (some (W.out 1)))))) = _
        rw [h2.2.2 (W.out 1)]; change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
          (some (f (W.next (W.out 1))))) = _
        rw [hswap _ hne, hf_eq]
      · rw [Web.relabel_next]
        erw [stackWeb_next_upper strandsWeb W 2]
        change stackLeftUnitEquiv W (some (stackLeftSite3 W)) = _
        rw [hsite, hf_eq]
    · by_cases h0 : p = W.out 0
      · subst h0
        rw [Web.relabel_next, stackWeb_next_lower strandsWeb W 0]
        have hinv : (stackLeftUnitEquiv W).symm (.inr (W.out 0)) = some (some none) := by
          simp [stackLeftUnitEquiv]
        rw [hinv]
        have hne : some (some (W.out 0)) ≠ stackLeftSite3 W := by
          rw [hsite]; intro h
          have := congrArg (fun t => stackLeftUnitEquiv W (some t)) h
          rw [hf_eq] at this; simp [stackLeftUnitEquiv] at this
        change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
          (some ((stackLeftStage2 W).next (some none)))) = _
        rw [h2.1, hswap _ hne]; simp [stackLeftUnitEquiv]
      · by_cases h1 : p = W.out 1
        · subst h1
          rw [Web.relabel_next, stackWeb_next_lower strandsWeb W 1]
          have hinv : (stackLeftUnitEquiv W).symm (.inr (W.out 1)) = some none := by
            simp [stackLeftUnitEquiv, h01.symm]
          rw [hinv]
          have hne : some (some (W.out 1)) ≠ stackLeftSite3 W := by
            rw [hsite]; intro h
            have := congrArg (fun t => stackLeftUnitEquiv W (some t)) h
            rw [hf_eq] at this; simp [stackLeftUnitEquiv, h01.symm] at this
          change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
            (some ((stackLeftStage2 W).next none))) = _
          rw [h2.2.1, hswap _ hne]; simp [stackLeftUnitEquiv, h01.symm]
        · by_cases h2p : p = W.out 2
          · subst h2p
            rw [Web.relabel_next, stackWeb_next_lower strandsWeb W 2]
            have hinv : (stackLeftUnitEquiv W).symm (.inr (W.out 2)) =
                some (some (some (W.out 2))) := by
              simp [stackLeftUnitEquiv, h02.symm, h12.symm]
            rw [hinv]
            change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
              (some ((stackLeftStage2 W).next (some (some (W.out 2)))))) = _
            rw [show (stackLeftStage2 W).next (some (some (W.out 2))) = stackLeftSite3 W from rfl,
              swap_apply_left]
            rfl
          · have hp : p ∉ Set.range W.out := by
              rintro ⟨c, rfl⟩
              fin_cases c <;> first | exact h0 rfl | exact h1 rfl | exact h2p rfl
            have hinv : (stackLeftUnitEquiv W).symm (.inr p) = some (some (some p)) := by
              simp [stackLeftUnitEquiv, h0, h1]
            rw [Web.relabel_next, hinv, stackWeb_next_internal_right _ W p hp]
            have hne : f (W.next p) ≠ stackLeftSite3 W := by
              rw [hsite]; exact fun h => h2p (W.next.injective (hf_inj h))
            change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
              (some ((stackLeftStage2 W).next (some (some p))))) = _
            rw [h2.2.2 p]; change stackLeftUnitEquiv W (swap (some (stackLeftSite3 W)) none
              (some (f (W.next p)))) = _
            rw [hswap _ hne, hf_eq]
  · apply Function.Embedding.ext
    intro c
    rw [Web.relabel_out, stackWeb_out]
    fin_cases c
    · change stackLeftUnitEquiv W (some (some (some (W.out 0)))) = .inl 0
      simp [stackLeftUnitEquiv]
    · change stackLeftUnitEquiv W (some (some (some (W.out 1)))) = .inl 1
      simp [stackLeftUnitEquiv, h01.symm]
    · change stackLeftUnitEquiv W (some (some (some (W.out 2)))) = .inr (W.out 2)
      simp [stackLeftUnitEquiv, h02.symm, h12.symm]

/-- Object equality for the three-subdivision left unit recut. -/
theorem stackLeftUnit_obj (X : FoamCat P k (Fin 3)) :
    ((((X.subdivide (X.web.out 0)).subdivide (some (X.web.out 1))).subdivide
      (stackLeftSite3 X.web)).relabel (stackLeftUnitEquiv X.web)) =
      stackObj strands X := by
  change (⟨Fin 3 ⊕ X.E, ((stackLeftStage2 X.web).subdivide (stackLeftSite3 X.web)).relabel
      (stackLeftUnitEquiv X.web), X.shift⟩ : FoamCat P k (Fin 3)) =
    ⟨Fin 3 ⊕ X.E, stackWeb strandsWeb X.web, 0 + X.shift⟩
  rw [stackLeftWeb_eq, zero_add]

/-- The finite 3-subdivision web recut identifying `X` with `stackObj strands X`. -/
def stackLeftUnitWebRecut (X : FoamCat P k (Fin 3)) :
    FoamCat.WebRecut X (stackObj strands X) :=
  let X₁ := X.subdivide (X.web.out 0)
  let X₂ := X₁.subdivide (some (X.web.out 1))
  let X₃ := X₂.subdivide (stackLeftSite3 X.web)
  (FoamCat.WebRecut.subdivide X (X.web.out 0)).then
    ((FoamCat.WebRecut.subdivide X₁ (some (X.web.out 1))).then
      ((FoamCat.WebRecut.subdivide X₂ (stackLeftSite3 X.web)).then
        ((FoamCat.WebRecut.relabel X₃ (stackLeftUnitEquiv X.web)).then
          (.identify (stackLeftUnit_obj X)))))

/-- Matrix entries of `stackLeftUnitWebRecut`: extends `σ` by `extendStackLeft`. -/
theorem stackLeftUnitWebRecut_val (X : FoamCat P k (Fin 3))
    (σ : X.E → Bool) (τ : Fin 3 ⊕ X.E → Bool) :
    (stackLeftUnitWebRecut X).iso.hom.val σ τ =
      Web.chi (X.web.Adm σ ∧ τ = extendStackLeft X.web σ) := by
  let W := X.web
  let W₁ := W.subdivide (W.out 0)
  let W₂ := W₁.subdivide (some (W.out 1))
  let a₃ := stackLeftSite3 W
  let W₃ := W₂.subdivide a₃
  let e := stackLeftUnitEquiv W
  have hcomp : (stackLeftUnitWebRecut X).iso.hom.val =
      W.insertMat (W.out 0) ⬝ (W₁.insertMat (some (W.out 1)) ⬝
        (W₂.insertMat a₃ ⬝ W₃.relabelMat e)) := by
    simp only [stackLeftUnitWebRecut, FoamCat.WebRecut.iso_then, Iso.trans_hom, ← Category.assoc]
    erw [comp_identify_val (stackLeftUnit_obj X)]
    simp only [FoamCat.WebRecut.iso, FoamCat.comp_val, Matrix.mul_assoc]
    rfl
  rw [hcomp, Web.insertMat_mul_apply, Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  let σ₁ := Web.extend (σ (W.out 0)) σ
  let σ₂ := Web.extend (σ₁ (some (W.out 1))) σ₁
  let σ₃ := Web.extend (σ₂ a₃) σ₂
  have hσ₃ : ∀ x, σ₃ (e.symm x) = extendStackLeft W σ x := by
    have hsite : a₃ = (if W.next (W.out 2) = W.out 0 then some none
        else if W.next (W.out 2) = W.out 1 then none else some (some (W.next (W.out 2)))) :=
      (stackLeftStage2_next W).2.2 (W.out 2)
    have h2val : σ₂ a₃ = W.bdIn σ 2 := by
      rw [hsite]
      by_cases h0 : W.next (W.out 2) = W.out 0
      · simp [h0, σ₂, σ₁, Web.extend, Web.bdIn]
      · by_cases h1 : W.next (W.out 2) = W.out 1
        · simp [h1, σ₂, σ₁, Web.extend, Web.bdIn]
        · simp [h0, h1, σ₂, σ₁, Web.extend, Web.bdIn]
    rintro (c | p)
    · fin_cases c
      · simp [e, stackLeftUnitEquiv, σ₃, σ₂, σ₁, Web.extend, extendStackLeft, Web.bdOut]
      · simp [e, stackLeftUnitEquiv, σ₃, σ₂, σ₁, Web.extend, extendStackLeft, Web.bdOut]
      · simp [e, stackLeftUnitEquiv, σ₃, Web.extend, extendStackLeft, h2val]
    · by_cases h0 : p = W.out 0
      · subst h0
        simp [e, stackLeftUnitEquiv, σ₃, σ₂, σ₁, Web.extend, extendStackLeft]
      · by_cases h1 : p = W.out 1
        · subst h1
          simp [e, stackLeftUnitEquiv, h0, σ₃, σ₂, σ₁, Web.extend, extendStackLeft]
        · simp [e, stackLeftUnitEquiv, h0, h1, σ₃, σ₂, σ₁, Web.extend, extendStackLeft]
  by_cases hA : W.Adm σ
  · have hA₁ : W₁.Adm σ₁ := (Web.subdivide_adm W (W.out 0) σ₁).mpr ⟨hA, rfl⟩
    have hA₂ : W₂.Adm σ₂ := (Web.subdivide_adm W₁ (some (W.out 1)) σ₂).mpr ⟨hA₁, rfl⟩
    have hA₃ : W₃.Adm σ₃ := (Web.subdivide_adm W₂ a₃ σ₃).mpr ⟨hA₂, rfl⟩
    have heq : τ ∘ e = σ₃ ↔ τ = extendStackLeft W σ := by
      constructor
      · intro h; funext x; rw [← hσ₃ x, ← h]; simp
      · intro h; funext x; rw [h]; exact (hσ₃ (e x)).symm.trans (by simp)
    change Web.chi (W.Adm σ) * (Web.chi (W₁.Adm σ₁) *
      (Web.chi (W₂.Adm σ₂) * Web.chi (W₃.Adm σ₃ ∧ τ ∘ e = σ₃))) =
      Web.chi (W.Adm σ ∧ τ = extendStackLeft W σ)
    rw [Web.chi_pos hA, Web.chi_pos hA₁, Web.chi_pos hA₂, one_mul, one_mul, one_mul]
    exact Web.chi_congr (by simp [hA, hA₃, heq])
  · change Web.chi (W.Adm σ) * _ = Web.chi (W.Adm σ ∧ τ = extendStackLeft W σ)
    rw [Web.chi_neg hA, zero_mul, Web.chi_neg (fun h => hA h.1)]

private theorem stackLeftUnit_natural {X Y : FoamCat P k (Fin 3)} (f : X ⟶ Y) :
    f ≫ (stackLeftUnitWebRecut Y).iso.hom =
      (stackLeftUnitWebRecut X).iso.hom ≫ stackHom (𝟙 strands) f := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val]
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hR : (∑ ξ : Fin 3 ⊕ X.E → Bool,
      (stackLeftUnitWebRecut X).iso.hom.val σ ξ * (stackHom (𝟙 strands) f).val ξ τ) =
      Web.chi (X.web.Adm σ) * (stackHom (𝟙 strands) f).val (extendStackLeft X.web σ) τ := by
    rw [Finset.sum_eq_single (extendStackLeft X.web σ)]
    · rw [stackLeftUnitWebRecut_val]
      simp only [and_true]
    · intro ξ _ hξ
      rw [stackLeftUnitWebRecut_val]
      simp [Web.chi, hξ]
    · simp
  have hL : (∑ ξ : Y.E → Bool, f.val σ ξ * (stackLeftUnitWebRecut Y).iso.hom.val ξ τ) =
      f.val σ (τ ∘ Sum.inr) *
        Web.chi (Y.web.Adm (τ ∘ Sum.inr) ∧ τ = extendStackLeft Y.web (τ ∘ Sum.inr)) := by
    rw [Finset.sum_eq_single (τ ∘ Sum.inr)]
    · rw [stackLeftUnitWebRecut_val]
    · intro ξ _ hξ
      rw [stackLeftUnitWebRecut_val]
      have hne : τ ≠ extendStackLeft Y.web ξ := fun h =>
        hξ (by funext p; exact (congrFun h (.inr p)).symm)
      simp [Web.chi, hne]
    · simp
  erw [hL, hR]
  rw [stackHom_val]
  by_cases hf : f.val σ (τ ∘ Sum.inr) = 0
  · simp [extendStackLeft, hf]
  · obtain ⟨hX, hY, hout, hin⟩ := f.property.supported σ (τ ∘ Sum.inr) hf
    have hAdm : (stackWeb (strands (P := P) (k := k)).web X.web).Adm
        (extendStackLeft X.web σ) := by
      have h1 : (stackLeftUnitWebRecut X).iso.hom.val σ (extendStackLeft X.web σ) ≠ 0 := by
        rw [stackLeftUnitWebRecut_val, Web.chi_pos ⟨hX, rfl⟩]
        intro h0
        apply hf
        simpa [h0] using (mul_one (f.val σ (τ ∘ Sum.inr))).symm
      exact ((stackLeftUnitWebRecut X).iso.hom.property.supported _ _ h1).2.1
    have hExt : extendStackLeft Y.web (τ ∘ Sum.inr) =
        Sum.elim (fun c => if c = 2 then X.web.bdIn σ 2 else X.web.bdOut σ c) (τ ∘ Sum.inr) := by
      funext x
      rcases x with c | p
      · simp [extendStackLeft, hout, hin]
      · rfl
    have hmatch : τ = extendStackLeft Y.web (τ ∘ Sum.inr) ↔
        (fun c => if c = 2 then X.web.bdIn σ 2 else X.web.bdOut σ c) = τ ∘ Sum.inl := by
      rw [hExt]
      constructor
      · intro h; funext c; exact (congrFun h (.inl c)).symm
      · intro h; funext x; rcases x with c | p
        · exact (congrFun h c).symm
        · rfl
    have hstr : (𝟙 (strands (P := P) (k := k)) : strands ⟶ strands).val
        (extendStackLeft X.web σ ∘ Sum.inl) (τ ∘ Sum.inl) =
        Web.chi ((fun c => if c = 2 then X.web.bdIn σ 2 else X.web.bdOut σ c) = τ ∘ Sum.inl) := by
      rw [FoamCat.id_val]
      by_cases he : (fun c => if c = 2 then X.web.bdIn σ 2 else X.web.bdOut σ c) = τ ∘ Sum.inl
      · have he' : extendStackLeft X.web σ ∘ Sum.inl = τ ∘ Sum.inl := he
        rw [he', Web.proj_apply_self, Web.chi_pos he]
        exact Web.chi_pos (fun _ hp => (hp ⟨_, rfl⟩).elim)
      · have he' : extendStackLeft X.web σ ∘ Sum.inl ≠ τ ∘ Sum.inl := he
        rw [Web.proj_apply_ne _ he', Web.chi_neg he]
    have htr : extendStackLeft X.web σ ∘ Sum.inr = σ := rfl
    rw [Web.chi_pos hX, Web.chi_pos hAdm, hstr, htr, one_mul, one_mul]
    by_cases he : (fun c => if c = 2 then X.web.bdIn σ 2 else X.web.bdOut σ c) = τ ∘ Sum.inl
    · rw [Web.chi_pos he, Web.chi_pos ⟨hY, hmatch.mpr he⟩, mul_one, one_mul]
    · rw [Web.chi_neg he, Web.chi_neg (fun h => he (hmatch.mp h.2)), mul_zero, zero_mul]

/-- Left unit `CubeRecut`: stacking `.flat strands` on top of any diagram `D`. -/
def stackLeftUnitRecut (D : Diagram P k (Fin 3)) :
    CubeRecut D.complex (stack (.flat strands) D).complex where
  vertex := { toFun := fun i => ((), i), invFun := Prod.snd, left_inv := fun _ => rfl,
              right_inv := fun ⟨(), _⟩ => rfl }
  term i := stackLeftUnitWebRecut (D.complex.X.X i)
  degree i := by change (0 : ℤ) + D.complex.deg i = D.complex.deg i; exact zero_add _
  edge i j := by
    change D.complex.d i j ≫ (stackLeftUnitWebRecut (D.complex.X.X j)).iso.hom =
      (stackLeftUnitWebRecut (D.complex.X.X i)).iso.hom ≫
        (stack (.flat strands) D).complex.d ((), i) ((), j)
    rw [stack_d_apply (.flat strands) D]
    have hd0 : (Diagram.flat (strands (P := P) (k := k))).complex.d () () = 0 := rfl
    have hsgn : (Diagram.flat (strands (P := P) (k := k))).complex.sgn () () = 𝟙 strands := by
      simp [Cx.sgn, Diagram.complex, Cx.single, Mat_.id_apply_self]
    rw [hd0, hsgn]
    have hz : stackHom (0 : strands (P := P) (k := k) ⟶ strands) ((𝟙 D.complex.X) i j) = 0 := by
      change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
        (FoamCat.tensor.map 0 _)) = 0
      simp only [Pairing.map_zero_left, Functor.map_zero]
    rw [hz, zero_add]
    exact stackLeftUnit_natural (D.complex.d i j)

/-- Arc relabelling after three subdivisions for `stackWeb W strandsWeb`. -/
def stackRightUnitEquiv {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Option (Option (Option E)) ≃ E ⊕ Fin 3 where
  toFun
    | none => .inr 1
    | some none => .inr 0
    | some (some none) => .inl (W.out 2)
    | some (some (some p)) => if p = W.out 2 then .inr 2 else .inl p
  invFun
    | .inr 0 => some none
    | .inr 1 => none
    | .inr 2 => some (some (some (W.out 2)))
    | .inl p => if p = W.out 2 then some (some none) else some (some (some p))
  left_inv := by
    rintro (_ | (_ | (_ | p)))
    · rfl
    · rfl
    · simp
    · by_cases h2 : p = W.out 2
      · subst h2; simp
      · simp [h2]
  right_inv := by
    rintro (p | c)
    · by_cases h2 : p = W.out 2
      · subst h2; simp
      · simp [h2]
    · fin_cases c <;> simp

/-- First subdivision stage for `stackRightUnitWebRecut`. -/
def stackRightStage1 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Web (Fin 3) (Option E) :=
  W.subdivide (W.out 2)

/-- Second subdivision site for `stackRightUnitWebRecut`. -/
def stackRightSite2 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Option E :=
  (stackRightStage1 W).next ((stackRightStage1 W).out 0)

/-- Second subdivision stage for `stackRightUnitWebRecut`. -/
def stackRightStage2 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Web (Fin 3) (Option (Option E)) :=
  (stackRightStage1 W).subdivide (stackRightSite2 W)

/-- Third subdivision site for `stackRightUnitWebRecut`. -/
def stackRightSite3 {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    Option (Option E) :=
  (stackRightStage2 W).next ((stackRightStage2 W).out 1)

private theorem stackRightStage1_next {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    (stackRightStage1 W).next none = some (W.out 2) ∧
    ∀ p : E, (stackRightStage1 W).next (some p) =
      if W.next p = W.out 2 then none else some (W.next p) := by
  refine ⟨by simp [stackRightStage1, Web.subdivide, Web.surgery, Web.addCircle], fun p => ?_⟩
  by_cases h : W.next p = W.out 2 <;>
    simp [stackRightStage1, Web.subdivide, Web.surgery, Web.addCircle, swap_apply_def, h]

private theorem stackRightWeb_eq {E : Type} [DecidableEq E] (W : Web (Fin 3) E) :
    ((stackRightStage2 W).subdivide (stackRightSite3 W)).relabel (stackRightUnitEquiv W) =
      stackWeb W strandsWeb := by
  have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
  have h02 : W.out 0 ≠ W.out 2 := fun h => by cases W.out.injective h
  have h12 : W.out 1 ≠ W.out 2 := fun h => by cases W.out.injective h
  have h1 := stackRightStage1_next W
  let f : E → Option E := fun p => if p = W.out 2 then none else some p
  have hf_eq (p : E) : stackRightUnitEquiv W (some (some (f p))) = .inl p := by
    by_cases h2 : p = W.out 2
    · subst h2; simp [f, stackRightUnitEquiv]
    · simp [f, stackRightUnitEquiv, h2]
  have hf_inj : Function.Injective f := fun x y h => by
    have := congrArg (fun t => stackRightUnitEquiv W (some (some t))) h
    rw [hf_eq, hf_eq] at this
    exact Sum.inl_injective this
  have hs2 : stackRightSite2 W = f (W.next (W.out 0)) := h1.2 (W.out 0)
  have hs3 : stackRightSite3 W = some (f (W.next (W.out 1))) := by
    change swap (some (stackRightSite2 W)) none (some ((stackRightStage1 W).next
      (some (W.out 1)))) = _
    rw [h1.2 (W.out 1)]
    change swap (some (stackRightSite2 W)) none (some (f (W.next (W.out 1)))) = _
    have hne : f (W.next (W.out 1)) ≠ stackRightSite2 W := by
      rw [hs2]; exact fun h => h01 (W.next.injective (hf_inj h)).symm
    exact swap_apply_of_ne_of_ne (fun h => hne (Option.some_injective _ h)) (Option.some_ne_none _)
  have hst2 (x : Option E) (hx : x ≠ stackRightSite2 W) :
      swap (some (stackRightSite2 W)) none (some x) = some x :=
    swap_apply_of_ne_of_ne (fun h => hx (Option.some_injective _ h)) (Option.some_ne_none x)
  have hst3 (x : Option (Option E)) (hx : x ≠ stackRightSite3 W) :
      swap (some (stackRightSite3 W)) none (some x) = some x :=
    swap_apply_of_ne_of_ne (fun h => hx (Option.some_injective _ h)) (Option.some_ne_none x)
  apply Web.ext
  · apply Equiv.ext
    rintro (p | c)
    · by_cases h0 : p = W.out 0
      · subst h0
        have hinv : (stackRightUnitEquiv W).symm (.inl (W.out 0)) =
            some (some (some (W.out 0))) := by simp [stackRightUnitEquiv, h02]
        rw [Web.relabel_next, hinv, stackWeb_next_upper W strandsWeb 0]
        have h2a : (stackRightStage2 W).next (some (some (W.out 0))) = none := by
          change swap (some (stackRightSite2 W)) none
            (some ((stackRightStage1 W).next (some (W.out 0)))) = none
          rw [show (stackRightStage1 W).next (some (W.out 0)) = stackRightSite2 W from rfl,
            swap_apply_left]
        change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
          (some ((stackRightStage2 W).next (some (some (W.out 0)))))) = _
        rw [h2a, hst3 none (by rw [hs3]; exact (Option.some_ne_none _).symm)]
        rfl
      · by_cases h1p : p = W.out 1
        · subst h1p
          have hinv : (stackRightUnitEquiv W).symm (.inl (W.out 1)) =
              some (some (some (W.out 1))) := by simp [stackRightUnitEquiv, h12]
          rw [Web.relabel_next, hinv, stackWeb_next_upper W strandsWeb 1]
          change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
            (some ((stackRightStage2 W).next (some (some (W.out 1)))))) = _
          rw [show (stackRightStage2 W).next (some (some (W.out 1))) = stackRightSite3 W from rfl,
            swap_apply_left]
          rfl
        · by_cases h2p : p = W.out 2
          · subst h2p
            have hinv : (stackRightUnitEquiv W).symm (.inl (W.out 2)) = some (some none) := by
              simp [stackRightUnitEquiv]
            rw [Web.relabel_next, hinv, stackWeb_next_upper W strandsWeb 2]
            have hne2 : some (W.out 2) ≠ stackRightSite2 W := by
              rw [hs2]; intro h
              have := congrArg (fun t => stackRightUnitEquiv W (some (some t))) h
              rw [hf_eq] at this; simp [stackRightUnitEquiv] at this
            have h2a : (stackRightStage2 W).next (some none) = some (some (W.out 2)) := by
              change swap (some (stackRightSite2 W)) none
                (some ((stackRightStage1 W).next none)) = _
              rw [h1.1, hst2 _ hne2]
            have hne3 : some (some (W.out 2)) ≠ stackRightSite3 W := by
              rw [hs3]; intro h
              have h' := Option.some_injective _ h
              have := congrArg (fun t => stackRightUnitEquiv W (some (some t))) h'
              rw [hf_eq] at this; simp [stackRightUnitEquiv] at this
            change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
              (some ((stackRightStage2 W).next (some none)))) = _
            rw [h2a, hst3 _ hne3]
            simp [stackRightUnitEquiv]
          · have hp : p ∉ Set.range W.out := by
              rintro ⟨c, rfl⟩
              fin_cases c <;> first | exact h0 rfl | exact h1p rfl | exact h2p rfl
            have hinv : (stackRightUnitEquiv W).symm (.inl p) = some (some (some p)) := by
              simp [stackRightUnitEquiv, h2p]
            rw [Web.relabel_next, hinv, stackWeb_next_internal W _ p hp]
            have hne2 : f (W.next p) ≠ stackRightSite2 W := by
              rw [hs2]; exact fun h => h0 (W.next.injective (hf_inj h))
            have h2a : (stackRightStage2 W).next (some (some p)) = some (f (W.next p)) := by
              change swap (some (stackRightSite2 W)) none
                (some ((stackRightStage1 W).next (some p))) = _
              rw [h1.2 p]; change swap (some (stackRightSite2 W)) none
                (some (f (W.next p))) = _
              exact hst2 _ hne2
            have hne3 : some (f (W.next p)) ≠ stackRightSite3 W := by
              rw [hs3]; exact fun h => h1p (W.next.injective (hf_inj (Option.some_injective _ h)))
            change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
              (some ((stackRightStage2 W).next (some (some p))))) = _
            rw [h2a, hst3 _ hne3, hf_eq]
    · fin_cases c
      · rw [Web.relabel_next]
        erw [stackWeb_next_lower W strandsWeb 0]
        have h2a : (stackRightStage2 W).next none = some (stackRightSite2 W) := by
          simp [stackRightStage2, Web.subdivide, Web.surgery, Web.addCircle]
        have hne3 : some (stackRightSite2 W) ≠ stackRightSite3 W := by
          rw [hs2, hs3]; exact fun h => h01 (W.next.injective (hf_inj (Option.some_injective _ h)))
        change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
          (some ((stackRightStage2 W).next none))) = _
        rw [h2a, hst3 _ hne3, hs2, hf_eq]
      · rw [Web.relabel_next]
        erw [stackWeb_next_lower W strandsWeb 1]
        change stackRightUnitEquiv W (some (stackRightSite3 W)) = _
        rw [hs3, hf_eq]
      · rw [Web.relabel_next]
        erw [stackWeb_next_lower W strandsWeb 2]
        have hne2 : f (W.next (W.out 2)) ≠ stackRightSite2 W := by
          rw [hs2]; exact fun h => h02 (W.next.injective (hf_inj h)).symm
        have h2a : (stackRightStage2 W).next (some (some (W.out 2))) =
            some (f (W.next (W.out 2))) := by
          change swap (some (stackRightSite2 W)) none
            (some ((stackRightStage1 W).next (some (W.out 2)))) = _
          rw [h1.2 (W.out 2)]; change swap (some (stackRightSite2 W)) none
            (some (f (W.next (W.out 2)))) = _
          exact hst2 _ hne2
        have hne3 : some (f (W.next (W.out 2))) ≠ stackRightSite3 W := by
          rw [hs3]
          exact fun h => h12 (W.next.injective (hf_inj (Option.some_injective _ h))).symm
        change stackRightUnitEquiv W (swap (some (stackRightSite3 W)) none
          (some ((stackRightStage2 W).next (some (some (W.out 2)))))) = _
        rw [h2a, hst3 _ hne3, hf_eq]
  · apply Function.Embedding.ext
    intro c
    rw [Web.relabel_out, stackWeb_out]
    fin_cases c
    · change stackRightUnitEquiv W (some (some (some (W.out 0)))) = .inl (W.out 0)
      simp [stackRightUnitEquiv, h02]
    · change stackRightUnitEquiv W (some (some (some (W.out 1)))) = .inl (W.out 1)
      simp [stackRightUnitEquiv, h12]
    · change stackRightUnitEquiv W (some (some (some (W.out 2)))) = .inr 2
      simp [stackRightUnitEquiv]

/-- Object equality for the three-subdivision right unit recut. -/
theorem stackRightUnit_obj (X : FoamCat P k (Fin 3)) :
    ((((X.subdivide (X.web.out 2)).subdivide (stackRightSite2 X.web)).subdivide
      (stackRightSite3 X.web)).relabel (stackRightUnitEquiv X.web)) =
      stackObj X strands := by
  change (⟨X.E ⊕ Fin 3, ((stackRightStage2 X.web).subdivide (stackRightSite3 X.web)).relabel
      (stackRightUnitEquiv X.web), X.shift⟩ : FoamCat P k (Fin 3)) =
    ⟨X.E ⊕ Fin 3, stackWeb X.web strandsWeb, X.shift + 0⟩
  rw [stackRightWeb_eq, add_zero]

/-- The finite 3-subdivision web recut identifying `X` with `stackObj X strands`. -/
def stackRightUnitWebRecut (X : FoamCat P k (Fin 3)) :
    FoamCat.WebRecut X (stackObj X strands) :=
  let X₁ := X.subdivide (X.web.out 2)
  let X₂ := X₁.subdivide (stackRightSite2 X.web)
  let X₃ := X₂.subdivide (stackRightSite3 X.web)
  (FoamCat.WebRecut.subdivide X (X.web.out 2)).then
    ((FoamCat.WebRecut.subdivide X₁ (stackRightSite2 X.web)).then
      ((FoamCat.WebRecut.subdivide X₂ (stackRightSite3 X.web)).then
        ((FoamCat.WebRecut.relabel X₃ (stackRightUnitEquiv X.web)).then
          (.identify (stackRightUnit_obj X)))))

/-- Matrix entries of `stackRightUnitWebRecut`: extends `σ` by `extendStackRight`. -/
theorem stackRightUnitWebRecut_val (X : FoamCat P k (Fin 3))
    (σ : X.E → Bool) (τ : X.E ⊕ Fin 3 → Bool) :
    (stackRightUnitWebRecut X).iso.hom.val σ τ =
      Web.chi (X.web.Adm σ ∧ τ = extendStackRight X.web σ) := by
  let W := X.web
  let W₁ := W.subdivide (W.out 2)
  let a₂ := stackRightSite2 W
  let W₂ := W₁.subdivide a₂
  let a₃ := stackRightSite3 W
  let W₃ := W₂.subdivide a₃
  let e := stackRightUnitEquiv W
  have hcomp : (stackRightUnitWebRecut X).iso.hom.val =
      W.insertMat (W.out 2) ⬝ (W₁.insertMat a₂ ⬝ (W₂.insertMat a₃ ⬝ W₃.relabelMat e)) := by
    simp only [stackRightUnitWebRecut, FoamCat.WebRecut.iso_then, Iso.trans_hom, ← Category.assoc]
    erw [comp_identify_val (stackRightUnit_obj X)]
    simp only [FoamCat.WebRecut.iso, FoamCat.comp_val, Matrix.mul_assoc]
    rfl
  rw [hcomp, Web.insertMat_mul_apply, Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  let σ₁ := Web.extend (σ (W.out 2)) σ
  let σ₂ := Web.extend (σ₁ a₂) σ₁
  let σ₃ := Web.extend (σ₂ a₃) σ₂
  have hσ₃ : ∀ x, σ₃ (e.symm x) = extendStackRight W σ x := by
    have h1 := stackRightStage1_next W
    have h01 : W.out 0 ≠ W.out 1 := fun h => by cases W.out.injective h
    have ha₂ : σ₁ a₂ = W.bdIn σ 0 := by
      change σ₁ ((stackRightStage1 W).next (some (W.out 0))) = _
      rw [h1.2 (W.out 0)]
      by_cases h : W.next (W.out 0) = W.out 2 <;> simp [h, σ₁, Web.extend, Web.bdIn]
    have ha₃ : σ₂ a₃ = W.bdIn σ 1 := by
      have hs2 : a₂ = if W.next (W.out 0) = W.out 2 then none else some (W.next (W.out 0)) :=
        h1.2 (W.out 0)
      have hne : (if W.next (W.out 1) = W.out 2 then none else some (W.next (W.out 1))) ≠ a₂ := by
        rw [hs2]
        by_cases h0 : W.next (W.out 0) = W.out 2 <;> by_cases h1' : W.next (W.out 1) = W.out 2
        · exact (h01 (W.next.injective (h0.trans h1'.symm))).elim
        · simp [h0, h1']
        · simp [h0, h1']
        · simp only [h0, h1', ite_false, ne_eq, Option.some.injEq]
          exact fun h => h01 (W.next.injective h).symm
      have ha3eq : a₃ = some (if W.next (W.out 1) = W.out 2 then none
          else some (W.next (W.out 1))) := by
        change swap (some a₂) none (some ((stackRightStage1 W).next (some (W.out 1)))) = _
        rw [h1.2 (W.out 1)]
        exact swap_apply_of_ne_of_ne (fun h => hne (Option.some_injective _ h))
          (Option.some_ne_none _)
      rw [ha3eq]
      by_cases h : W.next (W.out 1) = W.out 2 <;> simp [h, σ₂, σ₁, Web.extend, Web.bdIn]
    rintro (p | c)
    · by_cases h2 : p = W.out 2
      · subst h2; simp [e, stackRightUnitEquiv, σ₃, σ₂, σ₁, Web.extend, extendStackRight]
      · simp [e, stackRightUnitEquiv, h2, σ₃, σ₂, σ₁, Web.extend, extendStackRight]
    · fin_cases c
      · simp [e, stackRightUnitEquiv, σ₃, σ₂, Web.extend, extendStackRight, ha₂]
      · simp [e, stackRightUnitEquiv, σ₃, Web.extend, extendStackRight, ha₃]
      · simp [e, stackRightUnitEquiv, σ₃, σ₂, σ₁, Web.extend, extendStackRight, Web.bdOut]
  by_cases hA : W.Adm σ
  · have hA₁ : W₁.Adm σ₁ := (Web.subdivide_adm W (W.out 2) σ₁).mpr ⟨hA, rfl⟩
    have hA₂ : W₂.Adm σ₂ := (Web.subdivide_adm W₁ a₂ σ₂).mpr ⟨hA₁, rfl⟩
    have hA₃ : W₃.Adm σ₃ := (Web.subdivide_adm W₂ a₃ σ₃).mpr ⟨hA₂, rfl⟩
    have heq : τ ∘ e = σ₃ ↔ τ = extendStackRight W σ := by
      constructor
      · intro h; funext x; rw [← hσ₃ x, ← h]; simp
      · intro h; funext x; rw [h]; exact (hσ₃ (e x)).symm.trans (by simp)
    change Web.chi (W.Adm σ) * (Web.chi (W₁.Adm σ₁) *
      (Web.chi (W₂.Adm σ₂) * Web.chi (W₃.Adm σ₃ ∧ τ ∘ e = σ₃))) =
      Web.chi (W.Adm σ ∧ τ = extendStackRight W σ)
    rw [Web.chi_pos hA, Web.chi_pos hA₁, Web.chi_pos hA₂, one_mul, one_mul, one_mul]
    exact Web.chi_congr (by simp [hA, hA₃, heq])
  · change Web.chi (W.Adm σ) * _ = Web.chi (W.Adm σ ∧ τ = extendStackRight W σ)
    rw [Web.chi_neg hA, zero_mul, Web.chi_neg (fun h => hA h.1)]

private theorem stackRightUnit_natural {X Y : FoamCat P k (Fin 3)} (f : X ⟶ Y) :
    f ≫ (stackRightUnitWebRecut Y).iso.hom =
      (stackRightUnitWebRecut X).iso.hom ≫ stackHom f (𝟙 strands) := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val]
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hR : (∑ ξ : X.E ⊕ Fin 3 → Bool,
      (stackRightUnitWebRecut X).iso.hom.val σ ξ * (stackHom f (𝟙 strands)).val ξ τ) =
      Web.chi (X.web.Adm σ) * (stackHom f (𝟙 strands)).val (extendStackRight X.web σ) τ := by
    rw [Finset.sum_eq_single (extendStackRight X.web σ)]
    · rw [stackRightUnitWebRecut_val]
      simp only [and_true]
    · intro ξ _ hξ
      rw [stackRightUnitWebRecut_val]
      simp [Web.chi, hξ]
    · simp
  have hL : (∑ ξ : Y.E → Bool, f.val σ ξ * (stackRightUnitWebRecut Y).iso.hom.val ξ τ) =
      f.val σ (τ ∘ Sum.inl) *
        Web.chi (Y.web.Adm (τ ∘ Sum.inl) ∧ τ = extendStackRight Y.web (τ ∘ Sum.inl)) := by
    rw [Finset.sum_eq_single (τ ∘ Sum.inl)]
    · rw [stackRightUnitWebRecut_val]
    · intro ξ _ hξ
      rw [stackRightUnitWebRecut_val]
      have hne : τ ≠ extendStackRight Y.web ξ := fun h =>
        hξ (by funext p; exact (congrFun h (.inl p)).symm)
      simp [Web.chi, hne]
    · simp
  erw [hL, hR]
  rw [stackHom_val]
  by_cases hf : f.val σ (τ ∘ Sum.inl) = 0
  · simp [extendStackRight, hf]
  · obtain ⟨hX, hY, hout, hin⟩ := f.property.supported σ (τ ∘ Sum.inl) hf
    have hAdm : (stackWeb X.web (strands (P := P) (k := k)).web).Adm
        (extendStackRight X.web σ) := by
      have h1 : (stackRightUnitWebRecut X).iso.hom.val σ (extendStackRight X.web σ) ≠ 0 := by
        rw [stackRightUnitWebRecut_val, Web.chi_pos ⟨hX, rfl⟩]
        intro h0
        apply hf
        simpa [h0] using (mul_one (f.val σ (τ ∘ Sum.inl))).symm
      exact ((stackRightUnitWebRecut X).iso.hom.property.supported _ _ h1).2.1
    have hExt : extendStackRight Y.web (τ ∘ Sum.inl) =
        Sum.elim (τ ∘ Sum.inl) (fun c => if c = 2 then X.web.bdOut σ 2 else X.web.bdIn σ c) := by
      funext x
      rcases x with p | c
      · rfl
      · simp [extendStackRight, hout, hin]
    have hmatch : τ = extendStackRight Y.web (τ ∘ Sum.inl) ↔
        (fun c => if c = 2 then X.web.bdOut σ 2 else X.web.bdIn σ c) = τ ∘ Sum.inr := by
      rw [hExt]
      constructor
      · intro h; funext c; exact (congrFun h (.inr c)).symm
      · intro h; funext x; rcases x with p | c
        · rfl
        · exact (congrFun h c).symm
    have hstr : (𝟙 (strands (P := P) (k := k)) : strands ⟶ strands).val
        (extendStackRight X.web σ ∘ Sum.inr) (τ ∘ Sum.inr) =
        Web.chi ((fun c => if c = 2 then X.web.bdOut σ 2 else X.web.bdIn σ c) = τ ∘ Sum.inr) := by
      rw [FoamCat.id_val]
      by_cases he : (fun c => if c = 2 then X.web.bdOut σ 2 else X.web.bdIn σ c) = τ ∘ Sum.inr
      · have he' : extendStackRight X.web σ ∘ Sum.inr = τ ∘ Sum.inr := he
        rw [he', Web.proj_apply_self, Web.chi_pos he]
        exact Web.chi_pos (fun _ hp => (hp ⟨_, rfl⟩).elim)
      · have he' : extendStackRight X.web σ ∘ Sum.inr ≠ τ ∘ Sum.inr := he
        rw [Web.proj_apply_ne _ he', Web.chi_neg he]
    have htr : extendStackRight X.web σ ∘ Sum.inl = σ := rfl
    rw [Web.chi_pos hX, Web.chi_pos hAdm, hstr, htr, one_mul, one_mul]
    by_cases he : (fun c => if c = 2 then X.web.bdOut σ 2 else X.web.bdIn σ c) = τ ∘ Sum.inr
    · rw [Web.chi_pos he, Web.chi_pos ⟨hY, hmatch.mpr he⟩, mul_one]
    · rw [Web.chi_neg he, Web.chi_neg (fun h => he (hmatch.mp h.2)), mul_zero]

/-- Right unit `CubeRecut`: stacking `.flat strands` below any diagram `D`. -/
def stackRightUnitRecut (D : Diagram P k (Fin 3)) :
    CubeRecut D.complex (stack D (.flat strands)).complex where
  vertex := { toFun := fun i => (i, ()), invFun := Prod.fst, left_inv := fun _ => rfl,
              right_inv := fun ⟨_, ()⟩ => rfl }
  term i := stackRightUnitWebRecut (D.complex.X.X i)
  degree i := by change D.complex.deg i + (0 : ℤ) = D.complex.deg i; exact add_zero _
  edge i j := by
    change D.complex.d i j ≫ (stackRightUnitWebRecut (D.complex.X.X j)).iso.hom =
      (stackRightUnitWebRecut (D.complex.X.X i)).iso.hom ≫
        (stack D (.flat strands)).complex.d (i, ()) (j, ())
    rw [stack_d_apply D (.flat strands)]
    have hd0 : (Diagram.flat (strands (P := P) (k := k))).complex.d () () = 0 := rfl
    have hid : (𝟙 (Diagram.flat (strands (P := P) (k := k))).complex.X) () () = 𝟙 strands :=
      Mat_.id_apply_self (Diagram.flat (strands (P := P) (k := k))).complex.X ()
    rw [hd0, hid]
    have hz : stackHom (D.complex.sgn i j) (0 : strands (P := P) (k := k) ⟶ strands) = 0 := by
      change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
        (FoamCat.tensor.map _ 0)) = 0
      simp only [Pairing.map_zero_right, Functor.map_zero]
    rw [hz, add_zero]
    exact stackRightUnit_natural (D.complex.d i j)

end ExoticS4.Gl2.Tangle.MovieMove.MM6
