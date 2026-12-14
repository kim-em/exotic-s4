/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.Standard
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The rational Hochschild bicomplex

For the rational cochain comparison of X lines 4345–4353 and 4923–4926, apply the
Hochschild functor to a cochain complex of rational coefficients. Bar degree
indexes the columns, each of which is exact as a functor of the coefficient complex.
Given a quasi-isomorphism between complexes with a common lower bound, the induced
map of direct-sum totalizations is a quasi-isomorphism.
-/

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]

@[expose] public noncomputable section

/-- The Hochschild bicomplex of a coefficient complex, with bar degree first
(X lines 4345–4353 and 4923–4926). -/
def barBicomplex :
    CochainComplex (ComoduleCat.{u, u, u} k H) ℤ ⥤
      HomologicalComplex₂ (ModuleCat.{u} k) (ComplexShape.up ℕ) (ComplexShape.up ℤ) :=
  (Comodule.Cohomology.cochainComplexFunctor k H).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex₂.flipFunctor _ _ _

private abbrev barColumnFunctor (p : ℕ) : ComoduleCat.{u, u, u} k H ⥤ ModuleCat.{u} k :=
  Comodule.Cohomology.cochainComplexFunctor k H ⋙
    HomologicalComplex.eval _ (ComplexShape.up ℕ) p

/-- Given a quasi-isomorphism of coefficient complexes, the induced map in each bar
column is a quasi-isomorphism (X lines 4345–4353 and 4923–4926). -/
theorem quasiIso_barBicomplex_column
    {K L : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (f : K ⟶ L) [QuasiIso f] (p : ℕ) :
    QuasiIso (((barBicomplex k H).map f).f p) := by
  let F := barColumnFunctor k H p
  have : F.PreservesHomology := by
    apply ((Functor.exact_tfae F).out 1 3).mp
    intro S hS
    exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (Comodule.Cohomology.map_cochainComplexFunctor_shortExact hS) p
  change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  infer_instance

/-- Total degree is the sum of bar and coefficient degrees. The coefficient
differential has sign `(-1)^p` in bar degree `p` (X lines 4345–4353). -/
@[instance_reducible]
def barTotalShape : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) where
  π a := (a.1 : ℤ) + a.2
  ε₁ _ := 1
  ε₂ a := (a.1 : ℤ).negOnePow
  rel₁ {i i'} h j := by
    change i + 1 = i' at h
    change (i : ℤ) + j + 1 = (i' : ℤ) + j
    omega
  rel₂ i {j j'} h := by
    change j + 1 = j' at h
    change (i : ℤ) + j + 1 = (i : ℤ) + j'
    omega
  ε₂_ε₁ {i i'} _ _ h _ := by
    change i + 1 = i' at h
    subst i'
    simp [Int.negOnePow_succ]

attribute [local instance] barTotalShape

/-- The direct-sum totalization of the rational Hochschild bicomplex
(X lines 4345–4353 and 4923–4926). -/
def barTotalization :
    CochainComplex (ComoduleCat.{u, u, u} k H) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  barBicomplex k H ⋙ HomologicalComplex₂.totalFunctor _ _ _ _

/-- Given a lower bound on the terms of the coefficient complex, every bar column has that bound
(X lines 4345–4353). -/
theorem isZero_barBicomplex_below (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ)
    (b : ℤ) [K.IsStrictlyGE b] (p : ℕ) (q : ℤ) (hq : q < b) :
    IsZero ((((barBicomplex k H).obj K).X p).X q) := by
  change IsZero ((barColumnFunctor k H p).obj (K.X q))
  exact Functor.map_isZero _ (K.isZero_of_isStrictlyGE b q hq)

/-- Given a coefficient lower bound `b`, the bar totalization in degree `n` is the finite
coproduct of the summands of bar degree `p` and coefficient degree `n - p ≥ b`
(X lines 4345–4353). -/
def barTotalizationDiagonalIso (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ)
    (b : ℤ) [K.IsStrictlyGE b] (n : ℤ) :
    ((barTotalization k H).obj K).X n ≅
      ∐ (fun p : Fin (n - b + 1).toNat => (((barBicomplex k H).obj K).X p).X (n - p)) := by
  let B := (barBicomplex k H).obj K
  let T (p : Fin (n - b + 1).toNat) := (B.X p).X (n - p)
  change (B.total (ComplexShape.up ℤ)).X n ≅ ∐ T
  refine
    { hom := B.totalDesc (fun p q h => ?_)
      inv := Sigma.desc (fun p => B.ιTotal (ComplexShape.up ℤ) p (n - p) n (by
        change (p : ℕ) + (n - (p : ℕ)) = n
        omega))
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · change (p : ℤ) + q = n at h
    obtain rfl : q = n - p := by omega
    exact if hp : p < (n - b + 1).toNat then Sigma.ι T ⟨p, hp⟩ else 0
  · apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change (p : ℤ) + q = n at h
    obtain rfl : q = n - p := by omega
    rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc, Category.comp_id]
    change (show (B.X p).X (n - p) ⟶ ∐ T from
      if hp : p < (n - b + 1).toNat then Sigma.ι T ⟨p, hp⟩ else 0) ≫ _ = _
    split
    · simp only [Sigma.ι_comp_desc]
    · exact (isZero_barBicomplex_below k H K b p (n - p) (by omega)).eq_of_src _ _
  · apply Sigma.hom_ext
    intro p
    rw [Sigma.ι_comp_desc_assoc, HomologicalComplex₂.ι_totalDesc, Category.comp_id]
    change (show T p ⟶ ∐ T from
      if hp : p.val < (n - b + 1).toNat then Sigma.ι T ⟨p, hp⟩ else 0) = _
    rw [dite_eq_left p.isLt]

end

noncomputable section ColumnFiltration

open HomologicalComplex HomologicalComplex₂

attribute [local instance] barTotalShape

variable {k}

private abbrev Bicomplex (k : Type u) [Field k] :=
  HomologicalComplex₂ (ModuleCat.{u} k) (.up ℕ) (.up ℤ)

variable (B : Bicomplex k) (s : ℕ)

private def tailEmbedding (s : ℕ) : (ComplexShape.up ℕ).Embedding (.up ℕ) :=
  ComplexShape.Embedding.mk' _ _ (s + ·)
    (fun _ _ h => Nat.add_left_cancel h) (by
      intro p q
      change p + 1 = q ↔ s + p + 1 = s + q
      omega)

private theorem mem_tailEmbedding (p : ℕ) (hp : s ≤ p) :
    (tailEmbedding s).f (p - s) = p := by
  change s + (p - s) = p
  omega

private instance : (tailEmbedding s).IsTruncGE where
  rel' p q h := by
    change s + p + 1 = s + q at h
    change p + 1 = q
    omega
  mem_next {p q} h := by
    change s + p + 1 = q at h
    exact ⟨q - s, mem_tailEmbedding s q (by omega)⟩

/-- The sub-bicomplex of columns of bar degree at least `s`. -/
private abbrev tail : Bicomplex k :=
  HomologicalComplex.stupidTrunc B (tailEmbedding s)

private abbrev tailInclusion : tail B s ⟶ B := B.ιStupidTrunc (tailEmbedding s)

private abbrev toColumn (p : ℕ) := (tailInclusion B s).f p

private abbrev fromColumn (p : ℕ) := B.πStupidTruncf (tailEmbedding s) p

private theorem isZero_tailX (p : ℕ) (hp : ¬ s ≤ p) : IsZero ((tail B s).X p) := by
  refine B.isZero_stupidTrunc_X (tailEmbedding s) p fun i h => hp ?_
  change s + i = p at h
  omega

@[reassoc, simp]
private theorem to_from (p : ℕ) : toColumn B s p ≫ fromColumn B s p = 𝟙 _ := by
  by_cases hp : s ≤ p
  · change (B.ιStupidTrunc (tailEmbedding s)).f p ≫
      B.πStupidTruncf (tailEmbedding s) p = _
    rw [ιStupidTrunc_f, ιStupidTruncf'_eq _ _ (mem_tailEmbedding s p hp),
      πStupidTruncf_eq' _ _ (mem_tailEmbedding s p hp)]
    simp
  · exact (isZero_tailX B s p hp).eq_of_src _ _

@[reassoc, simp]
private theorem from_to (p : ℕ) (hp : s ≤ p) : fromColumn B s p ≫ toColumn B s p = 𝟙 _ := by
  change B.πStupidTruncf (tailEmbedding s) p ≫ (B.ιStupidTrunc (tailEmbedding s)).f p = _
  rw [ιStupidTrunc_f, ιStupidTruncf'_eq _ _ (mem_tailEmbedding s p hp),
    πStupidTruncf_eq' _ _ (mem_tailEmbedding s p hp)]
  simp

private theorem fromColumn_eq_zero (p : ℕ) (hp : ¬ s ≤ p) : fromColumn B s p = 0 :=
  (isZero_tailX B s p hp).eq_of_tgt _ _

variable {B} {E : Bicomplex k}

private theorem to_tail_f (f : B ⟶ E) (hB : ∀ p, ¬ s ≤ p → IsZero (B.X p)) (p : ℕ) :
    (f.f p ≫ fromColumn E s p) ≫ toColumn E s p = f.f p := by
  by_cases hp : s ≤ p
  · simp [hp]
  · exact (hB p hp).eq_of_src _ _

private def toTail (f : B ⟶ E) (hB : ∀ p, ¬ s ≤ p → IsZero (B.X p)) : B ⟶ tail E s where
  f p := f.f p ≫ fromColumn E s p
  comm' p q _ := by
    apply (cancel_mono (toColumn E s q)).1
    rw [Category.assoc, ← (tailInclusion E s).comm, ← Category.assoc, to_tail_f s f hB p]
    rw [Category.assoc, to_tail_f s f hB q, f.comm]

private abbrev tailMap (f : B ⟶ E) : tail B s ⟶ tail E s :=
  HomologicalComplex.stupidTruncMap f (tailEmbedding s)

private def tailStep (B : Bicomplex k) (s : ℕ) : tail B (s + 1) ⟶ tail B s :=
  toTail s (tailInclusion B (s + 1)) fun p hp => isZero_tailX B (s + 1) p (by omega)

variable (B)

private abbrev tailTotal := (tail B s).total (.up ℤ)

private abbrev shiftedColumn :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} k) (-(s : ℤ))).obj (B.X s)

private def projectComponent (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n) :
    ((tail B s).X p).X q ⟶ (shiftedColumn B s).X n := by
  by_cases hp : p = s
  · subst p
    obtain rfl : q = n + -(s : ℤ) := by omega
    exact (toColumn B s s).f _
  · exact 0

@[simp]
private theorem projectComponent_ne (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n) (hp : p ≠ s) :
    projectComponent B s n p q h = 0 := by
  simp [projectComponent, hp]

@[simp]
private theorem projectComponent_self (n : ℤ) (h : (s : ℤ) + (n + -(s : ℤ)) = n) :
    projectComponent B s n s (n + -(s : ℤ)) h = (toColumn B s s).f _ := by
  simp [projectComponent]

private theorem isZero_tail_component (p : ℕ) (q : ℤ) (hp : ¬ s ≤ p) :
    IsZero (((tail B s).X p).X q) :=
  (HomologicalComplex.eval _ _ q).map_isZero (isZero_tailX B s p hp)

private def projectDegree (n : ℤ) : (tailTotal B s).X n ⟶ (shiftedColumn B s).X n :=
  (tail B s).totalDesc (projectComponent B s n)

@[reassoc, simp]
private theorem ι_projectDegree (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n) :
    (tail B s).ιTotal (.up ℤ) p q n h ≫ projectDegree B s n =
      projectComponent B s n p q h :=
  HomologicalComplex₂.ι_totalDesc _ _ _ _ _

private theorem projectComponent_comm (n n' q q' : ℤ)
    (h : (s : ℤ) + q = n) (h' : (s : ℤ) + q' = n') :
    projectComponent B s n s q h ≫ (shiftedColumn B s).d n n' =
      (s : ℤ).negOnePow • (((tail B s).X s).d q q' ≫ projectComponent B s n' s q' h') := by
  obtain rfl : q = n + -(s : ℤ) := by omega
  obtain rfl : q' = n' + -(s : ℤ) := by omega
  simp only [projectComponent_self, shiftedColumn, CochainComplex.shiftFunctor_obj_d,
    Int.negOnePow_neg, Linear.comp_units_smul]
  rw [HomologicalComplex.Hom.comm]

private def tailProjection : tailTotal B s ⟶ shiftedColumn B s where
  f := projectDegree B s
  comm' n n' h := by
    change n + 1 = n' at h
    subst n'
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    change (p : ℤ) + q = n at h
    rw [ι_projectDegree_assoc]
    simp only [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc]
    rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) q _
        (by change ((p + 1 : ℕ) : ℤ) + q = n + 1; omega),
      HomologicalComplex₂.d₂_eq _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _
        (by change (p : ℤ) + (q + 1) = n + 1; omega)]
    simp only [Linear.units_smul_comp, Category.assoc, ι_projectDegree]
    by_cases hps : s ≤ p
    · have hhor : p + 1 ≠ s := by omega
      rw [projectComponent_ne _ _ _ _ _ _ hhor]
      simp only [comp_zero, smul_zero, zero_add]
      by_cases hp : p = s
      · subst p
        exact projectComponent_comm B s n (n + 1) q (q + 1) h (by omega)
      · rw [projectComponent_ne _ _ _ _ _ _ hp, projectComponent_ne _ _ _ _ _ _ hp]
        simp
    · exact (isZero_tail_component B s p q hps).eq_of_src _ _

private abbrev totalStep := total.map (tailStep B s) (.up ℤ)

private theorem tailStep_f (p : ℕ) :
    (tailStep B s).f p = toColumn B (s + 1) p ≫ fromColumn B s p := rfl

private theorem tailMap_f (f : B ⟶ E) (p : ℕ) :
    (tailMap s f).f p = toColumn B s p ≫ f.f p ≫ fromColumn E s p := by
  apply (cancel_mono (toColumn E s p)).1
  rw [← Category.assoc]
  change _ = (((tailInclusion B s ≫ f).f p) ≫ fromColumn E s p) ≫ toColumn E s p
  rw [to_tail_f s (tailInclusion B s ≫ f) (isZero_tailX B s) p]
  exact HomologicalComplex.ιStupidTrunc_f_naturality f (tailEmbedding s) p

private theorem step_projection_zero : totalStep B s ≫ tailProjection B s = 0 := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, totalStep, HomologicalComplex.zero_f, comp_zero,
    HomologicalComplex₂.ιTotal_map_assoc]
  change _ ≫ (tail B s).ιTotal (.up ℤ) p q n h ≫ projectDegree B s n = 0
  rw [ι_projectDegree]
  by_cases hp : p = s
  · subst p
    exact (isZero_tail_component B (s + 1) s q (by omega)).eq_of_src _ _
  · rw [projectComponent_ne _ _ _ _ _ _ hp, comp_zero]

/-- Consecutive subcomplexes in the filtration by bar degree have quotient the
shifted column in that bar degree. -/
private def tailSequence : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ShortComplex.mk (totalStep B s) (tailProjection B s) (step_projection_zero B s)

private def tailRetraction (n : ℤ) : (tailTotal B s).X n ⟶ (tailTotal B (s + 1)).X n :=
  (tail B s).totalDesc fun p q h =>
    (toColumn B s p ≫ fromColumn B (s + 1) p).f q ≫
      (tail B (s + 1)).ιTotal (.up ℤ) p q n h

@[reassoc, simp]
private theorem ι_tailRetraction (n : ℤ) (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n) :
    (tail B s).ιTotal (.up ℤ) p q n h ≫ tailRetraction B s n =
      (toColumn B s p ≫ fromColumn B (s + 1) p).f q ≫
        (tail B (s + 1)).ιTotal (.up ℤ) p q n h :=
  HomologicalComplex₂.ι_totalDesc _ _ _ _ _

private def tailSection (n : ℤ) : (shiftedColumn B s).X n ⟶ (tailTotal B s).X n :=
  (fromColumn B s s).f (n + -(s : ℤ)) ≫
    (tail B s).ιTotal (.up ℤ) s (n + -(s : ℤ)) n (by change (s : ℤ) + _ = n; omega)

private theorem tailSequence_shortExact : (tailSequence B s).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine ShortComplex.Splitting.shortExact
    { r := tailRetraction B s n
      s := tailSection B s n
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · change (totalStep B s).f n ≫ tailRetraction B s n = 𝟙 _
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    by_cases hp : s + 1 ≤ p
    · have hcomp :
          (tailStep B s).f p ≫ toColumn B s p ≫ fromColumn B (s + 1) p = 𝟙 _ := by
        rw [tailStep_f, Category.assoc, from_to_assoc B s p (by omega), to_from]
      have hcomp' := HomologicalComplex.congr_hom hcomp q
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hcomp'
      simp only [Category.assoc, totalStep, HomologicalComplex₂.ιTotal_map_assoc,
        ι_tailRetraction, HomologicalComplex.comp_f, Category.comp_id]
      rw [reassoc_of% hcomp']
    · exact (isZero_tail_component B (s + 1) p q hp).eq_of_src _ _
  · change tailSection B s n ≫ projectDegree B s n = 𝟙 _
    simp only [tailSection, Category.assoc, ι_projectDegree, projectComponent_self,
      ← HomologicalComplex.comp_f, from_to B s s le_rfl, HomologicalComplex.id_f]
    rfl
  · change tailRetraction B s n ≫ (totalStep B s).f n +
      projectDegree B s n ≫ tailSection B s n = 𝟙 _
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    by_cases hp : s ≤ p
    · simp only [Preadditive.comp_add, ι_tailRetraction_assoc,
        totalStep, HomologicalComplex₂.ιTotal_map, ι_projectDegree_assoc, Category.comp_id]
      by_cases hp' : s + 1 ≤ p
      · have hcomp :
            (toColumn B s p ≫ fromColumn B (s + 1) p) ≫ (tailStep B s).f p = 𝟙 _ := by
          rw [tailStep_f, Category.assoc, from_to_assoc B (s + 1) p hp', to_from]
        have hcomp' := HomologicalComplex.congr_hom hcomp q
        simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.assoc] at hcomp'
        rw [projectComponent_ne _ _ _ _ _ _ (show p ≠ s by omega)]
        simp only [HomologicalComplex.comp_f, Category.assoc, reassoc_of% hcomp',
          zero_comp, add_zero]
      · have heq : p = s := by omega
        subst p
        change (s : ℤ) + q = n at h
        obtain rfl : q = n + -(s : ℤ) := by omega
        have hz := fromColumn_eq_zero B (s + 1) s (by omega)
        simp only [hz, comp_zero, HomologicalComplex.zero_f, zero_comp, zero_add,
          projectComponent_self, tailSection, ← HomologicalComplex.comp_f_assoc, to_from,
          HomologicalComplex.id_f, Category.id_comp]
    · exact (isZero_tail_component B s p q hp).eq_of_src _ _

private theorem tailStep_naturality (f : B ⟶ E) :
    tailMap (s + 1) f ≫ tailStep E s = tailStep B s ≫ tailMap s f := by
  ext p : 1
  simp only [HomologicalComplex.comp_f, tailStep_f, tailMap_f, Category.assoc]
  by_cases hp : s + 1 ≤ p
  · rw [from_to_assoc E (s + 1) p hp, from_to_assoc B s p (by omega)]
  · exact (isZero_tailX B (s + 1) p hp).eq_of_src _ _

private abbrev totalTailMap (f : B ⟶ E) := total.map (tailMap s f) (.up ℤ)

private abbrev shiftedColumnMap (f : B ⟶ E) :=
  (CochainComplex.shiftFunctor (ModuleCat.{u} k) (-(s : ℤ))).map (f.f s)

private theorem tailProjection_naturality (f : B ⟶ E) :
    totalTailMap B s f ≫ tailProjection E s = tailProjection B s ≫ shiftedColumnMap B s f := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, totalTailMap, HomologicalComplex₂.ιTotal_map_assoc]
  change ((tailMap s f).f p).f q ≫
    (tail E s).ιTotal (.up ℤ) p q n h ≫ projectDegree E s n =
      (tail B s).ιTotal (.up ℤ) p q n h ≫ projectDegree B s n ≫ _
  rw [ι_projectDegree, ι_projectDegree_assoc]
  by_cases hp : p = s
  · subst p
    change (s : ℤ) + q = n at h
    obtain rfl : q = n + -(s : ℤ) := by omega
    simp only [projectComponent_self, shiftedColumnMap, CochainComplex.shiftFunctor_map_f,
      ← HomologicalComplex.comp_f, tailMap_f]
    rw [Category.assoc, Category.assoc, from_to E s s le_rfl, Category.comp_id]
    rfl
  · simp only [projectComponent_ne _ _ _ _ _ _ hp, comp_zero, zero_comp]

private def tailSequenceMap (f : B ⟶ E) : tailSequence B s ⟶ tailSequence E s where
  τ₁ := totalTailMap B (s + 1) f
  τ₂ := totalTailMap B s f
  τ₃ := shiftedColumnMap B s f
  comm₁₂ := by
    let T := HomologicalComplex₂.totalFunctor (ModuleCat.{u} k) (.up ℕ) (.up ℤ) (.up ℤ)
    exact (T.map_comp _ _).symm.trans ((T.congr_map (tailStep_naturality B s f)).trans
      (T.map_comp _ _))
  comm₂₃ := tailProjection_naturality B s f

section HomologySequence

open ComposableArrows HomologicalComplex.HomologySequence

variable {C : Type*} [Category* C] [Abelian C]

private def fiveTerm {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ) :
    ComposableArrows C 4 :=
  mk₄ (hS.δ (n - 1) n (by change n - 1 + 1 = n; omega)) (homologyMap S.f n) (homologyMap S.g n)
    (hS.δ n (n + 1) rfl)

private theorem fiveTerm_exact {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) (n : ℤ) :
    (fiveTerm hS n).Exact := by
  have hn : (ComplexShape.up ℤ).Rel (n - 1) n := by change n - 1 + 1 = n; omega
  exact exact_of_δ₀ (hS.homology_exact₁ (n - 1) n hn).exact_toComposableArrows
    (exact_of_δ₀ (hS.homology_exact₂ n).exact_toComposableArrows
      (hS.homology_exact₃ n (n + 1) rfl).exact_toComposableArrows)

private def fiveTermMap {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℤ) :
    fiveTerm hS₁ n ⟶ fiveTerm hS₂ n :=
  homMk₄ (homologyMap φ.τ₃ (n - 1)) (homologyMap φ.τ₁ n) (homologyMap φ.τ₂ n)
    (homologyMap φ.τ₃ n) (homologyMap φ.τ₁ (n + 1))
    (δ_naturality φ hS₁ hS₂ (n - 1) n (by change n - 1 + 1 = n; omega))
    (naturality' (mapComposableArrows₂ φ n) 0 1)
    (naturality' (mapComposableArrows₂ φ n) 1 2)
    (δ_naturality φ hS₁ hS₂ n (n + 1) rfl)

private theorem mono_homologyMap_middle {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℤ)
    (h₁ : Mono (homologyMap φ.τ₁ n))
    (h₃ : Mono (homologyMap φ.τ₃ n)) (h₃' : Epi (homologyMap φ.τ₃ (n - 1))) :
    Mono (homologyMap φ.τ₂ n) :=
  Abelian.mono_of_epi_of_mono_of_mono (δlastFunctor.map (fiveTermMap hS₁ hS₂ φ n))
    (fiveTerm_exact hS₁ n).δlast (fiveTerm_exact hS₂ n).δlast h₃' h₁ h₃

private theorem epi_homologyMap_middle {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℤ)
    (h₁ : Epi (homologyMap φ.τ₁ n)) (h₁' : Mono (homologyMap φ.τ₁ (n + 1)))
    (h₃ : Epi (homologyMap φ.τ₃ n)) : Epi (homologyMap φ.τ₂ n) :=
  Abelian.epi_of_epi_of_epi_of_mono (δ₀Functor.map (fiveTermMap hS₁ hS₂ φ n))
    (fiveTerm_exact hS₁ n).δ₀ (fiveTerm_exact hS₂ n).δ₀ h₁ h₃ h₁'

end HomologySequence

private theorem isZero_totalTail_X (b : ℤ) (hB : ∀ p q, q < b → IsZero ((B.X p).X q))
    (n : ℤ) (hn : n - b < s) : IsZero ((tailTotal B s).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  by_cases hp : s ≤ p
  · change (p : ℤ) + q = n at h
    have hcell := (hB p q (by omega)).of_iso
      ((HomologicalComplex.eval _ _ q).mapIso (B.stupidTruncXIso _ (mem_tailEmbedding s p hp)))
    exact hcell.eq_of_src _ _
  · exact (isZero_tail_component B s p q hp).eq_of_src _ _

private theorem quasiIso_shiftedColumnMap (f : B ⟶ E) (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (shiftedColumnMap B s f) :=
  (CochainComplex.quasiIso_shift_iff (f.f s) (-(s : ℤ))).2 (hf s)

private theorem mono_totalTailMap_homology (b : ℤ) (hB : ∀ p q, q < b → IsZero ((B.X p).X q))
    (f : B ⟶ E) (hf : ∀ p, QuasiIso (f.f p)) (n : ℤ) :
    Mono (homologyMap (totalTailMap B s f) n) := by
  let N := (n - b).toNat + 1
  have descend (j p : ℕ) (hp : N ≤ p + j) : Mono (homologyMap (totalTailMap B p f) n) := by
    induction j generalizing p with
    | zero =>
      have hzero := isZero_totalTail_X B p b hB n (by dsimp [N] at hp; omega)
      exact (ExactAt.of_isZero hzero).isZero_homology.mono _
    | succ j ih =>
      have : QuasiIso (tailSequenceMap B p f).τ₃ := quasiIso_shiftedColumnMap B p f hf
      exact mono_homologyMap_middle (tailSequence_shortExact B p) (tailSequence_shortExact E p)
        (tailSequenceMap B p f) n (ih (p + 1) (by omega)) inferInstance inferInstance
  exact descend N s (by omega)

private theorem epi_totalTailMap_homology (b : ℤ)
    (hB : ∀ p q, q < b → IsZero ((B.X p).X q))
    (hE : ∀ p q, q < b → IsZero ((E.X p).X q))
    (f : B ⟶ E) (hf : ∀ p, QuasiIso (f.f p)) (n : ℤ) :
    Epi (homologyMap (totalTailMap B s f) n) := by
  let N := (n - b).toNat + 1
  have descend (j p : ℕ) (hp : N ≤ p + j) : Epi (homologyMap (totalTailMap B p f) n) := by
    induction j generalizing p with
    | zero =>
      have hzero := isZero_totalTail_X E p b hE n (by dsimp [N] at hp; omega)
      exact (ExactAt.of_isZero hzero).isZero_homology.epi _
    | succ j ih =>
      have : QuasiIso (tailSequenceMap B p f).τ₃ := quasiIso_shiftedColumnMap B p f hf
      exact epi_homologyMap_middle (tailSequence_shortExact B p) (tailSequence_shortExact E p)
        (tailSequenceMap B p f) n (ih (p + 1) (by omega))
        (mono_totalTailMap_homology B (p + 1) b hB f hf (n + 1)) inferInstance
  exact descend N s (by omega)

private def tailZeroIso : tail B 0 ≅ B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => ⟨toColumn B 0 p, fromColumn B 0 p, to_from B 0 p, from_to B 0 p (Nat.zero_le p)⟩)
    (fun p q _ => (tailInclusion B 0).comm p q)

private theorem quasiIso_totalMap (b : ℤ)
    (hB : ∀ p q, q < b → IsZero ((B.X p).X q))
    (hE : ∀ p q, q < b → IsZero ((E.X p).X q))
    (f : B ⟶ E) (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (total.map f (.up ℤ)) := by
  let T := HomologicalComplex₂.totalFunctor (ModuleCat.{u} k) (.up ℕ) (.up ℤ) (.up ℤ)
  have hTail : QuasiIso (T.map (tailMap 0 f)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := mono_totalTailMap_homology B 0 b hB f hf n
    have := epi_totalTailMap_homology B 0 b hB hE f hf n
    exact isIso_of_mono_of_epi (homologyMap (totalTailMap B 0 f) n)
  have hcomm : tailMap 0 f ≫ (tailZeroIso E).hom = (tailZeroIso B).hom ≫ f :=
    HomologicalComplex.ιStupidTrunc_naturality f (tailEmbedding 0)
  change QuasiIso (T.map f)
  rw [← quasiIso_iff_comp_left (T.map (tailZeroIso B).hom), ← T.map_comp, ← hcomm, T.map_comp]
  infer_instance

end ColumnFiltration

public section

/-- Given a quasi-isomorphism of rational coefficient complexes with a common lower bound,
the induced map on their Hochschild totalizations is a quasi-isomorphism
(X lines 4345–4353 and 4923–4926). -/
theorem quasiIso_barTotalization_map
    {K L : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ} (f : K ⟶ L) [QuasiIso f]
    (b : ℤ) [K.IsStrictlyGE b] [L.IsStrictlyGE b] :
    QuasiIso ((barTotalization k H).map f) :=
  quasiIso_totalMap ((barBicomplex k H).obj K) b (fun p q => isZero_barBicomplex_below k H K b p q)
    (fun p q => isZero_barBicomplex_below k H L b p q) ((barBicomplex k H).map f)
    (quasiIso_barBicomplex_column k H f)

/-- Given a comodule `M`, the augmentation of its standard cofree resolution induces a
quasi-isomorphism of bar totalizations after extension by zero to integer degrees
(X lines 4345–4353 and 4923–4926). -/
theorem quasiIso_barTotalization_augmentation
    (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] :
    QuasiIso ((barTotalization k H).map
      (HomologicalComplex.extendMap (augmentation k H M) ComplexShape.embeddingUpNat)) :=
  quasiIso_barTotalization_map k H _ 0

end

end ExoticS4.ArcGroup.Reduction.Standard
