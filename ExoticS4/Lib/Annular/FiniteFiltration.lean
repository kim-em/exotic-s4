module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The fiber on finite extension towers

For X 4214–4222 and 4294–4302, let the degree-zero cohomology of the proposed
stable augmentation be a homological functor. Concentration on the labels and
faithfulness on their Homs propagate through finite towers and retracts.
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C A : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* A] [Abelian A] (F : C ⥤ A) [F.IsHomological]

/-- The only possible nonzero cohomology of the augmented object has degree zero. -/
@[expose] def FiberInDegreeZero : ObjectProperty C :=
  fun X => ∀ n : ℤ, n ≠ 0 → IsZero (F.obj (X⟦n⟧))

variable {P : ObjectProperty C}
  (hP : ∀ ⦃X⦄, P X → FiberInDegreeZero F X)

include hP in
/-- Every finite tower of internally shifted labels still has fiber in degree zero. -/
theorem fiberInDegreeZero_tower {X : C} {m : ℕ} (hX : P.extensionProductIter m X) :
    FiberInDegreeZero F X := by
  induction m generalizing X with
  | zero => exact hP hX
  | succ m ih =>
    rw [ObjectProperty.extensionProductIter_succ] at hX
    obtain ⟨B, S, i, p, e, ht, hB, hS⟩ := hX
    intro n hn
    exact (F.map_distinguished_exact _ (Triangle.shift_distinguished _ ht n)).isZero_of_both_isZero
      (hP hB n hn) (ih hS n hn)

/-- The two neighboring cohomology groups vanish, giving a short exact sequence on
the actual arrows of the triangle (X 4294–4298). -/
theorem fiber_shortExact {T : Triangle C} (ht : T ∈ distTriang C)
    (hB : FiberInDegreeZero F T.obj₁) (hS : FiberInDegreeZero F T.obj₃) :
    ((shortComplexOfDistTriangle T ht).map F).ShortExact :=
  ShortComplex.ShortExact.mk' (F.map_distinguished_exact T ht)
    ((F.map_distinguished_exact _ (inv_rot_of_distTriang T ht)).mono_g
      ((hS (-1) (by decide)).eq_of_src _ _))
    ((F.map_distinguished_exact _ (rot_of_distTriang T ht)).epi_f
      ((hB 1 (by decide)).eq_of_tgt _ _))

variable (hHom : ∀ ⦃X Y : C⦄, P X → P Y → ∀ f : X ⟶ Y, F.map f = 0 → f = 0)

include hP hHom in
private theorem detects_from_label {L Y : C} (hL : P L) {n : ℕ}
    (hY : P.extensionProductIter n Y) (f : L ⟶ Y) (hf : F.map f = 0) : f = 0 := by
  induction n generalizing Y with
  | zero => exact hHom hL hY f hf
  | succ n ih =>
    rw [ObjectProperty.extensionProductIter_succ] at hY
    obtain ⟨B, S, i, p, e, ht, hB, hS⟩ := hY
    have hp : f ≫ p = 0 := ih hS _ (by simp [hf])
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ ht f hp
    have : Mono (F.map i) :=
      (fiber_shortExact F ht (hP hB) (fiberInDegreeZero_tower F hP hS)).mono_f
    have hgi : F.map g ≫ F.map i = 0 := (F.map_comp g i).symm.trans (hg ▸ hf)
    have hg0 := hHom hL hB g ((cancel_mono (F.map i)).1 (hgi.trans zero_comp.symm))
    simpa [hg0] using hg

include hP hHom in
/-- Degree-zero maps between finite towers are detected on fibers (X 4294–4298). -/
theorem detects_tower_map {X Y : C} {m n : ℕ}
    (hX : P.extensionProductIter m X) (hY : P.extensionProductIter n Y)
    (f : X ⟶ Y) (hf : F.map f = 0) : f = 0 := by
  induction m generalizing X with
  | zero => exact detects_from_label F hP hHom hX hY f hf
  | succ m ih =>
    rw [ObjectProperty.extensionProductIter_succ] at hX
    obtain ⟨B, S, i, p, e, ht, hB, hS⟩ := hX
    have hi : i ≫ f = 0 := detects_from_label F hP hHom hB hY _ (by simp [hf])
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ht f hi
    have : Epi (F.map p) :=
      (fiber_shortExact F ht (hP hB) (fiberInDegreeZero_tower F hP hS)).epi_g
    have hpg : F.map p ≫ F.map g = 0 := (F.map_comp p g).symm.trans (hg ▸ hf)
    have hg0 := ih hS g ((cancel_epi (F.map p)).1 (hpg.trans comp_zero.symm))
    simpa [hg0] using hg

/-- All retracts of finite towers of labels in `P` (X 4219–4220). -/
def FiniteLabelClosure (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∃ n, (P.extensionProductIter n).retractClosure X

/-- Extending two retracts of finite towers again gives a retract of a finite tower.
The new tower uses the sum of the numbers of factors (X 4214–4220). -/
theorem finiteLabelClosure_extension [IsTriangulated C] {T : Triangle C} (ht : T ∈ distTriang C)
    (h₁ : FiniteLabelClosure P T.obj₁) (h₃ : FiniteLabelClosure P T.obj₃) :
    FiniteLabelClosure P T.obj₂ := by
  obtain ⟨m, hB⟩ := h₁
  obtain ⟨n, hS⟩ := h₃
  refine ⟨(m + 1) + n, ?_⟩
  rw [P.extensionProductIter_add (n' := m) rfl]
  exact ObjectProperty.extensionProduct_retractClosure_retractClosure_le _ _ _
    ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, hB, hS⟩

include hP in
/-- Cohomological concentration descends to summands of filtered objects. -/
theorem fiberInDegreeZero_closure {X : C} (hX : FiniteLabelClosure P X) :
    FiberInDegreeZero F X := by
  obtain ⟨m, Y, hY, ⟨r⟩⟩ := hX
  intro n hn
  let s := r.map (shiftFunctor C n ⋙ F)
  have hi : s.i = 0 := (fiberInDegreeZero_tower F hP hY n hn).eq_of_tgt _ _
  exact (IsZero.iff_id_eq_zero _).2 (s.retract.symm.trans (by rw [hi, zero_comp]))

include hP hHom in
/-- Restricting the fiber to the full subcategory of retracts of finite towers is
faithful, even if the chosen retractions do not preserve a filtration. -/
theorem faithful_finiteLabelClosure : ((FiniteLabelClosure P).ι ⋙ F).Faithful where
  map_injective {U V} f g hfg := by
    obtain ⟨m, X, hX, ⟨u⟩⟩ := U.property
    obtain ⟨n, Y, hY, ⟨v⟩⟩ := V.property
    change F.map f.hom = F.map g.hom at hfg
    have h : u.r ≫ (f.hom - g.hom) ≫ v.i = 0 :=
      detects_tower_map F hP hHom hX hY _ (by simp [hfg])
    apply ObjectProperty.hom_ext _
    exact sub_eq_zero.1 (by simpa using u.i ≫= h =≫ v.r)

include hP in
/-- Any geometric triangle with endpoints in the finite closure yields a short exact
sequence of fibers. The middle object does not require a chosen filtration. -/
theorem shortExact_finiteLabelClosure {T : Triangle C} (ht : T ∈ distTriang C)
    (h₁ : FiniteLabelClosure P T.obj₁) (h₃ : FiniteLabelClosure P T.obj₃) :
    ((shortComplexOfDistTriangle T ht).map F).ShortExact :=
  fiber_shortExact F ht (fiberInDegreeZero_closure F hP h₁) (fiberInDegreeZero_closure F hP h₃)

section Modules

variable {k : Type*} [Field k] (G : C ⥤ ModuleCat k) [G.IsHomological]
  (hL : ∀ ⦃X⦄, P X → FiberInDegreeZero G X)
  (hfinite : ∀ ⦃X⦄, P X → Module.Finite k (G.obj X))

include hL hfinite in
/-- Finite fibers of labels give finite fibers on all finite extensions and their
retracts, as required by `AugmentedHeart.finiteFiber` (X 4294–4302). -/
theorem finiteFiber_finiteLabelClosure {X : C} (hX : FiniteLabelClosure P X) :
    Module.Finite k (G.obj X) := by
  have tower {Y : C} {m : ℕ} (hY : P.extensionProductIter m Y) : Module.Finite k (G.obj Y) := by
    induction m generalizing Y with
    | zero => exact hfinite hY
    | succ m ih =>
      rw [ObjectProperty.extensionProductIter_succ] at hY
      obtain ⟨B, S, i, p, e, ht, hB, hS⟩ := hY
      have : Module.Finite k (G.obj B) := hfinite hB
      have : Module.Finite k (G.obj S) := ih hS
      exact Module.Finite.of_basis (ModuleCat.Basis.ofShortExact
        (fiber_shortExact G ht (hL hB) (fiberInDegreeZero_tower G hL hS))
        (Module.Free.chooseBasis k (G.obj B)) (Module.Free.chooseBasis k (G.obj S)))
  obtain ⟨m, Y, hY, ⟨r⟩⟩ := hX
  have := tower hY
  exact Module.Finite.of_surjective (G.map r.r).hom
    ((ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (r.map G).r)))

end Modules

end ExoticS4.Annular
