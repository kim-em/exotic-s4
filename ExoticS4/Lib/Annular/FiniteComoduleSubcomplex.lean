module

public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.Homology.HomologicalComplex.OfSubobjects
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.Coalgebra.Comodule.Zero

/-!
# Finite subcomplexes of rational comodules

The finite subrepresentation property gives finite subcomplexes containing any specified finite
sets of vectors (X l.4346, 4351–4352). Only the specified degrees and their successors are needed.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.Annular

universe u v w

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Given a cochain complex of rational comodules and finitely many specified vectors in
finitely many degrees, there is a family of finite-dimensional subcomodules containing these
vectors and preserved by the differential. The subcomodules vanish outside the specified degrees
and their successors (X l.4346, 4351–4352). -/
theorem exists_finite_subcomodules_stable_under_d
    (K : CochainComplex (ComoduleCat.{u, v, w} k C) ℤ) (s : Finset ℤ)
    (vectors : ∀ i ∈ s, Finset (K.X i)) :
    ∃ S : ∀ i, Subcomodule k C (K.X i),
      (∀ i, Module.Finite k (S i)) ∧
      (∀ i ∉ s ∪ s.image (· + 1), S i = ⊥) ∧
      (∀ i j, (S i).map (K.d i j) ≤ S j) ∧
      (∀ i (hi : i ∈ s), (vectors i hi : Set (K.X i)) ⊆ S i) := by
  have hW (i : ℤ) : ∃ W : Subcomodule k C (K.X i), Module.Finite k W ∧
      (i ∉ s → W = ⊥) ∧ ∀ hi : i ∈ s, (vectors i hi : Set (K.X i)) ⊆ W := by
    by_cases hi : i ∈ s
    · obtain ⟨W, hfin, hspan⟩ := Subcomodule.exists_finite_subcomodule_of_fg (C := C)
        (Submodule.span k (vectors i hi : Set (K.X i)))
        (Submodule.fg_span (vectors i hi).finite_toSet)
      exact ⟨W, hfin, fun h ↦ (h hi).elim, fun _ ↦ Submodule.subset_span.trans hspan⟩
    · exact ⟨⊥, Module.Finite.bot k (K.X i), fun _ ↦ rfl, fun h ↦ (hi h).elim⟩
  choose W hfinite hzero hcontains using hW
  let S (i : ℤ) := W i ⊔ (W (i - 1)).map (K.d (i - 1) i)
  refine ⟨S, ?_, ?_, ?_, fun i hi ↦ (hcontains i hi).trans ?_⟩
  · intro i
    let : Module.Finite k (W i).toSubmodule := hfinite i
    let : Module.Finite k (W (i - 1)).toSubmodule := hfinite (i - 1)
    let : Module.Finite k ((W (i - 1)).map (K.d (i - 1) i)).toSubmodule :=
      Subcomodule.map_finite _ _
    exact Subcomodule.sup_finite _ _
  · intro i hi
    have h₁ : i ∉ s := fun h ↦ hi (Finset.mem_union.mpr (Or.inl h))
    have h₂ : i - 1 ∉ s := fun h ↦ hi (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i - 1, h, sub_add_cancel i 1⟩)))
    simp only [S, hzero i h₁, hzero (i - 1) h₂, Subcomodule.map_bot, sup_bot_eq]
  · intro i j
    by_cases hij : (ComplexShape.up ℤ).Rel i j
    · have h : i + 1 = j := hij
      have hprev : j - 1 = i := by omega
      change (W i ⊔ (W (i - 1)).map (K.d (i - 1) i)).map (K.d i j) ≤ S j
      rw [Subcomodule.map_sup]
      refine sup_le ?_ (Subcomodule.map_le_iff.mpr ?_)
      · change (W i).map (K.d i j) ≤ W j ⊔ (W (j - 1)).map (K.d (j - 1) j)
        rw [hprev]
        exact le_sup_right
      · intro x hx
        obtain ⟨y, _, rfl⟩ := Subcomodule.mem_map.mp hx
        change (K.d (i - 1) i ≫ K.d i j) y ∈ S j
        rw [K.d_comp_d]
        exact zero_mem _
    · apply Subcomodule.map_le_iff.mpr
      intro x _
      change K.d i j x ∈ S j
      rw [K.shape i j hij]
      exact zero_mem _
  · exact SetLike.coe_subset_coe.mpr (show W i ≤ S i from le_sup_left)

/-- Given a cochain complex of rational comodules and finitely many specified vectors in
finitely many degrees, there is a subcomplex with finite-dimensional terms and a monomorphic
inclusion into the original complex. The terms vanish outside the specified degrees and their
successors, and each specified vector lies in the image of the corresponding component of the
inclusion (X l.4351–4352). -/
theorem exists_finite_comodule_subcomplex
    (K : CochainComplex (ComoduleCat.{u, v, w} k C) ℤ) (s : Finset ℤ)
    (vectors : ∀ i ∈ s, Finset (K.X i)) :
    ∃ (L : CochainComplex (ComoduleCat.{u, v, w} k C) ℤ) (ι : L ⟶ K),
      Mono ι ∧ (∀ i, Module.Finite k (L.X i)) ∧
      (∀ i ∉ s ∪ s.image (· + 1), IsZero (L.X i)) ∧
      (∀ i (hi : i ∈ s), (vectors i hi : Set (K.X i)) ⊆ Set.range (ι.f i)) := by
  obtain ⟨S, hfinite, hzero, hd, hcontains⟩ :=
    exists_finite_subcomodules_stable_under_d K s vectors
  let inclusion (i : ℤ) : ComoduleCat.of k C (S i) ⟶ K.X i :=
    ComoduleCat.ofHom k C (S i).subtype
  let (i : ℤ) : Mono (inclusion i) :=
    ConcreteCategory.mono_of_injective (inclusion i) (S i).subtype_injective
  let A (i : ℤ) := Subobject.mk (inclusion i)
  have hA (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel i j) :
      (A j).Factors ((A i).arrow ≫ K.d i j) := by
    let d : ComoduleCat.of k C (S i) ⟶ ComoduleCat.of k C (S j) :=
      ComoduleCat.ofHom k C (((K.d i j).comp (S i).subtype).codRestrict (S j)
        (fun x ↦ by
          simpa only [Comodule.Hom.comp_apply, Subcomodule.subtype_apply] using
            Subcomodule.map_le_iff.mp (hd i j) x.property))
    have hd' : d ≫ inclusion j = inclusion i ≫ K.d i j :=
      Comodule.Hom.subtype_comp_codRestrict _ _ _
    change (Subobject.mk (inclusion j)).Factors ((A i).arrow ≫ K.d i j)
    refine (Subobject.mk_factors_iff _ _).mpr ⟨(Subobject.underlyingIso (inclusion i)).hom ≫ d, ?_⟩
    change ((Subobject.underlyingIso (inclusion i)).hom ≫ d) ≫ inclusion j =
      (A i).arrow ≫ K.d i j
    rw [Category.assoc, hd', ← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]
  let L := K.ofSubobjects A hA
  let ι := K.ofSubobjectsι A hA
  let e (i : ℤ) : L.X i ≅ ComoduleCat.of k C (S i) :=
    K.ofSubobjectsXIso A hA i ≪≫ Subobject.underlyingIso (inclusion i)
  refine ⟨L, ι, inferInstance, ?_, ?_, ?_⟩
  · intro i
    let : Module.Finite k (ComoduleCat.of k C (S i)) := hfinite i
    exact Module.Finite.equiv (ComoduleCat.isoToLinearEquiv k C (e i).symm)
  · intro i hi
    refine IsZero.of_iso ?_ (e i)
    rw [hzero i hi]
    let : Subsingleton ↥(⊥ : Subcomodule k C (K.X i)) :=
      ⟨fun x y ↦ Subtype.ext ((Subcomodule.mem_bot.mp x.property).trans
        (Subcomodule.mem_bot.mp y.property).symm)⟩
    exact ComoduleCat.isZero_of_subsingleton k C _
  · intro i hi x hx
    refine ⟨(e i).inv ⟨x, hcontains i hi hx⟩, ?_⟩
    have he : (e i).inv ≫ ι.f i = inclusion i := by
      simp [e, ι, A]
    change ((e i).inv ≫ ι.f i) ⟨x, hcontains i hi hx⟩ = x
    simpa only [inclusion, ComoduleCat.hom_ofHom,
      Subcomodule.subtype_apply] using
      congrArg (fun f : ComoduleCat.of k C (S i) ⟶ K.X i ↦ f ⟨x, hcontains i hi hx⟩) he

end ExoticS4.Annular
