/-
Finite complexes over a preadditive category, as matrices with a degree function: the complexes
of webs of paper F, Section 2.2 (F l.1181-1200, l.1272-1283).
-/
module

public import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Finite complexes over a preadditive category

For a preadditive category `A`, `Cx A` is the category of finite complexes over the additive
envelope of `A`: an object is a finite family of objects of `A` with a degree in `ℤ` for each
member and a square-zero matrix `d` of morphisms raising the degree by one. The underlying
objects and matrices are those of Mathlib's `CategoryTheory.Mat_`.

Morphisms are chain maps (`Cx.Hom`). `Cx.Homotopy` is the usual notion and `Cx.HEquiv` is
homotopy equivalence. An additive functor acts on complexes entrywise (`Cx.map`).

This is the minimal structure needed for the tangle complexes: the complex of a tangle diagram
with `n` crossings has `2ⁿ` members, the vertices of the cube of resolutions. Homological
degrees are cohomological (`d` raises the degree), as in F l.1281.
-/

@[expose] public noncomputable section

universe v u

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- A biadditive functor of two variables, in uncurried form. -/
structure Pairing (A : Type*) (B : Type*) (D : Type*) [Category A] [Category B] [Category D]
    [Preadditive A] [Preadditive B] [Preadditive D] where
  /-- The action on objects. -/
  obj : A → B → D
  /-- The action on morphisms. -/
  map : ∀ {X X' : A} {Y Y' : B}, (X ⟶ X') → (Y ⟶ Y') → (obj X Y ⟶ obj X' Y')
  map_id : ∀ (X : A) (Y : B), map (𝟙 X) (𝟙 Y) = 𝟙 (obj X Y)
  map_comp : ∀ {X X' X'' : A} {Y Y' Y'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y''), map (f ≫ f') (g ≫ g') = map f g ≫ map f' g'
  map_add_left : ∀ {X X' : A} {Y Y' : B} (f f' : X ⟶ X') (g : Y ⟶ Y'),
    map (f + f') g = map f g + map f' g
  map_add_right : ∀ {X X' : A} {Y Y' : B} (f : X ⟶ X') (g g' : Y ⟶ Y'),
    map f (g + g') = map f g + map f g'

/-- A matrix of morphisms is homogeneous of degree `n` when its nonzero entries raise the degree
by `n`. -/
def IsHomog {M N : Mat_ A} (dM : M.ι → ℤ) (dN : N.ι → ℤ) (n : ℤ) (f : M ⟶ N) : Prop :=
  ∀ i j, f i j ≠ 0 → dN j = dM i + n

namespace IsHomog

variable {M N K : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {dK : K.ι → ℤ} {n m : ℤ}

theorem zero : IsHomog dM dN n (0 : M ⟶ N) := fun _ _ h => (h rfl).elim

theorem add {f g : M ⟶ N} (hf : IsHomog dM dN n f) (hg : IsHomog dM dN n g) :
    IsHomog dM dN n (f + g) := by
  intro i j h
  by_cases h' : f i j = 0
  · exact hg i j (by rwa [Mat_.add_apply, h', zero_add] at h)
  · exact hf i j h'

theorem neg {f : M ⟶ N} (hf : IsHomog dM dN n f) : IsHomog dM dN n (-f) := by
  intro i j h
  refine hf i j fun h' => h ?_
  change -(f i j) = 0
  rw [h', neg_zero]

theorem sub {f g : M ⟶ N} (hf : IsHomog dM dN n f) (hg : IsHomog dM dN n g) :
    IsHomog dM dN n (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem comp {f : M ⟶ N} {g : N ⟶ K} (hf : IsHomog dM dN n f) (hg : IsHomog dN dK m g) :
    IsHomog dM dK (n + m) (f ≫ g) := by
  intro i k h
  rw [Mat_.comp_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ : f i j ≠ 0 := fun h' => hj (by rw [h', Limits.zero_comp])
  have h₂ : g j k ≠ 0 := fun h' => hj (by rw [h', Limits.comp_zero])
  rw [hg j k h₂, hf i j h₁, add_assoc]

theorem id : IsHomog dM dM 0 (𝟙 M) := by
  intro i j h
  by_cases hij : i = j
  · rw [hij, add_zero]
  · exact (h (Mat_.id_apply_of_ne M i j hij)).elim

theorem of_eq {f : M ⟶ N} (hf : IsHomog dM dN n f) (h : n = m) : IsHomog dM dN m f := h ▸ hf

end IsHomog

variable (A) in
/-- A finite complex over the additive envelope of `A`. -/
structure Cx where
  /-- The members of the complex. -/
  X : Mat_ A
  /-- Their homological degrees. -/
  deg : X.ι → ℤ
  /-- The differential. -/
  d : X ⟶ X
  d_deg : IsHomog deg deg 1 d
  d_comp_d : d ≫ d = 0

namespace Cx

/-- A chain map. -/
@[ext]
structure Hom (K L : Cx A) where
  /-- The underlying matrix. -/
  f : K.X ⟶ L.X
  deg : IsHomog K.deg L.deg 0 f
  comm : K.d ≫ f = f ≫ L.d

instance : Category (Cx A) where
  Hom := Hom
  id K := ⟨𝟙 K.X, IsHomog.id, by rw [Category.comp_id, Category.id_comp]⟩
  comp φ ψ := ⟨φ.f ≫ ψ.f, (φ.deg.comp ψ.deg).of_eq (add_zero 0), by
    rw [← Category.assoc, φ.comm, Category.assoc, ψ.comm, Category.assoc]⟩
  id_comp φ := Hom.ext (Category.id_comp _)
  comp_id φ := Hom.ext (Category.comp_id _)
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _)

@[simp] theorem id_f (K : Cx A) : (𝟙 K : K ⟶ K).f = 𝟙 K.X := rfl

@[simp] theorem comp_f {K L N : Cx A} (φ : K ⟶ L) (ψ : L ⟶ N) : (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

@[ext] theorem hom_ext {K L : Cx A} {φ ψ : K ⟶ L} (h : φ.f = ψ.f) : φ = ψ := Hom.ext h

/-- A homotopy between two chain maps. -/
structure Homotopy {K L : Cx A} (φ ψ : K ⟶ L) where
  /-- The underlying matrix, of degree `-1`. -/
  h : K.X ⟶ L.X
  deg : IsHomog K.deg L.deg (-1) h
  eq : φ.f = K.d ≫ h + h ≫ L.d + ψ.f

/-- Two chain maps are homotopic. -/
def Homotopic {K L : Cx A} (φ ψ : K ⟶ L) : Prop := Nonempty (Homotopy φ ψ)

namespace Homotopic

variable {K L N : Cx A}

theorem refl (φ : K ⟶ L) : Homotopic φ φ :=
  ⟨⟨0, IsHomog.zero, by rw [Limits.comp_zero, Limits.zero_comp, add_zero, zero_add]⟩⟩

theorem of_eq {φ ψ : K ⟶ L} (h : φ = ψ) : Homotopic φ ψ := h ▸ refl φ

theorem symm {φ ψ : K ⟶ L} (h : Homotopic φ ψ) : Homotopic ψ φ := by
  obtain ⟨h⟩ := h
  refine ⟨⟨-h.h, h.deg.neg, ?_⟩⟩
  rw [h.eq, Preadditive.comp_neg, Preadditive.neg_comp]
  abel

theorem trans {φ ψ χ : K ⟶ L} (h : Homotopic φ ψ) (h' : Homotopic ψ χ) : Homotopic φ χ := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  refine ⟨⟨h.h + h'.h, h.deg.add h'.deg, ?_⟩⟩
  rw [h.eq, h'.eq, Preadditive.comp_add, Preadditive.add_comp]
  abel

theorem comp_left {φ ψ : K ⟶ L} (h : Homotopic φ ψ) (χ : L ⟶ N) :
    Homotopic (φ ≫ χ) (ψ ≫ χ) := by
  obtain ⟨h⟩ := h
  refine ⟨⟨h.h ≫ χ.f, (h.deg.comp χ.deg).of_eq (add_zero _), ?_⟩⟩
  rw [comp_f, comp_f, h.eq, Preadditive.add_comp, Preadditive.add_comp, Category.assoc,
    Category.assoc, Category.assoc, χ.comm]

theorem comp_right (χ : K ⟶ L) {φ ψ : L ⟶ N} (h : Homotopic φ ψ) :
    Homotopic (χ ≫ φ) (χ ≫ ψ) := by
  obtain ⟨h⟩ := h
  refine ⟨⟨χ.f ≫ h.h, (χ.deg.comp h.deg).of_eq (zero_add _), ?_⟩⟩
  rw [comp_f, comp_f, h.eq, Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, χ.comm]

end Homotopic

/-- A homotopy equivalence of complexes. -/
structure HEquiv (K L : Cx A) where
  /-- The forward chain map. -/
  hom : K ⟶ L
  /-- The backward chain map. -/
  inv : L ⟶ K
  hom_inv : Homotopic (hom ≫ inv) (𝟙 K)
  inv_hom : Homotopic (inv ≫ hom) (𝟙 L)

namespace HEquiv

variable {K L N : Cx A}

/-- An isomorphism of complexes is a homotopy equivalence. -/
def ofIso (e : K ≅ L) : HEquiv K L :=
  ⟨e.hom, e.inv, .of_eq e.hom_inv_id, .of_eq e.inv_hom_id⟩

/-- The identity homotopy equivalence. -/
def refl (K : Cx A) : HEquiv K K := ofIso (Iso.refl K)

/-- The inverse homotopy equivalence. -/
def symm (e : HEquiv K L) : HEquiv L K := ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

/-- The composite of two homotopy equivalences. -/
def trans (e : HEquiv K L) (e' : HEquiv L N) : HEquiv K N where
  hom := e.hom ≫ e'.hom
  inv := e'.inv ≫ e.inv
  hom_inv := by
    have h := (e'.hom_inv.comp_left e.inv).comp_right e.hom
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using h.trans e.hom_inv
  inv_hom := by
    have h := (e.inv_hom.comp_left e'.hom).comp_right e'.inv
    rw [Category.id_comp] at h
    simpa only [Category.assoc] using h.trans e'.inv_hom

end HEquiv

/-! ### Additive functors -/

section Map

variable {B : Type*} [Category B] [Preadditive B] (F : A ⥤ B) [F.Additive]

theorem mapMat_map_zero (M N : Mat_ A) : F.mapMat_.map (0 : M ⟶ N) = 0 := by
  ext i j
  exact F.map_zero _ _

theorem mapMat_map_add {M N : Mat_ A} (f g : M ⟶ N) :
    F.mapMat_.map (f + g) = F.mapMat_.map f + F.mapMat_.map g := by
  ext i j
  exact F.map_add

theorem isHomog_map {M N : Mat_ A} {dM : M.ι → ℤ} {dN : N.ι → ℤ} {n : ℤ} {f : M ⟶ N}
    (hf : IsHomog dM dN n f) :
    IsHomog (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) dM dN n (F.mapMat_.map f) := by
  intro i j h
  refine hf i j fun h' => h ?_
  change F.map (f i j) = 0
  rw [h', F.map_zero]

/-- An additive functor acts on complexes. -/
protected def map : Cx A ⥤ Cx B where
  obj K :=
    { X := F.mapMat_.obj K.X
      deg := K.deg
      d := F.mapMat_.map K.d
      d_deg := isHomog_map F K.d_deg
      d_comp_d := by rw [← CategoryTheory.Functor.map_comp, K.d_comp_d, mapMat_map_zero] }
  map φ :=
    { f := F.mapMat_.map φ.f
      deg := isHomog_map F φ.deg
      comm := by
        rw [← CategoryTheory.Functor.map_comp, φ.comm, CategoryTheory.Functor.map_comp] }
  map_id K := hom_ext (F.mapMat_.map_id K.X)
  map_comp φ ψ := hom_ext (F.mapMat_.map_comp φ.f ψ.f)

theorem Homotopic.map {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopic φ ψ) :
    Homotopic ((Cx.map F).map φ) ((Cx.map F).map ψ) := by
  obtain ⟨h⟩ := h
  refine ⟨⟨F.mapMat_.map h.h, isHomog_map F h.deg, ?_⟩⟩
  refine (congrArg F.mapMat_.map h.eq).trans ?_
  rw [mapMat_map_add, mapMat_map_add, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  rfl

/-- An additive functor preserves homotopy equivalences. -/
def HEquiv.map {K L : Cx A} (e : HEquiv K L) : HEquiv ((Cx.map F).obj K) ((Cx.map F).obj L) where
  hom := (Cx.map F).map e.hom
  inv := (Cx.map F).map e.inv
  hom_inv := by
    have h := e.hom_inv.map F
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
  inv_hom := by
    have h := e.inv_hom.map F
    rwa [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h

end Map

end Cx

end ExoticS4.Gl2.Tangle
