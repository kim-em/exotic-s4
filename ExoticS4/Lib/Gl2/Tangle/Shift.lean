/-
Quantum shifts and all-quantum Hom complexes of foam complexes (F l.1196-1200, 1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Fibre
public import ExoticS4.Lib.Gl2.Tangle.CxDG

/-!
# Quantum shifts and Hom complexes

A degree-q arrow from X to Y is a degree-zero arrow from X to the foam
object with target shift `Y.shift + q`. Recall that shift n is F's q^(-n).
`FoamCat.homComplex` assembles all these arrows into a single `GComplex`,
using a direct sum over quantum degrees and the commutator differential in
all homological degrees. No normal-form comparison with Arc is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GComplex.Hom

variable {k : Type} [CommRing k] {ι : Type}

open Classical in
/-- A family of chain maps acts on direct sums of complexes. -/
def sumFamily {A B : ι → GComplex k} (F : ∀ i, GComplex.Hom (A i) (B i)) :
    GComplex.Hom (GComplex.sum ι A) (GComplex.sum ι B) where
  f := DirectSum.lmap (fun i => (F i).f)
  comm := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    change DirectSum.lmap (fun i => (F i).f)
      (DirectSum.lmap (fun i => (A i).d) (DirectSum.lof k ι (fun i => (A i).V) i x)) =
      DirectSum.lmap (fun i => (B i).d)
        (DirectSum.lmap (fun i => (F i).f) (DirectSum.lof k ι (fun i => (A i).V) i x))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
    exact congrArg (DirectSum.lof k ι (fun i => (B i).V) i) ((F i).comm_apply x)
  deg_le h q := by
    apply GComplex.sumDeg_le A
    intro i x hx
    change DirectSum.lmap (fun i => (F i).f) (DirectSum.lof k ι (fun i => (A i).V) i x) ∈
      (GComplex.sum ι B).deg h q
    rw [DirectSum.lmap_lof]
    exact @GComplex.lof_mem_sumDeg k _ ι (Classical.decEq ι) B h q i
      ((F i).f x) ((F i).deg_le h q hx)

end ExoticS4.GComplex.Hom

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R} {C : Type}

namespace FoamCat

/-- Add n to the stored shift (the paper's quantum shift by -n). -/
def shiftObj (X : FoamCat P k C) (n : ℤ) : FoamCat P k C := { X with shift := X.shift + n }

/-- The shift acts by the same actual matrix on arrows. -/
def shiftMap {X Y : FoamCat P k C} (n : ℤ) (f : X ⟶ Y) : shiftObj X n ⟶ shiftObj Y n :=
  ⟨f.val, f.property.of_eq (by dsimp [shiftObj]; ring)⟩

/-- Simultaneous quantum shift is a linear functor. -/
def shiftFunctor (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) (n : ℤ) :
    FoamCat P k C ⥤ FoamCat P k C where
  obj X := shiftObj X n
  map := shiftMap n
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance (n : ℤ) : (shiftFunctor P k C n).Additive where
  map_add := Subtype.ext rfl

instance (n : ℤ) : (shiftFunctor P k C n).Linear k where
  map_smul := fun _ _ => Subtype.ext rfl

/-- Shift all quantum labels of a finite foam complex. -/
def shiftCx (n : ℤ) : Cx (FoamCat P k C) ⥤ Cx (FoamCat P k C) :=
  Cx.map (shiftFunctor P k C n)

/-- The quantum-q summand of the Hom complex, with its actual q grading. -/
def homComplexQ (K L : Cx (FoamCat P k C)) (q : ℤ) : GComplex k :=
  (Cx.homComplex₀ (k := k) K ((shiftCx q).obj L)).qshift q

/-- The full bigraded commutator Hom complex of foam complexes: direct sum in
quantum degree, all matrices in homological degree. -/
def homComplex (K L : Cx (FoamCat P k C)) : GComplex k :=
  GComplex.sum ℤ (homComplexQ K L)

/-- Include a homogeneous quantum summand in the full Hom complex. -/
def homIncl (K L : Cx (FoamCat P k C)) (q : ℤ) :
    (homComplexQ K L q).V →ₗ[k] (homComplex K L).V :=
  GComplex.sumIncl (homComplexQ K L) q

/-- A degree-q chain map is a closed element of its quantum-q Hom summand. -/
theorem homComplexQ_closed {K L : Cx (FoamCat P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : (homComplexQ K L q).d φ.f = 0 :=
  Cx.Hom.closed φ

/-- The full Hom complex places a quantum-q chain map in bidegree (0,q). -/
theorem homIncl_deg {K L : Cx (FoamCat P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : homIncl K L q φ.f ∈ (homComplex K L).deg 0 q := by
  have hφ : φ.f ∈ (homComplexQ K L q).deg 0 q := by
    change φ.f ∈ Cx.homBideg (k := k) _ _ 0 (q - q)
    rw [sub_self, Cx.homBideg, ite_eq_left rfl]
    change IsHomog K.deg ((shiftCx q).obj L).deg 0 φ.f
    exact φ.deg
  exact @GComplex.lof_mem_sumDeg k _ ℤ (Classical.decEq ℤ)
    (homComplexQ K L) 0 q q φ.f hφ

/-- The included quantum-q chain map is closed in the full Hom complex. -/
theorem homIncl_closed {K L : Cx (FoamCat P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : (homComplex K L).d (homIncl K L q φ.f) = 0 := by
  classical
  change (GComplex.sum ℤ (homComplexQ K L)).d
    (GComplex.sumIncl (homComplexQ K L) q φ.f) = 0
  rw [GComplex.sum_d_incl, homComplexQ_closed, map_zero]

/-- Quantum shift preserves the degree-aware T relation. -/
theorem shift_teeRel (n : ℤ) {X Y : FoamCat P k C} {f g : X ⟶ Y}
    (h : teeRel f g) : teeRel (shiftMap n f) (shiftMap n g) := by
  change f.val - g.val ∈ teeFoamSub P k X.web Y.web ((Y.shift + n) - (X.shift + n))
  rw [add_sub_add_right_eq_sub]
  exact h

end FoamCat

namespace FoamCat₀

/-- Quantum shifts descend to the actual quotient category. -/
def shiftFunctor (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (C : Type) (n : ℤ) :
    FoamCat₀ P k C ⥤ FoamCat₀ P k C :=
  CategoryTheory.Quotient.lift FoamCat.teeRel (FoamCat.shiftFunctor P k C n ⋙ reduce P k C)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (FoamCat.shift_teeRel n h)

instance (n : ℤ) : (shiftFunctor P k C n).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := map_surjective (X := X.as) (Y := Y.as) g
    rfl

instance (n : ℤ) : (shiftFunctor P k C n).Linear k where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := map_surjective (X := X.as) (Y := Y.as) f
    rfl

/-- Quantum shift on actual finite reduced foam complexes. -/
def shiftCx (n : ℤ) : Cx (FoamCat₀ P k C) ⥤ Cx (FoamCat₀ P k C) :=
  Cx.map (shiftFunctor P k C n)

/-- The quantum-q part of the reduced commutator Hom complex. -/
def homComplexQ (K L : Cx (FoamCat₀ P k C)) (q : ℤ) : GComplex k :=
  (Cx.homComplex₀ (k := k) K ((shiftCx q).obj L)).qshift q

/-- The full bigraded Hom complex of finite reduced foam complexes, with the
commutator differential and a direct sum over every quantum degree. -/
def homComplex (K L : Cx (FoamCat₀ P k C)) : GComplex k :=
  GComplex.sum ℤ (homComplexQ K L)

/-- Include a quantum summand in the full reduced Hom complex. -/
def homIncl (K L : Cx (FoamCat₀ P k C)) (q : ℤ) :
    (homComplexQ K L q).V →ₗ[k] (homComplex K L).V :=
  GComplex.sumIncl (homComplexQ K L) q

/-- A quantum-q chain map is closed in the corresponding Hom summand. -/
theorem homComplexQ_closed {K L : Cx (FoamCat₀ P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : (homComplexQ K L q).d φ.f = 0 :=
  Cx.Hom.closed φ

/-- Quantum-q chain maps have bidegree (0,q) in the full reduced Hom complex. -/
theorem homIncl_deg {K L : Cx (FoamCat₀ P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : homIncl K L q φ.f ∈ (homComplex K L).deg 0 q := by
  have hφ : φ.f ∈ (homComplexQ K L q).deg 0 q := by
    change φ.f ∈ Cx.homBideg (k := k) _ _ 0 (q - q)
    rw [sub_self, Cx.homBideg, ite_eq_left rfl]
    change IsHomog K.deg ((shiftCx q).obj L).deg 0 φ.f
    exact φ.deg
  exact @GComplex.lof_mem_sumDeg k _ ℤ (Classical.decEq ℤ)
    (homComplexQ K L) 0 q q φ.f hφ

/-- Included quantum-q chain maps are closed in the full reduced Hom complex. -/
theorem homIncl_closed {K L : Cx (FoamCat₀ P k C)} (q : ℤ)
    (φ : K ⟶ (shiftCx q).obj L) : (homComplex K L).d (homIncl K L q φ.f) = 0 := by
  classical
  change (GComplex.sum ℤ (homComplexQ K L)).d
    (GComplex.sumIncl (homComplexQ K L) q φ.f) = 0
  rw [GComplex.sum_d_incl, homComplexQ_closed, map_zero]

/-- Reduction acts on the quantum-q commutator Hom complex. -/
def reduceHomComplexQ (K L : Cx (FoamCat P k C)) (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K L q)
      (homComplexQ (reduceCx.obj K) (reduceCx.obj L) q) where
  f := (Cx.homComplexMap₀ (reduce P k C) K ((FoamCat.shiftCx q).obj L)).f
  comm := (Cx.homComplexMap₀ (reduce P k C) K ((FoamCat.shiftCx q).obj L)).comm
  deg_le h r := (Cx.homComplexMap₀ (reduce P k C) K ((FoamCat.shiftCx q).obj L)).deg_le h (r - q)

/-- Reduction modulo T is a chain map of the full bigraded commutator complexes. -/
def reduceHomComplex (K L : Cx (FoamCat P k C)) :
    GComplex.Hom (FoamCat.homComplex K L) (homComplex (reduceCx.obj K) (reduceCx.obj L)) :=
  GComplex.Hom.sumFamily (reduceHomComplexQ K L)

end FoamCat₀

end ExoticS4.Gl2.Tangle
