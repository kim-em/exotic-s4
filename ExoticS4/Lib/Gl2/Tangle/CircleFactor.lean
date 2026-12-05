/-
Eliminating a bare circle from intermediate foam objects (F l.1211-1212, 1233-1247).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Fibre

/-! # Circle elimination in compositions

Neck cutting replaces composition through a web with a bare circle by the sum
of two compositions through the underlying web, with opposite quantum shifts.
This concerns the actual foam lattice, including its degree-aware T = 0 fibre.
It makes no assertion about which lattices occur between circle-free webs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {C : Type} {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

namespace FoamCat

/-- Composition through a bare circle factors through the two shifted copies
of its underlying web (F l.1211-1212, 1233-1247). -/
theorem comp_through_circle {X Y W : FoamCat P k C}
    (f : X ⟶ W.circleObject) (g : W.circleObject ⟶ Y) :
    f ≫ g = (f ≫ W.circleDotCap) ≫ (W.circleCup ≫ g) +
      (f ≫ W.circleCap) ≫ (W.circleDotCup ≫ g) := by
  simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Category.comp_id, Category.id_comp] using
    congrArg (fun h => f ≫ h ≫ g) (circle_resolution W).symm

variable {D : Type*} [Category D] [Preadditive D] [Linear k D]
  (F : FoamCat P k C ⥤ D) [F.Additive] [F.Linear k]

/-- Delooping splits every Hom out of a bare-circle object into the two shifted
Hom modules. It applies in particular after the homogeneous T = 0 reduction. -/
def circleSourceHomEquiv (W : FoamCat P k C) (Y : D) :
    (F.obj W.circleObject ⟶ Y) ≃ₗ[k]
      ((F.obj (W.shiftBy 1) ⟶ Y) × (F.obj (W.shiftBy (-1)) ⟶ Y)) where
  toFun f := (F.map W.circleCup ≫ f, F.map W.circleDotCup ≫ f)
  invFun v := F.map W.circleDotCap ≫ v.1 + F.map W.circleCap ≫ v.2
  left_inv f := by
    simpa only [F.map_comp, F.map_add, F.map_id, Preadditive.add_comp,
      Category.assoc, Category.id_comp] using
      congrArg (fun h => F.map h ≫ f) (circle_resolution W)
  right_inv v := by
    apply Prod.ext <;> simp [Preadditive.comp_add, ← Category.assoc, ← F.map_comp,
      circleCup_dotCap, circleCup_cap, circleDotCup_dotCap, circleDotCup_cap]
  map_add' f g := by simp [Preadditive.comp_add]
  map_smul' r f := by simp [Linear.comp_smul]

/-- The corresponding decomposition of Hom into a bare-circle object. -/
def circleTargetHomEquiv (W : FoamCat P k C) (X : D) :
    (X ⟶ F.obj W.circleObject) ≃ₗ[k]
      ((X ⟶ F.obj (W.shiftBy 1)) × (X ⟶ F.obj (W.shiftBy (-1)))) where
  toFun f := (f ≫ F.map W.circleDotCap, f ≫ F.map W.circleCap)
  invFun v := v.1 ≫ F.map W.circleCup + v.2 ≫ F.map W.circleDotCup
  left_inv f := by
    simpa only [F.map_comp, F.map_add, F.map_id, Preadditive.comp_add,
      Category.assoc, Category.comp_id] using
      congrArg (fun h => f ≫ F.map h) (circle_resolution W)
  right_inv v := by
    apply Prod.ext <;> simp [Preadditive.add_comp, Category.assoc, ← F.map_comp,
      circleCup_dotCap, circleCup_cap, circleDotCup_dotCap, circleDotCup_cap]
  map_add' f g := by simp [Preadditive.add_comp]
  map_smul' r f := by simp [Linear.smul_comp]

omit [Linear k D] [F.Linear k] in
/-- Circle elimination survives every additive linear realization, including
`FoamCat₀.reduce`. The outside objects need not lie in its image. -/
theorem comp_through_circle_map {X Y : D} (W : FoamCat P k C)
    (f : X ⟶ F.obj W.circleObject) (g : F.obj W.circleObject ⟶ Y) :
    f ≫ g = (f ≫ F.map W.circleDotCap) ≫ (F.map W.circleCup ≫ g) +
      (f ≫ F.map W.circleCap) ≫ (F.map W.circleDotCup ≫ g) := by
  simpa only [F.map_comp, F.map_add, F.map_id, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc, Category.id_comp] using
    congrArg (fun h => f ≫ F.map h ≫ g) (circle_resolution W).symm

omit [F.Linear k] in
/-- A lattice closed under composites through the two underlying shifts also
contains every composite through the bare circle. This is a usable elimination
step for the matching integrality problem, without a general-web normal form. -/
theorem comp_through_circle_mem {X Y : D} (W : FoamCat P k C)
    (S : Submodule k (X ⟶ Y))
    (hplus : ∀ (u : X ⟶ F.obj (W.shiftBy 1)) (v : F.obj (W.shiftBy 1) ⟶ Y), u ≫ v ∈ S)
    (hminus : ∀ (u : X ⟶ F.obj (W.shiftBy (-1)))
      (v : F.obj (W.shiftBy (-1)) ⟶ Y), u ≫ v ∈ S)
    (f : X ⟶ F.obj W.circleObject) (g : F.obj W.circleObject ⟶ Y) : f ≫ g ∈ S := by
  rw [comp_through_circle_map F W f g]
  exact S.add_mem (hplus _ _) (hminus _ _)

end FoamCat

end ExoticS4.Gl2.Tangle
