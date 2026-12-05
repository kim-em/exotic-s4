/-
Explicit four-term chain contraction for the Reidemeister-II calculation (F l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# The RII diamond contraction

The cube is `U → B ⊕ V → D`, with edges `a,b,c,d` and `a ≫ c + b ≫ d = 0`.
A cap `β : B → U` and cup `γ : D → B` cancel the outside terms. The projection
has middle row `(-β ≫ b, 1)`, the inclusion has column `(-d ≫ γ, 1)`, and the
homotopy has entries `-β` and `-γ`. The signs are explicit, as required for the
local movie calculation of F l.1272-1283 and the Koszul rule at l.1283.

This is an algebraic helper: it does not assert the concrete foam cancellation or
neck-cutting identities, or prove Reidemeister II for the bigon by itself.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Cx.RIIDiamond
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]

/-- The four vertices, ordered as the two-crossing cube. -/
abbrev obj (U B V D : A) : Mat_ A := ⟨Bool × Bool, fun p => match p with
  | (false, false) => U
  | (true, false) => B
  | (false, true) => V
  | (true, true) => D⟩

/-- The four nonzero differential entries of the RII diamond. -/
def differential {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D) (d : V ⟶ D) :
    obj U B V D ⟶ obj U B V D := fun p => match p with
  | (false, false) => fun
      | (true, false) => a
      | (false, true) => b
      | _ => 0
  | (true, false) => fun
      | (true, true) => c
      | _ => 0
  | (false, true) => fun
      | (true, true) => d
      | _ => 0
  | (true, true) => fun _ => 0

/-- The homological degrees -1, 0, 0, 1 of the diamond. -/
def degree (p : Bool × Bool) : ℤ := match p with
  | (false, false) => -1
  | (true, true) => 1
  | _ => 0

/-- The RII diamond complex; `sq` is the signed square relation. -/
def complex {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D) (d : V ⟶ D)
    (sq : a ≫ c + b ≫ d = 0) : Cx A where
  X := obj U B V D
  deg := degree
  d := differential a b c d
  d_deg := by
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first | rfl | exact (h rfl).elim
  d_comp_d := by
    apply Mat_.hom_ext
    intro p q
    change ∑ r : Bool × Bool, differential a b c d p r ≫ differential a b c d r q = 0
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp only [differential, Limits.zero_comp, Limits.comp_zero, zero_add, add_zero, sq]

/-- The underlying matrix object of a complex concentrated at one vertex. -/
abbrev singleObj (V : A) : Mat_ A := ⟨Unit, fun _ => V⟩

/-- Project onto the surviving middle vertex, correcting by the left cap. -/
def projectionMatrix {U B V D : A} (b : U ⟶ V) (β : B ⟶ U) :
    obj U B V D ⟶ singleObj V := fun p _ => match p with
  | (true, false) => -(β ≫ b)
  | (false, true) => 𝟙 V
  | _ => 0

/-- Include the surviving vertex, correcting by the right cup. -/
def inclusionMatrix {U B V D : A} (d : V ⟶ D) (γ : D ⟶ B) :
    singleObj V ⟶ obj U B V D := fun _ p => match p with
  | (true, false) => -(d ≫ γ)
  | (false, true) => 𝟙 V
  | _ => 0

/-- The negative cap/cup homotopy, of homological degree -1. -/
def homotopyMatrix {U B V D : A} (β : B ⟶ U) (γ : D ⟶ B) :
    obj U B V D ⟶ obj U B V D := fun p => match p with
  | (true, false) => fun
      | (false, false) => -β
      | _ => 0
  | (true, true) => fun
      | (true, false) => -γ
      | _ => 0
  | _ => fun _ => 0

/-- The explicit projection is a chain map when the left cap cancels the first edge. -/
def projection {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (ha : a ≫ β = 𝟙 U) :
    complex a b c d sq ⟶ single V 0 where
  f := projectionMatrix b β
  deg := by
    rintro ⟨(_ | _), (_ | _)⟩ ⟨⟩ h <;> first | rfl | exact (h rfl).elim
  comm := by
    change differential a b c d ≫ projectionMatrix b β =
      projectionMatrix b β ≫ (0 : singleObj V ⟶ _)
    rw [Limits.comp_zero]
    apply Mat_.hom_ext
    intro p q
    change ∑ r : Bool × Bool, differential a b c d p r ≫ projectionMatrix b β r q = 0
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rcases p with ⟨(_ | _), (_ | _)⟩ <;> cases q <;>
      simp [differential, projectionMatrix, Preadditive.comp_neg, ← Category.assoc, ha]


/-- The explicit inclusion is a chain map when the right cup cancels the last edge. -/
def inclusion {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (γ : D ⟶ B) (hc : γ ≫ c = 𝟙 D) :
    single V 0 ⟶ complex a b c d sq where
  f := inclusionMatrix d γ
  deg := by
    rintro ⟨⟩ ⟨(_ | _), (_ | _)⟩ h <;> first | rfl | exact (h rfl).elim
  comm := by
    change (0 : singleObj V ⟶ _) ≫ inclusionMatrix d γ = inclusionMatrix d γ ≫ differential a b c d
    rw [Limits.zero_comp]
    apply Mat_.hom_ext
    intro p q
    change 0 = ∑ r : Bool × Bool, inclusionMatrix d γ p r ≫ differential a b c d r q
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases p
    rcases q with ⟨(_ | _), (_ | _)⟩ <;>
      simp [differential, inclusionMatrix, Preadditive.neg_comp, Category.assoc, hc]

/-- The sphere relation makes inclusion followed by projection exactly the identity. -/
theorem inclusion_projection {U B V D : A} (b : U ⟶ V) (d : V ⟶ D)
    (β : B ⟶ U) (γ : D ⟶ B) (sphere : γ ≫ β = 0) :
    inclusionMatrix d γ ≫ projectionMatrix b β = 𝟙 (singleObj V) := by
  apply Mat_.hom_ext
  intro p q
  change ∑ r : Bool × Bool, inclusionMatrix d γ p r ≫ projectionMatrix b β r q = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases p
  cases q
  suffices d ≫ γ ≫ β ≫ b = 0 by
    simpa [inclusionMatrix, projectionMatrix, Mat_.id_apply_self, Preadditive.neg_comp,
      Preadditive.comp_neg,
      Category.assoc] using this
  rw [← Category.assoc γ β b, sphere, Limits.zero_comp, Limits.comp_zero]

/-- Neck cutting supplies the homotopy from projection followed by inclusion to the identity. -/
theorem projection_inclusion {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (β : B ⟶ U) (γ : D ⟶ B) (ha : a ≫ β = 𝟙 U) (hc : γ ≫ c = 𝟙 D)
    (neck : β ≫ a + c ≫ γ + (β ≫ b) ≫ d ≫ γ = 𝟙 B) :
    projectionMatrix b β ≫ inclusionMatrix d γ =
      differential a b c d ≫ homotopyMatrix β γ +
        homotopyMatrix β γ ≫ differential a b c d + 𝟙 (obj U B V D) := by
  apply Mat_.hom_ext
  intro p q
  change (∑ r : Unit, projectionMatrix b β p r ≫ inclusionMatrix d γ r q) =
    (∑ r : Bool × Bool, differential a b c d p r ≫ homotopyMatrix β γ r q) +
    (∑ r : Bool × Bool, homotopyMatrix β γ p r ≫ differential a b c d r q) +
    (𝟙 (obj U B V D) : _ ⟶ _) p q
  simp only [Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool]
  have hn : β ≫ b ≫ d ≫ γ = -(c ≫ γ) - β ≫ a + 𝟙 B := by
    simp only [Category.assoc] at neck
    rw [← neck]
    abel
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> rcases q with ⟨(_ | _), (_ | _)⟩ <;>
    simp [projectionMatrix, inclusionMatrix, differential, homotopyMatrix, Preadditive.comp_neg,
      Preadditive.neg_comp,
      Category.assoc, ha, hc, hn, sub_eq_add_neg]

/-- The explicit RII diamond contraction (F l.1272-1283). Instantiating it for foams requires the
two cancellation identities, the sphere relation and neck cutting; this definition assumes
none of the RII conclusions. -/
def equiv {U B V D : A} (a : U ⟶ B) (b : U ⟶ V) (c : B ⟶ D)
    (d : V ⟶ D) (sq : a ≫ c + b ≫ d = 0) (β : B ⟶ U) (γ : D ⟶ B)
    (ha : a ≫ β = 𝟙 U) (hc : γ ≫ c = 𝟙 D) (sphere : γ ≫ β = 0)
    (neck : β ≫ a + c ≫ γ + (β ≫ b) ≫ d ≫ γ = 𝟙 B) :
    HEquiv (complex a b c d sq) (single V 0) where
  hom := projection a b c d sq β ha
  inv := inclusion a b c d sq γ hc
  hom_inv := ⟨⟨homotopyMatrix β γ, by
    rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
      first | rfl | exact (h rfl).elim,
    projection_inclusion a b c d β γ ha hc neck⟩⟩
  inv_hom := Homotopic.of_eq (hom_ext (inclusion_projection b d β γ sphere))

end ExoticS4.Gl2.Tangle.Cx.RIIDiamond
