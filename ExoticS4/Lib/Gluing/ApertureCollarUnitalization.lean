module

public import TauCeti.Topology.Homotopy.Extension.MappingCylinder
public import TauCeti.Topology.Homotopy.Extension.Pushout
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Adjoining zero-length product collars

The positive lengths parametrize the standard proper unary compressions.
Their inclusion into the nonnegative lengths is a homotopy equivalence.
The mapping cylinder gives a homotopy pushout for adjoining these collars
to the proper operation space at a fixed color (F 326–338).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set TauCeti Topology
open scoped NNReal unitInterval

namespace ExoticS4.ApertureCollar

/-- Lengths of standard proper unary product collars (F 326–338). -/
abbrev PositiveLength := {l : ℝ≥0 // 0 < l}

/-- Adjoin length zero to the collar parameter (F 330–338). -/
def includeLength : C(PositiveLength, ℝ≥0) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- The positive-collar inclusion is a homotopy equivalence. A homotopy inverse
adds one to the length, and translation by the homotopy parameter compares its
composites with the identities (F 337–338). -/
def lengthHomotopyEquiv : PositiveLength ≃ₕ ℝ≥0 where
  toFun := includeLength
  invFun := ⟨fun l ↦ ⟨l + 1, by positivity⟩, by fun_prop⟩
  left_inv := by
    refine ⟨Homotopy.symm ?_⟩
    exact {
      toFun := fun p ↦ ⟨p.2.val + ⟨(p.1 : ℝ), p.1.property.1⟩,
        lt_of_lt_of_le p.2.property (le_add_of_nonneg_right bot_le)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun l ↦ Subtype.ext (by exact add_zero l.val)
      map_one_left := fun _ ↦ rfl }
  right_inv := by
    refine ⟨Homotopy.symm ?_⟩
    exact {
      toFun := fun p ↦ p.2 + ⟨(p.1 : ℝ), p.1.property.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun l ↦ add_zero l
      map_one_left := fun _ ↦ rfl }

variable {ι P : Type} [TopologicalSpace P]

/-- The parameter of simultaneous standard collars at the selected unary vertices
(F 330–338). -/
def simultaneousLengths (ι : Type) :
    (ι → PositiveLength) ≃ₕ (ι → ℝ≥0) :=
  .piCongrRight fun _ ↦ lengthHomotopyEquiv

variable (compress : C(ι → PositiveLength, P))

local notation "bottom" => TopCat.ofHom (MappingCylinder.incl compress)
local notation "lengths" => TopCat.ofHom (HomotopyEquiv.toFun (simultaneousLengths ι))

/-- The homotopy pushout attaching the standard collars. The cylinder replaces
the given compression map by its bottom inclusion (F 330–338). -/
abbrev Adjoined : TopCat :=
  pushout bottom lengths

/-- The canonical map from the proper operation space into the homotopy
pushout (F 330–338). -/
def proper : C(P, Adjoined compress) :=
  (pushout.inl bottom lengths).hom.comp (MappingCylinder.mkBase compress)

/-- The adjoined nonnegative product collars (F 330–338). -/
def collars : C(ι → ℝ≥0, Adjoined compress) :=
  (pushout.inr bottom lengths).hom

/-- On positive lengths the formal collars are compared with the standard
compressions by the very paths used in the homotopy pushout (F 330–338). -/
def compressionHomotopy :
    (collars compress |>.comp (simultaneousLengths ι).toFun).Homotopy
      ((proper compress).comp compress) where
  toFun p := pushout.inl bottom lengths (MappingCylinder.mkCyl compress p)
  continuous_toFun := (pushout.inl bottom lengths).hom.continuous.comp
    (MappingCylinder.mkCyl compress).continuous
  map_zero_left x := by
    change pushout.inl bottom lengths (MappingCylinder.mkCyl compress (0, x)) = _
    rw [← MappingCylinder.incl_apply]
    exact (IsPushout.of_hasPushout bottom lengths).w_apply x
  map_one_left x := congrArg (pushout.inl bottom lengths)
    (MappingCylinder.mkCyl_one (f := compress) x)

/-- A map on both collar presentations that agrees at positive lengths
induces a continuous map out of the homotopy pushout (F 330–338). -/
def desc {Q : Type} [TopologicalSpace Q] (onProper : C(P, Q))
    (onCollars : C(ι → ℝ≥0, Q))
    (h : ∀ l, onProper (compress l) = onCollars (simultaneousLengths ι l)) :
    C(Adjoined compress, Q) :=
  (pushout.desc (TopCat.ofHom (onProper.comp (MappingCylinder.proj compress)))
    (TopCat.ofHom onCollars) (by
      ext l : 1
      change onProper (MappingCylinder.proj compress (MappingCylinder.incl compress l)) = _
      rw [MappingCylinder.incl_apply, MappingCylinder.proj_mkCyl]
      exact h l)).hom

@[simp] theorem desc_collars {Q : Type} [TopologicalSpace Q] (onProper : C(P, Q))
    (onCollars : C(ι → ℝ≥0, Q))
    (h : ∀ l, onProper (compress l) = onCollars (simultaneousLengths ι l))
    (l : ι → ℝ≥0) :
    desc compress onProper onCollars h (collars compress l) = onCollars l := by
  simp only [desc, collars, ← ConcreteCategory.comp_apply, pushout.inr_desc]
  rfl

/-- The inclusion of proper operations in the homotopy pushout is a homotopy
equivalence, including when several collar lengths are adjoined at once
(F 330–338). -/
theorem exists_properHomotopyEquiv :
    ∃ e : P ≃ₕ Adjoined compress, e.toFun = proper compress := by
  let h := IsPushout.id_vert bottom
  let h' := IsPushout.of_hasPushout bottom lengths
  let e := simultaneousLengths ι
  obtain ⟨G, -, h₁, h₂⟩ := h.exists_homotopic_id_of_homotopic_id h'
    (MappingCylinder.isClosedEmbedding_incl.isEmbedding)
    (MappingCylinder.hasHomotopyExtensionProperty_range_incl (f := compress))
    (Category.id_comp lengths)
    (f := lengths) (g := TopCat.ofHom e.invFun) e.left_inv e.right_inv
    (Category.id_comp (pushout.inl bottom lengths)) h'.w
  let attach : MappingCylinder compress ≃ₕ Adjoined compress :=
    ⟨(pushout.inl bottom lengths).hom, G.hom, h₁, h₂⟩
  refine ⟨(MappingCylinder.homotopyEquiv compress).symm.trans attach, ContinuousMap.ext ?_⟩
  intro p
  change pushout.inl bottom lengths ((MappingCylinder.homotopyEquiv compress).symm p) = _
  rw [MappingCylinder.homotopyEquiv_symm_apply]
  rfl

end ExoticS4.ApertureCollar
