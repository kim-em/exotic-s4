module

public import ExoticS4.Lib.Strict.TorusBandAcceptance
public import ExoticS4.Lib.Homological.DGCat.BarMapCoherent

/-!
# Coherent-bar realization of the marked cap/two-wire test

K.5c.3; F l.1346–1383 and 2591–2595. A realization assigns actual coherent-bar
maps to the abstract planar operations, with identity/composition on cohomology.
We do not replace these maps by maps on tangle objects or assume strict chain-level
functoriality. Constructing this realization for gl₂ and the relevant traces, with
unit/substitution and lower-width compatibility, remains a geometric obligation.
-/

@[expose] public section

universe v u

namespace ExoticS4.Strict.TorusBand

open CategoryTheory MonoidalCategory
open DGCat

variable {k : Type} [CommRing k]
variable {D : Type u} [Category.{v} D]

/-- An enhanced realization of the selected planar operations. Its arrows are actual
coherent maps, and only their induced cohomology maps are required to compose strictly.
A full coherent homotopy supplies the latter equation by
`CoherentBar.homotopic_data_induce_same_mapH`. No instance for gl₂ is assumed. -/
structure CoherentPlanarRealization (k : Type) [CommRing k] (D : Type u) [Category.{v} D] where
  /-- Shifted internal layers for each retained planar object. -/
  layer : D → ℕ → GComplex k
  /-- Explicit square-zero higher differential data. -/
  kernel : ∀ a, CoherentBar.Data (layer a)
  /-- Coherent maps for the actual marked planar arrows. -/
  operation : ∀ {a b}, (a ⟶ b) → CoherentBar.Map (kernel a) (kernel b)
  /-- Identity on cohomology, allowing chain homotopies in the realization. -/
  map_id : ∀ a, (operation (𝟙 a)).chainMap.mapH = LinearMap.id
  /-- Composition on cohomology with every higher component retained. -/
  map_comp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c),
    (operation (f ≫ g)).chainMap.mapH =
      (operation g).chainMap.mapH ∘ₗ (operation f).chainMap.mapH

namespace CoherentPlanarRealization

variable (E : CoherentPlanarRealization k D)
variable [MonoidalCategory D] [BraidedCategory D]

/-- The marked slide realized as an actual chain map of enhanced bars. -/
noncomputable def slide (a b exterior : D) :
    GComplex.Hom (E.kernel ((b ⊗ a) ⊗ exterior)).complex
      (E.kernel ((a ⊗ b) ⊗ exterior)).complex :=
  (E.operation (markedSlide a b exterior).hom).chainMap

/-- The realized slide retains the finite bar-length filtration. -/
theorem slide_preserves_length (a b exterior : D) (n : ℕ)
    {x : CoherentBar.Chains (E.layer ((b ⊗ a) ⊗ exterior))}
    (hx : x ∈ CoherentBar.length (E.layer ((b ⊗ a) ⊗ exterior)) n) :
    (E.slide a b exterior).f x ∈ CoherentBar.length (E.layer ((a ⊗ b) ⊗ exterior)) n :=
  (E.operation (markedSlide a b exterior).hom).preserves_length n hx

/-- The inverse crossing is realized by a coherent chain map as well. -/
noncomputable def slideInv (a b exterior : D) :
    GComplex.Hom (E.kernel ((a ⊗ b) ⊗ exterior)).complex
      (E.kernel ((b ⊗ a) ⊗ exterior)).complex :=
  (E.operation (markedSlide a b exterior).inv).chainMap

/-- Invertibility on cohomology follows from the specified crossing inverse and pasting. -/
theorem slide_inv_H (a b exterior : D) :
    (E.slideInv a b exterior).mapH ∘ₗ (E.slide a b exterior).mapH = LinearMap.id :=
  (E.map_comp (markedSlide a b exterior).hom (markedSlide a b exterior).inv).symm.trans
    ((congrArg (fun f => (E.operation f).chainMap.mapH)
      (markedSlide a b exterior).hom_inv_id).trans (E.map_id _))

/-- The other inverse identity, with the target configuration retained. -/
theorem slide_H_inv (a b exterior : D) :
    (E.slide a b exterior).mapH ∘ₗ (E.slideInv a b exterior).mapH = LinearMap.id :=
  (E.map_comp (markedSlide a b exterior).inv (markedSlide a b exterior).hom).symm.trans
    ((congrArg (fun f => (E.operation f).chainMap.mapH)
      (markedSlide a b exterior).inv_hom_id).trans (E.map_id _))

/-- The marked slide is a quasi-isomorphism of the enhanced complexes. -/
theorem slide_quasiIso (a b exterior : D) : (E.slide a b exterior).QuasiIso :=
  ⟨fun x y h => (LinearMap.congr_fun (E.slide_inv_H a b exterior) x).symm.trans
    ((congrArg (E.slideInv a b exterior).mapH h).trans
      (LinearMap.congr_fun (E.slide_inv_H a b exterior) y)),
    fun y => ⟨(E.slideInv a b exterior).mapH y,
      LinearMap.congr_fun (E.slide_H_inv a b exterior) y⟩⟩

/-- Front stacking is respected by the coherent-bar realization on cohomology.
`map_comp` expands the named paste into the composition of its actual enhanced maps. -/
theorem front_stack_H (a₂ a₁ b exterior : D) :
    (E.slide (a₂ ⊗ a₁) b exterior).mapH =
      (E.operation (frontPaste a₂ a₁ b ⊗ₘ 𝟙 exterior)).chainMap.mapH :=
  congrArg (fun f => (E.operation f).chainMap.mapH) (markedSlide_front_stack a₂ a₁ b exterior)

/-- Back stacking is a separate checked equality with both back variables retained. -/
theorem back_stack_H (a b₂ b₁ exterior : D) :
    (E.slide a (b₂ ⊗ b₁) exterior).mapH =
      (E.operation (backPaste a b₂ b₁ ⊗ₘ 𝟙 exterior)).chainMap.mapH :=
  congrArg (fun f => (E.operation f).chainMap.mapH) (markedSlide_back_stack a b₂ b₁ exterior)

/-- The marked cap/two-wire equation holds for the actual enhanced maps on cohomology.
The named cap is carried through the comparison, not replaced by another good comparison. -/
theorem cap_twoWire_H (P : MarkedCap D) (exterior : D) :
    (E.slide (𝟙_ D) P.twoWires exterior).mapH ∘ₗ
      (E.operation ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)).chainMap.mapH =
    (E.operation ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)).chainMap.mapH ∘ₗ
      (E.slide P.capBlock P.twoWires exterior).mapH :=
  (E.map_comp ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)
    (markedSlide (𝟙_ D) P.twoWires exterior).hom).symm.trans
      ((congrArg (fun f => (E.operation f).chainMap.mapH) (P.cap_slide exterior)).trans
        (E.map_comp (P.twoWireSlide exterior).hom
          ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)))

end CoherentPlanarRealization

/-! ## Two-cell repair for non-braided diagram syntax (spike S5, R05)

In the `gl₂` diagram model (`ExoticS4.Gl2.Tangle`), presented cap/two-wire slides and
front/back stacking composites are distinct cube complexes (for instance, `1` vertex in
`h = 0` versus `16` vertices in `h ∈ {-2, …, 2}` for `cap_slide`, and a Koszul `-1` sign
at `h = -2` between `frontPaste` and `backPaste`), so `D` is not a `BraidedCategory` with
1-morphism equalities. Instead, these relations hold via explicit 2-cells (placed
Reidemeister II equivalences, Koszul symmetries, and movie chain homotopies). The
structures below repair the acceptance interface to consume explicit 2-cells and chain
homotopies rather than supplied 1-categorical hexagons. -/

/-- Explicit slide 1-morphisms and 2-cell witnesses on a plain monoidal category, without
assuming a `BraidedCategory` structure or 1-morphism equalities. -/
structure TwoCellSlideData (D : Type u) [Category.{v} D] [MonoidalCategory D] where
  /-- Forward slide `back ⊗ front ⟶ front ⊗ back`. -/
  slideHom : ∀ (front back : D), back ⊗ front ⟶ front ⊗ back
  /-- Inverse slide `front ⊗ back ⟶ back ⊗ front`. -/
  slideInv : ∀ (front back : D), front ⊗ back ⟶ back ⊗ front
  /-- Explicit 2-cells (e.g. movie chain homotopies) between parallel diagram operations. -/
  TwoCell : ∀ {a b : D}, (a ⟶ b) → (a ⟶ b) → Type v
  /-- Forward-then-inverse round trip with retained exterior. -/
  hom_inv : ∀ (a b exterior : D),
    TwoCell ((slideHom a b ⊗ₘ 𝟙 exterior) ≫ (slideInv a b ⊗ₘ 𝟙 exterior))
      (𝟙 ((b ⊗ a) ⊗ exterior))
  /-- Inverse-then-forward round trip with retained exterior. -/
  inv_hom : ∀ (a b exterior : D),
    TwoCell ((slideInv a b ⊗ₘ 𝟙 exterior) ≫ (slideHom a b ⊗ₘ 𝟙 exterior))
      (𝟙 ((a ⊗ b) ⊗ exterior))
  /-- Front stacking 2-cell, replacing the braided hexagon equality. -/
  front_stack : ∀ (a₂ a₁ b exterior : D),
    TwoCell (slideHom (a₂ ⊗ a₁) b ⊗ₘ 𝟙 exterior)
      (((α_ b a₂ a₁).inv ≫ slideHom a₂ b ▷ a₁ ≫ (α_ a₂ b a₁).hom ≫
        a₂ ◁ slideHom a₁ b ≫ (α_ a₂ a₁ b).inv) ⊗ₘ 𝟙 exterior)
  /-- Back stacking 2-cell, replacing the braided hexagon equality. -/
  back_stack : ∀ (a b₂ b₁ exterior : D),
    TwoCell (slideHom a (b₂ ⊗ b₁) ⊗ₘ 𝟙 exterior)
      (((α_ b₂ b₁ a).hom ≫ b₂ ◁ slideHom a b₁ ≫ (α_ b₂ a b₁).inv ≫
        slideHom a b₂ ▷ b₁ ≫ (α_ a b₂ b₁).hom) ⊗ₘ 𝟙 exterior)

/-- Marked cap naturality witnessed by a 2-cell rather than a 1-morphism equality. -/
structure TwoCellCapSlide {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (S : TwoCellSlideData D) (P : MarkedCap D) where
  /-- Sliding then capping is connected by a 2-cell to capping then the unit slide. -/
  cap_slide : ∀ (exterior : D),
    S.TwoCell
      (((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior) ≫ (S.slideHom (𝟙_ D) P.twoWires ⊗ₘ 𝟙 exterior))
      ((S.slideHom P.capBlock P.twoWires ⊗ₘ 𝟙 exterior) ≫ ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior))

/-- Coherent-bar realization consuming explicit 2-cells as chain homotopies on the
totalized direct-sum bars, without requiring `D` to be braided. -/
structure TwoCellPlanarRealization (k : Type) [CommRing k]
    {D : Type u} [Category.{v} D] [MonoidalCategory D] (S : TwoCellSlideData D) extends
    CoherentPlanarRealization k D where
  /-- Explicit chain homotopy on the coherent bar for each supplied 2-cell. -/
  homotopy : ∀ {a b : D} {f g : a ⟶ b}, S.TwoCell f g →
    (kernel a).complex.V →ₗ[k] (kernel b).complex.V
  /-- Full chain-homotopy equation, retaining all higher bar components. -/
  homotopy_spec : ∀ {a b : D} {f g : a ⟶ b} (η : S.TwoCell f g) (x : (kernel a).complex.V),
    (operation f).chainMap.f x - (operation g).chainMap.f x =
      (kernel b).complex.d (homotopy η x) + homotopy η ((kernel a).complex.d x)

namespace TwoCellPlanarRealization

variable [MonoidalCategory D] {S : TwoCellSlideData D}
variable (E : TwoCellPlanarRealization k S)

/-- Every supplied 2-cell identifies the induced cohomology maps via
`CoherentBar.homotopic_data_induce_same_mapH`. -/
theorem twoCell_mapH {a b : D} {f g : a ⟶ b} (η : S.TwoCell f g) :
    (E.operation f).chainMap.mapH = (E.operation g).chainMap.mapH :=
  CoherentBar.homotopic_data_induce_same_mapH (E.operation f) (E.operation g)
    (E.homotopy η) (E.homotopy_spec η)

/-- Realized forward slide on coherent bars. -/
noncomputable def slide (a b exterior : D) :
    GComplex.Hom (E.kernel ((b ⊗ a) ⊗ exterior)).complex
      (E.kernel ((a ⊗ b) ⊗ exterior)).complex :=
  (E.operation (S.slideHom a b ⊗ₘ 𝟙 exterior)).chainMap

/-- Realized inverse slide on coherent bars. -/
noncomputable def slideInv (a b exterior : D) :
    GComplex.Hom (E.kernel ((a ⊗ b) ⊗ exterior)).complex
      (E.kernel ((b ⊗ a) ⊗ exterior)).complex :=
  (E.operation (S.slideInv a b ⊗ₘ 𝟙 exterior)).chainMap

/-- Length preservation holds without any braiding assumption on `D`. -/
theorem slide_preserves_length (a b exterior : D) (n : ℕ)
    {x : CoherentBar.Chains (E.layer ((b ⊗ a) ⊗ exterior))}
    (hx : x ∈ CoherentBar.length (E.layer ((b ⊗ a) ⊗ exterior)) n) :
    (E.slide a b exterior).f x ∈ CoherentBar.length (E.layer ((a ⊗ b) ⊗ exterior)) n :=
  (E.operation (S.slideHom a b ⊗ₘ 𝟙 exterior)).preserves_length n hx

/-- Forward-then-inverse cancels on cohomology via the 2-cell homotopy `S.hom_inv`. -/
theorem slide_inv_H (a b exterior : D) :
    (E.slideInv a b exterior).mapH ∘ₗ (E.slide a b exterior).mapH = LinearMap.id :=
  (E.map_comp (S.slideHom a b ⊗ₘ 𝟙 exterior) (S.slideInv a b ⊗ₘ 𝟙 exterior)).symm.trans
    ((E.twoCell_mapH (S.hom_inv a b exterior)).trans (E.map_id _))

/-- Inverse-then-forward cancels on cohomology via the 2-cell homotopy `S.inv_hom`. -/
theorem slide_H_inv (a b exterior : D) :
    (E.slide a b exterior).mapH ∘ₗ (E.slideInv a b exterior).mapH = LinearMap.id :=
  (E.map_comp (S.slideInv a b ⊗ₘ 𝟙 exterior) (S.slideHom a b ⊗ₘ 𝟙 exterior)).symm.trans
    ((E.twoCell_mapH (S.inv_hom a b exterior)).trans (E.map_id _))

/-- Quasi-isomorphism of the realized slide from 2-cell invertibility. -/
theorem slide_quasiIso (a b exterior : D) : (E.slide a b exterior).QuasiIso :=
  ⟨fun x y h => (LinearMap.congr_fun (E.slide_inv_H a b exterior) x).symm.trans
    ((congrArg (E.slideInv a b exterior).mapH h).trans
      (LinearMap.congr_fun (E.slide_inv_H a b exterior) y)),
    fun y => ⟨(E.slideInv a b exterior).mapH y,
      LinearMap.congr_fun (E.slide_H_inv a b exterior) y⟩⟩

/-- Front stacking transfers to cohomology from the 2-cell witness `S.front_stack`. -/
theorem front_stack_H (a₂ a₁ b exterior : D) :
    (E.slide (a₂ ⊗ a₁) b exterior).mapH =
      (E.operation (((α_ b a₂ a₁).inv ≫ S.slideHom a₂ b ▷ a₁ ≫ (α_ a₂ b a₁).hom ≫
        a₂ ◁ S.slideHom a₁ b ≫ (α_ a₂ a₁ b).inv) ⊗ₘ 𝟙 exterior)).chainMap.mapH :=
  E.twoCell_mapH (S.front_stack a₂ a₁ b exterior)

/-- Back stacking transfers to cohomology from the 2-cell witness `S.back_stack`. -/
theorem back_stack_H (a b₂ b₁ exterior : D) :
    (E.slide a (b₂ ⊗ b₁) exterior).mapH =
      (E.operation (((α_ b₂ b₁ a).hom ≫ b₂ ◁ S.slideHom a b₁ ≫ (α_ b₂ a b₁).inv ≫
        S.slideHom a b₂ ▷ b₁ ≫ (α_ a b₂ b₁).hom) ⊗ₘ 𝟙 exterior)).chainMap.mapH :=
  E.twoCell_mapH (S.back_stack a b₂ b₁ exterior)

/-- Marked cap/two-wire naturality on cohomology from a 2-cell witness `C.cap_slide`,
without assuming 1-morphism equality in `D`. -/
theorem cap_twoWire_H (P : MarkedCap D) (C : TwoCellCapSlide S P) (exterior : D) :
    (E.slide (𝟙_ D) P.twoWires exterior).mapH ∘ₗ
      (E.operation ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)).chainMap.mapH =
    (E.operation ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)).chainMap.mapH ∘ₗ
      (E.slide P.capBlock P.twoWires exterior).mapH :=
  (E.map_comp ((𝟙 P.twoWires ⊗ₘ P.cap) ⊗ₘ 𝟙 exterior)
    (S.slideHom (𝟙_ D) P.twoWires ⊗ₘ 𝟙 exterior)).symm.trans
      ((E.twoCell_mapH (C.cap_slide exterior)).trans
        (E.map_comp (S.slideHom P.capBlock P.twoWires ⊗ₘ 𝟙 exterior)
          ((P.cap ⊗ₘ 𝟙 P.twoWires) ⊗ₘ 𝟙 exterior)))

end TwoCellPlanarRealization

end ExoticS4.Strict.TorusBand
