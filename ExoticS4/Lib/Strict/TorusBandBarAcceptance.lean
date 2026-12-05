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

end ExoticS4.Strict.TorusBand
