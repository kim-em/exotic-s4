module

public import ExoticS4.Lib.Annular.MovingPolarExterior
public import Mathlib.Topology.CompactOpen

/-!
# Geometric shell attachments in a moving polar chart

F 388–393 compares the fibres by adjoining a shell. In a one-centre incidence
chart, take the quotient of the total Whitney space by changes of source and
of tangent representatives within a fibre. Local compactness of the base lets
this quotient commute with the product trivialization.
-/

@[expose] public noncomputable section

open Set Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.MovingPolarExterior

/-- Taking a fibrewise quotient commutes with a locally compact parameter. -/
def quotientProduct {B F : Type*} [TopologicalSpace B] [LocallyCompactSpace B]
    [TopologicalSpace F] (rel : F → F → Prop) :
    Quot (fun p q : B × F ↦ p.1 = q.1 ∧ rel p.2 q.2) ≃ₜ B × Quot rel := by
  let R (p q : B × F) := p.1 = q.1 ∧ rel p.2 q.2
  let write (b : B) (v : Quot rel) : Quot R := Quot.lift (fun f ↦ Quot.mk R (b, f))
    (fun _ _ h ↦ Quot.sound ⟨rfl, h⟩) v
  let read : Quot R → B × Quot rel := Quot.lift (fun p ↦ (p.1, Quot.mk rel p.2))
    (fun _ _ h ↦ Prod.ext h.1 (Quot.sound h.2))
  exact { toFun := read
          invFun := fun z ↦ write z.1 z.2
          left_inv := fun z ↦ Quot.inductionOn z (fun _ ↦ rfl)
          right_inv := fun ⟨b, v⟩ ↦ Quot.inductionOn v (fun _ ↦ rfl)
          continuous_toFun := continuous_quot_lift _
            (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd))
          continuous_invFun := isQuotientMap_quot_mk.continuous_lift_prod_right
            (g := fun z : B × Quot rel ↦ write z.1 z.2) continuous_quot_mk }

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local notation "Y" => ℝ × S
local notation "JY" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

universe u
variable {B M : Type u} [TopologicalSpace B] (center : B → E) (frame : B → E ≃L[ℝ] E)
  {H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] {ι : Type*}
  (source : SourceCollars I M ι) (target : TargetCollars JY Y ι) (region bank : Set Y)

local notation "Ext" => Exterior center frame source target region bank
local notation "Fiber" => FramedExterior source target region bank

/-- F 319–324 and 392–393. Changes of source and normal representatives are
taken within one moving fibre, using its intrinsic three-dimensional normal quotient. -/
def Geometric := Quot (fun z w : Ext ↦ z.val.1 = w.val.1 ∧
  SameGeometricExterior z.property.choose w.property.choose)

local notation "Geo" => Geometric center frame source target region bank

instance : TopologicalSpace Geo := inferInstanceAs (TopologicalSpace (Quot _))

variable {center frame}

/-- F 392–393. The Whitney quotient of the moving family is locally a product
(and a global product throughout this chart) over a locally compact parameter base. -/
def geometricProduct [LocallyCompactSpace B] (h : ContinuousFrame center frame) :
    Geo ≃ₜ B × GeometricFramedExterior source target region bank :=
  (Homeomorph.Quot.congr (exteriorProduct source target region bank h)
    (rY := fun z w : B × Fiber ↦ z.1 = w.1 ∧ SameGeometricExterior z.2 w.2)
    (fun _ _ ↦ Iff.rfl)).trans (quotientProduct SameGeometricExterior)

/-- F 392–393. Forget a geometric incidence tangle, retaining its moving input. -/
def geometricProjection : C(Geo, B) where
  toFun := Quot.lift (fun z : Ext ↦ z.val.1) (fun _ _ h ↦ h.1)
  continuous_toFun := continuous_quot_lift _ (continuous_fst.comp continuous_subtypeVal)

variable [LocallyCompactSpace B] (h : ContinuousFrame center frame)

include h in
/-- F 392–398. The one-centre projection retains the homotopy lifting
property after quotienting parametrizations and framing representatives. -/
theorem serreFibration_geometricProjection :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (geometricProjection source target region bank (center := center) (frame := frame))) := by
  have eqn : (geometricProjection source target region bank : Geo → B) =
      Prod.fst ∘ (geometricProduct source target region bank h) :=
    funext fun z ↦ Quot.inductionOn z (fun _ ↦ rfl)
  apply IsHurewiczFibration.mem_serreFibrations.{0, u}
  change IsHurewiczFibration.{0} (geometricProjection source target region bank : Geo → B)
  exact eqn ▸ (isHurewiczFibration_fst _).comp_homeomorph
    (geometricProduct source target region bank h)

open BlownUpShell

variable (u : ι → S) (v : ∀ i : ι, Fin 2 → TangentSpace (𝓡 2) (u i))
  {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b)

local notation "Param" => fun t : ℝ ↦ Exterior center frame source (polarMarkings u v t)
  (Set.ofPred (fun z : Y ↦ t ≤ Prod.fst z)) (Set.ofPred (fun z : Y ↦ Prod.fst z = t))

/-- F 388–393. The parametrized attachment is continuous in both directions
over arbitrary moving framed input parameters. -/
def attachParametrized : Param a ≃ₜ Param d :=
  (exteriorProduct source (polarMarkings u v a) _ _ h).trans
    (((Homeomorph.refl B).prodCongr (parametrizedPolarComparison u v hd hac hcb source)).trans
      (exteriorProduct source (polarMarkings u v d) _ _ h).symm)

local notation "G" => fun t : ℝ ↦ Geometric center frame source (polarMarkings u v t)
  (Set.ofPred (fun z : Y ↦ t ≤ Prod.fst z)) (Set.ofPred (fun z : Y ↦ Prod.fst z = t))

/-- F 388–393. Apply the fixed-fibre shell translation in the moving
input frame. Setting the target radius to zero attaches through to the
whole exceptional sphere. The homeomorphism acts on the quotient topology
of the total incidence exterior. -/
def attachShell : G a ≃ₜ G d :=
  (geometricProduct source (polarMarkings u v a) _ _ h).trans
    (((Homeomorph.refl B).prodCongr (polarExteriorComparison u v hd hac hcb source)).trans
      (geometricProduct source (polarMarkings u v d) _ _ h).symm)

/-- F 392–393. In every moving fibre the global attachment is exactly the
polar-cylinder comparison, with its original parameter. -/
theorem attachShell_reading (z : G a) :
    geometricProduct source (polarMarkings u v d) _ _ h (attachShell source h u v hd hac hcb z) =
      (Homeomorph.prodCongr (Homeomorph.refl B) (polarExteriorComparison u v hd hac hcb source))
        (geometricProduct source (polarMarkings u v a) _ _ h z) :=
  (geometricProduct source (polarMarkings u v d) _ _ h).apply_symm_apply _

end ExoticS4.Annular.MovingPolarExterior
