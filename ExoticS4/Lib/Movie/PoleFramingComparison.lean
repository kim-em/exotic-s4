/-
Fixed and carried frames in the same pole chart (F l.590–598, 1756–1762).
-/
module

public import ExoticS4.Lib.Movie.PoleMeridian
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# The product reading of a frame-only turn

MWW Definition 4.10 projects the fixed spherical carrier through the complement
of the moving pole. When the chart motion fixes the link pointwise, this trace
and the one obtained by carrying the link have the same parametrized product
carrier. Their ordered normal equations can differ. F l.1756–1762 uses the
signed unframed movie and the common boundary-framing shift for this product.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Metric Set
open scoped Manifold

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace PolePlacement

variable {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S) (p : Sphere)

private theorem motion_symm_lift (z : S × E3) :
    A.motion.symm (z.1, A.lift p z) = (z.1, (stereographic' 3 p).symm z.2) :=
  let u := (stereographic' 3 p).symm z.2
  have h : (z.1, A.lift p z) = A.motion (z.1, u) :=
    Prod.ext (A.fst_motion (z.1, u)).symm rfl
  (congrArg A.motion.symm h).trans (A.motion.symm_apply_apply _)

/-- Projection in the carried chart recovers the reference position. -/
theorem project_motion (x : S × Sphere) :
    A.project p (A.motion x) = stereographic' 3 p x.2 := by
  simp only [project, A.motion.symm_apply_apply]

/-- The fixed spherical point has the same reference coordinates as the
carried point whenever the motion fixes it (F l.1759–1762). -/
theorem project_fixed (x : S × Sphere) (h : (A.motion x).2 = x.2) :
    A.project p x = stereographic' 3 p x.2 := by
  simpa only [show A.motion x = x from Prod.ext (A.fst_motion x) h] using A.project_motion p x

/-- When the chart fixes the link, the actual MWW trace in the punctured
chart is the product, with the original link parametrization. -/
theorem fixedTrace_eq_product {L : FramedLink} (p₀ : LinkPole L)
    (fixed : ∀ (t : S) (x : p₀.support),
      (A.motion (t, spherePoint p₀ x)).2 = spherePoint p₀ x) :
    (fun z : S × p₀.support => (z.1, A.project p₀.point (z.1, spherePoint p₀ z.2))) =
      (fun z => (z.1, z.2.val)) :=
  funext fun z => Prod.ext rfl
    ((A.project_fixed p₀.point _ (fixed z.1 z.2)).trans
      ((stereographic' 3 p₀.point).right_inv (by simp)))

/-- The carried equation is the reference equation pushed forward by the
sphere motion and then read in the moving chart (F l.596–598). -/
def carriedEquation (L : FramedLink) (z : S × E3) : E2 :=
  L.f (A.motion.symm (z.1, A.lift p z)).2

/-- Pullback exactly cancels the pushforward of the full normal equation,
including its off-sheet values. -/
theorem carriedEquation_eq (L : FramedLink) (z : S × E3) :
    A.carriedEquation p L z = L.f ((stereographic' 3 p).symm z.2) := by
  exact congrArg (fun x : S × Sphere => L.f x.2) (A.motion_symm_lift p z)

/-- The actual carrier and defining equation pushed forward through the
sphere motion, and then read in the carried sphere chart (F l.596–598). -/
def carriedLinkTrace {L : FramedLink} (p₀ : LinkPole L) : SurfaceData (S × E3) where
  carrier := {z | ((A.motion.symm (z.1, A.lift p₀.point z)).2 : E4) ∈ linkSupport L}
  f := A.carriedEquation p₀.point L

/-- The complete carried trace is a product in its own coordinates. -/
theorem carriedLinkTrace_eq_product {L : FramedLink} (p₀ : LinkPole L) :
    A.carriedLinkTrace p₀ = ⟨univ ×ˢ p₀.support, p₀.equation ∘ Prod.snd⟩ := by
  exact congrArg₂ SurfaceData.mk
    (Set.ext fun z => by
      simp [A.motion_symm_lift p₀.point z, LinkPole.support, LinkPole.lift])
    (funext (A.carriedEquation_eq p₀.point L))

/-- The two actual traces have the same carrier during a frame-only turn. -/
theorem fixedLinkTrace_carrier_eq_carried {L : FramedLink} (p₀ : LinkPole L)
    (h : ∀ (t : S) (x : Sphere), (x : E4) ∈ linkSupport L → A.motion (t, x) = (t, x)) :
    (A.fixedLinkTrace p₀).carrier = (A.carriedLinkTrace p₀).carrier :=
  (A.fixedLinkTrace_carrier_eq_product p₀ h).trans
    (congrArg SurfaceData.carrier (A.carriedLinkTrace_eq_product p₀)).symm

/-- Returning chart slices identify the full fixed and carried equations,
including both normal coordinates off the link (F l.1759–1762). -/
theorem fixedLinkTrace_frame_eq_carried {L : FramedLink} (p₀ : LinkPole L) (t : S)
    (h : ∀ x : Sphere, A.motion (t, x) = (t, x)) (y : E3) :
    (A.fixedLinkTrace p₀).f (t, y) = (A.carriedLinkTrace p₀).f (t, y) :=
  (A.fixedLinkTrace_frame_at_return p₀ t h y).trans
    (A.carriedEquation_eq p₀.point L (t, y)).symm

end PolePlacement

open CategoryTheory Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]
  {Event : {C : Type} → Diagram P k C → Diagram P k C → Type*}
  (eventMap : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex))

/-- The common signed reference for the frame-only turn is the product movie.
The endpoint writhe correction shifts the whole complex and preserves its
identity map, with positive sign (F l.1272–1282, 1759–1762). -/
theorem frameOnly_product_eval (D : Diagram P k Empty) (shift : ℤ) :
    (FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap) =
      𝟙 ((FoamCat.shiftCx shift).obj D.complex) := by
  rw [Gl2.Tangle.Movie.map_identity, CategoryTheory.Functor.map_id]

/-- Independently cut readings of the frame-only turn can be compared with
mmA's signed evaluator by using the common product reference and one common
shift. The comparison still requires the two signed recut identifications. -/
theorem frameOnly_readings_homotopic {D : Diagram P k Empty} (shift : ℤ)
    {K : Cx (FoamCat P k Empty)} (endpoint : K ≅ (FoamCat.shiftCx shift).obj D.complex)
    (fixed carried : K ⟶ K)
    (comparison : Gl2.Tangle.Movie.SignedEvaluatorComparison endpoint endpoint fixed carried
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      ((FoamCat.shiftCx shift).map ((Gl2.Tangle.Movie.identity D).map eventMap))
      Cx.Homotopic) :
    Cx.Homotopic fixed carried :=
  comparison.homotopic (Cx.Homotopic.refl _)

end ExoticS4.Movie
