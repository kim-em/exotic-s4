module

public import ExoticS4.Lib.Lasagna.CapNormalMeridian
public import ExoticS4.Paper.Construction
import ExoticS4.Paper.Manifold.PathSquare

/-!
# The four normal meridians of the knot-bar sphere

Use the positive radius-two circles based at phase one over the identity point
of each cap torus. These supply exterior loops before the choice of common
basing paths and the free-basis comparison in Theorem 2.2 (X 816–856).
-/

@[expose] public section

namespace ExoticS4.TorusCap

variable {X : ClosedSmooth4} {ι : Type*} (cap : ι → TorusCap X)
  (disj : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι))
  (i : ι) {a b : (Circle × Circle) × Set.Ioi (1 : ℝ)}

/-- Follow the foot at phase one while moving the torus point and radius in one cap. -/
noncomputable def normalMeridianFootPath (γ : Path a b) :
    Path (normalCircleFamily cap disj i (a, 1)) (normalCircleFamily cap disj i (b, 1)) :=
  γ.map ((normalCircleFamily cap disj i).continuous.comp
    (continuous_id.prodMk continuous_const))

/-- Moving the foot within one cap transports its positive meridian to the new positive meridian. -/
theorem normalMeridian_transport (γ : Path a b) :
    ((normalMeridianFootPath cap disj i γ).trans
      (normalMeridian cap disj i b.1 b.2 b.2.property)).Homotopic
      ((normalMeridian cap disj i a.1 a.2 a.2.property).trans
        (normalMeridianFootPath cap disj i γ)) := by
  let H : C(unitInterval × unitInterval, exterior cap) :=
    ⟨fun p ↦ normalCircleFamily cap disj i (γ p.1, Circle.expLoop p.2),
      (normalCircleFamily cap disj i).continuous.comp
        ((γ.continuous.comp continuous_fst).prodMk (Circle.expLoop.continuous.comp continuous_snd))⟩
  apply KnotBar.homotopic_of_square H <;> intro t <;>
    simp [H, normalMeridianFootPath, normalMeridian]

end ExoticS4.TorusCap

namespace ExoticS4.KnotBarSphere

variable {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂)

/-- The foot of the exterior meridian on the `i`-th cap at radius two. -/
noncomputable def capMeridianFoot (i : Fin 4) : TorusCap.exterior K.cap :=
  TorusCap.normalCircleFamily K.cap K.cap_disjoint i (((1, 1), ⟨2, by norm_num⟩), 1)

/-- The four framed meridian loops in the common exterior of the radius-one caps. -/
noncomputable def capMeridianLoop (i : Fin 4) : Path (K.capMeridianFoot i) (K.capMeridianFoot i) :=
  TorusCap.normalMeridian K.cap K.cap_disjoint i (1, 1) 2 (by norm_num)

/-- Pointwise coordinates for the `normal_circle` field of `SphereGroupMarking`. -/
theorem capMeridianLoop_apply (i : Fin 4) (t : unitInterval) :
    (K.capMeridianLoop i t).val = (K.cap i).ι ((1, 1),
      WithLp.toLp 2 ![2 * (Circle.expLoop t : ℂ).re, 2 * (Circle.expLoop t : ℂ).im]) := rfl

end ExoticS4.KnotBarSphere
