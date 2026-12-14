/- The depth reflection of the placed Reidemeister I band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedPositiveCurl
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-! # The negative Reidemeister I band with stationary exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.NegativeCurl

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Reflect depth in the active band while preserving height and the
planar projection (F l.1272–1279). -/
def reflect (z : SlabSpace E3) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![z.2 0, z.2 1, -z.2 2])

/-- Depth reflection is an involution in the fixed pole coordinates
(F l.1272–1279). -/
@[simp] theorem reflect_reflect (z : SlabSpace E3) : reflect (reflect z) = z :=
  Prod.ext rfl (PiLp.ext fun i => by fin_cases i <;> simp [reflect])

/-- Reflect the graph of the original band, with the same oriented
parameter circle (F l.1272–1279). -/
def graph (b : ℝ) (z : ℝ × (ℝ × ℝ)) : SlabSpace E3 :=
  reflect (PositiveCurl.graph b z)

/-- Pull back the ordered normal equation by depth reflection. Reversing
the first normal coordinate compensates for the reversal of ambient
orientation (F l.1274–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨reflect ⁻¹' (PositiveCurl.core b).carrier,
    fun z => WithLp.toLp 2 ![-(PositiveCurl.normal b (reflect z)).1,
      (PositiveCurl.normal b (reflect z)).2]⟩

/-- The reflected band remains in the same half-plane as the positive
band, separated from the spectator and its cuts (F l.1272–1275). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 :=
  PositiveCurl.core_separated b (reflect z) hz

/-- The negative crossing has the same two projected tangent vectors
as the positive crossing, with their overpass and underpass exchanged
(F l.1272–1282). -/
theorem upper_crossing_sign :
    ExceptionalQuadruple.planarDet (deriv (PositiveCurl.leftPlane (1 / 128)) (-1 / 4))
      (deriv (PositiveCurl.leftPlane (1 / 128)) (1 / 4)) < 0 := by
  simpa only [ExceptionalQuadruple.planarDet, neg_sub, mul_comm] using
    neg_lt_zero.mpr PositiveCurl.upper_crossing_sign

end ExoticS4.Movie.SmoothSphericalCrossings.NegativeCurl
