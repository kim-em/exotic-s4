import ExoticS4.Paper.Manifold.SatelliteDrilledTube
import ExoticS4.Spikes.KnotCapPlacement

/-!
# The based transport on the drilled bar's peripheral annulus

Use the meridional annulus inside the physical drilled exterior. Its two
pants generators determine the meridional continuation in any given placed
marking (X l.857–879, 3534–3540, 3599–3605).
-/

noncomputable section

namespace ExoticS4.Sewing.KnotCapCocone

open KnotBar KnotBar.Satellite.MarkedSatellite
open KnotBar.Satellite.MarkedSatellite.DrilledTube
open scoped unitInterval

/-- The common meridional basing point, at the middle of the drilled pants
(X l.861–866). -/
def drilledMidpoint : Circle × I :=
  (1, ⟨1 / 2, by constructor <;> norm_num⟩)

/-- The inclusion of the actual middle pants in the physical drilled exterior
(X l.857–867). -/
def drilledPants (p : ℕ) (hp : Odd p) : C(Pants, physicalExterior p hp) :=
  (physicalBar p hp).toContinuousMap.comp (fromMiddlePants p hp)

/-- Once the two oriented pants curves are identified in the placed group,
the meridian at every height reads their ordered product. The access path
may vary in longitude and angle (X l.864–879, 3534–3540, 3599–3605). -/
theorem drilledMeridian_read {B : BarGroups} (p : ℕ) (hp : Odd p)
    (mark : PathGroup (physicalExterior p hp) (physicalAnnulus p hp drilledMidpoint) →* B.H 0)
    (readA : mark (PathGroup.map (drilledPants p hp) _ innerMeridianOne) = B.selfA 0)
    (readB : mark (PathGroup.map (drilledPants p hp) _ innerMeridianZero) = B.selfB 0)
    {t : I} (access : Path drilledMidpoint (1, t)) :
    mark (PathGroup.conjPath (access.map (physicalAnnulus p hp).continuous)
      (PathGroup.map (physicalAnnulus p hp) _ (pathClass (circleFiberAt (1, t))))) =
      B.selfA 0 * B.selfB 0 :=
  (congrArg mark (meridian_transport p hp access)).trans
    ((map_mul mark _ _).trans (congrArg₂ (· * ·) readA readB))

/-- Close the transported balanced pair on the peripheral annulus of the
physical drilled bar, at any height, with the pin on the same marked group
(X l.1079–1090, 3552–3554, 3621–3627). -/
theorem drilledMeridian_trace {k : Type} [Field k] [CharZero k] {B : BarGroups}
    (pin : MatchedPin k B) (p : ℕ) (hp : Odd p)
    (mark : PathGroup (physicalExterior p hp) (physicalAnnulus p hp drilledMidpoint) →* B.H 0)
    (readA : mark (PathGroup.map (drilledPants p hp) _ innerMeridianOne) = B.selfA 0)
    (readB : mark (PathGroup.map (drilledPants p hp) _ innerMeridianZero) = B.selfB 0)
    {t : I} (access : Path drilledMidpoint (1, t)) :
    let loop := PathGroup.map (physicalAnnulus p hp) _ (pathClass (circleFiberAt (1, t)))
    (pairedTransport (pin.ρ 0
      (mark (PathGroup.conjPath (access.map (physicalAnnulus p hp).continuous) loop)))).trace =
      pin.c ^ 2 := by
  dsimp only
  rw [drilledMeridian_read p hp mark readA readB access]
  exact trace_bar03_meridian pin

end ExoticS4.Sewing.KnotCapCocone
