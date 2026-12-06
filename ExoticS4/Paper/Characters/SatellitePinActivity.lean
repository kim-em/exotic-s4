import ExoticS4.Paper.Characters.CompanionPinActivity
import ExoticS4.Paper.Manifold.SatelliteBarGroups

/-! # The pin activity criterion inside a concrete satellite knot bar -/

namespace ExoticS4.Characters

open Matrix SL2 KnotBar.Satellite

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

/-- In the satellite bar itself, the image of the companion Seifert fiber is
`-I` at the generic point whenever its marked generator pair passes the pin test. -/
theorem satellite_companionFiber_of_pin [IsAlgClosed E] {p : ℕ} (ρ : SatelliteKnotGroup p →* SL₂ E)
    {g₀ h₀ : SL₂ L} {s : L} {r : Fin 4 → RatFunc L}
    (H : FreePairTraceSquaresAtPin (ρ (satelliteCompanionHom p (companionAxis p)))
      (ρ (satelliteCompanionHom p (companionB p))) g₀ h₀ s r)
    (h2 : (2 : L) ≠ 0) (hpin : tr (g₀ * h₀ * g₀⁻¹ * h₀⁻¹) ≠ 2) :
    ρ (satelliteCompanionHom p (companionFiber p)) = -1 := by
  simpa only [companionFiber, map_pow, MonoidHom.comp_apply] using
    (companion_active_of_pin (ρ.comp (satelliteCompanionHom p)) H h2 hpin).2

end ExoticS4.Characters
