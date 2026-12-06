import ExoticS4.Paper.Characters.ActiveLinkFamily
import ExoticS4.Paper.Characters.CompanionCharacter
import ExoticS4.Paper.Characters.CompanionPinActivity

/-!
# The two fixed knot-piece characters at a pin

For a single satellite knot, a pin at which the link and companion pairs have
commutator trace different from two detects both active generic restrictions.
The filled-link theorem then fixes every link trace square, including the
shared meridian square that determines the companion character (X 1276–1292).
-/

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite LinkGroup

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]
variable {G : Type*} [Group G]

/-- The rational squared character of a representation is regular at a given
parameter and specializes there to the squared character of a marked representation. -/
structure SquaredCharacterAtPin (ρ : G →* SL₂ E) (pin : G →* SL₂ L)
    (s : L) (q : G → RatFunc L) : Prop where
  generic (w : G) : algebraMap (RatFunc L) E (q w) = tr (ρ w) ^ 2
  regular (w : G) : (q w).denom.eval s ≠ 0
  specialize (w : G) : (q w).eval (RingHom.id L) s = tr (pin w) ^ 2

namespace SquaredCharacterAtPin

variable {ρ : G →* SL₂ E} {pin : G →* SL₂ L} {s : L} {q : G → RatFunc L}

/-- A pinned squared character supplies the four entries in the signed commutator test. -/
theorem freePair (H : SquaredCharacterAtPin ρ pin s q) (a b : G) :
    FreePairTraceSquaresAtPin (ρ a) (ρ b) (pin a) (pin b) s
      (fun i ↦ q (![a, b, a * b, a * b⁻¹] i)) := by
  intro i
  refine ⟨?_, H.regular _, ?_⟩
  · rw [H.generic]
    fin_cases i <;> simp [freePairTraceSquares]
  · rw [H.specialize]
    fin_cases i <;> simp [freePairTraceSquares]

/-- A nonzero squared trace at the pin rules out zero trace at the generic point. -/
theorem trace_ne_zero (H : SquaredCharacterAtPin ρ pin s q) {w : G}
    (hw : tr (pin w) ^ 2 ≠ 0) : tr (ρ w) ≠ 0 := by
  intro hz
  have hq : q w = 0 := (algebraMap (RatFunc L) E).injective <| by
    rw [H.generic, hz, map_zero, zero_pow (by decide : 2 ≠ 0)]
  apply hw
  rw [← H.specialize, hq, RatFunc.eval_zero]

/-- A constant rational squared trace is its pin value. -/
theorem eq_pin_of_constant (H : SquaredCharacterAtPin ρ pin s q) {w : G}
    (hw : ∃ c : L, q w = RatFunc.C c) : q w = RatFunc.C (tr (pin w) ^ 2) := by
  obtain ⟨c, hc⟩ := hw
  simpa only [hc, RatFunc.eval_C, RingHom.id_apply] using
    congrArg (RatFunc.C : L →+* RatFunc L) (H.specialize w)

end SquaredCharacterAtPin

/-- On one concrete satellite knot, both rational squared piece characters
equal their marked values under the genericity tests at the pin. -/
theorem satellite_knot_piece_characters_eq_pin [IsAlgClosed L] [CharZero L]
    [IsAlgClosed E] [CharZero E] {p : ℕ} (hodd : Odd p) (hp : 5 ≤ 2 * p)
    (ρ : SatelliteKnotGroup p →* SL₂ E) (pin : SatelliteKnotGroup p →* SL₂ L)
    (s : L) (qL : LinkGroup → RatFunc L) (qC : TorusKnotGroup p → RatFunc L)
    (HL : SquaredCharacterAtPin (ρ.comp (satelliteLinkHom p))
      (pin.comp (satelliteLinkHom p)) s qL)
    (HC : SquaredCharacterAtPin (ρ.comp (satelliteCompanionHom p))
      (pin.comp (satelliteCompanionHom p)) s qC)
    (hu : tr (pin (satelliteLinkHom p u)) ^ 2 ≠ 0)
    (hlink : tr (pin (satelliteLinkHom p (u * v * u⁻¹ * v⁻¹))) ≠ 2)
    (hcomp : tr (pin (satelliteCompanionHom p (companionAxis p * companionB p *
      (companionAxis p)⁻¹ * (companionB p)⁻¹))) ≠ 2) :
    (∀ w, qL w = RatFunc.C (tr (pin (satelliteLinkHom p w)) ^ 2)) ∧
    (∀ w, qC w = RatFunc.C (tr (pin (satelliteCompanionHom p w)) ^ 2)) := by
  have h2 : (2 : L) ≠ 0 := by norm_num
  have hL := (HL.freePair u v).trace_commutator_ne_two h2
    (by simpa only [MonoidHom.comp_apply, map_mul, map_inv] using hlink)
  have hB := (companion_active_of_pin (ρ.comp (satelliteCompanionHom p))
    (HC.freePair (companionAxis p) (companionB p)) h2
    (by simpa only [MonoidHom.comp_apply, map_mul, map_inv] using hcomp)).2
  have hBM : ((ρ (satelliteCompanionHom p (companionB p)) ^ 2 : SL₂ E) :
      Matrix (Fin 2) (Fin 2) E) = -1 := congrArg Subtype.val hB
  have hLC := active_satellite_link_family_constant p hp ρ hBM qL HL.generic
    (HL.trace_ne_zero hu) hL
  have hμ : tr (ρ (satelliteGluingMeridian p)) ^ 2 ∈
      ((algebraMap (RatFunc L) E).comp RatFunc.C).range := by
    obtain ⟨c, hc⟩ := hLC lJ
    refine ⟨c, ?_⟩
    change algebraMap (RatFunc L) E (RatFunc.C c) = _
    rw [← hc]
    exact HL.generic lJ
  rw [satelliteGluingMeridian_eq_companion] at hμ
  exact ⟨fun w ↦ HL.eq_pin_of_constant (hLC w), fun w ↦ HC.eq_pin_of_constant
    (active_companion_square_trace_constant hodd (ρ.comp (satelliteCompanionHom p)) hBM hμ w
      (HC.generic w))⟩

/-- The two one-knot pin conclusions give the fixed-piece condition for all
non-free pieces of the two knot bars, in the indexing of the external family. -/
theorem satellite_fixed_pieces_of_knot_pins {L : Type} [Field L]
    (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    (pin₁ : SatelliteKnotGroup p₁ →* SL₂ L) (pin₂ : SatelliteKnotGroup p₂ →* SL₂ L) :
    let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
    ∀ r : ∀ i, ExternalWord B i → RatFunc L,
      ((∀ w, r 0 (.piece 1 w) = RatFunc.C (tr (pin₁ (satelliteLinkHom p₁ w)) ^ 2)) ∧
       (∀ w, r 0 (.piece 2 w) = RatFunc.C (tr (pin₁ (satelliteCompanionHom p₁ w)) ^ 2))) →
      ((∀ w, r 1 (.piece 1 w) = RatFunc.C (tr (pin₂ (satelliteLinkHom p₂ w)) ^ 2)) ∧
       (∀ w, r 1 (.piece 2 w) = RatFunc.C (tr (pin₂ (satelliteCompanionHom p₂ w)) ^ 2))) →
      ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
        ∃ c : L, r i.castSucc (.piece j w) = RatFunc.C c := by
  intro B r h₁ h₂ i j
  fin_cases i <;> fin_cases j <;> intro w hj
  · exact (hj rfl).elim
  · exact ⟨_, h₁.1 w⟩
  · exact ⟨_, h₁.2 w⟩
  · exact (hj rfl).elim
  · exact ⟨_, h₂.1 w⟩
  · exact ⟨_, h₂.2 w⟩

end ExoticS4.Characters
