import ExoticS4.Paper.Characters.MatchedPoint

/-!
# A rational external-trace family through the pin

X l.2157–2160 applies pin rigidity to a field point of the external algebra.
The knot and crossing-circle meridians are regular at the pin, hence also
at the generic point. Realizing that point supplies the matched family
required by the rigidity hypothesis.
-/

namespace ExoticS4.Characters.MatchedPoint

open SweepAlgebra SL2

variable {B : BarGroups} {A k L : Type} [CommRing A] [Field k] [CharZero k]
  [Field L] [IsAlgClosed L] [Algebra k L]

/-- Every regular rational external trace in a matched family through the pin
is constant (X l.2157–2160). The common exceptional set and the specialization
at the chosen parameter are precisely those in `MatchedPin.rigid`. -/
theorem external_family_constant (pin : MatchedPin k B)
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A] (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t)
    (bad : Finset L) (s₀ : L) (hs : s₀ ∉ bad)
    (hpoles : ∀ i e, ∀ a ∉ bad, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, ∃ a : L, χ (squareSymbol u R i e) = RatFunc.C a := by
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have generic (i) (e : ExternalWord B i) (h : tr (pin.ρ i e.eval) ^ 2 ≠ 4) :
      χ (squareSymbol u R i e) ≠ 4 := by
    intro he
    have ht := hpin i e
    rw [he, show (4 : RatFunc L) = RatFunc.C (4 : L) by rw [map_ofNat], RatFunc.eval_C] at ht
    apply h
    exact (algebraMap k L).injective (by simpa only [map_ofNat, RingHom.id_apply] using ht.symm)
  have knot (i : Fin 2) :
      tr (pin.ρ i.castSucc (B.selfA i.castSucc * B.selfB i.castSucc)) ^ 2 ≠ 4 := by
    fin_cases i
    · change (pin.ρ 0 (B.selfA 0 * B.selfB 0)).val.trace ^ 2 ≠ 4
      rw [pin.tr_c]
      exact pin.generic.1
    · change (pin.ρ 1 (B.selfA 1 * B.selfB 1)).val.trace ^ 2 ≠ 4
      rw [pin.tr_C]
      exact pin.generic.2.2.1
  obtain ⟨ρ, t', hmatch, hρ⟩ := exists_polygonMatched_at_squarePoint u R P χ
    (fun i => generic _ _ (by
      simpa only [ExternalWord.eval, (P i).crossing_meridian, tr] using pin.regular_gluing i))
    (fun i => generic _ _ (by simpa only [ExternalWord.eval, (P i).meridian_word] using knot i)) hm
  exact pin.rigid L ρ (fun i e => χ (squareSymbol u R i e)) t' bad s₀ hs
    (fun i e => (hρ i e).symm) hpoles hpin hmatch

end ExoticS4.Characters.MatchedPoint
