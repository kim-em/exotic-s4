module

public import ExoticS4.Paper.Characters.AffineRigidity
public import ExoticS4.Paper.Characters.MatchingTracePoint

/-!
# A rational external-trace family through the pin

X l.2157–2160 applies pin rigidity to a field point of the external algebra.
The knot and crossing-circle meridians are regular at the pin, hence also
at the generic point. Realizing that point supplies the matched family
required by the rigidity hypothesis.
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedPoint

open SweepAlgebra SL2

variable {B : BarGroups} {A k L : Type} [CommRing A] [Field k] [CharZero k]
  [Field L] [IsAlgClosed L] [Algebra k L]

omit [IsAlgClosed L] in
/-- Realize the generic point of a squared-trace family whose specialization is the pin
(X 2130–2138). -/
theorem exists_family_at_pin (pin : MatchedPinData k B)
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A] (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (s₀ : L)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∃ (ρ : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
      (t' : Fin 4 → AlgebraicClosure (RatFunc L)),
      PolygonMatched B (fun i g ↦ tr (ρ i g) ^ 2) t' ∧
      ∀ i e, tr (ρ i e.eval) ^ 2 =
        algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (χ (squareSymbol u R i e)) := by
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
  exact exists_polygonMatched_at_squarePoint u R P χ
    (fun i => generic _ _ (by
      simpa only [ExternalWord.eval, (P i).crossing_meridian, tr] using pin.regular_gluing i))
    (fun i => generic _ _ (by simpa only [ExternalWord.eval, (P i).meridian_word] using knot i)) hm

/-- **The realization property** of X 2130–2138 at a pin: the generic point of a matched
family of external squared traces over a rational function field which specializes to the
pin comes from a polygon-matched triple of representations of the three bar groups.

For knot bars this is the gluing of constituent representations along regular semisimple
meridians (`MatchedPinData.realizable_of_presentation`). For bars with one vertex group
there is nothing to glue (`MatchedPinData.realizable_of_surjective`). The exclusion of
poles (X 2166–2219) uses the marked presentations of the knot bars only through this
property. -/
def _root_.ExoticS4.MatchedPinData.Realizable (pin : MatchedPinData k B) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (A : Type) [CommRing A]
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A]
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    (t : Fin 4 → A) (_ : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (s₀ : L)
    (_ : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)),
    ∃ (ρ : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
      (t' : Fin 4 → AlgebraicClosure (RatFunc L)),
      PolygonMatched B (fun i g ↦ tr (ρ i g) ^ 2) t' ∧
      ∀ i e, tr (ρ i e.eval) ^ 2 =
        algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (χ (squareSymbol u R i e))

/-- The marked presentations of the two knot bars give the realization property
(X 2130–2138). -/
theorem _root_.ExoticS4.MatchedPinData.realizable_of_presentation (pin : MatchedPinData k B)
    (P : ∀ i : Fin 2, KnotBarPresentation B i) : pin.Realizable :=
  fun _ _ _ _ _ u R _ _ χ _ hm s₀ hpin => exists_family_at_pin pin u R P χ hm s₀ hpin

/-- Bars with one vertex group have the realization property, with no hypothesis on the
pin (X 2130–2138; for bar `45` this is X 1150). -/
theorem _root_.ExoticS4.MatchedPinData.realizable_of_surjective (pin : MatchedPinData k B)
    (hsurj : ∀ i, Function.Surjective (B.incl i 0)) : pin.Realizable := by
  intro L _ _ A _ u R _ _ χ t hm s₀ _
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact exists_polygonMatched_at_squarePoint_of_surjective u R hsurj χ hm

/-- Every regular rational external trace in a matched family through the pin
is constant (X l.2157–2160). The common exceptional set and the specialization
at the chosen parameter are precisely those in `MatchedPinData.Rigid`, the `P¹` form of
Proposition 3.2(2). It is a hypothesis here: a `MatchedPin` carries only the affine form. -/
theorem external_family_constant (pin : MatchedPinData k B) (rigid : pin.Rigid)
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A] (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t)
    (bad : Finset L) (s₀ : L) (hs : s₀ ∉ bad)
    (hpoles : ∀ i e, ∀ a ∉ bad, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, ∃ a : L, χ (squareSymbol u R i e) = RatFunc.C a := by
  obtain ⟨ρ, t', hmatch, hρ⟩ := exists_family_at_pin pin u R P χ hm s₀ hpin
  exact rigid L ρ (fun i e => χ (squareSymbol u R i e)) t' bad s₀ hs
    (fun i e => (hρ i e).symm) hpoles hpin hmatch

/-- The same conclusion for a family regular on the whole affine line, from rigidity on the
affine line alone. This is the only case used by the exclusion of poles in one colour
(X l.2205–2207). -/
theorem external_family_constant_of_affineRigid (pin : MatchedPinData k B)
    (rigid : pin.AffineRigid) (hreal : pin.Realizable)
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A]
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (s₀ : L)
    (hpoles : ∀ i e, ∀ a, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, ∃ a : L, χ (squareSymbol u R i e) = RatFunc.C a := by
  obtain ⟨ρ, t', hmatch, hρ⟩ := hreal L A u R χ t hm s₀ hpin
  exact rigid L ρ (fun i e => χ (squareSymbol u R i e)) t' s₀
    (fun i e => (hρ i e).symm) hpoles hpin hmatch

/-- For a family realized by the common squared-trace algebra, the fixed-knot proof of I.22
gives the rigidity used at X 2157–2160. -/
theorem external_family_constant_at_squarePoint_of_fixed_knots
    {k₀ : Type*} [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Algebra k₀ L]
    (pin : MatchedPin k B) (P : ∀ i, KnotBarPresentation B i)
    (handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2]))
    (handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹)
    {q Q h H' : k₀} (hq : q ≠ 0) (hQ : Q ≠ 0)
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    (hdata : let f := algebraMap k₀ L
      let g := algebraMap k L
      g pin.c = f (Certificate.tr q) ∧ g pin.C = f (Certificate.tr Q) ∧
        g pin.h = f h ∧ g pin.H' = f H')
    (hgeneric : let f := algebraMap k₀ L
      let g := algebraMap k L
      AlgebraicIndependent k₀ ![g pin.x - f (Certificate.x₀ q h) -
        f q * (g pin.y - f (Certificate.y₀ q h)), g pin.X - f Q * g pin.Y])
    (hnz : pin.x ≠ 0 ∧ pin.y ≠ 0 ∧ pin.X ≠ 0 ∧ pin.Y ≠ 0 ∧ pin.c ≠ 0 ∧ pin.C ≠ 0)
    (u : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (R : Type) [CommRing R] [Algebra R A]
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g ↦ tr (u i g) ^ 2) t) (s : L)
    (hreg : ∀ i e, (χ (squareSymbol u R i e)).denom.eval s ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2))
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, χ (squareSymbol u R i.castSucc (.piece j w)) = RatFunc.C a) :
    ∀ i e, ∃ a : L, χ (squareSymbol u R i e) = RatFunc.C a := by
  obtain ⟨ρ, t', hmatch, hρ⟩ := exists_family_at_pin pin.toMatchedPinData u R P χ hm s hpin
  exact external_family_constant_of_fixed_knots pin.toMatchedPinData P handle_gen handle_ext hq hQ
    hdeg
    hdata hgeneric hnz ρ (fun i e ↦ χ (squareSymbol u R i e)) t' s
    (fun i e ↦ (hρ i e).symm) hreg hpin hmatch hfixed

end ExoticS4.Characters.MatchedPoint
