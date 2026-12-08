module

public import ExoticS4.Lib.Algebra.ReciprocalPoint
public import ExoticS4.Paper.Characters.MatchedCoordinateRing
public import ExoticS4.Paper.Characters.PinPoint

/-!
# The scaled external family through the pin

For the universal external algebra of X l.2130–2138, §§3.2–3.3 of the
blueprint combine to rule out a minimizing low coefficient. The reduction
homomorphism may take values in a common algebraically closed overfield of
the residue field and the pin field. In the reciprocal parameter the family
has polynomial coordinates, so the exceptional set in pin rigidity is empty.
-/

@[expose] public section

namespace ExoticS4.Characters.MatchedCoordinateRing

open SL2 MatchedPoint PoleRescaling
open scoped PowerSeries

variable {B : BarGroups} {R O F k L : Type} [CommRing R] [CommRing O] [IsDomain O]
  [Field F] [Field k] [CharZero k] [Field L] [Algebra k L]

/-- The matched pin defines a point of the universal external algebra, after
extending the traces to the common field with the specified base coefficients. -/
theorem exists_pin_point (pin : MatchedPinData k B) (base : R →+* L) :
    ∃ π : ExternalAlgebra B R →+* L, (∀ a, π (algebraMap R _ a) = base a) ∧
      ∀ i e, π (squareSymbol (universal B R) R i e) = algebraMap k L (tr (pin.ρ i e.eval) ^ 2) := by
  let _ : Algebra R L := base.toAlgebra
  let f := algebraMap k L
  let ρ (i) := (Matrix.SpecialLinearGroup.map f).comp (pin.ρ i)
  have trρ (i g) : tr (ρ i g) ^ 2 = f (tr (pin.ρ i g) ^ 2) := by
    change (f.mapMatrix (pin.ρ i g).val).trace ^ 2 = f (_ ^ 2)
    rw [map_pow, tr, AddMonoidHom.map_trace]
    rfl
  let q := fun a : k => f (a ^ 2)
  have hm : PolygonMatched B (fun i g => tr (ρ i g) ^ 2)
      (fun j => q (![pin.x, pin.y, pin.X, pin.Y] j)) := by
    simp_rw [trρ]
    obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, ⟨g, h⟩, ⟨j, l⟩⟩ := pin.matched
    exact ⟨⟨congrArg q a, congrArg q b, congrArg q c⟩, ⟨congrArg q d, congrArg q e⟩,
      ⟨congrArg q g, congrArg q h⟩, ⟨congrArg q j, congrArg q l⟩⟩
  obtain ⟨π, hπ, _⟩ := existsUnique_specialization B R ρ hm
  refine ⟨π.toRingHom.comp (ExternalAlgebra B R).val.toRingHom, π.commutes, ?_⟩
  intro i e
  change π (tr (universal B R i e.eval) ^ 2) = _
  rw [← trρ, ← hπ, map_pow, tr, tr, AddMonoidHom.map_trace]
  rfl

/-- In the presence of a matched pin, the rescaling divisibilities on a generating
set of external symbols cannot be attained by a unit quotient below degree `d`.
All other external coordinates specialize through polynomial expressions in the generators.
Only rigidity on the affine line is used. -/
theorem no_unit_low_coefficient [IsAlgClosed L] (pin : MatchedPinData k B)
    (rigid : pin.AffineRigid)
    (P : ∀ i : Fin 2, KnotBarPresentation B i)
    {ι : Type} (w : ι → Σ i, ExternalWord B i)
    (hgen : Algebra.adjoin R
      (Set.range fun j => squareSymbol (universal B R) R (w j).1 (w j).2) = ⊤)
    (embed : O⟦X⟧ →+* F) (hinj : Function.Injective embed) (base : R →+* O)
    (res : O →+* L) (b : O) (hb : b ≠ 0) (hbr : res b = 0) (d : ℕ)
    (A : ι → O⟦X⟧)
    (low : ∀ j n, n < d → b ^ (d - n) ∣ (A j).coeff n)
    (φ : ExternalAlgebra B R →+* F)
    (hC : ∀ a, φ (algebraMap R _ a) = embed (PowerSeries.C (base a)))
    (hX : ∀ j, embed (A j) = embed (PowerSeries.X ^ d) *
      φ (squareSymbol (universal B R) R (w j).1 (w j).2))
    (htop : ∀ j, res ((A j).coeff d) = algebraMap k L (tr (pin.ρ (w j).1 (w j).2.eval) ^ 2))
    (j : ι) {n : ℕ} (hn : n < d) {c : O}
    (hc : (A j).coeff n = b ^ (d - n) * c) : ¬ IsUnit c := by
  intro hunit
  let t (j : ι) := squareSymbol (universal B R) R (w j).1 (w j).2
  obtain ⟨χ, hχC, hχ⟩ := exists_reciprocal_point_of_generators t hgen embed hinj
    base res b hb hbr d A low φ hC hX
  obtain ⟨π, hπC, hπ⟩ := exists_pin_point pin (res.comp base)
  let _ : Algebra R L := (res.comp base).toAlgebra
  let ev : ExternalAlgebra B R →ₐ[R] L :=
    { (Polynomial.evalRingHom 0).comp χ with
      commutes' := fun a => by
        change (χ (algebraMap R _ a)).eval 0 = res (base a)
        rw [hχC, Polynomial.eval_C] }
  let π' : ExternalAlgebra B R →ₐ[R] L := { π with commutes' := hπC }
  have heq : ev = π' := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro _ ⟨l, rfl⟩
    change (χ (t l)).eval 0 = π (squareSymbol _ _ _ _)
    rw [hχ, reciprocal_eval_zero, htop, hπ]
  let inc := algebraMap (Polynomial L) (RatFunc L)
  let χrat := inc.comp χ
  have poles (j) (w : ExternalWord B j) (a : L) :
      (χrat (squareSymbol (universal B R) R j w)).denom.eval a ≠ 0 := by
    change (algebraMap (Polynomial L) (RatFunc L) _).denom.eval a ≠ 0
    rw [RatFunc.denom_algebraMap, Polynomial.eval_one]
    exact one_ne_zero
  have atZero (j) (w : ExternalWord B j) :
      (χrat (squareSymbol (universal B R) R j w)).eval (RingHom.id L) 0 =
        algebraMap k L (tr (pin.ρ j w.eval) ^ 2) := by
    change (algebraMap (Polynomial L) (RatFunc L) _).eval (RingHom.id L) 0 = _
    rw [RatFunc.eval_algebraMap]
    change (χ (squareSymbol (universal B R) R j w)).eval 0 = _
    exact (DFunLike.congr_fun heq _).trans (hπ j w)
  obtain ⟨a, ha⟩ := external_family_constant_of_affineRigid pin rigid (universal B R) R P χrat
    (universal_matched B R) 0 poles atZero (w j).1 (w j).2
  have hpoly : χ (t j) = Polynomial.C a := RatFunc.algebraMap_injective L ha
  rw [hχ] at hpoly
  exact reciprocal_ne_C res b hb d _ _ hn hunit hc a hpoly

end ExoticS4.Characters.MatchedCoordinateRing
