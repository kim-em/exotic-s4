import ExoticS4.Paper.Manifold.ProductBarThetaRoundingWord

/-! # Boundary incidence of the rounded theta curves (X l.1619–1629)

A winding sending the two self generators to 1 and 4 distinguishes all
signed triples with zero total. This determines the incidence and relative
orientation of the three legs from the pants boundary relation, even when
its three access paths are chosen independently.
-/

open scoped unitInterval
namespace ExoticS4.KnotBar.ProductBar.ThetaBand

open private reading reading_upper reading_lower from ExoticS4.Paper.Manifold.ProductBarThetaCuffWord

private def weights : Fin 3 → ℤ := ![1, 4, -3]

private theorem signed_triples : ∀ (e : Fin 3 → Fin 3) (rev : Fin 3 → Bool),
    (∑ i, if rev i then -(weights (e i)) else weights (e i)) = 0 →
    Function.Bijective e ∧ ∃ flip : Bool, ∀ i, rev i = xor flip (decide (e i ≠ 0)) := by
  decide

/-- For the actual rounded boundary classes, a based pants relation with
arbitrary conjugating tails forces each cuff to occur once. In the order
A, B, outer, the last two legs reverse the first leg's orientation, up to
reversing the orientation of the whole pants (X l.1621–1629). -/
theorem roundedCuffs_pants_incidence {d : C(Circle, RoundedBoundary)} (H : outerCuff.Homotopy d) :
    ∃ a : Path (selfCuff true 1) (d 1),
      let c := ![pathClass (basedSelf true), pathClass (basedSelf false),
        PathGroup.conjPath a (pathClass (Circle.expLoop.map d.continuous))]
      ∀ (e : Fin 3 → Fin 3) (rev : Fin 3 → Bool)
        (legs : Fin 3 → PathGroup RoundedBoundary (selfCuff true 1)),
        (∀ i, IsConj (legs i) (if rev i then (c (e i))⁻¹ else c (e i))) →
        legs 0 * legs 1 * legs 2 = 1 →
        Function.Bijective e ∧ ∃ flip : Bool, ∀ i, rev i = xor flip (decide (e i ≠ 0)) := by
  obtain ⟨a, ha⟩ := homotopic_outerCuff_class H
  refine ⟨a, ?_⟩
  intro c e rev legs hleg hprod
  let w := (FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 4))).comp reading
  have hc (i : Fin 3) : (w (c i)).toAdd = weights i := by
    fin_cases i <;> simp [c, w, weights, ha, reading_upper, reading_lower]
  have hval (i : Fin 3) : (w (legs i)).toAdd = if rev i then -weights (e i) else weights (e i) := by
    simpa only [apply_ite, map_inv, toAdd_inv, hc] using
      congrArg Multiplicative.toAdd (isConj_iff_eq.mp (w.map_isConj (hleg i)))
  apply signed_triples
  simpa only [Fin.sum_univ_three, ← hval, map_mul, map_one, toAdd_mul,
    toAdd_one] using congrArg (fun g => (w g).toAdd) hprod

end ExoticS4.KnotBar.ProductBar.ThetaBand
