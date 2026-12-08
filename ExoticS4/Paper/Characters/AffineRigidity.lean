module

public import ExoticS4.Paper.MatchedPin

/-!
# Rigidity on the affine line

Proposition 3.2(2) (X l.1161–1163) is stated for families on any nonempty open subset of
`P¹`. The exclusion of poles in the proof of Theorem 5.A uses less. In the individual test
there is one centre, the reduced denominator is `Tᵈ`, and the reduced family is polynomial in
`1/T`: "In the individual test there is only a single root and the domain is an affine line"
(X l.2206–2207). One colour has one centre, so the chain to Theorem 1.2 ("Work in one color in
characteristic zero", X l.8156) uses rigidity only for families on the whole affine line.

`MatchedPinData.AffineRigid` is that case, the instance `bad = ∅` of `MatchedPinData.Rigid`.
The two notions differ: on the product bars `S¹ × Σ₁,₁ × I` in all three positions the first
fails (`ExoticS4.Spikes.ProductBar.not_rigid`) while the second holds by a descent on the
Fricke cubics (blueprint/spikes/X-product-bar.md).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [Field k] [CharZero k] {B : BarGroups}

/-- The conclusion of Proposition 3.2(2) as a property of three bar representations. The
statement of `MatchedPinData.Rigid` refers to the pin only through its representations. -/
def ExternalRigid (B : BarGroups) (ρ : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) k) :
    Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (bad : Finset L) (s₀ : L), s₀ ∉ bad →
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a ∉ bad, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a

theorem MatchedPinData.rigid_iff (pin : MatchedPinData k B) :
    pin.Rigid ↔ ExternalRigid B pin.ρ :=
  Iff.rfl

/-- **Proposition 3.2(2) on the affine line** (X l.1161–1163 with the domain of
X l.2206–2207): a family of external squared traces which is regular on the whole affine line
over an algebraically closed extension `L`, comes at its generic point from `SL₂`
representations of the three bars with matching polygon squared traces, and passes through
the pin, is constant. -/
def MatchedPinData.AffineRigid (pin : MatchedPinData k B) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (s₀ : L),
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((pin.ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a

/-- Rigidity on the affine line as a property of three bar representations. The statement
of `MatchedPinData.AffineRigid` refers to the pin only through its representations. -/
def ExternalAffineRigid (B : BarGroups)
    (ρ : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) k) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (s₀ : L),
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a

theorem MatchedPinData.affineRigid_iff (pin : MatchedPinData k B) :
    pin.AffineRigid ↔ ExternalAffineRigid B pin.ρ :=
  Iff.rfl

/-- Rigidity on open subsets of the line contains the case of the whole affine line. -/
theorem MatchedPinData.Rigid.affineRigid {pin : MatchedPinData k B} (h : pin.Rigid) :
    pin.AffineRigid :=
  fun L _ _ _ ρ' r t' s₀ hr hreg hpin hm =>
    h L ρ' r t' ∅ s₀ (Finset.notMem_empty s₀) hr (fun i w a _ => hreg i w a) hpin hm

/-- The pin of the paper is rigid on the affine line. -/
theorem MatchedPin.affineRigid (pin : MatchedPin k B) : pin.toMatchedPinData.AffineRigid :=
  pin.rigid.affineRigid

end ExoticS4
