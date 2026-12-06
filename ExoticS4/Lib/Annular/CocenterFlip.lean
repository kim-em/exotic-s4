module

public import ExoticS4.Lib.Annular.OuterMark
public import ExoticS4.Lib.Gl2.BrundanStroppel.MixedSaddles

/-!
# The signed cocenter relation on a parent and child

Work in the reduced matching algebra with all even feet retained. Both
orders of the restorative surgery are sums of sheet dots before changing
to the alternating orientation convention (X 4454–4458).
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

namespace ExoticS4.Matching

variable {m : ℕ}

/-- Address an arc by its even foot in the reduced arc algebra. -/
def evenFoot (a : Matching m) (i : Fin (2 * m)) : Evens m :=
  if h : Even i.val then ⟨i, h⟩ else ⟨a.σ i, (a.even_apply_iff i).2 h⟩

namespace ParentPair

variable {a : Matching m} (p : ParentPair a)

theorem evenFoot_ne : a.evenFoot p.outer ≠ a.evenFoot p.inner := by
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  unfold evenFoot
  split_ifs <;> grind

/-- The two even feet are preserved as an unordered pair by parent surgery. -/
theorem flip_evenFeet :
    (p.flip.evenFoot p.outer = a.evenFoot p.outer ∧
      p.flip.evenFoot (a.σ p.inner) = a.evenFoot p.inner) ∨
    (p.flip.evenFoot p.outer = a.evenFoot p.inner ∧
      p.flip.evenFoot (a.σ p.inner) = a.evenFoot p.outer) := by
  have he := p.flip.even_apply_iff p.outer
  rw [p.lefts.1] at he
  have hi := a.even_apply_iff p.inner
  have ho := a.even_apply_iff p.outer
  simp only [evenFoot, p.lefts.1, p.lefts.2]
  split_ifs <;> grind

/-- On the permutation coordinates of the physical ordered disk the two
matchings differ by the transposition of those very sheets (X 4455–4457). -/
theorem evenPerm_flip :
    a.evenPerm p.flip = swap (a.evenFoot p.outer) (a.evenFoot p.inner) := by
  ext x : 1
  apply Subtype.ext
  change p.partner (a.σ x.val) = _
  have he := p.flip.even_apply_iff p.outer
  rw [p.lefts.1] at he
  have hi := a.even_apply_iff p.inner
  have ho := a.even_apply_iff p.outer
  have hx := x.property
  have hxi := a.even_apply_iff x.val
  have := p.left_lt
  have := p.inner_lt
  have := p.right_lt
  simp only [partner, Equiv.swap_apply_def, evenFoot]
  have hinj := a.σ.injective
  have sub (z : Fin (2 * m)) (hz : Even z.val) (h : x.val = z) : x = ⟨z, hz⟩ := Subtype.ext h
  split_ifs <;> grind [a.invol]

end ParentPair
end ExoticS4.Matching

namespace ExoticS4.Gl2.Arc₀

variable {O R k : Type} [Fintype O] [DecidableEq O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- The product of the undotted flip with its reverse on any number of feet,
in the actual reduced arc Hom. These are the shaded dots at the even feet
of the two arcs (X 4454–4457). -/
theorem opposite_saddles {a b : Arc P k O} {p q : O} (hpq : p ≠ q)
    (hab : b.perm⁻¹ * a.perm = swap p q) :
    dotted₀ hT a b ∅ ≫ dotted₀ hT b a ∅ = dot₀ a p + dot₀ a q := by
  have hba : a.perm⁻¹ * b.perm = swap p q := by simpa using congrArg Inv.inv hab
  have hc : (swap p q).SameCycle p q := ⟨1, by simp⟩
  have hh : homBasis hT a b (0, ∅) ≫ homBasis hT b a (0, ∅) =
      Arc.dotEnd a p + Arc.dotEnd a q := by
    apply Subtype.ext
    rw [Arc.comp_val, P.homBasis_apply, P.homBasis_apply, hab, hba]
    change _ = P.lam 1 * P.dot p + P.lam 1 * P.dot q
    simpa only [pow_zero, one_mul, Pigments.dotted, Finset.prod_empty, mul_one,
      swap_mul_self, mul_add] using P.lam_mul_lam_swap_mul_theta_of_sameCycle (swap p q) hpq hc
  change (reduce P k O).map _ ≫ (reduce P k O).map _ = _ + _
  rw [← Functor.map_comp, hh, Functor.map_add]
  rfl

end ExoticS4.Gl2.Arc₀
