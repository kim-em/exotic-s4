import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.KnotBarPantsBasis
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup

/-! # An orientation obstruction for the C7 model cuffs

At X 1493–1496 the edge words are specified up to conjugation and inversion.
The angular coordinates of the model surface must choose those inversions
compatibly with the pants relation. The first pants of the current model
has all three side labels false. Its three prescribed difference words
cannot simultaneously be images of the positive peripheral classes.
This is a constraint on the model coordinates, not a contradiction to X.
-/

namespace ExoticS4.KnotBar.Pants

open TauCeti.ThricePuncturedSphere

/-- Sum of the exponents of the nonreference face generators
(X 1493–1495), viewed multiplicatively. -/
def totalExponent (n : ℕ) : FreeGroup (BasisLabel n) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

/-- The reference crossing has exponent zero; every other crossing has
exponent one (X 1493–1495). -/
theorem totalExponent_vertexWord {n : ℕ} (v : Vertex n) :
    (totalExponent n (vertexWord v)).toAdd = if v = .inl 0 then 0 else 1 := by
  by_cases h : v = .inl 0 <;> simp [totalExponent, vertexWord, h]

/-- All three legs of the first model pants attach without angular reversal
(X 1490–1496). This holds after every refinement. -/
theorem firstPants_cuffSide (n : ℕ) (r : Fin 3) :
    cuffSide (n := n) (.inl 0) r = false := by
  fin_cases r <;> rfl

open scoped unitInterval in
/-- The actual three leg loops of the first model pants follow the positive
cuff direction at height `-1`, with no inversion (X 1490–1496). -/
theorem firstPants_leg_eq_cuff (n : ℕ) (r : Fin 3) (t : unitInterval) :
    ModelPants.pantsInclusion (indexedCuffSideEquiv n) (faceEquiv n (.inl 0))
        (ModelPants.pantsLegPoint r t) =
      ModelPants.cuffInclusion (indexedCuffSideEquiv n)
        (edgeEquiv n (pants (n := n) (.inl 0) r)) (Circle.expLoop t, -1) := by
  simpa [indexedCuffSideEquiv, cuffSideEquiv, Equiv.ofBijective, firstPants_cuffSide] using
    ModelPants.pantsLegPoint_eq_cuff (indexedCuffSideEquiv n)
      (faceEquiv n (.inl 0)) r t

/-- The three ordered edge differences of the first pants have total
exponents `0,-1,-1` (X 1493–1496). -/
theorem firstPants_cuff_totalExponent (n : ℕ) (r : Fin 3) :
    (totalExponent n (cuffWord (pants (n := n) (.inl 0) r))).toAdd =
      (![0, -1, -1] : Fin 3 → ℤ) r := by
  fin_cases r <;> simp [cuffWord, pants, edge, Seed.pants, Seed.edge,
    totalExponent_vertexWord]

/-- No choice of conjugating tails makes the three unmodified difference
words of the first model pants satisfy its peripheral relation
(X 1493–1496). -/
theorem firstPants_cuff_no_relation (n : ℕ)
    (legs : Fin 3 → FreeGroup (BasisLabel n))
    (h : ∀ r, IsConj (legs r) (cuffWord (pants (n := n) (.inl 0) r))) :
    legs 0 * legs 1 * legs 2 ≠ 1 := by
  have hv (r : Fin 3) : (totalExponent n (legs r)).toAdd =
      (![0, -1, -1] : Fin 3 → ℤ) r := by
    exact (congrArg Multiplicative.toAdd
      (isConj_iff_eq.mp ((totalExponent n).map_isConj (h r)))).trans
        (firstPants_cuff_totalExponent n r)
  intro he
  have he' := congrArg (fun x => (totalExponent n x).toAdd) he
  norm_num [map_mul, hv] at he'

/-- The first model pants cannot send its three positive peripheral
classes to the prescribed oriented difference words, even up to conjugacy
(X 1493–1496). No geometric realization or standard topology is assumed. -/
theorem firstPants_no_peripheral_images (n : ℕ)
    (φ : PathGroup TauCeti.ThricePuncturedSphere basePt →* FreeGroup (BasisLabel n)) :
    ¬ ∀ r : Fin 3, IsConj
      (φ (MulOpposite.op ((![periph0, periph1, periphInf]) r)))
      (cuffWord (pants (n := n) (.inl 0) r)) := by
  intro h
  apply firstPants_cuff_no_relation n
    (fun r => φ (MulOpposite.op ((![periph0, periph1, periphInf]) r))) h
  simpa [MulOpposite.op_mul, mul_assoc] using
    congrArg (fun x => φ (MulOpposite.op x)) periphInf_mul_periph1_mul_periph0

/-- A free-basis change cannot repair the first pants' incompatible signs.
In particular decision 11 cannot supply the missing orientation comparison
(X 1493–1496, 1513–1522). -/
theorem firstPants_no_peripheral_images_after_automorphism (n : ℕ)
    (A : FreeGroup (BasisLabel n) ≃* FreeGroup (BasisLabel n))
    (φ : PathGroup TauCeti.ThricePuncturedSphere basePt →* FreeGroup (BasisLabel n)) :
    ¬ ∀ r : Fin 3, IsConj
      (φ (MulOpposite.op ((![periph0, periph1, periphInf]) r)))
      (A (cuffWord (pants (n := n) (.inl 0) r))) := by
  intro h
  apply firstPants_no_peripheral_images n (A.symm.toMonoidHom.comp φ)
  exact fun r => by simpa using A.symm.toMonoidHom.map_isConj (h r)

/-- Reversing the third cuff removes this local group-theoretic
obstruction. Conjugating the second cuff by the face-19 word gives the
pants relation in path order (X 1493–1496). This asserts no placement. -/
theorem firstPants_relation_with_third_inverted (n : ℕ) :
    let w : Fin 3 → FreeGroup (BasisLabel n) :=
      fun r => cuffWord (pants (n := n) (.inl 0) r)
    let c : FreeGroup (BasisLabel n) := vertexWord (.inl 19)
    w 0 * (c * w 1 * c⁻¹) * (w 2)⁻¹ = 1 := by
  simp [cuffWord, pants, edge, Seed.pants, Seed.edge, mul_assoc]

end ExoticS4.KnotBar.Pants
