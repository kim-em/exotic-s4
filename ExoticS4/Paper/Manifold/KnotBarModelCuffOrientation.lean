import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.KnotBarPantsBasis
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup

/-! # Orientation of the C7 model cuffs

At X 1493–1496 the edge words are specified up to conjugation and inversion.
The model uses oriented triangle incidence to choose those inversions.
The first pants reverses its third cuff. The unmodified difference words
still fail the positive peripheral relation; the corrected leg directions
satisfy it. This is a convention repair, not a contradiction to X.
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

/-- The first model pants reverses exactly its third cuff
(X 1490–1496). This holds after every refinement. -/
theorem firstPants_cuffSide (n : ℕ) (r : Fin 3) :
    cuffSide (n := n) (.inl 0) r = (![false, false, true] : Fin 3 → Bool) r := by
  fin_cases r <;> rfl

open scoped unitInterval in
/-- The actual three leg loops of the first model pants follow the positive
cuff direction at height `-1` on the first two legs, and its reverse at
height `1` on the third (X 1490–1496). -/
theorem firstPants_leg_eq_cuff (n : ℕ) (r : Fin 3) (t : unitInterval) :
    ModelPants.pantsInclusion (indexedCuffSideEquiv n) (faceEquiv n (.inl 0))
        (ModelPants.pantsLegPoint r t) =
      ModelPants.cuffInclusion (indexedCuffSideEquiv n)
        (edgeEquiv n (pants (n := n) (.inl 0) r))
        ((if r = 2 then Circle.expLoop.symm t else Circle.expLoop t),
          (if r = 2 then 1 else -1 : ℝ)) := by
  have h := ModelPants.pantsLegPoint_eq_cuff (indexedCuffSideEquiv n)
    (faceEquiv n (.inl 0)) r t
  fin_cases r <;> simpa [indexedCuffSideEquiv, cuffSideEquiv, Equiv.ofBijective,
    firstPants_cuffSide] using h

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

/-- The three unmodified ordered words cannot be the positive peripheral
images, even up to conjugacy. The corrected model inverts the third leg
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

/-- A free-basis change cannot repair the three unmodified words' incompatible signs.
This algebraic obstruction to the unmodified words cannot be evaded by decision 11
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

/-- The word followed by a positive planar leg with the corrected angular
convention (X 1493–1496). This definition asserts no three-dimensional placement. -/
noncomputable def legWord {n : ℕ} (P : Face n) (r : Fin 3) :
    FreeGroup (BasisLabel n) :=
  if cuffSide P r then (cuffWord (pants P r))⁻¹ else cuffWord (pants P r)

private theorem orientedDifference {α G : Type*} [DecidableEq α] [Group G]
    (x : α → G) {a b u v : α} (hab : a ≠ b) (h : s(u, v) = s(a, b)) (B : Bool) :
    (if xor B (decide (u = a)) then (x u * (x v)⁻¹)⁻¹ else x u * (x v)⁻¹) =
      if B then x a * (x b)⁻¹ else x b * (x a)⁻¹ := by
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases B <;> simp [hab.symm]

/-- The cyclic vertex difference followed by each positive planar leg,
including the opposite displayed order in a subdivided triangle (X 1493–1504). -/
theorem legWord_eq {n : ℕ} (P : Face n) (r : Fin 3) :
    legWord P r = if faceReversed P then
      vertexWord (face P r) * (vertexWord (face P (r + 1)))⁻¹ else
      vertexWord (face P (r + 1)) * (vertexWord (face P r))⁻¹ := by
  obtain ⟨ha,hb,hc,h₀,h₁,h₂⟩ := face_incidence P
  fin_cases r
  · exact orientedDifference vertexWord ha h₀ (faceReversed P)
  · exact orientedDifference vertexWord hb h₁ (faceReversed P)
  · exact orientedDifference vertexWord hc.symm (h₂.trans (Sym2.eq_swap ..)) (faceReversed P)

/-- A conjugating word for the second leg when the displayed triangle order
agrees with its orientation (X 1493–1496). -/
noncomputable def legTail {n : ℕ} (P : Face n) (r : Fin 3) :
    FreeGroup (BasisLabel n) :=
  if faceReversed P then 1 else
    if r = 1 then vertexWord (face P 0) * (vertexWord (face P 1))⁻¹ else 1

/-- Corrected based peripheral words, in positive path order (X 1493–1496).
These are algebraic words, not chosen paths in a filling. -/
noncomputable def basedLegWord {n : ℕ} (P : Face n) (r : Fin 3) :
    FreeGroup (BasisLabel n) := legTail P r * legWord P r * (legTail P r)⁻¹

/-- All model pants now satisfy their positive peripheral relation with the
ordered edge endpoints unchanged (X 1493–1496). -/
theorem basedLegWord_relation {n : ℕ} (P : Face n) :
    basedLegWord P 0 * basedLegWord P 1 * basedLegWord P 2 = 1 := by
  cases h : faceReversed P <;> simp [basedLegWord, legWord_eq, legTail, h, mul_assoc]

/-- A homomorphism on the standard pants realizing all three corrected
peripheral words (X 1493–1496). This is not a boundary inclusion. -/
noncomputable def peripheralHom {n : ℕ} (P : Face n) :
    PathGroup TauCeti.ThricePuncturedSphere basePt →* FreeGroup (BasisLabel n) :=
  let ψ := (FreeGroup.lift ![(basedLegWord P 0)⁻¹, (basedLegWord P 1)⁻¹]).comp
    fundamentalGroupMulEquivFreeGroup.toMonoidHom
  { toFun q := (ψ (MulOpposite.unop q))⁻¹
    map_one' := by simp
    map_mul' q r := by simp [MulOpposite.unop_mul, mul_inv_rev] }

/-- The corrected coordinate convention passes the peripheral-image test
for every pants and every refinement (X 1493–1504). -/
theorem peripheralHom_periph {n : ℕ} (P : Face n) (r : Fin 3) :
    peripheralHom P (MulOpposite.op ((![periph0, periph1, periphInf]) r)) =
      basedLegWord P r := by
  fin_cases r <;> simp [peripheralHom, periphInf_def, mul_inv_rev]
  simpa [mul_inv_rev] using congrArg Inv.inv
    (mul_eq_one_iff_eq_inv.mp (basedLegWord_relation P))

end ExoticS4.KnotBar.Pants
