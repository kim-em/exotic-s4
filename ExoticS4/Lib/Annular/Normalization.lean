module

public import ExoticS4.Lib.Annular.ArcChains

/-!
# Degree-zero identities in the arc category

The positive cyclic complex uses strictly positive bar letters. To relate that reduction
to normalization relative to matching idempotents (X:3980–3984), its degree-zero morphisms
must first be identified. We prove that degree-zero morphisms are scalar identities and
identify the quotient by that part with the positive-weight submodule. The full
normalized/unnormalized chain comparison remains separate.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Gl2.Annular

open Equiv CategoryTheory

variable {O : Type} [Fintype O] {R : Type} [CommRing R]
  {k : Type} {P : Pigments R}

/-- Maximal circle count forces the two arc permutations to coincide. -/
theorem perm_eq_of_circles_eq_card (a b : Arc P k O)
    (h : Arc₀.circles a b = Fintype.card O) : b.perm⁻¹ * a.perm = 1 := by
  classical
  have hi : Function.Injective (Quotient.mk (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, h.symm⟩).1
  exact Equiv.ext fun x => hi (Quotient.sound ((Perm.SameCycle.refl _ x).apply_left))

/-- Distinct arc objects have strictly fewer circles than points. -/
theorem eq_of_circles_eq_card (a b : Arc P k O)
    (h : Arc₀.circles a b = Fintype.card O) : a = b := by
  exact congrArg (fun π => (⟨π⟩ : Arc P k O))
    ((inv_mul_eq_one).1 (perm_eq_of_circles_eq_card a b h)).symm

variable [Invertible (2 : R)] [CommRing k] [Algebra k R]

/-- A degree-zero dotted basis arrow is undotted and diagonal. -/
theorem dotted_degree_zero_iff (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Arc₀.degree a b S = 0 ↔ a = b ∧ S = ∅ := by
  constructor
  · intro h
    have hc := circles_le a b
    have hd : (Fintype.card O : ℤ) - Arc₀.circles a b + 2 * S.card = 0 := h
    exact ⟨eq_of_circles_eq_card a b (by omega), Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    simp [Arc₀.degree, Arc₀.circles_self]

variable (hT : Transcendental k P.teeVal)

/-- The undotted diagonal basis disk is the object identity. -/
theorem dotted_empty_id (a : Arc P k O) :
    Arc₀.dotted₀ hT a a ∅ = 𝟙 ((Arc₀.reduce P k O).obj a) := by
  have hid : Arc₀.homBasis hT a a (0, ∅) = 𝟙 a :=
    Subtype.ext ((P.homBasis_apply hT _ (0, ∅)).trans (by
      simpa only [pow_zero, one_mul, Pigments.dotted, Finset.prod_empty, mul_one,
        inv_mul_cancel] using (Arc.id_val a).symm))
  exact calc
    Arc₀.dotted₀ hT a a ∅ = (Arc₀.reduce P k O).map (Arc₀.homBasis hT a a (0, ∅)) := rfl
    _ = (Arc₀.reduce P k O).map (𝟙 a) := congrArg (Arc₀.reduce P k O).map hid
    _ = _ := (Arc₀.reduce P k O).map_id a

/-- There are no degree-zero morphisms between different arc objects. -/
theorem homDeg_zero_of_ne (a b : Arc P k O) (hab : a ≠ b) : Arc₀.homDeg hT a b 0 = ⊥ := by
  exact Submodule.span_eq_bot.2 fun _ ⟨⟨S, hS⟩, _⟩ =>
    (hab ((dotted_degree_zero_iff a b S).1 hS).1).elim

/-- The degree-zero endomorphisms are exactly the scalar object identities. -/
theorem homDeg_self_zero (a : Arc P k O) :
    Arc₀.homDeg hT a a 0 = Submodule.span k {𝟙 ((Arc₀.reduce P k O).obj a)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨S, hS⟩, rfl⟩
    simpa only [((dotted_degree_zero_iff a a S).1 hS).2, dotted_empty_id] using
      (Submodule.subset_span (Set.mem_singleton (𝟙 ((Arc₀.reduce P k O).obj a))) :
        𝟙 ((Arc₀.reduce P k O).obj a) ∈ Submodule.span k {𝟙 ((Arc₀.reduce P k O).obj a)})
  · rintro _ rfl
    exact Arc₀.id_mem_homDeg hT a

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- A noncrossing matching is determined by its permutation relative to a reference matching. -/
theorem matching_toArc_injective {m : ℕ} (r : Matching m) :
    Function.Injective (Matching.toArc P k r) := by
  intro a b h
  have he := congrArg Arc.perm h
  have hev : ∀ i : Fin (2 * m), Even i.val → a.σ i = b.σ i := by
    intro i hi
    apply r.σ.injective
    exact congrArg (fun π : Perm (Matching.Evens m) => (π ⟨i, hi⟩).val) he
  have hs : a.σ = b.σ := Equiv.ext fun i => by
    by_cases hi : Even i.val
    · exact hev i hi
    · exact b.σ.injective (by
        simpa only [Matching.σ_σ] using (hev (a.σ i) ((a.even_apply_iff i).2 hi)).symm)
  cases a
  cases b
  cases hs
  rfl

/-- Normalization at matching idempotents removes the whole diagonal degree-zero space. -/
theorem matching_hom_self_zero {m : ℕ} (r a : Matching m) :
    ((matchingDisk hT r).Hom a a).deg 0 0 =
      Submodule.span k {(matchingDisk hT r).id a} := by
  exact homDeg_self_zero hT (Matching.toArc P k r a)

/-- No additional off-diagonal degree-zero arrows survive in the matching category. -/
theorem matching_hom_zero_of_ne {m : ℕ} (r a b : Matching m) (hab : a ≠ b) :
    ((matchingDisk hT r).Hom a b).deg 0 0 = ⊥ := by
  exact homDeg_zero_of_ne hT (Matching.toArc P k r a) (Matching.toArc P k r b)
      (fun h => hab (matching_toArc_injective r h))

/-- The full positive-weight arrow module, with arbitrary finite sums of weights. -/
def positiveHom (a b : Arc P k O) :
    Submodule k ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :=
  ⨆ q : ℤ, ⨆ (_ : 0 < q), Arc₀.homDeg hT a b q

/-- Nonzero quantum weights are positive, since the negative pieces vanish. -/
theorem nonzero_degree_sup (a b : Arc P k O) :
    (⨆ q : ℤ, ⨆ (_ : q ≠ 0), Arc₀.homDeg hT a b q) = positiveHom hT a b := by
  apply le_antisymm
  · refine iSup₂_le fun q hq => ?_
    by_cases hp : 0 < q
    · exact le_iSup_of_le q (le_iSup_of_le hp le_rfl)
    · simp only [homDeg_neg hT a b (show q < 0 by omega), bot_le]
  · exact iSup₂_le fun q hq => le_iSup_of_le q (le_iSup_of_le (ne_of_gt hq) le_rfl)

/-- The idempotent part and positive-weight arrows are complementary. -/
theorem hom_zero_isCompl_positive (a b : Arc P k O) :
    IsCompl (Arc₀.homDeg hT a b 0) (positiveHom hT a b) := by
  rw [← nonzero_degree_sup hT a b]
  exact ⟨(Arc₀.isInternal_homDeg hT a b).submodule_iSupIndep 0,
    codisjoint_iff.2 (eq_top_iff.2 ((Arc₀.isInternal_homDeg hT a b).submodule_iSup_eq_top ▸
      (show (⨆ q : ℤ, Arc₀.homDeg hT a b q) ≤
          Arc₀.homDeg hT a b 0 ⊔ (⨆ q : ℤ, ⨆ (_ : q ≠ 0), Arc₀.homDeg hT a b q) from
        iSup_le fun q => by
          by_cases hq : q = 0
          · simpa only [hq] using (le_sup_left : Arc₀.homDeg hT a b 0 ≤ _)
          · exact (le_iSup_of_le q (le_iSup_of_le hq le_rfl) :
              Arc₀.homDeg hT a b q ≤ ⨆ j : ℤ, ⨆ (_ : j ≠ 0), Arc₀.homDeg hT a b j).trans
                le_sup_right)))⟩

/-- Relative reduction by the scalar identity part is the positive-weight arrow module.
This identifies the bar-letter module; it does not assert an unnormalized-bar comparison. -/
def reducedHomEquivPositive (a b : Arc P k O) :
    (((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) ⧸ Arc₀.homDeg hT a b 0) ≃ₗ[k]
      positiveHom hT a b :=
  (Arc₀.homDeg hT a b 0).quotientEquivOfIsCompl (positiveHom hT a b)
    (hom_zero_isCompl_positive hT a b)

/-- A positive arrow represents itself under relative reduction. -/
theorem reducedHomEquivPositive_mk {a b : Arc P k O} (x : positiveHom hT a b) :
    reducedHomEquivPositive hT a b (Submodule.Quotient.mk x.val) = x :=
  Submodule.quotientEquivOfIsCompl_apply_mk_right _ x

end ExoticS4.Gl2.Annular
