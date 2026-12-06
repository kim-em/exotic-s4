import ExoticS4.Paper.Characters.CompanionSignGluing
import ExoticS4.Paper.Characters.MatchedPoint
import ExoticS4.Paper.Manifold.SatelliteBarGroups
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-!
# Signs of the self-circle traces on a knot bar

The two signs can be chosen independently: their product determines the sign on
the attached knot meridian. On the concrete satellite presentation this product
extends by the meridian homomorphism to the infinite cyclic group.
-/

noncomputable section

open scoped MatrixGroups

namespace ExoticS4.KnotBar.Satellite.LinkGroup

/-- The preferred crossing-circle longitude maps to zero on deleting the circle. -/
@[simp] theorem toUnknot_lJ : toUnknot lJ = 1 := by
  simp [lJ, c]

/-- The meridian exponent on the link extends across the companion gluing. -/
def satelliteMeridianExponent {T : Type*} [Group T] (mT lT : T) :
    GroupOf mJ lJ mT lT →* Multiplicative ℤ :=
  lift mJ lJ mT lT toUnknot 1 (by simp) (by simp)

@[simp] theorem satelliteMeridianExponent_meridian {T : Type*} [Group T] (mT lT : T) :
    satelliteMeridianExponent mT lT (link mJ lJ mT lT mD) = Multiplicative.ofAdd 1 := by
  simpa only [satelliteMeridianExponent, lift_link] using toUnknot_u

end ExoticS4.KnotBar.Satellite.LinkGroup

namespace ExoticS4.Characters

open SL2 KnotBar.Satellite SatelliteRealization.KnotBar

variable {π : Type*} [Group π]

/-- A character on the knot extends over the bar when the two prescribed signs
multiply to its value on the knot meridian. -/
def knotBarSign (μ : π) (χ : π →* ℤˣ) (s t : ℤˣ) (h : χ μ = s * t) :
    Pi1.KnotBarGroup π μ →* ℤˣ := by
  let σ : FreeGroup (Fin 2) →* ℤˣ := FreeGroup.lift ![s, t]
  let f := Monoid.Coprod.lift σ χ
  refine QuotientGroup.lift _ f ?_
  apply Subgroup.normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change f (Monoid.Coprod.inl (FreeGroup.of 0 * FreeGroup.of 1) * (Monoid.Coprod.inr μ)⁻¹) = 1
  rw [map_mul, map_inv]
  change σ (FreeGroup.of 0 * FreeGroup.of 1) * (χ μ)⁻¹ = 1
  have hσ : σ (FreeGroup.of 0 * FreeGroup.of 1) = s * t := by simp [σ]
  rw [hσ, ← h, mul_inv_cancel]

@[simp] theorem knotBarSign_first (μ : π) (χ : π →* ℤˣ) (s t : ℤˣ) (h : χ μ = s * t) :
    knotBarSign μ χ s t h (free μ (FreeGroup.of 0)) = s := by
  simp [knotBarSign, free]

@[simp] theorem knotBarSign_second (μ : π) (χ : π →* ℤˣ) (s t : ℤˣ) (h : χ μ = s * t) :
    knotBarSign μ χ s t h (free μ (FreeGroup.of 1)) = t := by
  simp [knotBarSign, free]

@[simp] theorem knotBarSign_knot (μ : π) (χ : π →* ℤˣ) (s t : ℤˣ) (h : χ μ = s * t) (g : π) :
    knotBarSign μ χ s t h (knot μ g) = χ g := by
  simp [knotBarSign, knot]

/-- Prescribe the signs on the two self circles of a bar equipped with a meridian exponent. -/
def knotBarSignOfExponent (μ : π) (e : π →* Multiplicative ℤ)
    (he : e μ = Multiplicative.ofAdd 1) (s t : ℤˣ) : Pi1.KnotBarGroup π μ →* ℤˣ :=
  knotBarSign μ ((zpowersHom ℤˣ (s * t)).comp e) s t (by simp [he])

variable {G K : Type*} [Group G] [Field K]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

private theorem exists_trace_sign {x y : K} (h : x ^ 2 = y ^ 2) :
    ∃ s : ℤˣ, (((s : ℤ) : K) * y) = x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨1, by simpa using h.symm⟩
  · exact ⟨-1, by simpa using h.symm⟩

private theorem trace_signTwist (χ : G →* ℤˣ) (ρ : G →* SL₂) (w : G) :
    tr (signTwist χ ρ w) = (((χ w : ℤ) : K) * tr (ρ w)) := by
  rcases Int.units_eq_one_or (χ w) with h | h
  · rw [signTwist_positive _ _ h, h]
    simp
  · rw [signTwist_negative _ _ h, h]
    change (-(ρ w).val).trace = ((((-1 : ℤˣ) : ℤ) : K) * tr (ρ w))
    simp [Matrix.trace_neg, tr]

/-- Square-trace data at two words admit independent sign choices if characters can prescribe
both values. No nonvanishing hypothesis on either trace is needed. -/
theorem exists_signTwist_with_traces (ρ : G →* SL₂) (a b : G) (x y : K)
    (hχ : ∀ s t : ℤˣ, ∃ χ : G →* ℤˣ, χ a = s ∧ χ b = t)
    (hx : x ^ 2 = tr (ρ a) ^ 2) (hy : y ^ 2 = tr (ρ b) ^ 2) :
    ∃ χ : G →* ℤˣ,
      tr (signTwist χ ρ a) = x ∧ tr (signTwist χ ρ b) = y ∧
        ∀ w, tr (signTwist χ ρ w) ^ 2 = tr (ρ w) ^ 2 := by
  obtain ⟨s, hs⟩ := exists_trace_sign hx
  obtain ⟨t, ht⟩ := exists_trace_sign hy
  obtain ⟨χ, ha, hb⟩ := hχ s t
  exact ⟨χ, by rwa [trace_signTwist, ha], by rwa [trace_signTwist, hb],
    signTwist_trace_sq χ ρ⟩

/-- Independent signs on two words also let us prescribe the second word and their product. -/
theorem exists_signs_second_product (a b : G)
    (hχ : ∀ s t : ℤˣ, ∃ χ : G →* ℤˣ, χ a = s ∧ χ b = t) (s t : ℤˣ) :
    ∃ χ : G →* ℤˣ, χ b = s ∧ χ (a * b) = t := by
  obtain ⟨χ, hA, hB⟩ := hχ (t * s⁻¹) s
  exact ⟨χ, hB, by rw [map_mul, hA, hB, inv_mul_cancel_right]⟩

/-- A sign twist preserves the projective representation. -/
theorem signTwist_toPGL (χ : G →* ℤˣ) (ρ : G →* SL₂) :
    Matrix.SpecialLinearGroup.toPGL.comp (signTwist χ ρ) =
      Matrix.SpecialLinearGroup.toPGL.comp ρ := by
  ext1 w
  change Matrix.SpecialLinearGroup.toPGL (signTwist χ ρ w) =
    Matrix.SpecialLinearGroup.toPGL (ρ w)
  rcases Int.units_eq_one_or (χ w) with h | h
  · rw [signTwist_positive _ _ h]
  · rw [signTwist_negative _ _ h]
    symm
    apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨-1, Units.ext ?_⟩
    simp only [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
      Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.mul_diagonal]

/-- The concrete satellite knot bar admits the two prescribed signs. -/
def satelliteBarSign (p : ℕ) (s t : ℤˣ) : SatelliteBarGroup p →* ℤˣ :=
  knotBarSignOfExponent (satelliteMeridian p)
    (LinkGroup.satelliteMeridianExponent
      (KnotBar.Satellite.companionMeridian p) (KnotBar.Satellite.companionLongitude p))
    (LinkGroup.satelliteMeridianExponent_meridian _ _) s t

@[simp] theorem satelliteBarSign_selfA (p : ℕ) (s t : ℤˣ) :
    satelliteBarSign p s t (satelliteSelfA p) = s := by
  change satelliteBarSign p s t (free (satelliteMeridian p) (FreeGroup.of 0)) = s
  exact knotBarSign_first _ _ _ _ (by simp [satelliteMeridian, satelliteLinkHom])

@[simp] theorem satelliteBarSign_selfB (p : ℕ) (s t : ℤˣ) :
    satelliteBarSign p s t (satelliteSelfB p) = t := by
  change satelliteBarSign p s t (free (satelliteMeridian p) (FreeGroup.of 1)) = t
  exact knotBarSign_second _ _ _ _ (by simp [satelliteMeridian, satelliteLinkHom])

/-- On each of the three concrete bars, the signs of both self circles can be prescribed. -/
theorem exists_satelliteBarGroups_self_signs (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
    (i : Fin 3) (s t : ℤˣ) :
    let B := satelliteBarGroups p₁ p₂ hp₁ hp₂
    ∃ χ : B.H i →* ℤˣ, χ (B.selfA i) = s ∧ χ (B.selfB i) = t := by
  dsimp only
  fin_cases i
  · exact ⟨satelliteBarSign p₁ s t, satelliteBarSign_selfA .., satelliteBarSign_selfB ..⟩
  · exact ⟨satelliteBarSign p₂ s t, satelliteBarSign_selfA .., satelliteBarSign_selfB ..⟩
  · exact ⟨FreeGroup.lift ![s, t], by change FreeGroup.lift ![s, t] (FreeGroup.of 0) = s; simp,
      by change FreeGroup.lift ![s, t] (FreeGroup.of 1) = t; simp⟩

namespace MatchedPoint.KnotBarPresentation

open SweepAlgebra

variable {B : BarGroups} {i : Fin 2}

/-- A meridian exponent on the satellite presentation lets us choose the signs
on the two marked self circles independently. -/
theorem exists_self_signs (P : KnotBarPresentation B i)
    (e : GroupOf P.mJ P.lJ P.mT P.lT →* Multiplicative ℤ)
    (he : e (link P.mJ P.lJ P.mT P.lT P.mD) = Multiplicative.ofAdd 1)
    (s t : ℤˣ) :
    ∃ χ : B.H i.castSucc →* ℤˣ, χ (B.selfA i.castSucc) = s ∧ χ (B.selfB i.castSucc) = t := by
  let μ := link P.mJ P.lJ P.mT P.lT P.mD
  let χ := (knotBarSignOfExponent μ e he s t).comp P.equiv.symm.toMonoidHom
  refine ⟨χ, ?_, ?_⟩
  · rw [← P.first_self, ← P.free_word]
    change knotBarSignOfExponent μ e he s t (P.equiv.symm (P.equiv (free μ (FreeGroup.of 0)))) = s
    rw [MulEquiv.symm_apply_apply]
    exact knotBarSign_first _ _ _ _ _
  · rw [← P.second_self, ← P.free_word]
    change knotBarSignOfExponent μ e he s t (P.equiv.symm (P.equiv (free μ (FreeGroup.of 1)))) = t
    rw [MulEquiv.symm_apply_apply]
    exact knotBarSign_second _ _ _ _ _

/-- For the marked crossing-circle link, its concrete meridian exponent supplies
the independent signs on the actual bar. -/
theorem exists_self_signs_of_link (P : KnotBarPresentation B i)
    (f : B.piece i.castSucc 1 →* LinkGroup)
    (hmD : f P.mD = LinkGroup.mD) (hmJ : f P.mJ = LinkGroup.mJ)
    (hlJ : f P.lJ = LinkGroup.lJ) (s t : ℤˣ) :
    ∃ χ : B.H i.castSucc →* ℤˣ, χ (B.selfA i.castSucc) = s ∧ χ (B.selfB i.castSucc) = t := by
  let e := lift P.mJ P.lJ P.mT P.lT (LinkGroup.toUnknot.comp f)
    (1 : B.piece i.castSucc 2 →* Multiplicative ℤ) (by simp [hmJ]) (by simp [hlJ])
  exact P.exists_self_signs e (by simp [e, hmD]) s t

/-- Equivalently, choose the second sign and the sign on the product of the
two marked self circles, as used on the second knot bar. -/
theorem exists_second_product_signs (P : KnotBarPresentation B i)
    (e : GroupOf P.mJ P.lJ P.mT P.lT →* Multiplicative ℤ)
    (he : e (link P.mJ P.lJ P.mT P.lT P.mD) = Multiplicative.ofAdd 1)
    (s t : ℤˣ) :
    ∃ χ : B.H i.castSucc →* ℤˣ,
      χ (B.selfB i.castSucc) = s ∧ χ (B.selfA i.castSucc * B.selfB i.castSucc) = t := by
  exact exists_signs_second_product _ _ (P.exists_self_signs e he) s t

end MatchedPoint.KnotBarPresentation
end ExoticS4.Characters
