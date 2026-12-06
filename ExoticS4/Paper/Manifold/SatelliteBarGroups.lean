/-
Concrete satellite knot-bar groups and the `BarGroups` instance for `K(p₁), K(p₂)`.
-/
module

public import ExoticS4.Paper.Manifold.SatelliteLink
public import ExoticS4.Paper.Construction

/-!
# Concrete satellite bar groups

This file combines the marked crossing-circle link presentation `LinkGroup` (`SatelliteLink`),
the torus-knot companion presentation `TorusKnotGroup p` (`SatelliteCompanion`), and the
peripheral gluing quotient `Satellite.GroupOf` (`SatelliteGroup`) to instantiate:

* `SatelliteKnotGroup p`: the concrete peripheral gluing group for `π₁ E(K(p))` (X l.956–961),
  with unconditional meridian normal generation for odd `p` (`normalClosure_satelliteMeridian`)
  and the `p = 1` isomorphism `satelliteOneEquiv : SatelliteKnotGroup 1 ≃* Multiplicative ℤ`
  sending `μ ↦ +1` and `λ ↦ 1` (X l.961–962);
* `unknotBarGroupEquiv`: the isomorphism
  `KnotBarGroup (Multiplicative ℤ) (+1) ≃* FreeGroup (Fin 2)`
  eliminating the cyclic unknot generator via `a b = μ`, and the resulting specialization
  `satelliteBarOneEquiv : SatelliteBarGroup 1 ≃* FreeGroup (Fin 2)`;
* `satelliteBarGroups p₁ p₂ hp₁ hp₂ : ExoticS4.BarGroups` (nodes I.10 and I.12 of `PLAN.md`,
  `Paper/Construction.lean` lines 60–100), together with the companion presentation witnesses
  `satelliteBarGroups_companion₁` and `satelliteBarGroups_companion₂` matching
  `KnotBarSphere.companion₁` and `KnotBarSphere.companion₂` definitionally.

No geometric 3-manifold comparison with a smooth link or torus-knot exterior is asserted here;
these declarations certify the complete constituent and amalgamated group structure used by
Theorem 2.2, Proposition 2.3, and Section 3.
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.Satellite

open Monoid.Coprod

/-- The concrete peripheral gluing group for `π₁ E(K(p))` (X l.956–961). -/
abbrev SatelliteKnotGroup (p : ℕ) :=
  GroupOf LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- Inclusion of `LinkGroup` into `SatelliteKnotGroup p`. -/
def satelliteLinkHom (p : ℕ) : LinkGroup →* SatelliteKnotGroup p :=
  link LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- Inclusion of `TorusKnotGroup p` into `SatelliteKnotGroup p`. -/
def satelliteCompanionHom (p : ℕ) : TorusKnotGroup p →* SatelliteKnotGroup p :=
  companion LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- The meridian of `K(p)`, represented by `m_D` on the link side (X l.960–961). -/
def satelliteMeridian (p : ℕ) : SatelliteKnotGroup p :=
  satelliteLinkHom p LinkGroup.mD

/-- The preferred longitude of `K(p)`, represented by `l_D` on the link side (X l.960–961). -/
def satelliteLongitude (p : ℕ) : SatelliteKnotGroup p :=
  satelliteLinkHom p LinkGroup.lD

/-- The gluing meridian `W = λ_J = μ_T` inside `SatelliteKnotGroup p` (X l.958, 1015–1027). -/
def satelliteGluingMeridian (p : ℕ) : SatelliteKnotGroup p :=
  satelliteLinkHom p LinkGroup.lJ

/-- `satelliteGluingMeridian p` equals the image of `companionMeridian p`. -/
theorem satelliteGluingMeridian_eq_companion (p : ℕ) :
    satelliteGluingMeridian p = satelliteCompanionHom p (companionMeridian p) :=
  longitude_eq LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- The preferred longitude and meridian of `K(p)` commute in `SatelliteKnotGroup p`. -/
theorem commute_satelliteLongitude_meridian (p : ℕ) :
    Commute (satelliteLongitude p) (satelliteMeridian p) :=
  LinkGroup.commute_lD_mD.map (satelliteLinkHom p)

/-- **Unconditional meridian normal generation** for `SatelliteKnotGroup p` at every odd `p`
(X l.956–961, 989). -/
theorem normalClosure_satelliteMeridian {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure {satelliteMeridian p} = ⊤ :=
  normallyGenerated LinkGroup.mD LinkGroup.mJ LinkGroup.lJ
    (companionMeridian p) (companionLongitude p)
    LinkGroup.normalClosure_meridians
    LinkGroup.lJ_mem_normalClosure_mD
    (normalClosure_companionMeridian hp)

/-- The concrete knot-bar group `F(a, b) *_{ab = μ} SatelliteKnotGroup p` of (2.6), X l.867. -/
abbrev SatelliteBarGroup (p : ℕ) :=
  BarGroupOf LinkGroup.mD LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p)

/-- First self circle `a` in `SatelliteBarGroup p`. -/
def satelliteSelfA (p : ℕ) : SatelliteBarGroup p :=
  QuotientGroup.mk (inl (FreeGroup.of 0))

/-- Second self circle `b` in `SatelliteBarGroup p`. -/
def satelliteSelfB (p : ℕ) : SatelliteBarGroup p :=
  QuotientGroup.mk (inl (FreeGroup.of 1))

/-- Knot preferred longitude in `SatelliteBarGroup p`. -/
def satelliteBarLongitude (p : ℕ) : SatelliteBarGroup p :=
  QuotientGroup.mk (inr (satelliteLongitude p))

/-- External circle `[a, λ]` in `SatelliteBarGroup p` (X l.879, 1119–1122). -/
def satelliteExternal (p : ℕ) : SatelliteBarGroup p :=
  satelliteSelfA p * satelliteBarLongitude p *
    (satelliteSelfA p)⁻¹ * (satelliteBarLongitude p)⁻¹

/-- Free-pair constituent inclusion `F(a, b) →* SatelliteBarGroup p`. -/
def satelliteFreeIncl (p : ℕ) : FreeGroup (Fin 2) →* SatelliteBarGroup p :=
  (QuotientGroup.mk' _).comp inl

/-- Knot-group inclusion `SatelliteKnotGroup p →* SatelliteBarGroup p`. -/
def satelliteKnotIncl (p : ℕ) : SatelliteKnotGroup p →* SatelliteBarGroup p :=
  (QuotientGroup.mk' _).comp inr

/-- Amalgamation identity `a b = μ` in `SatelliteBarGroup p` (formula (2.6), X l.867). -/
theorem satelliteSelf_mul_eq_meridian (p : ℕ) :
    satelliteSelfA p * satelliteSelfB p = satelliteKnotIncl p (satelliteMeridian p) := by
  let N := Subgroup.normalClosure {Pi1.knotBarRel (SatelliteKnotGroup p) (satelliteMeridian p)}
  have h : QuotientGroup.mk' N
      (inl (FreeGroup.of 0 * FreeGroup.of 1) * (inr (satelliteMeridian p))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at h
  exact h

/-- In `SatelliteBarGroup p`, the knot longitude commutes with `a b`. -/
theorem commute_satelliteBarLongitude (p : ℕ) :
    Commute (satelliteBarLongitude p) (satelliteSelfA p * satelliteSelfB p) := by
  rw [satelliteSelf_mul_eq_meridian]
  exact (commute_satelliteLongitude_meridian p).map (satelliteKnotIncl p)

/-- **Unconditional self-circle normal generation** in `SatelliteBarGroup p` for odd `p`
(Proposition 2.3, X l.897–898). -/
theorem normalClosure_satelliteSelfCircles {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure {satelliteSelfA p, satelliteSelfB p} = ⊤ :=
  bar_normallyGenerated LinkGroup.mD LinkGroup.mJ LinkGroup.lJ
    (companionMeridian p) (companionLongitude p)
    LinkGroup.normalClosure_meridians
    LinkGroup.lJ_mem_normalClosure_mD
    (normalClosure_companionMeridian hp)

/-! ### Specialization at `p = 1` (the unknot `K(1)`) -/

/-- Equivalence between `SatelliteKnotGroup 1` and `CyclicCompanion LinkGroup.mJ LinkGroup.lJ`. -/
def satelliteOneToCyclic :
    SatelliteKnotGroup 1 ≃* CyclicCompanion LinkGroup.mJ LinkGroup.lJ :=
  MonoidHom.toMulEquiv
    (lift LinkGroup.mJ LinkGroup.lJ (companionMeridian 1) (companionLongitude 1)
      (link LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1)
      ((companion LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1).comp
        torusKnotOneEquiv.toMonoidHom)
      (by simp [meridian_eq])
      (by
        rw [longitude_eq]
        change companion LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1
            (Multiplicative.ofAdd 1) =
          companion LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1
            (torusKnotOneEquiv (companionMeridian 1))
        rw [torusKnotOneEquiv_meridian]))
    (lift LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1
      (satelliteLinkHom 1)
      ((satelliteCompanionHom 1).comp torusKnotOneEquiv.symm.toMonoidHom)
      (by
        change satelliteLinkHom 1 LinkGroup.mJ =
          satelliteCompanionHom 1 (torusKnotOneEquiv.symm 1)
        rw [map_one, ← companionLongitude_one]
        exact meridian_eq _ _ _ _)
      (by
        change satelliteLinkHom 1 LinkGroup.lJ =
          satelliteCompanionHom 1 (torusKnotOneEquiv.symm (Multiplicative.ofAdd 1))
        have hsymm : torusKnotOneEquiv.symm (Multiplicative.ofAdd 1) = companionMeridian 1 :=
          torusKnotOneEquiv.symm_apply_eq.mpr torusKnotOneEquiv_meridian.symm
        rw [hsymm]
        exact longitude_eq _ _ _ _))
    (by
      apply hom_ext LinkGroup.mJ LinkGroup.lJ (companionMeridian 1) (companionLongitude 1)
      · ext x; simp [satelliteLinkHom]
      · ext x; simp [satelliteCompanionHom])
    (by
      apply hom_ext LinkGroup.mJ LinkGroup.lJ (Multiplicative.ofAdd (1 : ℤ)) 1
      · apply MonoidHom.ext; intro x; simp [satelliteLinkHom]
      · apply MonoidHom.ext; intro x; simp [satelliteCompanionHom])

/-- At `p = 1`, `SatelliteKnotGroup 1` is infinite cyclic (`Multiplicative ℤ`), with `m_D ↦ +1`
and `l_D ↦ 1` (X l.961–962). -/
def satelliteOneEquiv : SatelliteKnotGroup 1 ≃* Multiplicative ℤ :=
  satelliteOneToCyclic.trans
    ((cyclicCompanionEquiv LinkGroup.mJ LinkGroup.lJ).trans LinkGroup.meridianFillingEquiv)

@[simp] theorem satelliteOneEquiv_meridian :
    satelliteOneEquiv (satelliteMeridian 1) = Multiplicative.ofAdd 1 := by
  simp [satelliteOneEquiv, satelliteOneToCyclic, satelliteMeridian, satelliteLinkHom]

@[simp] theorem satelliteOneEquiv_longitude :
    satelliteOneEquiv (satelliteLongitude 1) = 1 := by
  simp [satelliteOneEquiv, satelliteOneToCyclic, satelliteLongitude, satelliteLinkHom]

/-- Eliminating the cyclic meridian in `F(a, b) *_{ab = μ} ℤ` identifies the unknot bar group
with `FreeGroup (Fin 2)` (X l.867, 888). -/
def unknotBarGroupEquiv :
    Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) ≃* FreeGroup (Fin 2) :=
  let toFree : Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) →*
      FreeGroup (Fin 2) :=
    QuotientGroup.lift _
      (Monoid.Coprod.lift (MonoidHom.id _) (zpowersHom _ (FreeGroup.of 0 * FreeGroup.of 1)))
      (Subgroup.normalClosure_le_normal <| Set.singleton_subset_iff.mpr <| by
        simp [Pi1.knotBarRel])
  let fromFree : FreeGroup (Fin 2) →*
      Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) :=
    (QuotientGroup.mk' _).comp inl
  MonoidHom.toMulEquiv toFree fromFree
    (by
      apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp
      apply Monoid.Coprod.hom_ext
      · ext i; simp [toFree, fromFree]
      · apply MonoidHom.ext
        intro z
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply]
        let N := Subgroup.normalClosure
          {Pi1.knotBarRel (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))}
        let inrHom : Multiplicative ℤ →*
            Pi1.KnotBarGroup (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) :=
          (QuotientGroup.mk' N).comp
            (inr (M := FreeGroup (Fin 2)) (N := Multiplicative ℤ))
        have hrel : fromFree (FreeGroup.of 0 * FreeGroup.of 1) =
            inrHom (Multiplicative.ofAdd (1 : ℤ)) := by
          have h : QuotientGroup.mk' N
              (inl (FreeGroup.of 0 * FreeGroup.of 1) *
                (inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹) = 1 :=
            (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
          simpa only [fromFree, inrHom, MonoidHom.comp_apply,
            map_mul, map_inv, mul_inv_eq_one] using h
        change fromFree ((FreeGroup.of 0 * FreeGroup.of 1) ^ Multiplicative.toAdd z) = inrHom z
        rw [map_zpow, hrel, ← map_zpow, cyclic_generator_zpow])
    (by
      ext i
      simp [toFree, fromFree])

@[simp] theorem unknotBarGroupEquiv_selfA :
    unknotBarGroupEquiv (QuotientGroup.mk (inl (FreeGroup.of 0))) = FreeGroup.of 0 := rfl

@[simp] theorem unknotBarGroupEquiv_selfB :
    unknotBarGroupEquiv (QuotientGroup.mk (inl (FreeGroup.of 1))) = FreeGroup.of 1 := rfl

/-! ### Concrete `ExoticS4.BarGroups` instance (nodes I.10 and I.12) -/

/-- The two free generators normally generate `FreeGroup (Fin 2)` (bar `45`). -/
theorem normalClosure_productSelfCircles :
    Subgroup.normalClosure ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Subgroup.subset_normalClosure (by simp)
  · exact Subgroup.subset_normalClosure (by simp)

/-- Carrier groups `H i` for the three handle bars (`03`, `12`, `45`). -/
def handleBarCarrier (p₁ p₂ : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => SatelliteBarGroup p₁
  | ⟨1, _⟩ => SatelliteBarGroup p₂
  | ⟨_ + 2, _⟩ => FreeGroup (Fin 2)

instance handleBarCarrierGroup (p₁ p₂ : ℕ) : ∀ i, Group (handleBarCarrier p₁ p₂ i)
  | ⟨0, _⟩ => inferInstanceAs (Group (SatelliteBarGroup p₁))
  | ⟨1, _⟩ => inferInstanceAs (Group (SatelliteBarGroup p₂))
  | ⟨_ + 2, _⟩ => inferInstanceAs (Group (FreeGroup (Fin 2)))

/-- Constituent vertex groups `piece i j` (`0` free pair, `1` link, `2` companion). -/
def handleBarPiece (p₁ p₂ : ℕ) : Fin 3 → Fin 3 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => FreeGroup (Fin 2)
  | ⟨0, _⟩, ⟨1, _⟩ => LinkGroup
  | ⟨0, _⟩, ⟨_ + 2, _⟩ => TorusKnotGroup p₁
  | ⟨1, _⟩, ⟨0, _⟩ => FreeGroup (Fin 2)
  | ⟨1, _⟩, ⟨1, _⟩ => LinkGroup
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => TorusKnotGroup p₂
  | ⟨_ + 2, _⟩, ⟨0, _⟩ => FreeGroup (Fin 2)
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => PUnit
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => PUnit

instance handleBarPieceGroup (p₁ p₂ : ℕ) : ∀ i j, Group (handleBarPiece p₁ p₂ i j)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Group (FreeGroup (Fin 2)))
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Group LinkGroup)
  | ⟨0, _⟩, ⟨_ + 2, _⟩ => inferInstanceAs (Group (TorusKnotGroup p₁))
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (Group (FreeGroup (Fin 2)))
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Group LinkGroup)
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => inferInstanceAs (Group (TorusKnotGroup p₂))
  | ⟨_ + 2, _⟩, ⟨0, _⟩ => inferInstanceAs (Group (FreeGroup (Fin 2)))
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => inferInstanceAs (Group PUnit)
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => inferInstanceAs (Group PUnit)

/-- Constituent inclusions `piece i j →* H i`. -/
def handleBarIncl (p₁ p₂ : ℕ) : ∀ i j, handleBarPiece p₁ p₂ i j →* handleBarCarrier p₁ p₂ i
  | ⟨0, _⟩, ⟨0, _⟩ => satelliteFreeIncl p₁
  | ⟨0, _⟩, ⟨1, _⟩ => (satelliteKnotIncl p₁).comp (satelliteLinkHom p₁)
  | ⟨0, _⟩, ⟨_ + 2, _⟩ => (satelliteKnotIncl p₁).comp (satelliteCompanionHom p₁)
  | ⟨1, _⟩, ⟨0, _⟩ => satelliteFreeIncl p₂
  | ⟨1, _⟩, ⟨1, _⟩ => (satelliteKnotIncl p₂).comp (satelliteLinkHom p₂)
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => (satelliteKnotIncl p₂).comp (satelliteCompanionHom p₂)
  | ⟨_ + 2, _⟩, ⟨0, _⟩ => MonoidHom.id (FreeGroup (Fin 2))
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => 1
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => 1

/-- The three constituent subgroups generate `SatelliteBarGroup p`. -/
theorem satelliteBarGroup_generated (p : ℕ) :
    (satelliteFreeIncl p).range ⊔
      (((satelliteKnotIncl p).comp (satelliteLinkHom p)).range ⊔
        ((satelliteKnotIncl p).comp (satelliteCompanionHom p)).range) = ⊤ := by
  have h12 : ((satelliteKnotIncl p).comp (satelliteLinkHom p)).range ⊔
      ((satelliteKnotIncl p).comp (satelliteCompanionHom p)).range =
      (satelliteKnotIncl p).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_comp, ← Subgroup.map_sup,
      satelliteLinkHom, satelliteCompanionHom,
      generated LinkGroup.mJ LinkGroup.lJ (companionMeridian p) (companionLongitude p),
      ← MonoidHom.range_eq_map]
  rw [h12, satelliteFreeIncl, satelliteKnotIncl, ← Monoid.Coprod.range_eq,
    MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

/-- **Concrete `BarGroups` for `K(p₁), K(p₂)`** (nodes I.10 and I.12 of `PLAN.md`,
X l.857–888, 926–990, 1117–1152). -/
def satelliteBarGroups (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) : ExoticS4.BarGroups where
  H := handleBarCarrier p₁ p₂
  selfA
    | ⟨0, _⟩ => satelliteSelfA p₁
    | ⟨1, _⟩ => satelliteSelfA p₂
    | ⟨_ + 2, _⟩ => FreeGroup.of 0
  selfB
    | ⟨0, _⟩ => satelliteSelfB p₁
    | ⟨1, _⟩ => satelliteSelfB p₂
    | ⟨_ + 2, _⟩ => FreeGroup.of 1
  ext
    | ⟨0, _⟩ => satelliteExternal p₁
    | ⟨1, _⟩ => satelliteExternal p₂
    | ⟨_ + 2, _⟩ => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
  long
    | ⟨0, _⟩ => satelliteBarLongitude p₁
    | ⟨1, _⟩ => satelliteBarLongitude p₂
    | ⟨_ + 2, _⟩ => 1
  long_comm
    | ⟨0, _⟩ => commute_satelliteBarLongitude p₁
    | ⟨1, _⟩ => commute_satelliteBarLongitude p₂
    | ⟨_ + 2, _⟩ => Commute.one_left _
  piece := handleBarPiece p₁ p₂
  incl := handleBarIncl p₁ p₂
  generated
    | ⟨0, h0⟩ => by
      rw [eq_top_iff]
      refine le_trans (satelliteBarGroup_generated p₁).symm.le ?_
      exact sup_le (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨0, h0⟩ j).range) (0 : Fin 3))
        (sup_le (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨0, h0⟩ j).range) (1 : Fin 3))
          (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨0, h0⟩ j).range) (2 : Fin 3)))
    | ⟨1, h1⟩ => by
      rw [eq_top_iff]
      refine le_trans (satelliteBarGroup_generated p₂).symm.le ?_
      exact sup_le (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨1, h1⟩ j).range) (0 : Fin 3))
        (sup_le (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨1, h1⟩ j).range) (1 : Fin 3))
          (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨1, h1⟩ j).range) (2 : Fin 3)))
    | ⟨n + 2, hn⟩ => by
      rw [eq_top_iff]
      refine le_trans ?_ (le_iSup (fun j ↦ (handleBarIncl p₁ p₂ ⟨n + 2, hn⟩ j).range) (0 : Fin 3))
      rintro x -
      exact ⟨x, rfl⟩
  self_mem
    | ⟨0, _⟩ => ⟨⟨FreeGroup.of 0, rfl⟩, ⟨FreeGroup.of 1, rfl⟩⟩
    | ⟨1, _⟩ => ⟨⟨FreeGroup.of 0, rfl⟩, ⟨FreeGroup.of 1, rfl⟩⟩
    | ⟨_ + 2, _⟩ => ⟨⟨FreeGroup.of 0, rfl⟩, ⟨FreeGroup.of 1, rfl⟩⟩
  meridian_mem
    | ⟨0, _⟩, _ => ⟨LinkGroup.mD, (satelliteSelf_mul_eq_meridian p₁).symm⟩
    | ⟨1, _⟩, _ => ⟨LinkGroup.mD, (satelliteSelf_mul_eq_meridian p₂).symm⟩
    | ⟨n + 2, hn⟩, hi => absurd (Fin.ext (by omega : n + 2 = 2)) hi
  long_mem
    | ⟨0, _⟩, _ => ⟨LinkGroup.lD, rfl⟩
    | ⟨1, _⟩, _ => ⟨LinkGroup.lD, rfl⟩
    | ⟨n + 2, hn⟩, hi => absurd (Fin.ext (by omega : n + 2 = 2)) hi
  gluingMeridian
    | ⟨0, _⟩ => satelliteKnotIncl p₁ (satelliteGluingMeridian p₁)
    | ⟨1, _⟩ => satelliteKnotIncl p₂ (satelliteGluingMeridian p₂)
  gluingMeridian_mem
    | ⟨0, _⟩ => ⟨⟨LinkGroup.lJ, rfl⟩,
        ⟨companionMeridian p₁,
          congrArg (satelliteKnotIncl p₁) (satelliteGluingMeridian_eq_companion p₁).symm⟩⟩
    | ⟨1, _⟩ => ⟨⟨LinkGroup.lJ, rfl⟩,
        ⟨companionMeridian p₂,
          congrArg (satelliteKnotIncl p₂) (satelliteGluingMeridian_eq_companion p₂).symm⟩⟩
  handle_surjective := Function.surjective_id
  normallyGenerated
    | ⟨0, _⟩ => normalClosure_satelliteSelfCircles hp₁
    | ⟨1, _⟩ => normalClosure_satelliteSelfCircles hp₂
    | ⟨_ + 2, _⟩ => normalClosure_productSelfCircles

/-- `satelliteBarGroups` satisfies `KnotBarSphere.companion₁` definitionally. -/
theorem satelliteBarGroups_companion₁ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    Nonempty ((satelliteBarGroups p₁ p₂ hp₁ hp₂).piece 0 2 ≃*
      PresentedGroup
        ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₁)⁻¹} : Set (FreeGroup (Fin 2)))) :=
  ⟨MulEquiv.refl (TorusKnotGroup p₁)⟩

/-- `satelliteBarGroups` satisfies `KnotBarSphere.companion₂` definitionally. -/
theorem satelliteBarGroups_companion₂ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) :
    Nonempty ((satelliteBarGroups p₁ p₂ hp₁ hp₂).piece 1 2 ≃*
      PresentedGroup
        ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₂)⁻¹} : Set (FreeGroup (Fin 2)))) :=
  ⟨MulEquiv.refl (TorusKnotGroup p₂)⟩

end ExoticS4.KnotBar.Satellite
