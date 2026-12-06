import ExoticS4.Spikes.SelectedDetectionLinks
import ExoticS4.Paper.Characters.CompanionMatching
import ExoticS4.Paper.Manifold.SatelliteBarGroups
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The two selected satellite representations

The sign on the crossing-circle meridian converts the selected relation at
twist −2p into the companion longitude. Both gluing slopes agree as matrices,
so the representations descend to the marked satellite presentation of X
l.956–961, 1009–1027 and 1377–1384.
-/

namespace ExoticS4.Spikes.U04Periodic

open ExoticS4 Characters DoubleTwist KnotBar.Satellite

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem exists_link_representation {G : Type*} [Group G]
    (u v m : G) (hconj : m * u * m⁻¹ = v) (hcomm : Commute m (w u v)) :
    ∃ f : LinkGroup →* G, f LinkGroup.u = u ∧ f LinkGroup.v = v ∧
      f LinkGroup.mJ = m ∧ f LinkGroup.lJ = w u v := by
  let c := (u⁻¹ * v) ^ 2
  have hw : u * (c * u⁻¹ * c⁻¹) = w u v := by simp only [c, w, pow_two]; group
  have hsec : m * (c * u⁻¹ * c⁻¹) * m⁻¹ = c * v⁻¹ * c⁻¹ := by
    apply mul_left_cancel (a := v)
    calc v * (m * (c * u⁻¹ * c⁻¹) * m⁻¹) = m * (u * (c * u⁻¹ * c⁻¹)) * m⁻¹ := by
           rw [← hconj]; group
         _ = w u v := by rw [hw, hcomm.eq, mul_inv_cancel_right]
         _ = _ := hw.symm.trans (LinkGroup.strand_product_eq u v).symm
  let g : Fin 3 → G := ![u,v,m]
  have hrel : ∀ r ∈ linkRelators, FreeGroup.lift g r = 1 := by
    rintro _ (rfl | rfl)
    · simp [linkRelatorOne, g, hconj]
    · simp only [linkRelatorTwo, linkTwistWord, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change m * (c * u⁻¹ * c⁻¹) * m⁻¹ * (c * v * c⁻¹) = 1
      rw [hsec]
      group
  let f := PresentedGroup.toGroup hrel
  have hu : f LinkGroup.u = u := by simp [f, LinkGroup.u, g]
  have hv : f LinkGroup.v = v := by simp [f, LinkGroup.v, g]
  exact ⟨f, hu, hv, by simp [f, LinkGroup.mJ, g], by
    simp [LinkGroup.lJ_eq_doubleTwist_w, w, hu, hv]⟩


open Matrix

local notation "SL₂" K => Matrix.SpecialLinearGroup (Fin 2) K
local notation "M₂" K => Matrix (Fin 2) (Fin 2) K

/-- The matrices on a concrete satellite extending a prescribed link pair
(X l.956–961, 1377–1384). -/
structure SelectedSatellite {K : Type*} [Field K] (p : ℕ) (u v : SL₂ K) where
  rep : SatelliteKnotGroup p →* SL₂ K
  eigenvalue : K
  primitive : IsPrimitiveRoot (-eigenvalue) p
  link_u : rep (satelliteLinkHom p LinkGroup.u) = u
  link_v : rep (satelliteLinkHom p LinkGroup.v) = v
  crossing : rep (satelliteLinkHom p LinkGroup.mJ) = -((w u v ^ (2 * p))⁻¹)
  meridian : rep (satelliteGluingMeridian p) = w u v
  axis_trace : SL2.tr (rep (satelliteCompanionHom p (companionAxis p))) =
    eigenvalue + eigenvalue⁻¹
  active : ((rep (satelliteCompanionHom p (companionB p)) ^ 2 : SL₂ K) : M₂ K) = -1
  irreducible : ¬ IsReduciblePair
    ((rep (satelliteCompanionHom p (companionAxis p)) : SL₂ K) : M₂ K)
    ((rep (satelliteCompanionHom p (companionB p)) : SL₂ K) : M₂ K)

/-- A selected link pair with transcendental crossing-circle longitude gives an
active satellite at its actual odd prime. The first meridian and both companion
generators are tracked before taking any further conjugates (X l.1377–1384). -/
theorem exists_satellite_of_selected_pair {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra (ZMod 41) K] {p : ℕ} (hp : 1 < p) (hodd : Odd p) [NeZero (p : K)]
    (u v : SL₂ K) (hrel : w u v ^ (-((2 * p : ℕ) : ℤ)) * u *
      (w u v ^ (-((2 * p : ℕ) : ℤ)))⁻¹ = v)
    (htrans : Transcendental (ZMod 41) (SL2.tr (w u v))) :
    Nonempty (SelectedSatellite p u v) := by
  classical
  let W := w u v
  let m : SL₂ K := -((W ^ (2 * p))⁻¹)
  have hconj : m * u * m⁻¹ = v := by
    rw [_root_.zpow_neg, zpow_natCast] at hrel
    simpa [m, W] using hrel
  have hcomm : Commute m W := by
    apply Commute.neg_left
    exact ((Commute.refl W).pow_left (2 * p)).inv_left
  obtain ⟨f, hu, hv, hm, hl⟩ := exists_link_representation u v m hconj hcomm
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
  let z := -ζ
  have hzp : z ^ p = -1 := (hodd.neg_pow ζ).trans (congrArg Neg.neg hζ.pow_eq_one)
  have hz : z ≠ -1 := fun h ↦ hζ.ne_one hp (neg_injective h)
  have hza : IsAlgebraic (ZMod 41) z := IsAlgebraic.of_pow (by omega : 0 < p)
    (hzp ▸ isAlgebraic_one.neg)
  have htr : Transcendental (ZMod 41) (SL2.tr W ^ 2) := htrans.pow (by decide)
  have hr : SL2.tr W ^ 2 ≠ 4 := fun h ↦ htr (h ▸ isAlgebraic_natCast 4)
  have he : SL2.tr W ^ 2 ≠ 2 + (z + z⁻¹) := fun h ↦ htr
    (h ▸ (isAlgebraic_natCast 2).add (hza.add hza.inv))
  obtain ⟨β, hμ, hax, hb, hlong, hirr⟩ :=
    exists_companion_representation_of_regular_meridian hodd hzp hz W hr he
  have hl' : f LinkGroup.lJ = β (KnotBar.Satellite.companionMeridian p) := hl.trans hμ.symm
  have hm' : f LinkGroup.mJ = β (KnotBar.Satellite.companionLongitude p) := hm.trans
    (Subtype.ext (by
      change ((-((W ^ (2 * p))⁻¹) : SL₂ K) : M₂ K) = ↑(β (Characters.companionLongitude p))
      rw [SpecialLinearGroup.coe_neg]
      exact hlong.symm))
  let σ : SatelliteKnotGroup p →* SL₂ K := lift LinkGroup.mJ LinkGroup.lJ _ _ f β hm' hl'
  have hf (x : LinkGroup) : σ (satelliteLinkHom p x) = f x := lift_link _ _ _ _ _ _ _ _ x
  have hβ (x : TorusKnotGroup p) : σ (satelliteCompanionHom p x) = β x :=
    lift_companion _ _ _ _ _ _ _ _ x
  refine ⟨⟨σ, z, by simpa [z] using hζ, (hf _).trans hu, (hf _).trans hv,
    (hf _).trans hm, (hf _).trans hl, ?_, ?_, ?_⟩⟩
  · rw [hβ]; exact hax
  · rw [hβ]; exact hb
  · rw [hβ, hβ]; exact hirr


/-- The knot longitude on the signed presentation is the double-twist longitude
word at the full exponent: the central sign cancels twice (X l.1033–1046). -/
theorem SelectedSatellite.longitude_word {K : Type*} [Field K] {p : ℕ} {u v : SL₂ K}
    (s : SelectedSatellite p u v) :
    s.rep (satelliteLongitude p) =
      w v u ^ (-((2 * p : ℕ) : ℤ)) * w u v ^ (-((2 * p : ℕ) : ℤ)) := by
  rw [longitude_word_eq]
  simp only [satelliteLongitude, LinkGroup.lD, LinkGroup.c, map_mul, map_inv, map_pow,
    s.link_u, s.link_v, s.crossing, _root_.zpow_neg, zpow_natCast, inv_neg, inv_inv,
    neg_mul, mul_neg, neg_neg]

/-- Actual satellite matrices at both selected primes over the same valuation
as the link seeds. The two longitude units are the ratios for the marked knot
meridians and longitudes in these representations (X l.1377–1384, 1507–1511). -/
theorem exists_selected_detection_satellites {K : Type*} [Field K] [Algebra (ZMod 41) K]
    [IsAlgClosed K] {x : Fin 2 → K} (hx : AlgebraicIndependent (ZMod 41) x) :
    ∃ (V : ValuationSubring K) (s : Fin 2 → V)
      (M : SelectedLink V (x 0) (-558094) 22 23) (N : SelectedLink V (x 1) (-40346) 13 23)
      (j : SelectedSatellite 279047 M.u M.v) (j' : SelectedSatellite 20173 N.u N.v)
      (b B : Vˣ), (∀ i, (s i : K) = x i) ∧ IsLocalRing.residue V (s 0) = 32 ∧
        IsLocalRing.residue V (s 1) = 22 ∧ IsLocalRing.residue V b = 16 ∧
        ((b : V) : K) = (SL2.tr (j.rep (satelliteLongitude _)) ^ 2 - 4) /
          (SL2.tr (j.rep (satelliteMeridian _)) ^ 2 - 4) ∧ IsLocalRing.residue V B = 31 ∧
        ((B : V) : K) = (SL2.tr (j'.rep (satelliteLongitude _)) ^ 2 - 4) /
          (SL2.tr (j'.rep (satelliteMeridian _)) ^ 2 - 4) := by
  obtain ⟨V, s, M, N, b, B, hs, hs₀, hs₁, hb, hb', hB, hB'⟩ := exists_selected_detection_links hx
  have hne (a : ℕ) (ha : (a : ZMod 41) ≠ 0) : (a : K) ≠ 0 := by
    simpa only [map_natCast, map_zero] using (algebraMap (ZMod 41) K).injective.ne ha
  have : NeZero (279047 : K) := ⟨hne 279047 (by decide)⟩
  have : NeZero (20173 : K) := ⟨hne 20173 (by decide)⟩
  obtain ⟨j⟩ := exists_satellite_of_selected_pair (p := 279047) (by decide) (by decide) M.u M.v
    M.relator (by rw [M.word_trace]; exact hx.transcendental 0)
  obtain ⟨j'⟩ := exists_satellite_of_selected_pair (p := 20173) (by decide) (by decide) N.u N.v
    N.relator (by rw [N.word_trace]; exact hx.transcendental 1)
  refine ⟨V, s, M, N, j, j', b, B, hs, hs₀, hs₁, hb, ?_, hB, ?_⟩
  · rw [j.longitude_word, satelliteMeridian, j.link_u]
    exact hb'
  · rw [j'.longitude_word, satelliteMeridian, j'.link_u]
    exact hB'

end ExoticS4.Spikes.U04Periodic
