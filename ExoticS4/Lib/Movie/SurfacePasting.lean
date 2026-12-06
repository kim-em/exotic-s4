module

public import ExoticS4.Lib.Movie.GermTransport

/-!
# Full defining germs under relative pasting

F l.596–601 and 698–713. Two local pieces may share a carrier along
a seam. Their other local motion fixes a neighbourhood of that piece
if its closed support is disjoint from the carrier. The two actual
motions then transport the whole pasted germ at once.
-/

@[expose] public section

namespace ExoticS4.SurfaceData

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X]

/-- The carrier and the complete defining maps of a pasted surface.
Equality of defining maps is required near each piece, including the seam. -/
structure Pastes (whole left right : SurfaceData X) : Prop where
  carrier : whole.carrier = left.carrier ∪ right.carrier
  left_defining : whole.f =ᶠ[𝓝ˢ left.carrier] left.f
  right_defining : whole.f =ᶠ[𝓝ˢ right.carrier] right.f

namespace Pastes

variable {S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData X}

/-- Compare the defining map of the whole after transporting one piece.
Both equalities of defining maps are used on neighbourhoods. -/
private theorem pullbackPiece {S₀ T₀ : SurfaceData X} (φ Φ : X ≃ₜ X)
    (hs : S.f =ᶠ[𝓝ˢ S₀.carrier] S₀.f) (ht : T.f =ᶠ[𝓝ˢ T₀.carrier] T₀.f)
    (ht0 : T₀.SameGerm (S₀.map φ.toEquiv))
    (heq : ∀ᶠ x in 𝓝ˢ S₀.carrier, Φ x = φ x) :
    ∀ᶠ x in 𝓝ˢ S₀.carrier, T.f (Φ x) = S.f x := by
  obtain ⟨hc, hp⟩ := (sameGerm_map_iff S₀ T₀ φ).mp ht0
  rw [hc, ← φ.isOpenMap.map_nhdsSet_eq φ.continuous] at ht
  change ∀ᶠ x in 𝓝ˢ S₀.carrier, T.f (φ x) = T₀.f (φ x) at ht
  filter_upwards [hs, ht, hp, heq] with x hsx htx hpx hex
  rw [hex, htx, hpx, ← hsx]

/-- Compose supported local homeomorphisms and transport the entire pasted
surface germ. The two supports can be any closed disjoint sets of the
common ambient space (F l.596–601, 698–713). -/
theorem transport (hS : Pastes S Sₗ Sᵣ) (hT : Pastes T Tₗ Tᵣ)
    (φ ψ : X ≃ₜ X) {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : Disjoint K L)
    (hφ : ∀ x ∉ K, φ x = x) (hψ : ∀ x ∉ L, ψ x = x)
    (hSl : Disjoint Sₗ.carrier L) (hSr : Disjoint Sᵣ.carrier K)
    (hl : Tₗ.SameGerm (Sₗ.map φ.toEquiv)) (hr : Tᵣ.SameGerm (Sᵣ.map ψ.toEquiv)) :
    T.SameGerm (S.map (φ.trans ψ).toEquiv) := by
  have heql (x : X) (hx : x ∉ L) : (φ.trans ψ) x = φ x := by
    apply hψ
    intro hz
    have hfixed : φ (φ x) = φ x :=
      hφ _ (fun hk => Set.disjoint_left.mp hKL hk hz)
    exact hx (φ.injective hfixed ▸ hz)
  have heqr (x : X) (hx : x ∉ K) : (φ.trans ψ) x = ψ x := by
    change ψ (φ x) = ψ x
    rw [hφ x hx]
  have hAl : ∀ᶠ x in 𝓝ˢ Sₗ.carrier, x ∉ L :=
    hL.isOpen_compl.mem_nhdsSet.mpr (Set.disjoint_left.mp hSl)
  have hAr : ∀ᶠ x in 𝓝ˢ Sᵣ.carrier, x ∉ K :=
    hK.isOpen_compl.mem_nhdsSet.mpr (Set.disjoint_left.mp hSr)
  apply (sameGerm_map_iff S T (φ.trans ψ)).mpr
  constructor
  · rw [hS.carrier, hT.carrier, image_union,
      ((sameGerm_map_iff Sₗ Tₗ φ).mp hl).1, ((sameGerm_map_iff Sᵣ Tᵣ ψ).mp hr).1]
    exact congrArg₂ (· ∪ ·)
      (Set.image_congr fun x hx => (heql x (Set.disjoint_left.mp hSl hx)).symm)
      (Set.image_congr fun x hx => (heqr x (Set.disjoint_left.mp hSr hx)).symm)
  · rw [hS.carrier, nhdsSet_union, eventually_sup]
    exact ⟨pullbackPiece φ (φ.trans ψ) hS.left_defining hT.left_defining hl
      (hAl.mono heql), pullbackPiece ψ (φ.trans ψ) hS.right_defining hT.right_defining hr
      (hAr.mono heqr)⟩

end Pastes

end ExoticS4.SurfaceData
