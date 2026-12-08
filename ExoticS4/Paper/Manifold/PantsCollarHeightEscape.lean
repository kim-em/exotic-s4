import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# Escape to positive height in a marked bar

The positive end leaves the compact core. On a bar with closed positive
rays, points whose collar height diverges have no limit in the bar
(X l.618–623, 692–711).
-/

set_option autoImplicit false

open Set Filter Topology

namespace ExoticS4.KnotBar.BarPantsCollar

/-- A divergent native height escapes both the compact bar core and its
entire ambient bar, on either pants component and for every shear. -/
theorem escape_of_height {ι : Type*} {l : Filter ι} [NeBot l]
    (H : KnotBarPiece) (hH : H.space.IsClosedRays) (k : Fin 2) (p : ι → Domain) (a b : ℤ)
    (ht : Tendsto (fun i ↦ (p i).2.2) l atTop) :
    let q := fun i ↦ collar H k a b (p i)
    (∀ᶠ i in l, (q i).2 ∉ H.space.core) ∧ ∀ y, ¬ Tendsto q l (𝓝 y) := by
  let q := fun i ↦ collar H k a b (p i)
  constructor
  · filter_upwards [(tendsto_atTop.mp ht) 2] with i hi
    intro hm
    exact Set.disjoint_left.mp H.space.core_disjoint_tail hm
      ⟨((H.space.boundary.pantsChart k).symm (p i).2.1, (p i).2.2), by change 1 < (p i).2.2; linarith, rfl⟩
  · intro y hy
    have hπ : Tendsto (fun i ↦ (q i).2) l (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp hy
    have hr (R : ℝ) (hR : 0 ≤ R) : y.2 ∈ H.space.collar '' {z | R ≤ z.2} := by
      apply (hH R hR).mem_of_tendsto hπ
      filter_upwards [tendsto_atTop.mp ht R] with i hi
      exact ⟨((H.space.boundary.pantsChart k).symm (p i).2.1, (p i).2.2), hi, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hr 0 le_rfl
    obtain ⟨w, hw, hwy⟩ := hr (z.2 + 1) (by change 0 ≤ z.2 at hz; linarith)
    have he := H.space.collar.injOn (H.space.collar_source.symm ▸ mem_univ z)
      (H.space.collar_source.symm ▸ mem_univ w) (hzy.trans hwy.symm)
    change z.2 + 1 ≤ w.2 at hw
    linarith [congrArg Prod.snd he]

end ExoticS4.KnotBar.BarPantsCollar
