import ExoticS4.Paper.PageEstimate.ResidueModule
import ExoticS4.Paper.NeutralSewing.AppendedHom
import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-!
# The first Tor group as an obstruction to the residue-field test

For a right module `M` and a left module `L` over a dg category, the bar-length filtration of
`M ⊗^L L` has first page the cohomology of the layers, with differential `barPageOneD`
induced by the bar faces, and second page `barPageTwo M L n`: over a field this is
`Tor_n^{H(C)}(H(M), H(L))`.

* `barPageTwoClass_one_eq_zero`: the edge at length one. If `M ⊗^L L` has no cohomology in
  bidegree `(h, q)` and no layer of length at least three has chains of bidegree
  `(h - 1, q)`, then the second page at length one vanishes in bidegree `(h, q)`. The second
  hypothesis removes the higher differentials into the term `Tor_1`: they start from
  `Tor_{r+1}`, `r ≥ 2`.
* `ResidueTorOne ε L`: "`Tor_1 (κ, H L)` vanishes in bidegree `(-1, 0)`", for an
  augmentation `ε` and a left module `L`. In the layer of length one this is internal
  bidegree `(0, 0)`: the first Tor group of `H^{0,0} L` against `κ` over `H^{0,0}`.
* `residueTorOne_of_nonpositive`: if neither the dg category nor `L` has chains in positive
  homological degree, then the residue-field test for `L` in bidegree `(-1, 0)` implies
  `ResidueTorOne ε L`. So over nonpositive models a nonzero first Tor group refutes the test.

The chain condition on `L` cannot be dropped: see
`blueprint/spikes/X-empty-filling-of-O.md`, Section 6.
-/

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- A homogeneous chain of the bar construction has length at most `n` when the longer
layers have no chains of its bidegree. -/
theorem mem_barLength_of_layers_eq_bot (n : ℕ) {h q : ℤ}
    (hlayers : ∀ s, n < s → (barLayer M L s).deg h q = ⊥)
    {y : (barTensor M L).V} (hy : y ∈ (barTensor M L).deg h q) : y ∈ barLength M L n := by
  obtain ⟨N, hN⟩ := barLength_exhaustive M L y
  induction N with
  | zero => exact barLength_mono M L (Nat.zero_le n) hN
  | succ N ih =>
    by_cases hn : N + 1 ≤ n
    · exact barLength_mono M L hn hN
    · have htop : barLayerProj M L (N + 1) y = 0 := by
        have h1 := barLayerProj_mem M L (N + 1) hy
        rwa [hlayers (N + 1) (by omega), Submodule.mem_bot] at h1
      have h2 := barLength_lower_of_top_zero M L (N + 1) hN htop
      rw [barLengthBelow_succ] at h2
      exact ih h2

/-- **The edge of the bar-length filtration at length one.** If the total complex has no
cohomology in bidegree `(h, q)`, and the layers of length at least three have no chains of
bidegree `(h - 1, q)`, then every first-page cycle of length one and bidegree `(h, q)` is a
first-page boundary: the second page vanishes there. -/
theorem barPageTwoClass_one_eq_zero {h q : ℤ}
    (hlayers : ∀ s, 2 < s → (barLayer M L s).deg (h - 1) q = ⊥)
    (hH : (barTensor M L).Hdeg h q = ⊥)
    (ξ : barPageOneCycles M L 1) (hξ : ξ.val ∈ (barLayer M L 1).Hdeg h q) :
    barPageTwoClass M L 1 ξ = 0 := by
  obtain ⟨x₁, hx₁, hdeg, hcls⟩ := (barLayer M L 1).exists_cls_of_mem_Hdeg hξ
  have hc : barPageOneD M L 0 ξ.val = 0 := LinearMap.mem_ker.mp ξ.property
  rw [← hcls, barPageOneD_cls, GComplex.cls_eq_zero_iff_exists] at hc
  obtain ⟨u, hu⟩ := hc
  obtain ⟨u₀, hu₀deg, hu₀⟩ := (barLayer M L 0).exists_primitive_of_mem_deg
    (barOuter_deg M L 0 h q x₁ hdeg) u hu
  rw [add_sub_cancel_right] at hu₀deg
  -- the total cocycle with leading term `x₁`
  let x : (barTensor M L).V := barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀
  have hz : (barTensor M L).d x = 0 := by
    change (barTensor M L).d (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = 0
    rw [map_sub, barTensor_d_layerIncl_succ, barTensor_d_layerIncl_zero, hx₁, hu₀, map_zero,
      zero_add, sub_self]
  have hxdeg : x ∈ (barTensor M L).deg h q :=
    Submodule.sub_mem _ (barLayerIncl_mem M L 1 hdeg) (barLayerIncl_mem M L 0 hu₀deg)
  have hzero := GComplex.cls_mem_Hdeg _ hz hxdeg
  rw [hH, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hzero
  obtain ⟨y₀, hy₀⟩ := hzero
  obtain ⟨y, hydeg, hy⟩ := (barTensor M L).exists_primitive_of_mem_deg hxdeg y₀ hy₀
  have hylen : y ∈ barLength M L (1 + 1) :=
    mem_barLength_of_layers_eq_bot M L 2 hlayers hydeg
  have hp1 : barLayerProj M L 1 x = x₁ := by
    change barLayerProj M L 1 (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = x₁
    rw [map_sub, barLayerProj_incl, barLayerProj_incl_ne M L (by decide), sub_zero]
  have hp2 : barLayerProj M L (1 + 1) x = 0 := by
    change barLayerProj M L 2 (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = 0
    rw [map_sub, barLayerProj_incl_ne M L (by decide), barLayerProj_incl_ne M L (by decide),
      sub_zero]
  have h1 := barLayerProj_d_succ M L 1 hylen
  rw [hy, hp1] at h1
  have h2 := barLayerProj_d M L (1 + 1) hylen
  rw [hy, hp2] at h2
  rw [barPageTwoClass_eq_zero_iff]
  refine ⟨(barLayer M L (1 + 1)).cls (barLayerProj M L (1 + 1) y) h2.symm, ?_⟩
  rw [barPageOneD_cls, ← hcls]
  exact (GComplex.cls_eq_of_sub_eq_d _ hx₁ _ (barLayerProj M L 1 y) (by rw [h1]; abel)).symm

end ExoticS4.DGCat

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k} {κ : Type} [Ring κ] [Algebra k κ]

/-- **The first Tor group of `L` against a residue module vanishes in bidegree `(-1, 0)`**:
every cycle of the first page of the bar-length filtration of `κ ⊗^L_C L`, of length one and
total bidegree `(-1, 0)`, is a boundary. The layer of length one is
`κ ⊗ Hom[1] ⊗ L`, so these are classes of `κ ⊗ H^{0,q}(Hom) ⊗ H^{0,-q}(L)`. -/
def ResidueTorOne (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule) : Prop :=
  ∀ ξ : barPageOneCycles ε.residueModule L 1,
    ξ.val ∈ (barLayer ε.residueModule L 1).Hdeg (-1) 0 →
      barPageTwoClass ε.residueModule L 1 ξ = 0

/-- **Over nonpositive models the residue-field test implies the vanishing of the first Tor
group.** If the dg category and the left module `L` have no chains in positive homological
degree, and `κ ⊗^L_C L` has no cohomology in bidegree `(-1, 0)`, then `ResidueTorOne ε L`.
The layers of length `s` are in `h ≤ -s`, so a primitive of bidegree `(-2, 0)` has length at
most two. -/
theorem residueTorOne_of_nonpositive (hC : C.NonpositiveHomological) (L : C.LeftModule)
    (hL : ∀ c h q, 0 < h → (L.obj c).deg h q = ⊥) (ε : DGFunctor C (ofAlgebra κ))
    (hT : (barTensor ε.residueModule L).Hdeg (-1) 0 = ⊥) : ResidueTorOne ε L :=
  fun ξ hξ => barPageTwoClass_one_eq_zero ε.residueModule L
    (fun s hs => MarkedExcision.HomReading.pageLayer_deg_eq_bot ε.residueModule L
      (fun _ h q hh => eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).mpr
        (GComplex.eq_zero_of_mem_ofModule_deg κ (by omega) hx))
      hL hC s (-1 - 1) 0 (by omega)) hT ξ hξ

/-- The same with the whole residue-field test as hypothesis. -/
theorem residueTorOne_of_cohGE (hC : C.NonpositiveHomological) (L : C.LeftModule)
    (hL : ∀ c h q, 0 < h → (L.obj c).deg h q = ⊥) (ε : DGFunctor C (ofAlgebra κ))
    (hT : (barTensor ε.residueModule L).CohGE 0) : ResidueTorOne ε L :=
  residueTorOne_of_nonpositive hC L hL ε
    (eq_bot_iff.mpr ((GComplex.Hdeg_le_Hδ _ (by norm_num)).trans_eq (hT (-1) (by norm_num))))

end ExoticS4.DGCat
