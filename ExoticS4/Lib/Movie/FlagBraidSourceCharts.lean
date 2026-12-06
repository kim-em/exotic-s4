module

public import ExoticS4.Lib.Movie.FlagQuadrupleGraphDeformation
import ExoticS4.Lib.Movie.ProjectionAtlasAdapters

/-!
# Open source charts for the actual braid graphs

F l.587–601. The implicit braid coordinates of a sheet have inverse
identities as germs on both sides. Restrict them to mutually inverse
open windows, then return to the original manifold chart of that sheet.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Filter Function
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

private theorem exists_open_germ_inverse {f g : ℝ × FlagSourcePlane → ℝ × FlagSourcePlane}
    {x y : ℝ × FlagSourcePlane} {O : Set (ℝ × FlagSourcePlane)} (hO : IsOpen O) (hx : x ∈ O)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiff ℝ ∞ g) (hfx : f x = y)
    (hgf : ∀ᶠ w in 𝓝 x, g (f w) = w) (hfg : ∀ᶠ z in 𝓝 y, f (g z) = z) :
    ∃ C : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane),
      x ∈ C.source ∧ C.source ⊆ O ∧
      (C : (ℝ × FlagSourcePlane) → ℝ × FlagSourcePlane) = f ∧
      (C.symm : (ℝ × FlagSourcePlane) → ℝ × FlagSourcePlane) = g ∧
      ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target := by
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp ((hO.eventually_mem hx).and hgf)
  obtain ⟨V, hV, hVo, hyV⟩ := mem_nhds_iff.mp hfg
  let L := U ∩ f ⁻¹' V
  let R := V ∩ g ⁻¹' U
  have hUO : U ⊆ O := fun z hz => (hU hz).1
  have hfU := (hf.mono hUO).continuousOn
  have hLo : IsOpen L := hfU.isOpen_inter_preimage hUo hVo
  have hRo : IsOpen R := hVo.inter (hUo.preimage hg.continuous)
  let C : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × FlagSourcePlane) := {
    toFun := f
    invFun := g
    source := L
    target := R
    map_source' := fun z hz => ⟨hz.2, show g (f z) ∈ U by rw [(hU hz.1).2]; exact hz.1⟩
    map_target' := fun z hz => ⟨hz.2, show f (g z) ∈ V by rw [hV hz.1]; exact hz.1⟩
    left_inv' := fun z hz => (hU hz.1).2
    right_inv' := fun z hz => hV hz.1
    open_source := hLo
    open_target := hRo
    continuousOn_toFun := hfU.mono inter_subset_left
    continuousOn_invFun := hg.continuous.continuousOn }
  exact ⟨C, ⟨hxU, show f x ∈ V by rw [hfx]; exact hyV⟩, inter_subset_left.trans hUO, rfl, rfl,
    hf.mono (inter_subset_left.trans hUO), hg.contDiffOn⟩

namespace BraidChart

variable {s : ℝ} {p : M} {c : ℝ} (B : BraidChart A s p c)

/-- An open source chart in the original source manifold, centered at the
physical time, height, and braid position (F l.587–601). -/
structure Centered where
  /-- The map from centered graph coordinates to the original source. -/
  chart : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × M)
  zero_mem : 0 ∈ chart.source
  center : chart 0 = (s, p)
  reads : ∀ z ∈ chart.source, chart z =
    let w := (s, heightAxis c (A.projection s p)) + z
    (w.1, (chartAt FlagSourcePlane p).symm (B.source w))
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × FlagSourcePlane)
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane)) ∞ chart chart.source
  smooth_inv : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
    𝓘(ℝ, ℝ × FlagSourcePlane) ∞ chart.symm chart.target

/-- Construct the centered open chart from the two implicit inverse germs
and the standard coordinates of the original sheet (F l.587–601). -/
theorem exists_centered : Nonempty B.Centered := by
  let Q := chartAt FlagSourcePlane p
  let x : ℝ × FlagSourcePlane := (s, Q p)
  let y : ℝ × FlagSourcePlane := (s, heightAxis c (A.projection s p))
  let O : Set (ℝ × FlagSourcePlane) := univ ×ˢ Q.target
  let G (w : ℝ × FlagSourcePlane) := (w.1, B.source w)
  have hO : IsOpen O := isOpen_univ.prod Q.open_target
  have hx : x ∈ O := ⟨mem_univ _, mem_chart_target _ _⟩
  have hf : ContDiffOn ℝ ∞ (A.readAxis p c) O :=
    contDiffOn_fst.prodMk ((heightAxis c).contDiff.comp_contDiffOn
      (contDiffOn_family_chart A.smooth p).fst)
  have hg : ContDiff ℝ ∞ G := contDiff_fst.prodMk B.smooth
  have hfx : A.readAxis p c x = y := by
    simp only [readAxis, x, y, Q, sourceLift,
      (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _), projection]
  have hgy : G y = x := Prod.ext rfl B.center
  have hgf : ∀ᶠ w in 𝓝 x, G (A.readAxis p c w) = w :=
    B.recovers.mono fun _ h => Prod.ext rfl h
  have hfg : ∀ᶠ z in 𝓝 y, A.readAxis p c (G z) = z := B.reads
  obtain ⟨C, hxC, hCO, hC, hCi, hs, hsi⟩ :=
    exists_open_germ_inverse hO hx hf hg hfx hgf hfg
  let δ : (ℝ × FlagSourcePlane) ≃ₜ (ℝ × FlagSourcePlane) := Homeomorph.addLeft y
  let E := (δ.toOpenPartialHomeomorph.trans C.symm).trans
    ((OpenPartialHomeomorph.refl ℝ).prod Q.symm)
  have hY : y ∈ C.target := hfx ▸ hC ▸ C.map_source hxC
  have hE : 0 ∈ E.source := by
    simpa [E, δ, hCi, hgy, x, Q] using And.intro hY (mem_chart_target FlagSourcePlane p)
  have hdef (z : ℝ × FlagSourcePlane) :
      E z = ((y + z).1, Q.symm (B.source (y + z))) := by
    simp [E, δ, hCi, G]
  have hc : E 0 = (s, p) := by
    rw [hdef]
    simp only [add_zero, y, B.center, Q, (chartAt FlagSourcePlane p).left_inv
      (mem_chart_source _ _)]
  refine ⟨⟨E, hE, hc, fun z _ => hdef z, ?_, ?_⟩⟩
  · have hGchart : ContMDiffOn 𝓘(ℝ, ℝ × FlagSourcePlane)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane)) ∞
          (fun w : ℝ × FlagSourcePlane => (w.1, Q.symm w.2)) O := by
      have hfst : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
          𝓘(ℝ, ℝ) ∞ Prod.fst O := contMDiffOn_fst
      have ht := hfst.prodMk
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, FlagSourcePlane)) (x := p)).comp
          (s := O) contMDiffOn_snd (fun _ hz => hz.2))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at ht
      exact ht
    have hδ : ContDiff ℝ ∞ δ := contDiff_const.add contDiff_id
    have hmid : ContDiffOn ℝ ∞ (C.symm ∘ δ) E.source :=
      hsi.comp hδ.contDiffOn fun _ hz => hz.1.2
    exact hGchart.comp hmid.contMDiffOn fun z hz => hCO (C.map_target hz.1.2)
  · have hchart : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
        𝓘(ℝ, ℝ × FlagSourcePlane) ∞
          (fun w : ℝ × M => (w.1, Q w.2)) (univ ×ˢ Q.source) :=
      ContMDiffOn.prodMk_space contMDiffOn_fst
        ((contMDiffOn_chart (I := 𝓘(ℝ, FlagSourcePlane)) (x := p)).comp
          contMDiffOn_snd fun _ hz => hz.2)
    have hδ : ContDiff ℝ ∞ δ.symm := contDiff_const.add contDiff_id
    have hmid : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
        𝓘(ℝ, ℝ × FlagSourcePlane) ∞
          (fun w : ℝ × M => C (w.1, Q w.2)) E.target :=
      hs.contMDiffOn.comp (hchart.mono fun _ hw => hw.1) fun _ hw => hw.2.1
    have hlast : ContMDiffOn 𝓘(ℝ, ℝ × FlagSourcePlane)
        𝓘(ℝ, ℝ × FlagSourcePlane) ∞ δ.symm univ := hδ.contMDiff.contMDiffOn
    exact hlast.comp hmid (fun _ _ => mem_univ _)

end BraidChart

end ExoticS4.Movie.FlagFamily
