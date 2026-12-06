/-
Matching the radial label collar to a prescribed movie height (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.PoleReading
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Height coordinates on the full labelled collar

A height increasing in the radial direction can replace the radial variable
while keeping the projected sphere coordinate. If the boundary link is at
the prescribed height, the exterior over that link is an actual half-product.
The normal equation agrees on the entire padded coordinate domain.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped Manifold ContDiff

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_radialHeightCoordinates {U J : Set _} {h : E3 × ℝ → ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hconvex : Convex ℝ J)
    (hsmooth : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h (U ×ˢ J))
    (hpos : ∀ x ∈ U, ∀ r ∈ J, 0 < deriv (fun s => h (x, s)) r) :
    ∃ e : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (E3 × ℝ) (E3 × ℝ) ∞,
      e.source = U ×ˢ J ∧ (∀ z, e z = (z.1, h z)) ∧
      ∀ x ∈ U, StrictMonoOn (fun s => h (x, s)) J := by
  have hmono (x : E3) (hx : x ∈ U) : StrictMonoOn (fun s => h (x, s)) J :=
    strictMonoOn_of_deriv_pos hconvex
      (fun r hr =>
        (differentiableAt_of_deriv_ne_zero (hpos x hx r hr).ne').continuousAt.continuousWithinAt)
      (fun r hr => hpos x hx r (interior_subset hr))
  have hlocal : IsLocalDiffeomorphOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun z => (z.1, h z)) (U ×ˢ J) := by
    intro z
    apply isLocalDiffeomorphAt_fst_prodMk hsmooth (hU.prod hJ) z.property
      BoundarylessManifold.isInteriorPoint (by simp)
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s => h (z.val.1, s)) z.val.2).IsInvertible
    rw [ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl]
    exact fun y => ⟨y / deriv (fun s => h (z.val.1, s)) z.val.2, by
      rw [fderiv_eq_deriv_mul, mul_div_cancel₀ _ (hpos _ z.property.1 _ z.property.2).ne']⟩
  have hinj : InjOn (fun z => (z.1, h z)) (U ×ˢ J) := by
    rintro ⟨x, r⟩ hx ⟨y, s⟩ hy he
    obtain rfl := congrArg Prod.fst he
    exact Prod.ext rfl ((hmono x hx.1).injOn hx.2 hy.2 (congrArg Prod.snd he))
  exact ⟨hlocal.partialDiffeomorphOfInjOn (hU.prod hJ) hinj,
    hlocal.partialDiffeomorphOfInjOn_source (hU.prod hJ) hinj,
    congrFun (hlocal.coe_partialDiffeomorphOfInjOn (hU.prod hJ) hinj), hmono⟩

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The actual chart at the endpoint of the relative motion admits a padded
collar at the prescribed height `a` if the link is placed at that height and the
height increases transversely in the radial direction. On the entire new domain,
including off the sheet, the framed equation is the original projected equation.
The dependent tag is transported by the same motion (F l.587–598). -/
theorem RealizesMotion.exists_endpoint_poleCollar_at_height {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (i : Fin F.n) (p : LinkPole (F.link i))
    (height : X → ℝ) (a : ℝ) {O : Set (E3 × ℝ)}
    (hO : IsOpen O) (hCore : p.support ×ˢ ({1} : Set ℝ) ⊆ O)
    (hSmooth : ContDiffOn ℝ ∞ (height ∘ poleProductChart p (G.chart (e i))) O)
    (hPos : ∀ x ∈ p.support,
      0 < fderiv ℝ (height ∘ poleProductChart p (G.chart (e i))) (x, 1) (0, 1))
    (hBoundary : ∀ x ∈ p.support, height (poleProductChart p (G.chart (e i)) (x, 1)) = a) :
    G.tag (e i) = F.tag i ∧
      ∃ (D : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (E3 × ℝ) (E3 × ℝ) ∞)
        (W : Set E3) (I : Set ℝ), IsOpen W ∧ IsOpen I ∧
        p.support ⊆ W ∧ a ∈ I ∧ W ×ˢ I ⊆ D.target ∧
        (∀ x ∈ p.support, D.symm (x, a) = (x, 1)) ∧
        ∀ z ∈ W ×ˢ I,
          let y := poleProductChart p (G.chart (e i)) (D.symm z)
          y = Φ.final (poleProductChart p (F.chart i) (D.symm z)) ∧
            height y = z.2 ∧ G.surface.f y = p.equation z.1 ∧
              (y ∈ G.surface.carrier ↔ z.1 ∈ p.support ∧ a ≤ z.2) ∧
              IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
                (poleProductChart p (G.chart (e i)) ∘ D.symm) z := by
  obtain ⟨hTag, K, hK, hOneK, hCollar⟩ := h.exists_endpoint_poleCollar i p
  let f := height ∘ poleProductChart p (G.chart (e i))
  let Vpos := O ∩ {z | 0 < fderiv ℝ f z (0, 1)}
  have hSlope : ContinuousOn (fun z => fderiv ℝ f z (0, 1)) O :=
    (hSmooth.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hVpos : IsOpen Vpos := hSlope.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨U, L, hU, hL, hSupport, hOneL, hUL⟩ :=
    generalized_tube_lemma p.isCompact_support isCompact_singleton hVpos (fun z hz => by
      obtain ⟨x, r⟩ := z
      obtain rfl : r = 1 := hz.2
      exact ⟨hCore hz, hPos x hz.1⟩)
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.mp hL 1 (hOneL (mem_singleton 1))
  let J := ball (1 : ℝ) ε
  have hOne : 1 ∈ J := mem_ball_self hε
  have hSub : U ×ˢ J ⊆ Vpos := fun _ hz => hUL ⟨hz.1, hεL hz.2⟩
  have hOJ : U ×ˢ J ⊆ O := fun _ hz => (hSub hz).1
  have hSmoothJ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (U ×ˢ J) :=
    contMDiffOn_prod_modelWithCornersSelf_iff.mpr (hSmooth.mono hOJ).contMDiffOn
  have hPosJ (x : E3) (hx : x ∈ U) (r : ℝ) (hr : r ∈ J) :
      0 < deriv (fun s => f (x, s)) r := by
    have hz : (x, r) ∈ Vpos := hSub ⟨hx, hr⟩
    have hd := (hSmooth.contDiffAt (hO.mem_nhds hz.1)).differentiableAt (by simp)
    exact (hasDerivAt_slice_right hd).deriv ▸ hz.2
  obtain ⟨D, hDSource, hD, hMono⟩ :=
    exists_radialHeightCoordinates hU isOpen_ball (convex_ball _ _) hSmoothJ hPosJ
  have hInv (z : E3 × ℝ) (hz : z ∈ D.target) :
      (D.symm z).1 = z.1 ∧ f (D.symm z) = z.2 :=
    Prod.mk.inj ((hD _).symm.trans (D.right_inv hz))
  have hAt (x : E3) (hx : x ∈ p.support) : D (x, 1) = (x, a) := by
    simpa only [hD, f, Function.comp_apply] using congrArg (Prod.mk x) (hBoundary x hx)
  have hCut (x : E3) (hx : x ∈ p.support) : D.symm (x, a) = (x, 1) :=
    hAt x hx ▸ D.left_inv (hDSource.symm ▸ ⟨hSupport hx, hOne⟩)
  let regular := {z | IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
    (poleProductChart p (G.chart (e i))) z}
  have hRegular : IsOpen regular := isOpen_iff_mem_nhds.mpr fun _ hz => hz.eventually
  let V := D.target ∩ D.symm ⁻¹' ((univ ×ˢ K) ∩ regular)
  have hV : IsOpen V :=
    D.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage D.open_target
      ((isOpen_univ.prod hK).inter hRegular)
  obtain ⟨W, I, hW, hI, hKW, hAI, hWI⟩ := generalized_tube_lemma
    p.isCompact_support isCompact_singleton hV (fun z hz => by
      obtain ⟨x, t⟩ := z
      obtain rfl : t = a := hz.2
      exact ⟨hAt x hz.1 ▸ D.map_source (hDSource.symm ▸ ⟨hSupport hz.1, hOne⟩),
        ⟨⟨mem_univ _, hCut x hz.1 ▸ hOneK⟩,
          hCut x hz.1 ▸ isLocalDiffeomorphAt_poleProductChart p (G.isBallChart (e i)) x⟩⟩)
  refine ⟨hTag, D, W, I, hW, hI, hKW, hAI (mem_singleton a), fun _ hz => (hWI hz).1,
    hCut, fun z hz => ?_⟩
  have hTarget := (hWI hz).1
  have hSource : D.symm z ∈ U ×ˢ J := hDSource ▸ D.map_target hTarget
  obtain ⟨hx, ht⟩ := hInv z hTarget
  have hData := hCollar (D.symm z).1 (D.symm z).2 (hWI hz).2.1.2
  have hLocal : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (poleProductChart p (G.chart (e i))) (D.symm z) := (hWI hz).2.2
  have hOut (hs : (D.symm z).1 ∈ p.support) :
      1 ≤ (D.symm z).2 ↔ a ≤ z.2 := by
    have hBoundary' : f ((D.symm z).1, 1) = a := hBoundary _ hs
    have hle : 1 ≤ (D.symm z).2 ↔ f ((D.symm z).1, 1) ≤ f (D.symm z) :=
      ((hMono _ hSource.1).le_iff_le hOne hSource.2).symm
    exact hle.trans (by rw [hBoundary', ht])
  refine ⟨hData.1, ht, hData.2.1.trans (congrArg p.equation hx), ?_,
    (D.symm.isLocalDiffeomorphAt _ _ _ hTarget).comp (hg := hLocal)⟩
  constructor
  · intro hy
    have hr : 1 ≤ (D.symm z).2 := by
      by_contra! hlt
      apply Set.disjoint_left.mp G.isFramedSurface.disjoint hy
      refine mem_iUnion.mpr ⟨e i, _, ?_, rfl⟩
      simpa [polar_apply, norm_smul, Real.exp_lt_one_iff] using hlt
    have hs := (hData.2.2 hr).mp hy
    exact ⟨hx ▸ hs, (hOut hs).mp hr⟩
  · rintro ⟨hs, ha⟩
    exact (hData.2.2 ((hOut (hx.symm ▸ hs)).mpr ha)).mpr (hx.symm ▸ hs)

end ExoticS4.Movie
