/- Framed tubes on spherical link components (F l.590–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SphericalLinkCircles
public import ExoticS4.Lib.Movie.FramedTube
public import ExoticS4.Lib.Movie.SmoothLinkPolygons
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Component tubes retaining the full original normal equation

The inverse tube has the original normal equation as its second coordinate on
its whole open domain. These are smooth tubes on the original circles, before
any smoothing of the inscribed polygonal link.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalLinkCircles

open Set Filter Function TauCeti Topology
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- Smooth coordinates on a component neighbourhood, with smooth inverse and
the full original normal equation as the ordered transverse coordinate.
F l.590–598, 1272–1283. -/
theorem exists_componentCoordinates (i : Fin (count L)) {U : Set E3} (hU : IsOpen U)
    (hsub : Set.range (projected L p i) ⊆ U) :
    ∃ Ψ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, E2)) (𝓡 3)
        (Circle × E2) E3 ∞,
      (∀ z, (z, (0 : E2)) ∈ Ψ.source) ∧ Ψ.target ⊆ U ∧
      (∀ z, Ψ (z, 0) = projected L p i z) ∧
      ∀ w ∈ Ψ.source, p.equation (Ψ w) = w.2 := by
  obtain ⟨A, hA, hconeA, hsmooth⟩ := eventually_nhdsSet_iff_exists.mp L.smooth
  let W : TopologicalSpace.Opens E3 :=
    ⟨(p.lift ⁻¹' A) ∩ U, (hA.preimage p.contDiff_lift.continuous).inter hU⟩
  have hqW (z : Circle) : projected L p i z ∈ W :=
    ⟨hconeA (projected_mem L p i z).1, hsub (mem_range_self z)⟩
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, E2) ∞ (fun y : W => p.equation y) := by
    refine (show ContMDiffOn (𝓡 3) 𝓘(ℝ, E2) ∞ p.equation W from ?_).comp_contMDiff
      contMDiff_subtypeVal (fun y => y.property)
    exact fun y hy => ((hsmooth (p.lift y) hy.1).comp y
      p.contDiff_lift.contDiffAt).contMDiffAt.contMDiffWithinAt
  obtain ⟨Z, hZ, Φ, hsource, htarget, hnormal, hcore⟩ := exists_framedTube
    ((isSmoothEmbedding_projected L p i).codRestrict W hqW) hN
    (fun z => congrFun (equation_comp_projected L p i) z)
    (fun z => IsRegularPoint.comp (f := p.equation) (g := Subtype.val)
      (isRegularPoint_iff_surjective_fderiv.mpr (surjective_framingDerivative L p i z))
      (isRegularPoint_subtype_val _))
    (by simp)
  let Ψ := Φ.symm.trans ((PartialDiffeomorph.subtypeVal (𝓡 3) ∞ Z
    ⟨Φ.symm (1, 0)⟩).trans (PartialDiffeomorph.subtypeVal (𝓡 3) ∞ W
      ⟨(Φ.symm (1, 0)).val⟩))
  have hdom : Ψ.source = Φ.target := by
    simp [Ψ]
  have hfun (w : Circle × E2) : Ψ w = (Φ.symm w).val.val := by
    simp [Ψ]
  refine ⟨Ψ, fun z => hdom ▸ htarget z, ?_,
    fun z => (hfun (z, 0)).trans (congrArg Subtype.val (hcore z)),
    fun w hw => (congrArg p.equation (hfun w)).trans (hnormal w (hdom ▸ hw))⟩
  intro x hx
  have hxW : x ∈ (W : Set E3) := by
    simpa only [PartialDiffeomorph.subtypeVal_target] using
      (show x ∈ (PartialDiffeomorph.subtypeVal (𝓡 3) ∞ W
        ⟨(Φ.symm (1, 0)).val⟩).target from hx.1.1)
  exact hxW.2

/-- Construct a smooth normal tube around one actual component inside any
prescribed open neighbourhood. The entire original equation, rather than only
its derivative at sampled vertices, is the transverse coordinate.
F l.590–598, 1272–1283. -/
theorem exists_componentTube (i : Fin (count L)) {U : Set E3} (hU : IsOpen U)
    (hsub : Set.range (projected L p i) ⊆ U) :
    ∃ O : TopologicalSpace.Opens (Circle × E2), ∃ τ : Circle × E2 → E3,
      (∀ z, (z, (0 : E2)) ∈ O) ∧
      ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, E2)) (𝓡 3) ∞ τ O ∧
      InjOn τ O ∧ IsOpen (τ '' O) ∧
      (∀ z, τ (z, 0) = projected L p i z) ∧
      ∀ w ∈ O, τ w ∈ U ∧ p.equation (τ w) = w.2 := by
  obtain ⟨Ψ, hsource, htarget, hcore, hnormal⟩ := exists_componentCoordinates L p i hU hsub
  exact ⟨⟨Ψ.source, Ψ.open_source⟩, Ψ, hsource, Ψ.contMDiffOn, Ψ.injOn,
    Ψ.image_source_eq_target ▸ Ψ.open_target, hcore,
    fun w hw => ⟨htarget (Ψ.map_source hw), hnormal w hw⟩⟩

/-- All component coordinate maps can be chosen with disjoint ambient targets.
The smooth inverse and full normal equation are retained (F l.1272–1283). -/
theorem exists_disjoint_componentCoordinates :
    ∃ Ψ : Fin (count L) → PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, E2)) (𝓡 3)
        (Circle × E2) E3 ∞,
      (∀ i, (∀ z, (z, (0 : E2)) ∈ (Ψ i).source) ∧
        (∀ z, Ψ i (z, 0) = projected L p i z) ∧
        ∀ w ∈ (Ψ i).source, p.equation (Ψ i w) = w.2) ∧
      Pairwise (fun i j => Disjoint (Ψ i).target (Ψ j).target) := by
  obtain ⟨U, hU, hdisj⟩ := SmoothLinkPolygons.exists_disjoint_open (poleSmoothLink L p)
  have hsub (i : Fin (count L)) : Set.range (projected L p i) ⊆ U i :=
    fun x ⟨z, hz⟩ => (hU i).2 ⟨z, (poleSmoothLink_apply L p i z).trans hz⟩
  choose Ψ hΨ using fun i => exists_componentCoordinates L p i (hU i).1 (hsub i)
  exact ⟨Ψ, fun i => ⟨(hΨ i).1, (hΨ i).2.2.1, (hΨ i).2.2.2⟩,
    fun i j hij => (hdisj hij).mono (hΨ i).2.1 (hΨ j).2.1⟩

/-- Construct disjoint tubes retaining the original equation for all actual components.
Empty links require no exceptional tube or nonemptiness assumption.
F l.590–598, 1189–1195, 1272–1283. -/
theorem exists_disjoint_componentTubes :
    ∃ O : Fin (count L) → TopologicalSpace.Opens (Circle × E2),
    ∃ τ : Fin (count L) → Circle × E2 → E3,
      (∀ i, (∀ z, (z, (0 : E2)) ∈ O i) ∧
        ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, E2)) (𝓡 3) ∞ (τ i) (O i) ∧
        InjOn (τ i) (O i) ∧ IsOpen (τ i '' O i) ∧
        (∀ z, τ i (z, 0) = projected L p i z) ∧
        ∀ w ∈ O i, p.equation (τ i w) = w.2) ∧
      Pairwise (fun i j => Disjoint (τ i '' O i) (τ j '' O j)) := by
  obtain ⟨U, hU, hdisj⟩ := SmoothLinkPolygons.exists_disjoint_open (poleSmoothLink L p)
  have hsub (i : Fin (count L)) : Set.range (projected L p i) ⊆ U i := by
    exact fun x ⟨z, hz⟩ => (hU i).2
      ⟨z, (poleSmoothLink_apply L p i z).trans hz⟩
  choose O τ hτ using fun i => exists_componentTube L p i (hU i).1 (hsub i)
  refine ⟨O, τ, ?_, ?_⟩
  · exact fun i => ⟨(hτ i).1, (hτ i).2.1, (hτ i).2.2.1, (hτ i).2.2.2.1,
      (hτ i).2.2.2.2.1, fun w hw => ((hτ i).2.2.2.2.2 w hw).2⟩
  · exact fun i j hij => (hdisj hij).mono
      (fun _ ⟨w, hw, heq⟩ => heq ▸ ((hτ i).2.2.2.2.2 w hw).1)
      (fun _ ⟨w, hw, heq⟩ => heq ▸ ((hτ j).2.2.2.2.2 w hw).1)

/-- Arbitrarily fine inscribed links admit a simultaneous ambient comparison
supported in disjoint tubes carrying the original smooth normal equation.
The polygons themselves are not asserted to be smooth normal graphs.
F l.582–598, 1189–1195, 1272–1283. -/
theorem exists_inscribed_in_componentTubes (N : ℕ) :
    ∃ O : Fin (count L) → TopologicalSpace.Opens (Circle × E2),
    ∃ τ : Fin (count L) → Circle × E2 → E3,
      (∀ i, (∀ z, (z, (0 : E2)) ∈ O i) ∧
        ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, E2)) (𝓡 3) ∞ (τ i) (O i) ∧
        InjOn (τ i) (O i) ∧ IsOpen (τ i '' O i) ∧
        (∀ z, τ i (z, 0) = projected L p i z) ∧
        ∀ w ∈ O i, p.equation (τ i w) = w.2) ∧
      Pairwise (fun i j => Disjoint (τ i '' O i) (τ j '' O j)) ∧
      ∃ m : ℕ, N ≤ m ∧ 0 < m ∧
        (∀ i, ((SmoothLinkPolygons.family (poleSmoothLink L p) m).component i).IsSimple ℝ) ∧
        (∀ i, ((SmoothLinkPolygons.family (poleSmoothLink L p) m).component i).boundary ℝ ⊆
          τ i '' O i) ∧
        ∃ Φ : AmbientIsotopy E3,
          (∀ i, Φ.final '' Set.range (poleSmoothLink L p i) =
            ((SmoothLinkPolygons.family (poleSmoothLink L p) m).component i).boundary ℝ) ∧
          ∀ t x, (∀ i, x ∉ τ i '' O i) → Φ.toContinuousMap (t, x) = x := by
  obtain ⟨O, τ, hτ, hdisj⟩ := exists_disjoint_componentTubes L p
  have hsub (i : Fin (count L)) : Set.range (poleSmoothLink L p i) ⊆ τ i '' O i :=
    fun x ⟨z, hz⟩ => ⟨(z, 0), (hτ i).1 z,
      ((hτ i).2.2.2.2.1 z).trans ((poleSmoothLink_apply L p i z).symm.trans hz)⟩
  obtain ⟨m, hm, hpos, hsimple, -, hmsub, Φ, hΦ, hfix⟩ :=
    SmoothLinkPolygons.exists_inscribed (poleSmoothLink L p) N (fun i => τ i '' O i)
      (fun i => (hτ i).2.2.2.1) hsub
  exact ⟨O, τ, hτ, hdisj, m, hm, hpos, hsimple, hmsub, Φ, hΦ, hfix⟩

end ExoticS4.Movie.SphericalLinkCircles
