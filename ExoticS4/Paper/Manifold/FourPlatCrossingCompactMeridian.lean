import ExoticS4.Paper.Manifold.FourPlatExteriorMarking
import ExoticS4.Paper.Manifold.FourPlatLowerCaps

/-!
# A common compact-exterior marking for the crossing torus

Shrinking the plotted torus into the actual crossing tube and expanding in the
tube coordinates gives one basepoint path for both disk loops (X l.947–958).
-/

open TauCeti Metric Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private def plottedTube : C(ℝ × (Circle × Circle), AmbientSphere) :=
  ⟨fun p ↦ chart (crossingNormalCoord p.1 p.2),
    chart_embedding.contMDiff.continuous.comp crossingNormalCoord_continuous⟩

private def plottedAxis : C(Circle × Circle, Circle) :=
  rotateCrossingParameter.comp ContinuousMap.snd

private theorem plottedTube_zero (q : Circle × Circle) :
    plottedTube (0, q) = link 1 (plottedAxis q) := by
  change chart (crossingNormalCoord 0 q) = chart (crossing (plottedAxis q))
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp [Circle.coe_exp]
  simp [crossingNormalCoord, crossing, plottedAxis, rotateCrossingParameter, hi]

private abbrev EntersTube (r : ℝ) :=
  ∀ s ∈ Icc 0 r, ∀ q : Circle × Circle,
    plottedTube (s, q) ∈ crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}

private theorem plottedTube_near :
    ∃ r ∈ Ioc (0 : ℝ) 1, EntersTube r := by
  let U : Set AmbientSphere := crossingTube '' {p | ‖(p.1 : ℂ)‖ < 1}
  have hU : IsOpen U := crossingTube_isNeighborhood.isOpen_image
  have h₀ : ({0} : Set ℝ) ×ˢ (univ : Set (Circle × Circle)) ⊆ plottedTube ⁻¹' U := by
    rintro ⟨s, q⟩ ⟨hs, -⟩
    have he : s = 0 := hs
    subst s
    change plottedTube (0, q) ∈ U
    rw [plottedTube_zero]
    exact crossingTube_isNeighborhood.range_subset_image (mem_range_self _)
  obtain ⟨A, B, hA, _, h1, hTorus, hab⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hU.preimage plottedTube.continuous) h₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA 0 (h1 (mem_singleton 0))
  let r := min δ 1 / 2
  have hr : 0 < r := half_pos (lt_min hδ zero_lt_one)
  have hrd : r < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have hr1 : r < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  refine ⟨r, ⟨hr, hr1.le⟩, fun s hs q ↦ hab ⟨hball ?_, hTorus (mem_univ q)⟩⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact hs.2.trans_lt hrd

private def plottedRead (r : ℝ) (h : EntersTube r) :
    C(Icc 0 r × (Circle × Circle), SolidTorus) :=
  let e := crossingTube_isNeighborhood.isEmbedding.toHomeomorph
  e.symm.toContinuousMap.comp ⟨fun p ↦ ⟨plottedTube (p.1.val, p.2),
    image_subset_range _ _ (h p.1.val p.1.property p.2)⟩,
    (plottedTube.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩

private theorem crossingTube_plottedRead (r : ℝ) (h : EntersTube r)
    (p : Icc 0 r × (Circle × Circle)) :
    crossingTube (plottedRead r h p) = plottedTube (p.1.val, p.2) :=
  congrArg Subtype.val (crossingTube_isNeighborhood.isEmbedding.toHomeomorph
    |>.apply_symm_apply ⟨plottedTube (p.1.val, p.2),
      image_subset_range _ _ (h p.1.val p.1.property p.2)⟩)

private def plottedTorusAt (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    C(Circle × Circle, LinkComplement) :=
  ⟨fun q ↦ ⟨plottedTube (r, q), crossingNormalCoord_mem ⟨r, hr.1.le, hr.2⟩ hr.1 q⟩,
    (plottedTube.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private def plottedShrink (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    crossingPeripheralTorus.Homotopy (plottedTorusAt r hr) := by
  let f (t : I) := 1 - (t : ℝ) * (1 - r)
  have hf (t : I) : f t ∈ Ioc (0 : ℝ) 1 := by
    have h₀ := mul_nonneg t.property.1 (sub_nonneg.mpr hr.2)
    have h₁ := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr hr.2)
    exact ⟨by dsimp [f]; linarith [hr.1], by dsimp [f]; linarith⟩
  let F : C(I × (Circle × Circle), LinkComplement) :=
    ⟨fun p ↦ ⟨plottedTube (f p.1, p.2),
      crossingNormalCoord_mem ⟨f p.1, (hf p.1).1.le, (hf p.1).2⟩ (hf p.1).1 p.2⟩,
      (plottedTube.continuous.comp ((show Continuous f by dsimp [f]; fun_prop).comp
        continuous_fst |>.prodMk continuous_snd)).subtype_mk _⟩
  refine ⟨F, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    change plottedTube (f 0, q) = plottedTube (1, q)
    rw [show f 0 = 1 by simp [f]]
  · intro q
    apply Subtype.ext
    change plottedTube (f 1, q) = plottedTube (r, q)
    rw [show f 1 = r by simp [f]]

private def plottedTorusRead (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (h : EntersTube r) :
    C(Circle × Circle, SolidTorus) :=
  (plottedRead r h).comp ⟨fun q ↦ (⟨r, hr.1.le, le_rfl⟩, q),
    continuous_const.prodMk continuous_id⟩

private theorem plottedTorusRead_ne_zero (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1)
    (h : EntersTube r) (q : Circle × Circle) : (plottedTorusRead r hr h q).1.val ≠ 0 := by
  intro hn
  have he : plottedTorusRead r hr h q = (0, (plottedTorusRead r hr h q).2) := by
    exact Prod.ext (Subtype.ext hn) rfl
  have ht := crossingTube_plottedRead r h (⟨r, hr.1.le, le_rfl⟩, q)
  change crossingTube (plottedTorusRead r hr h q) = (plottedTorusAt r hr q).val at ht
  rw [he, crossingTube_isNeighborhood.apply_zero] at ht
  exact (plottedTorusAt r hr q).property <|
    mem_iUnion.mpr ⟨1, _, ht⟩

private theorem plottedTorusRead_axis (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) (h : EntersTube r) :
    (ContinuousMap.snd.comp (plottedTorusRead r hr h)).Homotopic plottedAxis := by
  let f (t : I) : Icc 0 r := ⟨(1 - (t : ℝ)) * r,
    mul_nonneg (sub_nonneg.mpr t.property.2) hr.1.le,
    by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (sub_le_self 1 t.property.1) hr.1.le)⟩
  let F : C(I × (Circle × Circle), Circle) :=
    (ContinuousMap.snd.comp (plottedRead r h)).comp ⟨fun p ↦ (f p.1, p.2),
      ((show Continuous f from Continuous.subtype_mk (by fun_prop) _).comp
        continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨F, ?_, ?_⟩⟩
  · intro q
    change (plottedRead r h (f 0, q)).2 = (plottedRead r h (⟨r, hr.1.le, le_rfl⟩, q)).2
    rw [show f 0 = ⟨r, hr.1.le, le_rfl⟩ by apply Subtype.ext; simp [f]]
  · intro q
    change (plottedRead r h (f 1, q)).2 = plottedAxis q
    have he : plottedRead r h (f 1, q) = (0, plottedAxis q) := by
      apply crossingTube_isNeighborhood.isEmbedding.injective
      rw [crossingTube_plottedRead, crossingTube_isNeighborhood.apply_zero]
      exact (congrArg (fun s : ℝ ↦ plottedTube (s, q)) (by simp [f])).trans (plottedTube_zero q)
    exact congrArg Prod.snd he

private abbrev boundaryIncluded : C(Circle × Circle, LinkComplement) :=
  exteriorInComplement.comp (boundaryMap 1)

/-- The plotted torus reaches the actual compact boundary by a single homotopy.
The axial component of its endpoint is homotopic to the original axial coordinate
with the rotation to the upper mark (X, lines 947–958). -/
private theorem crossingPeripheralTorus_to_boundary :
    ∃ g : C(Circle × Circle, Circle × Circle),
      crossingPeripheralTorus.Homotopic (boundaryIncluded.comp g) ∧
        (ContinuousMap.snd.comp g).Homotopic plottedAxis := by
  obtain ⟨r, hr, h⟩ := plottedTube_near
  let q := plottedTorusRead r hr h
  let g := crossingTubeBoundaryCoordinates q (plottedTorusRead_ne_zero r hr h)
  have hs : crossingPeripheralTorus.Homotopic (plottedTorusAt r hr) :=
    ⟨plottedShrink r hr⟩
  refine ⟨g, hs.trans ?_, plottedTorusRead_axis r hr h⟩
  exact crossingTube_expand_to_boundary (plottedTorusAt r hr) q
    (fun z ↦ crossingTube_plottedRead r h (⟨r, hr.1.le, le_rfl⟩, z)) _

private abbrev plottedMeridian : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  Circle.expLoop.prod (Path.refl 1)

private abbrev plottedLongitude : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
  (Path.refl 1).prod Circle.expLoop

private theorem degree_map_of_homotopic {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Path x x) {f g : C(X, Circle)} (h : f.Homotopic g) :
    Circle.degree (γ.map f.continuous) = Circle.degree (γ.map g.continuous) := by
  let H := h.some
  apply Circle.degree_eq_of_homotopy _ _
    ⟨fun p ↦ H (p.1, γ p.2), H.continuous.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd))⟩
  · exact fun t ↦ H.map_zero_left _
  · exact fun t ↦ H.map_one_left _
  · intro t
    exact congrArg (fun u ↦ H (t, u)) (γ.source.trans γ.target.symm)

private theorem boundaryAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis)
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    Circle.degree ((γ.map g.continuous).map continuous_snd) =
      Circle.degree (γ.map continuous_snd) := by
  change Circle.degree ((γ.map g.continuous).map continuous_snd) =
    Circle.degree (γ.map (ContinuousMap.snd : C(Circle × Circle, Circle)).continuous)
  calc
    _ = Circle.degree (γ.map (ContinuousMap.snd.comp g).continuous) :=
      Circle.degree_congr _ _ (fun _ ↦ rfl)
    _ = _ := degree_map_of_homotopic γ
      (h.trans (rotateCrossingParameter_homotopic.comp (.refl ContinuousMap.snd)))

private theorem boundaryMeridianAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis) :
    Circle.degree ((plottedMeridian.map g.continuous).map continuous_snd) = 0 := by
  rw [boundaryAxialDegree h]
  exact (Circle.degree_congr _ (Path.refl (1 : Circle)) (fun _ ↦ rfl)).trans
    (Circle.degree_refl _)

private theorem boundaryLongitudeAxialDegree {g : C(Circle × Circle, Circle × Circle)}
    (h : (ContinuousMap.snd.comp g).Homotopic plottedAxis) :
    Circle.degree ((plottedLongitude.map g.continuous).map continuous_snd) = 1 := by
  rw [boundaryAxialDegree h]
  exact (Circle.degree_congr _ Circle.expLoop (fun _ ↦ rfl)).trans Circle.degree_expLoop

private def commonBoundaryPath {g : C(Circle × Circle, Circle × Circle)}
    (F : crossingPeripheralTorus.Homotopy (boundaryIncluded.comp g))
    (p : Path (g (1, 1)) (1, 1)) :
    Path crossingParallelBase (boundaryIncluded (1, 1)) :=
  ((F.evalAt (1, 1)).cast crossingPeripheralTorus_base.symm rfl).trans
    (p.map boundaryIncluded.continuous)

private theorem commonBoundaryPath_transports {g : C(Circle × Circle, Circle × Circle)}
    (F : crossingPeripheralTorus.Homotopy (boundaryIncluded.comp g))
    (p : Path (g (1, 1)) (1, 1))
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    ((((γ.map crossingPeripheralTorus.continuous).cast
      crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm)).trans
      (commonBoundaryPath F p)).Homotopic
        ((commonBoundaryPath F p).trans ((torusCurve
          (Circle.degree ((γ.map g.continuous).map continuous_fst))
          (Circle.degree ((γ.map g.continuous).map continuous_snd))).map
            boundaryIncluded.continuous)) := by
  have hF := (Path.Homotopic.map_trans_evalAt F γ).pathCast
    crossingPeripheralTorus_base.symm rfl
  rw [Path.cast_trans _ _ _ crossingPeripheralTorus_base.symm,
    Path.cast_trans _ _ _ rfl, Path.cast_rfl_rfl] at hF
  have hp := (crossing_torusCurve_transport (γ.map g.continuous) p).map boundaryIncluded
  rw [Path.map_trans, Path.map_trans, Path.map_map] at hp
  exact join_basedComparisons _ _ hF hp

/-- A single basepoint path carries the plotted disk meridian to a slope of
zero axial degree and the disk parallel to the preferred longitude on the
actual compact crossing boundary (X, lines 947–958). -/
theorem crossingDiskLoops_common_boundary :
    ∃ n : ℤ, ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      (crossingDiskMeridian.trans q).Homotopic
        (q.trans ((torusCurve n 0).map boundaryIncluded.continuous)) ∧
      (crossingDiskParallel.trans q).Homotopic (q.trans crossingPreferredLoop) := by
  obtain ⟨g, hg, ha⟩ := crossingPeripheralTorus_to_boundary
  let F := hg.some
  let p := PathConnectedSpace.somePath (g (1, 1)) ((1 : Circle), (1 : Circle))
  let q := commonBoundaryPath F p
  refine ⟨Circle.degree ((plottedMeridian.map g.continuous).map continuous_fst), q, ?_, ?_⟩
  · simpa only [crossingDiskMeridian, boundaryMeridianAxialDegree ha, q] using
      commonBoundaryPath_transports F p plottedMeridian
  · apply crossingDiskParallel_rawSlope_preferred
    simpa only [torusLongitude_loop, boundaryLongitudeAxialDegree ha] using
      commonBoundaryPath_transports F p plottedLongitude

/-- The positive raw meridian class of the compact tube in Mathlib's
fundamental group convention (X, lines 947–958). -/
def exteriorCrossingRawMeridian : FundamentalGroup Exterior (boundaryMap 1 (1, 1)) :=
  FundamentalGroup.fromPath (.mk ((torusCurve 1 0).map (boundaryMap 1).continuous))

private theorem exteriorCrossingRawMeridian_zpow (n : ℤ) :
    exteriorCrossingRawMeridian ^ n =
      FundamentalGroup.fromPath (.mk ((torusCurve n 0).map (boundaryMap 1).continuous)) := by
  have hh : (FundamentalGroup.fromPath (.mk (torusCurve 1 0))) ^ n =
      (FundamentalGroup.fromPath (.mk (torusCurve n 0))) := by
    apply (torusFundamentalGroupMulEquiv (1, 1)).injective
    rw [map_zpow, torusFundamentalGroupMulEquiv_fromPath, torusFundamentalGroupMulEquiv_fromPath]
    simp only [torusCurve_degree]
    apply Prod.ext
    · change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ)) ^ n) = n
      simp
    · change Multiplicative.ofAdd (0 : ℤ) ^ n = Multiplicative.ofAdd 0
      exact one_zpow _
  have hh' := congrArg (FundamentalGroup.map (boundaryMap 1) (1, 1)) hh
  simpa only [exteriorCrossingRawMeridian, map_zpow, TauCeti.FundamentalGroup.map_fromPath]
    using hh'

/-- At the same exterior marking, the known longitude word and the actual
normal-degree power of the raw meridian read as the inverses of the
corresponding cap paths (X, lines 947–958 and 1034–1039). -/
theorem capExteriorRead_common_boundary :
    ∃ n : ℤ, ∃ q : Path crossingParallelBase (boundaryIncluded (1, 1)),
      capExteriorRead (twistToCrossingParallel.trans q) exteriorCrossingRawMeridian ^ n =
        capCrossingMeridian⁻¹ ∧
      capExteriorRead (twistToCrossingParallel.trans q)
        (FundamentalGroup.fromPath (.mk exteriorCrossingLongitude)) =
          (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
            (pathClass upperMeridian₁)⁻¹ * upperTwistWord)⁻¹ := by
  obtain ⟨n, q, hm, hl⟩ := crossingDiskLoops_common_boundary
  refine ⟨n, q, ?_, ?_⟩
  · rw [← map_zpow, exteriorCrossingRawMeridian_zpow, capExteriorRead_path, Path.map_map,
      PathGroup.conjPath_trans, conjPath_eq_of_homotopic hm, capCrossingMeridian]
  · rw [capExteriorRead_path, exteriorCrossingLongitude_map, PathGroup.conjPath_trans,
      conjPath_eq_of_homotopic hl, crossingParallel_word]

end

end ExoticS4.KnotBar.Satellite.FourPlat
