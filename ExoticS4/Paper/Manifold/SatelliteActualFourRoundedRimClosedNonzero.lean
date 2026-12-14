import ExoticS4.Paper.Manifold.SatelliteActualFourRoundedRimWitness
import ExoticS4.Paper.Manifold.SatelliteFourRegularRimCorrections
import ExoticS4.Paper.Manifold.SatelliteFourRimFrontier

/-!
# Local diffeomorphisms on the four closed rounded rim rectangles

The four individual marked corrections determine one boundary comparison. Its germ on
each closed rectangle gives local diffeomorphisms at nonzero signed depth, including on
the edges. On the closed angular cores the same conclusion holds at depth zero
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open BarAtlas CornerRounding DrilledTube SignedDepth StandardMarking
open private rimAngleSign from ExoticS4.Paper.Manifold.SatelliteNestedRimAngularCutoffs

/-- The compact bar atlas used in the simultaneous correction
(Paper X, §2.4, lines 861–867). -/
local instance closedRimBarChart (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) := barChartedSpace p hp

/-- The smooth structure on the compact bar (Paper X, §2.4, lines 861–867). -/
local instance closedRimBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) := barIsManifold p hp

/-- The induced boundary smooth structure (Paper X, §2.4, lines 861–867). -/
local instance closedRimBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

private abbrev Boundary (p : ℕ) (hp : Odd p) := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev Comparison (p : ℕ) (hp : Odd p) := MarkedSurface ≃ₜ Boundary p hp

/-- Enlarge the angular core within the guard interval while keeping the cutoff one
(X, §2.4, lines 864–883). -/
private theorem exists_larger_rim_core {b : Bool} {ε : ℝ} (P : RegularRimAngularIntervals b ε)
    {η : ℝ → ℝ} (hcore : ∀ t ∈ Icc P.coreLower P.coreUpper, ∀ᶠ θ in 𝓝 t, η θ = 1) :
    ∃ L U : ℝ, P.lower < L ∧ L < P.coreLower ∧ P.coreUpper < U ∧ U < P.upper ∧
      ∀ x ∈ Icc L U, η x = 1 := by
  have hl := (hcore P.coreLower ⟨le_rfl, P.nested.2.1.le⟩).and
    (lt_mem_nhds P.nested.1)
  have hu := (hcore P.coreUpper ⟨P.nested.2.1.le, le_rfl⟩).and
    (gt_mem_nhds P.nested.2.2)
  obtain ⟨L, hL, hleft⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hl)
  obtain ⟨U, hU, hright⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds hu)
  refine ⟨L, U, (hleft ⟨le_rfl, hL.le⟩).2, hL, hU, (hright ⟨hU.le, le_rfl⟩).2, ?_⟩
  intro x hx
  rcases le_total x P.coreLower with h | h
  · exact (hleft ⟨hx.1, h⟩).1
  rcases le_total x P.coreUpper with h' | h'
  · exact (hcore x ⟨h, h'⟩).self_of_nhds
  · exact (hright ⟨h', hx.2⟩).1

/-- The corrected and reference comparisons agree outside the union of the four actual
open marked rim rectangles
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875). -/
def ActualFourRoundedRimComparison.AgreesOffOpenRectangles
    {p : ℕ} {hp : Odd p} {n : ℤ} {s : I} {M : Comparison p hp} {ε : ℝ}
    {P : ∀ b, RegularRimAngularIntervals b ε} (W : ActualFourRoundedRimComparison p hp n s M P) :
    Prop :=
  EqOn W.homeomorph M (⋃ i : Bool × Bool,
    markedRimPatch (if i.2 then 1 else 0) (W.rectangle i.1 i.2).old)ᶜ

open private StandardPantsFormula
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialRescaledInnerLocal

/-- Positivity of the signed angular coordinate on a regular rim arc
(Paper X, §2.4, lines 864–883). -/
private theorem rimAngleSide_pos_of_regular (b : Bool) (w : Circle)
    (hw : 0 < rimAngleSide b w) :
    if b then 1 / 4 < (w : ℂ).re else (w : ℂ).re < 1 / 4 := by
  cases b <;> simpa [rimAngleSide, rimAngleSign, sub_pos] using hw

set_option maxRecDepth 4096 in
/-- Given the rescaled pants and cuff formulas, regular angular cutoffs, a positive depth bound,
and an open neighborhood of the diagonal, choose the four actual rounded rim corrections with
signed-depth radii below that bound. The resulting comparison has smooth local inverses
at nonzero depth on each closed rectangle and over each closed angular core in a common
band about zero.
Both directions of its induced homeomorphism of the intrinsic boundary have graphs in any
prescribed open neighborhood of the diagonal
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_corrections_small_displacement_in_target
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : MarkedSurface ≃ₜ Boundary p hp) (hM : StandardPantsFormula p hp n s E M)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    {ε R : ℝ} (P : ∀ b : Bool, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hR : 0 < R)
    {V : Set (Boundary p hp × Boundary p hp)} (hV : IsOpen V) (hdiag : ∀ y, (y, y) ∈ V) :
    ∃ W : ActualFourRoundedRimComparison p hp n s M P, W.AgreesOffOpenRectangles ∧
      W.coreDepth < R ∧ 2 * W.width < 1 / 8 ∧
      (∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width) ∧
      (∀ e b, (W.rectangle e b).depth < R) ∧
      ∀ y, (y, (M.symm.trans W.homeomorph) y) ∈ V ∧
        (y, (M.symm.trans W.homeomorph).symm y) ∈ V := by
  obtain ⟨m, r, hm, hr, hsmall, hdisj, hprotect, hcover⟩ :=
    exists_protectedRegularRimPatches_for_angular_intervals p hp n s P
  let K := fun i ↦ regularOuterRimSupport p hp i m r
  let j (b : Bool) : Fin 2 := if b then 1 else 0
  have hone (i : Bool × Bool) :
      ∃ (A Z d : ℝ) (old new : ClosedRimRectangle A Z (-d) d → planarPants)
        (native : ClosedRimRectangle A Z (-d) d → fullOuterSeamDomain)
        (C : MarkedRimPatchComparison p hp (j i.2) i.1 M old new native),
        0 < d ∧ d < min r R ∧
        (∀ q, M (pantsInclusion (j i.2) (old q)) = fullOuterSeamMap p hp i.1 (native q)) ∧
        (∀ q, (native q).val.2 = q.val.2) ∧
        (∀ q, q.val.2 = 0 → old q = new q) ∧
        (∀ q, fullOuterSeamMap p hp i.1 (native q) ∈ K i) ∧
        (∀ q, let y := M (pantsInclusion (j i.2) (old q))
          let y' := M (pantsInclusion (j i.2) (new q))
          (y, y') ∈ V ∧ (y', y) ∈ V) ∧
        frontier (markedRimPatch (j i.2) old) =
          (pantsInclusion (j i.2) ∘ old) '' (RimRectangleInterior A Z (-d) d)ᶜ ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d →
          BoundaryComparisonGermEq M C.homeomorph (fullOuterSeamMap p hp i.1 (native q))) ∧
        (∀ q, q.val.2 ≠ 0 →
          IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp i.1 (native q)))) ∧
        ∀ w : fullOuterSeamDomain, |w.val.2| < d / 4 →
          w.val.1 ∈ Circle.exp '' Icc (P i.2).coreLower (P i.2).coreUpper →
          ∃ q, native q = w ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ C.homeomorph
            (C.homeomorph.symm (fullOuterSeamMap p hp i.1 w)) := by
    have hj : decide (j i.2 = 1) = i.2 := by cases i.2 <;> simp [j]
    let B := P (decide (j i.2 = 1))
    obtain ⟨η, hinj, hη, hηrange, hηcore, hηleft, hηright⟩ := hcutoff (decide (j i.2 = 1))
    obtain ⟨L, U, hlL, hL, hU, hUu, hcut⟩ := exists_larger_rim_core B hηcore
    obtain ⟨A, Z, d, c, _, _, _, _, hd, hdR, hc, old, new, native, F, C, _, hzero, hmark,
      hguard, hcore, hclose, hfrontier, hedge, hlocal⟩ :=
      exists_actual_rounded_marked_rim_correction_small_displacement
        p hp i.1 (j i.2) n s (E _) (hE _).1 (hE _).2 M (hM (j i.2))
        hlL (hL.trans (B.nested.2.1.le.trans_lt hU)).le hUu hinj
        (fun θ hθ ↦ rimAngleSide_pos_of_regular _ _ (B.regular θ hθ))
        (η := η) hη hηrange hηleft hηright hcut (lt_min hr hR) hV hdiag
    refine ⟨A, Z, d, old, new, native, C, hd, hdR, hmark, ?_, hzero, ?_, hclose, hfrontier, hedge,
      fun q hq ↦ (hlocal q hq).2, ?_⟩
    · intro q
      obtain ⟨x, _, he⟩ := hguard q
      exact congrArg Prod.snd he
    · intro q
      obtain ⟨x, hx, he⟩ := hguard q
      apply hcover i.1 i.2 x (native q)
      · rw [← hj]
        exact Ioo_subset_Icc_self hx
      · exact congrArg Prod.fst he
      · rw [he]
        exact (abs_le.mpr q.property.2).trans (hdR.trans_le (min_le_left ..)).le
    · rintro w ht ⟨x, hx, he⟩
      have hx' : x ∈ Icc B.coreLower B.coreUpper := by
        change x ∈ Icc (P (decide (j i.2 = 1))).coreLower (P (decide (j i.2 = 1))).coreUpper
        rw [hj]
        exact hx
      have hx'' : x ∈ Ioo L U := ⟨hL.trans_le hx'.1, hx'.2.trans_lt hU⟩
      have hw : w.val = (Circle.exp x, w.val.2) := Prod.ext he.symm rfl
      obtain ⟨q, hq, _, _⟩ := hcore x (Ioo_subset_Icc_self hx'') w.val.2 ht.le
      exact ⟨q, Subtype.ext (hq.trans hw.symm),
        C.local_of_affine_depth_scaling hc hcore hx'' ht w hw⟩
  choose A Z d old new native C hd hdr hmark hdepth hzero htarget hclose hfrontier hedge hlocal
    hcore using hone
  let S (i : Bool × Bool) := markedRimPatch (j i.2) (old i)
  have hSK (i : Bool × Bool) : S i ⊆ M ⁻¹' K i := by
    rintro _ ⟨q, _, rfl⟩
    change M (pantsInclusion (j i.2) (old i q)) ∈ K i
    rw [hmark i q]
    exact htarget i q
  have hfix (i : Bool × Bool) : EqOn (C i).homeomorph M (M ⁻¹' K i)ᶜ := by
    intro x hx
    exact (C i).outside (fun hs ↦ hx (hSK i hs))
  have hno (i : Bool × Bool) (k : Fin 3) (w : Circle) : M (markedCuff k w) ∉ K i := by
    intro hy
    exact (hprotect i).2.2.2.2.2 k _ _ (subset_closure ((hprotect i).2.2.1 hy)) (hC k w)
  obtain ⟨J, hcuff, hpatch, hfar, hgerm, hoff⟩ :=
    exists_fourRegularRimCorrections n s m r M hC (fun i ↦ (C i).homeomorph) K
      (fun i k hik ↦ (hdisj hik).mono subset_closure subset_closure)
      (fun i ↦ (hprotect i).2.1) (fun i ↦ (hprotect i).2.2.1) hfix hno
  have hclosedSK (i : Bool × Bool) : closure (S i) ⊆ M ⁻¹' K i :=
    closure_minimal (hSK i) ((hprotect i).2.1.isClosed.preimage M.continuous)
  have hSdisj : Pairwise fun i k ↦ Disjoint (closure (S i)) (closure (S k)) := by
    intro i k hik
    exact Set.disjoint_left.mpr fun x hxi hxk ↦ Set.disjoint_left.mp (hdisj hik)
      (subset_closure ((hprotect i).2.2.1 (hclosedSK i hxi)))
      (subset_closure ((hprotect k).2.2.1 (hclosedSK k hxk)))
  have hSfix : EqOn J M (⋃ i, S i)ᶜ := by
    intro x hx
    by_cases h : M x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (hpatch i ((hprotect i).2.2.1 hi)).trans
        ((C i).outside (fun hxi ↦ hx (mem_iUnion.mpr ⟨i, hxi⟩)))
    · exact hfar h
  have hSedge (i : Bool × Bool) (x : MarkedSurface) (hx : x ∈ frontier (S i)) :
      BoundaryComparisonGermEq M (C i).homeomorph (M x) := by
    change x ∈ frontier (markedRimPatch (j i.2) (old i)) at hx
    rw [hfrontier i] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact (hmark i q).symm ▸ hedge i q hq
  let δ := (Finset.univ.inf' Finset.univ_nonempty d) / 4
  have hδ : 0 < δ := by
    apply div_pos _ (by norm_num)
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ ↦ hd i)
  have hδd (i : Bool × Bool) : δ ≤ d i / 4 :=
    div_le_div_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (by norm_num)
  have hδr : δ < min r R :=
    (hδd (false, false)).trans_lt (by linarith [hd (false, false), hdr (false, false)])
  have hrect (i : Bool × Bool) (q : ClosedRimRectangle (A i) (Z i) (-d i) (d i)) :
      BoundaryComparisonGermEq J (C i).homeomorph (fullOuterSeamMap p hp i.1 (native i q)) :=
    hgerm i _ ((hprotect i).2.2.1 (htarget i q))
  let D := M.symm.trans J
  have hinverse (y : Boundary p hp) : (y, D.symm y) ∈ V ∧ (D.symm y, y) ∈ V := by
    change (y, M (J.symm y)) ∈ V ∧ (M (J.symm y), y) ∈ V
    by_cases hy : M.symm y ∈ ⋃ i, S i
    · obtain ⟨i, q, _, hq⟩ := mem_iUnion.mp hy
      have hold : M (pantsInclusion (j i.2) (old i q)) = y := by
        change pantsInclusion (j i.2) (old i q) = M.symm y at hq
        rw [hq, M.apply_symm_apply]
      have htarget_eq := (hmark i q).symm.trans hold
      have hnew := (hrect i q).1
      rw [htarget_eq] at hnew
      have hCq : (C i).homeomorph.symm y = pantsInclusion (j i.2) (new i q) := by
        rw [← htarget_eq, ← (C i).seam q, Homeomorph.symm_apply_apply]
      rw [hnew, hCq]
      simpa only [hold] using hclose i q
    · have hJ : J (M.symm y) = y := (hSfix hy).trans (M.apply_symm_apply y)
      rw [J.symm_apply_eq.mpr hJ.symm, M.apply_symm_apply]
      exact ⟨hdiag y, hdiag y⟩
  have hgraphs (y : Boundary p hp) : (y, D y) ∈ V ∧ (y, D.symm y) ∈ V :=
    ⟨by simpa only [D.symm_apply_apply] using (hinverse (D y)).2, (hinverse y).1⟩
  refine ⟨{
    homeomorph := J
    margin := m
    width := r
    coreDepth := δ
    margin_pos := hm
    coreDepth_pos := hδ
    coreDepth_lt_width := hδr.trans_le (min_le_left ..)
    cuff := ?_
    physical_cuff := hcuff
    outside := hoff
    patch_disjoint_punctureWall := fun i ↦ (hprotect i).2.2.2.2.1
    rectangle := ?_ }, ?_, ?_, ?_, ?_, ?_, hgraphs⟩
  · intro k w
    exact hfar (by
      simpa only [mem_compl_iff, mem_preimage, mem_iUnion, not_exists] using fun i ↦ hno i k w)
  · intro e b
    let i := (e, b)
    refine {
      left := A i
      right := Z i
      depth := d i
      old := old i
      new := new i
      native := native i
      correction := C i
      original_seam := hmark i
      native_depth := hdepth i
      zero_trace := hzero i
      frontier_eq := hfrontier i
      germ := hrect i
      edge_germ := ?_
      nonzero_local := fun q hq ↦ (hrect i q).isLocalDiffeomorphAt_iff.mpr (hlocal i q hq)
      core := ?_ }
    · intro q hq
      let x := pantsInclusion (j i.2) (old i q)
      have hx : x ∈ frontier (S i) := by
        change x ∈ frontier (markedRimPatch (j i.2) (old i))
        rw [hfrontier i]
        exact ⟨q, hq, rfl⟩
      have hg := fourRim_frontier_germs hSdisj
        (fun k _ hz ↦ hpatch k ((hprotect k).2.2.1 (hSK k hz))) hSfix hSedge i x hx
      exact hmark i q ▸ hg
    · intro w ht hx
      obtain ⟨q, hq, hl⟩ := hcore i w (ht.trans_le (hδd i)) hx
      have hg : BoundaryComparisonGermEq J (C i).homeomorph (fullOuterSeamMap p hp e w) := by
        rw [← hq]
        exact hrect i q
      exact ⟨q, hq, hg.isLocalDiffeomorphAt_iff.mpr hl⟩
  · exact hSfix
  · exact hδr.trans_le (min_le_right ..)
  · exact hsmall
  · exact fun e b ↦ htarget (e, b)
  · exact fun e b ↦ (hdr (e, b)).trans_le (min_le_right ..)

set_option maxRecDepth 4096 in
/-- Given the literal rescaled formulas on the pants and cuffs, one simultaneous correction
has the closed-rectangle local inverses and agrees with the reference outside the four
actual open marked rim rectangles. The same comparison satisfies the depth and width
bounds and the support inclusion for all four rectangles
(Paper X, §2.2, lines 649–656 and §2.4, lines 857–875). -/
theorem exists_actual_four_rounded_rim_corrections_closed_nonzero_with_agreement
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : Comparison p hp)
    (hM : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    {ε R : ℝ} (P : ∀ b : Bool, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hR : 0 < R) :
    ∃ W : ActualFourRoundedRimComparison p hp n s M P, W.AgreesOffOpenRectangles ∧
      W.coreDepth < R ∧ 2 * W.width < 1 / 8 ∧
      ∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width := by
  obtain ⟨W, hagree, hdepth, hwidth, htarget, _, _⟩ :=
    exists_actual_four_rounded_rim_corrections_small_displacement_in_target
      p hp n s E hE M hM hC P hcutoff hR isOpen_univ (fun _ ↦ mem_univ _)
  exact ⟨W, hagree, hdepth, hwidth, htarget⟩

/-- Given an odd bar parameter `p`, winding `n`, rounding time `s`, planar normalizations
`E` fixing `0` and `1`, a boundary comparison `M` matching the radially rescaled pants and
three physical cuffs, nested regular angular intervals `P` with smooth cutoffs, and a depth
bound `0 < R`, there exists a simultaneous four-rim comparison `W` with `W.coreDepth < R`,
`2 * W.width < 1 / 8`, and each closed rectangle mapping into its regular rim support. The
comparison has smooth local inverses at every nonzero signed depth on all four closed
rectangles and across the closed zero-depth cores in `|t| < W.coreDepth`, while preserving
the three literal cuff maps, the puncture walls, and the original germs off the supports
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_four_rounded_rim_corrections_closed_nonzero
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → ℂ ≃ₘ[ℝ] ℂ) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (M : Comparison p hp)
    (hM : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (M (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (hC : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (M (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    {ε R : ℝ} (P : ∀ b : Bool, RegularRimAngularIntervals b ε)
    (hcutoff : ∀ b : Bool, ∃ η : ℝ → ℝ, IsRegularRimAngularCutoff (P b) η) (hR : 0 < R) :
    ∃ W : ActualFourRoundedRimComparison p hp n s M P, W.coreDepth < R ∧ 2 * W.width < 1 / 8 ∧
      ∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width := by
  obtain ⟨W, _, hdepth, hwidth, htarget⟩ :=
    exists_actual_four_rounded_rim_corrections_closed_nonzero_with_agreement
      p hp n s E hE M hM hC P hcutoff hR
  exact ⟨W, hdepth, hwidth, htarget⟩

/-- Given an odd bar parameter `p`, winding `n`, rounding time `s`, angular margin
`0 < ε < 1 / 8`, and depth bound `0 < R`, there exist a rescaled standard marking `M`,
nested regular angular intervals `P`, and a simultaneous four-rim comparison `W` with
`W.coreDepth < R`, `2 * W.width < 1 / 8`, and each closed rectangle mapping into its regular
rim support, having smooth local inverses at all nonzero depths on the four closed rounded
rim rectangles and on the closed zero-depth cores in `|t| < W.coreDepth`
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_rescaled_four_rounded_rim_corrections_closed_nonzero
    (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    {ε R : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 8) (hR : 0 < R) :
    ∃ (M : Comparison p hp) (P : ∀ b, RegularRimAngularIntervals b ε)
      (W : ActualFourRoundedRimComparison p hp n s M P), W.coreDepth < R ∧ 2 * W.width < 1 / 8 ∧
      ∀ e b q, (W.rectangle e b).target q ∈
        regularOuterRimSupport p hp (e, b) W.margin W.width := by
  obtain ⟨E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp n
  obtain ⟨M, hM, hC, _⟩ := h s
  choose P hcutoff using fun b : Bool ↦ exists_regularRimAngularCutoff b hε hε'
  exact ⟨M, P,
    exists_actual_four_rounded_rim_corrections_closed_nonzero p hp n s E hE M hM hC P hcutoff hR⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
