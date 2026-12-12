module

public import ExoticS4.Lib.Movie.LeeFiniteSurface
public import ExoticS4.Lib.Movie.InputDefining
public import ExoticS4.Lib.Movie.LinkCharts
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Topology.CWComplex.Classical.PathComponent
import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Geometry of multi-sheet and multi-circle Lee grafts

For an arbitrary ball substitution `B.IsSubstAlong i G D a` (with arbitrary numbers
of input balls, sheets, and seam circles), the sheets of `D` are the quotient of
`Sheet B ⊕ Sheet G` by the seam-incidence relation. Restricting the thickened collar
cover to each glued sheet `d : Sheet D` yields componentwise Euler additivity
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Metric Filter Topology Function TauCeti
open scoped unitInterval ContinuousMap BigOperators Manifold

section TopologyHelpers

/-- Every clopen subset of a space of finite CW type has finite CW type.
The preimage of the clopen set under a CW model is a finite subcomplex
(F l.1294–1306). -/
theorem finiteCWType_of_isClopen {X : Type} [TopologicalSpace X] [hX : FiniteCWType X]
    {Q : Set X} (hQ : IsClopen Q) : FiniteCWType Q := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := hX.exists_homotopyEquiv
  let S : Set Y := {y | ∃ hy : y ∈ C, e.invFun ⟨y, hy⟩ ∈ Q}
  have hcell (n : ℕ) (j : Topology.RelCWComplex.cell C n) {z : Y}
      (hz : z ∈ Topology.RelCWComplex.closedCell n j) (hzS : z ∈ S) :
      Topology.RelCWComplex.closedCell n j ⊆ S := by
    let : ConnectedSpace (Topology.RelCWComplex.closedCell n j) :=
      isConnected_iff_connectedSpace.mp
        (Topology.RelCWComplex.isPathConnected_closedCell n j).isConnected
    let g : Topology.RelCWComplex.closedCell n j → X := fun y =>
      e.invFun ⟨y.val, Topology.RelCWComplex.closedCell_subset_complex n j y.property⟩
    have hg : Continuous g :=
      e.invFun.continuous.comp (continuous_subtypeVal.subtype_mk _)
    have hall : g ⁻¹' Q = univ :=
      (hQ.preimage hg).eq_univ ⟨⟨z, hz⟩, hzS.choose_spec⟩
    intro y hy
    have hmem : (⟨y, hy⟩ : Topology.RelCWComplex.closedCell n j) ∈ g ⁻¹' Q := hall ▸ mem_univ _
    exact ⟨Topology.RelCWComplex.closedCell_subset_complex n j hy, hmem⟩
  let E : Topology.RelCWComplex.Subcomplex C :=
    Topology.CWComplex.Subcomplex.mk' C S
      (fun n => {j | Topology.RelCWComplex.map n j 0 ∈ S})
      (fun n j => hcell n j.val (Topology.RelCWComplex.map_zero_mem_closedCell n j.val) j.property)
      (by
        refine subset_antisymm ?_ ?_
        · exact iUnion₂_subset fun n j =>
            (Topology.RelCWComplex.openCell_subset_closedCell n j.val).trans
              (hcell n j.val (Topology.RelCWComplex.map_zero_mem_closedCell n j.val) j.property)
        · intro y hy
          have hyC : y ∈ C := hy.choose
          rw [← Topology.CWComplex.iUnion_openCell_eq_complex (C := C)] at hyC
          obtain ⟨n, j, hyj⟩ := mem_iUnion₂.mp hyC
          have h0 : Topology.RelCWComplex.map n j 0 ∈ S :=
            hcell n j (Topology.RelCWComplex.openCell_subset_closedCell n j hyj) hy
              (Topology.RelCWComplex.map_zero_mem_closedCell n j)
          exact mem_iUnion₂.mpr ⟨n, ⟨j, h0⟩, hyj⟩)
  let : Topology.RelCWComplex.FiniteDimensional (E : Set Y) := by
    refine ⟨?_⟩
    filter_upwards [Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := C) (D := ∅)] with n _
    exact ⟨fun j => IsEmpty.false j.val⟩
  let : Topology.RelCWComplex.FiniteType (E : Set Y) := by
    refine ⟨fun n => ?_⟩
    have := Topology.RelCWComplex.FiniteType.finite_cell (C := C) (D := ∅) n
    exact inferInstanceAs (Finite (E.I n))
  let : Topology.RelCWComplex.Finite (E : Set Y) :=
    Topology.RelCWComplex.finite_of_finiteDimensional_finiteType (E : Set Y)
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨K⟩ := e.right_inv
  have hH (t : I) (x : Q) : H (t, x.val) ∈ Q := by
    have hcont : Continuous (fun s : I => H (s, x.val)) :=
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have hall : (fun s : I => H (s, x.val)) ⁻¹' Q = univ :=
      (hQ.preimage hcont).eq_univ ⟨1, by simp [H.apply_one]⟩
    exact show t ∈ (fun s : I => H (s, x.val)) ⁻¹' Q from hall ▸ mem_univ t
  have hto (x : Q) : (e.toFun x.val).val ∈ (E : Set Y) := by
    refine ⟨(e.toFun x.val).property, ?_⟩
    have h0 := hH 0 x
    simpa [H.apply_zero] using h0
  have hK (t : I) (y : (E : Set Y)) :
      (K (t, ⟨y.val, E.subset_complex y.property⟩)).val ∈ (E : Set Y) := by
    have hcont : Continuous (fun s : I =>
        e.invFun (K (s, ⟨y.val, E.subset_complex y.property⟩))) :=
      e.invFun.continuous.comp (K.continuous.comp (continuous_id.prodMk continuous_const))
    have h1 : e.invFun (K (1, ⟨y.val, E.subset_complex y.property⟩)) ∈ Q := by
      simpa [K.apply_one] using y.property.choose_spec
    have hall : (fun s : I =>
        e.invFun (K (s, ⟨y.val, E.subset_complex y.property⟩))) ⁻¹' Q = univ :=
      (hQ.preimage hcont).eq_univ ⟨1, h1⟩
    have hmem : t ∈ (fun s : I =>
        e.invFun (K (s, ⟨y.val, E.subset_complex y.property⟩))) ⁻¹' Q := hall ▸ mem_univ t
    exact ⟨(K (t, ⟨y.val, E.subset_complex y.property⟩)).property, hmem⟩
  let eqv : Q ≃ₕ (E : Set Y) :=
    { toFun := ⟨fun x => ⟨(e.toFun x.val).val, hto x⟩,
        (continuous_subtypeVal.comp (e.toFun.continuous.comp continuous_subtypeVal)).subtype_mk _⟩
      invFun := ⟨fun y => ⟨e.invFun ⟨y.val, E.subset_complex y.property⟩, y.property.choose_spec⟩,
        (e.invFun.continuous.comp (continuous_subtypeVal.subtype_mk _)).subtype_mk _⟩
      left_inv := ⟨{
        toFun := fun p => ⟨H (p.1, p.2.val), hH p.1 p.2⟩
        continuous_toFun := (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
        map_one_left := fun x => Subtype.ext (H.apply_one x.val) }⟩
      right_inv := ⟨{
        toFun := fun p => ⟨(K (p.1, ⟨p.2.val, E.subset_complex p.2.property⟩)).val, hK p.1 p.2⟩
        continuous_toFun := (continuous_subtypeVal.comp (K.continuous.comp
          (continuous_fst.prodMk
            ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))).subtype_mk _
        map_zero_left := fun y => by
          apply Subtype.ext
          exact congrArg (Subtype.val : C → Y)
            (K.apply_zero ⟨y.val, E.subset_complex y.property⟩)
        map_one_left := fun y => by
          apply Subtype.ext
          exact congrArg (Subtype.val : C → Y)
            (K.apply_one ⟨y.val, E.subset_complex y.property⟩) }⟩ }
  exact eqv.finiteCWType

/-- Every clopen subset of a finite-surface-type space inherits finite CW type
and vanishing rational Betti numbers above degree two (F l.1294–1306). -/
theorem finiteSurfaceType_of_isClopen {X : Type} [TopologicalSpace X]
    (hX : FiniteSurfaceType X) {Q : Set X} (hQ : IsClopen Q) : FiniteSurfaceType Q := by
  let := hX.finiteCW
  refine ⟨finiteCWType_of_isClopen hQ, fun n hn => ?_⟩
  let s : Bool → TopologicalSpace.Opens X := fun b =>
    if b then ⟨Q, hQ.2⟩ else ⟨Qᶜ, hQ.1.isOpen_compl⟩
  have hdisj : Pairwise (Disjoint on s) := by
    intro a b hab
    rw [Function.onFun, Disjoint]
    intro U hUa hUb x hx
    have h1 := hUa hx
    have h2 := hUb hx
    cases a <;> cases b
    · exact hab rfl
    · exact h1 h2
    · exact h2 h1
    · exact hab rfl
  have hsup : ⨆ b, s b = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, mem_iUnion, TopologicalSpace.Opens.coe_top,
      mem_univ, iff_true]
    by_cases hx : x ∈ Q
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  have := finite_singularHomology_of_finiteCWType X (ModuleCat.of ℚ ℚ) n
  have hsum := bettiNumber_eq_sum (k := ℚ) s hdisj hsup n
  rw [hX.betti_vanish n hn, Fintype.sum_bool] at hsum
  change 0 = bettiNumber ℚ Q n + bettiNumber ℚ (s false) n at hsum
  omega

/-- A homotopy equivalence commuting with continuous projections to a discrete
space restricts to a homotopy equivalence on each fiber (F l.1294–1306). -/
@[no_expose] def restrictFiber {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [DiscreteTopology S]
    (e : X ≃ₕ Y) (p : X → S) (q : Y → S) (hp : Continuous p) (hq : Continuous q)
    (hcomm : ∀ x, q (e x) = p x) (s : S) :
    {x : X // p x = s} ≃ₕ {y : Y // q y = s} := by
  let H := e.left_inv.some
  let K := e.right_inv.some
  have hH (t : I) (x : X) : p (H (t, x)) = p x := by
    have hcont : Continuous (fun u : I => p (H (u, x))) :=
      hp.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    exact (hcont.isConst_of_preconnectedSpace t 1).trans (congrArg p (H.apply_one x))
  have hK (t : I) (y : Y) : q (K (t, y)) = q y := by
    have hcont : Continuous (fun u : I => q (K (u, y))) :=
      hq.comp (K.continuous.comp (continuous_id.prodMk continuous_const))
    exact (hcont.isConst_of_preconnectedSpace t 1).trans (congrArg q (K.apply_one y))
  have hinv (y : Y) : p (e.invFun y) = q y := by
    calc p (e.invFun y) = q (e (e.invFun y)) := (hcomm (e.invFun y)).symm
      _ = q (K (0, y)) := congrArg q (K.apply_zero y).symm
      _ = q y := hK 0 y
  exact {
    toFun := ⟨fun x => ⟨e x.val, (hcomm x.val).trans x.property⟩,
      (e.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    invFun := ⟨fun y => ⟨e.invFun y.val, (hinv y.val).trans y.property⟩,
      (e.invFun.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    left_inv := ⟨{
      toFun := fun r => ⟨H (r.1, r.2.val), (hH r.1 r.2.val).trans r.2.property⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
      map_one_left := fun x => Subtype.ext (H.apply_one x.val) }⟩
    right_inv := ⟨{
      toFun := fun r => ⟨K (r.1, r.2.val), (hK r.1 r.2.val).trans r.2.property⟩
      continuous_toFun := (K.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (K.apply_zero y.val)
      map_one_left := fun y => Subtype.ext (K.apply_one y.val) }⟩ }

end TopologyHelpers

section SheetEulerUnion

variable {H : FramedLink → Type} {L : FramedLink}

private theorem locallyConnected_carrier (F : BallFilling H L) :
    LocallyConnectedSpace F.surface.carrier :=
  letI := (exists_fillingSurfaceAtlas F).choose
  ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier

private theorem isClopen_sheetUnion (F : BallFilling H L) (p : Sheet F → Prop) :
    IsClopen {x : F.surface.carrier | p (ConnectedComponents.mk x)} := by
  let := locallyConnected_carrier F
  exact (isClopen_discrete {c : Sheet F | p c}).preimage ConnectedComponents.continuous_coe

private theorem eulerChar_eq_euler012_of_finiteSurfaceType {X : Type} [TopologicalSpace X]
    (h : FiniteSurfaceType X) :
    letI := h.finiteCW
    eulerChar X = (bettiNumber ℚ X 0 : ℤ) - bettiNumber ℚ X 1 + bettiNumber ℚ X 2 := by
  let := h.finiteCW
  rw [eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  simp only [← bettiNumber_def]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ (fun n hn => by
    by_contra hlt
    exact hn (by simp [h.betti_vanish n (Nat.le_of_not_lt (by simpa using hlt))]))]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- Any union of sheets of a ball filling has finite surface type
(F l.1294–1306). -/
theorem finiteSurfaceType_sheetUnion (F : BallFilling H L) (p : Sheet F → Prop) :
    FiniteSurfaceType {x : F.surface.carrier // p (ConnectedComponents.mk x)} :=
  finiteSurfaceType_of_isClopen (finiteSurfaceType_carrier F) (isClopen_sheetUnion F p)

attribute [local instance] finite_sheet

open Classical in
/-- The Euler characteristic of a union of sheets is the sum of `sheetEuler`
over the selected sheets (F l.1294–1306, 1351–1354). -/
theorem eulerChar_sheetUnion (F : BallFilling H L) (p : Sheet F → Prop) :
    letI := (finiteSurfaceType_sheetUnion F p).finiteCW
    letI := Fintype.ofFinite (Sheet F)
    eulerChar {x : F.surface.carrier // p (ConnectedComponents.mk x)} =
      ∑ c ∈ Finset.univ.filter p, sheetEuler F c := by
  let := locallyConnected_carrier F
  let hS := finiteSurfaceType_sheetUnion F p
  let := hS.finiteCW
  let := Fintype.ofFinite (Sheet F)
  let Q := {x : F.surface.carrier // p (ConnectedComponents.mk x)}
  let idx := {c : Sheet F // p c}
  let s : idx → TopologicalSpace.Opens Q := fun c =>
    ⟨{x : Q | ConnectedComponents.mk x.val = c.val},
      (isClopen_discrete {c.val}).2.preimage
        (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)⟩
  have hdisj : Pairwise (Disjoint on s) := by
    intro a b hab
    rw [Function.onFun, Disjoint]
    intro U hUa hUb x hx
    exact hab (Subtype.ext ((hUa hx).symm.trans (hUb hx)))
  have hsup : ⨆ c, s c = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, mem_iUnion, TopologicalSpace.Opens.coe_top,
      mem_univ, iff_true]
    exact ⟨⟨ConnectedComponents.mk x.val, x.property⟩, rfl⟩
  have hpiece (c : idx) :
      (s c : Set Q) ≃ₜ {x : F.surface.carrier // ConnectedComponents.mk x = c.val} :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.symm ▸ c.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have hbetti (k : ℕ) :
      bettiNumber ℚ Q k = ∑ c ∈ Finset.univ.filter p,
        bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = c} k := by
    have := finite_singularHomology_of_finiteCWType Q (ModuleCat.of ℚ ℚ) k
    rw [bettiNumber_eq_sum (k := ℚ) s hdisj hsup k]
    calc ∑ c : idx, bettiNumber ℚ (s c) k
        = ∑ c : idx, bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = c.val} k :=
          Finset.sum_congr rfl fun c _ => (hpiece c).toHomotopyEquiv.bettiNumber_eq ℚ k
      _ = ∑ c ∈ Finset.univ.filter p,
            bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = c} k :=
          (Finset.sum_subtype (Finset.univ.filter p) (fun _ => by simp)
            (fun c => bettiNumber ℚ {x : F.surface.carrier // ConnectedComponents.mk x = c} k)).symm
  rw [eulerChar_eq_euler012_of_finiteSurfaceType hS, hbetti 0, hbetti 1, hbetti 2]
  simp only [Nat.cast_sum, sheetEuler, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Every clopen union of components of a framed spherical link is a compact
boundaryless 1-manifold, so it has finite CW type and Euler characteristic zero
(F l.582–586, 1294–1306). -/
theorem eulerChar_linkSupport_clopen (K : FramedLink) (p : LinkComponent K → Prop) :
    ∃ _ : FiniteCWType {z : linkSupport K // p (ConnectedComponents.mk z)},
      eulerChar {z : linkSupport K // p (ConnectedComponents.mk z)} = 0 := by
  let := Movie.framedLinkChartedSpace K
  let := Movie.isManifold_framedLink K
  let := Movie.locallyConnectedSpace_linkSupport K
  let := Movie.compactSpace_linkSupport K
  let Q : Set (linkSupport K) := {z | p (ConnectedComponents.mk z)}
  have hQ : IsClopen Q :=
    (isClopen_discrete {c : LinkComponent K | p c}).preimage ConnectedComponents.continuous_coe
  let O : TopologicalSpace.Opens (linkSupport K) := ⟨Q, hQ.2⟩
  let : CompactSpace O := isCompact_iff_compactSpace.mp hQ.1.isCompact
  let : FiniteCWType O := FiniteCWType.of_isManifold O 𝓘(ℝ, Fin 1 → ℝ)
  have hodd : Odd (Module.finrank ℝ (Fin 1 → ℝ)) := by simp
  have hzero : eulerChar O = 0 := eulerChar_eq_zero_of_odd_finrank O 𝓘(ℝ, Fin 1 → ℝ) hodd
  exact ⟨inferInstanceAs (FiniteCWType O), hzero⟩

end SheetEulerUnion

section SheetGluing

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

private def unitScale (x : E4) : ℝ := 1 / max 1 ‖x‖

private theorem unitScale_eq_one {x : E4} (hx : ‖x‖ ≤ 1) : unitScale x = 1 := by
  simp [unitScale, max_eq_left hx]

private theorem unitScale_pos (x : E4) : 0 < unitScale x :=
  div_pos one_pos (one_pos.trans_le (le_max_left _ _))

private theorem norm_unitScale_smul (x : E4) : ‖unitScale x • x‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · simpa [unitScale_eq_one hx] using hx
  · have hn : 0 < ‖x‖ := one_pos.trans (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (unitScale_pos x).le,
      unitScale, max_eq_right (le_of_not_ge hx), div_mul_cancel₀ _ hn.ne']

private def unitCutoffHomotopy (t : I) (x : E4) : E4 :=
  (unitScale x + (t : ℝ) * (1 - unitScale x)) • x

private theorem unitCutoffHomotopy_mem (hG : G.IsInUnitBall) (t : I) (x : G.surface.carrier) :
    unitCutoffHomotopy t x.val ∈ G.surface.carrier := by
  let e := unitEndRadius hG
  by_cases hx : ‖x.val‖ ≤ 1
  · simp [unitCutoffHomotopy, unitScale_eq_one hx, x.property]
  · have hle : 1 ≤ ‖x.val‖ := le_of_not_ge hx
    have hnorm : 0 < ‖x.val‖ := one_pos.trans_le hle
    have hq : unitScale x.val ≤ 1 :=
      (div_le_one (one_pos.trans_le (le_max_left _ _))).2 (le_max_left _ _)
    have ht : 0 ≤ (t : ℝ) * (1 - unitScale x.val) :=
      mul_nonneg t.property.1 (sub_nonneg.mpr hq)
    have hp : 0 < unitScale x.val + (t : ℝ) * (1 - unitScale x.val) :=
      (unitScale_pos x.val).trans_le (le_add_of_nonneg_right ht)
    have hn : 1 ≤ ‖unitCutoffHomotopy t x.val‖ := by
      rw [unitCutoffHomotopy, norm_smul, Real.norm_of_nonneg hp.le, add_mul]
      have hqval : unitScale x.val * ‖x.val‖ = 1 := by
        rw [unitScale, max_eq_right hle, div_mul_cancel₀ _ hnorm.ne']
      rw [hqval]
      exact le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
    exact (e.cone _ hn).mpr (((B.link i).smul_mem_cone _ hp _).mpr ((e.cone _ hle).mp x.property))

private theorem continuous_unitCutoffHomotopy : Continuous (uncurry unitCutoffHomotopy) := by
  have hq : Continuous unitScale :=
    continuous_const.div (continuous_const.max continuous_norm)
      fun _ => (one_pos.trans_le (le_max_left _ _)).ne'
  exact ((hq.comp continuous_snd).add (continuous_subtypeVal.comp continuous_fst |>.mul
    (continuous_const.sub (hq.comp continuous_snd)))).smul continuous_snd

private def unitCoreEquiv (hG : G.IsInUnitBall) :
    G.surface.carrier ≃ₕ Core G (unitEndRadius hG).radius where
  toFun := ⟨fun x => ⟨⟨unitCutoffHomotopy 0 x.val, unitCutoffHomotopy_mem hG 0 x⟩,
    by
      change ‖unitCutoffHomotopy 0 x.val‖ ≤ 1
      simpa [unitCutoffHomotopy] using norm_unitScale_smul x.val⟩,
    ((continuous_unitCutoffHomotopy.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk
      (unitCutoffHomotopy_mem hG 0)).subtype_mk (fun x => by
        change ‖unitCutoffHomotopy 0 x.val‖ ≤ 1
        simpa [unitCutoffHomotopy] using norm_unitScale_smul x.val)⟩
  invFun := ⟨Subtype.val, continuous_subtypeVal⟩
  left_inv := ⟨{
    toFun := fun p => ⟨unitCutoffHomotopy p.1 p.2.val, unitCutoffHomotopy_mem hG p.1 p.2⟩
    continuous_toFun := (continuous_unitCutoffHomotopy.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (by simp [unitCutoffHomotopy]) }⟩
  right_inv := by
    refine ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := ?_
      map_one_left := fun _ => rfl }⟩
    intro x
    exact Subtype.ext (Subtype.ext (by simp [unitCutoffHomotopy, unitScale_eq_one x.property]))

private theorem unitCoreEquiv_component (hG : G.IsInUnitBall) (y : G.surface.carrier) :
    ConnectedComponents.mk (unitCoreEquiv hG y).val = ConnectedComponents.mk y := by
  let := locallyConnected_carrier G
  have hcont : Continuous (fun t : I =>
      ConnectedComponents.mk (⟨unitCutoffHomotopy t y.val,
        unitCutoffHomotopy_mem hG t y⟩ : G.surface.carrier)) :=
    ConnectedComponents.continuous_coe.comp
      ((continuous_unitCutoffHomotopy.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  calc ConnectedComponents.mk (unitCoreEquiv hG y).val
      = ConnectedComponents.mk (⟨unitCutoffHomotopy 0 y.val,
          unitCutoffHomotopy_mem hG 0 y⟩ : G.surface.carrier) := rfl
    _ = ConnectedComponents.mk (⟨unitCutoffHomotopy 1 y.val,
          unitCutoffHomotopy_mem hG 1 y⟩ : G.surface.carrier) :=
        hcont.isConst_of_preconnectedSpace 0 1
    _ = ConnectedComponents.mk y := congrArg ConnectedComponents.mk (Subtype.ext
        (by simp [unitCutoffHomotopy]))

private theorem outer_subset (graft : B.IsSubstAlong i G D a) :
    B.surface.carrier ⊆ D.surface.carrier :=
  graft.2.2.1.symm ▸ subset_union_left

private theorem inner_subset (graft : B.IsSubstAlong i G D a) :
    B.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆ D.surface.carrier :=
  graft.2.2.1.symm ▸ subset_union_right

/-- Map the sheets of the exterior shell into the sheets of the graft
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
@[no_expose] def graftSheetB (graft : B.IsSubstAlong i G D a) : Sheet B → Sheet D :=
  (continuous_inclusion (outer_subset graft)).connectedComponentsMap

private def graftPointG (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (y : G.surface.carrier) : D.surface.carrier :=
  let z := unitCoreEquiv hG y
  ⟨B.chart i z.val.val,
    inner_subset graft ⟨z.val.val, ⟨z.val.property, mem_closedBall_zero_iff.mpr z.property⟩, rfl⟩⟩

private theorem continuous_graftPointG (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    Continuous (graftPointG graft hG) := by
  let e := unitCoreEquiv hG
  have h1 : Continuous (fun y : G.surface.carrier => (e y).val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp e.continuous)
  exact ((B.isBallChart i).continuousOn.comp_continuous h1 fun y =>
    mem_closedBall_zero_iff.mpr (e y).property).subtype_mk _

private theorem graftPointG_of_norm_le_one (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (y : G.surface.carrier) (hy : ‖y.val‖ ≤ 1) :
    (graftPointG graft hG y).val = B.chart i y.val := by
  simp [graftPointG, unitCoreEquiv, unitCutoffHomotopy, unitScale_eq_one hy]

/-- Map the sheets of the inserted unit-ball filling into the sheets of the graft
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
@[no_expose] def graftSheetG (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    Sheet G → Sheet D :=
  (continuous_graftPointG graft hG).connectedComponentsMap

/-- Every seam circle glues its incident sheet in `B` to its incident sheet in `G`
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem graftSheetB_inputSheet_eq_graftSheetG_outputSheet
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (c : LinkComponent (B.link i)) :
    graftSheetB graft (inputSheet B i c) = graftSheetG graft hG ((endRadius G).outputSheet c) := by
  rw [(endRadius G).outputSheet_eq (unitEndRadius hG)]
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  change ConnectedComponents.mk (inclusion (outer_subset graft) (inputPoint B i z)) =
    ConnectedComponents.mk (graftPointG graft hG ((unitEndRadius hG).point z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  have hz : ‖((unitEndRadius hG).point z).val‖ ≤ 1 := by
    change ‖(1 : ℝ) • z.val‖ ≤ 1
    rw [one_smul, mem_sphere_zero_iff_norm.mp z.property.2]
  rw [graftPointG_of_norm_le_one graft hG _ hz]
  change B.chart i z.val = B.chart i ((1 : ℝ) • z.val)
  rw [one_smul]

/-- Outgoing circles of the graft inherit their sheet from `B`
(F l.1294–1306). -/
theorem graft_outputSheet (graft : B.IsSubstAlong i G D a) (c : LinkComponent L) :
    (endRadius D).outputSheet c = graftSheetB graft ((endRadius B).outputSheet c) := by
  let R := max (endRadius B).radius (endRadius D).radius
  let bR : EndRadius B := ⟨R, (endRadius B).pos.trans_le (le_max_left _ _),
    fun y hy => (endRadius B).cone y ((le_max_left _ _).trans hy)⟩
  let dR : EndRadius D := ⟨R, (endRadius D).pos.trans_le (le_max_right _ _),
    fun y hy => (endRadius D).cone y ((le_max_right _ _).trans hy)⟩
  rw [(endRadius D).outputSheet_eq dR, (endRadius B).outputSheet_eq bR]
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  change ConnectedComponents.mk (dR.point z) =
    ConnectedComponents.mk (inclusion (outer_subset graft) (bR.point z))
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext rfl

/-- Transport link components along an equality of framed links. -/
def linkComponentCast {K K' : FramedLink} (h : K = K') :
    LinkComponent K ≃ LinkComponent K' := h ▸ Equiv.refl _

theorem linkComponentCast_mk {K K' : FramedLink} (h : K = K') (x : linkSupport K) :
    linkComponentCast h (.mk x) = .mk (⟨x.val, h ▸ x.property⟩ : linkSupport K') := by
  subst K'
  rfl

/-- Uncontracted input circles of `B` inherit their sheet via `graftSheetB`
(F l.1294–1306). -/
theorem graft_inputSheet_inl (graft : B.IsSubstAlong i G D a)
    (j : {j : Fin B.n // j ≠ i}) (c : LinkComponent (B.link j.val)) :
    inputSheet D (a.symm (.inl j))
        (linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm) c) =
      graftSheetB graft (inputSheet B j.val c) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  let h : B.link j.val = D.link (a.symm (.inl j)) := congrArg Sigma.fst (graft.1 j).1.symm
  change inputSheet D (a.symm (.inl j)) (linkComponentCast h (.mk z)) = _
  rw [linkComponentCast_mk h z]
  change ConnectedComponents.mk (inputPoint D (a.symm (.inl j)) _) =
    ConnectedComponents.mk (inclusion (outer_subset graft) (inputPoint B j.val z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  exact (subset_of_mem_nhdsSet (graft.1 j).2) (sphere_subset_closedBall z.property.2)

/-- Input circles of `G` inherit their sheet via `graftSheetG`
(F l.1294–1306). -/
theorem graft_inputSheet_inr (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (j : Fin G.n) (c : LinkComponent (G.link j)) :
    inputSheet D (a.symm (.inr j))
        (linkComponentCast (congrArg Sigma.fst (graft.2.1 j).1.symm) c) =
      graftSheetG graft hG (inputSheet G j c) := by
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  let h : G.link j = D.link (a.symm (.inr j)) := congrArg Sigma.fst (graft.2.1 j).1.symm
  change inputSheet D (a.symm (.inr j)) (linkComponentCast h (.mk z)) = _
  rw [linkComponentCast_mk h z]
  change ConnectedComponents.mk (inputPoint D (a.symm (.inr j)) _) =
    ConnectedComponents.mk (graftPointG graft hG (inputPoint G j z))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  have hz : ‖(inputPoint G j z).val‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (hG.1 j (mem_image_of_mem _ (sphere_subset_closedBall z.property.2)))).le
  rw [graftPointG_of_norm_le_one graft hG _ hz]
  exact (subset_of_mem_nhdsSet (graft.2.1 j).2) (sphere_subset_closedBall z.property.2)

/-- The generating seam-gluing relation on `Sheet B ⊕ Sheet G`: each seam circle
identifies its incident sheet in `B` with its incident sheet in `G`
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
def GraftRel (B : BallFilling H L) (i : Fin B.n) (G : BallFilling H (B.link i)) :
    Sheet B ⊕ Sheet G → Sheet B ⊕ Sheet G → Prop
  | .inl b, .inr g =>
      ∃ c : LinkComponent (B.link i), inputSheet B i c = b ∧ (endRadius G).outputSheet c = g
  | _, _ => False

private theorem graftSheetG_core_eq (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (y : Core G (unitEndRadius hG).radius) :
    graftSheetG graft hG (ConnectedComponents.mk y.val) =
      ConnectedComponents.mk ⟨B.chart i y.val.val,
        inner_subset graft ⟨y.val.val,
          ⟨y.val.property, mem_closedBall_zero_iff.mpr y.property⟩, rfl⟩⟩ := by
  change ConnectedComponents.mk (graftPointG graft hG y.val) = _
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (graftPointG_of_norm_le_one graft hG y.val y.property)

private theorem closed_innerImage' (B : BallFilling H L) (i : Fin B.n)
    (G : BallFilling H (B.link i)) :
    IsClosed (B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) :=
  ((isCompact_closedBall (0 : E4) 1).inter_left G.isFramedSurface.isClosed |>.image_of_continuousOn
    ((B.isBallChart i).continuousOn.mono inter_subset_right)).isClosed

@[no_expose] private def innerCoreHomeomorph' (hG : G.IsInUnitBall) :
    Core G (unitEndRadius hG).radius ≃ₜ ↥(B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) := by
  let f : Core G (unitEndRadius hG).radius → E4 := fun y => B.chart i y.val.val
  let := compactSpace_core G (unitEndRadius hG).radius
  have hc : Continuous f := (B.isBallChart i).continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    fun y => mem_closedBall_zero_iff.mpr y.property
  have hj : Injective f := by
    obtain ⟨U, -, hU, hinj, -⟩ := B.isBallChart i
    exact fun x y h => Subtype.ext (Subtype.ext
      (hinj (hU (mem_closedBall_zero_iff.mpr x.property))
        (hU (mem_closedBall_zero_iff.mpr y.property)) h))
  have hr : range f = B.chart i '' (G.surface.carrier ∩ closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val.val, ⟨y.val.property, mem_closedBall_zero_iff.mpr y.property⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hball⟩, rfl⟩
      exact ⟨⟨⟨y, hy⟩, mem_closedBall_zero_iff.mp hball⟩, rfl⟩
  exact (hc.isClosedEmbedding hj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- **Sheet-gluing pushout theorem:** the connected components of the graft `D`
are canonically in bijection with the quotient of `Sheet B ⊕ Sheet G` by the
seam-incidence relation (F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
@[no_expose] def sheetQuotientEquiv (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    Quot (GraftRel B i G) ≃ Sheet D := by
  classical
  let := locallyConnected_carrier B
  let := locallyConnected_carrier G
  let Q := Quot (GraftRel B i G)
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let toD : Q → Sheet D :=
    Quot.lift (Sum.elim (graftSheetB graft) (graftSheetG graft hG)) (by
      rintro (b | g) (b' | g') h
      · exact h.elim
      · obtain ⟨c, rfl, rfl⟩ := h
        exact graftSheetB_inputSheet_eq_graftSheetG_outputSheet graft hG c
      · exact h.elim
      · exact h.elim)
  let A : Set D.surface.carrier := Subtype.val ⁻¹' B.surface.carrier
  let J : Set D.surface.carrier :=
    Subtype.val ⁻¹' (B.chart i '' (G.surface.carrier ∩ closedBall 0 1))
  have hA : IsClosed A := B.isFramedSurface.isClosed.preimage continuous_subtypeVal
  have hJ : IsClosed J := (closed_innerImage' B i G).preimage continuous_subtypeVal
  have hAJ : A ∪ J = univ := eq_univ_of_forall fun x =>
    show x.val ∈ B.surface.carrier ∪ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) from
      graft.2.2.1 ▸ x.property
  have hAr : B.surface.carrier ⊆ range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe]
    exact outer_subset graft
  have hJr : B.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆
      range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe]
    exact inner_subset graft
  let eA : A ≃ₜ B.surface.carrier := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAr
  let eJ : J ≃ₜ Core G (unitEndRadius hG).radius :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr).trans
      (innerCoreHomeomorph' (B := B) (i := i) hG).symm
  let φB : A → Q := fun x => Quot.mk _ (Sum.inl (ConnectedComponents.mk (eA x)))
  let φG : J → Q := fun x => Quot.mk _ (Sum.inr (ConnectedComponents.mk (eJ x).val))
  have hφB : Continuous φB :=
    (continuous_of_discreteTopology
      (f := fun b : Sheet B => Quot.mk (GraftRel B i G) (Sum.inl b))).comp
      (ConnectedComponents.continuous_coe.comp eA.continuous)
  have hφG : Continuous φG :=
    (continuous_of_discreteTopology
      (f := fun g : Sheet G => Quot.mk (GraftRel B i G) (Sum.inr g))).comp
      (ConnectedComponents.continuous_coe.comp (continuous_subtypeVal.comp eJ.continuous))
  have hagree (x : D.surface.carrier) (hxA : x ∈ A) (hxJ : x ∈ J) :
      φB ⟨x, hxA⟩ = φG ⟨x, hxJ⟩ := by
    have hxI : x.val ∈ B.chart i '' linkSupport (B.link i) :=
      graft_intersection hG ▸ ⟨hxA, hxJ⟩
    obtain ⟨y, hy, hyx⟩ := hxI
    let z : linkSupport (B.link i) := ⟨y, hy⟩
    have heA : eA ⟨x, hxA⟩ = inputPoint B i z := Subtype.ext hyx.symm
    have heJ : (eJ ⟨x, hxJ⟩).val = (unitEndRadius hG).point z := by
      have h1 : B.chart i (eJ ⟨x, hxJ⟩).val.val = x.val := by
        have h := (innerCoreHomeomorph' (B := B) (i := i) hG).apply_symm_apply
          ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) ⟨x, hxJ⟩)
        exact congrArg Subtype.val h
      obtain ⟨U, -, hU, hinj, -⟩ := B.isBallChart i
      have hy_eq : (eJ ⟨x, hxJ⟩).val.val = y :=
        hinj (hU (mem_closedBall_zero_iff.mpr (eJ ⟨x, hxJ⟩).property))
          (hU (sphere_subset_closedBall z.property.2)) (h1.trans hyx.symm)
      apply Subtype.ext
      change (eJ ⟨x, hxJ⟩).val.val = (1 : ℝ) • y
      rw [one_smul, hy_eq]
    change Quot.mk (GraftRel B i G) (Sum.inl (ConnectedComponents.mk (eA ⟨x, hxA⟩))) =
      Quot.mk (GraftRel B i G) (Sum.inr (ConnectedComponents.mk (eJ ⟨x, hxJ⟩).val))
    rw [heA, heJ]
    exact Quot.sound ⟨.mk z, rfl, ((endRadius G).outputSheet_eq (unitEndRadius hG)).symm ▸ rfl⟩
  let φ : D.surface.carrier → Q := fun x =>
    if hx : x ∈ A then φB ⟨x, hx⟩ else φG ⟨x, (hAJ ▸ mem_univ x).resolve_left hx⟩
  have hφ_onA (x : D.surface.carrier) (hx : x ∈ A) : φ x = φB ⟨x, hx⟩ :=
    dite_eq_left hx
  have hφ_onJ (x : D.surface.carrier) (hx : x ∈ J) : φ x = φG ⟨x, hx⟩ := by
    by_cases hxa : x ∈ A
    · exact (dite_eq_left hxa).trans (hagree x hxa hx)
    · exact dite_eq_right hxa
  have hφ : Continuous φ := by
    rw [← continuousOn_univ, ← hAJ, continuousOn_union_iff_of_isClosed hA hJ]
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hφB.congr fun x => (hφ_onA x.val x.property).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hφG.congr fun x => (hφ_onJ x.val x.property).symm
  let fromD : Sheet D → Q := hφ.connectedComponentsLift
  refine {
    toFun := toD
    invFun := fromD
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    refine Quot.inductionOn q ?_
    rintro (b | g)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe b
      change φ (inclusion (outer_subset graft) x) = Quot.mk _ (Sum.inl (.mk x))
      rw [hφ_onA (inclusion (outer_subset graft) x) x.property]
      rfl
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe g
      let z := unitCoreEquiv hG y
      have hz_sheet : ConnectedComponents.mk z.val = ConnectedComponents.mk y :=
        unitCoreEquiv_component hG y
      change φ (graftPointG graft hG y) = Quot.mk _ (Sum.inr (.mk y))
      have hmem : graftPointG graft hG y ∈ J :=
        ⟨z.val.val, ⟨z.val.property, mem_closedBall_zero_iff.mpr z.property⟩, rfl⟩
      rw [hφ_onJ (graftPointG graft hG y) hmem]
      have heJ : eJ ⟨graftPointG graft hG y, hmem⟩ = z := by
        apply (innerCoreHomeomorph' (B := B) (i := i) hG).injective
        apply Subtype.ext
        have h := (innerCoreHomeomorph' (B := B) (i := i) hG).apply_symm_apply
          ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) ⟨graftPointG graft hG y, hmem⟩)
        exact congrArg Subtype.val h
      change Quot.mk _ (Sum.inr (ConnectedComponents.mk
        (eJ ⟨graftPointG graft hG y, hmem⟩).val)) = _
      rw [heJ, hz_sheet]
  · intro d
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
    change toD (φ x) = ConnectedComponents.mk x
    by_cases hxa : x ∈ A
    · rw [hφ_onA x hxa]
      change ConnectedComponents.mk (inclusion (outer_subset graft) (eA ⟨x, hxa⟩)) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext rfl
    · have hxj : x ∈ J := (hAJ ▸ mem_univ x).resolve_left hxa
      rw [hφ_onJ x hxj]
      change graftSheetG graft hG (ConnectedComponents.mk (eJ ⟨x, hxj⟩).val) =
        ConnectedComponents.mk x
      rw [graftSheetG_core_eq graft hG (eJ ⟨x, hxj⟩)]
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      have h := (innerCoreHomeomorph' (B := B) (i := i) hG).apply_symm_apply
        ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) ⟨x, hxj⟩)
      exact congrArg (Subtype.val : ↥(B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) → E4) h

@[simp] theorem sheetQuotientEquiv_inl (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (b : Sheet B) :
    sheetQuotientEquiv graft hG (Quot.mk _ (.inl b)) = graftSheetB graft b := by
  rfl

@[simp] theorem sheetQuotientEquiv_inr (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (g : Sheet G) :
    sheetQuotientEquiv graft hG (Quot.mk _ (.inr g)) = graftSheetG graft hG g := by
  rfl

/-- **Orientation bijection:** sheet colorings of the graft `D` are in exact bijection
with pairs `(sB, sG)` of sheet colorings of `B` and `G` agreeing on every seam circle
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
@[no_expose] def graftOrientations (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    (Sheet D → Bool) ≃
      {p : (Sheet B → Bool) × (Sheet G → Bool) //
        ∀ c : LinkComponent (B.link i),
          p.1 (inputSheet B i c) = p.2 ((endRadius G).outputSheet c)} where
  toFun sD :=
    ⟨(sD ∘ graftSheetB graft, sD ∘ graftSheetG graft hG), fun c =>
      congrArg sD (graftSheetB_inputSheet_eq_graftSheetG_outputSheet graft hG c)⟩
  invFun p :=
    (Quot.lift (Sum.elim p.val.1 p.val.2) (by
      rintro (b | g) (b' | g') h
      · exact h.elim
      · obtain ⟨c, rfl, rfl⟩ := h
        exact p.property c
      · exact h.elim
      · exact h.elim)) ∘ (sheetQuotientEquiv graft hG).symm
  left_inv sD := by
    funext d
    obtain ⟨q, rfl⟩ := (sheetQuotientEquiv graft hG).surjective d
    refine Quot.inductionOn q ?_
    rintro (b | g)
    · change Quot.lift _ _ ((sheetQuotientEquiv graft hG).symm
        (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inl b)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change Quot.lift _ _ ((sheetQuotientEquiv graft hG).symm
        (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inr g)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · funext b
      change Quot.lift _ _ ((sheetQuotientEquiv graft hG).symm
        (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inl b)))) = p.val.1 b
      rw [Equiv.symm_apply_apply]
      rfl
    · funext g
      change Quot.lift _ _ ((sheetQuotientEquiv graft hG).symm
        (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inr g)))) = p.val.2 g
      rw [Equiv.symm_apply_apply]
      rfl

@[simp] theorem graftOrientations_apply_fst (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (sD : Sheet D → Bool) :
    (graftOrientations graft hG sD).val.1 = sD ∘ graftSheetB graft := by
  rfl

@[simp] theorem graftOrientations_apply_snd (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (sD : Sheet D → Bool) :
    (graftOrientations graft hG sD).val.2 = sD ∘ graftSheetG graft hG := by
  rfl

end SheetGluing

section ComponentEuler

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

private abbrev RadialBand' (r R : ℝ) : Set E4 := {y | ‖y‖ ∈ Ioo r R}

private theorem norm_direction' {y : E4} (hy : 0 < ‖y‖) : ‖‖y‖⁻¹ • y‖ = 1 := by
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le), hy.ne']

@[no_expose] private def radialProduct' (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r) :
    (linkSupport K × Ioo r R) ≃ₜ ↥(K.cone ∩ RadialBand' r R) where
  toFun p :=
    have ht := hr.trans_lt p.2.property.1
    ⟨p.2.val • p.1.val, (K.smul_mem_cone _ ht _).mpr p.1.property.1,
      by simpa only [RadialBand', mem_ofPred_eq, norm_smul, Real.norm_of_nonneg ht.le,
        mem_sphere_zero_iff_norm.mp p.1.property.2, mul_one] using p.2.property⟩
  invFun y :=
    have hy := hr.trans_lt y.property.2.1
    (⟨‖y.val‖⁻¹ • y.val, (K.smul_mem_cone _ (inv_pos.mpr hy) _).mpr y.property.1,
      mem_sphere_zero_iff_norm.mpr (norm_direction' hy)⟩, ⟨‖y.val‖, y.property.2⟩)
  left_inv p := by
    have ht := hr.trans_lt p.2.property.1
    have hn : ‖p.2.val • p.1.val‖ = p.2.val := by
      simp [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp p.1.property.2]
    exact Prod.ext (Subtype.ext (by simp [hn, smul_smul, ht.ne'])) (Subtype.ext hn)
  right_inv y := Subtype.ext (by simp [smul_smul, (hr.trans_lt y.property.2.1).ne'])
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    (((continuous_norm.comp continuous_subtypeVal).inv₀
      (fun y => (hr.trans_lt y.property.2.1).ne')).smul continuous_subtypeVal
      |>.subtype_mk _).prodMk ((continuous_norm.comp continuous_subtypeVal).subtype_mk _)

private theorem norm_radialProduct' (K : FramedLink) {r R : ℝ} (hr : 0 ≤ r)
    (p : linkSupport K × Ioo r R) : ‖(radialProduct' K hr p).val‖ = p.2.val := by
  simp [radialProduct', norm_smul, Real.norm_of_nonneg (hr.trans p.2.property.1.le),
    mem_sphere_zero_iff_norm.mp p.1.property.2]

private theorem radialBand_subset_thickening' {δ : ℝ} (hr : 0 ≤ 1 - δ) :
    RadialBand' (1 - δ) (1 + δ) ⊆ thickening δ (sphere (0 : E4) 1) := by
  intro y hy
  have hy₀ := hr.trans_lt hy.1
  let z := ‖y‖⁻¹ • y
  have hz : z ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr (norm_direction' hy₀)
  have he : ‖y‖ • z = y := by simp [z, smul_smul, hy₀.ne']
  have hd : dist y z = |‖y‖ - 1| := by
    calc dist y z = ‖‖y‖ • z - (1 : ℝ) • z‖ := by rw [dist_eq_norm, he, one_smul]
      _ = |‖y‖ - 1| := by
        rw [← sub_smul, norm_smul, mem_sphere_zero_iff_norm.mp hz, mul_one, Real.norm_eq_abs]
  exact mem_thickening_iff.mpr ⟨z, hz, hd.symm ▸ abs_lt.mpr
    ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

@[no_expose] private def collarExtension' {X : Type} [TopologicalSpace X]
    {A B W : Set X} (hB : IsClosed B) (hW : IsOpen W) (hAB : A ∪ B = univ)
    (hseam : A ∩ B ⊆ W) (H : C(I × W, W))
    (hzero : ∀ x : W, (H (0, x)).val ∈ A)
    (hone : ∀ x : W, H (1, x) = x)
    (hfix : ∀ (t : I) (x : W), x.val ∈ A → H (t, x) = x) :
    ↥(Bᶜ ∪ W) ≃ₕ A := by
  classical
  let U := Bᶜ ∪ W
  have hAU : A ⊆ U := fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inr (hseam ⟨hx, hb⟩)
    · exact Or.inl hb
  have hBA (x : X) (hx : x ∉ B) : x ∈ A :=
    (show x ∈ A ∪ B from hAB ▸ mem_univ x).resolve_right hx
  let f : I × U → X := fun p =>
    if h : p.2.val ∈ W then (H (p.1, ⟨p.2.val, h⟩)).val else p.2.val
  let v : I × U → X := fun p => p.2.val
  have hv : Continuous v := continuous_subtypeVal.comp continuous_snd
  have hf : Continuous f := by
    rw [← continuousOn_univ]
    have hcover : v ⁻¹' Bᶜ ∪ v ⁻¹' W = univ := eq_univ_of_forall fun p => p.2.property
    rw [← hcover, continuousOn_union_iff_of_isOpen (hB.isOpen_compl.preimage hv) (hW.preimage hv)]
    constructor
    · apply hv.continuousOn.congr
      intro p hp
      by_cases h : p.2.val ∈ W
      · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix p.1 ⟨p.2.val, h⟩ (hBA _ hp)))
      · exact dite_eq_right h
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtypeVal.comp (H.continuous.comp
        ((continuous_fst.comp continuous_subtypeVal).prodMk
          ((hv.comp continuous_subtypeVal).subtype_mk fun p => p.property)))).congr
        fun p => by
          change (H (p.val.1, ⟨p.val.2.val, p.property⟩)).val = f p.val
          simp [f, show p.val.2.val ∈ W from p.property]
  have fU (p : I × U) : f p ∈ U := by
    by_cases h : p.2.val ∈ W
    · simpa only [f, dite_eq_left h] using (show _ ∈ U from Or.inr (H (p.1, ⟨p.2.val, h⟩)).property)
    · simpa only [f, dite_eq_right h] using p.2.property
  have fA (x : U) : f (0, x) ∈ A := by
    by_cases h : x.val ∈ W
    · simpa only [f, dite_eq_left h] using hzero ⟨x.val, h⟩
    · simpa only [f, dite_eq_right h] using hBA _ (x.property.resolve_right h)
  have ffix (t : I) (x : U) (hx : x.val ∈ A) : f (t, x) = x.val := by
    by_cases h : x.val ∈ W
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hfix t ⟨x.val, h⟩ hx))
    · exact dite_eq_right h
  have fone (x : U) : f (1, x) = x.val := by
    by_cases h : x.val ∈ W
    · exact (dite_eq_left h).trans (congrArg Subtype.val (hone ⟨x.val, h⟩))
    · exact dite_eq_right h
  exact {
    toFun := ⟨fun x => ⟨f (0, x), fA x⟩,
      (hf.comp (continuous_const.prodMk continuous_id)).subtype_mk fA⟩
    invFun := ⟨Set.inclusion hAU, continuous_inclusion hAU⟩
    left_inv := ⟨{
      toFun := fun p => ⟨f p, fU p⟩
      continuous_toFun := hf.subtype_mk fU
      map_zero_left := fun _ => rfl
      map_one_left := fun x => Subtype.ext (fone x) }⟩
    right_inv := ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := fun x => Subtype.ext (ffix 0 (Set.inclusion hAU x) x.property).symm
      map_one_left := fun _ => rfl }⟩ }

private theorem collarExtension'_comp {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A B W : Set X} (hB : IsClosed B) (hW : IsOpen W) (hAB : A ∪ B = univ)
    (hseam : A ∩ B ⊆ W) (H : C(I × W, W))
    (hzero : ∀ x : W, (H (0, x)).val ∈ A)
    (hone : ∀ x : W, H (1, x) = x)
    (hfix : ∀ (t : I) (x : W), x.val ∈ A → H (t, x) = x)
    (x : ↥(Bᶜ ∪ W)) :
    ConnectedComponents.mk (collarExtension' hB hW hAB hseam H hzero hone hfix x).val =
      ConnectedComponents.mk x.val := by
  let e := collarExtension' hB hW hAB hseam H hzero hone hfix
  obtain ⟨K⟩ := e.left_inv
  have hcont : Continuous (fun t : I => ConnectedComponents.mk (K (t, x)).val) :=
    ConnectedComponents.continuous_coe.comp
      (continuous_subtypeVal.comp (K.continuous.comp (continuous_id.prodMk continuous_const)))
  calc ConnectedComponents.mk (e x).val
      = ConnectedComponents.mk (e.invFun (e x)).val := rfl
    _ = ConnectedComponents.mk (K (0, x)).val := congrArg (fun u => ConnectedComponents.mk u.val)
        (K.apply_zero x).symm
    _ = ConnectedComponents.mk (K (1, x)).val := hcont.isConst_of_preconnectedSpace 0 1
    _ = ConnectedComponents.mk x.val := congrArg (fun u => ConnectedComponents.mk u.val)
        (K.apply_one x)

@[no_expose] private def bandHomotopy' {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) : C(I × X, X) :=
  let f := fun p : I × X =>
    AffineMap.lineMap (q (e.symm p.2).2).val (e.symm p.2).2.val p.1.val
  have hf : Continuous f := by
    simp only [f, AffineMap.lineMap_apply_module, smul_eq_mul]
    fun_prop
  ⟨fun p => e ((e.symm p.2).1, ⟨f p, (convex_Ioo r R).lineMap_mem
      (q (e.symm p.2).2).property (e.symm p.2).2.property p.1.property⟩),
    e.continuous.comp ((e.symm.continuous.comp continuous_snd).fst.prodMk (hf.subtype_mk _))⟩

private theorem bandHomotopy'_zero {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    bandHomotopy' e q (0, x) = e ((e.symm x).1, q (e.symm x).2) :=
  congrArg e (Prod.ext rfl (Subtype.ext (by simp)))

private theorem bandHomotopy'_one {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R)) (x : X) :
    bandHomotopy' e q (1, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  exact congrArg e (Prod.ext rfl (Subtype.ext (by simp)))

private theorem bandHomotopy'_fixed {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (q : C(Ioo r R, Ioo r R))
    (t : I) (x : X) (hx : q (e.symm x).2 = (e.symm x).2) :
    bandHomotopy' e q (t, x) = x := by
  conv_rhs => rw [← e.apply_symm_apply x]
  refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
  change AffineMap.lineMap (q (e.symm x).2).val (e.symm x).2.val t.val = (e.symm x).2.val
  simp [hx]

@[no_expose] private def bandOverlap' {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {r R : ℝ} (e : (S × Ioo r R) ≃ₜ X) (u : Ioo r R) : X ≃ₕ S where
  toFun := ⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩
  invFun := ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩
  left_inv := ⟨{
    toContinuousMap := bandHomotopy' e ⟨fun _ => u, continuous_const⟩
    map_zero_left := bandHomotopy'_zero e _
    map_one_left := bandHomotopy'_one e _ }⟩
  right_inv := by
    have heq :
        (⟨fun x => (e.symm x).1, e.symm.continuous.fst⟩ : C(X, S)).comp
          ⟨fun z => e (z, u), e.continuous.comp (continuous_id.prodMk continuous_const)⟩ =
          ContinuousMap.id S := by
      ext z
      exact congrArg Prod.fst (e.symm_apply_apply (z, u))
    rw [heq]

private theorem exists_graftBand' (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    ∃ (r R : ℝ) (hr : r < 1) (hR : 1 < R) (W : Set D.surface.carrier) (_ : IsOpen W)
      (e : (linkSupport (B.link i) × Ioo r R) ≃ₜ W),
      (Subtype.val ⁻¹' B.surface.carrier ∩
        Subtype.val ⁻¹' (B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) : Set D.surface.carrier)
        ⊆ W ∧
      (∀ p, (e p).val.val ∈ B.surface.carrier ↔ 1 ≤ p.2.val) ∧
      (∀ p, (e p).val.val ∈ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) ↔ p.2.val ≤ 1) ∧
      (∀ z : linkSupport (B.link i), (e (z, ⟨1, hr, hR⟩)).val.val = B.chart i z.val) := by
  obtain ⟨Φ, hΦ, heq⟩ := exists_inputPartialDiffeomorph (B.isBallChart i)
  let E := Φ.toOpenPartialHomeomorph
  obtain ⟨V, hV, hSV, hmodel⟩ := eventually_nhdsSet_iff_exists.mp (B.collar i)
  obtain ⟨δ, hδ, hband⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open
    (hV.inter E.open_source) (fun y hy => ⟨hSV hy, hΦ (sphere_subset_closedBall hy)⟩)
  obtain ⟨g, hg, hcone⟩ := hG.2
  let ε := min δ ((1 - max 0 g) / 2)
  have hε : 0 < ε := lt_min hδ (by linarith [max_lt (show (0 : ℝ) < 1 by norm_num) hg])
  let r := 1 - ε
  let R := 1 + ε
  have hr : max 0 g ≤ r := by
    dsimp [r, ε]
    linarith [min_le_right δ ((1 - max 0 g) / 2), max_lt (show (0 : ℝ) < 1 by norm_num) hg]
  have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr
  let T := RadialBand' r R
  have hopen : IsOpen T := isOpen_Ioo.preimage continuous_norm
  have hTV : T ⊆ V ∩ E.source := fun y hy =>
    hband (thickening_mono (min_le_left _ _) _ (radialBand_subset_thickening' hr₀ hy))
  let P := (B.link i).cone ∩ T
  let W := (Subtype.val : D.surface.carrier → E4) ⁻¹' (E '' T)
  have houter (y : E4) (hy : y ∈ T) :
      E y ∈ B.surface.carrier ↔ y ∈ (B.link i).cone ∧ 1 ≤ ‖y‖ := by
    rw [show E y = B.chart i y from heq (hTV hy).2]
    by_cases h : 1 ≤ ‖y‖
    · simp only [h, and_true, (hmodel y (hTV hy).1).2 h]
    · exact iff_of_false (fun hx => Set.disjoint_left.mp B.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.mpr (lt_of_not_ge h))⟩))
        (fun hx => h hx.2)
  have hinner (y : E4) (hy : y ∈ T) :
      E y ∈ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) ↔ y ∈ (B.link i).cone ∧ ‖y‖ ≤ 1 := by
    constructor
    · rintro ⟨z, ⟨hz, hz₁⟩, hzy⟩
      have hzΦ : z ∈ E.source := hΦ hz₁
      have h : z = y := E.injOn hzΦ (hTV hy).2 ((heq hzΦ).trans hzy)
      subst z
      exact ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mp hz,
        mem_closedBall_zero_iff.mp hz₁⟩
    · rintro ⟨hc, h₁⟩
      exact ⟨y, ⟨(hcone y ((le_max_right _ _).trans (hr.trans hy.1.le))).2.mpr hc,
        mem_closedBall_zero_iff.mpr h₁⟩, (heq (hTV hy).2).symm⟩
  have hgraft (y : E4) (hy : y ∈ T) : E y ∈ D.surface.carrier ↔ y ∈ (B.link i).cone := by
    rw [graft.2.2.1, mem_union, houter y hy, hinner y hy, ← and_or_left]
    simp [le_total 1 ‖y‖]
  have himage : E '' P = D.surface.carrier ∩ E '' T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hgraft y hy.2).mpr hy.1, ⟨y, hy.2, rfl⟩⟩
    · rintro ⟨hx, y, hy, rfl⟩
      exact ⟨y, ⟨(hgraft y hy).mp hx, hy⟩, rfl⟩
  let toImg : P ≃ₜ ↥(D.surface.carrier ∩ E '' T) :=
    E.homeomorphOfImageSubsetSource (inter_subset_right.trans fun _ hy => (hTV hy).2) himage
  let fromImg : ↥(D.surface.carrier ∩ E '' T) ≃ₜ W :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let e := (radialProduct' (B.link i) hr₀).trans (toImg.trans fromImg)
  have hcoe (p : linkSupport (B.link i) × Ioo r R) :
      (e p).val.val = E (radialProduct' (B.link i) hr₀ p).val := rfl
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hR1 : 1 < R := by dsimp [R]; linarith
  refine ⟨r, R, hr1, hR1, W,
    (E.isOpen_image_of_subset_source hopen fun _ hy => (hTV hy).2).preimage continuous_subtypeVal,
    e, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change x.val ∈ E '' T
    obtain ⟨y, hy, hyx⟩ := show x.val ∈ B.chart i '' linkSupport (B.link i) from
      graft_intersection hG ▸ hx
    have hn := mem_sphere_zero_iff_norm.mp hy.2
    have hyT : y ∈ T := by change r < ‖y‖ ∧ ‖y‖ < R; rw [hn]; exact ⟨hr1, hR1⟩
    exact ⟨y, hyT, (heq (hTV hyT).2).trans hyx⟩
  · intro p
    let y := radialProduct' (B.link i) hr₀ p
    rw [hcoe, houter _ y.property.2, norm_radialProduct']
    exact and_iff_right y.property.1
  · intro p
    let y := radialProduct' (B.link i) hr₀ p
    rw [hcoe, hinner _ y.property.2, norm_radialProduct']
    exact and_iff_right y.property.1
  · intro z
    let y := radialProduct' (B.link i) hr₀ (z, ⟨1, hr1, hR1⟩)
    rw [hcoe, show E y.val = B.chart i y.val from heq (hTV y.property.2).2]
    change B.chart i ((1 : ℝ) • z.val) = B.chart i z.val
    rw [one_smul]

/-- The thickened collar cover of a multi-sheet graft preserves the sheet
projection into `Sheet D` on all three homotopy equivalences
(F l.1294–1306, 1351–1354). -/
theorem exists_graft_fiber_openCover (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall) :
    ∃ (U V : Set D.surface.carrier), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      (∃ eU : U ≃ₕ B.surface.carrier,
        ∀ x : U, graftSheetB graft (ConnectedComponents.mk (eU x)) = ConnectedComponents.mk x.val) ∧
      (∃ eV : V ≃ₕ G.surface.carrier,
        ∀ x : V, graftSheetG graft hG (ConnectedComponents.mk (eV x)) =
          ConnectedComponents.mk x.val) ∧
      (∃ eW : ↥(U ∩ V) ≃ₕ linkSupport (B.link i),
        ∀ x : ↥(U ∩ V),
          graftSheetB graft (inputSheet B i (ConnectedComponents.mk (eW x))) =
            ConnectedComponents.mk x.val) := by
  let := locallyConnected_carrier D
  obtain ⟨r, R, hr, hR, W, hW, e, hseam, houter, hinner, hone⟩ := exists_graftBand' graft hG
  let A : Set D.surface.carrier := Subtype.val ⁻¹' B.surface.carrier
  let J : Set D.surface.carrier :=
    Subtype.val ⁻¹' (B.chart i '' (G.surface.carrier ∩ closedBall 0 1))
  let U := Jᶜ ∪ W
  let V := Aᶜ ∪ W
  have hA : IsClosed A := B.isFramedSurface.isClosed.preimage continuous_subtypeVal
  have hJ : IsClosed J := (closed_innerImage' B i G).preimage continuous_subtypeVal
  have hAJ : A ∪ J = univ := eq_univ_of_forall fun x =>
    show x.val ∈ B.surface.carrier ∪ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) from
      graft.2.2.1 ▸ x.property
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ha : x ∈ A
    · by_cases hj : x ∈ J
      · exact Or.inl (Or.inr (hseam ⟨ha, hj⟩))
      · exact Or.inl (Or.inl hj)
    · exact Or.inr (Or.inl ha)
  have hOverlap : U ∩ V = W := by
    ext x
    have hx : x ∈ A ∪ J := hAJ ▸ mem_univ x
    change ((x ∉ J ∨ x ∈ W) ∧ (x ∉ A ∨ x ∈ W)) ↔ x ∈ W
    change x ∈ A ∨ x ∈ J at hx
    tauto
  let qA : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨max 1 u.val,
    lt_max_of_lt_left hr, max_lt hR u.property.2⟩,
    (continuous_const.max continuous_subtypeVal).subtype_mk _⟩
  let qJ : C(Ioo r R, Ioo r R) := ⟨fun u => ⟨min 1 u.val,
    lt_min hr u.property.1, min_lt_of_left_lt hR⟩,
    (continuous_const.min continuous_subtypeVal).subtype_mk _⟩
  have hA0 (x : W) : (bandHomotopy' e qA (0, x)).val ∈ A := by
    rw [bandHomotopy'_zero]
    exact (houter ((e.symm x).1, qA (e.symm x).2)).mpr (le_max_left _ _)
  have hJ0 (x : W) : (bandHomotopy' e qJ (0, x)).val ∈ J := by
    rw [bandHomotopy'_zero]
    exact (hinner ((e.symm x).1, qJ (e.symm x).2)).mpr (min_le_left _ _)
  have hAf (t : I) (x : W) (hx : x.val ∈ A) : bandHomotopy' e qA (t, x) = x := by
    have hx' : (e (e.symm x)).val.val ∈ B.surface.carrier := by
      simpa only [e.apply_symm_apply] using show x.val.val ∈ B.surface.carrier from hx
    exact bandHomotopy'_fixed e qA t x (Subtype.ext (max_eq_right ((houter (e.symm x)).mp hx')))
  have hJf (t : I) (x : W) (hx : x.val ∈ J) : bandHomotopy' e qJ (t, x) = x := by
    have hx' : (e (e.symm x)).val.val ∈ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) := by
      simpa only [e.apply_symm_apply] using
        show x.val.val ∈ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) from hx
    exact bandHomotopy'_fixed e qJ t x (Subtype.ext (min_eq_right ((hinner (e.symm x)).mp hx')))
  have hAr : B.surface.carrier ⊆ range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe]; exact outer_subset graft
  have hJr : B.chart i '' (G.surface.carrier ∩ closedBall 0 1) ⊆
      range (Subtype.val : D.surface.carrier → E4) := by
    rw [Subtype.range_coe]; exact inner_subset graft
  let eA : A ≃ₜ B.surface.carrier := IsEmbedding.subtypeVal.homeomorphOfSubsetRange hAr
  let eJ : J ≃ₜ Core G (unitEndRadius hG).radius :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr).trans
      (innerCoreHomeomorph' (B := B) (i := i) hG).symm
  let cU := collarExtension' hJ hW hAJ hseam _ hA0 (bandHomotopy'_one e qA) hAf
  let cV := collarExtension' hA hW ((union_comm J A).trans hAJ) (inter_comm A J ▸ hseam) _
    hJ0 (bandHomotopy'_one e qJ) hJf
  let eU : U ≃ₕ B.surface.carrier := cU.trans eA.toHomotopyEquiv
  let eV : V ≃ₕ G.surface.carrier :=
    cV.trans (eJ.toHomotopyEquiv.trans (unitCoreEquiv hG).symm)
  let eW : ↥(U ∩ V) ≃ₕ linkSupport (B.link i) :=
    (Homeomorph.setCongr hOverlap).toHomotopyEquiv.trans (bandOverlap' e ⟨1, hr, hR⟩)
  refine ⟨U, V, hJ.isOpen_compl.union hW, hA.isOpen_compl.union hW, hcover,
    ⟨eU, ?_⟩, ⟨eV, ?_⟩, ⟨eW, ?_⟩⟩
  · intro x
    have h1 : graftSheetB graft (ConnectedComponents.mk (eA (cU x))) =
        ConnectedComponents.mk (cU x).val := by
      change ConnectedComponents.mk (inclusion (outer_subset graft) (eA (cU x))) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext rfl
    exact h1.trans (collarExtension'_comp hJ hW hAJ hseam _ hA0 (bandHomotopy'_one e qA) hAf x)
  · intro x
    have h1 : graftSheetG graft hG (ConnectedComponents.mk (eJ (cV x)).val) =
        ConnectedComponents.mk (cV x).val := by
      rw [graftSheetG_core_eq graft hG (eJ (cV x))]
      apply congrArg ConnectedComponents.mk
      apply Subtype.ext
      have h := (innerCoreHomeomorph' (B := B) (i := i) hG).apply_symm_apply
        ((IsEmbedding.subtypeVal.homeomorphOfSubsetRange hJr) (cV x))
      exact congrArg (Subtype.val : ↥(B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) → E4) h
    exact h1.trans (collarExtension'_comp hA hW ((union_comm J A).trans hAJ)
      (inter_comm A J ▸ hseam) _ hJ0 (bandHomotopy'_one e qJ) hJf x)
  · intro x
    let w : W := Homeomorph.setCongr hOverlap x
    have h1 : graftSheetB graft (inputSheet B i (ConnectedComponents.mk (e.symm w).1)) =
        ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val := by
      change ConnectedComponents.mk
        (inclusion (outer_subset graft) (inputPoint B i (e.symm w).1)) = _
      apply congrArg ConnectedComponents.mk
      exact Subtype.ext (hone (e.symm w).1).symm
    have h2 : ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val =
        ConnectedComponents.mk w.val := by
      let : PreconnectedSpace (Ioo r R) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      have hcont : Continuous (fun t : Ioo r R =>
          ConnectedComponents.mk (e ((e.symm w).1, t)).val) :=
        ConnectedComponents.continuous_coe.comp
          (continuous_subtypeVal.comp
            (e.continuous.comp (continuous_const.prodMk continuous_id)))
      calc ConnectedComponents.mk (e ((e.symm w).1, ⟨1, hr, hR⟩)).val
          = ConnectedComponents.mk (e ((e.symm w).1, (e.symm w).2)).val :=
            hcont.isConst_of_preconnectedSpace ⟨1, hr, hR⟩ (e.symm w).2
        _ = ConnectedComponents.mk w.val := by
            congr 2
            exact e.apply_symm_apply w
    exact h1.trans h2

attribute [local instance] finite_sheet

open Classical in
/-- **Componentwise Euler additivity along an arbitrary multi-circle seam:**
for every glued sheet `d : Sheet D`, its Euler number is the sum of the Euler
numbers of all `B`-sheets and `G`-sheets mapping to `d`, with no connectedness
or single-circle seam restrictions (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem sheetEuler_graft_component (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    sheetEuler D d =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g) := by
  let := locallyConnected_carrier B
  let := locallyConnected_carrier G
  let := locallyConnected_carrier D
  let := Movie.locallyConnectedSpace_linkSupport (B.link i)
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (Sheet D)
  obtain ⟨U, V, hU, hV, hUV, ⟨eU, hcommU⟩, ⟨eV, hcommV⟩, ⟨eW, hcommW⟩⟩ :=
    exists_graft_fiber_openCover graft hG
  let Dd := {x : D.surface.carrier // ConnectedComponents.mk x = d}
  let Ud : Set Dd := Subtype.val ⁻¹' U
  let Vd : Set Dd := Subtype.val ⁻¹' V
  have hUd : IsOpen Ud := hU.preimage continuous_subtypeVal
  have hVd : IsOpen Vd := hV.preimage continuous_subtypeVal
  have hUVd : Ud ∪ Vd = univ := by
    ext x
    have hx : x.val ∈ U ∪ V := hUV ▸ mem_univ x.val
    simpa [Ud, Vd] using hx
  let rU : Ud ≃ₜ {x : U // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let rV : Vd ≃ₜ {x : V // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let rW : ↥(Ud ∩ Vd) ≃ₜ {x : ↥(U ∩ V) // ConnectedComponents.mk x.val = d} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  let fU : Ud ≃ₕ {y : B.surface.carrier // graftSheetB graft (ConnectedComponents.mk y) = d} :=
    rU.toHomotopyEquiv.trans (restrictFiber eU
      (fun x : U => ConnectedComponents.mk x.val)
      (fun y : B.surface.carrier => graftSheetB graft (ConnectedComponents.mk y))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)
      hcommU d)
  let fV : Vd ≃ₕ {y : G.surface.carrier // graftSheetG graft hG (ConnectedComponents.mk y) = d} :=
    rV.toHomotopyEquiv.trans (restrictFiber eV
      (fun x : V => ConnectedComponents.mk x.val)
      (fun y : G.surface.carrier => graftSheetG graft hG (ConnectedComponents.mk y))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      (continuous_of_discreteTopology.comp ConnectedComponents.continuous_coe)
      hcommV d)
  let fW : ↥(Ud ∩ Vd) ≃ₕ
      {z : linkSupport (B.link i) //
        graftSheetB graft (inputSheet B i (ConnectedComponents.mk z)) = d} :=
    rW.toHomotopyEquiv.trans (restrictFiber eW
      (fun x : ↥(U ∩ V) => ConnectedComponents.mk x.val)
      (fun z : linkSupport (B.link i) =>
        graftSheetB graft (inputSheet B i (ConnectedComponents.mk z)))
      (ConnectedComponents.continuous_coe.comp continuous_subtypeVal)
      ((continuous_of_discreteTopology
        (f := fun c : LinkComponent (B.link i) => graftSheetB graft (inputSheet B i c))).comp
        ConnectedComponents.continuous_coe)
      hcommW d)
  let := (finiteSurfaceType_sheetUnion D (fun c => c = d)).finiteCW
  let := (finiteSurfaceType_sheetUnion B (fun b => graftSheetB graft b = d)).finiteCW
  let := (finiteSurfaceType_sheetUnion G (fun g => graftSheetG graft hG g = d)).finiteCW
  obtain ⟨_, hSzero⟩ := eulerChar_linkSupport_clopen (B.link i)
    (fun c => graftSheetB graft (inputSheet B i c) = d)
  let := fU.finiteCWType
  let := fV.finiteCWType
  let := fW.finiteCWType
  have hMV := eulerChar_add_eulerChar_inter_of_union_eq_univ hUd hVd hUVd
  rw [fW.eulerChar_eq, hSzero, add_zero, fU.eulerChar_eq, fV.eulerChar_eq] at hMV
  have hD := eulerChar_sheetUnion D (fun c => c = d)
  have hB := eulerChar_sheetUnion B (fun b => graftSheetB graft b = d)
  have hG' := eulerChar_sheetUnion G (fun g => graftSheetG graft hG g = d)
  rw [hD, hB, hG'] at hMV
  have hsing : ∑ c ∈ Finset.univ.filter (fun c => c = d), sheetEuler D c = sheetEuler D d := by
    rw [Finset.sum_eq_single d]
    · intro c hc hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact (hne hc).elim
    · simp
  rwa [hsing] at hMV

end ComponentEuler

end ExoticS4.Movie.LeeFilling
