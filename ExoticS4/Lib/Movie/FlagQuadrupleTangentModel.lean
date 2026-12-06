module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleTangent
public import ExoticS4.Lib.Movie.FlagQuadrupleGraphDeformation

/-!
# The affine MM10 catalogue model of a physical quadruple

F lines 587–601. On the lifted graph patches, transfer the velocity tests
from the actual source configuration to the four tangent plane equations.
The rank-safe tangent classifier then selects both moduli and the sheet labels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch

open Filter Function Set ExceptionalQuadruple ExceptionalQuadruple.Tangent
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}

/-- The outer time, movie height and braid coordinate on the graph base. -/
abbrev Base := ℝ × FlagSourcePlane

/-- Forget the lateral coordinate of a physical velocity. -/
def base : Space →L[ℝ] Base :=
  let st := ContinuousLinearMap.fst ℝ Plane Plane
  let xy := ContinuousLinearMap.snd ℝ Plane Plane
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp st).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp st).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp xy))

/-- The lateral velocity of one sheet along a displacement of the graph base. -/
def lateral (P : QuadrupleGraphPatch A q c) (i : Fin 4) : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.proj (R := ℝ) i).comp
    ((fderiv ℝ P.graph 0).comp base))

/-- The four linear defining equations of the tangent graphs, in the common
physical braid coordinates (outer time, height, braid coordinate, lateral position). -/
def tangentRows (P : QuadrupleGraphPatch A q c) : Space →L[ℝ] Rows :=
  .pi fun i => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ Plane Plane) - P.lateral i

private def sourcePoint (P : QuadrupleGraphPatch A q c) (i : Fin 4) (v : Space) :=
  (P.charts i).source (braidCenter q c + base v)

private def sheetD (i : Fin 4) : Base →L[ℝ] FlagProjectionSpace :=
  fderiv ℝ (fun z => (A.sourceLift (q.val.2 i) z).1)
    (q.val.1, chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i))

private def sourceV (P : QuadrupleGraphPatch A q c) (i : Fin 4) (v : Space) : FlagSourcePlane :=
  fderiv ℝ (P.sourcePoint i) 0 v

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

private theorem has_sheetD (i : Fin 4) : HasFDerivAt (fun z => (A.sourceLift (q.val.2 i) z).1)
    (sheetD (q := q) i) (q.val.1, chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i)) :=
  ((A.contDiffAt_sourceLift q.val.1 (q.val.2 i)).fst.differentiableAt (by simp)).hasFDerivAt

private theorem projected_velocity (P : QuadrupleGraphPatch A q c) (v : Space) (i : Fin 4)
    (he : P.tangentRows v i = 0) :
    sheetD (q := q) i (v.1.1, P.sourceV i v) = (v.2.1 + c * v.2.2, -v.2.2, v.1.2) := by
  let s (v : Space) := q.val.1 + v.1.1
  let g (v : Space) := (P.graph (base v) i).1
  let t (v : Space) := (braidCenter q c).2.1 + v.1.2
  let b (v : Space) := (braidCenter q c).2.2 + v.2.1
  let Q := fun y : Base => (A.sourceLift (q.val.2 i) y).1
  have hv : ContDiff ℝ ∞ (P.sourcePoint i) :=
    (P.charts i).smooth.comp (contDiff_const.add base.contDiff)
  have hp0 : P.sourcePoint i 0 = chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i) := by
    simp [sourcePoint, P.source_center]
  have h₀ : (s 0, P.sourcePoint i 0) = (q.val.1, chartAt FlagSourcePlane (q.val.2 i) (q.val.2 i)) :=
    Prod.ext (by simp [s]) hp0
  let p₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let p₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ Plane Plane)
  let p₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have hs : HasFDerivAt s p₁ 0 := p₁.hasFDerivAt.const_add _
  have ht : HasFDerivAt t p₂ 0 := p₂.hasFDerivAt.const_add _
  have hb : HasFDerivAt b p₃ 0 := p₃.hasFDerivAt.const_add _
  have hg : HasFDerivAt g (P.lateral i) 0 := by
    have hs := P.smooth.differentiable (by simp) 0 |>.hasFDerivAt
    have hc := (hasFDerivAt_apply (𝕜 := ℝ) i (P.graph 0)).comp 0 hs
    convert (hc.fst.comp (f := base) 0 (by simpa using (base.hasFDerivAt (x := 0)))) using 1
    · rfl
    · rfl
  have hQ : HasFDerivAt Q (sheetD (q := q) i) (s 0, P.sourcePoint i 0) := h₀.symm ▸ has_sheetD i
  have left := hQ.comp (f := fun v => (s v, P.sourcePoint i v)) 0
    (hs.prodMk (hv.differentiable (by simp) _).hasFDerivAt)
  have right := (hb.add (hg.const_mul c)).prodMk (hg.neg.prodMk ht)
  have near : (fun v => Q (s v, P.sourcePoint i v)) =ᶠ[𝓝 0]
      fun v => (b v + c * g v, -g v, t v) := by
    have hlim : Tendsto base (𝓝 0) (𝓝 0) := by simpa using (base.continuous.tendsto 0)
    filter_upwards [hlim.eventually P.lifts] with w hw
    exact congrArg Prod.fst (hw i)
  have hd := DFunLike.congr_fun ((left.congr_of_eventuallyEq near.symm).unique right) v
  change v.2.2 - P.lateral i v = 0 at he
  simpa only [← sub_eq_zero.mp he] using (show sheetD (q := q) i (v.1.1, P.sourceV i v) =
    (v.2.1 + c * P.lateral i v, -(P.lateral i v), v.1.2) from hd)


private theorem zero_of_source (P : QuadrupleGraphPatch A q c) {v : Space} (i : Fin 4)
    (he : P.tangentRows v i = 0) (hs : v.1.1 = 0) (hp : P.sourceV i v = 0) : v = 0 := by
  have h := P.projected_velocity v i he
  rw [hs, hp, show ((0, 0) : Base) = 0 from rfl, map_zero] at h
  have hl : v.2.2 = 0 := by simpa using (congrArg (fun w : FlagProjectionSpace => w.2.1) h).symm
  have ht : v.1.2 = 0 := (congrArg (fun w : FlagProjectionSpace => w.2.2) h).symm
  have hb : v.2.1 = 0 := by simpa [hl] using (congrArg Prod.fst h).symm
  exact Prod.ext (Prod.ext hs ht) (Prod.ext hb hl)

private abbrev Config (n : ℕ) := ℝ × (Fin n → FlagSourcePlane)

private def center {n : ℕ} (idx : Fin n → Fin 4) : Config n :=
  (q.val.1, fun j => chartAt FlagSourcePlane (q.val.2 (idx j)) (q.val.2 (idx j)))

private def select {n : ℕ} (j : Fin n) : Config n →L[ℝ] Base :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.proj (R := ℝ) j).comp
    (ContinuousLinearMap.snd ℝ _ _))

private theorem has_configSheet {n : ℕ} (idx : Fin n → Fin 4) (j : Fin n) :
    HasFDerivAt (fun w : Config n => (A.sourceLift (q.val.2 (idx j)) (w.1, w.2 j)).1)
      ((sheetD (q := q) (idx j)).comp (select j)) (center (q := q) idx) :=
  (has_sheetD (q := q) (idx j)).comp (f := select j) (center (q := q) idx) (select j).hasFDerivAt

private theorem config_difference {k : ℕ} (idx : Fin (k + 1) → Fin 4) (w : Config (k + 1))
    (j : Fin k) :
    fderiv ℝ (A.multipleDifference (q.val.2 ∘ idx)) (center (q := q) idx) w j =
      sheetD (q := q) (idx j.succ) (w.1, w.2 j.succ) - sheetD (q := q) (idx 0) (w.1, w.2 0) := by
  have hd := hasFDerivAt_pi.mpr (fun j : Fin k =>
    (has_configSheet (q := q) idx j.succ).sub (has_configSheet (q := q) idx 0))
  exact congrFun (DFunLike.congr_fun hd.fderiv w) j

private theorem tangentRows_invertible (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    P.tangentRows.IsInvertible := by
  apply (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by
    simp [Space, Plane, Rows, Module.finrank_prod])).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he (i : Fin 4) : P.tangentRows v i = 0 := congrFun hv i
  let d := fderiv ℝ (A.multipleDifference q.val.2) (center (q := q) id)
  have hi := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq (A := d)
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
      Module.finrank_prod])).mpr (h.regular_multiple 3 (by decide) (by decide) q hs hq) |>.injective
  let w : Config 4 := (v.1.1, fun i => P.sourceV i v)
  have zero : d w = 0 := by
    funext j
    exact (config_difference (q := q) id w j).trans (by
      simp only [id_eq, w, P.projected_velocity v _ (he _), sub_self, Pi.zero_apply])
  have hw : w = 0 := hi (zero.trans d.map_zero.symm)
  exact P.zero_of_source 0 (he 0) (congrArg Prod.fst hw) (congrArg (fun z : Config 4 => z.2 0) hw)


private theorem fixed_triple_kernel (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) (i : Fin 4)
    (v : Space) (hv : v.1.1 = 0) (he : ∀ j, j ≠ i → P.tangentRows v j = 0) : v = 0 := by
  let idx := i.succAboveEmb
  let x := q.val.2 ∘ idx
  let d := fderiv ℝ (fun w => A.multipleDifference x (q.val.1, w)) (center (q := q) idx).2
  have hi := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq (A := d)
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
      Module.finrank_prod])).mpr (h.quadruple_triple_regular q hs hq idx) |>.injective
  let w (j : Fin 3) := P.sourceV (idx j) v
  have eqn (j : Fin 3) : P.tangentRows v (idx j) = 0 := he _ (Fin.succAbove_ne _ _)
  have zero : d w = 0 := by
    have hd : d = _ := A.fderiv_multipleDifference_atTime q.val.1 x
    rw [hd]
    funext j
    exact (config_difference (q := q) idx (0, w) j).trans (by
      simp only [w, ← hv, P.projected_velocity v _ (eqn _), sub_self, Pi.zero_apply])
  exact P.zero_of_source (idx 0) (eqn 0) hv (congrFun (hi (zero.trans d.map_zero.symm)) 0)

private theorem fixed_pair_kernel (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) (i j : Fin 4)
    (hij : i ≠ j) (v : Space) (hv : v.1.1 = 0) (ht : v.1.2 = 0)
    (h₀ : P.tangentRows v i = 0) (h₁ : P.tangentRows v j = 0) : v = 0 := by
  let idx : Fin 2 ↪ Fin 4 := ⟨![i,j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩
  let x := q.val.2 ∘ idx
  let z := (center (q := q) idx).2
  let g (w : Fin 2 → FlagSourcePlane) := (A.multipleDifference x (q.val.1, w),
    A.height q.val.1 ((chartAt FlagSourcePlane (x 0)).symm (w 0)))
  let d := fderiv ℝ g z
  have hi := (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq (A := d)
    (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
      Module.finrank_prod])).mpr (h.quadruple_still_transverse q hs hq idx) |>.injective
  let w (k : Fin 2) := P.sourceV (idx k) v
  have eqn (k : Fin 2) : P.tangentRows v (idx k) = 0 := by fin_cases k <;> assumption
  have hp := hasFDerivAt_prodMk_right (𝕜 := ℝ) q.val.1 z
  have hd := ((A.contDiffAt_multipleDifference q.val.1 x).differentiableAt (by simp)).hasFDerivAt
  have hdg := (hd.comp z hp).prodMk (((has_configSheet (q := q) idx 0).comp z hp).snd.snd)
  have rew : d = _ := (show HasFDerivAt g _ z from hdg).fderiv
  have zero : d w = 0 := by
    rw [rew]
    apply Prod.ext
    · funext a
      change _ = (0 : FlagProjectionSpace)
      exact (config_difference (q := q) idx (0, w) a).trans (by
        simp only [w, ← hv, P.projected_velocity v _ (eqn _), sub_self])
    · exact (congrArg (fun z : FlagProjectionSpace => z.2.2)
        (show sheetD (q := q) i (0, P.sourceV i v) = _ from
          hv ▸ P.projected_velocity v i h₀)).trans ht
  exact P.zero_of_source i h₀ hv (congrFun (hi (zero.trans d.map_zero.symm)) 0)

/-- The physical pair and triple tests descend to the signed tangent row
coordinates for every choice of the row equivalence. -/
theorem ranked_tangent_rows (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core)
    (F : Space ≃ₗ[ℝ] Rows) (he : ∀ v, F v = P.tangentRows v) : Ranked F outerRef heightRef := by
  constructor
  · intro i v hv hall
    apply P.fixed_triple_kernel h hs hq i v hv
    intro j hj
    rw [← he]
    exact hall j hj
  · intro i j hij v hs' ht h₀ h₁
    apply P.fixed_pair_kernel h hs hq i j hij v hs' ht <;> rw [← he]
    · exact h₀
    · exact h₁

/-- F lines 596–601. One projected linear catalogue chart normalizes the whole
tangent of an actual four-sheet graph patch. The family ranks imply both
catalogue moduli, the label permutation and all four nonzero sheet scales. -/
theorem exists_tangent_model (P : QuadrupleGraphPatch A q c) (h : FlagGeneric A)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    ∃ F : Space ≃ₗ[ℝ] Rows, (∀ v, F v = P.tangentRows v) ∧
      Nonempty (ModelChart F outerRef heightRef) := by
  obtain ⟨G, hG⟩ := P.tangentRows_invertible h hs hq
  have he (v : Space) : G v = P.tangentRows v := DFunLike.congr_fun hG v
  exact ⟨G.toLinearEquiv, he, nonempty_modelChart_of_rank
    (P.ranked_tangent_rows h hs hq G.toLinearEquiv he)⟩

/-- Every physical quadruple in the flagged core admits a common graph patch
and a projected affine reference chart. No choice of a graph presentation or
of a matching ordering is required as input (F lines 596–601). -/
theorem exists_physical_tangent_model (h : FlagGeneric A) (q : A.multiple 4)
    (hs : q.val.1 ∈ Icc (0 : ℝ) 1) (hq : ∀ i, q.val.2 i ∈ A.core) :
    ∃ (c : ℝ) (P : QuadrupleGraphPatch A q c) (F : Space ≃ₗ[ℝ] Rows),
      (∀ v, F v = P.tangentRows v) ∧ Nonempty (ModelChart F outerRef heightRef) := by
  obtain ⟨c, ⟨P⟩⟩ := exists_patch h q hs hq
  exact ⟨c, P, P.exists_tangent_model h hs hq⟩

end ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch
