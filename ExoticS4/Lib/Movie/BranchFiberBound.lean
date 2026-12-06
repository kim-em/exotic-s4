module

public import ExoticS4.Lib.Movie.ProjectionDividedDifference
public import ExoticS4.Lib.Movie.FlagAdaptedSource
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Fully diagonal limits of projected triples

F l.587–601, S3-01i. In a moving sheet chart retaining one projected coordinate,
a nonzero second derivative in the omitted direction bounds the local fiber by
two. The neighborhood includes variation of outer time and of the retained
coordinate.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionDividedDifference

open Filter Function Set
open scoped ContDiff Topology

private theorem no_ordered_triple {J : Set ℝ} (hJ : OrdConnected J)
    {f g h : ℝ → ℝ} (df : ∀ x ∈ J, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ J, HasDerivAt g (h x) x) (nz : ∀ x ∈ J, h x ≠ 0)
    {a b c : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J)
    (hab : a < b) (hbc : b < c) (eq₁ : f a = f b) (eq₂ : f b = f c) : False :=
  have rolle {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) (lt : u < v) (eq : f u = f v) :=
    exists_hasDerivAt_eq_zero lt
      (fun x hx => (df x (hJ.out hu hv hx)).continuousAt.continuousWithinAt) eq
      (fun x hx => df x (hJ.out hu hv (Ioo_subset_Icc_self hx)))
  let ⟨_, hu, gu⟩ := rolle ha hb hab eq₁
  let ⟨_, hv, gv⟩ := rolle hb hc hbc eq₂
  have hsub := hJ.out (hJ.out ha hb (Ioo_subset_Icc_self hu))
    (hJ.out hb hc (Ioo_subset_Icc_self hv))
  let ⟨w, hw, hzero⟩ := exists_hasDerivAt_eq_zero (hu.2.trans hv.1)
    (fun x hx => (dg x (hsub hx)).continuousAt.continuousWithinAt) (gu.trans gv.symm)
    (fun x hx => dg x (hsub (Ioo_subset_Icc_self hx)))
  nz w (hsub (Ioo_subset_Icc_self hw)) hzero

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Depth derivative with outer time and the first projected coordinate fixed
(F l.587–601). Iterating this operator tests curvature on the actual slice. -/
def depthDerivative (f : P × ℝ → W) (z : P × ℝ) : W := fderiv ℝ f z (0, 1)

private theorem depth_hasDerivAt {f : P × ℝ → W} {p : P} {v : ℝ}
    (hf : DifferentiableAt ℝ f (p, v)) :
    HasDerivAt (fun u => f (p, u)) (depthDerivative f (p, v)) v :=
  hf.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v p).prodMk (hasDerivAt_id v))


/-- F l.587–601. A single depth interval bounds every nearby fiber uniformly
in the retained parameters. Only the central second depth derivative is tested. -/
theorem exists_depth_fiber_bound {f : P × ℝ → W} {p : P} {v : ℝ}
    (hf : ContDiffAt ℝ 2 f (p, v)) (hvv : depthDerivative (depthDerivative f) (p, v) ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ J ∈ 𝓝 v, ∀ q ∈ U, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J,
      f (q, a) = f (q, b) → f (q, b) = f (q, c) → a = b ∨ b = c ∨ a = c :=
  let d := depthDerivative f
  let dd := depthDerivative d
  let ⟨L, _, hL⟩ := exists_dual_vector ℝ (dd (p, v)) (norm_ne_zero_iff.mpr hvv)
  have smooth {z : P × ℝ} (h : ContDiffAt ℝ 2 f z) : ContDiffAt ℝ 1 d z :=
    (h.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffAt_const
  have hcont : ContinuousAt dd (p, v) :=
    (((smooth hf).fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt
  have good : {z | ContDiffAt ℝ 2 f z ∧ L (dd z) ≠ 0} ∈ 𝓝 (p, v) :=
    (hf.eventually (by norm_num)).and ((L.continuous.continuousAt.comp hcont).eventually_ne
      (hL.trans_ne (norm_ne_zero_iff.mpr hvv)))
  let ⟨U, hu, V, hv, box⟩ := mem_nhds_prod_iff.mp good
  let ⟨l, r, hlr, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  ⟨U, hu, Ioo l r, Ioo_mem_nhds hlr.1 hlr.2, fun q hq =>
    have h {y} (hy : y ∈ Ioo l r) := @box (q, y) ⟨hq, sub hy⟩
    have no {a b c : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (hc : c ∈ Ioo l r)
        (ab : a < b) (bc : b < c) (e : f (q, a) = f (q, b)) (e' : f (q, b) = f (q, c)) :=
      no_ordered_triple (f := fun y => L (f (q, y))) (g := fun y => L (d (q, y)))
        (h := fun y => L (dd (q, y))) inferInstance
        (fun _ hy => L.hasFDerivAt.comp_hasDerivAt _ (depth_hasDerivAt ((h hy).1.differentiableAt
          (by norm_num))))
        (fun _ hy => L.hasFDerivAt.comp_hasDerivAt _ (depth_hasDerivAt
          ((smooth (h hy).1).differentiableAt (by simp)))) (fun _ hy => (h hy).2)
        ha hb hc ab bc (congrArg L e) (congrArg L e')
    fun a ha b hb c hc e e' => by
      grind [no ha hb hc, no ha hc hb, no hb ha hc, no hb hc ha, no hc ha hb, no hc hb ha]⟩


private theorem exists_depth_fiber_bound_of_slope {f : P × ℝ → W} {p : P} {v : ℝ}
    (hf : ContDiffAt ℝ 2 f (p, v)) (hn : depthDerivative f (p, v) ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ J ∈ 𝓝 v, ∀ q ∈ U, ∀ a ∈ J, ∀ b ∈ J, f (q, a) = f (q, b) → a = b :=
  let d := depthDerivative f
  let ⟨L, _, hL⟩ := exists_dual_vector ℝ (d (p, v)) (norm_ne_zero_iff.mpr hn)
  have hd : ContDiffAt ℝ 1 d (p, v) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffAt_const
  have good : {z | ContDiffAt ℝ 2 f z ∧ L (d z) ≠ 0} ∈ 𝓝 (p, v) :=
    (hf.eventually (by norm_num)).and
      ((L.continuous.continuousAt.comp hd.continuousAt).eventually_ne
        (hL.trans_ne (norm_ne_zero_iff.mpr hn)))
  let ⟨U, hu, V, hv, box⟩ := mem_nhds_prod_iff.mp good
  let ⟨l, r, hlr, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  ⟨U, hu, Ioo l r, Ioo_mem_nhds hlr.1 hlr.2, fun q hq =>
    have no {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (ab : a < b)
        (eq : f (q, a) = f (q, b)) : False :=
      have good' {x} (hx : x ∈ Icc a b) := @box (q, x) ⟨hq, sub (ordConnected_Ioo.out ha hb hx)⟩
      have df {x} (hx : x ∈ Icc a b) := L.hasFDerivAt.comp_hasDerivAt x
        (depth_hasDerivAt ((good' hx).1.differentiableAt (by norm_num)))
      let ⟨w, hw, hz⟩ := exists_hasDerivAt_eq_zero ab
        (fun x hx => (df (x := x) hx).continuousAt.continuousWithinAt)
        (congrArg L eq) (fun _ hx => df (Ioo_subset_Icc_self hx))
      (good' (x := w) (Ioo_subset_Icc_self hw)).2 hz
    fun _ ha _ hb eq => le_antisymm (le_of_not_gt fun lt => no hb ha lt eq.symm)
      (le_of_not_gt fun lt => no ha hb lt eq)⟩

end ExoticS4.Movie.ProjectionDividedDifference

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set ProjectionDividedDifference
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

private abbrev Plane := ℝ × ℝ

private def jacobian (K : Plane →L[ℝ] Plane) : ℝ :=
  (K (1, 0)).1 * (K (0, 1)).2 - (K (0, 1)).1 * (K (1, 0)).2

private def minors (P : Plane → FlagProjectionSpace) (u : Plane) : Plane :=
  let a := fderiv ℝ P u (1, 0)
  let b := fderiv ℝ P u (0, 1)
  (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)

private theorem expand_plane (D : Plane →L[ℝ] Plane) (v : Plane) :
    D v = v.1 • D (1, 0) + v.2 • D (0, 1) :=
  have eq : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by simp
  (congrArg D eq).trans (by simp only [map_add, map_smul])

private theorem graph_minors {k g : Plane → Plane} {u : Plane}
    (hk : DifferentiableAt ℝ k u) (hg : DifferentiableAt ℝ g (k u)) :
    minors (fun x => ((g (k x)).1, (g (k x)).2, (k x).1)) u =
      jacobian (fderiv ℝ k u) • depthDerivative g (k u) :=
  let K := fderiv ℝ k u
  let G := fderiv ℝ g (k u)
  have H := hg.hasFDerivAt.comp u hk.hasFDerivAt
  have D := H.fst.prodMk (H.snd.prodMk hk.hasFDerivAt.fst)
  have coord (v : Plane) :
      fderiv ℝ (fun x => ((g (k x)).1, (g (k x)).2, (k x).1)) u v =
        ((G (K v)).1, (G (K v)).2, (K v).1) :=
    DFunLike.congr_fun D.fderiv v
  by
    dsimp only [minors]
    rw [coord, coord, expand_plane G (K (1, 0)), expand_plane G (K (0, 1))]
    ext <;> simp [jacobian, depthDerivative, K, G] <;> ring

private def atTime (s : ℝ) (x : Plane) : (ℝ × ℝ) × ℝ := ((s, x.1), x.2)

private theorem depth_atTime {f : (ℝ × ℝ) × ℝ → Plane} (hf : Differentiable ℝ f)
    (s : ℝ) (x : Plane) :
    depthDerivative (f ∘ atTime s) x = depthDerivative f (atTime s x) :=
  have D := (hf (atTime s x)).hasFDerivAt.comp x
    (((hasFDerivAt_const s x).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  by simpa [depthDerivative, show (0 : Plane) = (0, 0) from rfl] using
    DFunLike.congr_fun D.fderiv ((0, 1) : Plane)

private theorem depth_jet_of_minor_rank {P : Plane → FlagProjectionSpace}
    {k g : Plane → Plane} {u : Plane} (hk : ContDiffAt ℝ 2 k u) (hg : ContDiff ℝ ∞ g)
    (germ : P =ᶠ[𝓝 u] fun w => ((g (k w)).1, (g (k w)).2, (k w).1))
    (rank : Surjective (fderiv ℝ (minors P) u)) :
    depthDerivative g (k u) ≠ 0 ∨ depthDerivative (depthDerivative g) (k u) ≠ 0 :=
  let d := depthDerivative g
  let K := fderiv ℝ k u
  have hd : ContDiff ℝ ∞ d := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  let det (w : Plane) := jacobian (fderiv ℝ k w)
  have hK : ContDiffAt ℝ 1 (fderiv ℝ k) u := hk.fderiv_right (by norm_num)
  have hdet : DifferentiableAt ℝ det u :=
    have ev (v : Plane) := (hK.clm_apply (g := fun _ => v) contDiffAt_const)
    (((ev (1, 0)).fst.mul (ev (0, 1)).snd).sub
      ((ev (0, 1)).fst.mul (ev (1, 0)).snd)).differentiableAt (by simp)
  have eqn : minors P =ᶠ[𝓝 u] fun w => det w • d (k w) :=
    ((germ.eventuallyEq_nhds).and (hk.eventually (by norm_num))).mono fun w ⟨h, smooth⟩ =>
      (show minors P w = minors (fun x => ((g (k x)).1, (g (k x)).2, (k x).1)) w
        from by simp only [minors, h.fderiv_eq]).trans
        (graph_minors (smooth.differentiableAt (by norm_num)) (hg.differentiable (by simp) _))
  have hprod := hdet.hasFDerivAt.smul
    ((hd.differentiable (by simp) (k u)).hasFDerivAt.comp u
      (hk.differentiableAt (by norm_num)).hasFDerivAt)
  have D := eqn.fderiv_eq.trans hprod.fderiv
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (minors P) u).toLinearMap) rfl).mpr rank
  let H := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp K
  have hn : ¬ Injective H :=
    fun hi => by simpa [Plane, Module.finrank_prod] using
      (LinearMap.finrank_le_finrank_of_injective (f := H.toLinearMap) hi)
  let ⟨v, hv, nonzero⟩ := (not_forall.mp (mt (injective_iff_map_eq_zero H).mpr hn)).imp
    (fun _ => Classical.not_imp.mp)
  have vertical : K v = (K v).2 • ((0, 1) : Plane) := Prod.ext (by simpa [H] using hv) (by simp)
  or_iff_not_imp_left.mpr fun h₁ h₂ =>
    have hz : d (k u) = 0 := not_not.mp h₁
    have hD : fderiv ℝ d (k u) (K v) = 0 := by
      rw [vertical, map_smul, show fderiv ℝ d (k u) (0, 1) = 0 from h₂, smul_zero]
    nonzero (inj ((show fderiv ℝ (minors P) u v = 0 from by
      rw [D]; simp [hz, ContinuousLinearMap.comp_apply, show fderiv ℝ k u = K from rfl, hD]).trans
      (map_zero _).symm))

private abbrev planar (w : FlagProjectionSpace) : ℝ × ℝ := (w.1, w.2.1)

private abbrev graphArgs (A : FlagFamily M) (s : ℝ) (p : M) : (ℝ × ℝ) × ℝ :=
  ((s, A.height s p), (A.embed s p).2)

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
private theorem continuous_graphArgs (A : FlagFamily M) :
    Continuous (fun z : ℝ × M => graphArgs A z.1 z.2) :=
  (continuous_fst.prodMk A.smooth.continuous.fst.snd.snd).prodMk A.smooth.continuous.snd

/-- F l.587–601. The physical time, height and depth evaluate a smooth planar
graph on a whole neighborhood of a height-regular branch in the continued source. -/
theorem exists_planar_graph_germ (A : FlagFamily M) {s : ℝ} {p : M}
    (hb : A.IsBranch s p) (hh : ¬A.IsHeightCritical s p) :
    ∃ f : (ℝ × ℝ) × ℝ → ℝ × ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ z : ℝ × M in 𝓝 (s, p),
        f ((z.1, A.height z.1 z.2), (A.embed z.1 z.2).2) =
          ((A.projection z.1 z.2).1, (A.projection z.1 z.2).2.1) :=
  let ⟨C, f, ha, _, _, hf, hg⟩ := A.exists_heightDepthBranchGraph hb hh
  let c := chartAt FlagSourcePlane p
  let lift (z : ℝ × M) := (z.1, c z.2)
  have hl : ContinuousAt lift (s, p) :=
    continuousAt_fst.prodMk ((c.continuousAt (mem_chart_source _ _)).comp continuousAt_snd)
  have hs : ∀ᶠ z : ℝ × M in 𝓝 (s, p), z.2 ∈ c.source :=
    continuousAt_snd.eventually (c.open_source.mem_nhds (mem_chart_source _ _))
  ⟨f, hf, ((hs.and (hl.eventually (C.open_source.mem_nhds ha))).and
    (((C.continuousAt ha).comp (f := lift) hl).eventually hg)).mono fun z ⟨⟨hz, hC⟩, ht, he⟩ =>
      have ht' : (C (lift z)).1 = z.1 := ht.symm.trans (congrArg Prod.fst (C.left_inv hC))
      have hp' : c.symm (C.symm (C (lift z))).2 = z.2 :=
        (congrArg (fun w : ℝ × FlagSourcePlane => c.symm w.2) (C.left_inv hC)).trans (c.left_inv hz)
      have h := ht' ▸ hp' ▸ he
      have arg : graphArgs A z.1 z.2 = ((z.1, (C (lift z)).2.1), (C (lift z)).2.2) :=
        Prod.ext (Prod.ext rfl (congrArg (fun w : FlagAmbientSpace => w.1.2.2) h))
          (congrArg (fun w : FlagAmbientSpace => w.2) h)
      show f (graphArgs A z.1 z.2) = planar (A.projection z.1 z.2) from
        (congrArg f arg).trans (congrArg (fun w : FlagAmbientSpace => planar w.1) h).symm⟩


/-- F l.587–601. At a height-regular Whitney branch the actual family has a
neighborhood in space-time where each projection fiber at each time contains
at most two sources. The raw fixed-time minors suffice. -/
theorem exists_two_sheet_neighborhood (A : FlagFamily M) {s : ℝ} {p : M}
    (hb : A.IsBranch s p) (hh : ¬A.IsHeightCritical s p) (hr : A.IsTransverseHeightBranch s p) :
    ∃ U ∈ 𝓝 (s, p), ∀ {t : ℝ} {x y z : M}, (t, x) ∈ U → (t, y) ∈ U → (t, z) ∈ U →
      A.projection t x = A.projection t y → A.projection t y = A.projection t z →
        x = y ∨ y = z ∨ x = z :=
  let ⟨f, hf, graph⟩ := A.exists_planar_graph_germ hb hh
  let c := chartAt FlagSourcePlane p
  let u := c p
  let P (w : Plane) := A.projection s (c.symm w)
  let k (w : Plane) := (A.height s (c.symm w), (A.embed s (c.symm w)).2)
  let g := f ∘ atTime s
  have hc : c.symm u = p := c.left_inv (mem_chart_source _ _)
  have ev : Tendsto (fun w => (s, c.symm w)) (𝓝 u) (𝓝 (s, p)) :=
    hc ▸ (continuousAt_const.prodMk
      (c.continuousAt_symm (c.map_source (mem_chart_source _ _)))).tendsto
  have germ : P =ᶠ[𝓝 u] fun w => ((g (k w)).1, (g (k w)).2, (k w).1) :=
    (ev.eventually graph).mono fun w h => Prod.ext (congrArg Prod.fst h).symm
      (Prod.ext (congrArg Prod.snd h).symm rfl)
  have he : ContDiffAt ℝ ∞ (fun w => A.embed s (c.symm w)) u :=
    ((contDiffOn_family_chart A.smooth p).contDiffAt
      ((isOpen_univ.prod c.open_target).mem_nhds
        (show (s, u) ∈ univ ×ˢ c.target from
          ⟨mem_univ _, c.map_source (mem_chart_source _ _)⟩))).comp u
      (contDiffAt_const.prodMk contDiffAt_id)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.prodMk contDiff_fst |>.prodMk contDiff_snd)
  have jets := depth_jet_of_minor_rank (he.fst.snd.snd.prodMk he.snd |>.of_le (by simp))
    hg germ hr
  have hdf := hf.differentiable (by simp)
  have hd : ContDiff ℝ ∞ (depthDerivative f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have eq₁ : depthDerivative g = depthDerivative f ∘ atTime s := funext (depth_atTime hdf s)
  have eq₂ : depthDerivative (depthDerivative g) (k u) =
      depthDerivative (depthDerivative f) (atTime s (k u)) :=
    eq₁ ▸ depth_atTime (hd.differentiable (by simp)) s (k u)
  have center : atTime s (k u) = graphArgs A s p := congrArg (graphArgs A s) hc
  have rows : depthDerivative f (graphArgs A s p) ≠ 0 ∨
      depthDerivative (depthDerivative f) (graphArgs A s p) ≠ 0 :=
    jets.imp (fun h e => h ((congrFun eq₁ (k u)).trans
      ((congrArg (depthDerivative f) center).trans e)))
      (fun h e => h (eq₂.trans ((congrArg (depthDerivative (depthDerivative f)) center).trans e)))
  have fiber : ∃ U ∈ 𝓝 (s, A.height s p), ∃ J ∈ 𝓝 (A.embed s p).2,
      ∀ q ∈ U, ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J,
      f (q, a) = f (q, b) → f (q, b) = f (q, c) → a = b ∨ b = c ∨ a = c :=
    rows.elim (fun hs =>
      let ⟨U, hu, J, hj, unique⟩ := exists_depth_fiber_bound_of_slope
        ((hf.of_le (by simp)).contDiffAt) hs
      ⟨U, hu, J, hj, fun q hq a ha b hb _ _ eq _ => Or.inl (unique q hq a ha b hb eq)⟩)
      (fun hv => exists_depth_fiber_bound ((hf.of_le (by simp)).contDiffAt) hv)
  let ⟨U, hu, J, hj, bound⟩ := fiber
  let V := {z : ℝ × M | graphArgs A z.1 z.2 ∈ U ×ˢ J ∧
    f (graphArgs A z.1 z.2) = planar (A.projection z.1 z.2)}
  have near : V ∈ 𝓝 (s, p) :=
    ((A.continuous_graphArgs.continuousAt.eventually (prod_mem_nhds hu hj)).and graph)
  ⟨V, near, fun {t x y z} hx hy hz xy yz =>
    have same {a b : M} (proj : A.projection t a = A.projection t b) :
        (A.embed t a).2 = (A.embed t b).2 → a = b :=
      fun depth => (A.embedding t).injective (Prod.ext proj depth)
    have ht {a b : M} (proj : A.projection t a = A.projection t b) :
        A.height t a = A.height t b := congrArg (fun q : FlagProjectionSpace => q.2.2) proj
    let q := (t, A.height t x)
    have value {a : M} (ha : (t, a) ∈ V) (proj : A.projection t x = A.projection t a) :
        f (q, (A.embed t a).2) = planar (A.projection t x) :=
      (congrArg (fun h => f ((t, h), (A.embed t a).2)) (ht proj)).trans
        (ha.2.trans (congrArg planar proj).symm)
    have vx := value hx rfl
    have vy := value hy xy
    have vz := value hz (xy.trans yz)
    (bound q hx.1.1 _ hx.1.2 _ hy.1.2 _ hz.1.2 (vx.trans vy.symm) (vy.trans vz.symm)).imp
      (same xy) (Or.imp (same yz) (same (xy.trans yz)))⟩

/-- F l.599–601. Three slots coalescing at a Whitney point cannot remain
distinct over one projection. Other slots and other projected sites are unrestricted. -/
theorem eventually_exclude_branch_triple (A : FlagFamily M) {n : ℕ} (i : Fin 3 ↪ Fin n)
    {s : ℝ} {x : Fin n → M} {p : M} (atPoint : ∀ j, x (i j) = p)
    (hb : A.IsBranch s p) (hh : ¬A.IsHeightCritical s p) (hr : A.IsTransverseHeightBranch s p) :
    ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), Injective z.2 →
      ¬∀ j, A.projection z.1 (z.2 (i j)) = A.projection z.1 (z.2 (i 0)) :=
  let ⟨U, hu, bound⟩ := A.exists_two_sheet_neighborhood hb hh hr
  have near (j : Fin 3) : ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), (z.1, z.2 (i j)) ∈ U :=
    (continuous_fst.prodMk ((continuous_apply (i j)).comp continuous_snd)).continuousAt.eventually
      (show U ∈ 𝓝 (s, x (i j)) from atPoint j ▸ hu)
  (eventually_all.mpr near).mono fun _ h inj ties =>
    let distinct := inj.comp i.injective
    (bound (h 0) (h 1) (h 2) (ties 1).symm ((ties 1).trans (ties 2).symm)).elim
      (fun e => absurd (distinct e) (by decide : (0 : Fin 3) ≠ 1))
      (Or.elim · (fun e => absurd (distinct e) (by decide : (1 : Fin 3) ≠ 2))
        (fun e => absurd (distinct e) (by decide : (0 : Fin 3) ≠ 2)))

/-- A fully coalescing triple limit in the compactification forces a critical
height or failure of the fixed-time Whitney rank (F l.587–601). -/
theorem critical_or_nontransverse_of_triple_collision (A : FlagFamily M) {n : ℕ}
    {z : ℝ × (Fin n → M)} (hit : z ∈ closure (A.multiple n)) (i : Fin 3 ↪ Fin n)
    {p : M} (atPoint : ∀ j, z.2 (i j) = p) :
    A.IsHeightCritical z.1 p ∨ ¬A.IsTransverseHeightBranch z.1 p :=
  or_iff_not_imp_left.mpr fun hh hr =>
    have hb : A.IsBranch z.1 p := atPoint 0 ▸
      A.isBranch_of_mem_closure_multiple_of_collision hit
        (i.injective.ne (by decide : 0 ≠ (1 : Fin 3)))
        ((atPoint 0).trans (atPoint 1).symm)
    let near := A.eventually_exclude_branch_triple i atPoint hb hh hr
    let ⟨q, hq, encounter⟩ := mem_closure_iff_nhds.mp hit _ near
    hq encounter.1 (fun j => encounter.2 (i j) (i 0))

end ExoticS4.Movie.FlagFamily
