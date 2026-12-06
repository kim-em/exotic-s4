module

public import ExoticS4.Lib.Movie.MM8GeometricIncidence
public import ExoticS4.Lib.Movie.BranchFiberBound

/-!
# Colliding sources at branch confluences and critical branches

F l.587–601. The signed chart covers the actual double-locus closure.
On a reduced regular flag, time and height identify an unordered pair
even at the confluence. This gives a physical fiber bound near a fold.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagBranchChart

open Function Filter Set
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
variable {A : FlagFamily M} {s : ℝ} {p : M}

/-- For two nearby points of the actual ordered double closure, equal time and
height identify the source pair up to interchange (F l.599–601). -/
theorem exists_pair_neighborhood (b : FlagBranchChart A s p) (rank : b.reduced.jacobian 0 ≠ 0) :
    ∃ N ∈ 𝓝 (s, fun _ : Fin 2 => p), ∀ q w : closure (A.multiple 2),
      q.val ∈ N → w.val ∈ N → q.val.1 = w.val.1 →
      A.height q.val.1 (q.val.2 0) = A.height w.val.1 (w.val.2 0) →
      q.val.2 = w.val.2 ∨ (q.val.2 0 = w.val.2 1 ∧ q.val.2 1 = w.val.2 0) := by
  obtain ⟨U, hU, unique⟩ := b.exists_equal_squared_coordinates rank
  let C := b.signed.chart
  let pt : closure (A.multiple 2) := ⟨(s, fun _ => p), b.on_diagonal⟩
  have base : C 0 = pt := b.signed.centered
  have mem : pt ∈ C.target := base ▸ C.map_source b.signed.zero_mem
  have zero : C.symm pt = 0 := base ▸ C.left_inv b.signed.zero_mem
  let I (z : V) := ∀ i j : Fin 2, i ≠ j →
    (C (z.1, -z.2)).val.2 i = (C z).val.2 j
  have ev : ∀ᶠ q : closure (A.multiple 2) in 𝓝 pt,
      q ∈ C.target ∧ C.symm q ∈ U ∧ I (C.symm q) :=
    (show ∀ᶠ r in 𝓝 pt, r ∈ C.target from C.open_target.mem_nhds mem).and
      ((C.continuousAt_symm mem).eventually
      (zero ▸ (show ∀ᶠ z in 𝓝 0, z ∈ U from hU).and b.interchange))
  rw [nhds_subtype] at ev
  obtain ⟨N, hn, sub⟩ := Filter.mem_comap.mp ev
  refine ⟨N, hn, fun q w hq hw ht hh => ?_⟩
  obtain ⟨qmem, qu, qi⟩ := sub (a := q) hq
  obtain ⟨wmem, wu, wi⟩ := sub (a := w) hw
  let z := C.symm q
  let v := C.symm w
  have cq : C z = q := C.right_inv qmem
  have cw : C v = w := C.right_inv wmem
  have eq := unique z qu v wu (show (C z).val.1 = (C v).val.1 by rw [cq,cw,ht])
    (show A.height (C z).val.1 ((C z).val.2 0) =
      A.height (C v).val.1 ((C v).val.2 0) by rw [cq,cw,hh])
  have horizontal := congrArg (fun u : V => u.1) eq
  have sign := (Commute.all z.2 v.2).sq_eq_sq_iff_eq_or_eq_neg.mp (congrArg Prod.snd eq)
  rcases sign with pos | neg
  · exact Or.inl (congrArg (fun r : closure (A.multiple 2) => r.val.2)
      (cq.symm.trans ((congrArg C (Prod.ext (x := z) (y := v) horizontal pos)).trans cw)))
  · have same : C (v.1,-v.2) = q :=
      (congrArg C (Prod.ext (x := z) (y := (v.1,-v.2)) horizontal neg)).symm.trans cq
    exact Or.inr ⟨same ▸ cw ▸ wi 0 1 (by decide), same ▸ cw ▸ wi 1 0 (by decide)⟩

/-- Three distinct slots approaching a single reduced regular branch cannot
remain in one actual projection fiber. This includes either MM1/2 confluence,
whose fixed-time raw Whitney rank can fail (F l.587–601). -/
theorem eventually_exclude_triple (b : FlagBranchChart A s p) (rank : b.reduced.jacobian 0 ≠ 0)
    {n : ℕ} (i : Fin 3 ↪ Fin n) {x : Fin n → M} (atPoint : ∀ j, x (i j) = p) :
    ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), Injective z.2 →
      ¬∀ j, A.projection z.1 (z.2 (i j)) = A.projection z.1 (z.2 (i 0)) := by
  obtain ⟨N, hn, bound⟩ := b.exists_pair_neighborhood rank
  let pair (j : Fin 3) (z : ℝ × (Fin n → M)) : ℝ × (Fin 2 → M) :=
    (z.1, ![z.2 (i 0), z.2 (i j)])
  have near (j) : ∀ᶠ z in 𝓝 (s,x), pair j z ∈ N := by
    have cont : Continuous (pair j) := continuous_fst.prodMk (continuous_pi fun l => by
      fin_cases l
      · exact (continuous_apply (i 0)).comp continuous_snd
      · exact (continuous_apply (i j)).comp continuous_snd)
    have center : pair j (s,x) = (s, fun _ => p) := Prod.ext rfl (funext fun l => by
      fin_cases l <;> first | exact atPoint 0 | exact atPoint j)
    exact cont.continuousAt.eventually_mem (center ▸ hn)
  filter_upwards [near 1, near 2] with z h₁ h₂ inj ties
  have distinct := inj.comp i.injective
  have member (j : Fin 3) (hj : j ≠ 0) : pair j z ∈ closure (A.multiple 2) := by
    apply subset_closure
    constructor
    · intro l m eq
      fin_cases l <;> fin_cases m <;> first | rfl | exact (hj (distinct eq)).elim |
        exact (hj (distinct eq).symm).elim
    · intro l m
      fin_cases l <;> fin_cases m <;> first | rfl | exact ties j | exact (ties j).symm
  rcases bound ⟨_, member 1 (by decide)⟩ ⟨_, member 2 (by decide)⟩ h₁ h₂ rfl rfl with eq | sw
  · exact absurd (distinct (congrFun eq 1)) (by decide : (1 : Fin 3) ≠ 2)
  · exact absurd (distinct sw.1) (by decide : (0 : Fin 3) ≠ 2)

end ExoticS4.Movie.FlagBranchChart

namespace ExoticS4.Movie.FlagFamily

open Function Filter Set ContinuousLinearMap TauCeti
open scoped Manifold ContDiff Topology

local notation "V" => FlagSourcePlane
local notation "Q" => FlagProjectionSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

-- Read a planar pivot as the third projected coordinate, preserving the depth.
private def pivot : Bool → Q ≃L[ℝ] Q
  | false => (ContinuousLinearEquiv.prodComm ℝ ℝ V).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
  | true => (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

private def reflag (A : FlagFamily M) (j : Bool) : FlagFamily M :=
  let e := (pivot j).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  { embed := fun t => e ∘ A.embed t
    smooth := e.contDiff.contMDiff.comp A.smooth
    embedding := fun t => e.toHomeomorph.isEmbedding.comp (A.embedding t)
    immersion := fun t p => by
      have ds : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, FlagAmbientSpace) ∞ (A.embed t) :=
        A.smooth.comp (contMDiff_const.prodMk contMDiff_id)
      rw [mfderiv_comp p ((e.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        (ds.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, e.fderiv]
      exact e.injective.comp (A.immersion t p)
    core := A.core
    compact_core := A.compact_core }

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem reflag_branch (A : FlagFamily M) {s : ℝ} {p : M} (hb : A.IsBranch s p)
    (j : Bool) : (reflag A j).IsBranch s p := by
  have ds : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Q) ∞ (A.projection s) :=
    (fst ℝ Q ℝ).contDiff.contMDiff.comp (A.smooth.comp (contMDiff_const.prodMk contMDiff_id))
  change ¬Injective (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,Q) (pivot j ∘ A.projection s) p)
  rw [mfderiv_comp p (((pivot j).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (ds.mdifferentiableAt (by simp))]
  exact fun h => hb (Injective.of_comp h)

private def signs : Bool → V ≃L[ℝ] V
  | false => ContinuousLinearEquiv.refl ℝ _
  | true => (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
private theorem reflag_rank (A : FlagFamily M) {s : ℝ} {p : M} (j : Bool)
    (rank : Surjective (fderiv ℝ (fun w => (A.morseBranchMinors p j s w).1) (chartAt V p p))) :
    (reflag A j).IsTransverseHeightBranch s p := by
  let P := A.projection s ∘ (chartAt V p).symm
  have eq : (reflag A j).heightProjectionMinors s p =
      signs j ∘ (fun w => (A.morseBranchMinors p j s w).1) := by
    funext w
    let D := fderiv ℝ P w
    change (let L := fderiv ℝ (pivot j ∘ P) w
            let a := L (1,0)
            let b := L (0,1)
            (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)) = _
    rw [(pivot j).comp_fderiv]
    cases j
    · rfl
    · change ((D (1,0)).2.1 * (D (0,1)).1 - (D (0,1)).2.1 * (D (1,0)).1, _) =
        (-((D (1,0)).1 * (D (0,1)).2.1 - (D (0,1)).1 * (D (1,0)).2.1), _)
      exact Prod.ext (by ring) rfl
  unfold IsTransverseHeightBranch
  rw [eq, (signs j).comp_fderiv]
  exact (signs j).surjective.comp rank

-- If both scalar gradients vanish, their Jacobian minor has zero differential.
private theorem pivot_regular (A : FlagFamily M) {s : ℝ} {p : M}
    (rank : A.IsTransverseHeightBranch s p)
    (crit : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x => (A.projection s x).2.1) p = 0) :
    ¬ A.IsHeightCritical s p := by
  intro hz
  let c := chartAt V p
  let u := c p
  let P := A.projection s ∘ c.symm
  have smooth : ContDiffAt ℝ ∞ P u :=
    ((contDiffOn_family_chart A.smooth p).contDiffAt ((isOpen_univ.prod c.open_target).mem_nhds
      (show (s,u) ∈ univ ×ˢ c.target from ⟨trivial, mem_chart_target _ _⟩))).fst.comp u
        (contDiffAt_const.prodMk contDiffAt_id)
  let D (w : V) := fderiv ℝ P w
  let H (v w : V) := (D w v).2.2
  let B (v w : V) := (D w v).2.1
  have columns (v : V) : ContDiffAt ℝ ∞ (fun w => D w v) u :=
    (smooth.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := v))
  have Z (v : V) : H v u = 0 := by
    have dh := (smooth.differentiableAt (by simp)).hasFDerivAt.snd.snd.fderiv
    change fderiv ℝ (A.height s ∘ c.symm) u = _ at dh
    rw [fderiv_comp_chartAt_symm, mvfderiv_eq_zero_iff.mpr hz] at dh
    exact (DFunLike.congr_fun dh v).symm
  have K (v : V) : B v u = 0 := by
    have dh := (smooth.differentiableAt (by simp)).hasFDerivAt.snd.fst.fderiv
    change fderiv ℝ ((fun x => (A.projection s x).2.1) ∘ c.symm) u = _ at dh
    rw [fderiv_comp_chartAt_symm, mvfderiv_eq_zero_iff.mpr crit] at dh
    exact (DFunLike.congr_fun dh v).symm
  have h (v : V) : DifferentiableAt ℝ (H v) u := (columns v).snd.snd.differentiableAt (by simp)
  have k (v : V) : DifferentiableAt ℝ (B v) u := (columns v).snd.fst.differentiableAt (by simp)
  have dz : fderiv ℝ (fun w => (A.heightProjectionMinors s p w).2) u = 0 := by
    change fderiv ℝ (fun w => H (1,0) w * B (0,1) w - H (0,1) w * B (1,0) w) u = 0
    have dfg := (((h (1,0)).hasFDerivAt.mul (k (0,1)).hasFDerivAt).sub
      ((h (0,1)).hasFDerivAt.mul (k (1,0)).hasFDerivAt)).fderiv
    simpa only [Pi.mul_def, Pi.sub_def, Z, K, zero_smul, add_zero, sub_zero] using dfg
  have both : DifferentiableAt ℝ (A.heightProjectionMinors s p) u :=
    (((h _).mul ((columns _).fst.differentiableAt (by simp))).sub
      ((h _).mul ((columns _).fst.differentiableAt (by simp)))).prodMk
      (((h _).mul (k _)).sub ((h _).mul (k _)))
  obtain ⟨v, hv⟩ := rank (0,1)
  have eq := both.hasFDerivAt.snd.fderiv
  rw [dz] at eq
  exact zero_ne_one ((DFunLike.congr_fun eq v).trans (congrArg Prod.snd hv))

private theorem exists_regular_pivot (A : FlagFamily M) {s : ℝ} {p : M}
    (hc : A.IsHeightCritical s p) (hr : A.MorseBranchRegular s p) :
    ∃ j : Bool, ¬(reflag A j).IsHeightCritical s p ∧ (reflag A j).IsTransverseHeightBranch s p := by
  obtain ⟨j, rank, _⟩ := hr.2
  have raw := reflag_rank A j rank
  have eqn : (fun x => ((reflag A j).projection s x).2.1) = A.height s := by
    cases j <;> rfl
  have regular := pivot_regular (reflag A j) raw (eqn ▸ hc)
  exact ⟨j, regular, raw⟩

/-- At an MM12/13 height-critical branch, the fixed-time Morse-branch minors
already bound the physical projection fiber by two throughout a spacetime
neighborhood. The height Hessian and unfolding tests are unnecessary for
this particular face exclusion (F l.599–601). -/
theorem exists_two_sheet_neighborhood_morseBranch (A : FlagFamily M) {s : ℝ} {p : M}
    (hb : A.IsBranch s p) (hc : A.IsHeightCritical s p) (hr : A.MorseBranchRegular s p) :
    ∃ U ∈ 𝓝 (s, p), ∀ {t : ℝ} {x y z : M}, (t, x) ∈ U → (t, y) ∈ U → (t, z) ∈ U →
      A.projection t x = A.projection t y → A.projection t y = A.projection t z →
        x = y ∨ y = z ∨ x = z := by
  obtain ⟨j, regular, raw⟩ := exists_regular_pivot A hc hr
  obtain ⟨U, hu, bound⟩ := (reflag A j).exists_two_sheet_neighborhood (reflag_branch A hb j)
    regular raw
  exact ⟨U, hu, fun {t x y z} hx hy hz xy yz =>
    bound hx hy hz (congrArg (pivot j) xy) (congrArg (pivot j) yz)⟩

/-- The MM12/13 fiber bound excludes triple limits even in a configuration
with additional sheets elsewhere (F l.599–601). -/
theorem eventually_exclude_morseBranch_triple (A : FlagFamily M) {s : ℝ} {p : M}
    {n : ℕ} (i : Fin 3 ↪ Fin n) {x : Fin n → M} (atPoint : ∀ j, x (i j) = p)
    (hb : A.IsBranch s p) (hc : A.IsHeightCritical s p) (hr : A.MorseBranchRegular s p) :
    ∀ᶠ z : ℝ × (Fin n → M) in 𝓝 (s, x), Injective z.2 →
      ¬∀ j, A.projection z.1 (z.2 (i j)) = A.projection z.1 (z.2 (i 0)) :=
  let ⟨j, regular, raw⟩ := exists_regular_pivot A hc hr
  ((reflag A j).eventually_exclude_branch_triple i atPoint (reflag_branch A hb j)
    regular raw).mono fun _ hz inj ties => hz inj (fun l => congrArg (pivot j) (ties l))

end ExoticS4.Movie.FlagFamily
