module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.ProjectionBranch
import ExoticS4.Lib.Movie.ConfluenceHeightExclusion
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Whitney transversality at a stationary resolved branch

F l.587–601. A fixed end may have a regular resolved double height and a
deficient raw Whitney derivative. The coefficient below repairs the latter
before the end is frozen, preserving every distinct-source incidence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FrozenBranchEnd

open Set Function Filter TauCeti ContinuousLinearMap
open scoped ContDiff Topology Manifold

local notation "Plane" => FlagSourcePlane
local notation "Config" => ℝ × (Fin 2 → Plane)

/-- A stationary endpoint projection. The physical height is the first
source coordinate and the omitted depth is the second (F l.587–598). -/
def project (ε : ℝ) (p : FlagSourcePlane) : FlagProjectionSpace :=
  (p.2 ^ 4 + ε * p.2 ^ 2, p.2 * (p.1 - p.2 ^ 2), p.1)

theorem smooth_project (ε : ℝ) : ContDiff ℝ ∞ (project ε) := by fun_prop [project]

/-- The lift is an embedding on the full source plane, with an arbitrary
compact core. Its height and depth recover the source coordinates. -/
def family (ε : ℝ) (K : Set FlagSourcePlane) (hK : IsCompact K) : FlagFamily FlagSourcePlane :=
  let f (p : Plane) := (project ε p, p.2)
  let R (y : FlagAmbientSpace) := (y.1.2.2, y.2)
  have hf : ContDiff ℝ ∞ f := (smooth_project ε).prodMk contDiff_snd
  have hR : ContDiff ℝ ∞ R := contDiff_fst.snd.snd.prodMk contDiff_snd
  have left : LeftInverse R f := fun _ => rfl
  { embed := fun _ => f
    smooth := hf.contMDiff.comp contMDiff_snd
    embedding := fun _ => left.isEmbedding hR.continuous hf.continuous
    immersion := fun _ p =>
      have chain := mfderiv_comp p (hR.contMDiff.mdifferentiableAt (by simp))
        (hf.contMDiff.mdifferentiableAt (by simp))
      have eqn := chain.symm.trans (show mfderiv _ _ (R ∘ f) p = _ from mfderiv_id)
      (show LeftInverse (mfderiv 𝓘(ℝ, FlagAmbientSpace) 𝓘(ℝ, Plane) R (f p))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FlagAmbientSpace) f p) from
        fun v => DFunLike.congr_fun eqn v).injective
    core := K
    compact_core := hK }

/-- The ordered double chart with signed depth as its second coordinate. -/
def resolve (z : Plane) : Config :=
  (z.1, ![(z.2 ^ 2, z.2), (z.2 ^ 2, -z.2)])

/-- Before freezing the end, an explicit ambient shear adds the quadratic
depth term. It fixes height, depth, and the other still coordinate. -/
def shear (ε : ℝ) : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace), 𝓘(ℝ, FlagAmbientSpace)⟯
    FlagAmbientSpace where
  toFun w := ((w.1.1 + ε * w.2 ^ 2, w.1.2), w.2)
  invFun w := ((w.1.1 - ε * w.2 ^ 2, w.1.2), w.2)
  left_inv w := by simp
  right_inv w := by simp
  contMDiff_toFun := (show ContDiff ℝ ∞ _ from
    ((contDiff_fst.fst.add (contDiff_const.mul (contDiff_snd.pow 2))).prodMk
      contDiff_fst.snd).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ _ from
    ((contDiff_fst.fst.sub (contDiff_const.mul (contDiff_snd.pow 2))).prodMk
      contDiff_fst.snd).prodMk contDiff_snd).contMDiff

/-- The shear carries the original embedded slice to the repaired slice. -/
theorem shear_embed (ε s : ℝ) {K : Set Plane} (hK : IsCompact K) (p : Plane) :
    shear ε ((family 0 K hK).embed s p) = (family ε K hK).embed s p := by
  change ((p.2 ^ 4 + 0 * p.2 ^ 2 + ε * p.2 ^ 2, _, _), _) = _
  simp only [zero_mul, add_zero]
  rfl

private def coords (q : Config) : Plane := (q.1, (q.2 0).2)

private theorem coords_resolve : LeftInverse coords resolve := fun _ => rfl

private theorem smooth_coords : ContDiff ℝ ∞ coords :=
  contDiff_fst.prodMk (((contDiff_apply ℝ _ 0).comp contDiff_snd).snd)

private theorem smooth_resolve : ContDiff ℝ ∞ resolve :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i => by
    fin_cases i
    · exact (contDiff_snd.pow 2).prodMk contDiff_snd
    · exact (contDiff_snd.pow 2).prodMk contDiff_snd.neg)

private theorem injective_even {ε : ℝ} (hε : 0 ≤ ε) {u v : ℝ}
    (h : u ^ 4 + ε * u ^ 2 = v ^ 4 + ε * v ^ 2) : u ^ 2 = v ^ 2 := by
  have e : (u ^ 2 - v ^ 2) * (u ^ 2 + v ^ 2 + ε) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp e with h | h
  · exact sub_eq_zero.mp h
  · nlinarith [sq_nonneg u, sq_nonneg v]

private theorem pair_eq {ε : ℝ} (hε : 0 ≤ ε) {p q : Plane} (ne : p ≠ q)
    (hit : project ε p = project ε q) :
    p.1 = p.2 ^ 2 ∧ q.1 = p.2 ^ 2 ∧ q.2 = -p.2 ∧ p.2 ≠ 0 := by
  have height : p.1 = q.1 := congrArg (fun z : FlagProjectionSpace => z.2.2) hit
  have eq := injective_even hε (congrArg Prod.fst hit)
  have h := congrArg (fun z : FlagProjectionSpace => z.2.1) hit
  change p.2 * (p.1 - p.2 ^ 2) = q.2 * (q.1 - q.2 ^ 2) at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same | opp
  · exact (ne (Prod.ext height same)).elim
  · have dn : p.2 ≠ q.2 := fun he => ne (Prod.ext height he)
    rw [← height, ← eq] at h
    have hh := (mul_eq_mul_right_iff.mp h).resolve_left dn
    exact ⟨sub_eq_zero.mp hh, height.symm.trans (sub_eq_zero.mp hh), by linarith,
      fun hz => dn (by linarith)⟩

variable {K : Set Plane} {hK : IsCompact K}

/-- The physical distinct-double incidence is exactly the punctured signed
parabola, independent of the nonnegative repair coefficient (F l.587–601). -/
theorem multiple_eq_image {ε : ℝ} (hε : 0 ≤ ε) :
    (family ε K hK).multiple 2 = resolve '' {z | z.2 ≠ 0} := by
  ext q
  constructor
  · intro hit
    obtain ⟨a, b, c, ne⟩ := pair_eq hε (hit.1.ne (by decide : (0 : Fin 2) ≠ 1)) (hit.2 0 1)
    refine ⟨coords q, ne, Prod.ext rfl (funext fun i => ?_)⟩
    fin_cases i
    · exact Prod.ext a.symm rfl
    · exact Prod.ext b.symm c.symm
  · rintro ⟨⟨s,u⟩, hu, rfl⟩
    have hne : (u ^ 2, u) ≠ (u ^ 2, -u) := fun h => hu (by
      have := congrArg (Prod.snd : Plane → ℝ) h
      dsimp at this
      linarith)
    constructor
    · intro i j he
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [family, FlagFamily.projection, project, resolve] <;> ring

private theorem closed_resolve : Topology.IsClosedEmbedding resolve :=
  ⟨coords_resolve.isEmbedding smooth_coords.continuous smooth_resolve.continuous,
    have eq : range resolve = {q | resolve (coords q) = q} :=
      Set.ext fun _ => ⟨fun ⟨_, h⟩ => h ▸ congrArg resolve (coords_resolve _),
        fun h => ⟨_, h⟩⟩
    eq ▸ isClosed_eq (smooth_resolve.continuous.comp smooth_coords.continuous) continuous_id⟩

private theorem closure_multiple {ε : ℝ} (hε : 0 ≤ ε) :
    closure ((family ε K hK).multiple 2) = range resolve := by
  rw [multiple_eq_image hε, closed_resolve.closure_image_eq,
    ProjectionBranch.dense_ne_zero.closure_eq, image_univ]

private def signedChart {ε : ℝ} (hε : 0 ≤ ε) :
    Plane ≃ₜ closure ((family ε K hK).multiple 2) where
  toFun z := ⟨resolve z, (closure_multiple hε).symm ▸ mem_range_self z⟩
  invFun q := coords q.val
  left_inv := coords_resolve
  right_inv q := Subtype.ext <| by
    obtain ⟨z, hz⟩ := (closure_multiple hε).subset q.property
    change resolve (coords q.val) = q.val
    rw [← hz, coords_resolve]
  continuous_toFun := smooth_resolve.continuous.subtype_mk _
  continuous_invFun := smooth_coords.continuous.comp continuous_subtypeVal

/-- The signed resolution parametrizes the whole actual closure. Its
ordinary time and reduced height are exactly the two coordinate functions. -/
theorem exists_branch_chart {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ b : FlagBranchChart (family ε K hK) 0 0,
      b.reduced.time = Prod.fst ∧ b.reduced.height = Prod.snd := by
  let c := signedChart (hK := hK) hε
  have center : resolve 0 = (0, fun _ : Fin 2 => (0 : Plane)) :=
    Prod.ext rfl (funext fun i => by fin_cases i <;> simp [resolve])
  have diagonal : (0, fun _ : Fin 2 => (0 : Plane)) ∈ closure ((family ε K hK).multiple 2) :=
    center ▸ (c 0).property
  let chart : FlagStratumChart _ ⟨_, diagonal⟩ Plane := {
    chart := c.toOpenPartialHomeomorph
    zero_mem := trivial
    centered := Subtype.ext center
    smooth := smooth_resolve.contDiffAt
    immersion := by
      have eq := ((smooth_coords.differentiable (by simp) (resolve 0)).hasFDerivAt.comp 0
        (smooth_resolve.differentiable (by simp) 0).hasFDerivAt).unique (hasFDerivAt_id 0)
      exact (show LeftInverse (fderiv ℝ coords (resolve 0)) (fderiv ℝ resolve 0) from
        fun v => DFunLike.congr_fun eq v).injective }
  refine ⟨{ on_diagonal := diagonal, signed := chart,
            reduced := ⟨Prod.fst, Prod.snd, contDiffAt_fst, contDiffAt_snd⟩,
            realizes := .of_forall fun _ => ⟨rfl, rfl⟩,
            boundary := .of_forall fun z => ?_,
            interchange := .of_forall fun z i j h => ?_ }, rfl, rfl⟩
  · change (z.2 ^ 2, z.2) = (z.2 ^ 2, -z.2) ↔ z.2 = 0
    simp [Prod.ext_iff]; constructor <;> intro h <;> linarith
  · fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      simp [chart, c, signedChart, resolve]

private theorem derivative_apply (ε : ℝ) (p v : Plane) :
    fderiv ℝ (project ε) p v =
      ((4 * p.2 ^ 3 + 2 * ε * p.2) * v.2,
        p.2 * v.1 + (p.1 - 3 * p.2 ^ 2) * v.2, v.1) := by
  have x := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have y := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have D := ((y.pow 4).add ((y.pow 2).const_mul ε)).prodMk
    ((y.mul (x.sub (y.pow 2))).prodMk x)
  refine (DFunLike.congr_fun D.fderiv v).trans ?_
  ext <;> simp <;> ring

private theorem minors_eq (ε s : ℝ) :
    (family ε K hK).heightProjectionMinors s 0 =
      fun w => (4 * w.2 ^ 3 + 2 * ε * w.2, w.1 - 3 * w.2 ^ 2) := by
  funext w
  let D := fderiv ℝ (project ε) w
  change ((D (1, 0)).2.2 * (D (0, 1)).1 - (D (0, 1)).2.2 * (D (1, 0)).1,
    (D (1, 0)).2.2 * (D (0, 1)).2.1 - (D (0, 1)).2.2 * (D (1, 0)).2.1) = _
  simp [D, derivative_apply]

/-- At the center, the original raw Whitney rank is deficient exactly at
zero repair coefficient. This derivative precedes odd division (F l.587–601). -/
theorem transverse_iff (ε s : ℝ) :
    (family ε K hK).IsTransverseHeightBranch s 0 ↔ ε ≠ 0 := by
  have x := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Plane))
  have y := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Plane))
  have D := (((y.pow 3).const_mul 4).add (y.const_mul (2 * ε))).prodMk
    (x.sub ((y.pow 2).const_mul 3))
  unfold FlagFamily.IsTransverseHeightBranch
  rw [minors_eq]
  change Surjective (fderiv ℝ _ (0 : Plane)) ↔ _
  apply Iff.trans (Iff.of_eq (congrArg (fun L : Plane →L[ℝ] Plane => Surjective L) D.fderiv))
  constructor
  · intro full hz
    obtain ⟨v, hv⟩ := full (1, 0)
    have := congrArg Prod.fst hv
    simp [hz] at this
  · intro h w
    refine ⟨(w.2, w.1 / (2 * ε)), ?_⟩
    ext <;> simp [h, mul_div_cancel₀, mul_comm]

private theorem not_heightCritical (ε s : ℝ) (p : Plane) :
    ¬(family ε K hK).IsHeightCritical s p := by
  intro zero
  change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) Prod.fst p = 0 at zero
  have eq := DFunLike.congr_fun (mvfderiv_eq_zero_iff.mpr zero)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (1, 0))
  simp only [mvfderiv_eq_fderiv, fderiv_fst, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    show (fst ℝ ℝ ℝ) (1, 0) = (1 : ℝ) from rfl, zero_apply, one_ne_zero] at eq

private theorem branch_iff {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) (p : Plane) :
    (family ε K hK).IsBranch s p ↔ p = 0 := by
  change ¬Injective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, FlagProjectionSpace) (project ε) p) ↔ _
  rw [← injective_mvfderiv_iff, mvfderiv_eq_fderiv]
  change ¬Injective ((fderiv ℝ (project ε) p) ∘ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p)) ↔ _
  rw [Injective.of_comp_iff' _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).bijective]
  constructor
  · intro bad
    by_contra nonzero
    apply bad
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [derivative_apply] at hv
    have ht := congrArg (fun z : FlagProjectionSpace => z.2.2) hv
    have ha := congrArg (fun z : FlagProjectionSpace => z.1) hv
    have hb := congrArg (fun z : FlagProjectionSpace => z.2.1) hv
    change v.1 = 0 at ht
    change (4 * p.2 ^ 3 + 2 * ε * p.2) * v.2 = 0 at ha
    change p.2 * v.1 + (p.1 - 3 * p.2 ^ 2) * v.2 = 0 at hb
    refine Prod.ext ht (by_contra fun hn => nonzero ?_)
    have first := (mul_eq_zero.mp ha).resolve_right hn
    have second : p.1 - 3 * p.2 ^ 2 = 0 :=
      (mul_eq_zero.mp (by simpa [ht] using hb)).resolve_right hn
    have factor : p.2 * (4 * p.2 ^ 2 + 2 * ε) = 0 := by nlinarith only [first]
    have hz : p.2 = 0 := (mul_eq_zero.mp factor).elim id (fun e => by
      by_contra ne
      nlinarith [sq_pos_of_ne_zero ne])
    exact Prod.ext (by simpa [hz] using second) hz
  · rintro rfl hi
    have eq : fderiv ℝ (project ε) 0 (0, 1) = fderiv ℝ (project ε) 0 0 := by
      simp [derivative_apply]
    simpa using congrArg Prod.snd (hi eq)

/-- The same origin is an ordinary resolved branch for every nonnegative
repair coefficient, including the non-Whitney stationary end. -/
theorem ordinary_origin {ε : ℝ} (hε : 0 ≤ ε) :
    FlagConfiguration.regularSingle (A := family ε K hK) 0 0 := by
  obtain ⟨b, ht, hh⟩ := exists_branch_chart (hK := hK) hε
  refine Or.inr ⟨(branch_iff (hK := hK) hε _ _).mpr rfl, not_heightCritical _ _ _, b, ?_, ?_⟩
  · simp [ht, fderiv_fst]
  · simp [ReducedBranchFlag.jacobian, ht, hh, fderiv_fst, fderiv_snd]

private theorem coordinates_of_double {ε : ℝ} (hε : 0 ≤ ε)
    (q : (family ε K hK).multiple 2) :
    resolve (coords q.val) = q.val ∧ (coords q.val).2 ≠ 0 :=
  let ⟨z, hn, hz⟩ := (multiple_eq_image hε).subset q.property
  ⟨hz ▸ congrArg resolve (coords_resolve z), hz ▸ (coords_resolve z).symm ▸ hn⟩

private def punctured : TopologicalSpace.Opens Plane :=
  ⟨{z | z.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩

private def doubleHomeomorph {ε : ℝ} (hε : 0 ≤ ε) :
    punctured ≃ₜ (family ε K hK).multiple 2 where
  toFun z := ⟨resolve z.val, (multiple_eq_image hε).symm.subset ⟨z.val, z.property, rfl⟩⟩
  invFun q := ⟨coords q.val, (coordinates_of_double hε q).2⟩
  left_inv z := Subtype.ext (coords_resolve z.val)
  right_inv q := Subtype.ext (coordinates_of_double hε q).1
  continuous_toFun := (smooth_resolve.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (smooth_coords.continuous.comp continuous_subtypeVal).subtype_mk _

private theorem double_chart {ε : ℝ} (hε : 0 ≤ ε) (q : (family ε K hK).multiple 2) :
    ∃ d : FlagDoubleTimeChart (family ε K hK) q,
      deriv (fun r => d.chart.height (family ε K hK) 0 (0, r)) 0 = 2 * (coords q.val).2 := by
  let a := coords q.val
  have hq := coordinates_of_double hε q
  let cut := punctured.openPartialHomeomorphSubtypeCoe ⟨⟨a, hq.2⟩⟩
  let c := (Homeomorph.addLeft a).toOpenPartialHomeomorph.trans
    (cut.symm.transHomeomorph (doubleHomeomorph (hK := hK) hε))
  have ha : a ∈ punctured := hq.2
  have mem (z : Plane) (hz : a + z ∈ punctured) : a + z ∈ cut.target := by
    rw [show cut.target = (punctured : Set Plane) from
      punctured.openPartialHomeomorphSubtypeCoe_target _]
    exact hz
  have hn : ∀ᶠ z : Plane in 𝓝 0, a + z ∈ punctured :=
    (continuous_const_add a).continuousAt.eventually
      (punctured.isOpen.mem_nhds (by simpa using ha : a + 0 ∈ punctured))
  have near : (fun z => (c z).val) =ᶠ[𝓝 0] fun z => resolve (a + z) :=
    hn.mono fun z hz => congrArg resolve (cut.right_inv (mem z hz))
  have hd : ContDiff ℝ ∞ (fun z => resolve (a + z)) :=
    smooth_resolve.comp (contDiff_const.add contDiff_id)
  have inj : Injective (fderiv ℝ (fun z => resolve (a + z)) 0) :=
    let back (w : Config) := coords w - a
    have hb : ContDiff ℝ ∞ back := smooth_coords.sub contDiff_const
    have hI : (back ∘ fun z => resolve (a + z)) = id :=
      funext fun z => by simp [back, coords_resolve _, add_sub_cancel_left]
    have D := (hb.differentiable (by simp) _).hasFDerivAt.comp 0
      (hd.differentiable (by simp) _).hasFDerivAt
    have inv := (hI ▸ D).unique (hasFDerivAt_id (0 : Plane))
    (show LeftInverse _ _ from fun v => DFunLike.congr_fun inv v).injective
  let d : FlagStratumChart _ q Plane := {
    chart := c
    zero_mem := ⟨trivial, mem 0 (by simpa using ha)⟩
    centered := Subtype.ext (near.eq_of_nhds.trans (by simpa using hq.1))
    smooth := hd.contDiffAt.congr_of_eventuallyEq near
    immersion := (near.fderiv_eq (𝕜 := ℝ)).symm ▸ inj }
  have time : ∀ᶠ z in 𝓝 0, d.time z = q.val.1 + z.1 :=
    near.mono fun _ hz => congrArg Prod.fst hz
  refine ⟨⟨d,time⟩, ?_⟩
  have height := ((continuous_const.prodMk continuous_id).continuousAt
    (x := (0 : ℝ))).eventually near
  have eqn : (fun r => d.height (family ε K hK) 0 (0, r)) =ᶠ[𝓝 0]
      fun r => (a.2 + r) ^ 2 :=
    height.mono fun _ hz => congrArg (fun w : Config => (w.2 0).1) hz
  exact eqn.deriv_eq.trans ((((hasDerivAt_id 0).const_add a.2).pow 2).deriv.trans (by simp [a]))

private theorem not_regularDouble {ε : ℝ} (hε : 0 ≤ ε)
    (q : (family ε K hK).multiple 2) : ¬FlagConfiguration.regularDouble q := by
  obtain ⟨d, deriv⟩ := double_chart hε q
  intro regular
  have ext := d.chart.isLocalExtrOn_of_regularDouble d.chart.zero_mem
    (d.chart.centered.symm ▸ regular)
  have center : d.chart.time 0 = q.val.1 := congrArg (fun w => w.val.1) d.chart.centered
  have near : ContinuousAt (fun r : ℝ => ((0 : ℝ), r)) 0 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have ht : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝 0)
      (𝓝[{z | d.chart.time z = d.chart.time 0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨near.tendsto,
      (near.eventually d.time_eq).mono fun r hr => by simpa [center] using hr⟩
  have scalar : IsLocalExtr (fun r => d.chart.height (family ε K hK) 0 (0, r)) 0 :=
    ext.comp_of_tendsto (g := fun r : ℝ => ((0 : ℝ), r)) (b := (0 : ℝ)) ht
  have ne := (coordinates_of_double hε q).2
  exact (mul_ne_zero (by norm_num) ne) (deriv.symm.trans scalar.deriv_eq_zero)

private theorem no_triple {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (q : (family ε K hK).multiple k) (i : Fin 3 ↪ Fin k) : False := by
  let x := q.val.2 ∘ i
  have inj := q.property.1.comp i.injective
  have h (j : Fin 3) (hj : j ≠ 0) :=
    pair_eq hε (inj.ne hj.symm) (q.property.2 (i 0) (i j))
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  exact absurd (inj (show x 1 = x 2 from
    Prod.ext (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.1.trans h₂.2.2.1.symm))) (by decide)

private theorem regular_pair {ε : ℝ} (hε : 0 ≤ ε) (q : (family ε K hK).multiple 2) :
    (family ε K hK).IsRegularMultipleAtTime q.val.1 q.val.2 := by
  let x := q.val.2
  let L (i : Fin 2) := (fderiv ℝ (project ε) (x i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Plane) i)
  have hd (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → Plane => project ε (w i)) (L i) x :=
    ((smooth_project ε).differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_apply i x)
  let D := ContinuousLinearMap.pi (fun i : Fin 1 => L i.succ - L 0)
  have hD : HasFDerivAt (fun w => (family ε K hK).multipleDifference x (q.val.1, w)) D x :=
    hasFDerivAt_pi.mpr fun i => (hd i.succ).sub (hd 0)
  change Surjective (fderiv ℝ _ x)
  rw [hD.fderiv]
  obtain ⟨hx, hy, opp, nonzero⟩ := pair_eq hε (q.property.1.ne (by decide : (0 : Fin 2) ≠ 1))
    (q.property.2 0 1)
  let u := (x 0).2
  let a := 4 * u ^ 3 + 2 * ε * u
  have hu : u ≠ 0 := nonzero
  have ha : a ≠ 0 := by
    change 4 * u ^ 3 + 2 * ε * u ≠ 0
    rw [show 4 * u ^ 3 + 2 * ε * u = u * (4 * u ^ 2 + 2 * ε) by ring]
    exact mul_ne_zero hu (by nlinarith [sq_pos_of_ne_zero hu])
  intro w
  let p := w 0
  -- Solve first for the sum and difference of the two depth velocities.
  let m := -p.1 / a
  let n := (p.2.1 + u * p.2.2) / (2 * u ^ 2)
  let v : Fin 2 → Plane := ![(0, (m + n) / 2), (p.2.2, (m - n) / 2)]
  refine ⟨v, funext fun i => ?_⟩
  fin_cases i
  change fderiv ℝ (project ε) (x 1) (v 1) - fderiv ℝ (project ε) (x 0) (v 0) = p
  rw [derivative_apply, derivative_apply]
  have h₀ : (x 0).1 = u ^ 2 := hx
  have h₁ : (x 1).1 = u ^ 2 := hy
  have h₂ : (x 1).2 = -u := opp
  rw [h₀, h₁, h₂]
  have negA : 4 * (-u) ^ 3 + 2 * ε * -u = -a := by dsimp [a]; ring
  rw [negA]
  ext <;> simp [v, m, n, show (x 0).2 = u from rfl] <;> field_simp <;> ring

/-- The stationary movie is an ordinary slice for every compact source
core, including a full neighborhood on both sides of the branch depth.
The resolved height has derivative 2u along the punctured double curve. -/
theorem regularSlice {ε : ℝ} (hε : 0 ≤ ε) : RegularFlagSlice (family ε K hK) 0 := by
  let A := family ε K hK
  have single {s : ℝ} {p : Plane} (hb : A.IsBranch s p ∨ A.IsHeightCritical s p) : p = 0 :=
    hb.elim ((branch_iff hε s p).mp) (fun h => (not_heightCritical _ _ _ h).elim)
  have notThree {k : ℕ} (q : A.multiple k) (hk : 3 ≤ k) := no_triple hε q (Fin.castLEEmb hk)
  have site {c : FlagConfiguration A} (ordinary : c.IsOrdinary) :
      (c.sources : Set Plane) = {0} := by
    rcases ordinary with ⟨p, hp, hh⟩ | ⟨q, _, _, hq⟩ | ⟨q, _⟩
    · have hb : A.IsBranch c.parameter p ∨ A.IsHeightCritical c.parameter p :=
        hh.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
      exact single hb ▸ hp
    · exact (not_regularDouble hε q hq).elim
    · exact (notThree q le_rfl).elim
  refine {
    single := fun _ _ h => (single h).symm ▸ ordinary_origin hε
    isolated_height_critical := fun p _ h => (not_heightCritical _ _ p h).elim
    double := ?_
    triple := fun q _ _ => (notThree q le_rfl).elim
    regular_multiple_at_time := ?_
    no_quadruple := fun q _ _ => notThree q (by decide)
    distinct_heights := fun _ _ _ _ oc od _ =>
      Finset.coe_injective ((site oc).trans (site od).symm) }
  · intro q _ _
    obtain ⟨d, slope⟩ := double_chart hε q
    have hz := coordinates_of_double hε q
    refine ⟨fun i => ⟨?_, not_heightCritical _ _ _⟩,
      d, Or.inl (slope ▸ mul_ne_zero (by norm_num) hz.2)⟩
    intro hb
    have zero := congrArg Prod.snd ((branch_iff hε _ _).mp hb)
    rw [← hz.1] at zero
    fin_cases i <;> simp [resolve, hz.2] at zero
  · intro k hk _ q _ _
    by_cases he : k = 1
    · subst k
      exact regular_pair hε q
    · exact (notThree q (by omega)).elim

/-- Equality on a frozen end slice fixes the raw derivative there, even
when a comparison changes the embedding away from that slice. -/
theorem not_transverse_of_frozen {B : FlagFamily Plane} {s : ℝ}
    (frozen : B.embed s = (family 0 K hK).embed s) : ¬B.IsTransverseHeightBranch s 0 := by
  have eqn : B.projection s = (family 0 K hK).projection s := congrArg (fun f p => (f p).1) frozen
  have minors : B.heightProjectionMinors s 0 = (family 0 K hK).heightProjectionMinors s 0 := by
    funext w
    simp only [FlagFamily.heightProjectionMinors, eqn]
  simpa only [FlagFamily.IsTransverseHeightBranch, minors] using
    (mt (transverse_iff (hK := hK) 0 s).mp (not_not_intro rfl))

/-- A compact disk with the offending branch in its interior. The full
ordinary end passes the current slice predicate. A family fixing this
slice cannot make its central raw Whitney derivative surjective (F l.587–601). -/
theorem exists_ordinary_frozen_end :
    ∃ A : FlagFamily FlagSourcePlane, (0 : Plane) ∈ interior A.core ∧
      RegularFlagSlice A 0 ∧ A.IsBranch 0 0 ∧
      ∀ B : FlagFamily FlagSourcePlane, B.embed 0 = A.embed 0 →
        ¬B.IsTransverseHeightBranch 0 0 :=
  let K := Metric.closedBall (0 : Plane) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  ⟨family 0 K hK, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one),
    regularSlice (le_refl 0), (branch_iff (hK := hK) (le_refl 0) 0 0).mpr rfl,
    fun _ h => not_transverse_of_frozen h⟩

end ExoticS4.Movie.FrozenBranchEnd
