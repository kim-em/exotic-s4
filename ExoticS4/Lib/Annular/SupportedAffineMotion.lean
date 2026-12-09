module

public import ExoticS4.Lib.Annular.MovingPolarExterior
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local simultaneous affine input germs with fixed boundary faces

At F 387–398 nearby framed centres must be moved inside their chambers.
A spatial bump at every labelled centre realizes both its displacement and
its linear change on an open neighbourhood. A second cutoff in parameter
space keeps the full ambient map a diffeomorphism for every parameter.
-/

@[expose] public noncomputable section

open Set Filter Metric Function
open scoped ContDiff Manifold Topology NNReal

namespace ExoticS4.Annular.SupportedAffineMotion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Diff" => E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
private theorem small_motion {g : P × E → E} (hg : ContDiff ℝ ∞ g)
    (start : ∀ x, g (0, x) = x) {K : Set E} (hc : IsCompact K)
    (out : ∀ p, EqOn (fun x ↦ g (p, x)) id Kᶜ) :
    ∃ W ∈ 𝓝 (0 : P), ∀ p ∈ W, ∃ e : Diff, ∀ x, e x = g (p, x) := by
  have hd : Continuous (fun z : P × E ↦ fderiv ℝ (fun x ↦ g (z.1,x)) z.2) :=
    ((hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).fderiv
      (f := fun z : P × E ↦ fun x ↦ g (z.1,x)) (m := ∞) (n := 0)
      contDiff_snd (by simp)).continuous
  let good := {z : P × E | ‖fderiv ℝ (fun x ↦ g (z.1,x)) z.2 -
    ContinuousLinearMap.id ℝ E‖ < (1/2 : ℝ)}
  have hopen : IsOpen good := isOpen_lt (hd.sub continuous_const).norm continuous_const
  have seed : {(0 : P)} ×ˢ K ⊆ good := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    exact (show p = 0 from hp) ▸ (by simp [good, show (fun x ↦ g (0, x)) = id from funext start])
  obtain ⟨W,V,hW,_,h₀,hK,hbound⟩ := generalized_tube_lemma isCompact_singleton hc hopen seed
  have smooth (p : P) : ContDiff ℝ ∞ (fun x ↦ g (p, x)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨W, hW.mem_nhds (h₀ rfl), fun p hp ↦
    (smooth p).exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le
      (by simp) (by norm_num : (1/2 : ℝ≥0) < 1) (fun x ↦ ?_)⟩
  by_cases hx : x ∈ K
  · exact_mod_cast (hbound (show (p, x) ∈ W ×ˢ V from ⟨hp,hK hx⟩)).le
  · have he : (fun x ↦ g (p, x)) =ᶠ[𝓝 x] id :=
      mem_of_superset (hc.isClosed.isOpen_compl.mem_nhds hx) (out p)
    simp [Function.comp_def, he.fderiv_eq]

private theorem global_motion {g : P × E → E} (hg : ContDiff ℝ ∞ g)
    (start : ∀ x, g (0, x) = x) {K : Set E} (hc : IsCompact K)
    (out : ∀ p, EqOn (fun x ↦ g (p, x)) id Kᶜ) :
    ∃ e : P → Diff, ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : P × E ↦ (e z.1).symm z.2) ∧ (∀ p, EqOn (e p) id Kᶜ) ∧
      ∀ᶠ p in 𝓝 (0 : P), ∀ x, e p x = g (p, x) := by
  obtain ⟨W,hW,realize⟩ := small_motion hg start hc out
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨clip,hs,hid,hclip⟩ := TauCeti.exists_contDiff_eventuallyEq_id_forall_mem_ball
    («E» := P) hr
  choose e eqn using fun p ↦ realize (clip p) (hball (hclip p))
  have he : ContDiff ℝ ∞ (fun z : P × E ↦ e z.1 z.2) :=
    (show (fun z : P × E ↦ e z.1 z.2) = (g ∘ fun z ↦ (clip z.1,z.2)) from
      funext fun z ↦ eqn _ _).symm ▸ hg.comp ((hs.comp contDiff_fst).prodMk contDiff_snd)
  have hi := (he.contDiffOn (s := univ ×ˢ univ)).parametric_invFun_of_injective_fderiv
    isOpen_univ (by simp) (fun p _ ↦ (e p).bijective)
    (fun p _ x ↦ ((e p).fderiv_bijective (by simp) x).injective) rfl
  refine ⟨e,he,?_,fun p x hx ↦ (eqn _ _).trans (out _ hx),
    hid.mono fun p hp x ↦ (eqn _ _).trans (congrArg (fun q ↦ g (q,x)) hp)⟩
  have inv (p : P) : invFun (e p) = (e p).symm :=
    funext fun y ↦ (e p).injective ((invFun_eq ((e p).surjective y)).trans
      ((e p).apply_symm_apply y).symm)
  simpa only [univ_prod_univ, contDiffOn_univ, inv] using hi

variable {n : ℕ} (a : Fin n → E)

private theorem disjoint_bumps (ha : Injective a) {U : Set E} (hU : IsOpen U)
    (hin : ∀ i, a i ∈ U) :
    ∃ χ : ∀ i, ContDiffBump (a i), (∀ i, tsupport (χ i) ⊆ U) ∧
      Pairwise (fun i j ↦ Disjoint (tsupport (χ i)) (tsupport (χ j))) := by
  obtain ⟨V,hV,sep⟩ := (finite_range a).t2_separation
  have room (i : Fin n) := (hU.inter (hV (a i)).2).mem_nhds ⟨hin i,(hV (a i)).1⟩
  choose r hr sub using fun i ↦ Metric.mem_nhds_iff.mp (room i)
  choose χ hχ using fun i ↦ TauCeti.exists_contDiffBump_tsupport_subset_ball (a i) (hr i)
  exact ⟨χ,fun i ↦ (hχ i).trans ((sub i).trans inter_subset_left),fun i j hij ↦
    (sep (mem_range_self i) (mem_range_self j) (ha.ne hij)).mono
      ((hχ i).trans ((sub i).trans inter_subset_right))
      ((hχ j).trans ((sub j).trans inter_subset_right))⟩

/-- Displacement and change of derivative, relative to the reference coordinates,
for each genuine labelled input (F 386–393). -/
abbrev Changes (n : ℕ) := Fin n → E × (E →L[ℝ] E)

private def perturb (χ : ∀ i, ContDiffBump (a i)) (z : Changes n × E) : E :=
  z.2 + ∑ i, χ i z.2 • ((z.1 i).1 + (z.1 i).2 (z.2 - a i))

private theorem smooth_perturb (χ : ∀ i, ContDiffBump (a i)) :
    ContDiff ℝ ∞ (perturb a χ) := by
  exact contDiff_snd.add (ContDiff.sum fun i _ ↦ ((χ i).contDiff.comp contDiff_snd).smul
    (by fun_prop : ContDiff ℝ ∞ (fun z : Changes n × E ↦ (z.1 i).1 + (z.1 i).2 (z.2 - a i))))

/-- F 387–398. Every nearby tuple of positions and derivatives is realized on
full affine germs, simultaneously. Both directions are jointly smooth in the
tuple. A single compact support stays inside the given physical chamber. -/
theorem exists_affine_germs (ha : Injective a) {U : Set E} (hU : IsOpen U)
    (hin : ∀ i, a i ∈ U) :
    ∃ (e : Changes n → Diff) (K : Set E) (O : Fin n → Set E),
      IsCompact K ∧ K ⊆ U ∧ (∀ i, IsOpen (O i) ∧ a i ∈ O i) ∧
      ContDiff ℝ ∞ (fun z : Changes n × E ↦ e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : Changes n × E ↦ (e z.1).symm z.2) ∧
      (∀ p, EqOn (e p) id Kᶜ) ∧ ∀ᶠ p in 𝓝 (0 : Changes n), ∀ i, ∀ x ∈ O i,
        e p x = x + ((p i).1 + (p i).2 (x - a i)) := by
  obtain ⟨χ,hχ,sep⟩ := disjoint_bumps a ha hU hin
  let K := ⋃ i, tsupport (χ i)
  have compact : IsCompact K := isCompact_iUnion fun i ↦ (χ i).hasCompactSupport
  have outer (p : Changes n) : EqOn (fun x ↦ perturb a χ (p, x)) id Kᶜ := by
    intro x hx
    have zero (i : Fin n) : χ i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ hx (mem_iUnion.mpr ⟨i,h⟩))
    simp [perturb,zero]
  obtain ⟨e,fw,bw,fixed,realize⟩ := global_motion (smooth_perturb a χ)
    (fun x ↦ by simp [perturb]) compact outer
  refine ⟨e,K,(fun i ↦ ball (a i) (χ i).rIn),compact,iUnion_subset hχ,
    fun i ↦ ⟨isOpen_ball,mem_ball_self (χ i).rIn_pos⟩,fw,bw,fixed,?_⟩
  filter_upwards [realize] with p hp
  intro i x hx
  have one := (χ i).one_of_mem_closedBall (ball_subset_closedBall hx)
  have hmem : x ∈ tsupport (χ i) := subset_tsupport _ (by simp [mem_support,one])
  have zero (j : Fin n) (hj : j ≠ i) : χ j x = 0 :=
    image_eq_zero_of_notMem_tsupport ((sep hj.symm).notMem_of_mem_left hmem)
  rw [hp x, perturb, Finset.sum_eq_single i]
  · simp [one]
  · exact fun j _ hj ↦ by simp [zero j hj]
  · simp

section Configurations

open MovingPolarExterior

variable {U : Set E} {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E (Fin 3)}

local notation "Centers" => LinearInputConfiguration n U coordinates ambient

/-- Extract the displacement and the relative linear frame directly from two
framed configurations, using the original input label (F 387–390). -/
def change (b z : Centers) : Changes n := fun i ↦
  ((z.val i).proj - (b.val i).proj, (inputFrame i z : E →L[ℝ] E).comp
    ((inputFrame i b).symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)

theorem change_self (b : Centers) : change b b = 0 := by
  funext i
  exact Prod.ext (sub_self _) (sub_eq_zero.mpr (ContinuousLinearMap.ext fun v ↦
    (inputFrame i b).apply_symm_apply v))

theorem continuous_change (b : Centers) : Continuous (change b) :=
  continuous_pi fun i ↦
    ((continuous_inputFrame i).center_cont.sub continuous_const).prodMk
      (((continuous_inputFrame i).forward_cont.clm_comp continuous_const).sub continuous_const)

/-- F 387–398. On a neighbourhood of *each actual configuration* the
jointly smooth ambient family realizes the full prescribed affine change
on an open patch about every source centre. The motion is stationary off
one compact subset of the physical chamber, in both cut and uncut versions. -/
theorem exists_configuration_motion (hU : IsOpen U) (b : Centers) :
    ∃ (W : TopologicalSpace.Opens Centers) (e : Changes n → Diff)
        (K : Set E) (O : Fin n → Set E),
      b ∈ W ∧ IsCompact K ∧ K ⊆ U ∧ (∀ i, IsOpen (O i) ∧ (b.val i).proj ∈ O i) ∧
      ContDiff ℝ ∞ (fun z : Changes n × E ↦ e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : Changes n × E ↦ (e z.1).symm z.2) ∧
      (∀ p, EqOn (e p) id Kᶜ) ∧ ∀ z ∈ W, ∀ i, ∀ x ∈ O i,
        e (change b z) x = (z.val i).proj +
          inputFrame i z ((inputFrame i b).symm (x - (b.val i).proj)) := by
  obtain ⟨e,K,O,hK,sub,hO,fw,bw,out,germ⟩ := exists_affine_germs
    (fun i ↦ (b.val i).proj) b.property.2 hU (fun i ↦ (b.property.1 i).1)
  have limit : Tendsto (change b) (𝓝 b) (𝓝 0) := change_self b ▸ (continuous_change b).tendsto b
  obtain ⟨W,hW,openW,hb⟩ := mem_nhds_iff.mp (limit.eventually germ)
  refine ⟨⟨W,openW⟩,e,K,O,hb,hK,sub,hO,fw,bw,out,fun z hz i x hx ↦ ?_⟩
  rw [hW hz i x hx]
  simp only [change, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
  abel

end Configurations

end ExoticS4.Annular.SupportedAffineMotion
