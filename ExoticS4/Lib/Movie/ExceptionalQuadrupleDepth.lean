module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleCollar
public import ExoticS4.Lib.Movie.ExceptionalGraphDeformation
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric

/-!
# Independent depth levels in the framed MM10 reference collars

F lines 596–601 and 1272–1276. Sorting the projected triple slopes leaves
the order of the lifted sheets arbitrary. Smooth depth selectors keep the
changes near all four sheets independent. They give an increasing fiber
coordinate and an exterior-fixed collar comparison for any four distinct levels.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.Depth

open Function Set Filter
open scoped ContDiff Manifold Topology NNReal

/-- Four smooth functions on physical depth, the standard coordinate selectors
on neighborhoods of the four distinct central levels. -/
structure Tubes (level : Fin 4 → ℝ) where
  /-- Smooth selector of one central sheet on the depth line. -/
  weight : Fin 4 → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  compact : ∀ i, HasCompactSupport (weight i)
  reads : ∀ i, ∀ᶠ d in 𝓝 (level i), ∀ j, weight j d = if j = i then 1 else 0

/-- Distinct levels have smooth selectors with compact support. -/
theorem exists_tubes (level : Fin 4 → ℝ) (hi : Injective level) : Nonempty (Tubes level) := by
  classical
  let forbidden (i : Fin 4) := (Finset.univ.erase i).image level
  have hopen (i : Fin 4) : IsOpen (forbidden i : Set ℝ)ᶜ :=
    (forbidden i).finite_toSet.isClosed.isOpen_compl
  have hmem (i : Fin 4) : level i ∈ (forbidden i : Set ℝ)ᶜ := by simp [forbidden, hi.eq_iff]
  choose b hb _ hone hc hsub using fun i =>
    (isCompact_singleton (x := level i)).exists_contDiff_cutoff_eventuallyEq_one
      (hopen i) (singleton_subset_iff.mpr (hmem i))
  refine ⟨⟨b, hb, hc, fun i => Filter.eventually_all.mpr fun j => ?_⟩⟩
  by_cases h : j = i
  · subst j
    simpa using hone i (level i) (mem_singleton _)
  · have hf : level i ∈ forbidden j := Finset.mem_image.mpr ⟨i, by simp [Ne.symm h], rfl⟩
    have hn : level i ∉ tsupport (b j) := fun hx => hsub j hx hf
    filter_upwards [(isClosed_tsupport (b j)).isOpen_compl.mem_nhds hn] with d hd
    simpa [h] using image_eq_zero_of_notMem_tsupport hd

variable {level : Fin 4 → ℝ}

/-- On the whole depth line, sum the four individually prescribed translations. -/
def Tubes.displace (T : Tubes level) (a : Fin 4 → ℝ) (d : ℝ) : ℝ :=
  ∑ i, a i * T.weight i d

theorem Tubes.eventually_displace (T : Tubes level) (i : Fin 4) :
    ∀ᶠ d in 𝓝 (level i), ∀ a, T.displace a d = a i :=
  (T.reads i).mono fun d hd a => by simp [Tubes.displace, hd]

theorem Tubes.smooth_displace (T : Tubes level) :
    ContDiff ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => T.displace p.1 p.2) :=
  ContDiff.sum fun i _ => ((contDiff_apply ℝ _ i).comp contDiff_fst).mul
    ((T.smooth i).comp contDiff_snd)

private theorem Tubes.lipschitz_bounds (T : Tubes level) :
    ∃ L : Fin 4 → ℝ≥0, ∀ a : Fin 4 → ℝ,
      LipschitzWith (∑ i, ‖a i‖₊ * L i) (T.displace a) := by
  choose L hL using fun i => (T.smooth i).lipschitzWith_of_hasCompactSupport (T.compact i) (by simp)
  refine ⟨L, fun a => ?_⟩
  have h (i : Fin 4) := (lipschitzWith_smul (a i)).comp (hL i)
  change LipschitzWith _ (fun d => ∑ i, a i * T.weight i d)
  simp only [Fin.sum_univ_four]
  simpa only [smul_eq_mul, Function.comp_def] using
    (((h 0).add (h 1)).add (h 2)).add (h 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A depth normalization fixes every projected coordinate. On each open
sheet tube it pulls back the entire depth normal by translation. The formula
is smooth jointly in deformation parameter, base and physical depth. -/
structure Flattening (D : E → Fin 4 → ℝ) (U : Set E) where
  /-- The actual change of ambient depth. -/
  move : ℝ → E → ℝ → ℝ
  smooth : ContDiff ℝ ∞ (fun p : ℝ × E × ℝ => move p.1 p.2.1 p.2.2)
  start : ∀ z d, move 0 z d = d
  fiber : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
    ∃ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ d, φ d = move u z d) ∧ StrictMono (move u z)
  /-- Compact footprint on the projected base. -/
  baseSupport : Set E
  /-- Compact footprint in the depth line. -/
  depthSupport : Set ℝ
  compact_base : IsCompact baseSupport
  compact_depth : IsCompact depthSupport
  inside : baseSupport ⊆ U
  fixed : ∀ u z d, z ∉ baseSupport ∨ d ∉ depthSupport → move u z d = d
  normal : ∀ i, ∀ᶠ p : E × ℝ in 𝓝 (0, D 0 i), ∀ u : ℝ,
    move u p.1 p.2 - ((1 - u) * D p.1 i + u * D 0 i) = p.2 - D p.1 i

private theorem strictMono_add_small {f : ℝ → ℝ} {k : ℝ≥0} (hf : LipschitzWith k f) (hk : k < 1) :
    StrictMono (fun x => x + f x) := by
  intro x y hxy
  have h := hf.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hxy)] at h
  have h' : (k : ℝ) < 1 := by exact_mod_cast hk
  nlinarith [le_abs_self (f x - f y), mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h')]

/-- F lines 596–601. Simultaneously flatten all four true lifted depth
graphs to their central levels by increasing ambient fiber diffeomorphisms.
The changes have compact support in any specified base neighborhood. -/
theorem exists_flattening (D : E → Fin 4 → ℝ) (hD : ContDiff ℝ ∞ D) (hi : Injective (D 0))
    {U : Set E} (hU : IsOpen U) (h0 : 0 ∈ U) : Nonempty (Flattening D U) := by
  classical
  obtain ⟨T⟩ := exists_tubes (D 0) hi
  obtain ⟨L, hL⟩ := T.lipschitz_bounds
  let bound (z : E) : ℝ≥0 := ∑ i, ‖D 0 i - D z i‖₊ * L i
  have hb : Continuous bound := continuous_finsetSum _ fun i _ =>
    (continuous_const.sub ((continuous_apply i).comp hD.continuous)).nnNorm.mul_const _
  let V := U ∩ bound ⁻¹' Iio 1
  have hV : IsOpen V := hU.inter (isOpen_Iio.preimage hb)
  have hzV : (0 : E) ∈ V := ⟨h0, by simp [bound]⟩
  obtain ⟨χ, hχ, hr, hone, hc, hsub⟩ :=
    (isCompact_singleton (x := (0 : E))).exists_contDiff_cutoff_eventuallyEq_one hV
      (singleton_subset_iff.mpr hzV)
  let a (u : ℝ) (z : E) (i : Fin 4) := (u * χ z) * (D 0 i - D z i)
  let move (u : ℝ) (z : E) (d : ℝ) := d + T.displace (a u z) d
  have small (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (z : E) :
      (∑ i, ‖a u z i‖₊ * L i) < 1 := by
    by_cases hz : z ∈ tsupport χ
    · apply lt_of_le_of_lt (b := bound z) _ (show bound z < 1 from (hsub hz).2)
      change (∑ i, ‖a u z i‖₊ * L i) ≤ ∑ i, ‖D 0 i - D z i‖₊ * L i
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hrz := hr (mem_range_self z)
      have huχ : |u * χ z| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg hu.1 hrz.1)]
        exact (mul_le_of_le_one_left hrz.1 hu.2).trans hrz.2
      change ‖a u z i‖ ≤ ‖D 0 i - D z i‖
      simpa only [a, Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_left (abs_nonneg (D 0 i - D z i)) huχ
    · simp [a, image_eq_zero_of_notMem_tsupport hz]
  let K := ⋃ i, tsupport (T.weight i)
  refine ⟨⟨move, ?_, ?_, ?_, tsupport χ, K, hc, isCompact_iUnion T.compact,
    fun z hz => (hsub hz).1, ?_, ?_⟩⟩
  · have ha : ContDiff ℝ ∞ (fun p : ℝ × E × ℝ => a p.1 p.2.1) := contDiff_pi.mpr fun i =>
      (contDiff_fst.mul (hχ.comp contDiff_snd.fst)).mul
        (contDiff_const.sub (((contDiff_apply ℝ _ i).comp hD).comp contDiff_snd.fst))
    exact contDiff_snd.snd.add (T.smooth_displace.comp (ha.prodMk contDiff_snd.snd))
  · intro z d
    simp [move, Tubes.displace, a]
  · intro u hu z
    let dis := T.displace (a u z)
    have hdis : ContDiff ℝ ∞ dis := T.smooth_displace.comp (contDiff_const.prodMk contDiff_id)
    have hl := hL (a u z)
    exact ⟨hl.idAddDiffeomorph (small u hu z) hdis (by simp),
      fun d => congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) d,
      strictMono_add_small hl (small u hu z)⟩
  · intro u z d hx
    rcases hx with hx | hx
    · simp [move, Tubes.displace, a, image_eq_zero_of_notMem_tsupport hx]
    · have hzero (i : Fin 4) : T.weight i d = 0 :=
        image_eq_zero_of_notMem_tsupport fun hd => hx (mem_iUnion.mpr ⟨i, hd⟩)
      simp [move, Tubes.displace, hzero]
  · intro i
    filter_upwards [(continuous_fst.tendsto ((0 : E), D 0 i)).eventually (hone 0 (mem_singleton _)),
      (continuous_snd.tendsto ((0 : E), D 0 i)).eventually (T.eventually_displace i)]
      with p hp hd u
    simp only [move, hd, a, hp, mul_one]
    ring

omit [FiniteDimensional ℝ E] in
/-- The final fiber map makes each actual depth graph constant on its germ. -/
theorem Flattening.graph {D : E → Fin 4 → ℝ} {U : Set E} (T : Flattening D U)
    (hD : Continuous D) : ∀ᶠ z in 𝓝 0, ∀ i, T.move 1 z (D z i) = D 0 i := by
  apply Filter.eventually_all.mpr
  intro i
  have hg := (continuous_id.prodMk ((continuous_apply i).comp hD)).tendsto (0 : E)
  exact (hg.eventually (T.normal i)).mono fun z hz => sub_eq_zero.mp (by simpa using hz 1)

/-- Each flattening stage is a diffeomorphism of the whole base-depth
product. Its inverse depends smoothly on the base, including across the
support boundary. The fiberwise inverse need not be chosen as extra data. -/
theorem Flattening.exists_ambient {D : E → Fin 4 → ℝ} {U : Set E} (T : Flattening D U)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ Φ : (E × ℝ) ≃ₘ^∞⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ),
      ∀ p, Φ p = (p.1, T.move u p.1 p.2) := by
  let g (p : E × ℝ) := T.move u p.1 p.2
  have h : ContDiff ℝ ∞ g := T.smooth.comp (contDiff_const.prodMk contDiff_id)
  choose φ hφ _ using T.fiber u hu
  have eqn (z : E) : (fun d => g (z, d)) = φ z := funext (fun d => (hφ z d).symm)
  have bij (z : E) : Bijective (fun d => g (z, d)) := eqn z ▸ (φ z).bijective
  have inj (z : E) (d : ℝ) : Injective (fderiv ℝ (fun w => g (z, w)) d) := by
    rw [eqn z]
    have hf := (contMDiff_iff_contDiff.mp (φ z).contMDiff).differentiable (by simp) d
    have hi := (contMDiff_iff_contDiff.mp (φ z).symm.contMDiff).differentiable (by simp) (φ z d)
    have hid : (φ z).symm ∘ (φ z) = id := funext (φ z).symm_apply_apply
    have he := fderiv_comp d hi hf
    rw [hid, fderiv_id] at he
    exact Injective.of_comp (f := fderiv ℝ (φ z).symm (φ z d)) (show Injective
        ((fderiv ℝ (φ z).symm (φ z d)).comp (fderiv ℝ (φ z) d)) by
      rw [← he]; exact injective_id)
  have hinv := (h.contDiffOn (s := univ ×ˢ univ)).parametric_invFun_of_injective_fderiv
    isOpen_univ (by simp) (fun z _ => bij z) (fun z _ => inj z) rfl
  rw [univ_prod_univ, contDiffOn_univ] at hinv
  refine ⟨{ toFun := fun p => (p.1, g p)
            invFun := fun p => (p.1, invFun (fun d => g (p.1, d)) p.2)
            left_inv := fun p => Prod.ext rfl (leftInverse_invFun (bij p.1).1 p.2)
            right_inv := fun p => Prod.ext rfl (rightInverse_invFun (bij p.1).2 p.2)
            contMDiff_toFun := (contDiff_fst.prodMk h).contMDiff
            contMDiff_invFun := (contDiff_fst.prodMk hinv).contMDiff }, fun _ => rfl⟩

/-- The full framed normal coordinates for the reference graphs at independent
physical depths. The labels retain their projected roles. -/
def normal (level : Fin 4 → ℝ) (s t b : ℝ) (i : Fin 4) (y d : ℝ) : ℝ × ℝ :=
  (y - ReferenceWord.Placed.collaredGraph s t b i, d - level i)

/-- The outer-parameter change moves only the fourth projected graph. Its
depth selector may be supported at any of the four physical levels. -/
def Tubes.shear (T : Tubes level) (s s' b d y : ℝ) :=
  y - 12 / 19 * (s' - s) * ReferenceWord.Placed.cutoff b * T.weight 3 d

theorem Tubes.smooth_shear (T : Tubes level) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      T.shear z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  dsimp [Tubes.shear, ReferenceWord.Placed.cutoff]
  have hw : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ × ℝ => T.weight 3 z.2.2.2.1) :=
    (T.smooth 3).comp (by fun_prop)
  fun_prop

theorem Tubes.shear_inverse (T : Tubes level) (s s' b d y : ℝ) :
    T.shear s' s b d (T.shear s s' b d y) = y := by unfold Tubes.shear; ring

/-- The braid ends stay fixed pointwise, at every depth. -/
theorem Tubes.shear_end (T : Tubes level) (s s' d y : ℝ) {b : ℝ} (hb : 17 ≤ |b|) :
    T.shear s s' b d y = y := by simp [Tubes.shear, ReferenceWord.Placed.cutoff_end hb]

/-- Equality of the two normal coordinates on open tubes of every sheet. In
particular this holds on the two triple-free movie-height collars. -/
theorem Tubes.normal_shear (T : Tubes level) (i : Fin 4) :
    ∀ᶠ d in 𝓝 (level i), ∀ s s' t b y : ℝ,
      normal level s' t b i (T.shear s s' b d y) d = normal level s t b i y d := by
  filter_upwards [T.reads i] with d hd s s' t b y
  unfold normal Tubes.shear
  rw [hd 3]
  fin_cases i <;> norm_num [ReferenceWord.Placed.collaredGraph, ReferenceWord.Placed.graph]
  ring

end ExoticS4.Movie.ExceptionalQuadruple.Depth
