/-
Simultaneous ambient normal coordinates preserving the framing (F l.692–713).
-/
module

public import ExoticS4.Lib.Movie.FramedCutCollar

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Product collars at a transverse common level

Lift translations in the common normal space while keeping the complete
defining function constant near the cut sheet. The collar is built using the
actual normal map, so constraints on any of its coordinates or sectors are
read in the same product chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4}
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- Lift one normal direction in an adapted chart of a submersion. -/
private theorem exists_local_normalField {g : X → N} {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) (hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, N) ∞ g U)
    (hreg : IsRegularPoint (𝓡 4) 𝓘(ℝ, N) g x) (v : N) :
    ∃ V ∈ 𝓝 x, ∃ Y : (y : X) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) X)) V ∧
      ∀ y ∈ V, mvfderiv (𝓡 4) g y (Y y) = v := by
  let B := Fin (4 - Module.finrank ℝ N) → ℝ
  have hs : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, N) g x) := isRegularPoint_iff.mp hreg
  have hdimN : Module.finrank ℝ N ≤ 4 := by
    simpa using LinearMap.finrank_le_finrank_of_surjective hs
  have hdim : Module.finrank ℝ B + Module.finrank ℝ N = Module.finrank ℝ E4 := by
    simpa [B] using Nat.sub_add_cancel hdimN
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective
    (F := B) hs hdim
  obtain ⟨a, ha, -, -, -, haD⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq
    (I := 𝓡 4) x 0 A (hU.mem_nhds hx)
  let coord : X → B × N := fun y => (a y, g y)
  have hcoord : ContMDiffOn (𝓡 4) 𝓘(ℝ, B × N) ∞ coord U :=
    ha.contMDiffOn.prodMk_space hg
  have hcoordD (y : X) (hy : y ∈ U) (w : TangentSpace (𝓡 4) y) :
      mvfderiv (𝓡 4) coord y w = (mvfderiv (𝓡 4) a y w, mvfderiv (𝓡 4) g y w) :=
    ((ha y).mdifferentiableAt (by simp)).mvfderiv_prodMk_apply
      ((hg.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) w
  have hD : mfderiv (𝓡 4) 𝓘(ℝ, B × N) coord x =
      A.prod (mfderiv (𝓡 4) 𝓘(ℝ, N) g x) :=
    ContinuousLinearMap.ext fun w => (hcoordD x hx w).trans (by rw [haD]; rfl)
  obtain ⟨L, hL⟩ := hD.symm ▸ hA
  let : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_mfderiv_eq hcoord hU hx
    BoundarylessManifold.isInteriorPoint (by simp) hL
  let w : B × N := (0, v)
  obtain ⟨b, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, B × N)) (Φ x)).mem_iff.1
    (Φ.open_target.mem_nhds (Φ.map_source hxΦ))
  let Z := fun z => b z • w
  have hZ : ContDiff ℝ ∞ Z := b.contMDiff.contDiff.smul contDiff_const
  obtain ⟨Y, hY, -, hpush⟩ := Φ.exists_contMDiff_mfderiv_apply_eq (m := ∞) (by simp) hZ
    b.hasCompactSupport.smul_right ((tsupport_smul_subset_left _ _).trans hb.2)
  let V := (Φ.source ∩ U) ∩ {y | b (Φ y) = 1}
  have hV : V ∈ 𝓝 x := Filter.inter_mem
    (Filter.inter_mem (Φ.open_source.mem_nhds hxΦ) (hU.mem_nhds hx))
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).continuousAt.eventually
      b.eventuallyEq_one)
  refine ⟨V, hV, Y, hY.contMDiffOn, fun y hy => ?_⟩
  have he : mfderiv (𝓡 4) 𝓘(ℝ, B × N) coord y =
      mfderiv (𝓡 4) 𝓘(ℝ, B × N) Φ y :=
    (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hy.1.1) hΦ).mfderiv_eq
  have hvec := (hcoordD y hy.1.2 (Y y)).symm.trans
    ((congrArg (fun D : E4 →L[ℝ] B × N => D (Y y)) he).trans
      ((hpush y hy.1.1).trans (by change b (Φ y) • w = w; rw [hy.2, one_smul])))
  exact congrArg Prod.snd hvec

/-- F l.709–713: lift a prescribed direction in the normal space of a common
cut, with exact preservation of the original framing near the cut sheet. -/
theorem exists_framedNormalField (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (normal : X → N)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal 0)
    (ht : ∀ x ∈ S.carrier, normal x = 0 → IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × N)
      (fun y => (S.f y, normal y)) x) (v : N) :
    ∃ Y : (x : X) → TangentSpace (𝓡 4) x,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) X)) ∧
      (∃ V, IsOpen V ∧ normal ⁻¹' {0} ⊆ V ∧ ∀ x ∈ V, mvfderiv (𝓡 4) normal x (Y x) = v) ∧
      ∃ W, IsOpen W ∧ S.carrier ∩ normal ⁻¹' {0} ⊆ W ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f W ∧ ∀ x ∈ W, mvfderiv (𝓡 4) S.f x (Y x) = 0 := by
  obtain ⟨U, hU, hSU, hlocal⟩ := hS.exists_open_germ
  let K := normal ⁻¹' {0}
  let g : X → E2 × N := fun x => (S.f x, normal x)
  let J := {x | IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × N) g x}
  have hK : IsClosed K := isClosed_singleton.preimage hn.continuous
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ S.f U :=
    fun x hx => (hlocal x hx).1.contMDiffWithinAt
  have hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2 × N) ∞ g U := hf.prodMk_space hn.contMDiffOn
  have hcover : S.carrier ∩ K ⊆ interior (U ∩ J) := fun x hx =>
    let hu := hU.mem_nhds (hSU hx.1)
    mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hu
      ((ht x hx.1 hx.2).eventually_isRegularPoint (hg.contMDiffAt hu) (by simp)))
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
  obtain ⟨A, hA, hKA, hAJ⟩ :=
    exists_compact_between (hS.isClosed.inter hK).isCompact isOpen_interior hcover
  obtain ⟨B, hB, hKB, hBr⟩ := exists_compact_between hK.isCompact
    (isOpen_setOf_isRegularPoint hn (by simp)) (fun _ hx => hreg.isRegularPoint hx)
  let t (x : X) : Set (TangentSpace (𝓡 4) x) := {w |
    (x ∈ B → mvfderiv (𝓡 4) normal x w = v) ∧ (x ∈ A → mvfderiv (𝓡 4) S.f x w = 0)}
  have hconv (x : X) : Convex ℝ (t x) := by
    intro w hw z hz a b ha hb hab
    change (x ∈ B → _) ∧ (x ∈ A → _)
    exact ⟨fun hx => by simp only [map_add, map_smul, hw.1 hx, hz.1 hx, ← add_smul, hab, one_smul],
      fun hx => by simp only [map_add, map_smul, hw.2 hx, hz.2 hx, smul_zero, add_zero]⟩
  have hloc (x : X) : ∃ D ∈ 𝓝 x, ∃ Y : (y : X) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) X)) D ∧
      ∀ y ∈ D, Y y ∈ t y := by
    by_cases hx : x ∈ A
    · obtain ⟨D, hD, Y, hY, hd⟩ :=
        exists_local_normalField hU (interior_subset (hAJ hx)).1 hg
          (interior_subset (hAJ hx)).2 (0, v)
      refine ⟨D ∩ U, Filter.inter_mem hD (hU.mem_nhds (interior_subset (hAJ hx)).1),
        Y, hY.mono inter_subset_left, fun y hy => ?_⟩
      have he := ((hlocal y hy.2).1.mdifferentiableAt (by simp)).mvfderiv_prodMk_apply
        ((hn y).mdifferentiableAt (by simp)) (v := Y y)
      exact ⟨fun _ => congrArg Prod.snd (he.symm.trans (hd y hy.1)),
        fun _ => congrArg Prod.fst (he.symm.trans (hd y hy.1))⟩
    · by_cases hb : x ∈ B
      · obtain ⟨D, hD, Y, hY, hd⟩ :=
          exists_local_normalField isOpen_univ (mem_univ x) hn.contMDiffOn (hBr hb) v
        exact ⟨D ∩ Aᶜ, Filter.inter_mem hD (hA.isClosed.isOpen_compl.mem_nhds hx), Y,
          hY.mono inter_subset_left, fun y hy => ⟨fun _ => hd y hy.1, fun ha => (hy.2 ha).elim⟩⟩
      · exact ⟨Aᶜ ∩ Bᶜ, Filter.inter_mem (hA.isClosed.isOpen_compl.mem_nhds hx)
          (hB.isClosed.isOpen_compl.mem_nhds hb), fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 4) : X → Type _)).contMDiffOn,
          fun _ hy => ⟨fun h => (hy.2 h).elim, fun h => (hy.1 h).elim⟩⟩
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4)
    (n := ⊤) (TangentSpace (𝓡 4)) t hconv hloc
  exact ⟨Y, Y.contMDiff,
    ⟨interior B, isOpen_interior, hKB, fun x hx => (hY x).1 (interior_subset hx)⟩,
    interior A, isOpen_interior, hKA, hf.mono (fun _ hx => (interior_subset
      (hAJ (interior_subset hx))).1), fun x hx => (hY x).2 (interior_subset hx)⟩

/-- Each short flow translates the actual normal map in one fixed direction. -/
private theorem exists_framedNormalShift (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (normal : X → N)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, N) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, N) normal 0)
    (ht : ∀ x ∈ S.carrier, normal x = 0 → IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × N)
      (fun y => (S.f y, normal y)) x)
    (v : N) {a : X → ℝ} (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a)
    (ha0 : ∀ x, normal x = 0 → a x = 0) :
    ∃ σ : X → X, ContMDiff (𝓡 4) (𝓡 4) ∞ σ ∧
      (∀ x, normal x = 0 → σ x = x) ∧
      (∃ V, IsOpen V ∧ normal ⁻¹' {0} ⊆ V ∧
        ∀ x ∈ V, normal (σ x) = normal x + a x • v) ∧
      ∃ W, IsOpen W ∧ S.carrier ∩ normal ⁻¹' {0} ⊆ W ∧ EqOn (S.f ∘ σ) S.f W := by
  obtain ⟨Y, hY, ⟨V₀, hV₀, hKV₀, hYn⟩, W₀, hW₀, hKW₀, hf, hYf⟩ :=
    exists_framedNormalField S hS normal hn hreg ht v
  have hY₁ := hY.of_le (m := 1) (by simp)
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hY₁
    isCompact_univ (fun x hx => (hx (mem_univ x)).elim)
  let φ := globalFlow Y hY₁ hcomplete
  let σ := fun x => φ (a x) x
  have hσ : ContMDiff (𝓡 4) (𝓡 4) ∞ σ :=
    (contMDiff_globalFlow_uncurry hcomplete (by simp) hY).comp (ha.prodMk contMDiff_id)
  let K := normal ⁻¹' {0}
  have hK : IsClosed K := isClosed_singleton.preimage hn.continuous
  obtain ⟨δ, hδ, V, hV, hKV, hpaths⟩ := exists_flowWindow φ hK.isCompact hV₀ hKV₀
  obtain ⟨η, hη, W, hW, hKW, hframedPaths⟩ :=
    exists_flowWindow φ (hS.isClosed.inter hK).isCompact hW₀ hKW₀
  refine ⟨σ, hσ, fun x hx => by simp only [σ, ha0 x hx, Flow.map_zero_apply],
    ⟨V ∩ a ⁻¹' ball 0 δ, hV.inter (isOpen_ball.preimage ha.continuous),
      fun x hx => ⟨hKV hx, (ha0 x hx).symm ▸ mem_ball_self hδ⟩, ?_⟩,
    W ∩ a ⁻¹' ball 0 η, hW.inter (isOpen_ball.preimage ha.continuous),
    fun x hx => ⟨hKW hx, (ha0 x hx.2).symm ▸ mem_ball_self hη⟩, ?_⟩
  · intro x hx
    have hd t (ht' : t ∈ ball 0 δ) :
        HasDerivAt (fun u => normal (φ u x) - u • v) 0 t := by
      have hderiv := Manifold.hasDerivAt_comp_curve
        ((hn (φ t x)).mdifferentiableAt (by simp))
        (isMIntegralCurve_globalFlow hY₁ hcomplete x t)
      rw [hYn _ (hpaths t ht' x hx.1)] at hderiv
      change HasDerivAt (normal ∘ (fun u => φ u x)) v t at hderiv
      have he := hderiv.sub ((hasDerivAt_id' t).smul_const v)
      change HasDerivAt (fun u => normal (φ u x) - u • v) (v - 1 • v) t at he
      simpa only [one_smul, sub_self] using he
    have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 δ).isPreconnected
      (fun t ht' => (hd t ht').differentiableAt.differentiableWithinAt)
      (fun t ht' => (hd t ht').deriv) hx.2 (mem_ball_self hδ)
    exact sub_eq_iff_eq_add.mp (by simpa only [Flow.map_zero_apply, zero_smul, sub_zero] using he)
  · intro x hx
    have hd t (ht' : t ∈ ball 0 η) : HasDerivAt (fun u => S.f (φ u x)) 0 t :=
      let hy := hframedPaths t ht' x hx.1
      hYf _ hy ▸ Manifold.hasDerivAt_comp_curve
        ((hf.contMDiffAt (hW₀.mem_nhds hy)).mdifferentiableAt (by simp))
        (isMIntegralCurve_globalFlow hY₁ hcomplete x t)
    simpa only [Function.comp_apply, σ, Flow.map_zero_apply] using
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 η).isPreconnected
        (fun t ht' => (hd t ht').differentiableAt.differentiableWithinAt)
        (fun t ht' => (hd t ht').deriv) hx.2 (mem_ball_self hη)

/-- F l.709–713: retract onto the common regular level of all active cut
coordinates by translating them to zero one at a time. Near the intersection
with the sheet every step preserves the original defining function. -/
theorem exists_framedCornerRetraction {k : ℕ} (S : SurfaceData X) {hole : Set X}
    (hS : IsFramedSurface S hole) (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (ht : ∀ x ∈ S.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ)) (fun y => (S.f y, normal y)) x) :
    ∃ ρ : X → X, ContMDiff (𝓡 4) (𝓡 4) ∞ ρ ∧
      (∀ x, normal x = 0 → ρ x = x) ∧
      ∃ V, IsOpen V ∧ normal ⁻¹' {0} ⊆ V ∧ (∀ x ∈ V, normal (ρ x) = 0) ∧
      ∃ W, IsOpen W ∧ S.carrier ∩ normal ⁻¹' {0} ⊆ W ∧ W ⊆ V ∧
        EqOn (S.f ∘ ρ) S.f W := by
  classical
  let K := normal ⁻¹' {0}
  have hpartial (s : Finset (Fin k)) :
      ∃ ρ : X → X, ContMDiff (𝓡 4) (𝓡 4) ∞ ρ ∧
        (∀ x ∈ K, ρ x = x) ∧
        (∃ V, IsOpen V ∧ K ⊆ V ∧
          ∀ x ∈ V, ∀ j, normal (ρ x) j = if j ∈ s then 0 else normal x j) ∧
        ∃ W, IsOpen W ∧ S.carrier ∩ K ⊆ W ∧ EqOn (S.f ∘ ρ) S.f W := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨id, contMDiff_id, fun _ _ => rfl,
        ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ => rfl⟩,
        univ, isOpen_univ, subset_univ _, fun _ _ => rfl⟩
    | insert i s hi ih =>
      obtain ⟨ρ, hρ, hρfix, ⟨V, hV, hKV, hVn⟩, W, hW, hKW, hWf⟩ := ih
      let a : X → ℝ := fun x => -normal x i
      have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a := ((contMDiff_pi_module_iff.mp hn) i).neg
      obtain ⟨σ, hσ, hσfix, ⟨V', hV', hKV', hV'n⟩, W', hW', hKW', hW'f⟩ :=
        exists_framedNormalShift S hS normal hn hreg ht (Pi.single i 1) ha
          (fun x hx => by simp only [a, hx, Pi.zero_apply, neg_zero])
      refine ⟨σ ∘ ρ, hσ.comp hρ, fun x hx => by
          simp only [Function.comp_apply, hρfix x hx, hσfix x hx],
        ⟨V ∩ ρ ⁻¹' V', hV.inter (hV'.preimage hρ.continuous),
          fun x hx => ⟨hKV hx, show ρ x ∈ V' from by
            rw [hρfix x hx]
            exact hKV' hx⟩, ?_⟩,
        W ∩ ρ ⁻¹' W', hW.inter (hW'.preimage hρ.continuous),
        fun x hx => ⟨hKW hx, show ρ x ∈ W' from by
          rw [hρfix x hx.2]
          exact hKW' hx⟩,
        fun x hx => (hW'f hx.2).trans (hWf hx.1)⟩
      intro x hx j
      have he := congrFun (hV'n (ρ x) hx.2) j
      by_cases hj : j = i
      · subst j
        simpa only [a, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          add_neg_cancel, Finset.mem_insert, true_or, ite_true, Function.comp_apply] using he
      · simpa only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero,
          hVn x hx.1 j, Finset.mem_insert, hj, false_or, Function.comp_apply] using he
  obtain ⟨ρ, hρ, hρfix, ⟨V, hV, hKV, hVn⟩, W, hW, hKW, hWf⟩ := hpartial Finset.univ
  exact ⟨ρ, hρ, hρfix, V, hV, hKV,
    fun x hx => funext fun j => by
      simpa only [Finset.mem_univ, ite_true, Pi.zero_apply] using hVn x hx j,
    W ∩ V, hW.inter hV, fun _ hx => ⟨hKW hx, hKV hx.2⟩, inter_subset_right,
    hWf.mono inter_subset_left⟩

/-- F l.709–713: one product neighborhood of the whole common level, with
uniform positive width in every active direction. Restricting its normal
factor by any collection of coordinate faces or sectors uses the same chart.
The collar may be taken in a prescribed open set, for example off all input
balls, and reads the original defining map at the base near the cut sheet. -/
theorem exists_framedCornerCollar {k : ℕ} (S : SurfaceData X) {hole A : Set X}
    (hS : IsFramedSurface S hole) (normal : X → Fin k → ℝ)
    (hn : ContMDiff (𝓡 4) 𝓘(ℝ, Fin k → ℝ) ∞ normal)
    (hreg : IsRegularValue (𝓡 4) 𝓘(ℝ, Fin k → ℝ) normal 0)
    (hcut : (normal ⁻¹' {0}).Nonempty) (hk : k ≤ 4)
    (ht : ∀ x ∈ S.carrier, normal x = 0 →
      IsRegularPoint (𝓡 4) 𝓘(ℝ, E2 × (Fin k → ℝ)) (fun y => (S.f y, normal y)) x)
    (hA : IsOpen A) (hKA : normal ⁻¹' {0} ⊆ A) :
    let B := {x : X // normal x = 0}
    letI := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hreg
      (show Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k by simp)
    ∃ U : TopologicalSpace.Opens X, ∃ hU : normal ⁻¹' {0} ⊆ U,
      ∃ Φ : PartialDiffeomorph (𝓡 4)
          (𝓘(ℝ, Fin (4 - k) → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) U (B × (Fin k → ℝ)) ∞,
        (U : Set X) ⊆ A ∧
        (∀ x : B, (⟨x, hU x.property⟩ : U) ∈ Φ.source) ∧
        (∀ x : B, (Φ.symm (x, 0) : X) = x.val) ∧
        (∃ ε > 0, univ ×ˢ closedBall (0 : Fin k → ℝ) ε ⊆ Φ.target) ∧
        (∀ p ∈ Φ.target, normal (Φ.symm p : X) = p.2) ∧
        ∃ W : Set U, IsOpen W ∧
          (∀ y : U, (y : X) ∈ S.carrier → normal y = 0 → y ∈ W) ∧
          W ⊆ Φ.source ∧ EqOn (fun y : U => S.f (Φ y).1) (fun y : U => S.f y) W := by
  obtain ⟨ρ, hρ, hρfix, V, hV, hKV, hVnormal, W, hW, hKW, _, hWframe⟩ :=
    exists_framedCornerRetraction S hS normal hn hreg ht
  let B := {x : X // normal x = 0}
  let hdim : Module.finrank ℝ E4 - Module.finrank ℝ (Fin k → ℝ) = 4 - k := by simp
  let := regularLevelChartedSpace (fun x _ => (hn x).of_le (by simp)) hreg hdim
  let := isManifold_regularLevel (m := ∞) (by simp) (fun x _ => hn x) hreg hdim
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E4 X
  let : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  let : TopologicalSpace.PseudoMetrizableSpace B :=
    TopologicalSpace.PseudoMetrizableSpace.subtype {x : X | normal x = 0}
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hn.continuous).isCompact
  let : Nonempty B := ⟨⟨hcut.choose, hcut.choose_spec⟩⟩
  let U : TopologicalSpace.Opens X := ⟨V ∩ A, hV.inter hA⟩
  let : TopologicalSpace.PseudoMetrizableSpace U :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (V ∩ A)
  have hKU : normal ⁻¹' {0} ⊆ U := fun _ hx => ⟨hKV hx, hKA hx⟩
  let q : B → U := fun x => ⟨x, hKU x.property⟩
  let r : U → B := fun x => ⟨ρ x, hVnormal x x.property.1⟩
  have hB := isSmoothEmbedding_coe_regularLevel (m := ∞) (by simp) (fun x _ => hn x) hreg hdim
  have hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (4 - k) → ℝ) (𝓡 4) ∞ q :=
    hB.codRestrict U (fun x => hKU x.property)
  have hr : ContMDiff (𝓡 4) 𝓘(ℝ, Fin (4 - k) → ℝ) ∞ r :=
    hB.contMDiff_iff_comp.2 (hρ.comp contMDiff_subtypeVal)
  obtain ⟨Φ, hsource, htarget, hΦ, hnormal, hbase⟩ := exists_framedTube_of_retraction hq hr
    (fun x => Subtype.ext (hρfix x x.property)) (hn.comp contMDiff_subtypeVal)
    (fun x => x.property) (fun x => (hreg.isRegularPoint (x := (q x : X)) x.property).comp
      (isRegularPoint_subtype_val (I := 𝓡 4) (U := U) (q x)))
    (by simpa using Nat.sub_add_cancel hk)
  exact ⟨U, hKU, Φ, inter_subset_right, hsource, fun x => congrArg Subtype.val (hbase x),
    exists_uniformNormalDisc (isCompact_univ : IsCompact (univ : Set B)) Φ.open_target
      (fun x _ => htarget x),
    hnormal, Φ.source ∩ Subtype.val ⁻¹' W, Φ.open_source.inter (hW.preimage continuous_subtypeVal),
    fun y hy hz => ⟨hsource ⟨y, hz⟩, hKW ⟨hy, hz⟩⟩, inter_subset_left,
    fun y hy => (congrArg (fun p : B × (Fin k → ℝ) => S.f p.1) (hΦ y)).trans (hWframe hy.2)⟩

/-- F l.711–713: project onto a subcollection of the coordinate faces in the
common product collar. The base coordinate is kept by applying this only to
the normal factor. -/
def cornerFaceProjection {k : ℕ} (s : Finset (Fin k)) (z : Fin k → ℝ) : Fin k → ℝ :=
  fun i => if i ∈ s then 0 else z i

/-- F l.711–713: the common product neighborhood is stable under projection
onto every subcollection of faces, with a single width for all of them. -/
theorem cornerFaceProjection_mapsTo {k : ℕ} (s : Finset (Fin k)) {r : ℝ} (hr : 0 ≤ r) :
    MapsTo (cornerFaceProjection s) (closedBall 0 r) (closedBall 0 r) := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr] at hz ⊢
  intro i
  by_cases hi : i ∈ s
  · simpa only [cornerFaceProjection, hi, ite_true, norm_zero] using hr
  · simpa only [cornerFaceProjection, hi, ite_false] using hz i

/-- F l.711–713: reaching a deeper corner by imposing two subcollections of
faces gives the projection imposing their union. This holds in both orders. -/
theorem cornerFaceProjection_comp {k : ℕ} (s t : Finset (Fin k)) (z : Fin k → ℝ) :
    cornerFaceProjection s (cornerFaceProjection t z) = cornerFaceProjection (s ∪ t) z := by
  funext i
  by_cases hs : i ∈ s <;> simp [cornerFaceProjection, hs]

end ExoticS4.Movie
