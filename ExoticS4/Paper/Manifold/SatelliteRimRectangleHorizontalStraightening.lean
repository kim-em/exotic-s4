import ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding

/-!
# Horizontal straightening of an angle-depth rectangle

The old output angle and the original signed input depth give coordinates on
any smaller rectangle contained between the images of the original vertical
sides. Both angular partials and both Jacobians transform by division by the
old positive angular partial (X, lines 652–656 and 864–883).
-/

open TauCeti Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Plane := ℝ × ℝ
private abbrev Flat := 𝓘(ℝ, Plane)

open private angleDepth angleDepth_jacobian horizontal_strictMono local_of_jacobian from
  ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding

/-- The angular partial derivative in lifted angle and signed-depth
coordinates (X, lines 652–656 and 864–883). -/
def angularPartial (T : Plane → Plane) (p : Plane) : ℝ :=
  ((fderiv ℝ T p) (1, 0)).1

/-- Given a smooth planar map near a rectangle with positive angular partial
and strict angular bounds on its vertical sides, choose a smooth horizontal
inverse near the entire closed output rectangle. The original signed depth
is retained exactly.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_horizontalInverse_on_rectangle {O : Plane → Plane} {S : Set Plane}
    (hS : IsOpen S) (hO : ContDiffOn ℝ ∞ O S) {a b c d A B : ℝ} (hab : a < b)
    (hcd : c ≤ d) (hR : Icc a b ×ˢ Icc c d ⊆ S)
    (hX : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < angularPartial O p)
    (hleft : ∀ t ∈ Icc c d, (O (a, t)).1 < A)
    (hright : ∀ t ∈ Icc c d, B < (O (b, t)).1) :
    ∃ (V : Set Plane) (P : Plane → Plane), IsOpen V ∧ Icc A B ×ˢ Icc c d ⊆ V ∧
      MapsTo P V S ∧ MapsTo P (Icc A B ×ˢ Icc c d) (Ioo a b ×ˢ Icc c d) ∧
      (∀ q ∈ V, ((O (P q)).1, (P q).2) = q) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d, (O p).1 ∈ Icc A B → P ((O p).1, p.2) = p) ∧
      (∀ q ∈ V, IsLocalDiffeomorphAt Flat Flat ∞ P q) := by
  let G := {p ∈ S | 0 < angularPartial O p}
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
    have hpS : ∀ᶠ z in 𝓝 p, z ∈ S := hS.mem_nhds hp.1
    have hc := (((hO.continuousOn_fderiv_of_isOpen hS (by simp)).continuousAt hpS).clm_apply
      (continuousAt_const (y := ((1, 0) : Plane)))).fst
    exact hpS.and (hc.preimage_mem_nhds (Ioi_mem_nhds hp.2))
  have hRG : Icc a b ×ˢ Icc c d ⊆ G := fun p hp ↦ ⟨hR hp, hX p hp⟩
  obtain ⟨_, D, _, hD, hAD, hcdD, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hG hRG
  have hgood : Icc a b ×ˢ D ⊆ G := fun _ h ↦ hprod ⟨hAD h.1, h.2⟩
  let U : Opens Plane := ⟨Ioo a b ×ˢ D, isOpen_Ioo.prod hD⟩
  have hUG : (U : Set Plane) ⊆ G := fun _ h ↦ hgood ⟨Ioo_subset_Icc_self h.1, h.2⟩
  let H := angleDepth O
  have hlocal (p : Plane) (hp : p ∈ U) : IsLocalDiffeomorphAt Flat Flat ∞ H p :=
    local_of_jacobian hS (hO.fst.prodMk contDiff_snd.contDiffOn) (hUG hp).1
      ((angleDepth_jacobian ((hO.contDiffAt (hS.mem_nhds (hUG hp).1)).differentiableAt
        (by simp))).symm ▸ (hUG hp).2)
  have hstrict (t : ℝ) (ht : t ∈ D) : StrictMonoOn (fun x ↦ (O (x, t)).1) (Icc a b) :=
    horizontal_strictMono hS hO (fun x hx ↦ (hgood (show (x, t) ∈ Icc a b ×ˢ D from ⟨hx, ht⟩)).1)
      (fun x hx ↦ (hgood (show (x, t) ∈ Icc a b ×ˢ D from ⟨hx, ht⟩)).2)
  let f (p : U) : Plane := H p.val
  have hf : IsLocalDiffeomorph Flat Flat ∞ f := fun p ↦
    (isLocalDiffeomorph_subtype_val («I» := Flat) (n := ∞) p).comp (hg := hlocal p.val p.property)
  have hfi : Function.Injective f := by
    rintro ⟨⟨x, t⟩, hx, ht⟩ ⟨⟨y, u⟩, hy, hu⟩ he
    have he' : H (x, t) = H (y, u) := he
    have htu : t = u := congrArg Prod.snd he'
    subst u
    have he₁ := congrArg Prod.fst he'
    change (O (x, t)).1 = (O (y, t)).1 at he₁
    exact Subtype.ext (Prod.ext ((hstrict t ht).injOn (Ioo_subset_Icc_self hx)
      (Ioo_subset_Icc_self hy) he₁) rfl)
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hf.contMDiff.continuous hfi hf.isOpenMap
  let p₀ : U := ⟨((a + b) / 2, c), ⟨by constructor <;> linarith, hcdD (left_mem_Icc.mpr hcd)⟩⟩
  have : Nonempty U := ⟨p₀⟩
  let E := he.toOpenPartialHomeomorph f
  let V := E.target
  let P (q : Plane) : Plane := (E.symm q).val
  have hV : V = range f := IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  have hid {q : Plane} (hq : q ∈ V) : H (P q) = q := E.right_inv hq
  have hcover : Icc A B ×ˢ Icc c d ⊆ V := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hd := hcdD ht
    have hc : ContinuousOn (fun x ↦ (O (x, t)).1) (Icc a b) :=
      hO.continuousOn.fst.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ (hgood (show (x, t) ∈ Icc a b ×ˢ D from ⟨hx, hd⟩)).1)
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le hc
      (show y ∈ Icc (O (a, t)).1 (O (b, t)).1 from
        ⟨(hleft t ht).le.trans hy.1, hy.2.trans (hright t ht).le⟩)
    have hxa : a < x := by
      by_contra! h
      rw [le_antisymm h hx.1] at hxy
      exact ((hleft t ht).trans_le hy.1).ne hxy
    have hxb : x < b := by
      by_contra! h
      rw [le_antisymm hx.2 h] at hxy
      exact (hy.2.trans_lt (hright t ht)).ne hxy.symm
    rw [hV]
    exact ⟨⟨(x, t), ⟨hxa, hxb⟩, hd⟩, Prod.ext hxy rfl⟩
  refine ⟨V, P, E.open_target, hcover, fun q _ ↦ (hUG (E.symm q).property).1, ?_,
    fun q hq ↦ hid hq, ?_, ?_⟩
  · intro q hq
    have hd := congrArg Prod.snd (hid (hcover hq))
    change (P q).2 = q.2 at hd
    exact ⟨(E.symm q).property.1, hd.symm ▸ hq.2⟩
  · intro p hp hy
    have hxa : a < p.1 := by
      by_contra! h
      have h₀ : p.1 = a := le_antisymm h hp.1.1
      have he : (O p).1 = (O (a, p.2)).1 := congrArg (fun z ↦ (O z).1) (Prod.ext h₀ rfl)
      exact ((hleft p.2 hp.2).trans_le hy.1).ne he.symm
    have hxb : p.1 < b := by
      by_contra! h
      have h₀ : p.1 = b := le_antisymm hp.1.2 h
      have he : (O p).1 = (O (b, p.2)).1 := congrArg (fun z ↦ (O z).1) (Prod.ext h₀ rfl)
      exact (hy.2.trans_lt (hright p.2 hp.2)).ne he
    have hpU : p ∈ U := ⟨⟨hxa, hxb⟩, hcdD hp.2⟩
    exact congrArg Subtype.val (IsOpenEmbedding.toOpenPartialHomeomorph_left_inv f he
      (x := (⟨p, hpU⟩ : U)))
  · intro q hq
    have hcont : ContinuousAt P q := continuous_subtypeVal.continuousAt.comp
      (E.continuousOn_invFun.continuousAt (E.open_target.mem_nhds hq))
    have hn : ∀ᶠ z in 𝓝 q, z ∈ V := E.open_target.mem_nhds hq
    have heq : H ∘ P =ᶠ[𝓝 q] id := hn.mono fun _ hz ↦ hid hz
    exact IsLocalDiffeomorphAt.of_comp_left
      (((Diffeomorph.refl Flat Plane ∞).isLocalDiffeomorph q).congr_of_eventuallyEq heq)
      (hlocal (P q) (E.symm q).property) hcont

/-- Given differentiable planar maps, a local horizontal inverse and a positive
angular partial, angular partials and Jacobians transform by the displayed
division formulas. Signed input depth is unchanged.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem horizontalInverse_derivatives {O T P : Plane → Plane} {q : Plane}
    (hP : DifferentiableAt ℝ P q) (hO : DifferentiableAt ℝ O (P q))
    (hT : DifferentiableAt ℝ T (P q))
    (hInv : (fun z ↦ ((O (P z)).1, (P z).2)) =ᶠ[𝓝 q] id)
    (hX : 0 < angularPartial O (P q)) :
    angularPartial (T ∘ P) q = angularPartial T (P q) / angularPartial O (P q) ∧
      jacobian (fderiv ℝ (T ∘ P) q) = jacobian (fderiv ℝ T (P q)) / angularPartial O (P q) := by
  let X : Plane := (1, 0)
  let Y : Plane := (0, 1)
  let L := fderiv ℝ P q
  let N := fderiv ℝ T (P q)
  let M := fderiv ℝ O (P q)
  let K := angularPartial O (P q)
  have hdepth : (fun z ↦ (P z).2) =ᶠ[𝓝 q] Prod.snd :=
    hInv.mono fun _ hz ↦ by
      have he := congrArg Prod.snd hz
      exact he
  have hangle : (fun z ↦ (O (P z)).1) =ᶠ[𝓝 q] Prod.fst :=
    hInv.mono fun _ hz ↦ by
      have he := congrArg Prod.fst hz
      exact he
  have hDepthDeriv := hP.hasFDerivAt.snd.unique (hasFDerivAt_snd.congr_of_eventuallyEq hdepth)
  have hAngleDeriv := ((hO.hasFDerivAt.comp q hP.hasFDerivAt).fst).unique
    (hasFDerivAt_fst.congr_of_eventuallyEq hangle)
  have h1 : (L X).2 = 0 := DFunLike.congr_fun hDepthDeriv X
  have h2 : (L Y).2 = 1 := DFunLike.congr_fun hDepthDeriv Y
  have h3 : (M (L X)).1 = 1 := DFunLike.congr_fun hAngleDeriv X
  have hLX : L X = (L X).1 • X := by ext <;> simp [X, h1]
  have hLY : L Y = (L Y).1 • X + Y := by ext <;> simp [X, Y, h2]
  have hl : (L X).1 * K = 1 := by
    rw [hLX, map_smul] at h3
    exact h3
  have hcoeff : (L X).1 = 1 / K := (eq_div_iff hX.ne').mpr hl
  have htx : N (L X) = (L X).1 • N X := by
    conv_lhs => rw [hLX, map_smul]
  have hty : N (L Y) = (L Y).1 • N X + N Y := by
    conv_lhs => rw [hLY, map_add, map_smul]
  have hcomp : fderiv ℝ (T ∘ P) q = N.comp L :=
    (hT.hasFDerivAt.comp q hP.hasFDerivAt).fderiv
  simp only [angularPartial, hcomp]
  change (N (L X)).1 = (N X).1 / K ∧
    (N (L X)).1 * (N (L Y)).2 - (N (L X)).2 * (N (L Y)).1 =
      ((N X).1 * (N Y).2 - (N X).2 * (N Y).1) / K
  rw [htx, hty, hcoeff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> ring

/-- Given two smooth angle-depth maps with positive angular partials and
Jacobians near a rectangle, strict angular bounds for the old map and
agreement of angular components on the two selected side fibers, both maps
embed the horizontally straightened closed rectangle and openly embed its
interior. The common horizontal inverse preserves signed input depth.
(X, §2.2, lines 652–656; §2.4, lines 864–883). -/
theorem exists_straightened_rectangle_embeddings {O N : Plane → Plane} {S : Set Plane}
    (hS : IsOpen S) (hO : ContDiffOn ℝ ∞ O S) (hN : ContDiffOn ℝ ∞ N S)
    {a b c d A B : ℝ} (hab : a < b) (hcd : c < d) (hAB : A < B)
    (hR : Icc a b ×ˢ Icc c d ⊆ S)
    (hleft : ∀ t ∈ Icc c d, (O (a, t)).1 < A)
    (hright : ∀ t ∈ Icc c d, B < (O (b, t)).1)
    (hX : ∀ p ∈ Icc a b ×ˢ Icc c d, 0 < angularPartial O p ∧ 0 < angularPartial N p)
    (hJ : ∀ p ∈ Icc a b ×ˢ Icc c d,
      0 < jacobian (fderiv ℝ O p) ∧ 0 < jacobian (fderiv ℝ N p))
    (hsides : ∀ p ∈ Icc a b ×ˢ Icc c d,
      (O p).1 = A ∨ (O p).1 = B → (N p).1 = (O p).1) :
    ∃ (V : Set Plane) (P : Plane → Plane), IsOpen V ∧ Icc A B ×ˢ Icc c d ⊆ V ∧
      MapsTo P (Icc A B ×ˢ Icc c d) (Ioo a b ×ˢ Icc c d) ∧
      (∀ q ∈ V, ((O (P q)).1, (P q).2) = q) ∧
      (∀ p ∈ Icc a b ×ˢ Icc c d, (O p).1 ∈ Icc A B → P ((O p).1, p.2) = p) ∧
      (∀ q ∈ V, IsLocalDiffeomorphAt Flat Flat ∞ P q) ∧
      ∀ T ∈ ({O, N} : Set (Plane → Plane)),
        ContDiffOn ℝ ∞ (T ∘ P) V ∧
        (∀ q ∈ Icc A B ×ˢ Icc c d,
          0 < angularPartial (T ∘ P) q ∧ 0 < jacobian (fderiv ℝ (T ∘ P) q)) ∧
        IsClosedEmbedding (fun q : (Icc A B ×ˢ Icc c d : Set Plane) ↦ T (P q.val)) ∧
        IsOpenEmbedding
          (fun q : (⟨Ioo A B ×ˢ Ioo c d, isOpen_Ioo.prod isOpen_Ioo⟩ : Opens Plane) ↦
            T (P q.val)) := by
  obtain ⟨V, P, hV, hQV, hPS, hPQ, hid, hinv, hPloc⟩ := exists_horizontalInverse_on_rectangle
    hS hO hab hcd.le hR (fun p hp ↦ (hX p hp).1) hleft hright
  refine ⟨V, P, hV, hQV, hPQ, hid, hinv, hPloc, ?_⟩
  intro T hT
  have hTP : ∀ p ∈ Icc a b ×ˢ Icc c d,
      0 < angularPartial T p ∧ 0 < jacobian (fderiv ℝ T p) := by
    intro p hp
    rcases hT with h | h
    · change T = O at h
      subst T
      exact ⟨(hX p hp).1, (hJ p hp).1⟩
    · have h' : T = N := h
      subst T
      exact ⟨(hX p hp).2, (hJ p hp).2⟩
  have hTs : ContDiffOn ℝ ∞ T S := by
    rcases hT with h | h
    · change T = O at h
      exact h.symm ▸ hO
    · have h' : T = N := h
      exact h'.symm ▸ hN
  have hsideT (q : Plane) (hq : q ∈ Icc A B ×ˢ Icc c d) (hs : q.1 = A ∨ q.1 = B) :
      (T (P q)).1 = q.1 := by
    have he := congrArg Prod.fst (hid q (hQV hq))
    change (O (P q)).1 = q.1 at he
    rcases hT with h | h
    · change T = O at h
      exact h.symm ▸ he
    · have h' : T = N := h
      have hp := hPQ hq
      have h := hsides (P q) ⟨Ioo_subset_Icc_self hp.1, hp.2⟩ (he.symm ▸ hs)
      exact h'.symm ▸ h.trans he
  have hPs : ContDiffOn ℝ ∞ P V := fun q hq ↦
    (hPloc q hq).contMDiffAt.contDiffAt.contDiffWithinAt
  have hcomp := hTs.comp hPs hPS
  have hpos (q : Plane) (hq : q ∈ Icc A B ×ˢ Icc c d) :
      0 < angularPartial (T ∘ P) q ∧ 0 < jacobian (fderiv ℝ (T ∘ P) q) := by
    have hp₀ := hPQ hq
    have hp : P q ∈ Icc a b ×ˢ Icc c d := ⟨Ioo_subset_Icc_self hp₀.1, hp₀.2⟩
    have hx := (hX (P q) hp).1
    have hn : ∀ᶠ z in 𝓝 q, z ∈ V := hV.mem_nhds (hQV hq)
    have hd := horizontalInverse_derivatives
      ((hPloc q (hQV hq)).contMDiffAt.contDiffAt.differentiableAt (by simp))
      ((hO.contDiffAt (hS.mem_nhds (hR hp))).differentiableAt (by simp))
      ((hTs.contDiffAt (hS.mem_nhds (hR hp))).differentiableAt (by simp))
      (hn.mono fun z hz ↦ hid z hz) hx
    exact ⟨hd.1.symm ▸ div_pos (hTP _ hp).1 hx, hd.2.symm ▸ div_pos (hTP _ hp).2 hx⟩
  have hleft' (t : ℝ) (ht : t ∈ Icc c d) : (T (P (A, t))).1 = A :=
    hsideT (A, t) ⟨left_mem_Icc.mpr hAB.le, ht⟩ (Or.inl rfl)
  have hright' (t : ℝ) (ht : t ∈ Icc c d) : (T (P (B, t))).1 = B :=
    hsideT (B, t) ⟨right_mem_Icc.mpr hAB.le, ht⟩ (Or.inr rfl)
  have hE := rectangle_embedding_of_pos_jacobian hV hcomp hAB hcd hQV hleft' hright'
    (fun q hq ↦ (hpos q hq).1) (fun q hq ↦ (hpos q hq).2)
  exact ⟨hcomp, hpos, hE.2.1, hE.2.2⟩

end ExoticS4.KnotBar.SignedDepth
