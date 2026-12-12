import ExoticS4.Paper.PageEstimate.ResidueEdgeTop
import ExoticS4.Lib.Homological.UpperBound

/-!
# The edge at length one, on cohomology

`barPageTwoClass_one_eq_zero` and `residueTorOneAt_of_le` remove the higher differentials
into the first Tor group by a condition on chains: the layers of length at least three have
no chains in the relevant bidegree. The Hom modules (11.3) of paper X are only controlled on
cohomology. This file replaces the chain conditions by the corresponding conditions on
cohomology (`blueprint/spikes/X-page-trace-support.md`, Section 5 and target 5).

* `barPageTwoClass_one_eq_zero_of_Hdeg`: if `M ⊗^L L` has no cohomology in bidegree
  `(h, q)` and no layer of length at least three has cohomology in bidegree `(h - 1, q)`,
  the second page at length one vanishes in bidegree `(h, q)`. A primitive of the total
  cocycle is shortened one layer at a time: its top component is a cocycle of the layer, so
  a boundary.
* `GComplex.CohCorner A n q₀`: `H^{h,q}(A) = 0` for `h > n` and `q ≤ q₀`. With Hom
  complexes whose cohomology is in `h ≤ 0`, `q ≥ 0` (X 5857–5864), the layer of length `s` of
  the bar construction has the corner `(n - s, q₀)` when the left module has the corner
  `(n, q₀)` (`barLayer_cohCorner`).
* `residueTorOneAt_of_cohCorner`: **the edge theorem on cohomology.** If the cohomology of
  the Hom complexes is in `h ≤ 0`, `q ≥ 0`, and `H^{h,q}(L) = 0` for `h > n`, `q ≤ q₀`, then
  the residue-field test in bidegree `(n - 1, q₀)` implies that the first Tor group vanishes
  in bidegree `(n - 1, q₀)`. For `q₀ = -n` this is the statement "`Tor₁^A(κ, H^{n,-n} L)`
  survives when `H^{h,q}(L) = 0` for `h > n`, `q ≤ -n`" of the note
  (`residueTorOneAt_of_cohCorner_cohGE`).
* `residueTorOneAt_of_cohGE_one`: if the cohomology of the Hom complexes is in `δ ≥ 0` and
  the left module has no cohomology in `δ ≤ 0`, the first Tor group vanishes in every
  bidegree of `δ = -1`, because the layer of length one has no cohomology there.
* `residueTorOneAt_of_slot_class`: if the left module has no cohomology in `δ < 0` and some
  endomorphism of its cohomology (the slot class `t` of the node) is injective on `H⁰_δ`
  (after the ordinary localization at a pin with `t(pin) ≠ 0`) and zero on `H⁰_δ`, then
  `H⁰_δ = 0` and the first Tor group vanishes on the line `δ = -1`. The annihilation theorem
  `PageTrace.TraceClasses.act_sq_eq_zero` supplies "zero on `H⁰_δ`" only on the summand of
  bar length zero of the first page of the trace (`PageTrace.FirstPage.cocycles_zero_eq_sup`).
  The cocycles of positive bar length are not covered, so for the cells of Lemma X:11.2 the
  hypothesis `hzero` is open.

No good truncation of the left module is needed: the bounds on the layers are derived on
cohomology by the Künneth retraction over a field (`GComplex.tensor_hdeg_eq_bot`).
-/

namespace ExoticS4.DGCat

section Edge

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- A homogeneous primitive of a chain of length at most `n` can be chosen of length at most
`n`, when the longer layers have no cohomology in its bidegree. -/
theorem exists_primitive_barLength {n : ℕ} {h q : ℤ}
    (hlayers : ∀ s, n < s → (barLayer M L s).Hdeg h q = ⊥)
    {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    ∀ (N : ℕ) (y : (barTensor M L).V), y ∈ barLength M L N → y ∈ (barTensor M L).deg h q →
      (barTensor M L).d y = x → ∃ y' ∈ barLength M L n, (barTensor M L).d y' = x := by
  intro N
  induction N with
  | zero => exact fun y hy _ hd => ⟨y, barLength_mono M L (Nat.zero_le n) hy, hd⟩
  | succ N ih =>
    intro y hy hydeg hd
    by_cases hn : N + 1 ≤ n
    · exact ⟨y, barLength_mono M L hn hy, hd⟩
    · have hlt : n < N + 1 := by omega
      -- the top component of `y` is a cocycle of the layer
      have htopd : (barLayer M L (N + 1)).d (barLayerProj M L (N + 1) y) = 0 := by
        rw [← barLayerProj_d M L (N + 1) hy, hd]
        exact barLayerProj_below M L (N + 1) (barLength_le_below M L hlt hx)
      have htopdeg := barLayerProj_mem M L (N + 1) hydeg
      have hcls := GComplex.cls_mem_Hdeg _ htopd htopdeg
      rw [hlayers (N + 1) hlt, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hcls
      obtain ⟨w₀, hw₀⟩ := hcls
      obtain ⟨w, hwdeg, hw⟩ := (barLayer M L (N + 1)).exists_primitive_of_mem_deg htopdeg w₀ hw₀
      let y' : (barTensor M L).V := y - (barTensor M L).d (barLayerIncl M L (N + 1) w)
      have hy'len : y' ∈ barLength M L (N + 1) :=
        Submodule.sub_mem _ hy (barLayer_d_mem_length M L (N + 1) w)
      have hy'top : barLayerProj M L (N + 1) y' = 0 := by
        change barLayerProj M L (N + 1) (y - (barTensor M L).d (barLayerIncl M L (N + 1) w)) = 0
        rw [map_sub, barLayerProj_d_self, hw, sub_self]
      have hy'low := barLength_lower_of_top_zero M L (N + 1) hy'len hy'top
      rw [barLengthBelow_succ] at hy'low
      have hy'deg : y' ∈ (barTensor M L).deg h q := by
        refine Submodule.sub_mem _ hydeg ?_
        have := (barTensor M L).d_deg (h - 1) q _ (barLayerIncl_mem M L (N + 1) hwdeg)
        rwa [sub_add_cancel] at this
      have hy'd : (barTensor M L).d y' = x := by
        change (barTensor M L).d (y - (barTensor M L).d (barLayerIncl M L (N + 1) w)) = x
        rw [map_sub, GComplex.d_d, sub_zero, hd]
      exact ih y' hy'low hy'deg hy'd

/-- **The edge of the bar-length filtration at length one, on cohomology.** If the total
complex has no cohomology in bidegree `(h, q)`, and the layers of length at least three have
no cohomology in bidegree `(h - 1, q)`, then every first-page cycle of length one and
bidegree `(h, q)` is a first-page boundary. -/
theorem barPageTwoClass_one_eq_zero_of_Hdeg {h q : ℤ}
    (hlayers : ∀ s, 2 < s → (barLayer M L s).Hdeg (h - 1) q = ⊥)
    (hH : (barTensor M L).Hdeg h q = ⊥)
    (ξ : barPageOneCycles M L 1) (hξ : ξ.val ∈ (barLayer M L 1).Hdeg h q) :
    barPageTwoClass M L 1 ξ = 0 := by
  obtain ⟨x₁, hx₁, hdeg, hcls⟩ := (barLayer M L 1).exists_cls_of_mem_Hdeg hξ
  have hc : barPageOneD M L 0 ξ.val = 0 := LinearMap.mem_ker.mp ξ.property
  rw [← hcls, barPageOneD_cls, GComplex.cls_eq_zero_iff_exists] at hc
  obtain ⟨u, hu⟩ := hc
  obtain ⟨u₀, hu₀deg, hu₀⟩ := (barLayer M L 0).exists_primitive_of_mem_deg
    (barOuter_deg M L 0 h q x₁ hdeg) u hu
  rw [add_sub_cancel_right] at hu₀deg
  let x : (barTensor M L).V := barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀
  have hz : (barTensor M L).d x = 0 := by
    change (barTensor M L).d (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = 0
    rw [map_sub, barTensor_d_layerIncl_succ, barTensor_d_layerIncl_zero, hx₁, hu₀, map_zero,
      zero_add, sub_self]
  have hxdeg : x ∈ (barTensor M L).deg h q :=
    Submodule.sub_mem _ (barLayerIncl_mem M L 1 hdeg) (barLayerIncl_mem M L 0 hu₀deg)
  have hxlen : x ∈ barLength M L 2 :=
    Submodule.sub_mem _ (barLayerIncl_mem_length M L (by norm_num) x₁)
      (barLayerIncl_mem_length M L (by norm_num) u₀)
  have hzero := GComplex.cls_mem_Hdeg _ hz hxdeg
  rw [hH, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hzero
  obtain ⟨y₀, hy₀⟩ := hzero
  obtain ⟨y₁, hy₁deg, hy₁⟩ := (barTensor M L).exists_primitive_of_mem_deg hxdeg y₀ hy₀
  obtain ⟨N, hN⟩ := barLength_exhaustive M L y₁
  obtain ⟨y, hylen, hy⟩ := exists_primitive_barLength M L hlayers hxlen N y₁ hN hy₁deg hy₁
  have hp1 : barLayerProj M L 1 x = x₁ := by
    change barLayerProj M L 1 (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = x₁
    rw [map_sub, barLayerProj_incl, barLayerProj_incl_ne M L (by decide), sub_zero]
  have hp2 : barLayerProj M L (1 + 1) x = 0 := by
    change barLayerProj M L 2 (barLayerIncl M L 1 x₁ - barLayerIncl M L 0 u₀) = 0
    rw [map_sub, barLayerProj_incl_ne M L (by decide), barLayerProj_incl_ne M L (by decide),
      sub_zero]
  have h1 := barLayerProj_d_succ M L 1 hylen
  rw [hy, hp1] at h1
  have h2 := barLayerProj_d M L (1 + 1) hylen
  rw [hy, hp2] at h2
  rw [barPageTwoClass_eq_zero_iff]
  refine ⟨(barLayer M L (1 + 1)).cls (barLayerProj M L (1 + 1) y) h2.symm, ?_⟩
  rw [barPageOneD_cls, ← hcls]
  exact (GComplex.cls_eq_of_sub_eq_d _ hx₁ _ (barLayerProj M L 1 y) (by rw [h1]; abel)).symm

end Edge

end ExoticS4.DGCat

namespace ExoticS4.GComplex

variable {k : Type} [Field k]

/-- No cohomology in the corner `h > n`, `q ≤ q₀`. -/
def CohCorner (A : GComplex k) (n q₀ : ℤ) : Prop :=
  ∀ h q, n < h → q ≤ q₀ → A.Hdeg h q = ⊥

/-- Cohomology in `h ≤ a` and `q ≥ 0`. -/
def CohQuadrant (A : GComplex k) (a : ℤ) : Prop :=
  ∀ h q, (a < h ∨ q < 0) → A.Hdeg h q = ⊥

/-- Tensoring with a complex whose cohomology is in `h ≤ a`, `q ≥ 0` moves a corner by
`a`. -/
theorem CohCorner.tensor {A B : GComplex k} {a n q₀ : ℤ}
    (hA : A.CohQuadrant a) (hB : B.CohCorner n q₀) : (A.tensor B).CohCorner (a + n) q₀ :=
  fun h q hh hq => tensor_hdeg_eq_bot fun i j =>
    if hij : a < i ∨ j < 0 then Or.inl (hA i j hij)
    else Or.inr (hB _ _ (by omega) (by omega))

theorem CohCorner.sum {ι : Type} (X : ι → GComplex k) {n q₀ : ℤ}
    (hX : ∀ i, (X i).CohCorner n q₀) : (GComplex.sum ι X).CohCorner n q₀ :=
  fun h q hh hq => sum_hdeg_eq_bot X fun i => hX i h q hh hq

theorem CohQuadrant.shift {A : GComplex k} {a : ℤ} (hA : A.CohQuadrant a) :
    A.shift.CohQuadrant (a - 1) :=
  fun h q hh => shift_hdeg_eq_bot (hA _ _ (by omega))

/-- A complex with no chains outside bidegree `(0, 0)` has no cohomology outside it. -/
theorem ofModule_hdeg_eq_bot (W : Type) [AddCommGroup W] [Module k W] {h q : ℤ}
    (hne : ¬(h = 0 ∧ q = 0)) : (ofModule (k := k) W).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := (ofModule (k := k) W).exists_cls_of_mem_Hdeg hξ
  have : x = 0 := eq_zero_of_mem_ofModule_deg W hne hdeg
  subst this
  exact (Submodule.mem_bot k).mpr
    (((ofModule (k := k) W).cls_eq_zero_iff_exists 0 hx).mpr ⟨0, map_zero _⟩)

/-- A complex with no chains outside bidegree `(0, 0)` has cohomology in `h ≤ 0`, `q ≥ 0`. -/
theorem ofModule_cohQuadrant (W : Type) [AddCommGroup W] [Module k W] :
    (ofModule (k := k) W).CohQuadrant 0 :=
  fun _ _ hh => ofModule_hdeg_eq_bot W (by omega)

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The iterated bar tensor of length `s` has the corner `(n - s, q₀)` when the left module
has the corner `(n, q₀)` and the Hom complexes have cohomology in `h ≤ 0`, `q ≥ 0`. -/
theorem barT_cohCorner (L : C.LeftModule) {n q₀ : ℤ}
    (hL : ∀ c, (L.obj c).CohCorner n q₀) (hC : ∀ c d, (C.Hom c d).CohQuadrant 0) :
    ∀ s c, (barT L s c).CohCorner (n - (s : ℤ)) q₀
  | 0, c => by simpa only [barT, Nat.cast_zero, sub_zero] using hL c
  | s + 1, c => by
    intro h q hh hq
    refine GComplex.CohCorner.sum _ (n := (0 - 1) + (n - (s : ℤ))) (fun c' => ?_) h q
      (by push_cast at hh; omega) hq
    exact GComplex.CohCorner.tensor (hC c' c).shift (barT_cohCorner L hL hC s c')

/-- **The layers of the bar construction on cohomology.** -/
theorem barLayer_cohCorner (R : C.RightModule) (L : C.LeftModule) {n q₀ : ℤ}
    (hR : ∀ c, (R.obj c).CohQuadrant 0) (hL : ∀ c, (L.obj c).CohCorner n q₀)
    (hC : ∀ c d, (C.Hom c d).CohQuadrant 0) (s : ℕ) :
    (barLayer R L s).CohCorner (n - (s : ℤ)) q₀ := by
  intro h q hh hq
  refine GComplex.CohCorner.sum _ (n := 0 + (n - (s : ℤ))) (fun c => ?_) h q (by omega) hq
  exact GComplex.CohCorner.tensor (hR c) (barT_cohCorner L hL hC s c)

variable {κ : Type} [Ring κ] [Algebra k κ]

theorem DGFunctor.residueModule_cohQuadrant (ε : DGFunctor C (ofAlgebra κ)) (c : C.Obj) :
    (ε.residueModule.obj c).CohQuadrant 0 :=
  GComplex.ofModule_cohQuadrant κ

/-- **The edge theorem on cohomology.** If the cohomology of the Hom complexes is in
`h ≤ 0`, `q ≥ 0`, the left module `L` has no cohomology in `h > n`, `q ≤ q₀`, and
`κ ⊗^L_C L` has no cohomology in bidegree `(n - 1, q₀)`, then the first Tor group vanishes
in bidegree `(n - 1, q₀)`. -/
theorem residueTorOneAt_of_cohCorner (hC : ∀ c d, (C.Hom c d).CohQuadrant 0)
    (L : C.LeftModule) {n q₀ : ℤ} (hL : ∀ c, (L.obj c).CohCorner n q₀)
    (ε : DGFunctor C (ofAlgebra κ))
    (hT : (barTensor ε.residueModule L).Hdeg (n - 1) q₀ = ⊥) :
    ResidueTorOneAt ε L (n - 1) q₀ :=
  fun ξ hξ => barPageTwoClass_one_eq_zero_of_Hdeg ε.residueModule L
    (fun s hs => barLayer_cohCorner ε.residueModule L ε.residueModule_cohQuadrant hL hC s
      (n - 1 - 1) q₀ (by omega) le_rfl) hT ξ hξ

/-- The same on the line `δ = 0` of `L`, with the whole residue-field test as hypothesis:
if `H^{h,q}(L) = 0` for `h > n` and `q ≤ -n`, then `Tor₁(κ, H^{n,-n} L)` vanishes. -/
theorem residueTorOneAt_of_cohCorner_cohGE (hC : ∀ c d, (C.Hom c d).CohQuadrant 0)
    (L : C.LeftModule) {n : ℤ} (hL : ∀ c, (L.obj c).CohCorner n (-n))
    (ε : DGFunctor C (ofAlgebra κ)) (hT : (barTensor ε.residueModule L).CohGE 0) :
    ResidueTorOneAt ε L (n - 1) (-n) :=
  residueTorOneAt_of_cohCorner hC L hL ε
    (eq_bot_iff.mpr ((GComplex.Hdeg_le_Hδ _ (by ring)).trans_eq (hT (-1) (by norm_num))))

/-! ### A left module without cohomology in `δ ≤ 0` -/

theorem _root_.ExoticS4.GComplex.CohGE.hdeg_eq_bot {A : GComplex k} {n : ℤ} (hA : A.CohGE n)
    {h q : ℤ} (hlt : h + q < n) : A.Hdeg h q = ⊥ :=
  eq_bot_iff.mpr ((GComplex.Hdeg_le_Hδ _ rfl).trans_eq (hA (h + q) hlt))

/-- The layer of length one has no cohomology in `δ = -1` when the Hom complexes have
cohomology in `δ ≥ 0` and the left module has none in `δ ≤ 0`. -/
theorem barLayer_one_hdeg_eq_bot (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule)
    (hC : ∀ c d, (C.Hom c d).CohGE 0) (hL : L.CohGE 1) {h q : ℤ} (hq : h + q = -1) :
    (barLayer ε.residueModule L 1).Hdeg h q = ⊥ := by
  refine GComplex.sum_hdeg_eq_bot _ fun c => GComplex.tensor_hdeg_eq_bot fun i j => ?_
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hij
    right
    rw [sub_zero, sub_zero]
    refine GComplex.sum_hdeg_eq_bot _ fun c' => GComplex.tensor_hdeg_eq_bot fun i j => ?_
    by_cases hd : i + 1 + j < 0
    · exact Or.inl (GComplex.shift_hdeg_eq_bot ((hC c' c).hdeg_eq_bot hd))
    · exact Or.inr ((hL c').hdeg_eq_bot (by omega))
  · exact Or.inl (GComplex.ofModule_hdeg_eq_bot κ hij)

/-- If the left module has no cohomology in `δ ≤ 0`, the first Tor group against the
residue module vanishes in every bidegree of `δ = -1`: it is a subquotient of zero. -/
theorem residueTorOneAt_of_cohGE_one (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule)
    (hC : ∀ c d, (C.Hom c d).CohGE 0) (hL : L.CohGE 1) {h q : ℤ} (hq : h + q = -1) :
    ResidueTorOneAt ε L h q := by
  intro ξ hξ
  rw [barLayer_one_hdeg_eq_bot ε L hC hL hq, Submodule.mem_bot] at hξ
  rw [show ξ = 0 from Subtype.ext hξ, map_zero]

/-- A complex without cohomology in `δ < 0` whose cohomology of `δ = 0` carries an
endomorphism that is both injective and zero has no cohomology in `δ ≤ 0`. -/
theorem _root_.ExoticS4.GComplex.cohGE_one_of_slot {A : GComplex k} (hA : A.CohGE 0)
    (τ : A.H →ₗ[k] A.H) (hinj : ∀ ξ ∈ A.Hδ 0, τ ξ = 0 → ξ = 0)
    (hzero : ∀ ξ ∈ A.Hδ 0, τ ξ = 0) : A.CohGE 1 := by
  intro m hm
  rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | rfl
  · exact hA m h
  · exact eq_bot_iff.mpr fun ξ hξ => (Submodule.mem_bot k).mpr (hinj ξ hξ (hzero ξ hξ))

/-- **The first Tor group at a label crossing a node.** Let `L` be a left module without
cohomology in `δ < 0`, and for each object let `τ` be an endomorphism of the cohomology of
`L` (the action of the slot class `t = c_B²` of the node) which on `H⁰_δ` is injective (`L`
is localized at a pin with `t(pin) ≠ 0`) and zero. Then `H⁰_δ(L) = 0` and the first Tor
group against the residue module vanishes in the bidegrees `(n - 1, -n)`.

Scope: for `L` the trace of a mapping torus, `PageTrace.TraceClasses.act_sq_eq_zero` proves
`hzero` on the summand of bar length zero of `H⁰_δ` of the first page only
(`PageTrace.FirstPage.cocycles_zero_eq_sup`, `PageTrace.LengthComplex.lengthZero_eq_bot_of_slot`).
On the cocycles of positive bar length `hzero` is an additional hypothesis, which holds when
there are none (`PageTrace.LengthComplex.cocycles_eq_bot_of_slot`). -/
theorem residueTorOneAt_of_slot_class (ε : DGFunctor C (ofAlgebra κ)) (L : C.LeftModule)
    (hC : ∀ c d, (C.Hom c d).CohGE 0) (hL : L.CohGE 0)
    (τ : ∀ c, (L.obj c).H →ₗ[k] (L.obj c).H)
    (hinj : ∀ c, ∀ ξ ∈ (L.obj c).Hδ 0, τ c ξ = 0 → ξ = 0)
    (hzero : ∀ c, ∀ ξ ∈ (L.obj c).Hδ 0, τ c ξ = 0) (n : ℤ) :
    ResidueTorOneAt ε L (n - 1) (-n) :=
  residueTorOneAt_of_cohGE_one ε L hC
    (fun c => GComplex.cohGE_one_of_slot (hL c) (τ c) (hinj c) (hzero c)) (by ring)

end ExoticS4.DGCat
