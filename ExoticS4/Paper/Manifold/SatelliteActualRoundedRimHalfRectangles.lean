import ExoticS4.Paper.Manifold.SatelliteActualRoundedSingleRimPatch
import ExoticS4.Paper.Manifold.SatelliteRimHalfRectangleRelativeOpenness

/-! # Pasting the straightened end and wall of one rounded rim -/

open TauCeti Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev Pt := ℝ × ℝ

/-- Given straightened end and wall maps, paste their half-rectangle embeddings
along the interval at depth zero. The first coordinate of the original embedding
is the angular coordinate of the rectangle, and the compressed embedding agrees
with the original on the boundary (Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_rimPatch_pasted_branches {l u A Z d a c : ℝ} (hd : 0 < d)
    {η : ℝ → ℝ} {F : Pt → Pt}
    (hstraight : ∀ T ∈ ({F, id} : Set (Pt → Pt)), HasStraightRimBranch l u A Z d a c η T)
    (hs : ∀ v ∈ Icc l u ×ˢ Icc (-d) d,
      (v.2 < 0 → (F v).2 < 0) ∧
        (v.2 < 0 → (angularCompressLift c (angularCutoffDepth a η) F v).2 < 0) ∧
        (0 < v.2 → 0 < (angularCompressLift c (angularCutoffDepth a η) id v).2)) :
    let Q := ClosedRimRectangle A Z (-d) d
    let N := angularCompressLift c (angularCutoffDepth a η)
    ∃ (O K : RimHalfRectangleEmbeddings A Z (-d) d) (P : Q → Pt),
      (∀ q, (O.paste q).1 = q.val.1) ∧
      (∀ q, P q ∈ Ioo l u ×ˢ Icc (-d) d ∧ (P q).2 = q.val.2 ∧
        O.paste q = (if q.val.2 ≤ 0 then F (P q) else P q) ∧
        K.paste q = (if q.val.2 ≤ 0 then N F (P q) else N id (P q))) ∧
      (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d → O.paste q = K.paste q) ∧
      (∀ (v : Pt) (hv : v ∈ Icc l u ×ˢ Icc (-d) d),
        ∀ h : (if v.2 ≤ 0 then (F v).1 else v.1) ∈ Icc A Z,
          P ⟨((if v.2 ≤ 0 then (F v).1 else v.1), v.2), h, hv.2⟩ = v) := by
  intro Q N
  obtain ⟨L, hLm, hLr, hLi, hLe, hLb, hLz⟩ := hstraight F (by simp)
  obtain ⟨W, hWm, hWr, hWi, hWe, hWb, hWz⟩ := hstraight id (by simp)
  have hl : ClosedRimRectangle A Z (-d) 0 ⊆ Q := fun _ h ↦
    ⟨h.1, h.2.1, h.2.2.trans hd.le⟩
  have hu : ClosedRimRectangle A Z 0 d ⊆ Q := fun _ h ↦
    ⟨h.1, (neg_nonpos.mpr hd.le).trans h.2.1, h.2.2⟩
  have hr {p : Pt} (h : p ∈ Ioo l u ×ˢ Icc (-d) d) :
      p ∈ Icc l u ×ˢ Icc (-d) d := ⟨⟨h.1.1.le, h.1.2.le⟩, h.2⟩
  have hLd (q : Q) : (L q.val).2 = q.val.2 := by
    have H := congrArg Prod.snd (hLr q.val q.property)
    exact H
  have hWd (q : Q) : (W q.val).2 = q.val.2 := congrArg Prod.snd (hWr q.val q.property)
  let mk (T J : Pt → Pt) (hT : T ∈ ({F, N F} : Set _)) (hJ : J ∈ ({id, N id} : Set _))
      (hsL : ∀ q : Q, q.val.2 < 0 → (T (L q)).2 < 0)
      (hsW : ∀ q : Q, 0 < q.val.2 → 0 < (J (W q)).2)
      (hzL : ∀ q : Q, q.val.2 = 0 → T (L q) = q.val)
      (hzW : ∀ q : Q, q.val.2 = 0 → J (W q) = q.val) :=
    RimHalfRectangleEmbeddings.ofLocalDiffeomorphisms (neg_lt_zero.mpr hd) hd (T ∘ L) (J ∘ W)
      ((hLe T hT).1.isEmbedding.comp (Topology.IsEmbedding.inclusion hl))
      ((hWe J hJ).1.isEmbedding.comp (Topology.IsEmbedding.inclusion hu))
      (fun q _ ↦ (hLe T hT).2 q.val (hl q.property))
      (fun q _ ↦ (hWe J hJ).2 q.val (hu q.property))
      (fun q ↦ hsL ⟨_, hl q.property⟩) (fun q ↦ hsW ⟨_, hu q.property⟩)
      (fun q ↦ hzL ⟨_, hl q.property⟩) (fun q ↦ hzW ⟨_, hu q.property⟩)
  let O := mk F id (by simp) (by simp)
    (fun q h ↦ (hs _ (hr (hLm q.property))).1 ((hLd q).trans_lt h))
    (fun q h ↦ (hWd q).symm ▸ h)
    (fun q h ↦ (hLz _ q.property h).2.1) (fun q h ↦ (hWz _ q.property h).2.1)
  let K := mk (N F) (N id) (by simp) (by simp)
    (fun q h ↦ (hs _ (hr (hLm q.property))).2.1 ((hLd q).trans_lt h))
    (fun q h ↦ (hs _ (hr (hWm q.property))).2.2 (h.trans_eq (hWd q).symm))
    (fun q h ↦ (hLz _ q.property h).2.2) (fun q h ↦ (hWz _ q.property h).2.2)
  let P (q : Q) := if q.val.2 ≤ 0 then L q.val else W q.val
  refine ⟨O, K, P, ?_, ?_, ?_, ?_⟩
  · intro q
    by_cases h : q.val.2 ≤ 0
    · rw [O.paste_lower q h]
      change (F (L q.val)).1 = q.val.1
      have h := congrArg Prod.fst (hLr q.val q.property)
      exact h
    · rw [O.paste_upper q (le_of_not_ge h)]
      change (W q.val).1 = q.val.1
      have h := congrArg Prod.fst (hWr q.val q.property)
      exact h
  · intro q
    by_cases h : q.val.2 ≤ 0
    · simp only [P, ite_eq_left h, O.paste_lower q h, K.paste_lower q h]
      exact ⟨hLm q.property, hLd q, rfl, rfl⟩
    · simp only [P, ite_eq_right h, O.paste_upper q (le_of_not_ge h),
        K.paste_upper q (le_of_not_ge h)]
      exact ⟨hWm q.property, hWd q, rfl, rfl⟩
  · intro q hout
    have hbd : q.val.1 = A ∨ q.val.1 = Z ∨ q.val.2 = -d ∨ q.val.2 = d := by
      by_contra! h
      exact hout ⟨⟨lt_of_le_of_ne q.property.1.1 h.1.symm, lt_of_le_of_ne q.property.1.2 h.2.1⟩,
        lt_of_le_of_ne q.property.2.1 h.2.2.1.symm, lt_of_le_of_ne q.property.2.2 h.2.2.2⟩
    by_cases h : q.val.2 ≤ 0
    · rw [O.paste_lower q h, K.paste_lower q h]
      exact (hLb _ q.property hbd).symm
    · rw [O.paste_upper q (le_of_not_ge h), K.paste_upper q (le_of_not_ge h)]
      exact (hWb _ q.property hbd).symm
  · intro v hv h
    by_cases ht : v.2 ≤ 0
    · simp only [P, ite_eq_left ht] at h ⊢
      exact hLi v hv h
    · simp only [P, ite_eq_right ht] at h ⊢
      exact hWi v hv h

/-- Given straightened end and wall maps and a sign-preserving angular compression,
paste the two half-rectangle embeddings with a common signed-depth parametrization.
The original and compressed embeddings agree on the rectangle boundary
(Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_rimPatch_pasted_halfRectangles {l u A Z d a c : ℝ} (hd : 0 < d)
    {η : ℝ → ℝ} {F : Pt → Pt}
    (hstraight : ∀ T ∈ ({F, id} : Set (Pt → Pt)), HasStraightRimBranch l u A Z d a c η T)
    (hs : ∀ v ∈ Icc l u ×ˢ Icc (-d) d,
      (v.2 < 0 → (F v).2 < 0) ∧
        (v.2 < 0 → (angularCompressLift c (angularCutoffDepth a η) F v).2 < 0) ∧
        (0 < v.2 → 0 < (angularCompressLift c (angularCutoffDepth a η) id v).2)) :
    let Q := ClosedRimRectangle A Z (-d) d
    let N := angularCompressLift c (angularCutoffDepth a η)
    ∃ (O K : RimHalfRectangleEmbeddings A Z (-d) d) (P : Q → Pt),
      (∀ q, P q ∈ Ioo l u ×ˢ Icc (-d) d ∧ (P q).2 = q.val.2 ∧
        O.paste q = (if q.val.2 ≤ 0 then F (P q) else P q) ∧
        K.paste q = (if q.val.2 ≤ 0 then N F (P q) else N id (P q))) ∧
      (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d → O.paste q = K.paste q) ∧
      (∀ (v : Pt) (hv : v ∈ Icc l u ×ˢ Icc (-d) d),
        ∀ h : (if v.2 ≤ 0 then (F v).1 else v.1) ∈ Icc A Z,
          P ⟨((if v.2 ≤ 0 then (F v).1 else v.1), v.2), h, hv.2⟩ = v) := by
  obtain ⟨O, K, P, _, hP, hbd, hinv⟩ := exists_rimPatch_pasted_branches hd hstraight hs
  exact ⟨O, K, P, hP, hbd, hinv⟩

end ExoticS4.KnotBar.SignedDepth

open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas

/-- Given a regular angular interval and a smooth angular cutoff that equals one on the
core, a plane homeomorphism carries the original embedding to the compressed one and
fixes the complement of the original interior image. The original embedding recovers
the marked seam replacement. In the common signed-depth parametrization the compressed
embedding scales depth on the inner strip (Paper X, §2.2, lines 649–656 and §2.4,
lines 860–875). -/
theorem exists_actual_rimPatch_plane_correction (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hreg : ∀ θ ∈ Icc l u,
      if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (A Z d c : ℝ), l < A ∧ A < L ∧ U < Z ∧ Z < u ∧
      0 < d ∧ d < R ∧ 0 < c ∧
      ∃ (O K : RimHalfRectangleEmbeddings A Z (-d) d)
        (P : ClosedRimRectangle A Z (-d) d → ℝ × ℝ)
        (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
        (∀ q, H (O.paste q) = K.paste q) ∧
        (∀ y ∉ O.paste '' RimRectangleInterior A Z (-d) d, H y = y) ∧
        (∀ q, q.val ∉ OpenRimRectangle A Z (-d) d → O.paste q = K.paste q) ∧
        (∀ q, P q ∈ Ioo l u ×ˢ Icc (-d) d ∧ (P q).2 = q.val.2 ∧
          ∃ w : fullOuterSeamDomain, w.val = (Circle.exp (P q).1, (P q).2) ∧
            w ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
            fullOuterSeamPantsReplacement p hp e b n s E w = B (O.paste q)) ∧
        (∀ x ∈ Icc L U, ∀ t : ℝ, |t| ≤ d / 4 →
          ∃ q, P q = (x, t) ∧ K.paste q = (x, c * t)) := by
  obtain ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, hstraight, hdata⟩ :=
    exists_actual_rimPatch_straight_branches p hp e b n s E h₀ h₁ hl hLU hu hreg hη hηv
      hzl hzu hcore hR
  have hF : F ∈ ({F, id} : Set _) := by simp
  have hI : id ∈ ({F, id} : Set _) := by simp
  obtain ⟨O, K, P, hP, hbd, hinv⟩ := exists_rimPatch_pasted_halfRectangles hd hstraight
    (fun v hv ↦ by
      have Hend := (hdata v hv).2.1 F hF
      have Hwall := (hdata v hv).2.1 id hI
      exact ⟨Hend.2.1.mpr, Hend.1.depth_neg.mpr, Hwall.1.depth_pos.mpr⟩)
  obtain ⟨H, hH, _, hfix⟩ := exists_ambient_pastedRimRectangle_replacement
    (hAL.trans (hLU.trans_lt hUZ)) (neg_lt_zero.mpr hd) hd O K
    (fun q hq ↦ by
      let z : ClosedRimRectangle A Z (-d) d :=
        ⟨q.val, q.property.1, q.property.2.1, q.property.2.2.trans hd.le⟩
      have H := hbd z hq
      rw [O.paste_lower z q.property.2.2, K.paste_lower z q.property.2.2] at H
      exact H)
    (fun q hq ↦ by
      let z : ClosedRimRectangle A Z (-d) d :=
        ⟨q.val, q.property.1, (neg_nonpos.mpr hd.le).trans q.property.2.1, q.property.2.2⟩
      have H := hbd z hq
      rw [O.paste_upper z q.property.2.1, K.paste_upper z q.property.2.1] at H
      exact H)
    (fixed := ∅) (by simp)
  refine ⟨B, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, O, K, P, H,
    congrFun hH, hfix, hbd, ?_, ?_⟩
  · intro q
    obtain ⟨hm, ht, ho, _⟩ := hP q
    obtain ⟨w, hw, hs, hn, hp'⟩ := (hdata (P q) ⟨Ioo_subset_Icc_self hm.1, hm.2⟩).2.2
    refine ⟨hm, ht, w, hw, hs, ?_⟩
    rw [ho]
    split_ifs with h
    · exact hn (ht.trans_le h)
    · exact hp' ((le_of_not_ge h).trans_eq ht.symm)
  · intro x hx t ht
    have hv : (x, t) ∈ Icc l u ×ˢ Icc (-d) d :=
      ⟨⟨hl.le.trans hx.1, hx.2.trans hu.le⟩, abs_le.mp (ht.trans (by linarith))⟩
    have J := (hdata (x, t) hv).2.1
    have hm : (if t ≤ 0 then (F (x, t)).1 else x) ∈ Icc A Z := by
      split_ifs
      · exact Ioo_subset_Icc_self ((J F hF).2.2.2.1 hx)
      · exact ⟨hAL.le.trans hx.1, hx.2.trans hUZ.le⟩
    let q : ClosedRimRectangle A Z (-d) d := ⟨(_, t), hm, hv.2⟩
    have he : P q = (x, t) := hinv _ hv hm
    refine ⟨q, he, ?_⟩
    rw [(hP q).2.2.2, he]
    split_ifs
    · exact (J F hF).2.2.2.2 hx ht
    · exact (J id hI).2.2.2.2 hx ht

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
