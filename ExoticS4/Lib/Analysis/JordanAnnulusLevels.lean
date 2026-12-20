module

public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Topology.Closure
import TauCeti.Topology.Frontier
import Mathlib.Topology.Order.Compact

/-!
# Truncation of a parametrized planar Jordan annulus

The levels of a product parametrization with its zero end on the outer curve are nested
Jordan curves. Truncating the annulus to two interior levels gives an annular region whose
closure lies in the original open annulus. Every compact subset of the open annulus lies
between sufficiently close interior levels. The intended application is to the side annuli in
the formalization of Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

public section

open Function Set TauCeti Topology
open scoped unitInterval

namespace ExoticS4

/-- The level circle of an annulus parametrized on its closure. -/
@[expose] def planarAnnulusLevel {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U) (t : I) : Set ℂ :=
  range fun w : Circle => (F (w, t)).val

private theorem isJordanCurve_planarAnnulusLevel {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U)
    (t : I) :
    IsJordanCurve (planarAnnulusLevel F t) := by
  have he := (IsEmbedding.subtypeVal.comp F.isEmbedding).comp (isEmbedding_prodMkLeft t)
  exact (isJordanCurve_sphere (0 : ℂ) one_pos).of_homeomorph
    (Circle.homeomorphSphere.symm.trans he.toHomeomorph)

private theorem disjoint_planarAnnulusLevel {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U)
    {s t : I} (hst : s ≠ t) : Disjoint (planarAnnulusLevel F s) (planarAnnulusLevel F t) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨w, rfl⟩ ⟨v, h⟩
  exact hst (congrArg Prod.snd (F.injective (Subtype.ext h.symm)))

private theorem isPreconnected_subset_inside_or_outside {C A : Set ℂ}
    (hC : IsJordanCurve C) (hA : IsPreconnected A) (hdis : Disjoint A C) :
    A ⊆ filledHull C \ C ∨ A ⊆ (filledHull C)ᶜ := by
  apply (isPreconnected_iff_subset_of_disjoint.mp hA) _ _
    hC.isClosed.isOpen_filledHull_sdiff hC.isClosed.isClosed_filledHull.isOpen_compl
  · intro z hz
    by_cases h : z ∈ filledHull C
    · exact Or.inl ⟨h, disjoint_left.mp hdis hz⟩
    · exact Or.inr h
  · exact eq_empty_iff_forall_notMem.mpr fun _ h => h.2.2 h.2.1.1

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ closure U` whose boundary circles bound `U` as a
nested Jordan annulus, `(F (w, t)).val ∈ U` if and only if `t ∈ Ioo 0 1`. -/
theorem planarAnnulusLevel_mem_iff {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    (w : Circle) (t : I) : (F (w, t)).val ∈ U ↔ t ∈ Ioo (0 : I) 1 := by
  have hC₀ := isJordanCurve_planarAnnulusLevel F 0
  have hC₁ := isJordanCurve_planarAnnulusLevel F 1
  have hfront : frontier U = planarAnnulusLevel F 0 ∪ planarAnnulusLevel F 1 := by
    calc
      frontier U = frontier ((filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
          filledHull (planarAnnulusLevel F 1)) := congrArg frontier hU
      _ = _ := by
        rw [hC₀.isClosed.isOpen_filledHull_sdiff.frontier_sdiff_of_isClosed
          hC₁.isClosed.isClosed_filledHull hsub, hC₀.frontier_filledHull_sdiff,
          hC₁.frontier_filledHull]
  have hOpen : IsOpen U :=
    hU ▸ hC₀.isClosed.isOpen_filledHull_sdiff.sdiff hC₁.isClosed.isClosed_filledHull
  have hcover : closure U \ (planarAnnulusLevel F 0 ∪ planarAnnulusLevel F 1) = U := by
    rw [← hfront, closure_sdiff_frontier, hOpen.interior_eq]
  have hmem {z : ℂ} : z ∈ U ↔ z ∈ closure U ∧ z ∉ planarAnnulusLevel F 0 ∪ planarAnnulusLevel F 1 :=
    Set.ext_iff.mp hcover.symm z
  constructor
  · intro hz
    have hoff := (hmem.mp hz).2
    refine ⟨lt_of_le_of_ne t.property.1 ?_, lt_of_le_of_ne t.property.2 ?_⟩
    · rintro rfl
      exact hoff (Or.inl ⟨w, rfl⟩)
    · rintro rfl
      exact hoff (Or.inr ⟨w, rfl⟩)
  · intro ht
    exact hmem.mpr ⟨(F (w, t)).property, fun h => h.elim
      (disjoint_left.mp (disjoint_planarAnnulusLevel F ht.1.ne') ⟨w, rfl⟩)
      (disjoint_left.mp (disjoint_planarAnnulusLevel F ht.2.ne) ⟨w, rfl⟩)⟩

private theorem planarAnnulusLevel_order {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) :
    (∀ w s, s < t → (F (w, s)).val ∉ filledHull (planarAnnulusLevel F t)) ∧
    (∀ w s, t < s → (F (w, s)).val ∈ filledHull (planarAnnulusLevel F t) \ planarAnnulusLevel F t) ∧
    filledHull (planarAnnulusLevel F t) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0 ∧
    filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F t) \ planarAnnulusLevel F t := by
  let C := planarAnnulusLevel F
  let f : Circle × I → ℂ := fun p => (F p).val
  have hf : Continuous f := continuous_subtypeVal.comp F.continuous
  have hfi : Injective f := Subtype.val_injective.comp F.injective
  have hC₀ := isJordanCurve_planarAnnulusLevel F 0
  have hC₁ := isJordanCurve_planarAnnulusLevel F 1
  have hCt := isJordanCurve_planarAnnulusLevel F t
  have hCtU : C t ⊆ U := by
    rintro _ ⟨w, rfl⟩
    exact (planarAnnulusLevel_mem_iff F hU hsub w t).mpr ht
  have ht₀ : filledHull (C t) ⊆ filledHull (C 0) \ C 0 :=
    hC₀.filledHull_subset_filledHull_sdiff (fun z hz => (Set.ext_iff.mp hU z |>.mp (hCtU hz)).1)
  let A := f '' (univ ×ˢ Iio t)
  let B := f '' (univ ×ˢ Ioi t)
  have hA : IsPreconnected A :=
    ((isPreconnected_univ (α := Circle)).prod isPreconnected_Iio).image f hf.continuousOn
  have hB : IsPreconnected B :=
    ((isPreconnected_univ (α := Circle)).prod isPreconnected_Ioi).image f hf.continuousOn
  have hAdis : Disjoint A (C t) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨w, s⟩, hs, rfl⟩ ⟨v, hv⟩
    exact hs.2.ne (congrArg (fun p : Circle × I => (p.2 : ℝ)) (hfi hv.symm))
  have hBdis : Disjoint B (C t) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨w, s⟩, hs, rfl⟩ ⟨v, hv⟩
    exact hs.2.ne (congrArg (fun p : Circle × I => (p.2 : ℝ)) (hfi hv))
  have hAout : A ⊆ (filledHull (C t))ᶜ :=
    (isPreconnected_subset_inside_or_outside hCt hA hAdis).resolve_left fun h =>
      (ht₀ (h (mem_image_of_mem f (show ((1 : Circle), (0 : I)) ∈ univ ×ˢ Iio t from
        ⟨mem_univ _, ht.1⟩))).1).2 ⟨1, rfl⟩
  have hBin : B ⊆ filledHull (C t) \ C t := by
    apply (isPreconnected_subset_inside_or_outside hCt hB hBdis).resolve_right
    intro hBout
    have hC₁out : C 1 ⊆ (filledHull (C t))ᶜ := by
      rintro _ ⟨w, rfl⟩
      exact hBout ⟨(w, 1), ⟨mem_univ _, ht.2⟩, rfl⟩
    have hDcon : IsPreconnected (filledHull (C 1)) :=
      hC₁.closure_filledHull_sdiff ▸ hC₁.isConnected_filledHull_sdiff.isPreconnected.closure
    have hDdis : Disjoint (filledHull (C 1)) (C t) :=
      disjoint_left.mpr fun z hz hzt => (Set.ext_iff.mp hU z |>.mp (hCtU hzt)).2 hz
    have hDout : filledHull (C 1) ⊆ (filledHull (C t))ᶜ :=
      (isPreconnected_subset_inside_or_outside hCt hDcon hDdis).resolve_left fun h =>
        hC₁out ⟨1, rfl⟩ (h (subset_filledHull (show (F (1, 1)).val ∈ C 1 from ⟨1, rfl⟩))).1
    obtain ⟨z, hz⟩ := hCt.nonempty_filledHull_sdiff
    have hzU : z ∈ U := hU.symm ▸ ⟨ht₀ hz.1, fun h => hDout h hz.1⟩
    obtain ⟨⟨w, s⟩, hs⟩ := F.surjective ⟨z, subset_closure hzU⟩
    have hs' : f (w, s) = z := congrArg Subtype.val hs
    rcases lt_trichotomy s t with h | rfl | h
    · exact hAout ⟨(w, s), ⟨mem_univ _, h⟩, hs'⟩ hz.1
    · exact hz.2 ⟨w, hs'⟩
    · exact hBout ⟨(w, s), ⟨mem_univ _, h⟩, hs'⟩ hz.1
  refine ⟨fun w s hs => hAout ⟨(w, s), ⟨mem_univ _, hs⟩, rfl⟩,
    fun w s hs => hBin ⟨(w, s), ⟨mem_univ _, hs⟩, rfl⟩, ht₀, ?_⟩
  exact hCt.filledHull_subset_filledHull_sdiff (by
    rintro _ ⟨w, rfl⟩
    exact hBin ⟨(w, 1), ⟨mem_univ _, ht.2⟩, rfl⟩)

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ closure U` whose boundary circles bound `U` as a
nested Jordan annulus and `0 < s < t < 1`, the interior levels `C s` and `C t` are nested, the
closure of their intervening subannulus lies in `U`, and the subannulus is the image of
`univ ×ˢ Ioo s t`. -/
theorem planarAnnulusLevel_truncation {U : Set ℂ} (F : (Circle × I) ≃ₜ closure U)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    {s t : I} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    let C := planarAnnulusLevel F
    let W := (filledHull (C s) \ C s) \ filledHull (C t)
    filledHull (C t) ⊆ filledHull (C s) \ C s ∧ closure W ⊆ U ∧
      W = (fun q : Circle × I => (F q).val) '' (univ ×ˢ Ioo s t) := by
  dsimp only
  let C := planarAnnulusLevel F
  let f : Circle × I → ℂ := fun p => (F p).val
  let W := (filledHull (C s) \ C s) \ filledHull (C t)
  have hsi : s ∈ Ioo (0 : I) 1 := ⟨hs, hst.trans ht⟩
  have hti : t ∈ Ioo (0 : I) 1 := ⟨hs.trans hst, ht⟩
  obtain ⟨hsOut, hsIn, hs₀, _⟩ := planarAnnulusLevel_order F hU hsub hsi
  obtain ⟨htOut, htIn, _, h₁t⟩ := planarAnnulusLevel_order F hU hsub hti
  have hnest : filledHull (C t) ⊆ filledHull (C s) \ C s :=
    (isJordanCurve_planarAnnulusLevel F s).filledHull_subset_filledHull_sdiff (by
      rintro _ ⟨w, rfl⟩
      exact hsIn w t hst)
  have hEq : W = f '' (univ ×ˢ Ioo s t) := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      have hzU : z ∈ U := hU.symm ▸ ⟨hs₀ hz.1.1, fun h => hz.2 (h₁t h).1⟩
      obtain ⟨⟨w, r⟩, hr⟩ := F.surjective ⟨z, subset_closure hzU⟩
      have hr' : f (w, r) = z := congrArg Subtype.val hr
      refine ⟨(w, r), ⟨mem_univ _, ?_, ?_⟩, hr'⟩
      · rcases lt_trichotomy r s with h | rfl | h
        · have hz' : f (w, r) ∈ filledHull (C s) := hr'.symm ▸ hz.1.1
          exact (hsOut w r h hz').elim
        · exact (hz.1.2 ⟨w, hr'⟩).elim
        · exact h
      · rcases lt_trichotomy r t with h | rfl | h
        · exact h
        · exact (hz.2 (subset_filledHull ⟨w, hr'⟩)).elim
        · exact (hz.2 (hr' ▸ (htIn w r h).1)).elim
    · rintro _ ⟨⟨w, r⟩, hr, rfl⟩
      exact ⟨hsIn w r hr.2.1, htOut w r hr.2.2⟩
  refine ⟨hnest, ?_, hEq⟩
  let S := f '' (univ ×ˢ Icc s t)
  have hS : IsCompact S := (isCompact_univ.prod isCompact_Icc).image
    (continuous_subtypeVal.comp F.continuous)
  have hWS : W ⊆ S := hEq ▸ image_mono (prod_mono_right Ioo_subset_Icc_self)
  exact (closure_minimal hWS hS.isClosed).trans (by
    rintro _ ⟨⟨w, r⟩, hr, rfl⟩
    exact (planarAnnulusLevel_mem_iff F hU hsub w r).mpr ⟨hs.trans_le hr.2.1, hr.2.2.trans_lt ht⟩)

/-- Given a homeomorphism `F : (Circle × I) ≃ₜ closure U` whose boundary circles bound `U` as a
nested Jordan annulus and a compact subset `K ⊆ U`, there exists `ε > 0` such that `K` lies between
every pair of levels with `s < ε` and `1 - t < ε`. -/
theorem exists_planarAnnulusLevel_strip_of_isCompact {U K : Set ℂ}
    (F : (Circle × I) ≃ₜ closure U)
    (hU : U = (filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0) \
      filledHull (planarAnnulusLevel F 1))
    (hsub : filledHull (planarAnnulusLevel F 1) ⊆
      filledHull (planarAnnulusLevel F 0) \ planarAnnulusLevel F 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > 0, ∀ {s t : I}, (s : ℝ) < ε → 1 - (t : ℝ) < ε →
      K ⊆ (fun q : Circle × I => (F q).val) '' (univ ×ˢ Ioo s t) := by
  let f : Circle × I → ℂ := fun p => (F p).val
  have hQ : IsCompact (f ⁻¹' K) :=
    (isClosed_closure.isClosedEmbedding_subtypeVal.comp F.isClosedEmbedding).isCompact_preimage hK
  have hcont : Continuous fun p : Circle × I => min (p.2 : ℝ) (1 - (p.2 : ℝ)) := by fun_prop
  obtain ⟨ε, hε, hbound⟩ := hQ.exists_forall_le' hcont.continuousOn (a := 0) (by
    rintro ⟨w, d⟩ hd
    have hi := (planarAnnulusLevel_mem_iff F hU hsub w d).mp (hKU hd)
    exact lt_min hi.1 (sub_pos.mpr hi.2))
  refine ⟨ε, hε, fun {s t} hs ht z hz => ?_⟩
  obtain ⟨p, hp⟩ := F.surjective ⟨z, subset_closure (hKU hz)⟩
  have hpz : f p = z := congrArg Subtype.val hp
  have hpK : f p ∈ K := hpz.symm ▸ hz
  have hb := hbound p hpK
  refine ⟨p, ⟨mem_univ _, ?_, ?_⟩, hpz⟩
  · exact hs.trans_le (hb.trans (min_le_left _ _))
  · change (p.2 : ℝ) < (t : ℝ)
    have hp := ht.trans_le (hb.trans (min_le_right _ _))
    linarith

end ExoticS4
