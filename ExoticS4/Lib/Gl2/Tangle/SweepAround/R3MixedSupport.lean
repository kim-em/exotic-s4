/- The two mixed-sign Reidemeister III sweep passages in MWW (3.3)–(3.4). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedFiltration
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Filtered representatives of the mixed sweep passages

For each passage both mixed Gaussian pivots preserve the internal grade. The
reduced words admit only one potentially grade-lowering entry in homological
degree zero. Its two vertices have the same quantum shift and distinct cut
matchings, so the corresponding foam Hom vanishes. Inserting the contractions
around a map gives a filtered map in its original homotopy class.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open SweepAround (Filtered pivotEquiv_filtered pivotDifferential_filtered)

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private def outerSign (w s : Bool) : Bool := if w then !s else s

private abbrev sweepGrade (w s : Bool) :=
  signedDeloopedSweepGrade (P := P) (k := k) w (outerSign w s) s (!outerSign w s)

private theorem firstPivotGrade (w s : Bool) :
    sweepGrade (P := P) (k := k) w s (mixedIncomingIndex w (outerSign w s) s) =
      sweepGrade (P := P) (k := k) w s
        (signedSplitCircleIndex w (outerSign w s) s (!outerSign w s) true) := by
  cases w <;> cases s <;>
    simp only [sweepGrade, signedDeloopedSweepGrade, signedSweepInternalGrade,
      mixedIncomingIndex, signedPlainIndex, signedSplitCircleIndex, signedCircleIndex,
      Equiv.symm_apply_apply] <;> rfl

private theorem secondPivotGrade (w s : Bool) :
    sweepGrade (P := P) (k := k) w s (mixedReducedSource w (outerSign w s) s).val =
      sweepGrade (P := P) (k := k) w s (mixedReducedTarget w (outerSign w s) s).val := by
  cases w <;> cases s <;>
    simp only [sweepGrade, signedDeloopedSweepGrade, signedSweepInternalGrade,
      mixedReducedSource, mixedReducedTarget, mixedOutgoingIndex, signedPlainIndex,
      signedSplitCircleIndex, signedCircleIndex, Equiv.symm_apply_apply] <;> rfl

private def reducedGrade (w s : Bool)
    (i : (mixedReducedComplex (P := P) (k := k) w (outerSign w s) s).X.ι) : ℤ :=
  sweepGrade w s i.val.val

private theorem reduction_filtered (w s : Bool) :
    let p := outerSign w s
    let E := mixedReductionEquiv (P := P) (k := k) w p s
    let g := signedSweepInternalGrade (P := P) (k := k) w p s (!p)
    Filtered g (reducedGrade w s) E.hom.f ∧ Filtered (reducedGrade w s) g E.inv.f := by
  let p := outerSign w s
  let g := sweepGrade (P := P) (k := k) w s
  have hd := signedDelooped_d_internal_filtered (P := P) (k := k) w p s (!p)
  have h₁ := pivotEquiv_filtered (hst := mixedIncoming_ne_target w p s)
    (ht := by rw [mixedCircle_deg, mixedIncoming_deg]; omega)
    (he := mixedIncoming_entry (P := P) (k := k) w p s) g hd (firstPivotGrade w s)
  have hd₁ := pivotDifferential_filtered (hst := mixedIncoming_ne_target w p s)
    (ht := by rw [mixedCircle_deg, mixedIncoming_deg]; omega)
    (he := mixedIncoming_entry (P := P) (k := k) w p s) g hd (firstPivotGrade w s)
  have h₂ := pivotEquiv_filtered (hst := mixedReducedSource_ne_target w p s)
    (ht := by rw [mixedReducedSource_deg, mixedReducedTarget_deg]; omega)
    (he := mixedReduced_entry (P := P) (k := k) w p s) _ hd₁ (secondPivotGrade w s)
  exact ⟨(signedDeloopHom_internal_filtered w p s (!p)).comp (h₁.1.comp h₂.1),
    (h₂.2.comp h₁.2).comp (signedDeloopInv_internal_filtered w p s (!p))⟩

private theorem expanded_eq_circle (w p q r : Bool)
    (x : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι)
    (h : x.1 = signedCircleIndex w p q r) : ∃ b : Bool, signedSplitCircleIndex w p q r b = x := by
  obtain ⟨j, x⟩ := x
  change j = _ at h
  subst j
  refine ⟨cast (congrArg Mat_.ι (signedDeloopedVertex_circle w p q r)) x, ?_⟩
  simp only [signedSplitCircleIndex, cast_cast, cast_eq]

private theorem expanded_fst_ne_circle (w p q : Bool)
    (i : (mixedReducedComplex (P := P) (k := k) w p q).X.ι) :
    i.val.val.1 ≠ signedCircleIndex w p q (!p) := by
  intro h
  have hex := expanded_eq_circle w p q (!p) i.val.val h
  obtain ⟨b, hb⟩ := hex
  cases b
  · apply i.property.1
    exact Subtype.ext hb.symm
  · exact i.val.property.2 hb.symm

private theorem expanded_eq_plain (w p q r : Bool)
    (x : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι)
    {i : (signedWord (P := P) (k := k) w p q r).complex.X.ι}
    (h : x.1 = i) (hc : i ≠ signedCircleIndex w p q r) :
    x = signedPlainIndex w p q r i hc := by
  obtain ⟨j, b⟩ := x
  change j = i at h
  subst j
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (cast_inj (congrArg Mat_.ι (signedDeloopedVertex_plain w p q r i hc))).mp
    (PUnit.ext _ _)

private theorem expanded_plain_obj {A : Type*} [Category A] [Preadditive A]
    {M : Mat_ A} {Y : A} (h : M = (Mat_.embedding A).obj Y) (j : M.ι) :
    M.X j = Y := by
  cases h
  rfl

private theorem reduced_obj (w p q : Bool)
    (i : (mixedReducedComplex (P := P) (k := k) w p q).X.ι) :
    (mixedReducedComplex w p q).X.X i = (signedWord w p q (!p)).complex.X.X i.val.val.1 :=
  expanded_plain_obj (signedDeloopedVertex_plain w p q (!p) i.val.val.1
    (expanded_fst_ne_circle w p q i)) i.val.val.2

private theorem matching_shift_hom_zero (a b : Arc P k (Fin 3)) (n : ℤ)
    (h : b.perm⁻¹ * a.perm ≠ 1) (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P b n) :
    f = 0 := by
  let e := MatchingModel.arcFoamEquiv P a b (n - n)
  have hc := TauCeti.orbitCount_lt_card_of_ne_one h
  rw [Nat.card_eq_fintype_card] at hc
  have hbot : MatchingModel.arcDegree P a b (n - n) = ⊥ := by
    rw [← MatchingModel.closedDegree_eq_arcDegree, Pigments.closedDegree, iSup_eq_bot]
    exact fun i => ite_eq_right (by omega)
  have hz : e.symm f = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ (e.symm f).property))
  exact e.symm.injective (hz.trans (map_zero e.symm).symm)

private theorem normal_shift_hom_zero (a b : Fin 5)
    (h : (normalWeb b).next * (normalWeb a).next⁻¹ ≠ 1)
    (f : (⟨Fin 3, normalWeb a, 0⟩ : FoamCat P k (Fin 3)) ⟶ ⟨Fin 3, normalWeb b, 0⟩) :
    f = 0 := by
  let A : Arc P k (Fin 3) := ⟨(normalWeb a).next⁻¹⟩
  let B : Arc P k (Fin 3) := ⟨(normalWeb b).next⁻¹⟩
  have ha : MatchingModel.obj P A 0 = ⟨Fin 3, normalWeb a, 0⟩ := by
    fin_cases a <;> rfl
  have hb : MatchingModel.obj P B 0 = ⟨Fin 3, normalWeb b, 0⟩ := by
    fin_cases b <;> rfl
  have hz := matching_shift_hom_zero A B 0 (by simpa only [A, B, inv_inv] using h)
    (eqToHom ha ≫ f ≫ eqToHom hb.symm)
  exact (cancel_epi (eqToIso ha).hom).mp ((cancel_mono (eqToIso hb).inv).mp
    (by simpa only [eqToIso.hom, eqToIso.inv, Category.assoc, Limits.comp_zero,
      Limits.zero_comp] using hz))

private theorem reducedBadPair (s a b c d e f : Bool)
    (hdeg : crossingDegree (!s) d + crossingDegree s e + crossingDegree s f =
      crossingDegree s a + crossingDegree s b + crossingDegree (!s) c)
    (hgrade : ¬crossingDegree (!s) c ≤ crossingDegree (!s) d)
    (hin : ((a, b), c) ≠ mixedIncomingBits s s)
    (hout : ((d, e), f) ≠ mixedOutgoingBits (!s) s)
    (hsc : ((a, b), c) ≠ ((!s, s), s))
    (htc : ((d, e), f) ≠ ((s, s), !s)) :
    if s then ((a, b), c) = ((true, false), true) ∧
      ((d, e), f) = ((false, true), true)
    else ((a, b), c) = ((false, false), true) ∧
      ((d, e), f) = ((false, true), false) := by
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    decide +revert
  · simp only [ite_true]
    decide +revert

private theorem reducedMap_filtered (s : Bool)
    (F : mixedReducedComplex (P := P) (k := k) false s s ⟶ mixedReducedComplex true (!s) s) :
    Filtered (reducedGrade false s) (reducedGrade true s) F.f := by
  intro i j hn
  by_contra hgrade
  obtain ⟨⟨⟨a, b⟩, c⟩, hi⟩ := (signedIndex false s s (!s)).surjective i.val.val.1
  obtain ⟨⟨⟨d, e⟩, f⟩, hj⟩ := (signedIndex true (!s) s (!(!s))).surjective j.val.val.1
  have hd := F.deg i j hn
  change (signedWord true (!s) s (!(!s))).complex.deg j.val.val.1 =
    (signedWord false s s (!s)).complex.deg i.val.val.1 + 0 at hd
  rw [← hi, ← hj, signedIndex_deg, signedIndex_deg, add_zero, Bool.not_not] at hd
  change ¬ signedSweepInternalGrade false s s (!s) i.val.val.1 ≤
      signedSweepInternalGrade true (!s) s (!(!s)) j.val.val.1 at hgrade
  rw [← hi, ← hj] at hgrade
  simp only [signedSweepInternalGrade, Equiv.symm_apply_apply, Bool.false_eq_true,
    ite_false, ite_true] at hgrade
  have hsc : ((a, b), c) ≠ ((!s, s), s) := by
    intro hh
    exact expanded_fst_ne_circle false s s i (hi.symm.trans
      (congrArg (signedIndex false s s (!s)) (by simpa only [Bool.not_not] using hh)))
  have htc : ((d, e), f) ≠ ((s, s), !s) := by
    intro hh
    exact expanded_fst_ne_circle true (!s) s j (hj.symm.trans
      (congrArg (signedIndex true (!s) s (!(!s))) (by simpa only [Bool.not_not] using hh)))
  have hin : ((a, b), c) ≠ mixedIncomingBits s s := by
    intro hh
    have h := hi.symm.trans (congrArg (signedIndex false s s (!s)) hh)
    apply i.val.property.1
    exact expanded_eq_plain false s s (!s) i.val.val h (mixedIncoming_ne_circle false s s)
  have hout : ((d, e), f) ≠ mixedOutgoingBits (!s) s := by
    intro hh
    have h := hj.symm.trans (congrArg (signedIndex true (!s) s (!(!s))) hh)
    apply j.property.2
    exact Subtype.ext
      (expanded_eq_plain true (!s) s (!(!s)) j.val.val h (mixedOutgoing_ne_circle true (!s) s))
  have pair := reducedBadPair s a b c d e f hd hgrade hin hout hsc htc
  let source := reduced_obj false s s i
  let target := reduced_obj true (!s) s j
  apply hn
  cases s
  · change (((a, b), c) = _) ∧ (((d, e), f) = _) at pair
    rw [pair.1] at hi
    rw [pair.2] at hj
    let L := (normalCylinder (P := P) (k := k) false 4 0) ≪≫
      (eqToIso ((source.trans ((congrArg _ hi.symm).trans (signedIndex_obj _ _ _ _ _ _ _)))).symm)
    let M := (normalCylinder (P := P) (k := k) true 0 0) ≪≫
      (eqToIso ((target.trans ((congrArg _ hj.symm).trans (signedIndex_obj _ _ _ _ _ _ _)))).symm)
    have hz := normal_shift_hom_zero 4 0 (by decide) (L.hom ≫ F.f i j ≫ M.inv)
    exact (cancel_epi L.hom).mp ((cancel_mono M.inv).mp
      (by simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using hz))
  · change (((a, b), c) = _) ∧ (((d, e), f) = _) at pair
    rw [pair.1] at hi
    rw [pair.2] at hj
    let L := (normalCylinder (P := P) (k := k) false 0 0) ≪≫
      (eqToIso ((source.trans ((congrArg _ hi.symm).trans (signedIndex_obj _ _ _ _ _ _ _)))).symm)
    let M := (normalCylinder (P := P) (k := k) true 4 0) ≪≫
      (eqToIso ((target.trans ((congrArg _ hj.symm).trans (signedIndex_obj _ _ _ _ _ _ _)))).symm)
    have hz := normal_shift_hom_zero 0 4 (by decide) (L.hom ≫ F.f i j ≫ M.inv)
    exact (cancel_epi L.hom).mp ((cancel_mono M.inv).mp
      (by simpa only [Category.assoc, Limits.comp_zero, Limits.zero_comp] using hz))

/-- Refine either mixed sweep passage by its source and target Gaussian reductions
(MWW (3.3)–(3.4), lines 622–667). The parameter is the sign of the two crossings
met by the moving strand. -/
def mixedSweepRepresentative (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex :=
  let L := mixedReductionEquiv (P := P) (k := k) false s s
  let M := mixedReductionEquiv (P := P) (k := k) true (!s) s
  L.hom ≫ (L.inv ≫ F ≫ M.hom) ≫ M.inv

/-- Inserting the source and target contractions does not change the homotopy class. -/
theorem mixedSweepRepresentative_homotopic (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    Cx.Homotopic (mixedSweepRepresentative s F) F := by
  let L := mixedReductionEquiv (P := P) (k := k) false s s
  let M := mixedReductionEquiv (P := P) (k := k) true (!s) s
  have h := (L.hom_inv.comp_left (F ≫ M.hom ≫ M.inv)).trans
    (by simpa only [Category.id_comp] using M.hom_inv.comp_right F)
  simpa only [mixedSweepRepresentative, L, M, Category.assoc, Category.comp_id] using h

/-- Both mixed passages have filtered representatives in MWW external homological
degree, for any initial choice of degree-zero map (Lemma 3.12, lines 674–683). -/
theorem mixedSweepRepresentative_filtered (s : Bool)
    (F : (signedWord (P := P) (k := k) false s s (!s)).complex ⟶
      (signedWord true (!s) s (!(!s))).complex) :
    Filtered (sweepExternalDegree false s s (!s) ∘ (signedIndex false s s (!s)).symm)
      (sweepExternalDegree true (!s) s (!(!s)) ∘ (signedIndex true (!s) s (!(!s))).symm)
      (mixedSweepRepresentative s F).f := by
  have h := (reduction_filtered (P := P) (k := k) false s).1.comp
    ((reducedMap_filtered s ((mixedReductionEquiv false s s).inv ≫ F ≫
      (mixedReductionEquiv true (!s) s).hom)).comp
        (reduction_filtered (P := P) (k := k) true s).2)
  cases s
  · exact signedSweepFiltered_of_internal false false true (mixedSweepRepresentative false F) h
  · exact signedSweepFiltered_of_internal true true false (mixedSweepRepresentative true F) h

end ExoticS4.Gl2.Tangle.ReidemeisterThree
