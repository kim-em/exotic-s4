/- Homotopy invariance of a degree-lowering entry of the cohomologically graded R3 clip. -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSpanning
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3Support

/-!
# External degree of the positive sweep clip

For the cohomological convention of `ReidemeisterThree.crossingDegree`, the
`110 → 101` entry of the positive `212 → 121` clip drops the external degree.
Its three potentially relevant degree-minus-one homotopy entries are between
circle-free matching objects, so vanish by the matching lattice normal form.

MWW, arXiv:1907.12194, (3.3) and Lemma 3.12 (lines 604–643 and 672–683
of `k7-mww.txt`) require comparing the sign convention for the filtration.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- There is no nonzero foam of negative degree between webs without circles. -/
theorem negative_matching_hom_zero (a b : Arc P k (Fin 3)) (n m : ℤ)
    (h : m < n) (f : MatchingModel.obj P a n ⟶ MatchingModel.obj P b m) : f = 0 :=
  have hc : TauCeti.orbitCount (b.perm⁻¹ * a.perm) ≤ Fintype.card (Fin 3) :=
    (Equiv.Perm.orbitCount_le_card (b.perm⁻¹ * a.perm)).trans_eq Nat.card_eq_fintype_card
  have hbot : MatchingModel.arcDegree P a b (m - n) = ⊥ :=
    (MatchingModel.closedDegree_eq_arcDegree P a b (m - n)).symm.trans
      (iSup_eq_bot.mpr fun _ => ite_eq_right (by omega))
  have hf := MatchingModel.decode_mem_arcDegree P a b (m - n) f.property
  have hz : MatchingModel.decode (k := k) P f.val = 0 :=
    (Submodule.mem_bot k).mp (hbot ▸ hf)
  Subtype.ext ((MatchingModel.encode_decode P f.property.supported).symm.trans
    ((congrArg (MatchingModel.encode (k := k) P) hz).trans (map_zero _)))

private theorem negative_retained_hom_zero (v w : Bool) (i j : Fin 5)
    (h : normalDegree j < normalDegree i)
    (f : (word (P := P) (k := k) v true).complex.X.X (normalVertex v i) ⟶
      (word w true).complex.X.X (normalVertex w j)) : f = 0 :=
  let e := normalVertexCylinder (P := P) (k := k) v i
  let e' := normalVertexCylinder (P := P) (k := k) w j
  have hz := negative_matching_hom_zero (P := P) (k := k)
    ⟨(normalWeb i).next⁻¹⟩ ⟨(normalWeb j).next⁻¹⟩ (normalDegree i) (normalDegree j) h
    (e.hom ≫ f ≫ e'.inv)
  (cancel_epi e.hom).mp ((cancel_mono e'.inv).mp (by
    simpa only [Category.assoc, Limits.zero_comp, Limits.comp_zero] using hz))

set_option maxHeartbeats 600000 in
-- Unfold the nested tensor differential while retaining the dependent cube indices.
private theorem positive_d010_101_zero :
    (word (P := P) (k := k) true true).complex.d (vertex true true false true false)
      (vertex true true true false true) = 0 := by
  let X := (first (P := P) (k := k) true).complex.X
  let Z := (stack (first (P := P) (k := k) true) (second true)).complex.X
  let i : Z.ι := ((false, true) : Bool × Bool)
  let j : Z.ι := ((true, false) : Bool × Bool)
  have hx := Mat_.id_apply_of_ne X false true (show (false : Bool) ≠ true from by decide)
  have hz := Mat_.id_apply_of_ne Z i j
    (show ((false, true) : Bool × Bool) ≠ (true, false) from by decide)
  dsimp only [X, Z, i, j] at hx hz
  simp only [word, vertex, cond, left, stack_d_apply, tensor_d_apply, Cx.sgn,
    hx, hz, smul_zero, Pairing.map_zero_left, Pairing.map_zero_right, add_zero, Functor.map_zero]

private theorem degree_d_zero (w : Bool) (i j : (word (P := P) (k := k) w true).complex.X.ι)
    (h : (word w true).complex.deg j ≠ (word w true).complex.deg i + 1) :
    (word w true).complex.d i j = 0 :=
  Classical.byContradiction fun hn => h ((word w true).complex.d_deg i j hn)

open Classical in
private theorem source_homotopy_term_zero
    {f : (right (P := P) (k := k) true).complex ⟶ (left true).complex}
    (h : Cx.Homotopy positiveInv f) :
    ((right true).complex.d ≫ h.h) (normalVertex false 2) (normalVertex true 2) = 0 :=
  (Mat_.comp_apply _ _ _ _).trans
    (Finset.sum_eq_zero fun p _ =>
      if hp : p = normalVertex false 4 then hp ▸
        (congrArg (fun g => (right true).complex.d (normalVertex false 2)
          (normalVertex false 4) ≫ g)
          (negative_retained_hom_zero false true 4 2 (by decide)
            (h.h (normalVertex false 4) (normalVertex true 2)))).trans Limits.comp_zero
      else
        (congrArg (fun g => g ≫ h.h p (normalVertex true 2))
          (degree_d_zero false (normalVertex false 2) p
            ((show ∀ a b c : Bool, ((a, b), c) ≠ ((true, true), true) →
              crossingDegree true a + crossingDegree true b + crossingDegree true c ≠ 0
              from by decide) p.1.1 p.1.2 p.2 hp))).trans Limits.zero_comp)

private theorem target_homotopy_term_zero
    {f : (right (P := P) (k := k) true).complex ⟶ (left true).complex}
    (h : Cx.Homotopy positiveInv f) :
    (h.h ≫ (left true).complex.d) (normalVertex false 2) (normalVertex true 2) = 0 :=
  let other := fun p
      (hp : (left (P := P) (k := k) true).complex.deg p ≠
        (left true).complex.deg (normalVertex true 2) - 1) =>
    (congrArg (fun g => h.h (normalVertex false 2) p ≫ g)
      (degree_d_zero true p (normalVertex true 2) (fun e =>
        hp ((eq_sub_iff_add_eq).mpr e.symm)))).trans Limits.comp_zero
  (Mat_.comp_apply _ _ _ _).trans
    (Finset.sum_eq_zero fun
      | ((false, false), true), _ =>
          (congrArg (fun g => g ≫ (left true).complex.d (normalVertex true 0)
            (normalVertex true 2))
            (negative_retained_hom_zero false true 2 0 (by decide)
              (h.h (normalVertex false 2) (normalVertex true 0)))).trans Limits.zero_comp
      | ((true, false), false), _ =>
          (congrArg (fun g => g ≫ (left true).complex.d (normalVertex true 1)
            (normalVertex true 2))
            (negative_retained_hom_zero false true 2 1 (by decide)
              (h.h (normalVertex false 2) (normalVertex true 1)))).trans Limits.zero_comp
      | ((false, true), false), _ =>
          (congrArg (fun g => h.h (normalVertex false 2) (vertex true true false true false) ≫ g)
            positive_d010_101_zero).trans Limits.comp_zero
      | ((false, false), false), _ =>
          other ((false, false), false) (show (-3 : ℤ) ≠ -2 from by decide)
      | ((false, true), true), _ =>
          other ((false, true), true) (show (-1 : ℤ) ≠ -2 from by decide)
      | ((true, false), true), _ =>
          other ((true, false), true) (show (-1 : ℤ) ≠ -2 from by decide)
      | ((true, true), false), _ =>
          other ((true, true), false) (show (-1 : ℤ) ≠ -2 from by decide)
      | ((true, true), true), _ =>
          other ((true, true), true) (show (0 : ℤ) ≠ -2 from by decide))

/-- In the positive `212 → 121` clip, the retained `110 → 101` entry is
unchanged by any degree-minus-one foam homotopy. -/
theorem positiveInv_sweep_retained_entry
    (f : (right (P := P) (k := k) true).complex ⟶ (left true).complex)
    (hf : Cx.Homotopic positiveInv f) :
    f.f (normalVertex false 2) (normalVertex true 2) = (positiveInvRetainedIso 2).hom :=
  let ⟨h⟩ := hf
  have he := congrArg (fun m : (right (P := P) (k := k) true).complex.X ⟶
    (left true).complex.X => m (normalVertex false 2) (normalVertex true 2)) h.eq
  (show f.f (normalVertex false 2) (normalVertex true 2) =
      positiveInv.f (normalVertex false 2) (normalVertex true 2) from by
    simpa only [Mat_.add_apply, source_homotopy_term_zero h,
      target_homotopy_term_zero h, add_zero, zero_add] using he.symm).trans
    (positiveInv_retained_iso_hom 2)

private theorem foam_identity_ne_zero [Nontrivial R] (X : FoamCat P k (Fin 3)) :
    𝟙 X ≠ 0 :=
  fun hz => one_ne_zero (by
    simpa only [FoamCat.id_val, FoamCat.zero_val, Web.proj, Matrix.diagonal_apply_eq,
      Web.chi_pos (show X.web.Adm (fun _ => false) from fun _ _ => rfl),
      Matrix.zero_apply] using
      congrArg (fun f : X ⟶ X => f.val (fun _ => false) (fun _ => false)) hz)

/-- No map homotopic to the positive Gaussian sweep clip is nondecreasing
for the external cohomological degree used in `positiveSweepExternalDegree`.
The fixed `110 → 101` entry drops from `0` to `-1`. This is an obstruction
for this grading, which must be translated to compare with MWW Lemma 3.12. -/
theorem positiveInv_sweep_no_homotopic_filtered [Nontrivial R]
    (f : (right (P := P) (k := k) true).complex ⟶ (left true).complex)
    (hf : Cx.Homotopic positiveInv f) :
    ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
      (positiveSweepExternalDegree true) f.f :=
  fun h =>
    have hne : f.f (normalVertex false 2) (normalVertex true 2) ≠ 0 :=
      fun hz => foam_identity_ne_zero _ ((positiveInvRetainedIso 2).hom_inv_id.symm.trans
        ((congrArg (fun g => g ≫ (positiveInvRetainedIso 2).inv)
          ((positiveInv_sweep_retained_entry f hf).symm.trans hz)).trans Limits.zero_comp))
    (show ¬ (0 : ℤ) ≤ -1 from by decide) (h _ _ hne)

end ExoticS4.Gl2.Tangle.ReidemeisterThree
