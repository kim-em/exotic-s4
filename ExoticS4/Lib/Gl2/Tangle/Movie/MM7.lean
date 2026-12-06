/- The raw MM7 coefficient sign (Bar-Natan Figure 12 l.1298–1319; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Clip

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace ExoticS4.Gl2.Tangle.MovieMove.MM7
open CategoryTheory MovieTool
open scoped Web
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem positive_boundary_zero (s t u : Bool) (h : t ≠ s) :
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
      (fun _ => s) (MM7Recut.curlState t u) = 0 := by
  by_contra hn
  have hb : s = t := congrFun
    ((FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).property.supported
      (fun _ => s) (MM7Recut.curlState t u) hn).2.2.1 ()
  exact h hb.symm

private theorem sum_bool_states {M : Type} [AddCommMonoid M]
    (f : (Bool → Bool) → M) :
    (∑ σ, f σ) = ∑ a : Bool, ∑ b : Bool, f (MM7Recut.curlState a b) :=
  (((Equiv.boolArrowEquivProd Bool).symm.sum_comp f).symm.trans
    (Fintype.sum_prod_type _))

omit [Invertible (2 : R)] in
private theorem pigment_ratio (s : Bool) :
    (P.r s : R) ^ 2 * (((P.r (!s))⁻¹ : Rˣ) : R) ^ 2 = -1 := by
  have hs : (P.r s : R) ^ 2 = -(P.r (!s) : R) ^ 2 := by
    simpa only [Bool.not_not] using P.sq_not (!s)
  rw [hs, neg_mul, ← mul_pow, Units.mul_inv, one_pow]

/-- The actual composite tests to minus one on both pigments. -/
theorem coefficient_neg_one (s : Bool) : coefficient (P := P) (k := k) s = -1 := by
  change ((moving (P := P) (k := k)).f () ()).val (fun _ => s) (fun _ => s) = -1
  erw [moving_val]
  let a : (Bool → Bool) → (Bool → Bool) → R :=
    (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val
  let q : (Bool → Bool) → (Bool → Bool) → R :=
    (MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((finalRemoval (P := P) (k := k)).f (true, false) ()).val))
  change (a ⬝ q) (fun _ => s) (fun _ => s) = -1
  have ha (u v : Bool) : a (fun _ => u) (MM7Recut.curlState u v) =
      (((P.r v)⁻¹ : Rˣ) : R) :=
    MM7Recut.positiveInsertion_entry (P := P) (k := k) u v
  have hz (u v w : Bool) (h : v ≠ u) : a (fun _ => u) (MM7Recut.curlState v w) = 0 :=
    positive_boundary_zero (P := P) (k := k) u v w h
  have hq (u v : Bool) : q (MM7Recut.curlState u v) (fun _ => u) =
      (P.r (!v) : R) * (Web.chi (u = !v) * (((P.r v)⁻¹ : Rˣ) : R) * (P.r u : R)) :=
    suffix_entry (P := P) (k := k) u v
  erw [Matrix.mul_apply, sum_bool_states]
  cases s <;> simp [Fintype.sum_bool, ha, hz, hq, Web.chi]
  case false =>
    convert (show (P.r false : R) ^ 2 * (((P.r true)⁻¹ : Rˣ) : R) ^ 2 = -1 from
      pigment_ratio (P := P) false) using 1 <;> ring
  case true =>
    convert (show (P.r true : R) ^ 2 * (((P.r false)⁻¹ : Rˣ) : R) ^ 2 = -1 from
      pigment_ratio (P := P) true) using 1 <;> ring

private theorem shifted_strand_ext
    {f g : (FoamCat.curlStrand (P := P) (k := k)).shiftBy 1 ⟶
      FoamCat.curlStrand.shiftBy 1}
    (h : ∀ s : Bool, f.val (fun _ => s) (fun _ => s) =
      g.val (fun _ => s) (fun _ => s)) : f = g := by
  let f₀ : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand :=
    FoamCat.homMk f.val (f.property.of_eq ((sub_self _).trans (sub_self _).symm))
  let g₀ : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand :=
    FoamCat.homMk g.val (g.property.of_eq ((sub_self _).trans (sub_self _).symm))
  have hh := Bent.strand_hom_ext (P := P) (k := k) (f := f₀) (g := g₀) h
  exact FoamCat.hom_ext (congrArg Subtype.val hh)

private theorem minus_identity_coefficient (s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (Cx.smulMap (-1 : k)
        (𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex)) = -1 := by
  have hi := FoamCat.movieCoefficient_identity
    ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0 (fun _ => s)
    ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => s)).mpr rfl)
  erw [FoamCat.movieCoefficient_smul, hi]
  simp

/-- The complete two-entry strand test identifies the actual raw clip as minus identity.
This is a normalization obstruction, not a positive MM7 movie certificate. -/
theorem moving_eq_minus_identity : moving (P := P) (k := k) =
    Cx.smulMap (-1 : k) (𝟙 ReidemeisterDiagram.positiveStrand.complex) := by
  apply Cx.single_entry_ext
  apply shifted_strand_ext
  intro s
  exact (coefficient_neg_one (P := P) (k := k) s).trans
    (minus_identity_coefficient (P := P) (k := k) s).symm

/-- In a nontrivial coefficient ring with invertible two, the raw entry is not +1. -/
theorem coefficient_ne_one [Nontrivial R] (s : Bool) :
    coefficient (P := P) (k := k) s ≠ 1 := by
  rw [coefficient_neg_one]
  intro h
  have hz : (2 : R) = 0 := by linear_combination -h
  exact (isUnit_of_invertible (2 : R)).ne_zero hz

/-- This raw candidate is not a positive movie comparison, even up to chain homotopy. -/
theorem not_homotopic_identity [Nontrivial R] :
    ¬ Cx.Homotopic (moving (P := P) (k := k))
      (𝟙 ReidemeisterDiagram.positiveStrand.complex) := by
  intro h
  have hm : moving (P := P) (k := k) =
      𝟙 ReidemeisterDiagram.positiveStrand.complex := Cx.single_homotopic_eq h
  apply coefficient_ne_one (P := P) (k := k) false
  unfold coefficient
  rw [hm]
  exact FoamCat.movieCoefficient_identity
    ((FoamCat.curlStrand (P := P) (k := k)).shiftBy 1) 0 (fun _ => false)
    ((FoamCat.curlStrand_adm (P := P) (k := k) (fun _ => false)).mpr rfl)

/-- Any independent normalization phase is visible in the actual composite test. -/
theorem phased_coefficient (c : k) (s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (Cx.smulMap c (moving (P := P) (k := k))) = -(algebraMap k R c) := by
  erw [FoamCat.movieCoefficient_smul,
    show FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (moving (P := P) (k := k)) = -1 from coefficient_neg_one (P := P) (k := k) s]
  ring

/-- The geometric/oriented normalization must independently provide this phase.
This theorem proves necessity; it does not assert that such a geometric dictionary exists. -/
theorem required_phase (c : k) (s : Bool)
    (h : FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      (Cx.smulMap c (moving (P := P) (k := k))) = 1) : algebraMap k R c = -1 :=
  neg_eq_iff_eq_neg.mp ((phased_coefficient (P := P) (k := k) c s).symm.trans h)


end ExoticS4.Gl2.Tangle.MovieMove.MM7
