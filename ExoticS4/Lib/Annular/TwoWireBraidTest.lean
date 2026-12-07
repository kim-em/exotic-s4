module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoFoams

/-!
# A residual pure braid on the transported ends

The two positive crossings of a parallel full twist have trivial endpoint
permutation. In the bigon chart of the parallel RII movie, changing its second
crossing from negative to positive exchanges its two smoothings. We compute
a surviving degree −2 pigment state of this diagram. This tests what happens
if an endpoint transport is omitted in F 820–825, 1541–1543.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.TwoWireBraidTest

open CategoryTheory Gl2 Gl2.Tangle FoamCat
open scoped Web

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Switch the second crossing in the parallel RII chart. Its oriented
smoothing is unchanged, now at the target of a positive crossing (F 1280–1283). -/
def fullTwist : Diagram P k Bool :=
  Diagram.compose bigonPerm bigonEmb (.positive swapArcs false true Bool.false_ne_true)
    (.positive twoArcs false true Bool.false_ne_true)

local notation "K" => Diagram.complex (fullTwist (P := P) (k := k))

/-- Lowest cube vertex of the two positive crossings (F 1280–1283). -/
abbrev bottom : Bool × Bool := (false, false)
/-- The two pigments at both crossing sites in the parallel chart (F 1272–1283). -/
abbrev mixed : Bool ⊕ Bool → Bool := Sum.elim id id

private theorem mixed_adm : ((K).X.X bottom).web.Adm mixed :=
  (Web.bigonResolution_adm true false _).mpr ⟨rfl, rfl⟩

private theorem local_row (X : FoamCat P k Bool) (a b : X.E) (h : a ≠ b)
    (σ : X.E → Bool) (hs : σ a ≠ σ b) (j : Bool)
    (τ : ((X.posCrossing h).X.X j).E → Bool) :
    (((X.posCrossing h).d false j).val σ τ) = 0 := by
  classical
  cases j <;> first | rfl | exact (show (X.web.saddleMat P a b) σ τ = 0 from
    by simp [Web.saddleMat, Matrix.diagonal_apply, Web.chi, hs])

/-- At the bottom vertex both saddles see unequal pigments. The entire
outgoing row vanishes, including the signed second tensor differential
(F 1272–1283, 1541–1543). -/
theorem outgoing_zero (j : (K).X.ι) (τ : ((K).X.X j).E → Bool) :
    ((K).d bottom j).val mixed τ = 0 := by
  let A := (swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true
  let B := (twoArcs (P := P) (k := k)).posCrossing Bool.false_ne_true
  change ((bigon A B).d bottom j).val mixed τ = _
  rw [RII.bigon_d_apply, RII.tensor_d_apply]
  change (((K).X.X bottom).web.proj ⬝
    (Web.tmul (A.d false j.1).val (((𝟙 B.X : B.X ⟶ B.X) false j.2).val) +
      Web.tmul (A.sgn false j.1).val (B.d false j.2).val)) mixed τ = _
  rw [Web.proj, Matrix.diagonal_mul, Matrix.add_apply, Web.tmul_apply, Web.tmul_apply]
  rw [local_row (swapArcs (P := P) (k := k)) false true Bool.false_ne_true
        (mixed ∘ Sum.inl) Bool.false_ne_true,
      local_row (twoArcs (P := P) (k := k)) false true Bool.false_ne_true
        (mixed ∘ Sum.inr) Bool.false_ne_true, zero_mul, mul_zero, add_zero, mul_zero]

private def entry {X Y : FoamCat P k Bool} (σ : X.E → Bool) (τ : Y.E → Bool) :
    (X ⟶ Y) →+ R where
  toFun f := f.val σ τ
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem bottom_min (j : (K).X.ι) : -2 ≤ (K).deg j := by
  obtain ⟨a,b⟩ := j
  cases a <;> cases b <;> first | exact (le_refl (-2 : ℤ)) | exact (by decide : (-2 : ℤ) ≤ -1) |
    exact (by decide : (-2 : ℤ) ≤ 0)

/-- The diagonal mixed-colour coefficient survives foam homotopy. There is no
incoming degree −3 and the outgoing row vanishes (F 1272–1283, 1541–1543). -/
theorem bottom_invariant {f g : K ⟶ K} (H : Cx.Homotopic f g) :
    (f.f bottom bottom).val mixed mixed = (g.f bottom bottom).val mixed mixed := by
  have zeroH (j : (K).X.ι) : H.some.h bottom j = 0 := Classical.byContradiction fun hn =>
    (by have := bottom_min (P := P) (k := k) j; omega : (K).deg j ≠ (-2 : ℤ) + (-1))
      (H.some.deg bottom j hn)
  have eqv := congrArg (fun m : (K).X ⟶ (K).X => entry mixed mixed (m bottom bottom)) H.some.eq
  simpa only [Mat_.add_apply, map_add, Mat_.comp_apply, map_sum, zeroH, Limits.zero_comp,
    map_zero, Finset.sum_const_zero, zero_add, entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    comp_val, Matrix.mul_apply, outgoing_zero, zero_mul] using eqv

/-- No degree-preserving homotopy equivalence can remove the residual full
twist from a crossingless end. A missing return braid therefore survives even
the homotopy-category comparison (F 822–825, 1272–1283, 1541–1543). -/
theorem no_flat_reduction [Nontrivial R] (X : FoamCat P k Bool) :
    ¬ Nonempty (Cx.HEquiv K (Cx.single X 0)) := by
  rintro ⟨e⟩
  have vanishes (j : (Cx.single X 0).X.ι) : e.hom.f bottom j = 0 :=
    Classical.byContradiction fun hn => (by decide : (0 : ℤ) ≠ -2 + 0) (e.hom.deg bottom j hn)
  have obstruction := bottom_invariant e.hom_inv
  simp [Cx.comp_f, Mat_.comp_apply, vanishes, Cx.id_f, Mat_.id_apply_self, id_val,
    Web.proj, Web.chi_pos mixed_adm] at obstruction

end ExoticS4.Annular.TwoWireBraidTest
