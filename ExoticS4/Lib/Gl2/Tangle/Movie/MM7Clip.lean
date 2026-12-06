/- Algebraic MM7 clip (Bar-Natan Figure 12 l.1298–1319; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Entries

/-!
# The overlapping MM7 chain clip

The returning-arc and nested-curl recuts are computed finite cylinders. The maps
below use the two actual R1 insertions and the retained-cut R2 removal, with the
necessary quantum offset +1. Actual framed planar paths realizing these recuts
remain the independent `RecutRealization` obligation for the geometric worker.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace ExoticS4.Gl2.Tangle.MovieMove.MM7
open CategoryTheory MovieTool
open scoped Web
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The second actual R1 insertion in the returning-arc exterior. -/
def secondInsertion :
    (FoamCat.shiftCx 1).obj
      ((MM7Recut.secondExterior (P := P) (k := k)).plug
        ReidemeisterDiagram.negativeStrand).complex ⟶
    (FoamCat.shiftCx 1).obj
      ((MM7Recut.secondExterior (P := P) (k := k)).plug
        ReidemeisterDiagram.negativeCurl).complex :=
  (FoamCat.shiftCx 1).map (MM7Recut.secondExterior.map
    (X := ReidemeisterDiagram.negativeStrand) (Y := ReidemeisterDiagram.negativeCurl)
    FoamCat.negativeCurlInclusion)

/-- The actual R2 removal in the retained-left-cut exterior. -/
def finalRemoval :
    (FoamCat.shiftCx 1).obj (Bent.bigon (P := P) (k := k) false false).complex ⟶
    (FoamCat.shiftCx 1).obj
      ((Bent.exterior false : DiagramContext P k Bool Unit).plug
        ReidemeisterDiagram.r2Strands).complex :=
  (FoamCat.shiftCx 1).map ((Bent.exterior false).map
    (X := ReidemeisterDiagram.antiparallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    FoamCat.RII.antiparallelProjection)

/-- Actual two-curl insertion followed by removal of the overlapping bent R2 pair. -/
def moving : (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex ⟶
    ReidemeisterDiagram.positiveStrand.complex :=
  FoamCat.positiveCurlInclusion ≫ MM7Recut.e1.iso.hom ≫
    (FoamCat.shiftCx 1).map
      (MM7Recut.secondExterior.map
        (X := ReidemeisterDiagram.negativeStrand) (Y := ReidemeisterDiagram.negativeCurl)
        FoamCat.negativeCurlInclusion) ≫
    (MM7Recut.e2.offset 1).iso.hom ≫
    (FoamCat.shiftCx 1).map
      ((Bent.exterior false).map
        (X := ReidemeisterDiagram.antiparallelBigon) (Y := ReidemeisterDiagram.r2Strands)
        FoamCat.RII.antiparallelProjection) ≫
    MM7Recut.e3.hom

/-- Both pigments are tested at the exact shifted initial strand. -/
def coefficient (s : Bool) : R :=
  FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
    (moving (P := P) (k := k))

/-- The placed negative cup has one surviving four-arc state. -/
theorem secondInsertion_entry (s t : Bool) (υ : Bool ⊕ Bool → Bool) :
    (((secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val)
      (MM7Recut.extendReturning (MM7Recut.curlState s t)) υ =
      Web.chi (υ = MM7Recut.nestedState s t) * (P.r (!t) : R) := by
  dsimp [secondInsertion, FoamCat.shiftCx, Cx.map, CategoryTheory.Functor.mapMat_,
    MM7Recut.secondExterior, DiagramContext.map, Pairing.tensorMap, Pairing.matMap,
    FoamCat.negativeCurlInclusion, Diagram.complex, FoamCat.posCrossing,
    Cx.twoTerm, Cx.twoTermX]
  simp only [Mat_.id_apply_self]
  change ((MM7Recut.secondWeb true).proj ⬝ Web.tmul
    ((FoamCat.twoArcs (P := P) (k := k)).surgery false true).web.proj
    (FoamCat.negativeCurlInclusionFoam (P := P) (k := k)).val)
    (MM7Recut.extendReturning (MM7Recut.curlState s t)) υ = _
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
  erw [MM7Recut.negativeInsertion_val]
  erw [MM7Recut.extendReturning_adm]
  simp [MM7Recut.firstWeb, Web.reindex, Web.smoothing, Web.Adm,
    FoamCat.twoArcs, FoamCat.surgery, FoamCat.curlEmb, MM7Recut.extendReturning,
    MM7Recut.curlState, MM7Recut.nestedState, Web.chi, funext_iff,
    Function.comp_def, Sum.forall, eq_comm]
  split_ifs <;> simp_all

/-- The placed R2 correction retains its computed coefficient after the common shift. -/
theorem finalRemoval_entry (s t : Bool) :
    (((finalRemoval (P := P) (k := k)).f (true, false) ()).val)
      (MM7Recut.nestedState s t) (fun _ => s) =
      Web.chi (s = !t) * (((P.r t)⁻¹ : Rˣ) : R) * (P.r s : R) := by
  change ((Bent.resolution false true false).proj ⬝
    ((FoamCat.RII.antiparallelProjection (P := P) (k := k)).f (true, false) ()).val)
    (MM7Recut.nestedState s t) (fun _ => s) = _
  simp only [Web.proj, Matrix.diagonal_mul]
  erw [MM7Recut.r2Projection_entry]
  simp [Bent.resolution_left_adm, MM7Recut.nestedState, Web.chi]

private theorem identify_val_target {E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web Unit E} {n : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k Unit) = ⟨E, W', n⟩) :
    (eqToHom h).val = W'.proj := by
  cases h
  rfl

/-- The middle cylinder is exactly the state projector at the existing bent vertex. -/
theorem middleRecut_val :
    (((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val =
      (Bent.resolution false true false).proj := by
  change (eqToHom (MM7Recut.e2_vertex (P := P) (k := k) true false)).val = _
  exact identify_val_target _

private theorem eqToHom_f {C : Type} {K L : Cx (FoamCat P k C)} (h : K = L) :
    (eqToHom h).f = eqToHom (congrArg Cx.X h) := by
  cases h
  rfl

private theorem e3_f : (MM7Recut.e3 (P := P) (k := k)).hom.f =
    𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex.X :=
  eqToHom_f MM7Recut.final_complex

private theorem recut_row {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) (Z : FoamCat P k C)
    (f : ∀ j, L.X.X j ⟶ Z) :
    (∑ j, r.iso.hom.f i j ≫ f j) = (r.term i).iso.hom ≫ f (r.vertex i) :=
  r.matrix_comp (M := ⟨Unit, fun _ => Z⟩) (fun j _ => f j) i ()

omit [Invertible (2 : R)] in
private theorem matrix_mul_row {I J H : Type} [Fintype J]
    (A : I → J → R) (M : J → H → R) (i : I) (j₀ : J) (h : H) (c : R)
    (ha : ∀ j, A i j = Web.chi (j = j₀) * c) :
    (A ⬝ M) i h = c * M j₀ h := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
  · simp [ha, Web.chi]
  · intro j _ hj
    simp [ha, Web.chi, hj]
  · simp

/-- The composed recut/negative-cup/R2 suffix at both independent circle pigments. -/
theorem suffix_entry (s t : Bool) :
    ((MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((finalRemoval (P := P) (k := k)).f (true, false) ()).val)))
      (MM7Recut.curlState s t) (fun _ => s) =
      (P.r (!t) : R) * (Web.chi (s = !t) * (((P.r t)⁻¹ : Rˣ) : R) * (P.r s : R)) := by
  rw [middleRecut_val]
  let b : (Bool → Bool) → (Bool ⊕ Bool → Bool) → R :=
    (MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val
  let c : (Bool ⊕ Bool → Bool) → (Bool ⊕ Bool → Bool) → R :=
    ((secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val
  let e : (Bool ⊕ Bool → Bool) → (Bool → Bool) → R :=
    ((finalRemoval (P := P) (k := k)).f (true, false) ()).val
  change (b ⬝ (c ⬝ ((Bent.resolution false true false).proj ⬝ e)))
    (MM7Recut.curlState s t) (fun _ => s) = _
  have hb (υ : Bool ⊕ Bool → Bool) :
      b (MM7Recut.curlState s t) υ =
        Web.chi (υ = MM7Recut.extendReturning (MM7Recut.curlState s t)) * (1 : R) := by
    change (MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val _ _ = _
    erw [MM7Recut.e1Term_true_val]
    simp [MM7Recut.firstWeb, Web.reindex, Web.smoothing, Web.Adm, Web.chi]
  have hc (υ : Bool ⊕ Bool → Bool) :
      c (MM7Recut.extendReturning (MM7Recut.curlState s t)) υ =
        Web.chi (υ = MM7Recut.nestedState s t) * (P.r (!t) : R) :=
    secondInsertion_entry (P := P) (k := k) s t υ
  have he : e (MM7Recut.nestedState s t) (fun _ => s) =
      Web.chi (s = !t) * (((P.r t)⁻¹ : Rˣ) : R) * (P.r s : R) :=
    finalRemoval_entry (P := P) (k := k) s t
  erw [matrix_mul_row b (c ⬝ ((Bent.resolution false true false).proj ⬝ e))
    (MM7Recut.curlState s t) (MM7Recut.extendReturning (MM7Recut.curlState s t))
    (fun _ => s) 1 hb]
  erw [matrix_mul_row c ((Bent.resolution false true false).proj ⬝ e)
    (MM7Recut.extendReturning (MM7Recut.curlState s t)) (MM7Recut.nestedState s t)
    (fun _ => s) (P.r (!t) : R) hc]
  simp only [one_mul, Web.proj, Matrix.diagonal_mul, he]
  erw [Matrix.diagonal_mul, he]
  simp [Bent.resolution_left_adm, MM7Recut.nestedState, Web.chi]

private theorem secondInsertion_zero_true :
    (secondInsertion (P := P) (k := k)).f (true, ()) (true, true) = 0 := by
  dsimp [secondInsertion, Cx.map, FoamCat.shiftCx, CategoryTheory.Functor.mapMat_,
    MM7Recut.secondExterior, DiagramContext.map, Pairing.tensorMap, Pairing.matMap,
    FoamCat.negativeCurlInclusion]
  simp only [Pairing.map_zero_right, CategoryTheory.Functor.map_zero]

private theorem secondInsertion_zero_left (v : Bool) :
    (secondInsertion (P := P) (k := k)).f (true, ()) (false, v) = 0 := by
  dsimp [secondInsertion, Cx.map, FoamCat.shiftCx, CategoryTheory.Functor.mapMat_,
    MM7Recut.secondExterior, DiagramContext.map, Pairing.tensorMap, Pairing.matMap,
    Diagram.complex, FoamCat.posCrossing, Cx.twoTerm, Cx.twoTermX]
  simp [Mat_.id_apply, Pairing.map_zero_left, CategoryTheory.Functor.map_zero]

/-- The finite five-block matrix obtained from the actual overlapping clip. -/
def clipMatrix : (Bool → Bool) → (Bool → Bool) → R :=
  (FoamCat.positiveCurlInclusionFoam (P := P) (k := k)).val ⬝
    ((MM7Recut.e1Term (P := P) (k := k) true).iso.hom.val ⬝
      (((secondInsertion (P := P) (k := k)).f (true, ()) (true, false)).val ⬝
        ((((MM7Recut.e2 (P := P) (k := k)).offset 1).term (true, false)).iso.hom.val ⬝
          ((finalRemoval (P := P) (k := k)).f (true, false) ()).val)))

/-- Resolve the actual chain composite into its unique nonzero cube path. -/
theorem moving_val (σ τ : Bool → Bool) :
    ((moving (P := P) (k := k)).f () ()).val σ τ =
      clipMatrix (P := P) (k := k) σ τ := by
  unfold moving
  simp only [FoamCat.movieCoefficient, Cx.comp_f, Mat_.comp_apply]
  simp only [recut_row]
  simp only [FoamCat.positiveCurlInclusion, Fintype.sum_bool, Limits.zero_comp,
    zero_add, MM7Recut.e1, MM7Recut.secondVertex, Equiv.coe_fn_mk]
  erw [Fintype.sum_bool]
  dsimp only
  simp only [Limits.zero_comp, add_zero]
  dsimp [MM7Recut.secondExterior, DiagramContext.map, FoamCat.shiftCx, Cx.map,
    CategoryTheory.Functor.mapMat_, Pairing.tensorMap, Pairing.matMap,
    CubeRecut.offset, MM7Recut.e2]
  change ((FoamCat.positiveCurlInclusionFoam (P := P) (k := k) ≫
    (MM7Recut.e1Term (P := P) (k := k) true).iso.hom ≫ ∑ p : Bool × Bool,
      (secondInsertion (P := P) (k := k)).f (true, ()) p ≫
      (((MM7Recut.e2 (P := P) (k := k)).offset 1).term p).iso.hom ≫ ∑ j : Unit,
      (finalRemoval (P := P) (k := k)).f p j ≫ (MM7Recut.e3 (P := P) (k := k)).hom.f j ()).val
        σ τ) = clipMatrix (P := P) (k := k) σ τ
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
  erw [secondInsertion_zero_true (P := P) (k := k),
    secondInsertion_zero_left (P := P) (k := k) true,
    secondInsertion_zero_left (P := P) (k := k) false]
  simp only [Limits.zero_comp, zero_add, add_zero]
  simp only [e3_f, Mat_.id_apply_self, Category.comp_id]
  erw [Category.comp_id]
  rfl

end ExoticS4.Gl2.Tangle.MovieMove.MM7
