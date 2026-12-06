/-
Two positive R3 cross-word differential comparisons (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveCoefficients
/-!
# The final positive R3 differential entries

Evaluate the actual reduced foams in common boundary-colour coordinates. The
`2 → 4` and `3 → 4` entries agree on both braid words. The other four supported
entries and the chain isomorphism remain separate obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem iso_transport_val {C : Type} {X Y U V : FoamCat P k C}
    (hX : X = U) (hY : Y = V) (f : X ⟶ Y) (σ : U.E → Bool) (τ : V.E → Bool) :
    ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) := by
  cases hX
  cases hY
  simp
  rfl

/-- Common subdivision cylinders evaluate an actual cube foam at its encoded states. -/
theorem normalVertex_transport_apply (w : Bool) (i j : Fin 5)
    (f : (word (P := P) (k := k) w true).complex.X.X (normalVertex w i) ⟶
      (word w true).complex.X.X (normalVertex w j)) (σ τ : Fin 3 → Bool) :
    ((normalVertexCylinder w i).hom ≫ f ≫ (normalVertexCylinder w j).inv).val σ τ =
      f.val (normalExpand w i σ ∘ cast (congrArg FoamCat.E (normal_vertex_obj w i)))
        (normalExpand w j τ ∘ cast (congrArg FoamCat.E (normal_vertex_obj w j))) := by
  simpa only [normalVertexCylinder, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Category.assoc] using
    (normalCylinder_transport_apply w i j (normalDegree i) (normalDegree j)
      ((eqToIso (normal_vertex_obj w i)).inv ≫ f ≫
        (eqToIso (normal_vertex_obj w j)).hom) σ τ).trans
      (iso_transport_val (normal_vertex_obj w i) (normal_vertex_obj w j) f _ _)

/-- The original cube entry in encoded common boundary colours. -/
theorem normalCube_transport_apply (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    ((normalVertexCylinder (P := P) (k := k) w i).hom ≫
      (word w true).complex.d (normalVertex w i) (normalVertex w j) ≫
      (normalVertexCylinder w j).inv).val σ τ =
      positiveCubeMatrix (P := P) (k := k) w (normalBits w i) (normalBits w j)
        (normalExpand w i σ) (normalExpand w j τ) :=
  normalVertex_transport_apply w i j _ σ τ

private theorem normalTail_degree (i : Fin 5) (h : 2 ≤ i) : -1 ≤ normalDegree i := by
  decide +revert

/-- A common positive cube vertex has the displayed homological degree. -/
theorem normalVertex_deg (w : Bool) (i : Fin 5) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w i) = normalDegree i :=
  (resolution_deg w true (normalBits w i).1.1 (normalBits w i).1.2
    (normalBits w i).2).trans (normalBits_degree w i)

/-- A retained source in degree at least minus one cannot enter the second pivot. -/
theorem positiveTail_secondTarget_zero (w : Bool) (i : Fin 5) (h : 2 ≤ i) :
    (word (P := P) (k := k) w true).complex.d (normalVertex w i)
      (vertex w true false true true) = 0 :=
  Classical.byContradiction fun hn =>
    (ne_of_lt (Int.lt_add_one_iff.mpr (normalTail_degree i h)))
      ((resolution_deg w true false true true).symm.trans
        (((word w true).complex.d_deg _ _ hn).trans
          (congrArg (fun n : ℤ => n + 1) (normalVertex_deg w i))))

/-- All retained rows of degree at least minus one carry no positive Schur correction. -/
theorem normalReducedDifferential_tail (w : Bool) (i j : Fin 5) (h : 2 ≤ i) :
    normalReducedDifferential (P := P) (k := k) w i j =
      (normalVertexCylinder w i).hom ≫
        (word w true).complex.d (normalVertex w i) (normalVertex w j) ≫
        (normalVertexCylinder w j).inv := by
  rw [normalReducedDifferential_unfold, positiveTail_secondTarget_zero w i h,
    Limits.zero_comp, sub_zero]

/-- An encoded boundary colouring is admissible in its actual ordinary resolution. -/
theorem normalExpand_adm (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    (normalResolution w i).Adm (normalExpand w i σ) := by
  simpa only [normal_resolution, Web.relabel_adm, ← normalExtended_eq] using
    normalExtended_adm w i σ 6

private theorem normalExpand_24_eq (w : Bool) (σ : Fin 3 → Bool) :
    normalExpand w 2 σ = normalExpand w 4 σ ↔ σ 1 = σ 2 := by
  simp only [normalExpand_eq]
  decide +revert

private theorem normalExpand_34_eq (w : Bool) (σ : Fin 3 → Bool) :
    normalExpand w 3 σ = normalExpand w 4 σ ↔ σ 0 = σ 2 := by
  simp only [normalExpand_eq]
  decide +revert

/-- The penultimate reduced edge has the common `1,2` saddle coefficient. -/
theorem normalReduced_24_coefficient (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 2 4).val σ σ =
      Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R) := by
  rw [normalReducedDifferential_tail w 2 4 (by decide), normalCube_transport_apply]
  cases w <;> norm_num [normalBits]
  all_goals first | rw [positiveCube_middle] | rw [positiveCube_last]
  all_goals simp only [↓reduceIte, Bool.not_true, Fin.isValue, id_eq,
    Matrix.diagonal_apply, normalExpand_24_eq]
  case false =>
    have ha : (resolution false false false true).Adm (normalExpand false 2 σ) :=
      normalExpand_adm false 2 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      lastArc, Web.chi]
  case true =>
    have ha : (resolution true false true false).Adm (normalExpand true 2 σ) :=
      normalExpand_adm true 2 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      middleArc, middleTwo, Web.chi]

/-- The other penultimate reduced edge has the common `0,2` saddle coefficient. -/
theorem normalReduced_34_coefficient (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 3 4).val σ σ =
      Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R) := by
  rw [normalReducedDifferential_tail w 3 4 (by decide), normalCube_transport_apply]
  cases w <;> norm_num [normalBits]
  all_goals first | rw [positiveCube_middle] | rw [positiveCube_last]
  all_goals simp only [↓reduceIte, Bool.not_true, Fin.isValue, id_eq,
    Matrix.diagonal_apply, normalExpand_34_eq]
  case false =>
    have ha : (resolution false false true false).Adm (normalExpand false 3 σ) :=
      normalExpand_adm false 3 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      middleArc, middleTwo, Web.chi]
  case true =>
    have ha : (resolution true false false true).Adm (normalExpand true 3 σ) :=
      normalExpand_adm true 3 σ
    split_ifs <;> simp_all [normalExpand_eq, normalColourLabels, normalArcNumber,
      lastArc, Web.chi]

/-- The actual `2 → 4` reduced foams agree between positive braid words. -/
theorem normalReduced_compare24 :
    normalReducedDifferential (P := P) (k := k) true 2 4 =
      normalReducedDifferential false 2 4 :=
  normalHom_ext fun σ => (normalReduced_24_coefficient true σ).trans
    (normalReduced_24_coefficient false σ).symm

/-- The actual `3 → 4` reduced foams agree between positive braid words. -/
theorem normalReduced_compare34 :
    normalReducedDifferential (P := P) (k := k) true 3 4 =
      normalReducedDifferential false 3 4 :=
  normalHom_ext fun σ => (normalReduced_34_coefficient true σ).trans
    (normalReduced_34_coefficient false σ).symm

end ExoticS4.Gl2.Tangle.ReidemeisterThree
