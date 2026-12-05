/-
Concrete Gaussian pivots for the R3 cubes (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeDelooping
public import ExoticS4.Lib.Gl2.Tangle.Reflection
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoFoams

/-!
# The R3 Gaussian pivot matrices

The circle vertex is `010` in the positive cube and `101` in the negative cube.
All pivot maps below use the actual cube differential and the named circle
projection or inclusion, with the Koszul signs of F l.1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open Equiv CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The positive first pivot, from `000` to the undotted-cap summand of `010`. -/
def positiveFirstPivot (leftWord : Bool) :
    (word (P := P) (k := k) leftWord true).complex.X.X
      (vertex leftWord true false false false) ⟶
    (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  (word leftWord true).complex.d (vertex leftWord true false false false)
      (vertex leftWord true false true false) ≫
    (circleVertexDelooping leftWord true).hom PUnit.unit true

/-- The two active middle arcs in a nine-arc cube. -/
def middleArc (leftWord : Bool) : Arcs := .inl (.inr (if leftWord then 1 else 0))

/-- The other active middle arc. -/
def middleTwo : Arcs := .inl (.inr 2)

/-- The actual signed differential of a stacked pair, before expanding tensor entries. -/
theorem stack_d_apply (D E : Diagram P k (Fin 3))
    (p q : D.complex.X.ι × E.complex.X.ι) :
    (stack D E).complex.d p q = (FoamCat.reindex stackingBoundary).map
      ((FoamCat.reglue (sumComm (Fin 3) (Fin 3))).map
        ((FoamCat.tensor.tensor D.complex E.complex).d p q)) := rfl

/-- The two contributions to a tensor differential, with its original sign operator. -/
theorem tensor_d_apply (K L : Cx (FoamCat P k (Fin 3)))
    (p q : K.X.ι × L.X.ι) :
    (FoamCat.tensor.tensor K L).d p q =
      FoamCat.tensor.map (K.d p.1 q.1) ((𝟙 L.X : L.X ⟶ L.X) p.2 q.2) +
      FoamCat.tensor.map (K.sgn p.1 q.1) (L.d p.2 q.2) := rfl

/-- The middle-edge matrix, using the common nine-arc type on either word. -/
def positiveFirstEdgeMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Arcs → Bool) R :=
  match leftWord with
  | false => ((word (P := P) (k := k) false true).complex.d
      (vertex false true false false false) (vertex false true false true false)).val
  | true => ((word (P := P) (k := k) true true).complex.d
      (vertex true true false false false) (vertex true true false true false)).val

/-- No differential at a crossing begins and ends at the same cube vertex. -/
theorem first_d_self (positive : Bool) (i : (first (P := P) (k := k) positive).complex.X.ι) :
    (first (P := P) (k := k) positive).complex.d i i = 0 := by
  cases positive <;> cases i <;> rfl

/-- The same diagonal vanishing at the second crossing. -/
theorem second_d_self (positive : Bool) (i : (second (P := P) (k := k) positive).complex.X.ι) :
    (second (P := P) (k := k) positive).complex.d i i = 0 := by
  cases positive <;> cases i <;> rfl

/-- The degree-minus-one vertex contributes a negative sign on the next factor. -/
theorem first_positive_sgn :
    (first (P := P) (k := k) true).complex.sgn false false =
      -𝟙 ((first (P := P) (k := k) true).complex.X.X false) := by
  change (-1 : ℤ).negOnePow • ((𝟙 (first (P := P) (k := k) true).complex.X) false false) = _
  simp [Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

/-- The degree-minus-one vertex contributes a negative sign on the next factor. -/
theorem second_positive_sgn :
    (second (P := P) (k := k) true).complex.sgn false false =
      -𝟙 ((second (P := P) (k := k) true).complex.X.X false) := by
  change (-1 : ℤ).negOnePow • ((𝟙 (second (P := P) (k := k) true).complex.X) false false) = _
  simp [Mat_.id_apply_self, Int.negOnePow_neg, Units.smul_def]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every colouring is admissible on a fully cut smoothing. -/
theorem smoothing_adm (leftWord turnback : Bool) (σ : Fin 3 → Bool) :
    (smoothing leftWord turnback).Adm σ :=
  fun p hp => (hp ⟨p, rfl⟩).elim

/-- A stacked state restricts to a state of its upper input. -/
theorem stackWeb_adm_left {E F : Type} {W : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb W V).Adm σ) : W.Adm (σ ∘ Sum.inl) :=
  (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp h).1)).1

/-- The signed middle saddle in the all-positive cube. -/
theorem positive_first_edge_val (leftWord : Bool) :
    positiveFirstEdgeMatrix (P := P) (k := k) leftWord =
        -Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution leftWord true true true).Adm σ ∧
            σ (middleArc leftWord) = σ middleTwo) * (P.r (σ (middleArc leftWord)) : R)) := by
  cases leftWord <;>
    simp only [positiveFirstEdgeMatrix, word, vertex, cond, left, right,
      stack_d_apply, tensor_d_apply]
  all_goals simp only [first_d_self, second_d_self, Pairing.map_zero_left,
    Pairing.map_zero_right, zero_add, add_zero, Mat_.id_apply_self,
    first_positive_sgn, second_positive_sgn,
    Pairing.map_neg_left, Functor.map_neg, FoamCat.neg_val]
  all_goals simp only [FoamCat.reindex, FoamCat.reglue, FoamCat.tensor,
    FoamCat.tensorHom, FoamCat.id_val]
  case false =>
    change -((resolution false true true true).proj ⬝
      Web.tmul ((stackWeb (smoothing false true) (smoothing true true)).proj ⬝
        Web.tmul (smoothing false true).proj ((smoothing true true).saddleMat P 0 2))
        (smoothing false true).proj) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution false true true true).Adm σ
    · have hs : (stackWeb (smoothing false true) (smoothing true true)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, middleArc, middleTwo]
    · simp [Web.chi, h]
  case true =>
    change -((resolution true true true true).proj ⬝
      Web.tmul ((stackWeb (smoothing true true) (smoothing false true)).proj ⬝
        Web.tmul (smoothing true true).proj ((smoothing false true).saddleMat P 1 2))
        (smoothing true true).proj) = _
    simp only [Web.proj, Web.saddleMat, FoamCat.RII.tmul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext σ
    by_cases h : (resolution true true true true).Adm σ
    · have hs : (stackWeb (smoothing true true) (smoothing false true)).Adm
          (σ ∘ Sum.inl) := stackWeb_adm_left h
      simp [Web.chi, h, hs, smoothing_adm, middleArc, middleTwo]
    · simp [Web.chi, h]

/-- Extend the turnback and circle colours across the actual nine-arc circle vertex. -/
def circleExpand (leftWord : Bool) (σ : Option (Fin 3) → Bool) : Arcs → Bool
  | .inl (.inl c) => if c = 2 then σ none else σ (some c)
  | .inl (.inr c) => if c = (if leftWord then 1 else 0) then σ (some c) else σ none
  | .inr c => if c = 2 then σ (some c)
      else if c = (if leftWord then 1 else 0) then σ (some c) else σ none

/-- Restrict a nine-arc state to the outgoing ends. -/
def boundary (σ : Arcs → Bool) (c : Fin 3) : Bool :=
  σ (if c = 2 then .inr c else .inl (.inl c))

/-- Decode the distinguished circle and the three outgoing ends. -/
def circleDecode (σ : Arcs → Bool) : Option (Fin 3) → Bool :=
  Web.extend (σ (.inl (.inl 2))) (boundary σ)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Encoding retains all four independent colours. -/
theorem circleDecode_expand (leftWord : Bool) (σ : Option (Fin 3) → Bool) :
    circleDecode (circleExpand leftWord σ) = σ := by
  funext p
  cases p with
  | none => rfl
  | some c => fin_cases c <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Admissible circle states are precisely the four-colour encodings above. -/
theorem circle_adm_iff (leftWord : Bool) (σ : Arcs → Bool) :
    (resolution leftWord true false true).Adm σ ↔
      σ = circleExpand leftWord (circleDecode σ) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, funext_iff,
      Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, circleExpand,
      circleDecode, boundary, Web.extend, successor, smoothing, Equiv.swap_apply_def]
  all_goals grind

private theorem comp_webEqHom_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom h).val =
      f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem eqToHom_sameArcs_val {C : Type} {X : FoamCat P k C}
    {V : Web C X.E} (h : X = ⟨X.E, V, X.shift⟩) :
    (eqToHom h).val = X.web.proj := by
  cases X
  cases h
  rfl

/-- The intermediate state after the five specified subdivision cylinders. -/
def circleExtended (leftWord : Bool) (σ : Option (Fin 3) → Bool) : SubdividedArcs → Bool :=
  let σ₁ := Web.extend (σ none) σ
  let σ₂ := Web.extend (σ₁ none) σ₁
  let σ₃ := Web.extend (σ₂ none) σ₂
  let a := some (some (some (some (if leftWord then 1 else 0))))
  let σ₄ := Web.extend (σ₃ a) σ₃
  Web.extend (σ₄ none) σ₄

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The subdivision colours give the explicit nine-arc encoding after relabelling. -/
theorem circleExtended_eq (leftWord : Bool) (σ : Option (Fin 3) → Bool) :
    circleExtended leftWord σ = circleExpand leftWord σ ∘ circleArcEquiv leftWord := by
  decide +revert

private theorem extend_some {E : Type} (b : Bool) (σ : E → Bool) (p : E) :
    Web.extend b σ (some p) = σ p := rfl

private theorem transpose_trans {C : Type} {X Y Z : FoamCat P k C}
    {e : X ≅ Y} {f : Y ≅ Z}
    (he : e.inv.val = e.hom.val.transpose) (hf : f.inv.val = f.hom.val.transpose) :
    (e ≪≫ f).inv.val = (e ≪≫ f).hom.val.transpose := by
  simp only [Iso.trans_inv, Iso.trans_hom, FoamCat.comp_val, Matrix.transpose_mul, he, hf]

private theorem transpose_webEqIso {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩) :
    (eqToIso h).inv.val = (eqToIso h).hom.val.transpose := by
  cases h
  exact (Matrix.diagonal_transpose _).symm

/-- The actual subdivision cylinder has coefficient one on its encoded state. -/
theorem circleCylinder_hom_apply (leftWord : Bool) (n : ℤ)
    (σ : Option (Fin 3) → Bool) (τ : Arcs → Bool) :
    (circleCylinder (P := P) (k := k) leftWord n).hom.val σ τ =
      Web.chi (τ = circleExpand leftWord σ) := by
  simp only [circleCylinder, Iso.trans_hom, eqToIso.hom, ← Category.assoc, comp_webEqHom_val]
  simp only [FoamCat.comp_val, FoamCat.subdivisionIso, FoamCat.relabelIso,
    FoamCat.homMk_val, Matrix.mul_assoc, Web.insertMat_mul_apply]
  simp only [FoamCat.subdivide, circleBase, Web.relabelMat, Web.subdivide_adm,
    Web.addCircle_adm, Web.extend_comp_some, Web.extend_none, extend_some,
    smoothing_adm, true_and, and_true, eq_self, Web.chi_pos trivial, one_mul]
  change Web.chi (τ ∘ circleArcEquiv leftWord = circleExtended leftWord σ) = _
  rw [circleExtended_eq]
  exact Web.chi_congr (circleArcEquiv leftWord).surjective.injective_comp_right.eq_iff

/-- Reversing the circle cylinder transposes its coefficient-one matrix. -/
theorem circleCylinder_inv_val (leftWord : Bool) (n : ℤ) :
    (circleCylinder (P := P) (k := k) leftWord n).inv.val =
      (circleCylinder leftWord n).hom.val.transpose := by
  unfold circleCylinder
  repeat' apply transpose_trans
  all_goals first | rfl | exact transpose_webEqIso n _

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every four-colour encoding is a state of the circle resolution. -/
theorem circleExpand_adm (leftWord : Bool) (σ : Option (Fin 3) → Bool) :
    (resolution leftWord true false true).Adm (circleExpand leftWord σ) := by
  rw [circle_adm_iff, circleDecode_expand]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- An encoded state is characterized by admissibility and its decoded colours. -/
theorem eq_circleExpand_iff (leftWord : Bool) (σ : Arcs → Bool)
    (τ : Option (Fin 3) → Bool) :
    σ = circleExpand leftWord τ ↔
      (resolution leftWord true false true).Adm σ ∧ circleDecode σ = τ :=
  ⟨fun h => ⟨h ▸ circleExpand_adm leftWord τ,
      (congrArg circleDecode h).trans (circleDecode_expand leftWord τ)⟩,
    fun h => (circle_adm_iff leftWord σ).mp h.1 |>.trans (congrArg (circleExpand leftWord) h.2)⟩

/-- The inverse cylinder is supported at the uniquely decoded four-colour state. -/
theorem circleCylinder_inv_apply (leftWord : Bool) (n : ℤ)
    (σ : Arcs → Bool) (τ : Option (Fin 3) → Bool) :
    (circleCylinder (P := P) (k := k) leftWord n).inv.val σ τ =
      Web.chi ((resolution leftWord true false true).Adm σ ∧ circleDecode σ = τ) := by
  rw [circleCylinder_inv_val, Matrix.transpose_apply, circleCylinder_hom_apply,
    eq_circleExpand_iff]

/-- The undotted circle projection in the nine-arc presentation. -/
def circleProjection (leftWord : Bool) (n : ℤ) :
    (⟨Arcs, resolution leftWord true false true, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, smoothing leftWord true, n⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  (circleCylinder leftWord n).inv ≫
    (⟨Fin 3, smoothing leftWord true, n⟩ : FoamCat P k (Fin 3)).circleCap

/-- The cap coefficient retains the circle-colour inverse and the outgoing colours. -/
theorem circleProjection_apply (leftWord : Bool) (n : ℤ)
    (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    (circleProjection (P := P) (k := k) leftWord n).val σ τ =
      Web.chi ((resolution leftWord true false true).Adm σ ∧ boundary σ = τ) *
        (((P.r (σ (.inl (.inl 2))))⁻¹ : Rˣ) : R) := by
  simp only [circleProjection, FoamCat.comp_val, Matrix.mul_apply]
  erw [Finset.sum_eq_single (circleDecode σ)]
  · simp only [circleCylinder_inv_apply, FoamCat.circleCap, FoamCat.homMk_val,
      Web.deathMat, smoothing_adm, true_and, eq_self, and_true]
    simp only [circleDecode, Web.extend_comp_some, Web.extend_none, ← mul_assoc,
      Web.chi_mul_chi]
  · intro b _ hb
    simp [circleCylinder_inv_apply, Web.chi, Ne.symm hb]
  · simp

/-- The `true` delooping component is the named undotted circle projection. -/
theorem circleVertexDelooping_cap (leftWord positive : Bool) :
    (circleVertexDelooping (P := P) (k := k) leftWord positive).hom PUnit.unit true =
      eqToHom (circle_vertex_obj leftWord positive) ≫
        circleProjection leftWord (if positive then -2 else 2) := by
  simp [circleVertexDelooping, circleDelooping, circleProjection, Iso.trans_hom,
    Mat_.comp_apply, Mat_.embedding, FoamCat.delooping]

/-- The positive first pivot on the common nine-arc colouring type. -/
def positiveFirstMatrix (leftWord : Bool) : Matrix (Arcs → Bool) (Fin 3 → Bool) R :=
  match leftWord with
  | false => (positiveFirstPivot (P := P) (k := k) false).val
  | true => (positiveFirstPivot (P := P) (k := k) true).val

/-- In the common arc presentation the pivot is exactly edge followed by cap. -/
theorem positiveFirstMatrix_eq (leftWord : Bool) :
    positiveFirstMatrix (P := P) (k := k) leftWord =
      positiveFirstEdgeMatrix (P := P) (k := k) leftWord ⬝
        (circleProjection (P := P) (k := k) leftWord (-2)).val := by
  cases leftWord <;> simp only [positiveFirstMatrix, positiveFirstPivot,
    circleVertexDelooping_cap, FoamCat.comp_val, positiveFirstEdgeMatrix,
    eqToHom_sameArcs_val, ← Matrix.mul_assoc]
  case false =>
    exact congrArg (fun M => M ⬝ (circleProjection (P := P) (k := k) false (-2)).val)
      ((word (P := P) (k := k) false true).complex.d
        (vertex false true false false false)
        (vertex false true false true false)).property.supported.mul_proj
  case true =>
    exact congrArg (fun M => M ⬝ (circleProjection (P := P) (k := k) true (-2)).val)
      ((word (P := P) (k := k) true true).complex.d
        (vertex true true false false false)
        (vertex true true false true false)).property.supported.mul_proj

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- On a state at `000`, the middle saddle and the removed circle have the same colour. -/
theorem positiveFirst_state (leftWord : Bool) (σ : Arcs → Bool)
    (h : (resolution leftWord true true true).Adm σ) :
    (resolution leftWord true false true).Adm σ ∧
      σ (middleArc leftWord) = σ middleTwo ∧
        σ (middleArc leftWord) = σ (.inl (.inl 2)) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, Sum.forall,
      Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing,
      Equiv.swap_apply_def, middleArc, middleTwo] at *
  all_goals grind

/-- The first positive Gaussian pivot is the negative state cylinder, over the full lattice. -/
theorem positiveFirstMatrix_apply (leftWord : Bool)
    (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    positiveFirstMatrix (P := P) (k := k) leftWord σ τ =
      -Web.chi ((resolution leftWord true true true).Adm σ ∧ boundary σ = τ) := by
  rw [positiveFirstMatrix_eq, positive_first_edge_val, Matrix.neg_mul,
    Matrix.neg_apply, Matrix.diagonal_mul, circleProjection_apply]
  by_cases h : (resolution leftWord true true true).Adm σ
  · have hs := positiveFirst_state leftWord σ h
    by_cases hb : boundary σ = τ <;> simp [Web.chi, h, hs.1, hs.2.1, hs.2.1.symm.trans hs.2.2, hb]
  · simp [Web.chi, h]

/-- Extend the three boundary colours across the circle-free `111` smoothing. -/
def firstExpand (leftWord : Bool) (σ : Fin 3 → Bool) : Arcs → Bool
  | .inl (.inl c) => if c = 2 then σ (if leftWord then 1 else 0) else σ c
  | .inl (.inr _) => σ (if leftWord then 1 else 0)
  | .inr c => if c = 2 then σ c else σ (if leftWord then 1 else 0)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The circle-free encoding retains the outgoing colours. -/
theorem boundary_firstExpand (leftWord : Bool) (σ : Fin 3 → Bool) :
    boundary (firstExpand leftWord σ) = σ := by
  funext c
  fin_cases c <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The source state of the first positive pivot is determined by its boundary. -/
theorem first_adm_iff (leftWord : Bool) (σ : Arcs → Bool) :
    (resolution leftWord true true true).Adm σ ↔
      σ = firstExpand leftWord (boundary σ) := by
  cases leftWord <;>
    simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, funext_iff,
      Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, firstExpand,
      boundary, successor, smoothing, Equiv.swap_apply_def]
  all_goals grind

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Every three-colour encoding is a state of the circle-free source. -/
theorem firstExpand_adm (leftWord : Bool) (σ : Fin 3 → Bool) :
    (resolution leftWord true true true).Adm (firstExpand leftWord σ) := by
  rw [first_adm_iff, boundary_firstExpand]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The state encoding is injective. -/
theorem firstExpand_injective (leftWord : Bool) : Function.Injective (firstExpand leftWord) :=
  fun σ τ h => (boundary_firstExpand leftWord σ).symm.trans
    ((congrArg boundary h).trans (boundary_firstExpand leftWord τ))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- An encoded source state is characterized by its admissibility and boundary colours. -/
theorem eq_firstExpand_iff (leftWord : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    σ = firstExpand leftWord τ ↔
      (resolution leftWord true true true).Adm σ ∧ boundary σ = τ :=
  ⟨fun h => ⟨h ▸ firstExpand_adm leftWord τ,
      (congrArg boundary h).trans (boundary_firstExpand leftWord τ)⟩,
    fun h => (first_adm_iff leftWord σ).mp h.1 |>.trans (congrArg (firstExpand leftWord) h.2)⟩

/-- The transposed first-pivot matrix is a right inverse on the turnback. -/
theorem positiveFirstMatrix_transpose_mul (leftWord : Bool) :
    (positiveFirstMatrix (P := P) (k := k) leftWord).transpose ⬝
      positiveFirstMatrix (P := P) (k := k) leftWord = (smoothing leftWord true).proj := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, positiveFirstMatrix_apply,
    ← eq_firstExpand_iff]
  rw [Finset.sum_eq_single (firstExpand leftWord σ)]
  · by_cases h : σ = τ <;>
      simp [Web.chi, (firstExpand_injective leftWord).eq_iff, Web.proj,
        smoothing_adm, h]
  · intro b _ hb
    simp [Web.chi, hb]
  · simp

/-- The same transposed matrix is a left inverse on every source state. -/
theorem positiveFirstMatrix_mul_transpose (leftWord : Bool) :
    positiveFirstMatrix (P := P) (k := k) leftWord ⬝
      (positiveFirstMatrix (P := P) (k := k) leftWord).transpose =
        (resolution leftWord true true true).proj := by
  ext σ τ
  rw [Matrix.mul_apply, Finset.sum_eq_single (boundary σ)]
  · simp only [Matrix.transpose_apply, positiveFirstMatrix_apply, ← eq_firstExpand_iff]
    by_cases h : (resolution leftWord true true true).Adm σ
    · have hs := (first_adm_iff leftWord σ).mp h
      by_cases he : σ = τ
      · subst τ
        simp [Web.chi, hs.symm, Web.proj, h]
      · simp [Web.chi, hs.symm, Web.proj, h, he, Ne.symm he]
    · by_cases he : σ = τ
      · subst τ
        simp [Web.chi, Web.proj, h]
      · simp [Web.chi, Web.proj, h, he]
  · intro b _ hb
    simp [positiveFirstMatrix_apply, Web.chi, Ne.symm hb]
  · simp

/-- The actual first positive Gaussian pivot, with its explicit reflected inverse.
This cancels `000` against the `true` circle summand of `010`, on either braid word. -/
def positiveFirstPivotIso (leftWord : Bool) :
    (word (P := P) (k := k) leftWord true).complex.X.X
      (vertex leftWord true false false false) ≅
    (⟨Fin 3, smoothing leftWord true, -2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := positiveFirstPivot leftWord
  inv := FoamCat.reverseCylinder (by cases leftWord <;> rfl) (positiveFirstPivot leftWord)
  hom_inv_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact positiveFirstMatrix_mul_transpose (P := P) (k := k) false
    · exact positiveFirstMatrix_mul_transpose (P := P) (k := k) true
  inv_hom_id := by
    apply FoamCat.hom_ext
    cases leftWord
    · exact positiveFirstMatrix_transpose_mul (P := P) (k := k) false
    · exact positiveFirstMatrix_transpose_mul (P := P) (k := k) true

end ExoticS4.Gl2.Tangle.ReidemeisterThree
