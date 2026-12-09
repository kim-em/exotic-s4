/-
Split-link diagram presentations, `n`-ary split Künneth equivalences on `FunctorialGl2Theory`,
and Koszul permutation / ball-grafting coherence on `KhovanovBallReading`
(MWW Theorem 5.2, Proposition 4.15; F l.199–210, 1272–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunnethCoherence
public import ExoticS4.Lib.Lasagna.KhovanovVacuum
public import ExoticS4.Lib.Lasagna.Reindex

/-!
# Split-link states and Koszul / grafting coherence for Khovanov ball readings

This module bridges the symmetric monoidal coherence of `closedSplitKunnethN`
(`SplitKunneth`, `SplitKunnethCoherence`) into `FunctorialGl2Theory`, `KhovanovBallReading`,
and the isotopy and grafting laws of `KhovanovLasagnaLaws` (MWW Theorem 5.2, Proposition 4.15;
F l.199–210, 1272–1302):

1. **Split-link presentations (`SplitLinkPresentation`)**: a chain homotopy equivalence between
   the iterated disjoint union of factor link diagram complexes and the diagram complex of an
   incoming split link induces a `k`-linear equivalence `SplitLinkPresentation.states` on
   `T.linkHomology` that adds both `(h, q)` bidegrees and homological degrees `T.linkGrade`, and
   pairs with any exterior spherical cobordism to give `SplitLinkPresentation.toReading`.
2. **Base cases `n = 0` and `n = 1`**: `nullaryPresentation` recovers `T.emptyLinkUnit`,
   `T.nullarySplit`, and `KhovanovBallReading.ofNullaryShell`; `unaryPresentation` uses
   `closedTensorRightUnitor` and `closedSplitKunnethN_one` to recover
   `PiTensorProduct.subsingletonEquiv 0`.
3. **Full `S_n` Koszul symmetry**: `states_perm`, `states_perm_inv`, `states_perm_of_strictMono`,
   `states_transport`, `KhovanovBallReading.evaluate_reindex`,
   `KhovanovBallReading.evaluate_reindex_perm`, and `KhovanovBallReading.evaluate_signedIsotopy`
   produce the exact `Lasagna.SignedInputs.signOfPositions` and `Lasagna.SignedInputs.sign`
   Koszul signs whenever the exterior cobordism maps compose compatibly.
4. **Block-graft substitution coherence**: `disjointUnionInsertShift`, `states_subst_ordered`,
   `states_subst_of_strictMono`, `states_subst`, `states_subst_unsigned`,
   `KhovanovBallReading.evaluate_graft`, and `KhovanovBallReading.evaluate_signedSubst`
   intertwine outer, inner, and grafted split readings with the exact `Filling.graftPosition`
   Koszul sign of `Filling.SignedSubst` and `KhovanovLasagnaLaws.graft`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

section Gl2Helpers

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Equiv TensorProduct
open scoped TensorProduct

/-! ### Part 1: Degree preservation, shifted-map composition, and single-slot insertion -/

namespace FoamCat.Reduced

variable {R k C : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- A degree-zero chain map has bidegree `(0, 0)` in the reduced Hom cohomology. -/
theorem chainClass_mem_Hdeg {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    chainClass f ∈ (homComplex K L).Hdeg 0 0 :=
  (homComplex K L).cls_mem_Hdeg _
    ((reduceHom K L).map_mem_deg (FoamCat.matrixIncl_homog K L 0 f.f f.deg))

/-- Postcomposition by a degree-zero chain map preserves every bidegree `(h, q)`. -/
theorem mapFrom_mem_Hdeg (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    (f : K ⟶ L) {h q : ℤ} {x : (homComplex vacuum K).H}
    (hx : x ∈ (homComplex vacuum K).Hdeg h q) :
    mapFrom vacuum f x ∈ (homComplex vacuum L).Hdeg h q := by
  simpa only [mapFrom, zero_add] using
    (homComp vacuum K L).mapH₂_mem_Hdeg (chainClass_mem_Hdeg f) hx

/-- Postcomposition by a degree-zero chain map preserves each homological summand. -/
theorem mapFrom_mem_homologicalPiece (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    (f : K ⟶ L) {h : ℤ} {x : (homComplex vacuum K).H}
    (hx : x ∈ (homComplex vacuum K).homologicalPiece h) :
    mapFrom vacuum f x ∈ (homComplex vacuum L).homologicalPiece h :=
  (iSup_le fun q _ hu =>
    le_iSup ((homComplex vacuum L).Hdeg h) q (mapFrom_mem_Hdeg vacuum f hu) :
    (homComplex vacuum K).homologicalPiece h ≤
      ((homComplex vacuum L).homologicalPiece h).comap (mapFrom vacuum f)) hx

/-- Transporting a shifted chain map along an equality of quantum shift indices preserves
`mapFromShift`. -/
theorem mapFromShift_eqToHom (vacuum : Cx (FoamCat P k C)) {K L : Cx (FoamCat P k C)}
    {r₁ r₂ : ℤ} (hr : r₁ = r₂) (f : K ⟶ (FoamCat.shiftCx r₁).obj L) :
    mapFromShift vacuum r₂ (f ≫ eqToHom (congrArg (fun r => (FoamCat.shiftCx r).obj L) hr)) =
      mapFromShift vacuum r₁ f := by
  subst hr
  simp

private theorem homIncl_zero_add_eq {K L : Cx (FoamCat P k C)} (q : ℤ)
    (u : (FoamCat.homComplexQ K L (0 + q)).V) (v : (FoamCat.homComplexQ K L q).V)
    (huv : ∀ i j, (u i j).val = (v i j).val) :
    FoamCat.homIncl K L (0 + q) u = FoamCat.homIncl K L q v := by
  have h0 : 0 + q = q := zero_add q
  have haux : ∀ {r₁ r₂ : ℤ} (hr : r₁ = r₂)
      (a : (FoamCat.homComplexQ K L r₁).V) (b : (FoamCat.homComplexQ K L r₂).V),
      (∀ i j, (a i j).val = (b i j).val) →
      FoamCat.homIncl K L r₁ a = FoamCat.homIncl K L r₂ b := by
    intro r₁ r₂ hr a b hab
    subst hr
    congr 1
    exact Mat_.hom_ext a b fun i j => FoamCat.hom_ext (hab i j)
  exact haux h0 u v huv

private theorem homIncl_add_zero_eq {K L : Cx (FoamCat P k C)} (q : ℤ)
    (u : (FoamCat.homComplexQ K L (q + 0)).V) (v : (FoamCat.homComplexQ K L q).V)
    (huv : ∀ i j, (u i j).val = (v i j).val) :
    FoamCat.homIncl K L (q + 0) u = FoamCat.homIncl K L q v := by
  have h0 : q + 0 = q := add_zero q
  have haux : ∀ {r₁ r₂ : ℤ} (hr : r₁ = r₂)
      (a : (FoamCat.homComplexQ K L r₁).V) (b : (FoamCat.homComplexQ K L r₂).V),
      (∀ i j, (a i j).val = (b i j).val) →
      FoamCat.homIncl K L r₁ a = FoamCat.homIncl K L r₂ b := by
    intro r₁ r₂ hr a b hab
    subst hr
    congr 1
    exact Mat_.hom_ext a b fun i j => FoamCat.hom_ext (hab i j)
  exact haux h0 u v huv

/-- Precomposing a quantum-shifted chain map with a degree-zero chain map composes their induced
maps on reduced Hom homology. -/
theorem mapFromShift_comp_left (vacuum : Cx (FoamCat P k C)) {K L N : Cx (FoamCat P k C)}
    (q : ℤ) (f : K ⟶ L) (g : L ⟶ (FoamCat.shiftCx q).obj N) :
    mapFromShift vacuum q (f ≫ g) = (mapFromShift vacuum q g).comp (mapFrom vacuum f) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (homComplex vacuum K).exists_cls ξ
  simp only [mapFromShift, mapFrom, shiftedChainClass, chainClass, LinearMap.comp_apply,
    GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  change TensorProduct.lift (homCompL vacuum K N)
      ((reduceHom K N).f (FoamCat.homIncl K N q (f ≫ g).f) ⊗ₜ[k] x) =
    TensorProduct.lift (homCompL vacuum L N)
      ((reduceHom L N).f (FoamCat.homIncl L N q g.f) ⊗ₜ[k]
        TensorProduct.lift (homCompL vacuum K L) (reducedMatrix K L f.f ⊗ₜ[k] x))
  simp only [TensorProduct.lift.tmul]
  rw [← homCompL_assoc]
  refine congrArg (fun u => homCompL vacuum K N u x) ?_
  change (reduceHom K N).f (FoamCat.homIncl K N q (f ≫ g).f) =
    homCompL K L N ((reduceHom L N).f (FoamCat.homIncl L N q g.f))
      ((reduceHom K L).f (FoamCat.homIncl K L 0 (FoamCat.matrixAtZero K L f.f)))
  rw [← homCompL_reduce, FoamCat.homCompL_incl]
  congr 1
  refine (homIncl_zero_add_eq q (FoamCat.matrixCompQ K L N 0 q
    (FoamCat.matrixAtZero K L f.f) g.f) (f ≫ g).f fun i j => ?_).symm
  change (∑ t : L.X.ι, FoamCat.compQ 0 q (FoamCat.matrixAtZero K L f.f i t) (g.f t j)).val =
    (∑ t : L.X.ι, f.f i t ≫ g.f t j).val
  have hsum : ∀ {A B : FoamCat P k C} {ι : Type} [Fintype ι] (u : ι → (A ⟶ B)),
      (∑ t, u t).val = ∑ t, (u t).val := fun u =>
    map_sum (foamSub P k _ _ _).subtype u Finset.univ
  rw [hsum, hsum]
  rfl

/-- Postcomposing a quantum-shifted chain map with a shifted degree-zero chain map composes their
induced maps on reduced Hom homology. -/
theorem mapFromShift_comp_right (vacuum : Cx (FoamCat P k C)) {K L N : Cx (FoamCat P k C)}
    (q : ℤ) (f : K ⟶ (FoamCat.shiftCx q).obj L) (g : L ⟶ N) :
    mapFromShift vacuum q (f ≫ (FoamCat.shiftCx q).map g) =
      (mapFrom vacuum g).comp (mapFromShift vacuum q f) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (homComplex vacuum K).exists_cls ξ
  simp only [mapFromShift, mapFrom, shiftedChainClass, chainClass, LinearMap.comp_apply,
    GComplex.Hom.mapH₂_cls]
  apply GComplex.cls_congr
  change TensorProduct.lift (homCompL vacuum K N)
      ((reduceHom K N).f (FoamCat.homIncl K N q (f ≫ (FoamCat.shiftCx q).map g).f) ⊗ₜ[k] x) =
    TensorProduct.lift (homCompL vacuum L N)
      (reducedMatrix L N g.f ⊗ₜ[k]
        TensorProduct.lift (homCompL vacuum K L)
          ((reduceHom K L).f (FoamCat.homIncl K L q f.f) ⊗ₜ[k] x))
  simp only [TensorProduct.lift.tmul]
  rw [← homCompL_assoc]
  refine congrArg (fun u => homCompL vacuum K N u x) ?_
  change (reduceHom K N).f (FoamCat.homIncl K N q (f ≫ (FoamCat.shiftCx q).map g).f) =
    homCompL K L N ((reduceHom L N).f (FoamCat.homIncl L N 0 (FoamCat.matrixAtZero L N g.f)))
      ((reduceHom K L).f (FoamCat.homIncl K L q f.f))
  rw [← homCompL_reduce, FoamCat.homCompL_incl]
  congr 1
  refine (homIncl_add_zero_eq q (FoamCat.matrixCompQ K L N q 0
    f.f (FoamCat.matrixAtZero L N g.f)) (f ≫ (FoamCat.shiftCx q).map g).f fun i j => ?_).symm
  change (∑ t : L.X.ι, FoamCat.compQ q 0 (f.f i t) (FoamCat.matrixAtZero L N g.f t j)).val =
    (∑ t : L.X.ι, f.f i t ≫ FoamCat.shiftMap q (g.f t j)).val
  have hsum : ∀ {A B : FoamCat P k C} {ι : Type} [Fintype ι] (u : ι → (A ⟶ B)),
      (∑ t, u t).val = ∑ t, (u t).val := fun u =>
    map_sum (foamSub P k _ _ _).subtype u Finset.univ
  rw [hsum, hsum]
  rfl

end FoamCat.Reduced

section SingleSlotAndOrdered

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Insert a section `v : M (K i)` into slot `i` alongside sections `x` on `{j // j ≠ i}`. -/
def insertAt {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α} (i : Fin n)
    (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M (K i)) :
    ∀ j : Fin n, M (K j) := fun j =>
  if h : j = i then h ▸ v else x ⟨j, h⟩

@[simp] theorem insertAt_self {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α} (i : Fin n)
    (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M (K i)) :
    insertAt M i x v i = v := by
  simp [insertAt]

theorem insertAt_of_ne {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α} (i : Fin n)
    (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M (K i)) {j : Fin n} (hj : j ≠ i) :
    insertAt M i x v j = x ⟨j, hj⟩ := by
  simp [insertAt, hj]

theorem insertAt_eq_update {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α} (i : Fin n)
    (f : ∀ j : Fin n, M (K j)) (v : M (K i)) :
    insertAt M i (fun j => f j.val) v = Function.update f i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [insertAt]
  · simp [insertAt, hj]

/-- Object equality for updating slot `0` of a disjoint union. -/
theorem disjointUnion_update_zero {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    (A : Cx (FoamCat P k Empty)) :
    disjointUnion (Function.update K 0 A) =
      closedTensor.tensor A (disjointUnion (fun j => K j.succ)) := by
  change closedTensor.tensor (Function.update K 0 A 0)
      (disjointUnion (fun j => Function.update K 0 A j.succ)) = _
  simp

/-- Object equality for updating a successor slot of a disjoint union. -/
theorem disjointUnion_update_succ {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    (i' : Fin n) (A : Cx (FoamCat P k Empty)) :
    disjointUnion (Function.update K i'.succ A) =
      closedTensor.tensor (K 0) (disjointUnion (Function.update (fun j => K j.succ) i' A)) := by
  change closedTensor.tensor (Function.update K i'.succ A 0)
      (disjointUnion (fun j => Function.update K i'.succ A j.succ)) = _
  have h0 : Function.update K i'.succ A 0 = K 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
  have htail : (fun j : Fin n => Function.update K i'.succ A j.succ) =
      Function.update (fun j => K j.succ) i' A := funext fun j => by
    by_cases hj : j = i'
    · subst hj; simp
    · simp [hj, (Fin.succ_injective _).ne hj]
  rw [h0, htail]

/-- Insert a quantum-shifted chain map `φ : A ⟶ (FoamCat.shiftCx q).obj (K i)` into slot `i`
of an `n`-fold disjoint union, acting by the identity on all other slots. -/
def disjointUnionInsertShift : ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    {A : Cx (FoamCat P k Empty)} (q : ℤ),
    (A ⟶ (FoamCat.shiftCx q).obj (K i)) →
    (disjointUnion (Function.update K i A) ⟶ (FoamCat.shiftCx q).obj (disjointUnion K))
  | 0, _, i, _, _, _ => Fin.elim0 i
  | _ + 1, K, ⟨0, _⟩, A, q, φ =>
    (eqToIso (disjointUnion_update_zero K A)).hom ≫
      closedTensorMapShift q 0 φ (FoamCat.zeroShiftIdentity (disjointUnion (fun j => K j.succ))) ≫
      eqToHom (congrArg (fun r => (FoamCat.shiftCx r).obj (disjointUnion K)) (add_zero q))
  | n' + 1, K, ⟨r + 1, hr⟩, A, q, φ =>
    let i' : Fin n' := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    (eqToIso (disjointUnion_update_succ K i' A)).hom ≫
      closedTensorMapShift 0 q (FoamCat.zeroShiftIdentity (K 0))
        (disjointUnionInsertShift (fun j => K j.succ) i' q φ) ≫
      eqToHom (congrArg (fun r => (FoamCat.shiftCx r).obj (disjointUnion K)) (zero_add q))

/-- Equation lemma for `disjointUnionInsertShift` at slot `0`. -/
theorem disjointUnionInsertShift_zero {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    {A : Cx (FoamCat P k Empty)} (q : ℤ) (φ : A ⟶ (FoamCat.shiftCx q).obj (K 0)) :
    disjointUnionInsertShift K 0 q φ =
      (eqToIso (disjointUnion_update_zero K A)).hom ≫
        closedTensorMapShift q 0 φ
          (FoamCat.zeroShiftIdentity (disjointUnion (fun j => K j.succ))) ≫
        eqToHom (congrArg (fun r => (FoamCat.shiftCx r).obj (disjointUnion K)) (add_zero q)) := rfl

/-- Equation lemma for `disjointUnionInsertShift` at a successor slot. -/
theorem disjointUnionInsertShift_succ {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    (i' : Fin n) {A : Cx (FoamCat P k Empty)} (q : ℤ)
    (φ : A ⟶ (FoamCat.shiftCx q).obj (K i'.succ)) :
    disjointUnionInsertShift K i'.succ q φ =
      (eqToIso (disjointUnion_update_succ K i' A)).hom ≫
        closedTensorMapShift 0 q (FoamCat.zeroShiftIdentity (K 0))
          (disjointUnionInsertShift (fun j => K j.succ) i' q φ) ≫
        eqToHom (congrArg (fun r => (FoamCat.shiftCx r).obj (disjointUnion K)) (zero_add q)) := by
  rcases i' with ⟨r, hr⟩
  rfl

end SingleSlotAndOrdered

section SingleSlotAndOrderedField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

private theorem closedSplitKunnethN_insertShift_zero (hT : Transcendental k P.teeVal)
    {n' : ℕ} (K : Fin (n' + 1) → Cx (FoamCat P k Empty))
    {A : Cx (FoamCat P k Empty)} (q : ℤ)
    (φ : A ⟶ (FoamCat.shiftCx q).obj (K 0))
    (x : ∀ j : {j : Fin (n' + 1) // j ≠ 0},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum q (disjointUnionInsertShift K 0 q φ)
        (closedSplitKunnethN hT (Function.update K 0 A)
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x v))) =
      closedSplitKunnethN hT K
        (PiTensorProduct.tprod k
          (insertAt (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
            (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v))) := by
  let Hfam : Cx (FoamCat P k Empty) → Type :=
    fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H
  rw [disjointUnionInsertShift_zero, FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply,
    FoamCat.Reduced.mapFromShift_eqToHom _ (add_zero q)]
  have hpre :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_update_zero K A)).hom
          (closedSplitKunnethN hT (Function.update K 0 A)
            (PiTensorProduct.tprod k (updateDep Hfam 0 x v))) =
        closedSplitKunneth hT A (disjointUnion (fun j => K j.succ))
          (v ⊗ₜ[k] closedSplitKunnethN hT (fun j => K j.succ)
            (PiTensorProduct.tprod k (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩))) :=
    closedSplitKunnethN_eqToIso_to_cons hT (Function.update K 0 A) A (fun j => K j.succ)
      (by simp) (fun j => by simp [Fin.succ_ne_zero]) (disjointUnion_update_zero K A)
      (updateDep Hfam 0 x v) v (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩)
      (updateDep_self_heq Hfam 0 x v)
      (fun j => updateDep_of_ne_heq Hfam 0 x v (Fin.succ_ne_zero j))
  rw [hpre]
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_naturalShift hT q 0 φ
      (FoamCat.zeroShiftIdentity (disjointUnion (fun j => K j.succ))))
    (v ⊗ₜ[k] closedSplitKunnethN hT (fun j => K j.succ)
      (PiTensorProduct.tprod k (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFromShift_zeroShiftIdentity, LinearMap.id_apply] at hnat
  refine hnat.trans ?_
  rw [closedSplitKunnethN_succ_tprod]
  exact congrArg (closedSplitKunneth hT (K 0) (disjointUnion (fun j => K j.succ)))
    (congrArg₂ (· ⊗ₜ[k] ·)
      (insertAt_self Hfam 0 x (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v)).symm
      (congrArg (closedSplitKunnethN hT (fun j => K j.succ))
        (congrArg (PiTensorProduct.tprod k) (funext fun j =>
          (insertAt_of_ne Hfam 0 x (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v)
            (Fin.succ_ne_zero j)).symm))))

private theorem closedSplitKunnethN_insertShift_succ (hT : Transcendental k P.teeVal)
    {n' : ℕ} (K : Fin (n' + 1) → Cx (FoamCat P k Empty)) (i' : Fin n')
    {A : Cx (FoamCat P k Empty)} (q : ℤ)
    (φ : A ⟶ (FoamCat.shiftCx q).obj (K i'.succ))
    (x : ∀ j : {j : Fin (n' + 1) // j ≠ i'.succ},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
    (hih :
      FoamCat.Reduced.mapFromShift Diagram.vacuum q
          (disjointUnionInsertShift (fun j => K j.succ) i' q φ)
          (closedSplitKunnethN hT (Function.update (fun j => K j.succ) i' A)
            (PiTensorProduct.tprod k
              (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                (K := fun j => K j.succ) i'
                (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) v))) =
        closedSplitKunnethN hT (fun j => K j.succ)
          (PiTensorProduct.tprod k
            (insertAt (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
              (K := fun j => K j.succ) i'
              (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
              (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v)))) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum q (disjointUnionInsertShift K i'.succ q φ)
        (closedSplitKunnethN hT (Function.update K i'.succ A)
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x v))) =
      closedSplitKunnethN hT K
        (PiTensorProduct.tprod k
          (insertAt (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x
            (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v))) := by
  let Hfam : Cx (FoamCat P k Empty) → Type :=
    fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H
  let x' : ∀ j : {j : Fin n' // j ≠ i'}, Hfam (K j.val.succ) :=
    fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩
  rw [disjointUnionInsertShift_succ, FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply,
    FoamCat.Reduced.mapFromShift_eqToHom _ (zero_add q)]
  have hpre :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_update_succ K i' A)).hom
          (closedSplitKunnethN hT (Function.update K i'.succ A)
            (PiTensorProduct.tprod k (updateDep Hfam i'.succ x v))) =
        closedSplitKunneth hT (K 0) (disjointUnion (Function.update (fun j => K j.succ) i' A))
          (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
            closedSplitKunnethN hT (Function.update (fun j => K j.succ) i' A)
              (PiTensorProduct.tprod k (updateDep Hfam (K := fun j => K j.succ) i' x' v))) :=
    closedSplitKunnethN_eqToIso_to_cons hT (Function.update K i'.succ A) (K 0)
      (Function.update (fun j => K j.succ) i' A)
      (Function.update_of_ne (Fin.succ_ne_zero i').symm _ _)
      (fun j => by
        by_cases hj : j = i'
        · subst hj; simp
        · simp [hj, (Fin.succ_injective _).ne hj])
      (disjointUnion_update_succ K i' A)
      (updateDep Hfam i'.succ x v) (x ⟨0, (Fin.succ_ne_zero i').symm⟩)
      (updateDep Hfam (K := fun j => K j.succ) i' x' v)
      (updateDep_of_ne_heq Hfam i'.succ x v (Fin.succ_ne_zero i').symm)
      (fun j => by
        by_cases hj : j = i'
        · subst j
          exact (updateDep_self_heq Hfam i'.succ x v).trans
            (updateDep_self_heq Hfam (K := fun j => K j.succ) i' x' v).symm
        · exact (updateDep_of_ne_heq Hfam i'.succ x v ((Fin.succ_injective _).ne hj)).trans
            (updateDep_of_ne_heq Hfam (K := fun j => K j.succ) i' x' v hj).symm)
  rw [hpre]
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_naturalShift hT 0 q (FoamCat.zeroShiftIdentity (K 0))
      (disjointUnionInsertShift (fun j => K j.succ) i' q φ))
    (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
      closedSplitKunnethN hT (Function.update (fun j => K j.succ) i' A)
        (PiTensorProduct.tprod k (updateDep Hfam (K := fun j => K j.succ) i' x' v)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFromShift_zeroShiftIdentity, LinearMap.id_apply] at hnat
  refine hnat.trans ?_
  rw [hih, closedSplitKunnethN_succ_tprod]
  exact congrArg (closedSplitKunneth hT (K 0) (disjointUnion (fun j => K j.succ)))
    (congrArg₂ (· ⊗ₜ[k] ·)
      (insertAt_of_ne Hfam i'.succ x (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v)
        (Fin.succ_ne_zero i').symm).symm
      (congrArg (closedSplitKunnethN hT (fun j => K j.succ))
        (congrArg (PiTensorProduct.tprod k) (funext fun j => by
          by_cases hj : j = i'
          · subst hj
            simp [insertAt]
          · simp [insertAt, hj, (Fin.succ_injective _).ne hj]))))

/-- Homology action of `disjointUnionInsertShift`: inserting a quantum-shifted chain map into
slot `i` applies `mapFromShift` at slot `i` and leaves every other slot unchanged. -/
theorem closedSplitKunnethN_insertShift (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
      {A : Cx (FoamCat P k Empty)} (q : ℤ)
      (φ : A ⟶ (FoamCat.shiftCx q).obj (K i))
      (x : ∀ j : {j : Fin n // j ≠ i},
        (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
      (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H),
      FoamCat.Reduced.mapFromShift Diagram.vacuum q (disjointUnionInsertShift K i q φ)
          (closedSplitKunnethN hT (Function.update K i A)
            (PiTensorProduct.tprod k
              (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x v))) =
        closedSplitKunnethN hT K
          (PiTensorProduct.tprod k
            (insertAt (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (FoamCat.Reduced.mapFromShift Diagram.vacuum q φ v)))
  | 0, _, i, _, _, _, _, _ => Fin.elim0 i
  | _ + 1, K, i, _, q, φ, x, v => by
    by_cases hi : i = 0
    · subst hi
      exact closedSplitKunnethN_insertShift_zero hT K q φ x v
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact closedSplitKunnethN_insertShift_succ hT K i' q φ x v
        (closedSplitKunnethN_insertShift hT (fun j => K j.succ) i' q φ
          (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) v)

private theorem permTail_refl (n : ℕ) : permTail (Equiv.refl (Fin (n + 1))) = Equiv.refl (Fin n) :=
  Equiv.ext fun j => Fin.succAbove_right_injective (p := (0 : Fin (n + 1)))
    ((succAbove_permTail (Equiv.refl (Fin (n + 1))) j).trans (by simp))

private theorem strictMono_fin_le_apply {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ (f i).val := by
  intro ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have h1 : m ≤ (f ⟨m, hm'⟩).val := ih hm'
    have h2 : (f ⟨m, hm'⟩).val < (f ⟨m + 1, hm⟩).val := hf (Nat.lt_succ_self m)
    change m + 1 ≤ (f ⟨m + 1, hm⟩).val
    omega

private theorem strictMono_perm_eq_refl {n : ℕ} (e : Equiv.Perm (Fin n)) (he : StrictMono e) :
    e = Equiv.refl (Fin n) := by
  have hle : ∀ i : Fin n, i.val ≤ (e i).val := strictMono_fin_le_apply e he
  have hinv : StrictMono e.symm := fun a b hab => by
    by_contra h
    have hle' : (e.symm b).val ≤ (e.symm a).val := Nat.not_lt.mp h
    have hmono : (e (e.symm b)).val ≤ (e (e.symm a)).val := he.monotone hle'
    simp only [Equiv.apply_symm_apply] at hmono
    exact Nat.not_lt.mpr hmono hab
  have hge : ∀ i : Fin n, (e i).val ≤ i.val := fun i => by
    have h := strictMono_fin_le_apply e.symm hinv (e i)
    simpa only [Equiv.symm_apply_apply] using h
  exact Equiv.ext fun i => Fin.ext (Nat.le_antisymm (hge i) (hle i))

private theorem closedSplitKunnethN_equivPerm_refl (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty))
      (x : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H),
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionEquivPermIso K (Equiv.refl _)).hom
          (closedSplitKunnethN hT (K ∘ Equiv.refl _) (PiTensorProduct.tprod k x)) =
        closedSplitKunnethN hT K (PiTensorProduct.tprod k x)
  | 0, K, x => by
    change FoamCat.Reduced.mapFrom Diagram.vacuum (𝟙 Diagram.vacuum) _ = _
    rw [FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, closedSplitKunnethN_zero_tprod,
      closedSplitKunnethN_zero_tprod]
  | n + 1, K, x => by
    simp only [disjointUnionEquivPermIso, Iso.trans_hom, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply]
    conv_lhs => rw [closedSplitKunnethN_succ_tprod]
    let e := Equiv.refl (Fin (n + 1))
    let K' : Fin n → Cx (FoamCat P k Empty) := fun j => K ((0 : Fin (n + 1)).succAbove j)
    let x' : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K' j)).H :=
      fun j => x ((0 : Fin (n + 1)).succAbove j)
    have htail : (fun j => (K ∘ e) j.succ) = K' ∘ permTail e :=
      funext fun j => congrArg K (succAbove_permTail e j).symm
    have hnat := LinearMap.congr_fun
      (closedSplitKunneth_natural hT (𝟙 (K 0))
        ((eqToIso (congrArg disjointUnion htail)).trans
          (disjointUnionEquivPermIso K' (permTail e))).hom)
      (x 0 ⊗ₜ[k]
        closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
          (PiTensorProduct.tprod k (fun j => x j.succ)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
    have hstep1 :
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (congrArg disjointUnion htail)).hom
            (closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
              (PiTensorProduct.tprod k (fun j => x j.succ))) =
          closedSplitKunnethN hT (K' ∘ permTail e)
            (PiTensorProduct.tprod k (fun j => x' (permTail e j))) :=
      closedSplitKunnethN_eqToIso hT rfl (fun j => (K ∘ e) j.succ) (K' ∘ permTail e)
        (fun j => congrArg K (succAbove_permTail e j).symm)
        (fun j => x j.succ) (fun j => x' (permTail e j))
        (fun j => by
          have h : (0 : Fin (n + 1)).succAbove (permTail e j) = j.succ := succAbove_permTail e j
          change HEq (x j.succ) (x ((0 : Fin (n + 1)).succAbove (permTail e j)))
          rw [h])
    have hperm_eq :
        FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionEquivPermIso K' (permTail e)).hom
            (closedSplitKunnethN hT (K' ∘ permTail e)
              (PiTensorProduct.tprod k (fun j => x' (permTail e j)))) =
          closedSplitKunnethN hT K' (PiTensorProduct.tprod k x') := by
      have hp : permTail e = Equiv.refl (Fin n) := permTail_refl n
      have haux : ∀ (f : Equiv.Perm (Fin n)) (_ : f = Equiv.refl (Fin n)),
          FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionEquivPermIso K' f).hom
              (closedSplitKunnethN hT (K' ∘ f)
                (PiTensorProduct.tprod k (fun j => x' (f j)))) =
            closedSplitKunnethN hT K' (PiTensorProduct.tprod k x') := by
        intro f hf
        subst hf
        exact closedSplitKunnethN_equivPerm_refl hT K' x'
      exact haux (permTail e) hp
    have hstep2 :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorIso (Iso.refl (K 0))
              ((eqToIso (congrArg disjointUnion htail)).trans
                (disjointUnionEquivPermIso K' (permTail e)))).hom
            (closedSplitKunneth hT (K 0) (disjointUnion (fun j => K j.succ))
              (x 0 ⊗ₜ[k]
                closedSplitKunnethN hT (fun j => K j.succ)
                  (PiTensorProduct.tprod k (fun j => x j.succ)))) =
          closedSplitKunneth hT (K 0) (disjointUnion K')
            (x 0 ⊗ₜ[k] closedSplitKunnethN hT K' (PiTensorProduct.tprod k x')) := by
      refine hnat.trans ?_
      rw [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply, hstep1, hperm_eq]
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K 0).hom)
      hstep2).trans ?_
    cases n with
    | zero =>
      exact closedSplitKunnethN_eqToIso_of_cons hT (K 0) K' K rfl
        (fun j => Fin.elim0 j) (disjointUnionPull_base_eq K 0)
        (x 0) x' x HEq.rfl (fun j => Fin.elim0 j)
    | succ n' =>
      exact closedSplitKunnethN_eqToIso_of_cons hT (K 0) K' K rfl
        (fun j => congrArg K (congrFun Fin.succAbove_zero j))
        (disjointUnionPull_zero_eq K) (x 0) x' x HEq.rfl
        (fun j => by
          have h1 : ∀ {u v : Fin (n' + 2)}, u = v → HEq (x u) (x v) :=
            fun huv => by subst huv; exact HEq.rfl
          exact h1 (congrFun Fin.succAbove_zero j))

/-- Order-preserving reindexings act unsigned on `closedSplitKunnethN` for arbitrary (not
necessarily homogeneous) homology classes (F l.203–207). -/
theorem closedSplitKunnethN_perm_of_strictMono (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Fin m ≃ Fin n) (he : StrictMono e)
    (x : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).hom
        (closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k (fun j => x (e j)))) =
      closedSplitKunnethN hT K (PiTensorProduct.tprod k x) := by
  have hm : m = n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  subst hm
  have hrefl : e = Equiv.refl (Fin m) := strictMono_perm_eq_refl e he
  subst hrefl
  have hsame : disjointUnionPermIso K (Equiv.refl (Fin m)) =
      disjointUnionEquivPermIso K (Equiv.refl (Fin m)) := by
    unfold disjointUnionPermIso
    have haux : ∀ (e' : Equiv.Perm (Fin m)) (he' : e' = Equiv.refl (Fin m))
        (hK : disjointUnion (K ∘ Equiv.refl (Fin m)) = disjointUnion (K ∘ e')),
        (eqToIso hK).trans (disjointUnionEquivPermIso K e') =
          disjointUnionEquivPermIso K (Equiv.refl (Fin m)) := by
      intro e' he' hK; subst he'; simp only [eqToIso_refl, Iso.refl_trans]
    exact haux _ (by ext i; rfl) _
  rw [hsame]
  exact closedSplitKunnethN_equivPerm_refl hT K x

/-- Ordered substitution / grafting compatibility for `closedSplitKunnethN` with any target
enumeration `p` strictly monotone in graft order, for arbitrary (not necessarily homogeneous)
classes (F l.207–210, `Filling.SignedSubst.ordered`). -/
theorem closedSplitKunnethN_subst_of_strictMono_unsigned (hT : Transcendental k P.teeVal)
    {n m m' : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    (G : Fin m → Cx (FoamCat P k Empty))
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hp : StrictMono (graftKey i ∘ p))
    (x : ∀ j : {j : Fin n // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstReindexIso K i G p).hom
        (closedSplitKunnethN hT (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
          (PiTensorProduct.tprod k (fun q : Fin m' =>
            sumDep (γ := fun s =>
              (FoamCat.Reduced.homComplex Diagram.vacuum
                (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p q)))) =
      closedSplitKunnethN hT (Function.update K i (disjointUnion G))
        (PiTensorProduct.tprod k
          (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
            (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) := by
  let Hfam : Cx (FoamCat P k Empty) → Type :=
    fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H
  cases n with
  | zero => exact Fin.elim0 i
  | succ n' =>
    let e : Fin m' ≃ Fin (m + n') := p.trans (graftEquiv i).symm
    let Ksum : {j : Fin (n' + 1) // j ≠ i} ⊕ Fin m → Cx (FoamCat P k Empty) :=
      Sum.elim (fun j => K j.val) G
    let xy : ∀ s, Hfam (Ksum s) := sumDep (γ := fun s => Hfam (Ksum s)) x y
    have he : StrictMono e := fun a b hab => by
      have h1 : graftKey i (p a) < graftKey i (p b) := hp hab
      have hmono := strictMono_graftKey_comp_graftEquiv (n := n') (m := m) i
      have h2 : graftKey i (graftEquiv i (e a)) < graftKey i (graftEquiv i (e b)) := by
        simpa only [e, Equiv.trans_apply, Equiv.apply_symm_apply] using h1
      exact hmono.lt_iff_lt.mp h2
    simp only [disjointUnionSubstReindexIso, Iso.trans_hom, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply]
    have hstep1 :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (congrArg disjointUnion (funext fun q => by
              simp only [Function.comp_apply, e, Equiv.trans_apply,
                graftTuple_eq_elim_comp_graftEquiv, Equiv.apply_symm_apply, Ksum]))).hom
            (closedSplitKunnethN hT (Ksum ∘ p) (PiTensorProduct.tprod k (fun q => xy (p q)))) =
          closedSplitKunnethN hT (graftTuple K i G ∘ e)
            (PiTensorProduct.tprod k (fun q => graftTupleDep Hfam i x y (e q))) :=
      closedSplitKunnethN_eqToIso hT rfl (Ksum ∘ p) (graftTuple K i G ∘ e)
        (fun q => by
          change Ksum (p q) = graftTuple K i G (e q)
          simp only [e, Equiv.trans_apply, graftTuple_eq_elim_comp_graftEquiv,
            Equiv.apply_symm_apply, Ksum])
        (fun q => xy (p q)) (fun q => graftTupleDep Hfam i x y (e q))
        (fun q => by
          have h := graftTupleDep_heq Hfam i x y (e q)
          have hpe : graftEquiv i (e q) = p q := by simp [e]
          rw [hpe] at h
          exact h.symm)
    rw [hstep1,
      closedSplitKunnethN_perm_of_strictMono hT (graftTuple K i G) e he
        (graftTupleDep Hfam i x y),
      closedSplitKunnethN_subst_ordered hT K i G x y]

end SingleSlotAndOrderedField

end Gl2Helpers

end ExoticS4.Gl2.Tangle

/-! ### Part 2: Split-link presentations and `states` on `FunctorialGl2Theory` -/

namespace ExoticS4.FunctorialGl2Theory

open CategoryTheory Gl2.Tangle Movie
open scoped TensorProduct

variable {k : Type} [Field k] (T : FunctorialGl2Theory k)

/-- A presentation of a split framed link `incoming` as the disjoint union of an ordered tuple
`links : Fin n → FramedLink`, given by a chain homotopy equivalence between the iterated
disjoint union of the factor diagram complexes and the reference diagram complex of `incoming`
(MWW Theorem 5.2, Proposition 4.15; F l.199–210, 1272–1302). -/
structure SplitLinkPresentation {n : ℕ} (links : Fin n → FramedLink) (incoming : FramedLink) where
  /-- Chain homotopy equivalence identifying the disjoint-union complex of the factor links with
  the reference diagram complex of `incoming`. -/
  equiv : Cx.HEquiv
    (disjointUnion (fun i => (T.spherical.diagram (links i)).diagram.complex))
    (T.spherical.diagram incoming).diagram.complex

namespace SplitLinkPresentation

variable {T}

/-- The `n`-ary split Künneth linear equivalence on `T.linkHomology` induced by a split-link
presentation (MWW Proposition 4.15, Theorem 5.2; F l.1287–1302). -/
def states {n : ℕ} {links : Fin n → FramedLink} {incoming : FramedLink}
    (p : T.SplitLinkPresentation links incoming) :
    (⨂[k] i : Fin n, T.linkHomology (links i)) ≃ₗ[k] T.linkHomology incoming :=
  let e1 : (⨂[k] i : Fin n,
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (T.spherical.diagram (links i)).diagram.complex).H) ≃ₗ[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum
        (disjointUnion (fun i => (T.spherical.diagram (links i)).diagram.complex))).H :=
    closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental
      (fun i => (T.spherical.diagram (links i)).diagram.complex)
  e1.trans (FoamCat.Reduced.mapFromEquiv Diagram.vacuum p.equiv)

theorem states_apply {n : ℕ} {links : Fin n → FramedLink} {incoming : FramedLink}
    (p : T.SplitLinkPresentation links incoming)
    (v : ⨂[k] i : Fin n, T.linkHomology (links i)) :
    p.states v = FoamCat.Reduced.mapFrom Diagram.vacuum p.equiv.hom
      (closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental
        (fun i => (T.spherical.diagram (links i)).diagram.complex) v) :=
  rfl

/-- Exact `(h, q)` bidegree additivity of `SplitLinkPresentation.states`. -/
theorem states_mem_Hdeg {n : ℕ} {links : Fin n → FramedLink} {incoming : FramedLink}
    (p : T.SplitLinkPresentation links incoming)
    (h q : Fin n → ℤ) (x : ∀ i, T.linkHomology (links i))
    (hx : ∀ i, x i ∈ (T.linkComplex (links i)).Hdeg (h i) (q i)) :
    p.states (PiTensorProduct.tprod k x) ∈
      (T.linkComplex incoming).Hdeg (∑ i, h i) (∑ i, q i) :=
  FoamCat.Reduced.mapFrom_mem_Hdeg Diagram.vacuum p.equiv.hom
    (closedSplitKunnethN_mem_Hdeg (R := T.R) (P := T.pigments) T.tee_transcendental
      (fun i => (T.spherical.diagram (links i)).diagram.complex) h q x hx)

/-- Exact homological degree additivity of `SplitLinkPresentation.states`
(F l.203–207, `KhovanovBallReading.split_mem_grade`). -/
theorem states_mem_linkGrade {n : ℕ} {links : Fin n → FramedLink} {incoming : FramedLink}
    (p : T.SplitLinkPresentation links incoming)
    (degree : Fin n → ℤ) (x : ∀ i, T.linkHomology (links i))
    (hx : ∀ i, x i ∈ T.linkGrade (links i) (degree i)) :
    p.states (PiTensorProduct.tprod k x) ∈ T.linkGrade incoming (∑ i, degree i) :=
  FoamCat.Reduced.mapFrom_mem_homologicalPiece Diagram.vacuum p.equiv.hom
    (closedSplitKunnethN_mem_homologicalPiece (R := T.R) (P := T.pigments) T.tee_transcendental
      (fun i => (T.spherical.diagram (links i)).diagram.complex) degree x hx)

/-- Build a `KhovanovBallReading` from a split-link presentation of the incoming links and an
exterior spherical cobordism (MWW Theorem 5.2; F l.1287–1302). -/
def toReading {ℓ incoming : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}
    (p : T.SplitLinkPresentation F.link incoming) (shell : SphericalCobordism incoming ℓ) :
    KhovanovBallReading T F where
  incoming := incoming
  shell := shell
  split := p.states
  split_mem_grade := p.states_mem_linkGrade

@[simp] theorem toReading_evaluate {ℓ incoming : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}
    (p : T.SplitLinkPresentation F.link incoming) (shell : SphericalCobordism incoming ℓ) :
    (p.toReading shell).evaluate = (T.cobordismMap shell).comp p.states.toLinearMap :=
  rfl

end SplitLinkPresentation

/-! ### Part 3: Base cases `n = 0` (`nullaryPresentation`) and `n = 1` (`unaryPresentation`) -/

/-- Canonical nullary split-link presentation for the empty link when the reference diagram
complex of `FramedLink.empty` is `Diagram.vacuum` (MWW l.1024–1027, 1070–1076; F l.1287–1302). -/
def nullaryPresentation
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.SplitLinkPresentation (n := 0) Fin.elim0 FramedLink.empty where
  equiv := Cx.HEquiv.ofIso (eqToIso emptyDiagram.symm)

/-- Nullary split-link presentation for any arity `n = 0` link tuple. -/
def nullaryPresentationOf {n : ℕ} (hn : n = 0) (links : Fin n → FramedLink)
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.SplitLinkPresentation links FramedLink.empty where
  equiv :=
    have hdisj :
        disjointUnion (fun i => (T.spherical.diagram (links i)).diagram.complex) =
          Diagram.vacuum := by
      subst hn; rfl
    Cx.HEquiv.ofIso (eqToIso (hdisj.trans emptyDiagram.symm))

private theorem mapFrom_eqToIso_empty_vacuum
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (v : T.vacuumComplex.H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso emptyDiagram.symm).hom v =
      (T.emptyLinkEquivVacuum emptyDiagram).symm v := by
  let E (D : Cx (FoamCat T.pigments k Empty)) := FoamCat.Reduced.homComplex Diagram.vacuum D
  have haux : ∀ (D : Cx (FoamCat T.pigments k Empty)) (e : D = Diagram.vacuum)
      (u : T.vacuumComplex.H),
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso e.symm).hom u =
        (Eq.mpr (congrArg (fun A => (E A).H ≃ₗ[k] T.vacuumComplex.H) e)
          (LinearEquiv.refl k T.vacuumComplex.H)).symm u := by
    intro D e u
    subst e
    exact (LinearMap.congr_fun (FoamCat.Reduced.mapFrom_id Diagram.vacuum Diagram.vacuum) u)
  exact haux ((T.spherical.diagram FramedLink.empty).diagram.complex) emptyDiagram v

/-- On the empty pure tensor, `nullaryPresentation.states` evaluates to the reduced vacuum class
(`ClosedDiskMovies.empty_states`, MWW l.1024–1027). -/
theorem nullaryPresentation_states_tprod
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (x : ∀ i : Fin 0, T.linkHomology (Fin.elim0 i)) :
    (T.nullaryPresentation emptyDiagram).states (PiTensorProduct.tprod k x) =
      (T.emptyLinkEquivVacuum emptyDiagram).symm T.vacuumClass := by
  rw [SplitLinkPresentation.states_apply, closedSplitKunnethN_zero_tprod]
  exact mapFrom_eqToIso_empty_vacuum T emptyDiagram T.vacuumClass

/-- `nullaryPresentation.states` agrees with `T.emptyLinkUnit` composed with
`PiTensorProduct.isEmptyEquiv (Fin 0)`. -/
theorem nullaryPresentation_states_eq_emptyLinkUnit
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    (T.nullaryPresentation emptyDiagram).states =
      (PiTensorProduct.isEmptyEquiv (Fin 0)).trans (T.emptyLinkUnit emptyDiagram) := by
  ext v
  refine PiTensorProduct.induction_on v ?_ (fun a b ha hb => by
    simp only [map_add, ha, hb])
  intro r x
  simp only [map_smul, LinearEquiv.trans_apply, PiTensorProduct.isEmptyEquiv_apply_tprod,
    emptyLinkUnit_one, nullaryPresentation_states_tprod]

/-- For any nullary ball filling `F` (`F.n = 0`), `nullaryPresentationOf.states` equals
`T.nullarySplit`. -/
theorem nullaryPresentationOf_states_eq_nullarySplit {ℓ : FramedLink}
    (F : BallFilling (fun _ => Unit) ℓ) (hn : F.n = 0)
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    (T.nullaryPresentationOf hn F.link emptyDiagram).states =
      T.nullarySplit F hn emptyDiagram := by
  ext v
  refine PiTensorProduct.induction_on v ?_ (fun a b ha hb => by
    simp only [map_add, ha, hb])
  intro r x
  simp only [map_smul]
  congr 1
  rw [T.nullarySplit_tprod F hn emptyDiagram x]
  rcases F with ⟨n, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn x ⊢
  subst hn
  rw [SplitLinkPresentation.states_apply, closedSplitKunnethN_zero_tprod]
  exact mapFrom_eqToIso_empty_vacuum T emptyDiagram T.vacuumClass

/-- For any nullary shell `S`, `nullaryPresentationOf.toReading S` equals
`KhovanovBallReading.ofNullaryShell`. -/
theorem nullaryPresentationOf_toReading_eq_ofNullaryShell {ℓ : FramedLink}
    {F : BallFilling (fun _ => Unit) ℓ} (hn : F.n = 0)
    (S : SphericalCobordism FramedLink.empty ℓ)
    (emptyDiagram : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    (T.nullaryPresentationOf hn F.link emptyDiagram).toReading S =
      KhovanovBallReading.ofNullaryShell T hn S emptyDiagram := by
  simp only [SplitLinkPresentation.toReading, KhovanovBallReading.ofNullaryShell,
    T.nullaryPresentationOf_states_eq_nullarySplit F hn emptyDiagram]

/-- Canonical unary split-link presentation for a single framed link, using
`closedTensorRightUnitor` (MWW Definition 5.1 radial compatibility; F l.1294–1302). -/
def unaryPresentation (links : Fin 1 → FramedLink) :
    T.SplitLinkPresentation links (links 0) where
  equiv := Cx.HEquiv.ofIso
    (closedTensorRightUnitor (T.spherical.diagram (links 0)).diagram.complex)

/-- For `n = 1`, `unaryPresentation.states` equals `PiTensorProduct.subsingletonEquiv 0`. -/
theorem unaryPresentation_states (links : Fin 1 → FramedLink) :
    (T.unaryPresentation links).states = PiTensorProduct.subsingletonEquiv (0 : Fin 1) := by
  ext v
  exact LinearMap.congr_fun
    (closedSplitKunnethN_one T.tee_transcendental
      (fun i => (T.spherical.diagram (links i)).diagram.complex)) v

/-- On a pure tensor of one homology class, `unaryPresentation.states` extracts the sole factor. -/
theorem unaryPresentation_states_tprod (links : Fin 1 → FramedLink)
    (x : ∀ i : Fin 1, T.linkHomology (links i)) :
    (T.unaryPresentation links).states (PiTensorProduct.tprod k x) = x 0 := by
  rw [unaryPresentation_states, PiTensorProduct.subsingletonEquiv_apply_tprod]

/-- A unary split reading evaluates on a pure tensor by applying the shell cobordism map to the
sole input class (MWW l.1057–1064; F l.1294–1302). -/
theorem unaryPresentation_toReading_evaluate {ℓ : FramedLink}
    (F : BallFilling (fun _ => Unit) ℓ) (hn : F.n = 1)
    (shell : SphericalCobordism (F.link ⟨0, by omega⟩) ℓ)
    (x : ∀ i : Fin F.n, T.linkHomology (F.link i)) :
    let links₁ : Fin 1 → FramedLink := fun i => F.link (Fin.cast hn.symm i)
    let p : T.SplitLinkPresentation F.link (F.link ⟨0, by omega⟩) :=
      { equiv :=
          have hdisj : disjointUnion (fun i => (T.spherical.diagram (F.link i)).diagram.complex) =
              disjointUnion (fun i => (T.spherical.diagram (links₁ i)).diagram.complex) :=
            disjointUnion_cast hn _ _ fun i => by simp [links₁]
          (Cx.HEquiv.ofIso (eqToIso hdisj)).trans (T.unaryPresentation links₁).equiv }
    (p.toReading shell).evaluate (PiTensorProduct.tprod k x) =
      T.cobordismMap shell (x ⟨0, by omega⟩) := by
  rcases F with ⟨n, chart, link, label, surface, hball, hdisj, hsurf, hcol, hend⟩
  dsimp only at hn shell x ⊢
  subst hn
  simp only [SplitLinkPresentation.toReading_evaluate, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, SplitLinkPresentation.states_apply, Cx.HEquiv.trans,
    Cx.HEquiv.ofIso, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact congrArg (T.cobordismMap shell) (T.unaryPresentation_states_tprod link x)

/-! ### Part 4: `S_n` Koszul permutation naturality on `T.linkHomology` -/

namespace SplitLinkPresentation

variable {T}

/-- The homology isomorphism from `incoming'` to `incoming` induced by `disjointUnionPermIso`
between split-link presentations for `links'` and `links` related by `links' j = links (e j)`
(F l.203–209, 1283–1302). -/
def permIsoMap {m n : ℕ} {links : Fin n → FramedLink} {links' : Fin m → FramedLink}
    {incoming incoming' : FramedLink} (e : Fin m ≃ Fin n)
    (hlink : ∀ j : Fin m, links' j = links (e j))
    (p' : T.SplitLinkPresentation links' incoming')
    (p : T.SplitLinkPresentation links incoming) :
    T.linkHomology incoming' →ₗ[k] T.linkHomology incoming :=
  let hdisj : disjointUnion (fun j => (T.spherical.diagram (links' j)).diagram.complex) =
      disjointUnion ((fun i => (T.spherical.diagram (links i)).diagram.complex) ∘ e) := by
    congr 1; funext j; exact congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j)
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (p'.equiv.inv ≫ (eqToIso hdisj).hom ≫
      (disjointUnionPermIso (fun i => (T.spherical.diagram (links i)).diagram.complex) e).hom ≫
      p.equiv.hom)

/-- The inverse homology isomorphism from `incoming` to `incoming'` induced by
`(disjointUnionPermIso _ e).inv`. -/
def permIsoMapInv {m n : ℕ} {links : Fin n → FramedLink} {links' : Fin m → FramedLink}
    {incoming incoming' : FramedLink} (e : Fin m ≃ Fin n)
    (hlink : ∀ j : Fin m, links' j = links (e j))
    (p : T.SplitLinkPresentation links incoming)
    (p' : T.SplitLinkPresentation links' incoming') :
    T.linkHomology incoming →ₗ[k] T.linkHomology incoming' :=
  let hdisj : disjointUnion (fun j => (T.spherical.diagram (links' j)).diagram.complex) =
      disjointUnion ((fun i => (T.spherical.diagram (links i)).diagram.complex) ∘ e) := by
    congr 1; funext j; exact congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j)
  FoamCat.Reduced.mapFrom Diagram.vacuum
    (p.equiv.inv ≫
      (disjointUnionPermIso (fun i => (T.spherical.diagram (links i)).diagram.complex) e).inv ≫
      (eqToIso hdisj).inv ≫ p'.equiv.hom)

theorem permIsoMap_states_perm {m n : ℕ} {links : Fin n → FramedLink}
    {links' : Fin m → FramedLink} {incoming incoming' : FramedLink}
    (e : Fin m ≃ Fin n) (hlink : ∀ j : Fin m, links' j = links (e j))
    (p' : T.SplitLinkPresentation links' incoming')
    (p : T.SplitLinkPresentation links incoming)
    (degree : Fin m → ℤ)
    (x' : ∀ j : Fin m, T.linkHomology (links' j))
    (x : ∀ i : Fin n, T.linkHomology (links i))
    (hxeq : ∀ j : Fin m, HEq (x' j) (x (e j)))
    (hx : ∀ j : Fin m, x (e j) ∈ T.linkGrade (links (e j)) (degree j)) :
    permIsoMap e hlink p' p (p'.states (PiTensorProduct.tprod k x')) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        p.states (PiTensorProduct.tprod k x) := by
  let K := fun i => (T.spherical.diagram (links i)).diagram.complex
  let K' := fun j => (T.spherical.diagram (links' j)).diagram.complex
  have hdisj : disjointUnion K' = disjointUnion (K ∘ e) := by
    congr 1; funext j; exact congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j)
  simp only [permIsoMap, states_apply, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hinv : FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.hom
        (closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x'))) =
      closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x') := by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum p'.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have heq : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
      (closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x')) =
      closedSplitKunnethN T.tee_transcendental (K ∘ e)
        (PiTensorProduct.tprod k (fun j => x (e j))) :=
    closedSplitKunnethN_eqToIso_of_eq T.tee_transcendental rfl K' (K ∘ e)
      (fun j => congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j))
      hdisj x' (fun j => x (e j)) hxeq
  rw [heq, closedSplitKunnethN_perm_comp T.tee_transcendental K e degree x hx, map_smul]

theorem permIsoMap_states_of_strictMono {m n : ℕ} {links : Fin n → FramedLink}
    {links' : Fin m → FramedLink} {incoming incoming' : FramedLink}
    (e : Fin m ≃ Fin n) (he : StrictMono e) (hlink : ∀ j : Fin m, links' j = links (e j))
    (p' : T.SplitLinkPresentation links' incoming')
    (p : T.SplitLinkPresentation links incoming)
    (x' : ∀ j : Fin m, T.linkHomology (links' j))
    (x : ∀ i : Fin n, T.linkHomology (links i))
    (hxeq : ∀ j : Fin m, HEq (x' j) (x (e j))) :
    permIsoMap e hlink p' p (p'.states (PiTensorProduct.tprod k x')) =
      p.states (PiTensorProduct.tprod k x) := by
  let K := fun i => (T.spherical.diagram (links i)).diagram.complex
  let K' := fun j => (T.spherical.diagram (links' j)).diagram.complex
  have hdisj : disjointUnion K' = disjointUnion (K ∘ e) := by
    congr 1; funext j; exact congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j)
  simp only [permIsoMap, states_apply, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hinv : FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.hom
        (closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x'))) =
      closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x') := by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum p'.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have heq : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
      (closedSplitKunnethN T.tee_transcendental K' (PiTensorProduct.tprod k x')) =
      closedSplitKunnethN T.tee_transcendental (K ∘ e)
        (PiTensorProduct.tprod k (fun j => x (e j))) :=
    closedSplitKunnethN_eqToIso_of_eq T.tee_transcendental rfl K' (K ∘ e)
      (fun j => congrArg (fun ℓ => (T.spherical.diagram ℓ).diagram.complex) (hlink j))
      hdisj x' (fun j => x (e j)) hxeq
  rw [heq, closedSplitKunnethN_perm_of_strictMono T.tee_transcendental K e he x]

/-- **`S_n` Koszul permutation naturality on `T.linkHomology`** (MWW Theorem 5.2; F l.203–209,
1283–1302): whenever a spherical cobordism `c : SphericalCobordism incoming' incoming` induces
the permutation isomorphism `disjointUnionPermIso`, it intertwines `p'.states` and `p.states`
with the exact `Lasagna.SignedInputs.signOfPositions` Koszul sign. -/
theorem states_perm {m n : ℕ} {links : Fin n → FramedLink}
    {incoming incoming' : FramedLink} (e : Fin m ≃ Fin n)
    (p' : T.SplitLinkPresentation (links ∘ e) incoming')
    (p : T.SplitLinkPresentation links incoming)
    (c : SphericalCobordism incoming' incoming)
    (hc : T.cobordismMap c = permIsoMap e (fun _ => rfl) p' p)
    (degree : Fin m → ℤ)
    (x : ∀ i : Fin n, T.linkHomology (links i))
    (hx : ∀ j : Fin m, x (e j) ∈ T.linkGrade (links (e j)) (degree j)) :
    T.cobordismMap c (p'.states (PiTensorProduct.tprod k (fun j => x (e j)))) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        p.states (PiTensorProduct.tprod k x) := by
  rw [hc]
  exact permIsoMap_states_perm e (fun _ => rfl) p' p degree (fun j => x (e j)) x
    (fun _ => HEq.rfl) hx

/-- Inverse-direction `S_n` Koszul permutation naturality on `T.linkHomology` for a cobordism
`c : SphericalCobordism incoming incoming'` inducing `(disjointUnionPermIso _ e).inv`. -/
theorem states_perm_inv {m n : ℕ} {links : Fin n → FramedLink}
    {incoming incoming' : FramedLink} (e : Fin m ≃ Fin n)
    (p : T.SplitLinkPresentation links incoming)
    (p' : T.SplitLinkPresentation (links ∘ e) incoming')
    (c : SphericalCobordism incoming incoming')
    (hc : T.cobordismMap c = permIsoMapInv e (fun _ => rfl) p p')
    (degree : Fin m → ℤ)
    (x : ∀ i : Fin n, T.linkHomology (links i))
    (hx : ∀ j : Fin m, x (e j) ∈ T.linkGrade (links (e j)) (degree j)) :
    T.cobordismMap c (p.states (PiTensorProduct.tprod k x)) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        p'.states (PiTensorProduct.tprod k (fun j => x (e j))) := by
  let ε : ℤˣ := Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e)
  have hsq : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> simp
  have hfwd := congrArg (permIsoMapInv e (fun _ => rfl) p p')
    (permIsoMap_states_perm e (fun _ => rfl) p' p degree (fun j => x (e j)) x
      (fun _ => HEq.rfl) hx)
  have hcomp : permIsoMapInv e (fun _ => rfl) p p'
      (permIsoMap e (fun _ => rfl) p' p
        (p'.states (PiTensorProduct.tprod k (fun j => x (e j))))) =
      p'.states (PiTensorProduct.tprod k (fun j => x (e j))) := by
    let K := fun i => (T.spherical.diagram (links i)).diagram.complex
    simp only [permIsoMapInv, permIsoMap, states_apply, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
    have h1 : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.inv
        (FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.hom u) = u := fun u => by
      rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
        FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum p'.equiv.hom_inv,
        FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
    have h2 : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum p.equiv.inv
        (FoamCat.Reduced.mapFrom Diagram.vacuum p.equiv.hom u) = u := fun u => by
      rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
        FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum p.equiv.hom_inv,
        FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
    have h3 : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).inv
        (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).hom u) = u := fun u => by
      rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
        (disjointUnionPermIso K e).hom_inv_id, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
    rw [h1, h2, h3]
    exact congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum p'.equiv.hom)
      (LinearMap.congr_fun (FoamCat.Reduced.mapFrom_id Diagram.vacuum _) _)
  rw [hcomp, map_smul] at hfwd
  have hmul := congrArg (((ε : ℤ) : k) • ·) hfwd
  rw [smul_smul, hsq, one_smul] at hmul
  rw [hc]
  exact hmul.symm

/-- Order-preserving reindexings act unsigned on `SplitLinkPresentation.states` for arbitrary
(not necessarily homogeneous) classes. -/
theorem states_perm_of_strictMono {m n : ℕ} {links : Fin n → FramedLink}
    {incoming incoming' : FramedLink} (e : Fin m ≃ Fin n) (he : StrictMono e)
    (p' : T.SplitLinkPresentation (links ∘ e) incoming')
    (p : T.SplitLinkPresentation links incoming)
    (c : SphericalCobordism incoming' incoming)
    (hc : T.cobordismMap c = permIsoMap e (fun _ => rfl) p' p)
    (x : ∀ i : Fin n, T.linkHomology (links i)) :
    T.cobordismMap c (p'.states (PiTensorProduct.tprod k (fun j => x (e j)))) =
      p.states (PiTensorProduct.tprod k x) := by
  rw [hc]
  exact permIsoMap_states_of_strictMono e he (fun _ => rfl) p' p (fun j => x (e j)) x
    (fun _ => HEq.rfl)

/-- Compatibility of `SplitLinkPresentation.states` with `Lasagna.SignedInputs.transport`
between any two enumerations `a b : Fin n ≃ B` of a finite family of framed links
(F l.199–209, 1294–1302). -/
theorem states_transport {B : Type} [Fintype B] {n : ℕ}
    (links : B → FramedLink) (h : B → ℤ) (a b : Fin n ≃ B)
    {incA incB : FramedLink}
    (pa : T.SplitLinkPresentation (fun j => links (a j)) incA)
    (pb : T.SplitLinkPresentation (fun j => links (b j)) incB)
    (c : SphericalCobordism incA incB)
    (hc : T.cobordismMap c =
      permIsoMap (a.trans b.symm) (fun j => by simp) pa pb) :
    let Psub : ∀ i : B, Submodule k (T.linkHomology (links i)) := fun i =>
      T.linkGrade (links i) (h i)
    let incl (d : Fin n ≃ B) :=
      piTensorMapHom (k := k) (fun i => Psub i) (fun i => T.linkHomology (links i))
        (fun i => (Psub i).subtype) d
    T.cobordismMap c ∘ₗ (pa.states.toLinearMap ∘ₗ incl a) =
      pb.states.toLinearMap ∘ₗ
        (incl b ∘ₗ Lasagna.SignedInputs.transport h k (fun i => Psub i) a b) := by
  intro Psub incl
  let K : B → Cx (FoamCat T.pigments k Empty) :=
    fun i => (T.spherical.diagram (links i)).diagram.complex
  have htr := closedSplitKunnethN_transport T.tee_transcendental K h a b
  dsimp only at htr
  refine LinearMap.ext fun v => ?_
  have htrv := LinearMap.congr_fun htr v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hc, permIsoMap,
    states_apply, FoamCat.Reduced.mapFrom_comp]
  have hinv : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum pa.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum pa.equiv.hom u) = u := fun u => by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum pa.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have hiso :
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso (K ∘ b) (a.trans b.symm)).hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (show disjointUnion (K ∘ a) = disjointUnion ((K ∘ b) ∘ (a.trans b.symm)) by
              congr 1; funext j; simp [K])).hom
            (closedSplitKunnethN T.tee_transcendental (K ∘ a) (incl a v))) =
        closedSplitKunnethN T.tee_transcendental (K ∘ b)
          (incl b (Lasagna.SignedInputs.transport h k (fun i => Psub i) a b v)) := by
    simpa only [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using htrv
  exact congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pb.equiv.hom) hiso

/-! ### Part 5: Block-graft substitution coherence on `T.linkHomology` -/

/-- Graft-order substitution chain map from `incomingGrafted` to `incomingOuter`
(quantum shift `T.spherical.quantumDegree shellInner`), induced by substituting `pInner` and
`shellInner` into slot `i` of `pOuter` (MWW Theorem 5.2; F l.207–210, 1294–1302). -/
def substOrderedChainMap {n m : ℕ} {links : Fin (n + 1) → FramedLink} (i : Fin (n + 1))
    {innerLinks : Fin m → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation (graftTuple links i innerLinks) incomingGrafted) :
    (T.spherical.diagram incomingGrafted).diagram.complex ⟶
      (FoamCat.shiftCx (T.spherical.quantumDegree shellInner)).obj
        ((T.spherical.diagram incomingOuter).diagram.complex) :=
  let K := fun j => (T.spherical.diagram (links j)).diagram.complex
  let G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex
  let q := T.spherical.quantumDegree shellInner
  let mInner := (T.spherical.presents incomingInner (links i) shellInner).choose
  let ψInner : (T.spherical.diagram incomingInner).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (K i) :=
    (T.spherical.film mInner).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization (links i) q).hom
  have hdisj :
      disjointUnion (fun p =>
          (T.spherical.diagram (graftTuple links i innerLinks p)).diagram.complex) =
        disjointUnion (graftTuple K i G) := by
    congr 1
    funext p
    rw [graftTuple_eq_elim_comp_graftEquiv, graftTuple_eq_elim_comp_graftEquiv]
    cases graftEquiv i p <;> rfl
  ((pGrafted.equiv.inv ≫
      (eqToIso hdisj).hom ≫
      (disjointUnionSubstIso K i G).hom) ≫
    disjointUnionInsertShift K i q (pInner.equiv.hom ≫ ψInner)) ≫
    (FoamCat.shiftCx q).map pOuter.equiv.hom

/-- Induced homology map of `substOrderedChainMap`. -/
def substOrderedHomologyMap {n m : ℕ} {links : Fin (n + 1) → FramedLink} (i : Fin (n + 1))
    {innerLinks : Fin m → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation (graftTuple links i innerLinks) incomingGrafted) :
    T.linkHomology incomingGrafted →ₗ[k] T.linkHomology incomingOuter :=
  FoamCat.Reduced.mapFromShift Diagram.vacuum (T.spherical.quantumDegree shellInner)
    (substOrderedChainMap i pOuter pInner shellInner pGrafted)

/-- **Graft-order substitution coherence on `T.linkHomology`** (unsigned, arbitrary classes;
MWW Theorem 5.2, F l.207–210). -/
theorem states_subst_ordered {n m : ℕ} {links : Fin (n + 1) → FramedLink} (i : Fin (n + 1))
    {innerLinks : Fin m → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation (graftTuple links i innerLinks) incomingGrafted)
    (x : ∀ j : {j : Fin (n + 1) // j ≠ i}, T.linkHomology (links j.val))
    (y : ∀ a : Fin m, T.linkHomology (innerLinks a)) :
    substOrderedHomologyMap i pOuter pInner shellInner pGrafted
        (pGrafted.states (PiTensorProduct.tprod k (graftTupleDep T.linkHomology i x y))) =
      pOuter.states (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x
          (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k y))))) := by
  let K := fun j => (T.spherical.diagram (links j)).diagram.complex
  let G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex
  let q := T.spherical.quantumDegree shellInner
  let mInner := (T.spherical.presents incomingInner (links i) shellInner).choose
  let ψInner : (T.spherical.diagram incomingInner).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (K i) :=
    (T.spherical.film mInner).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization (links i) q).hom
  have hdisj :
      disjointUnion (fun p =>
          (T.spherical.diagram (graftTuple links i innerLinks p)).diagram.complex) =
        disjointUnion (graftTuple K i G) := by
    congr 1
    funext p
    rw [graftTuple_eq_elim_comp_graftEquiv, graftTuple_eq_elim_comp_graftEquiv]
    cases graftEquiv i p <;> rfl
  simp only [substOrderedHomologyMap, substOrderedChainMap, states_apply]
  rw [FoamCat.Reduced.mapFromShift_comp_right, LinearMap.comp_apply,
    FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
  simp only [FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hinv : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.hom u) = u := fun u => by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum pGrafted.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have heq : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
      (closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental
        (fun p => (T.spherical.diagram (graftTuple links i innerLinks p)).diagram.complex)
        (PiTensorProduct.tprod k (graftTupleDep T.linkHomology i x y))) =
      closedSplitKunnethN (R := T.R) (P := T.pigments) T.tee_transcendental (graftTuple K i G)
        (PiTensorProduct.tprod k
          (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
            (K := fun j => (T.spherical.diagram (links j)).diagram.complex) i
            (G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex) x y)) :=
    closedSplitKunnethN_eqToIso_of_eq (R := T.R) (P := T.pigments) T.tee_transcendental rfl
      (fun p => (T.spherical.diagram (graftTuple links i innerLinks p)).diagram.complex)
      (graftTuple K i G)
      (fun p => by
        simp only [Fin.cast_refl]
        rw [graftTuple_eq_elim_comp_graftEquiv, graftTuple_eq_elim_comp_graftEquiv]
        cases hgp : graftEquiv i p <;> simp [hgp, K, G])
      hdisj (graftTupleDep T.linkHomology i x y)
      (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
        (K := fun j => (T.spherical.diagram (links j)).diagram.complex) i
        (G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex) x y)
      (fun p => by
        have h1 := graftTupleDep_heq T.linkHomology i x y p
        have h2 := graftTupleDep_heq
          (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
          (K := fun j => (T.spherical.diagram (links j)).diagram.complex) i
          (G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex) x y p
        refine h1.trans (HEq.trans ?_ h2.symm)
        cases graftEquiv i p <;> simp [sumDep])
  rw [heq, closedSplitKunnethN_subst_ordered T.tee_transcendental K i G x y,
    closedSplitKunnethN_insertShift T.tee_transcendental K i q (pInner.equiv.hom ≫ ψInner) x
      (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))]
  have hinner :
      FoamCat.Reduced.mapFromShift Diagram.vacuum q (pInner.equiv.hom ≫ ψInner)
          (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y)) =
        T.cobordismMap shellInner
          (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom
            (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))) := by
    rw [FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
    rfl
  rw [hinner]
  refine congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pOuter.equiv.hom)
    (congrArg (closedSplitKunnethN T.tee_transcendental K)
      (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_)))
  by_cases hj : j = i
  · subst hj; simp [insertAt]; rfl
  · simp [insertAt, hj]

/-- General reindexed substitution chain map from `incomingGrafted` to `incomingOuter`
(quantum shift `T.spherical.quantumDegree shellInner`) for any target enumeration
`p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m` and pointwise link matching `hlink`
(MWW Theorem 5.2; F l.207–210, 1294–1302). -/
def substChainMap {n m m' : ℕ} {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation graftedLinks incomingGrafted) :
    (T.spherical.diagram incomingGrafted).diagram.complex ⟶
      (FoamCat.shiftCx (T.spherical.quantumDegree shellInner)).obj
        ((T.spherical.diagram incomingOuter).diagram.complex) :=
  let K := fun j => (T.spherical.diagram (links j)).diagram.complex
  let G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex
  let q := T.spherical.quantumDegree shellInner
  let mInner := (T.spherical.presents incomingInner (links i) shellInner).choose
  let ψInner : (T.spherical.diagram incomingInner).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (K i) :=
    (T.spherical.film mInner).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization (links i) q).hom
  have hdisj : disjointUnion (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex) =
      disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p) := by
    congr 1
    funext r
    rw [hlink r]
    cases hpr : p r <;> simp [hpr, K, G]
  ((pGrafted.equiv.inv ≫
      (eqToIso hdisj).hom ≫
      (disjointUnionSubstReindexIso K i G p).hom) ≫
    disjointUnionInsertShift K i q (pInner.equiv.hom ≫ ψInner)) ≫
    (FoamCat.shiftCx q).map pOuter.equiv.hom

/-- Induced homology map of `substChainMap`. -/
def substHomologyMap {n m m' : ℕ} {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation graftedLinks incomingGrafted) :
    T.linkHomology incomingGrafted →ₗ[k] T.linkHomology incomingOuter :=
  FoamCat.Reduced.mapFromShift Diagram.vacuum (T.spherical.quantumDegree shellInner)
    (substChainMap i p hlink pOuter pInner shellInner pGrafted)

/-- **General substitution coherence on `T.linkHomology`** with any position key `pos` strictly
monotone in graft order (MWW Theorem 5.2; F l.207–210, 1294–1302). -/
theorem states_subst_of_strictMono {n m m' : ℕ} {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation graftedLinks incomingGrafted)
    (outer : Fin n → ℤ) (inner : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (links j.val))
    (y : ∀ a : Fin m, T.linkHomology (innerLinks a))
    (z : ∀ q : Fin m', T.linkHomology (graftedLinks q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m, HEq (z (p.symm (.inr a))) (y a))
    (hx : ∀ j : {j : Fin n // j ≠ i}, x j ∈ T.linkGrade (links j.val) (outer j.val))
    (hy : ∀ a : Fin m, y a ∈ T.linkGrade (innerLinks a) (inner a))
    (pos : {j : Fin n // j ≠ i} ⊕ Fin m → ℕ)
    (hpos : ∀ u v, pos u < pos v ↔ graftKey i u < graftKey i v) :
    substHomologyMap i p hlink pOuter pInner shellInner pGrafted
        (pGrafted.states (PiTensorProduct.tprod k z)) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
          pos (Fin.val ∘ p.symm) : ℤ) : k) •
        pOuter.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology i x
            (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k y))))) := by
  let K := fun j => (T.spherical.diagram (links j)).diagram.complex
  let G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex
  let q := T.spherical.quantumDegree shellInner
  let mInner := (T.spherical.presents incomingInner (links i) shellInner).choose
  let ψInner : (T.spherical.diagram incomingInner).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (K i) :=
    (T.spherical.film mInner).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization (links i) q).hom
  have hdisj : disjointUnion (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex) =
      disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p) := by
    congr 1
    funext r
    rw [hlink r]
    cases hpr : p r <;> simp [hpr, K, G]
  simp only [substHomologyMap, substChainMap, states_apply]
  rw [FoamCat.Reduced.mapFromShift_comp_right, LinearMap.comp_apply,
    FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
  simp only [FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hinv : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.hom u) = u := fun u => by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum pGrafted.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have heq : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
      (closedSplitKunnethN T.tee_transcendental
        (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex)
        (PiTensorProduct.tprod k z)) =
      closedSplitKunnethN T.tee_transcendental
        (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
        (PiTensorProduct.tprod k (fun r : Fin m' =>
          sumDep (γ := fun s =>
            (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))) :=
    closedSplitKunnethN_eqToIso_of_eq T.tee_transcendental rfl
      (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex)
      (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
      (fun r => by simp only [Fin.cast_refl]; rw [hlink r]; cases hpr : p r <;> simp [hpr, K, G])
      hdisj z
      (fun r => sumDep (γ := fun s =>
        (FoamCat.Reduced.homComplex Diagram.vacuum
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))
      (fun r => by
        change HEq (z r)
          (sumDep (γ := fun s =>
            (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))
        cases hpr : p r with
        | inl j =>
          have hidx : p.symm (.inl j) = r := by rw [← hpr, p.symm_apply_apply]
          have h := hzLeft j
          rw [hidx] at h
          exact h
        | inr a =>
          have hidx : p.symm (.inr a) = r := by rw [← hpr, p.symm_apply_apply]
          have h := hzRight a
          rw [hidx] at h
          exact h)
  rw [heq,
    closedSplitKunnethN_subst_of_strictMono T.tee_transcendental K i G p outer inner x y
      hx hy pos hpos,
    map_smul, map_smul,
    closedSplitKunnethN_insertShift T.tee_transcendental K i q (pInner.equiv.hom ≫ ψInner) x
      (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))]
  have hinner :
      FoamCat.Reduced.mapFromShift Diagram.vacuum q (pInner.equiv.hom ≫ ψInner)
          (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y)) =
        T.cobordismMap shellInner
          (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom
            (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))) := by
    rw [FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
    rfl
  rw [hinner]
  refine congrArg (((Lasagna.SignedInputs.signOfPositions
      (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
      pos (Fin.val ∘ p.symm) : ℤ) : k) • ·) ?_
  refine congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pOuter.equiv.hom)
    (congrArg (closedSplitKunnethN T.tee_transcendental K)
      (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_)))
  by_cases hj : j = i
  · subst hj; simp [insertAt]; rfl
  · simp [insertAt, hj]

/-- **Flagship substitution / grafting coherence on `T.linkHomology`** with `Filling.graftPosition`
(MWW Theorem 5.2; F l.207–210, 1294–1302; `Filling.SignedSubst.homogeneous`). -/
theorem states_subst {n m m' : ℕ} {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation graftedLinks incomingGrafted)
    (outer : Fin n → ℤ) (inner : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (links j.val))
    (y : ∀ a : Fin m, T.linkHomology (innerLinks a))
    (z : ∀ q : Fin m', T.linkHomology (graftedLinks q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m, HEq (z (p.symm (.inr a))) (y a))
    (hx : ∀ j : {j : Fin n // j ≠ i}, x j ∈ T.linkGrade (links j.val) (outer j.val))
    (hy : ∀ a : Fin m, y a ∈ T.linkGrade (innerLinks a) (inner a)) :
    substHomologyMap i p hlink pOuter pInner shellInner pGrafted
        (pGrafted.states (PiTensorProduct.tprod k z)) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
          (Filling.graftPosition i) (Fin.val ∘ p.symm) : ℤ) : k) •
        pOuter.states (PiTensorProduct.tprod k
          (insertAt T.linkHomology i x
            (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k y))))) :=
  states_subst_of_strictMono i p hlink pOuter pInner shellInner pGrafted outer inner x y z
    hzLeft hzRight hx hy (Filling.graftPosition i)
    (fun u v => by cases u <;> cases v <;> exact Iff.rfl)

/-- **Ordered substitution / grafting coherence on `T.linkHomology`** for any target enumeration
`p` strictly monotone in `Filling.graftPosition i`, for arbitrary (not necessarily homogeneous)
classes (`Filling.SignedSubst.ordered`, F l.207–210). -/
theorem states_subst_unsigned {n m m' : ℕ} {links : Fin n → FramedLink} (i : Fin n)
    {innerLinks : Fin m → FramedLink} {graftedLinks : Fin m' → FramedLink}
    {incomingOuter incomingInner incomingGrafted : FramedLink}
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (hp : StrictMono (Filling.graftPosition i ∘ p))
    (hlink : ∀ q : Fin m',
      graftedLinks q = Sum.elim (fun j : {j : Fin n // j ≠ i} => links j.val) innerLinks (p q))
    (pOuter : T.SplitLinkPresentation links incomingOuter)
    (pInner : T.SplitLinkPresentation innerLinks incomingInner)
    (shellInner : SphericalCobordism incomingInner (links i))
    (pGrafted : T.SplitLinkPresentation graftedLinks incomingGrafted)
    (x : ∀ j : {j : Fin n // j ≠ i}, T.linkHomology (links j.val))
    (y : ∀ a : Fin m, T.linkHomology (innerLinks a))
    (z : ∀ q : Fin m', T.linkHomology (graftedLinks q))
    (hzLeft : ∀ j : {j : Fin n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin m, HEq (z (p.symm (.inr a))) (y a)) :
    substHomologyMap i p hlink pOuter pInner shellInner pGrafted
        (pGrafted.states (PiTensorProduct.tprod k z)) =
      pOuter.states (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x
          (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k y))))) := by
  let K := fun j => (T.spherical.diagram (links j)).diagram.complex
  let G := fun a => (T.spherical.diagram (innerLinks a)).diagram.complex
  let q := T.spherical.quantumDegree shellInner
  let mInner := (T.spherical.presents incomingInner (links i) shellInner).choose
  let ψInner : (T.spherical.diagram incomingInner).diagram.complex ⟶
      (FoamCat.shiftCx q).obj (K i) :=
    (T.spherical.film mInner).rawMap T.signedMovies.eventMap ≫
      (T.spherical.targetNormalization (links i) q).hom
  have hdisj : disjointUnion (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex) =
      disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p) := by
    congr 1
    funext r
    rw [hlink r]
    cases hpr : p r <;> simp [hpr, K, G]
  simp only [substHomologyMap, substChainMap, states_apply]
  rw [FoamCat.Reduced.mapFromShift_comp_right, LinearMap.comp_apply,
    FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
  simp only [FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hinv : ∀ u, FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.inv
      (FoamCat.Reduced.mapFrom Diagram.vacuum pGrafted.equiv.hom u) = u := fun u => by
    rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
      FoamCat.Reduced.mapFrom_homotopic Diagram.vacuum pGrafted.equiv.hom_inv,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  rw [hinv]
  have heq : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hdisj).hom
      (closedSplitKunnethN T.tee_transcendental
        (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex)
        (PiTensorProduct.tprod k z)) =
      closedSplitKunnethN T.tee_transcendental
        (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
        (PiTensorProduct.tprod k (fun r : Fin m' =>
          sumDep (γ := fun s =>
            (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))) :=
    closedSplitKunnethN_eqToIso_of_eq T.tee_transcendental rfl
      (fun r => (T.spherical.diagram (graftedLinks r)).diagram.complex)
      (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
      (fun r => by simp only [Fin.cast_refl]; rw [hlink r]; cases hpr : p r <;> simp [hpr, K, G])
      hdisj z
      (fun r => sumDep (γ := fun s =>
        (FoamCat.Reduced.homComplex Diagram.vacuum
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))
      (fun r => by
        change HEq (z r)
          (sumDep (γ := fun s =>
            (FoamCat.Reduced.homComplex Diagram.vacuum
              (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p r))
        cases hpr : p r with
        | inl j =>
          have hidx : p.symm (.inl j) = r := by rw [← hpr, p.symm_apply_apply]
          have h := hzLeft j
          rw [hidx] at h
          exact h
        | inr a =>
          have hidx : p.symm (.inr a) = r := by rw [← hpr, p.symm_apply_apply]
          have h := hzRight a
          rw [hidx] at h
          exact h)
  have hp' : StrictMono (graftKey i ∘ p) := fun a b hab => by
    have h := hp hab
    change graftKey i (p a) < graftKey i (p b)
    cases hpa : p a <;> cases hpb : p b <;>
      simpa only [Function.comp_apply, hpa, hpb, Filling.graftPosition, graftKey] using h
  rw [heq,
    closedSplitKunnethN_subst_of_strictMono_unsigned T.tee_transcendental K i G p hp' x y,
    closedSplitKunnethN_insertShift T.tee_transcendental K i q (pInner.equiv.hom ≫ ψInner) x
      (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))]
  have hinner :
      FoamCat.Reduced.mapFromShift Diagram.vacuum q (pInner.equiv.hom ≫ ψInner)
          (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y)) =
        T.cobordismMap shellInner
          (FoamCat.Reduced.mapFrom Diagram.vacuum pInner.equiv.hom
            (closedSplitKunnethN T.tee_transcendental G (PiTensorProduct.tprod k y))) := by
    rw [FoamCat.Reduced.mapFromShift_comp_left, LinearMap.comp_apply]
    rfl
  rw [hinner]
  refine congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum pOuter.equiv.hom)
    (congrArg (closedSplitKunnethN T.tee_transcendental K)
      (congrArg (PiTensorProduct.tprod k) (funext fun j => ?_)))
  by_cases hj : j = i
  · subst hj; simp [insertAt]; rfl
  · simp [insertAt, hj]

end SplitLinkPresentation

end ExoticS4.FunctorialGl2Theory

/-! ### Part 6: `KhovanovBallReading` reindexing and grafting evaluation laws -/

namespace ExoticS4.KhovanovBallReading

open Gl2.Tangle Movie FunctorialGl2Theory FunctorialGl2Theory.SplitLinkPresentation
open scoped TensorProduct

variable {k : Type} [Field k] {T : FunctorialGl2Theory k}

private theorem signOfPositions_comp_perm_eq {n : ℕ} (h : Fin n → ℤ)
    (e : Equiv.Perm (Fin n)) :
    Lasagna.SignedInputs.signOfPositions (h ∘ e) Fin.val (Fin.val ∘ e) =
      Lasagna.SignedInputs.sign h (Equiv.refl _) e := by
  have h1 : (Fin.val : Fin n → ℕ) = (Fin.val ∘ e.symm) ∘ e := funext fun j => by simp
  have h2 : Lasagna.SignedInputs.sign h (Equiv.refl _) e =
      Lasagna.SignedInputs.signOfPositions h Fin.val (Fin.val ∘ e.symm) := rfl
  rw [h2, ← signOfPositions_equiv e h Fin.val (Fin.val ∘ e.symm),
    signOfPositions_symm (h ∘ e), ← h1]

/-- Evaluate a `KhovanovBallReading` of `F.geometry` on the pure tensor of `F`'s labels
(F l.203–210). -/
def evalFilling {ℓ : FramedLink} (F : BallFilling T.linkHomology ℓ)
    (r : KhovanovBallReading T F.geometry) : T.linkHomology ℓ :=
  r.evaluate (PiTensorProduct.tprod k F.label)

/-- **Reindexing law for `KhovanovBallReading.evaluate`** (MWW Theorem 5.2; F l.203–209,
1294–1302): whenever the exterior shell cobordisms compose compatibly with the permutation
cobordism `c`, reindexing homogeneous inputs multiplies evaluation by
`Lasagna.SignedInputs.signOfPositions`. -/
theorem evaluate_reindex {ℓ incoming incoming' : FramedLink}
    {B : BallFilling (fun _ => Unit) ℓ} {m : ℕ} (e : Fin m ≃ Fin B.n)
    (p : T.SplitLinkPresentation B.link incoming)
    (shell : SphericalCobordism incoming ℓ)
    (p' : T.SplitLinkPresentation (B.reindex e).link incoming')
    (shell' : SphericalCobordism incoming' ℓ)
    (c : SphericalCobordism incoming' incoming)
    (hc : T.cobordismMap c = permIsoMap e (fun _ => rfl) p' p)
    (hcomp : T.cobordismMap shell' = (T.cobordismMap shell).comp (T.cobordismMap c))
    (degree : Fin m → ℤ)
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i))
    (hx : ∀ j : Fin m, x (e j) ∈ T.linkGrade (B.link (e j)) (degree j)) :
    (p'.toReading shell').evaluate (PiTensorProduct.tprod k (fun j => x (e j))) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        (p.toReading shell).evaluate (PiTensorProduct.tprod k x) := by
  change T.cobordismMap shell' (p'.states (PiTensorProduct.tprod k (fun j : Fin m => x (e j)))) =
    ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
      T.cobordismMap shell (p.states (PiTensorProduct.tprod k x))
  rw [hcomp, LinearMap.comp_apply, hc]
  exact (congrArg (T.cobordismMap shell)
    (permIsoMap_states_perm e (fun _ => rfl) p' p degree
      (fun j : Fin m => x (e j)) x (fun _ => HEq.rfl) hx)).trans (map_smul _ _ _)

/-- **Permutation reindexing law matching `DiskTurnBallReadings.reindex_op`**
(F l.203–207, 1283–1302): for `e : Equiv.Perm (Fin B.n)` and bidegree-homogeneous inputs,
reindexing multiplies evaluation by `Lasagna.SignedInputs.sign h (Equiv.refl _) e`. -/
theorem evaluate_reindex_perm {ℓ incoming incoming' : FramedLink}
    {B : BallFilling (fun _ => Unit) ℓ} (e : Equiv.Perm (Fin B.n))
    (p : T.SplitLinkPresentation B.link incoming)
    (shell : SphericalCobordism incoming ℓ)
    (p' : T.SplitLinkPresentation (B.reindex e).link incoming')
    (shell' : SphericalCobordism incoming' ℓ)
    (c : SphericalCobordism incoming' incoming)
    (hc : T.cobordismMap c = permIsoMap e (fun _ => rfl) p' p)
    (hcomp : T.cobordismMap shell' = (T.cobordismMap shell).comp (T.cobordismMap c))
    (h q : Fin B.n → ℤ)
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i))
    (hx : ∀ i : Fin B.n, x i ∈ (T.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    (p'.toReading shell').evaluate (PiTensorProduct.tprod k (fun j => x (e j))) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) •
        (p.toReading shell).evaluate (PiTensorProduct.tprod k x) := by
  have hx' : ∀ j : Fin B.n, x (e j) ∈ T.linkGrade (B.link (e j)) ((h ∘ e) j) := fun j =>
    le_iSup ((T.linkComplex (B.link (e j))).Hdeg (h (e j))) (q (e j)) (hx (e j))
  rw [← signOfPositions_comp_perm_eq h e]
  exact evaluate_reindex e p shell p' shell' c hc hcomp (h ∘ e) x hx'

/-- Order-preserving reindexing preserves `KhovanovBallReading.evaluate` without sign for
arbitrary (not necessarily homogeneous) inputs. -/
theorem evaluate_reindex_of_strictMono {ℓ incoming incoming' : FramedLink}
    {B : BallFilling (fun _ => Unit) ℓ} {m : ℕ} (e : Fin m ≃ Fin B.n) (he : StrictMono e)
    (p : T.SplitLinkPresentation B.link incoming)
    (shell : SphericalCobordism incoming ℓ)
    (p' : T.SplitLinkPresentation (B.reindex e).link incoming')
    (shell' : SphericalCobordism incoming' ℓ)
    (c : SphericalCobordism incoming' incoming)
    (hc : T.cobordismMap c = permIsoMap e (fun _ => rfl) p' p)
    (hcomp : T.cobordismMap shell' = (T.cobordismMap shell).comp (T.cobordismMap c))
    (x : ∀ i : Fin B.n, T.linkHomology (B.link i)) :
    (p'.toReading shell').evaluate (PiTensorProduct.tprod k (fun j => x (e j))) =
      (p.toReading shell).evaluate (PiTensorProduct.tprod k x) := by
  change T.cobordismMap shell' (p'.states (PiTensorProduct.tprod k (fun j : Fin m => x (e j)))) =
    T.cobordismMap shell (p.states (PiTensorProduct.tprod k x))
  rw [hcomp, LinearMap.comp_apply, hc]
  exact congrArg (T.cobordismMap shell)
    (permIsoMap_states_of_strictMono e he (fun _ => rfl) p' p
      (fun j : Fin m => x (e j)) x (fun _ => HEq.rfl))

/-- **Signed isotopy law for `KhovanovBallReading.evaluate`** (`KhovanovLasagnaLaws.isotopic`;
MWW Theorem 5.2, F l.203–209, 1294–1302): covers both the ordered (arbitrary labels) and
homogeneous (Koszul-signed) cases of `Filling.SignedIsotopy`. -/
theorem evaluate_signedIsotopy {ℓ incoming incoming' : FramedLink}
    (F F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hiso : F.SignedIsotopy T.linkGrade F' ε)
    (pF : T.SplitLinkPresentation F.link incoming)
    (shellF : SphericalCobordism incoming ℓ)
    (pF' : T.SplitLinkPresentation F'.link incoming')
    (shellF' : SphericalCobordism incoming' ℓ)
    (hcomp : ∀ (e : Fin F.n ≃ Fin F'.n) (hlink : ∀ j : Fin F.n, F.link j = F'.link (e j)),
      T.cobordismMap shellF = (T.cobordismMap shellF').comp (permIsoMap e hlink pF pF')) :
    evalFilling F (pF.toReading (F := F.geometry) shellF) =
      ((ε : ℤ) : k) • evalFilling F' (pF'.toReading (F := F'.geometry) shellF') := by
  change T.cobordismMap shellF (pF.states (PiTensorProduct.tprod k F.label)) =
    ((ε : ℤ) : k) • T.cobordismMap shellF' (pF'.states (PiTensorProduct.tprod k F'.label))
  cases hiso with
  | ordered h he =>
    rename_i Φ e
    have hlink : ∀ j : Fin F.n, F.link j = F'.link (e j) := fun j =>
      (congrArg Sigma.fst (h.2.1 j)).symm
    have hlabel : ∀ j : Fin F.n, HEq (F.label j) (F'.label (e j)) := fun j =>
      (Sigma.ext_iff.mp (h.2.1 j)).2.symm
    simp only [Units.val_one, Int.cast_one, one_smul, hcomp e hlink, LinearMap.comp_apply]
    exact congrArg (T.cobordismMap shellF')
      (permIsoMap_states_of_strictMono e he hlink pF pF' F.label F'.label hlabel)
  | homogeneous h degree hd =>
    rename_i Φ e
    have hlink : ∀ j : Fin F.n, F.link j = F'.link (e j) := fun j =>
      (congrArg Sigma.fst (h.2.1 j)).symm
    have hlabel : ∀ j : Fin F.n, HEq (F.label j) (F'.label (e j)) := fun j =>
      (Sigma.ext_iff.mp (h.2.1 j)).2.symm
    have hd' : ∀ j : Fin F.n, F'.label (e j) ∈ T.linkGrade (F'.link (e j)) (degree j) := fun j => by
      have htr : ∀ {a b : FramedLink} (hab : a = b) {u : T.linkHomology a} {v : T.linkHomology b}
          (_ : HEq u v), u ∈ T.linkGrade a (degree j) → v ∈ T.linkGrade b (degree j) := by
        intro a b hab u v huv hu; subst hab; cases eq_of_heq huv; exact hu
      exact htr (hlink j) (hlabel j) (hd j)
    rw [hcomp e hlink, LinearMap.comp_apply,
      permIsoMap_states_perm e hlink pF pF' degree F.label F'.label hlabel hd', map_smul]

/-- **Graft-order substitution law for `KhovanovBallReading.evaluate`** (unsigned, arbitrary
classes; MWW Theorem 5.2, F l.207–210). -/
theorem evaluate_graft_ordered {ℓ incomingOuter incomingInner incomingGrafted : FramedLink}
    {F : BallFilling (fun _ => Unit) ℓ} (i : Fin F.n)
    {G : BallFilling (fun _ => Unit) (F.link i)}
    {F' : BallFilling (fun _ => Unit) ℓ}
    (p : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n)
    (hp : StrictMono (Filling.graftPosition i ∘ p))
    (hlink : ∀ q : Fin F'.n,
      F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q))
    (pOuter : T.SplitLinkPresentation F.link incomingOuter)
    (shellOuter : SphericalCobordism incomingOuter ℓ)
    (pInner : T.SplitLinkPresentation G.link incomingInner)
    (shellInner : SphericalCobordism incomingInner (F.link i))
    (pGrafted : T.SplitLinkPresentation F'.link incomingGrafted)
    (shellGrafted : SphericalCobordism incomingGrafted ℓ)
    (hcomp : T.cobordismMap shellGrafted =
      (T.cobordismMap shellOuter).comp
        (substHomologyMap i p hlink pOuter pInner shellInner pGrafted))
    (x : ∀ j : {j : Fin F.n // j ≠ i}, T.linkHomology (F.link j.val))
    (y : ∀ a : Fin G.n, T.linkHomology (G.link a))
    (z : ∀ q : Fin F'.n, T.linkHomology (F'.link q))
    (hzLeft : ∀ j : {j : Fin F.n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin G.n, HEq (z (p.symm (.inr a))) (y a)) :
    (pOuter.toReading shellOuter).evaluate (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x
          ((pInner.toReading shellInner).evaluate (PiTensorProduct.tprod k y)))) =
      (pGrafted.toReading shellGrafted).evaluate (PiTensorProduct.tprod k z) := by
  simp only [toReading_evaluate, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomp]
  exact (congrArg (T.cobordismMap shellOuter)
    (states_subst_unsigned i p hp hlink pOuter pInner shellInner pGrafted
      x y z hzLeft hzRight)).symm

/-- **Grafting law for `KhovanovBallReading.evaluate`** (MWW Theorem 5.2; F l.207–210,
1294–1302; `KhovanovLasagnaLaws.graft`): given geometric cobordism composition compatibility
between the outer, inner, and grafted shells, evaluating `rOuter` on the updated label
`rInner.evaluate vInner` equals `((ε : ℤ) : k) • rGrafted.evaluate vGrafted`, with `ε` the exact
`Filling.graftPosition` Koszul sign. -/
theorem evaluate_graft {ℓ incomingOuter incomingInner incomingGrafted : FramedLink}
    {F : BallFilling (fun _ => Unit) ℓ} (i : Fin F.n)
    {G : BallFilling (fun _ => Unit) (F.link i)}
    {F' : BallFilling (fun _ => Unit) ℓ}
    (p : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n)
    (hlink : ∀ q : Fin F'.n,
      F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q))
    (pOuter : T.SplitLinkPresentation F.link incomingOuter)
    (shellOuter : SphericalCobordism incomingOuter ℓ)
    (pInner : T.SplitLinkPresentation G.link incomingInner)
    (shellInner : SphericalCobordism incomingInner (F.link i))
    (pGrafted : T.SplitLinkPresentation F'.link incomingGrafted)
    (shellGrafted : SphericalCobordism incomingGrafted ℓ)
    (hcomp : T.cobordismMap shellGrafted =
      (T.cobordismMap shellOuter).comp
        (substHomologyMap i p hlink pOuter pInner shellInner pGrafted))
    (outer : Fin F.n → ℤ) (inner : Fin G.n → ℤ)
    (x : ∀ j : {j : Fin F.n // j ≠ i}, T.linkHomology (F.link j.val))
    (y : ∀ a : Fin G.n, T.linkHomology (G.link a))
    (z : ∀ q : Fin F'.n, T.linkHomology (F'.link q))
    (hzLeft : ∀ j : {j : Fin F.n // j ≠ i}, HEq (z (p.symm (.inl j))) (x j))
    (hzRight : ∀ a : Fin G.n, HEq (z (p.symm (.inr a))) (y a))
    (hx : ∀ j : {j : Fin F.n // j ≠ i}, x j ∈ T.linkGrade (F.link j.val) (outer j.val))
    (hy : ∀ a : Fin G.n, y a ∈ T.linkGrade (G.link a) (inner a)) :
    (pOuter.toReading shellOuter).evaluate (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x
          ((pInner.toReading shellInner).evaluate (PiTensorProduct.tprod k y)))) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => outer j.val) inner)
          (Filling.graftPosition i) (Fin.val ∘ p.symm) : ℤ) : k) •
        (pGrafted.toReading shellGrafted).evaluate (PiTensorProduct.tprod k z) := by
  let ε : ℤˣ := Lasagna.SignedInputs.signOfPositions
    (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => outer j.val) inner)
    (Filling.graftPosition i) (Fin.val ∘ p.symm)
  have hsq : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> simp
  have hfwd : (pGrafted.toReading shellGrafted).evaluate (PiTensorProduct.tprod k z) =
      ((ε : ℤ) : k) • (pOuter.toReading shellOuter).evaluate (PiTensorProduct.tprod k
        (insertAt T.linkHomology i x
          ((pInner.toReading shellInner).evaluate (PiTensorProduct.tprod k y)))) := by
    simp only [toReading_evaluate, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcomp]
    rw [states_subst i p hlink pOuter pInner shellInner pGrafted outer inner x y z
      hzLeft hzRight hx hy, map_smul]
  have hmul := congrArg (((ε : ℤ) : k) • ·) hfwd
  rw [smul_smul, hsq, one_smul] at hmul
  exact hmul.symm

/-- **Signed ball-substitution law for `KhovanovBallReading.evaluate`**
(`KhovanovLasagnaLaws.graft`; MWW Theorem 5.2, F l.207–210, 1294–1302): discharges both the
ordered (arbitrary labels) and homogeneous (Koszul-signed) cases of `Filling.SignedSubst`. -/
theorem evaluate_signedSubst {ℓ incomingOuter incomingInner incomingGrafted : FramedLink}
    (F : BallFilling T.linkHomology ℓ) (i : Fin F.n)
    (G : BallFilling T.linkHomology (F.link i))
    (F' : BallFilling T.linkHomology ℓ) {ε : ℤˣ}
    (hsubst : F.SignedSubst T.linkGrade i G F' ε)
    (pOuter : T.SplitLinkPresentation F.link incomingOuter)
    (shellOuter : SphericalCobordism incomingOuter ℓ)
    (pInner : T.SplitLinkPresentation G.link incomingInner)
    (shellInner : SphericalCobordism incomingInner (F.link i))
    (pGrafted : T.SplitLinkPresentation F'.link incomingGrafted)
    (shellGrafted : SphericalCobordism incomingGrafted ℓ)
    (hv : evalFilling G (pInner.toReading (F := G.geometry) shellInner) = F.label i)
    (hcomp : ∀ (p : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n)
      (hlink : ∀ q : Fin F'.n,
        F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q)),
      T.cobordismMap shellGrafted =
        (T.cobordismMap shellOuter).comp
          (substHomologyMap i p hlink pOuter pInner shellInner pGrafted)) :
    evalFilling F (pOuter.toReading (F := F.geometry) shellOuter) =
      ((ε : ℤ) : k) • evalFilling F' (pGrafted.toReading (F := F'.geometry) shellGrafted) := by
  have hv' : T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k G.label)) =
      F.label i := hv
  have hFlabel : insertAt T.linkHomology i (fun j : {j : Fin F.n // j ≠ i} => F.label j.val)
      (T.cobordismMap shellInner (pInner.states (PiTensorProduct.tprod k G.label))) = F.label := by
    rw [hv', insertAt_eq_update, Function.update_eq_self]
  change T.cobordismMap shellOuter (pOuter.states (PiTensorProduct.tprod k F.label)) =
    ((ε : ℤ) : k) •
      T.cobordismMap shellGrafted (pGrafted.states (PiTensorProduct.tprod k F'.label))
  cases hsubst with
  | ordered hord =>
    obtain ⟨p, hp, hsalong⟩ := hord
    have hlink : ∀ q : Fin F'.n,
        F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q) :=
      fun q => by
        cases hq : p q with
        | inl j =>
          have htag := (hsalong.1 j).1
          have hidx : p.symm (.inl j) = q := by rw [← hq, p.symm_apply_apply]
          rw [hidx] at htag
          exact congrArg Sigma.fst htag
        | inr a =>
          have htag := (hsalong.2.1 a).1
          have hidx : p.symm (.inr a) = q := by rw [← hq, p.symm_apply_apply]
          rw [hidx] at htag
          exact congrArg Sigma.fst htag
    have hzLeft : ∀ j : {j : Fin F.n // j ≠ i}, HEq (F'.label (p.symm (.inl j))) (F.label j.val) :=
      fun j => (Sigma.ext_iff.mp (hsalong.1 j).1).2
    have hzRight : ∀ a : Fin G.n, HEq (F'.label (p.symm (.inr a))) (G.label a) :=
      fun a => (Sigma.ext_iff.mp (hsalong.2.1 a).1).2
    rw [Units.val_one, Int.cast_one, one_smul, hcomp p hlink, LinearMap.comp_apply,
      states_subst_unsigned i p hp hlink pOuter pInner shellInner pGrafted
        (fun j => F.label j.val) G.label F'.label hzLeft hzRight, hFlabel]
  | homogeneous hsalong outer inner ho hi =>
    rename_i p
    have hlink : ∀ q : Fin F'.n,
        F'.link q = Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.link j.val) G.link (p q) :=
      fun q => by
        cases hq : p q with
        | inl j =>
          have htag := (hsalong.1 j).1
          have hidx : p.symm (.inl j) = q := by rw [← hq, p.symm_apply_apply]
          rw [hidx] at htag
          exact congrArg Sigma.fst htag
        | inr a =>
          have htag := (hsalong.2.1 a).1
          have hidx : p.symm (.inr a) = q := by rw [← hq, p.symm_apply_apply]
          rw [hidx] at htag
          exact congrArg Sigma.fst htag
    have hzLeft : ∀ j : {j : Fin F.n // j ≠ i}, HEq (F'.label (p.symm (.inl j))) (F.label j.val) :=
      fun j => (Sigma.ext_iff.mp (hsalong.1 j).1).2
    have hzRight : ∀ a : Fin G.n, HEq (F'.label (p.symm (.inr a))) (G.label a) :=
      fun a => (Sigma.ext_iff.mp (hsalong.2.1 a).1).2
    let ε₀ : ℤˣ := Lasagna.SignedInputs.signOfPositions
      (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => outer j.val) inner)
      (Filling.graftPosition i) (Fin.val ∘ p.symm)
    have hsq : ((ε₀ : ℤ) : k) * ((ε₀ : ℤ) : k) = 1 := by
      rcases Int.units_eq_one_or ε₀ with hε | hε <;> rw [hε] <;> simp
    have hfwd :
        T.cobordismMap shellGrafted (pGrafted.states (PiTensorProduct.tprod k F'.label)) =
          ((ε₀ : ℤ) : k) •
            T.cobordismMap shellOuter (pOuter.states (PiTensorProduct.tprod k F.label)) := by
      rw [hcomp p hlink, LinearMap.comp_apply,
        states_subst i p hlink pOuter pInner shellInner pGrafted outer inner
          (fun j => F.label j.val) G.label F'.label hzLeft hzRight (fun j => ho j.val) hi,
        hFlabel, map_smul]
    have hmul := congrArg (((ε₀ : ℤ) : k) • ·) hfwd
    rw [smul_smul, hsq, one_smul] at hmul
    exact hmul.symm

end ExoticS4.KhovanovBallReading
