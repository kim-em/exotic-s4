/- Matching foam normal forms and homogeneous reduction (F Lemma 2.2, l.1201–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.ClosedStates
public import ExoticS4.Lib.Gl2.Tangle.MatchingGenerators

/-! # Matching spanning in every quantum degree

Close the source matching against itself. The source then has one circle per
boundary interval, and the target has the cycles of the relative permutation.
The closed-state preservation theorem of `ClosedStates.lean` gives exactly the
normalized arc lattice, with the bending shift of F l.1229–1231. This proves
the upper inclusion without a foam/MOY rank input. The constructive lower
inclusion from `MatchingGenerators.lean` then supplies the homogeneous Hom
isomorphisms.

The isomorphisms preserve the actual degree-four T relation and descend to
the homogeneous Hom modules of the actual `FoamCat₀` quotient. No identification
of the resulting shifted graded category with the existing total `Arc₀` category,
or its dg comparison, is asserted in this module.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
namespace ExoticS4.Gl2.Tangle.MatchingModel
open CategoryTheory Equiv Web TauCeti
variable {E : Type} [Fintype E] [DecidableEq E] {R : Type} [CommRing R]
  [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

omit [DecidableEq E] in
/-- The bending shift changes closed state degree into matching Hom degree (F l.1229–1231). -/
theorem closedDegree_eq_arcDegree (a b : Arc P k E) (d : ℤ) :
    P.closedDegree (k := k) (b.perm⁻¹ * a.perm) (-(Fintype.card E : ℤ) + d) =
      arcDegree P a b d := by
  classical
  simp only [Pigments.closedDegree, arcDegree, orbitCount_def, Nat.card_eq_fintype_card]
  refine iSup_congr fun n => ?_
  congr 1
  exact propext (by omega)

omit [Fintype E] [DecidableEq E] in
/-- Closing against the source matching leaves the relative permutation (F Lemma 2.2,
l.1206–1209). -/
theorem reglue_matching_next (a b : Perm E) :
    ((web b).reglue a).next = b⁻¹ * a := by
  exact Equiv.ext fun p => congrArg (fun q => b.symm q)
    (a.viaEmbedding_apply (Function.Embedding.refl E) p)

/-- Every actual matching foam decodes integrally in its actual quantum degree (F Lemma 2.2,
l.1201–1232). -/
theorem decode_mem_arcDegree (a b : Arc P k E) (d : ℤ)
    {M : Matrix (E → Bool) (E → Bool) R}
    (h : IsFoam P k (web a.perm) (web b.perm) d M) : decode (k := k) P M ∈ arcDegree P a b d := by
  let V := ((web b.perm).reglue a.perm).reindex (Function.Embedding.ofIsEmpty : Empty ↪ E)
  have hc := (h.reglue a.perm).reindex (Function.Embedding.ofIsEmpty : Empty ↪ E)
  rw [close_matching_self] at hc
  have hp : (closedIdentityWeb (E := E)).proj = (1 : Matrix (E → Bool) (E → Bool) R) := by
    simp [Web.proj, chi_pos (closedIdentityWeb_adm (E := E) _)]
  have hc' : IsFoam P k (closedIdentityWeb (E := E)) V d M := by
    simpa only [hp, Matrix.one_mul] using hc
  have hl : P.lam (1 : Perm E) ∈
      P.closedDegree (k := k) (1 : Perm E) (-(orbitCount (1 : Perm E) : ℤ)) := by
    rw [P.closedDegree_low_eq_span]
    exact Submodule.mem_span_singleton_self _
  have hs := hc'.closedStates (-(orbitCount (1 : Perm E) : ℤ)) ⟨P.lam 1, hl, rfl⟩
  have hact : stateAction (k := k) M (P.lam (1 : Perm E)) = decode (k := k) P M := by
    funext σ
    change Matrix.vecMul (P.lam (1 : Perm E)) M σ = _
    conv_lhs => rw [← diagonal_diag h.supported]
    exact Matrix.vecMul_diagonal _ _ σ
  have ht : V.next = b.perm⁻¹ * a.perm := reglue_matching_next a.perm b.perm
  rw [hact, ht] at hs
  simpa only [orbitCount_one, Nat.card_eq_fintype_card, closedDegree_eq_arcDegree] using hs

/-- The missing upper inclusion of the generated foam lattice in the arc lattice (F l.1206–1211).
-/
theorem decodedFoamSub_le_arcDegree (a b : Arc P k E) (d : ℤ) :
    decodedFoamSub P a b d ≤ arcDegree P a b d := by
  rintro _ ⟨M, hM, rfl⟩
  exact decode_mem_arcDegree P a b d hM

/-- The generated matching foam lattice equals the homogeneous arc lattice in every degree (F
Lemma 2.2, l.1201–1232). -/
theorem normalForm : NormalForm (O := E) (k := k) P :=
  fun a b d => le_antisymm (decodedFoamSub_le_arcDegree P a b d)
    (arcDegree_le_decodedFoamSub P a b d)

/-- In particular the normal form holds on the requested noncrossing matching family (F Lemma 2.2,
l.1201–1232). -/
theorem matchingNormalForm {m : ℕ} (r : Matching m) : MatchingNormalForm (k := k) P r :=
  fun _ _ d => normalForm P _ _ d

/-- The concrete injective representative map is now also surjective (F Lemma 2.2, l.1217–1232).
-/
theorem arcToFoam_surjective (a b : Arc P k E) (d : ℤ) :
    Function.Surjective (arcToFoam P a b d) :=
  (arcToFoam_surjective_iff P a b d).mpr (decodedFoamSub_le_arcDegree P a b d)

/-- Actual homogeneous matching foams and arc elements are linearly equivalent over the original
ring (F l.1206–1211). -/
def arcFoamEquiv (a b : Arc P k E) (d : ℤ) :
    arcDegree P a b d ≃ₗ[k] foamSub P k (web a.perm) (web b.perm) d :=
  LinearEquiv.ofBijective (arcToFoam P a b d)
    ⟨arcToFoam_injective P a b d, arcToFoam_surjective P a b d⟩

/-- The comparison retains the original Θ-normalized matrix formula (F l.1229–1231). -/
@[simp] theorem arcFoamEquiv_val (a b : Arc P k E) (d : ℤ) (f : arcDegree P a b d) :
    (arcFoamEquiv P a b d f).val = encode (k := k) P f.val := rfl

/-- The inverse comparison is the original normalized diagonal extraction (F l.1229–1231). -/
@[simp] theorem arcFoamEquiv_symm_val (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (web a.perm) (web b.perm) d) :
    ((arcFoamEquiv P a b d).symm M).val = decode (k := k) P M.val := by
  have he := congrArg Subtype.val ((arcFoamEquiv P a b d).apply_symm_apply M)
  rw [arcFoamEquiv_val] at he
  exact encode_injective P (he.trans (encode_decode P M.property.supported).symm)

/-- T raises the actual homogeneous arc degree by four (F l.1196–1197). -/
theorem tee_mem_arcDegree (a b : Arc P k E) (d : ℤ) {f : ColFun E R}
    (hf : f ∈ arcDegree P a b d) : P.tee * f ∈ arcDegree P a b (d + 4) := by
  obtain ⟨M, hM, he⟩ := arcDegree_le_decodedFoamSub P a b d hf
  simpa only [decode_tee, he] using decode_mem_arcDegree P a b (d + 4) (hM.tee_mul P)

/-- Degree-d T multiples come from the arc lattice in degree d-4 (F l.1196–1200). -/
def teeArcDegree (a b : Arc P k E) (d : ℤ) : Submodule k (ColFun E R) :=
  (arcDegree P a b (d - 4)).map (LinearMap.mulLeft k P.tee)

/-- The arc T relation is a submodule of the correct homogeneous degree (F l.1196–1200). -/
theorem teeArcDegree_le (a b : Arc P k E) (d : ℤ) :
    teeArcDegree P a b d ≤ arcDegree P a b d := by
  rintro _ ⟨f, hf, rfl⟩
  change P.tee * f ∈ arcDegree P a b d
  simpa only [sub_add_cancel] using tee_mem_arcDegree P a b (d - 4) hf

/-- The exact degree-aware foam relation decodes to the exact arc T relation (F l.1196–1200). -/
theorem decoded_teeFoamSub_eq (a b : Arc P k E) (d : ℤ) :
    (teeFoamSub P k (web a.perm) (web b.perm) d).map (decode (k := k) P) =
      teeArcDegree P a b d := by
  rw [decoded_teeSub, normalForm P a b (d - 4)]
  rfl

/-- The T relation inside the homogeneous arc module, with no ungraded quotient substituted (F
l.1196–1200). -/
def arcTeeRelation (a b : Arc P k E) (d : ℤ) : Submodule k (arcDegree P a b d) :=
  (teeArcDegree P a b d).comap (arcDegree P a b d).subtype

/-- The existing degree-aware T relation restricted to the actual homogeneous foam module (F
l.1196–1200). -/
def foamTeeRelation (a b : Arc P k E) (d : ℤ) :
    Submodule k (foamSub P k (web a.perm) (web b.perm) d) :=
  (teeFoamSub P k (web a.perm) (web b.perm) d).comap
    (foamSub P k (web a.perm) (web b.perm) d).subtype

/-- The matching comparison carries the entire T relation onto the foam T relation (F
l.1196–1200). -/
theorem arcFoamEquiv_map_teeRelation (a b : Arc P k E) (d : ℤ) :
    (arcTeeRelation P a b d).map (arcFoamEquiv P a b d).toLinearMap = foamTeeRelation P a b d := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    change f.val ∈ teeArcDegree P a b d at hf
    obtain ⟨g, hg, hgf⟩ := hf
    change P.tee * g = f.val at hgf
    let N := arcToFoam P a b (d - 4) ⟨g, hg⟩
    change (arcFoamEquiv P a b d f).val ∈ teeFoamSub P k (web a.perm) (web b.perm) d
    refine ⟨N.val, N.property, ?_⟩
    change P.teeVal • encode (k := k) P g = encode (k := k) P f.val
    rw [← encode_tee, hgf]
  · intro M hM
    change M.val ∈ teeFoamSub P k (web a.perm) (web b.perm) d at hM
    obtain ⟨N, hN, hNM⟩ := hM
    change P.teeVal • N = M.val at hNM
    refine ⟨(arcFoamEquiv P a b d).symm M, ?_, (arcFoamEquiv P a b d).apply_symm_apply M⟩
    change ((arcFoamEquiv P a b d).symm M).val ∈ teeArcDegree P a b d
    rw [arcFoamEquiv_symm_val]
    refine ⟨decode (k := k) P N, decode_mem_arcDegree P a b (d - 4) hN, ?_⟩
    change P.tee * decode (k := k) P N = decode (k := k) P M.val
    rw [← decode_tee, hNM]

/-- The homogeneous matching comparison specializes exactly modulo T (F l.1198–1199). -/
def reducedArcFoamEquiv (a b : Arc P k E) (d : ℤ) :
    (arcDegree P a b d ⧸ arcTeeRelation P a b d) ≃ₗ[k]
      (foamSub P k (web a.perm) (web b.perm) d ⧸ foamTeeRelation P a b d) :=
  Submodule.Quotient.equiv _ _ (arcFoamEquiv P a b d) (arcFoamEquiv_map_teeRelation P a b d)

/-- The actual quotient-category map on one homogeneous matching Hom module (F l.1198–1199). -/
def reducedFoamMap (a b : Arc P k E) (n m : ℤ) :
    foamSub P k (web a.perm) (web b.perm) (m - n) →ₗ[k]
      ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :=
  (FoamCat₀.reduce P k E).mapLinearMap k (X := obj P a n) (Y := obj P b m)

/-- Its kernel is exactly the already defined homogeneous foam T relation (F l.1198–1199). -/
theorem reducedFoamMap_ker (a b : Arc P k E) (n m : ℤ) :
    LinearMap.ker (reducedFoamMap P a b n m) = foamTeeRelation P a b (m - n) := by
  ext f
  change (FoamCat₀.reduce P k E).map (X := obj P a n) (Y := obj P b m) f = 0 ↔
    f.val ∈ teeFoamSub P k (web a.perm) (web b.perm) (m - n)
  rw [FoamCat₀.map_eq_zero_iff, mem_teeFoamSub]
  rfl

/-- The module quotient is the Hom module of the actual FoamCat₀ quotient category (F
l.1198–1199). -/
def foamReducedHomEquiv (a b : Arc P k E) (n m : ℤ) :
    (foamSub P k (web a.perm) (web b.perm) (m - n) ⧸ foamTeeRelation P a b (m - n)) ≃ₗ[k]
      ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :=
  (Submodule.quotEquivOfEq _ _ (reducedFoamMap_ker P a b n m).symm).trans
    ((reducedFoamMap P a b n m).quotKerEquivOfSurjective
      (FoamCat₀.map_surjective (P := P) (k := k) (X := obj P a n) (Y := obj P b m)))

/-- The reduced homogeneous arc lattice is equivalent to the actual reduced matching Hom (F
l.1198–1200, 1206–1211). -/
def reducedMatchingHomEquiv (a b : Arc P k E) (n m : ℤ) :
    (arcDegree P a b (m - n) ⧸ arcTeeRelation P a b (m - n)) ≃ₗ[k]
      ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶ (FoamCat₀.reduce P k E).obj (obj P b m)) :=
  (reducedArcFoamEquiv P a b (m - n)).trans (foamReducedHomEquiv P a b n m)

/-- On representatives, reduced comparison is the actual reduction of the normalized foam (F
l.1198–1200). -/
theorem reducedMatchingHomEquiv_mk (a b : Arc P k E) (n m : ℤ) (f : arcDegree P a b (m - n)) :
    reducedMatchingHomEquiv P a b n m (Submodule.Quotient.mk f) =
      (FoamCat₀.reduce P k E).map (X := obj P a n) (Y := obj P b m)
        (arcToFoam P a b (m - n) f) := by
  simp [reducedMatchingHomEquiv, reducedArcFoamEquiv, foamReducedHomEquiv]
  rfl

end ExoticS4.Gl2.Tangle.MatchingModel
