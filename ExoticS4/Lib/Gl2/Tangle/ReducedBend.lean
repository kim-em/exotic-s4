module

public import ExoticS4.Lib.Gl2.Tangle.ClosedCup
public import ExoticS4.Lib.Gl2.Tangle.MatchingSingle

/-!
# The matching bend modulo T

The homogeneous bend carries the degree-four T relation onto the closed
relation. It therefore descends over the original coefficient ring to the
undeformed foam category of F l.1198–1200, 1206–1211.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MatchingModel

open Equiv Web CategoryTheory

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] (P : Pigments R)
  {E : Type} [Fintype E] [DecidableEq E]

/-- The degree-aware T relation inside the generated rounded states
(F l.1196–1200). -/
def closedTeeRelation (a b : Arc P k E) (d : ℤ) :
    Submodule k (foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E)) :=
  (teeFoamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
    (d - Fintype.card E)).comap
      (foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
        (d - Fintype.card E)).subtype

/-- Bending preserves exactly the homogeneous T multiples, including their
source degree four below the target (F l.1196–1200, 1229–1231). -/
theorem bendFoam_mem_tee_iff (a b : Arc P k E) (d : ℤ)
    (M : foamSub P k (web a.perm) (web b.perm) d) :
    bendFoam P a b d M ∈ closedTeeRelation P a b d ↔ M ∈ foamTeeRelation P a b d := by
  constructor
  · rintro ⟨N, hN, hNM⟩
    let n : foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
        ((d - 4) - Fintype.card E) := ⟨N, hN.of_eq (by omega)⟩
    refine ⟨(unbendFoam P a b (d - 4) n).val,
      (unbendFoam P a b (d - 4) n).property, ?_⟩
    exact (encode_tee P _).symm.trans
      ((congrArg (encode (k := k) P) (congrFun hNM (fun x => nomatch x))).trans
        (encode_decode P M.property.supported))
  · rintro ⟨N, hN, hNM⟩
    refine ⟨(bendFoam P a b (d - 4) ⟨N, hN⟩).val,
      (isFoam_bend P hN).of_eq (by omega), ?_⟩
    ext σ τ
    exact (congrFun (decode_tee P N) τ).symm.trans
      (congrFun (congrArg (decode (k := k) P) hNM) τ)

/-- The complete homogeneous relation maps onto the closed relation
(F l.1196–1200). -/
theorem bendFoamEquiv_map_teeRelation (a b : Arc P k E) (d : ℤ) :
    (foamTeeRelation P a b d).map (bendFoamEquiv P a b d).toLinearMap =
      closedTeeRelation P a b d := by
  ext N
  rw [Submodule.mem_map_equiv]
  simpa only [show bendFoam P a b d ((bendFoamEquiv P a b d).symm N) = N from
    (bendFoamEquiv P a b d).apply_symm_apply N] using
      (bendFoam_mem_tee_iff P a b d ((bendFoamEquiv P a b d).symm N)).symm

/-- The integral bend descends to the undeformed homogeneous module quotients
(F l.1198–1200, 1206–1211). -/
def reducedBendFoamEquiv (a b : Arc P k E) (d : ℤ) :
    (foamSub P k (web a.perm) (web b.perm) d ⧸ foamTeeRelation P a b d) ≃ₗ[k]
      (foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
        (d - Fintype.card E) ⧸ closedTeeRelation P a b d) :=
  Submodule.Quotient.equiv _ _ (bendFoamEquiv P a b d)
    (bendFoamEquiv_map_teeRelation P a b d)

/-- The flat rounded matching, with the indicated stored quantum shift
(F l.1203–1206). -/
def roundedObj (a b : Arc P k E) (q : ℤ) : FoamCat P k Empty :=
  ⟨E, roundedWeb P a b, q⟩

/-- The empty foam object in stored shift zero (F l.1196–1206). -/
def emptyObj : FoamCat P k Empty :=
  ⟨Empty, closedIdentityWeb, 0⟩

/-- Reduction of an actual generated rounded state in its exact quantum degree
(F l.1198–1200). -/
def closedReductionMap (a b : Arc P k E) (d : ℤ) :
    foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E) →ₗ[k]
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b (d - Fintype.card E))) := by
  let f := (FoamCat₀.reduce P k Empty).mapLinearMap k (X := emptyObj P)
    (Y := roundedObj P a b (d - Fintype.card E))
  change foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
    ((d - Fintype.card E) - 0) →ₗ[k] _ at f
  exact f.comp (LinearEquiv.ofEq _ _ (by rw [sub_zero])).toLinearMap

/-- The kernel of closed-state reduction is exactly the original degree-aware
T relation (F l.1198–1200). -/
theorem closedReductionMap_ker (a b : Arc P k E) (d : ℤ) :
    LinearMap.ker (closedReductionMap P a b d) = closedTeeRelation P a b d := by
  ext N
  change (FoamCat₀.reduce P k Empty).map _ = 0 ↔ _
  rw [FoamCat₀.map_eq_zero_iff]
  simp only [emptyObj, roundedObj, sub_zero, closedTeeRelation, Submodule.mem_comap,
    Submodule.subtype_apply, mem_teeFoamSub]
  rfl

/-- Every reduced closed arrow has an actual generated homogeneous representative
(F l.1198–1200). -/
theorem closedReductionMap_surjective (a b : Arc P k E) (d : ℤ) :
    Function.Surjective (closedReductionMap P a b d) :=
  (FoamCat₀.map_surjective (P := P) (k := k) (X := emptyObj P)
    (Y := roundedObj P a b (d - Fintype.card E))).comp
      (LinearEquiv.ofEq _ _ (by rw [sub_zero])).surjective

/-- The closed module quotient is the Hom in the actual undeformed foam category
(F l.1198–1200). -/
def closedReducedHomEquiv (a b : Arc P k E) (d : ℤ) :
    (foamSub P k (closedIdentityWeb (E := Empty)) (roundedWeb P a b)
      (d - Fintype.card E) ⧸ closedTeeRelation P a b d) ≃ₗ[k]
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b (d - Fintype.card E))) :=
  (Submodule.quotEquivOfEq _ _ (closedReductionMap_ker P a b d).symm).trans
    ((closedReductionMap P a b d).quotKerEquivOfSurjective
      (closedReductionMap_surjective P a b d))

/-- **The undeformed matching bend.** Actual reduced matching arrows are
isomorphic to actual reduced rounded states with the shift minus `|E|`,
over the original ring (F Lemma 2.2, l.1201–1211, 1229–1231). -/
def reducedBendHomEquiv (a b : Arc P k E) (n m : ℤ) :
    ((FoamCat₀.reduce P k E).obj (obj P a n) ⟶
      (FoamCat₀.reduce P k E).obj (obj P b m)) ≃ₗ[k]
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P) ⟶
          (FoamCat₀.reduce P k Empty).obj (roundedObj P a b ((m - n) - Fintype.card E))) :=
  ((foamReducedHomEquiv P a b n m).symm.trans
    (reducedBendFoamEquiv P a b (m - n))).trans (closedReducedHomEquiv P a b (m - n))

end ExoticS4.Gl2.Tangle.MatchingModel
