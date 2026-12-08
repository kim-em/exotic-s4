module

public import ExoticS4.Lib.Gl2.Tangle.ReducedBend
public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# The graded undeformed matching bend on homology

The homogeneous integral bend of `ReducedBend` is assembled over all quantum
degrees and transported through the existing matching/arc comparison. Both
chain maps are bijective, and their graded inverses identify every homogeneous
homology part. The closed quantum degree is the open degree minus the number
of arcs (F Lemma 2.2, l.1201–1211, 1229–1231).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.GComplex.Hom
variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A bijective bigraded chain map identifies every homogeneous homology part. -/
theorem mapH_Hdeg_of_bijective (F : GComplex.Hom A B) (hF : Function.Bijective F.f)
    (h q : ℤ) : (A.Hdeg h q).map F.mapH = B.Hdeg h q :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr (fun _ hx => F.mapH_mem_Hdeg hx))
    (fun y hy => ⟨(F.inverse hF).mapH y, (F.inverse hF).mapH_mem_Hdeg hy,
      F.inverse_mapH_right hF y⟩)
end ExoticS4.GComplex.Hom

namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv DirectSum
variable {R k C : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Evaluation on the unique entry of a flat single-term reduced quantum Hom. -/
def flatEntryEquiv (X Y : FoamCat P k C) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (Cx.single X 0) (Cx.single Y 0) q).V ≃ₗ[k]
      ((FoamCat₀.reduce P k C).obj X ⟶
        (FoamCat₀.reduce P k C).obj (FoamCat.shiftObj Y q)) where
  toFun f := f () ()
  invFun f _ _ := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every flat quantum summand has homological degree zero. -/
theorem flatQuantum_mem (X Y : FoamCat P k C) (q : ℤ)
    (f : (FoamCat.Reduced.homComplexQ (Cx.single X 0) (Cx.single Y 0) q).V) :
    f ∈ (FoamCat.Reduced.homComplexQ (Cx.single X 0) (Cx.single Y 0) q).deg 0 q := by
  simp only [FoamCat.Reduced.homComplexQ, FoamCat₀.homComplexQ, GComplex.qshift,
    Cx.homComplex₀, Cx.homBideg, sub_self, ite_true]
  exact fun _ _ _ => rfl

/-- Flat one-term reduced quantum Homs have zero differential. -/
theorem flatQuantum_d_zero (X Y : FoamCat P k C) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (Cx.single X 0) (Cx.single Y 0) q).d = 0 := by
  ext f
  change Cx.homDifferential (k := k) _ _ f = 0
  rw [Cx.homDifferential_apply]
  simp [FoamCat₀.reduceCx, FoamCat₀.shiftCx, Cx.map, Cx.single, Cx.mapMat_map_zero]

/-- Full quantum sums of flat one-term reduced Homs have zero differential. -/
theorem flatHom_d_zero (X Y : FoamCat P k C) :
    (FoamCat.Reduced.homComplex (Cx.single X 0) (Cx.single Y 0)).d = 0 := by
  refine GComplex.sum_ext fun q f => ?_
  change (GComplex.sum ℤ (FoamCat.Reduced.homComplexQ (Cx.single X 0) (Cx.single Y 0))).d
    (GComplex.sumIncl _ q f) = 0
  rw [GComplex.sum_d_incl, flatQuantum_d_zero X Y q, LinearMap.zero_apply, map_zero]

namespace MatchingModel
variable {E : Type} [Fintype E] [DecidableEq E] (P : Pigments R)

/-- The bend on a single quantum summand of the actual reduced complexes. -/
def bendQuantumEquiv (a b : Arc P k E) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V ≃ₗ[k]
      (FoamCat.Reduced.homComplexQ Diagram.vacuum
        (Cx.single (roundedObj P a b 0) 0) (q - Fintype.card E)).V := by
  let e := reducedBendHomEquiv P a b 0 (0 + q)
  have he : roundedObj P a b (0 + q - 0 - Fintype.card E) =
      FoamCat.shiftObj (roundedObj P a b 0) (q - Fintype.card E) := by
    simp [roundedObj, FoamCat.shiftObj]
  rw [he] at e
  have hv : Cx.single (emptyObj (k := k) P) 0 = (Diagram.vacuum (P := P) (k := k)) := by
    simp only [emptyObj, Diagram.vacuum, MovieTool.BentMorse.empty, closedIdentityWeb,
      Subsingleton.elim (Function.Embedding.ofIsEmpty : Empty ↪ Empty)
        (Function.Embedding.refl Empty)]
  rw [← hv]
  exact (singleEntryEquiv P a b q).trans (e.trans
    (flatEntryEquiv (emptyObj P) (roundedObj P a b 0) (q - Fintype.card E)).symm)

/-- The bend on the full finite quantum sum of reduced matching arrows. -/
def totalBendEquiv (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).V := by
  let e := DirectSum.congrLinearEquiv (fun q => bendQuantumEquiv P a b q)
  let r := DFinsupp.domLCongr (R := k)
    (M := fun q => (FoamCat.Reduced.homComplexQ Diagram.vacuum
      (Cx.single (roundedObj P a b 0) 0) q).V)
    (Equiv.addRight (Fintype.card E : ℤ))
  exact e.trans r.symm

/-- The total bend sends degree q to the exact closed quantum label q minus |E|. -/
theorem totalBendEquiv_incl (a b : Arc P k E) (q : ℤ)
    (x : (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V) :
    totalBendEquiv P a b (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) q x) =
      FoamCat.Reduced.homIncl Diagram.vacuum (Cx.single (roundedObj P a b 0) 0)
        (q - Fintype.card E) (bendQuantumEquiv P a b q x) := by
  classical
  let : DecidableEq ℤ := Classical.decEq ℤ
  let r := DFinsupp.domLCongr (R := k)
    (M := fun q => (FoamCat.Reduced.homComplexQ Diagram.vacuum
      (Cx.single (roundedObj P a b 0) 0) q).V)
    (Equiv.addRight (Fintype.card E : ℤ))
  apply r.injective
  refine (r.apply_symm_apply _).trans ?_
  have hc := congrFun (DirectSum.coe_congrLinearEquiv (fun q => bendQuantumEquiv P a b q))
    (DirectSum.lof k ℤ _ q x)
  rw [DirectSum.lmap_lof] at hc
  refine hc.trans ?_
  exact (DFinsupp.comapDomain'_single (β := fun q =>
    (FoamCat.Reduced.homComplexQ Diagram.vacuum (Cx.single (roundedObj P a b 0) 0) q).V)
    (Equiv.addRight (Fintype.card E : ℤ)).symm
    (Equiv.addRight (Fintype.card E : ℤ)).right_inv q (bendQuantumEquiv P a b q x)).symm

/-- The total bend preserves homological degree and subtracts the number of arcs
from the quantum degree. -/
theorem totalBend_mem (a b : Arc P k E) (h q : ℤ)
    (x : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V)
    (hx : x ∈ (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).deg h q) :
    totalBendEquiv P a b x ∈
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).deg h (q - Fintype.card E) := by
  refine GComplex.sum_deg_le (S :=
    ((Diagram.linkComplex (.flat (roundedObj P a b 0))).deg h (q - Fintype.card E)).comap
      (totalBendEquiv P a b).toLinearMap) ?_ hx
  intro r f hf
  rw [single_degree P a b r h q] at hf
  change totalBendEquiv P a b
    (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) r f) ∈
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).deg h (q - Fintype.card E)
  split_ifs at hf with hqr hh
  · subst h q
    rw [totalBendEquiv_incl]
    exact GComplex.sumIncl_mem _ _
      (flatQuantum_mem (MovieTool.BentMorse.empty 0) (roundedObj P a b 0)
        (r - Fintype.card E) (bendQuantumEquiv P a b r f))
  · simp only [(Submodule.mem_bot k).mp hf, map_zero, zero_mem]
  · simp only [(Submodule.mem_bot k).mp hf, map_zero, zero_mem]

/-- The matching bend is a bigraded chain isomorphism after shifting the closed
complex up by the number of arcs (F l.1229–1231). -/
def totalBendMap (a b : Arc P k E) :
    GComplex.Hom (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b))
      ((Diagram.linkComplex (.flat (roundedObj P a b 0))).qshift (Fintype.card E)) where
  f := (totalBendEquiv P a b).toLinearMap
  comm := by
    change _ ∘ₗ (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).d =
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).d ∘ₗ _
    rw [hom_d_zero, show (Diagram.linkComplex (.flat (roundedObj P a b 0))).d = 0 from
      flatHom_d_zero (MovieTool.BentMorse.empty 0) (roundedObj P a b 0)]
    simp only [LinearMap.comp_zero, LinearMap.zero_comp]
  deg_le h q x hx := totalBend_mem P a b h q x hx

/-- The undeformed matching bend on total homology, retaining the actual
integral foam complexes (F l.1201–1211, 1229–1231). -/
def matchingBendHomology (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).H ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).H :=
  LinearEquiv.ofBijective (totalBendMap P a b).mapH
    ((totalBendMap P a b).quasiIso_of_bijective (totalBendEquiv P a b).bijective)

/-- The homology bend identifies each homogeneous part exactly, with quantum
shift minus the number of arcs (F l.1229–1231). -/
theorem matchingBendHomology_grade (a b : Arc P k E) (h q : ℤ) :
    ((FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).Hdeg h q).map
      (matchingBendHomology P a b).toLinearMap =
        (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E) :=
  (totalBendMap P a b).mapH_Hdeg_of_bijective (totalBendEquiv P a b).bijective h q

/-- Bend the existing arc complex via the actual matching-Hom comparison
(F l.1198–1200, 1201–1211). -/
def arcBendMap (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    GComplex.Hom (Arc₀.homComplex hT a b)
      ((Diagram.linkComplex (.flat (roundedObj P a b 0))).qshift (Fintype.card E)) :=
  (totalBendMap P a b).comp (homInv P hT a b)

/-- The arc-to-rounded-state chain map is bijective over the original ring. -/
theorem arcBendMap_bijective (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    Function.Bijective (arcBendMap P hT a b).f :=
  (totalBendEquiv P a b).bijective.comp (homEquiv P hT a b).symm.bijective

/-- The bend of the arc Hom is the homology of the flat rounded matching
(F Lemma 2.2, l.1201–1211, 1229–1231). -/
def arcBendHomology (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (Arc₀.homComplex hT a b).H ≃ₗ[k]
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).H :=
  LinearEquiv.ofBijective (arcBendMap P hT a b).mapH
    ((arcBendMap P hT a b).quasiIso_of_bijective (arcBendMap_bijective P hT a b))

/-- The arc bend identifies every homogeneous part with its shifted rounded
state space (F l.1229–1231). -/
theorem arcBendHomology_grade (hT : Transcendental k P.teeVal) (a b : Arc P k E) (h q : ℤ) :
    ((Arc₀.homComplex hT a b).Hdeg h q).map (arcBendHomology P hT a b).toLinearMap =
      (Diagram.linkComplex (.flat (roundedObj P a b 0))).Hdeg h (q - Fintype.card E) :=
  (arcBendMap P hT a b).mapH_Hdeg_of_bijective (arcBendMap_bijective P hT a b) h q

end MatchingModel
end ExoticS4.Gl2.Tangle
