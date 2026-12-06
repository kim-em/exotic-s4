/- Matching foam/arc category and dg comparison (F l.1191–1200, 1206–1231). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingSingle
public import ExoticS4.Lib.Gl2.Disk
public import ExoticS4.Lib.Homological.RelativeBound

/-! # The reduced matching category and dg comparison

`homEquiv` assembles all quantum degrees of the actual reduced foam Hom complex
into the existing total `Arc₀` Hom. The inclusion formula is the original
normalized decoder, so identities and composition agree. `homMap` and `homInv`
are inverse maps of the existing bigraded complexes; `toArcDG` and `fromArcDG`
are dg functors, with the former quasi-fully-faithful and bijective on objects.

`TotalMatching` retains the actual reduced foam Hom modules and composition
while forgetting the grading. Its linear comparison is the equivalence
`reducedMatchingEquivalence`. The category and dg comparisons restrict to any
specified matching family, in particular the noncrossing family of the disk
model (`noncrossingEquivalence`, `noncrossingDGComparison`). This compares the
matching generators; no equivalence with arbitrary foam complexes or a perfect
closure is claimed. The arc basis uses its existing transcendence hypothesis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.MatchingModel
open CategoryTheory Equiv DirectSum TensorProduct
variable {E : Type} [Fintype E] [DecidableEq E] {R : Type} [CommRing R]
  [Invertible (2 : R)] {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- The quantum-q summand of the actual reduced foam Hom is the existing Arc₀ degree q
(F l.1193–1200, 1206–1211). -/
def singleArcEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ) :
    (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V ≃ₗ[k]
      Arc₀.homDeg hT a b q :=
  (singleEntryEquiv P a b q).trans
    ((reducedHomEquiv P hT a b 0 (0 + q)).trans (LinearEquiv.ofEq _ _ (by simp)))

/-- All quantum degrees of the actual reduced foam Hom give the existing total Arc₀ Hom
(F l.1191–1200, 1206–1211). -/
def homEquiv (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V ≃ₗ[k]
      ((Arc₀.reduce P k E).obj a ⟶ (Arc₀.reduce P k E).obj b) :=
  (DirectSum.congrLinearEquiv (fun q => singleArcEquiv P hT a b q)).trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (Arc₀.isInternal_homDeg hT a b))

/-- The total comparison is the original decoder on each included quantum summand
(F l.1229–1231). -/
theorem homEquiv_incl (hT : Transcendental k P.teeVal) (a b : Arc P k E) (q : ℤ)
    (f : (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V) :
    homEquiv P hT a b (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) q f) =
      reducedDecode P hT a b 0 (0 + q) (f () ()) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  have hc := congrFun (DirectSum.coe_congrLinearEquiv
    (fun q => singleArcEquiv P hT a b q)) (DirectSum.lof k ℤ _ q f)
  rw [DirectSum.lmap_lof] at hc
  refine (congrArg (DirectSum.coeLinearMap (Arc₀.homDeg hT a b)) hc).trans ?_
  rw [DirectSum.coeLinearMap_lof]
  simp [singleArcEquiv, reducedDecode, singleEntryEquiv]

/-- The full actual reduced Hom between single matchings has zero differential
(F l.1193–1194). -/
theorem hom_d_zero (a b : Arc P k E) :
    (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).d = 0 := by
  refine GComplex.sum_ext fun q f => ?_
  change (GComplex.sum ℤ (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b))).d
    (GComplex.sumIncl _ q f) = 0
  rw [GComplex.sum_d_incl, single_d_zero P a b q, LinearMap.zero_apply, map_zero]

/-- The total matching comparison is a map of the existing bigraded Hom complexes
(F l.1191–1200, 1229–1231). -/
def homMap (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    GComplex.Hom (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b))
      (Arc₀.homComplex hT a b) where
  f := (homEquiv P hT a b).toLinearMap
  comm := by
    rw [hom_d_zero]
    simp [Arc₀.homComplex]
  deg_le h q := by
    apply GComplex.sum_deg_le
    intro r f hf
    rw [single_degree P a b r h q] at hf
    change homEquiv P hT a b
      (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) r f) ∈
        (Arc₀.homComplex hT a b).deg h q
    split_ifs at hf with hqr hh
    · rw [homEquiv_incl]
      have hm : reducedDecode P hT a b 0 (0 + r) (f () ()) ∈
          Arc₀.homDeg hT a b ((0 + r) - 0) :=
        (reducedHomEquiv P hT a b 0 (0 + r) (f () ())).property
      simpa only [Arc₀.homComplex, hh, ite_true, hqr, zero_add, sub_zero] using hm
    · simp only [(Submodule.mem_bot k).mp hf, map_zero, zero_mem]
    · simp only [(Submodule.mem_bot k).mp hf, map_zero, zero_mem]

/-- The comparison preserves composition on each pair of quantum summands
(F l.1196–1200, 1217–1231). -/
theorem homEquiv_comp_incl (hT : Transcendental k P.teeVal) (a b c : Arc P k E) (q r : ℤ)
    (f : (FoamCat.Reduced.homComplexQ (matchingCx P a) (matchingCx P b) q).V)
    (g : (FoamCat.Reduced.homComplexQ (matchingCx P b) (matchingCx P c) r).V) :
    homEquiv P hT a c (FoamCat.Reduced.homCompL (matchingCx P a) (matchingCx P b) (matchingCx P c)
      (FoamCat.Reduced.homIncl (matchingCx P b) (matchingCx P c) r g)
      (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) q f)) =
        homEquiv P hT a b (FoamCat.Reduced.homIncl (matchingCx P a) (matchingCx P b) q f) ≫
          homEquiv P hT b c (FoamCat.Reduced.homIncl (matchingCx P b) (matchingCx P c) r g) := by
  rw [FoamCat.Reduced.homCompL_incl, homEquiv_incl, homEquiv_incl, homEquiv_incl]
  change reducedDecode P hT a c 0 (0 + (q + r))
    (∑ t : Unit, FoamCat₀.compQ q r (f () t) (g t ())) = _
  rw [Fintype.sum_unique]
  exact reducedDecode_compQ P hT a b c q r (f () ()) (g () ())

/-- The total matching comparison preserves actual dg composition, including
inhomogeneous finite quantum sums (F l.1191–1200, 1217–1231). -/
theorem homEquiv_comp (hT : Transcendental k P.teeVal) (a b c : Arc P k E)
    (f : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V)
    (g : (FoamCat.Reduced.homComplex (matchingCx P b) (matchingCx P c)).V) :
    homEquiv P hT a c
      (FoamCat.Reduced.homCompL (matchingCx P a) (matchingCx P b) (matchingCx P c) g f) =
        homEquiv P hT a b f ≫ homEquiv P hT b c g := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  have H : (FoamCat.Reduced.homCompL (matchingCx P a) (matchingCx P b) (matchingCx P c)).compr₂
        (homEquiv P hT a c).toLinearMap =
      ((Linear.comp ((Arc₀.reduce P k E).obj a) ((Arc₀.reduce P k E).obj b)
        ((Arc₀.reduce P k E).obj c)).flip).compl₁₂
          (homEquiv P hT b c).toLinearMap (homEquiv P hT a b).toLinearMap :=
    QuantumSum.bilinear_ext _ _ fun r q g f => homEquiv_comp_incl P hT a b c q r f g
  exact LinearMap.congr_fun (LinearMap.congr_fun H g) f

/-- The total comparison preserves the actual dg identity (F l.1191–1200). -/
theorem homEquiv_id (hT : Transcendental k P.teeVal) (a : Arc P k E) :
    homEquiv P hT a a (FoamCat.Reduced.homId (matchingCx P a)) =
      𝟙 ((Arc₀.reduce P k E).obj a) := by
  obtain ⟨x, hx⟩ := (homEquiv P hT a a).surjective (𝟙 ((Arc₀.reduce P k E).obj a))
  have h := homEquiv_comp P hT a a a (FoamCat.Reduced.homId (matchingCx P a)) x
  rw [FoamCat.Reduced.homComp_id, hx, Category.comp_id] at h
  exact h.symm

/-- The existing reduced foam dg category restricted to actual single matching complexes
(F l.1191–1195). -/
def matchingDG : DGCat k := FoamCat.Reduced.dgCatOn (matchingCx (k := k) (E := E) P)

/-- The canonical matching-to-arc dg functor (F l.1191–1200, 1217–1231). -/
def toArcDG (hT : Transcendental k P.teeVal) :
    DGCat.DGFunctor (matchingDG (k := k) (E := E) P) (Arc₀.dgCat (O := E) hT) where
  obj a := a
  map a b := homMap P hT a b
  map_id a := homEquiv_id P hT a
  map_comp a b c f g := homEquiv_comp P hT a b c f g

/-- The inverse linear comparison preserves the existing bigrading and differential
(F l.1191–1200). -/
def homInv (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    GComplex.Hom (Arc₀.homComplex hT a b)
      (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)) where
  f := (homEquiv P hT a b).symm.toLinearMap
  comm := by
    rw [hom_d_zero]
    simp [Arc₀.homComplex]
  deg_le h q x hx := by
    obtain ⟨y, hy, he⟩ := (homMap P hT a b).surjective_deg (homEquiv P hT a b).surjective h q x hx
    change homEquiv P hT a b y = x at he
    change (homEquiv P hT a b).symm x ∈
      (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).deg h q
    simpa only [← he, LinearEquiv.symm_apply_apply] using hy

/-- The comparison and its inverse cancel on every actual foam Hom element
(F l.1191–1200). -/
@[simp] theorem homInv_homMap (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (x : (FoamCat.Reduced.homComplex (matchingCx P a) (matchingCx P b)).V) :
    (homInv P hT a b).f ((homMap P hT a b).f x) = x :=
  (homEquiv P hT a b).symm_apply_apply x

/-- The inverse comparison cancels on every element of the existing total Arc₀ Hom
(F l.1191–1200). -/
@[simp] theorem homMap_homInv (hT : Transcendental k P.teeVal) (a b : Arc P k E)
    (x : (Arc₀.homComplex hT a b).V) :
    (homMap P hT a b).f ((homInv P hT a b).f x) = x :=
  (homEquiv P hT a b).apply_symm_apply x

/-- The inverse matching comparison is a dg functor on the existing categories
(F l.1191–1200). -/
def fromArcDG (hT : Transcendental k P.teeVal) :
    DGCat.DGFunctor (Arc₀.dgCat (O := E) hT) (matchingDG (k := k) (E := E) P) where
  obj a := a
  map a b := homInv P hT a b
  map_id a := by
    apply (homEquiv P hT a a).injective
    change homEquiv P hT a a ((homEquiv P hT a a).symm (𝟙 ((Arc₀.reduce P k E).obj a))) =
      homEquiv P hT a a (FoamCat.Reduced.homId (matchingCx P a))
    rw [LinearEquiv.apply_symm_apply, homEquiv_id]
  map_comp a b c f g := by
    apply (homEquiv P hT a c).injective
    change homEquiv P hT a c ((homEquiv P hT a c).symm (f ≫ g)) =
      homEquiv P hT a c (FoamCat.Reduced.homCompL (matchingCx P a) (matchingCx P b)
        (matchingCx P c) ((homEquiv P hT b c).symm g) ((homEquiv P hT a b).symm f))
    rw [homEquiv_comp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

/-- The actual Hom comparison is a quasi-isomorphism (in fact it has a strict chain
inverse), over the original coefficient ring (F l.1191–1200). -/
theorem homMap_quasiIso (hT : Transcendental k P.teeVal) (a b : Arc P k E) :
    (homMap P hT a b).QuasiIso := by
  have hl : Function.LeftInverse (homInv P hT a b).mapH (homMap P hT a b).mapH :=
    fun ξ => (GComplex.Hom.mapH_comp (homInv P hT a b) (homMap P hT a b) ξ).symm.trans
      ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _)
        (fun x => homInv_homMap P hT a b x) ξ).trans (GComplex.Hom.mapH_id _ ξ))
  have hr : Function.RightInverse (homInv P hT a b).mapH (homMap P hT a b).mapH :=
    fun ξ => (GComplex.Hom.mapH_comp (homMap P hT a b) (homInv P hT a b) ξ).symm.trans
      ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _)
        (fun x => homMap_homInv P hT a b x) ξ).trans (GComplex.Hom.mapH_id _ ξ))
  exact ⟨hl.injective, hr.surjective⟩

/-- The actual matching dg comparison is quasi-fully-faithful (F l.1191–1200). -/
theorem toArcDG_quasiFullyFaithful (hT : Transcendental k P.teeVal) :
    (toArcDG (E := E) P hT).IsQuasiFullyFaithful := fun a b => homMap_quasiIso P hT a b

/-- The matching dg comparison is the identity on object codes (F l.1201–1206). -/
theorem toArcDG_obj_bijective (hT : Transcendental k P.teeVal) :
    Function.Bijective (toArcDG (E := E) P hT).obj := Function.bijective_id

/-- Objects of the total-quantum reduced matching category. Morphisms below are the
actual reduced foam dg Homs, not transported arc morphisms (F l.1191–1200). -/
structure TotalMatching where
  /-- The original matching arc, used only as an object code. -/
  arc : Arc P k E

instance : Category (TotalMatching (k := k) (E := E) P) where
  Hom X Y := (FoamCat.Reduced.homComplex (matchingCx P X.arc) (matchingCx P Y.arc)).V
  id X := FoamCat.Reduced.homId (matchingCx P X.arc)
  comp {X Y Z} f g :=
    FoamCat.Reduced.homCompL (matchingCx P X.arc) (matchingCx P Y.arc) (matchingCx P Z.arc) g f
  id_comp {X Y} f := FoamCat.Reduced.homComp_id (matchingCx P X.arc) (matchingCx P Y.arc) f
  comp_id {X Y} f := FoamCat.Reduced.homId_comp (matchingCx P X.arc) (matchingCx P Y.arc) f
  assoc {W X Y Z} f g h :=
    (FoamCat.Reduced.homCompL_assoc (matchingCx P W.arc) (matchingCx P X.arc)
      (matchingCx P Y.arc) (matchingCx P Z.arc) f g h).symm

/-- The actual reduced matching category maps to the existing Arc₀ category
(F l.1198–1200, 1217–1231). -/
def toArcFunctor (hT : Transcendental k P.teeVal) :
    TotalMatching (k := k) (E := E) P ⥤ Arc₀ P k E where
  obj X := (Arc₀.reduce P k E).obj X.arc
  map {X Y} f := homEquiv P hT X.arc Y.arc f
  map_id X := homEquiv_id P hT X.arc
  map_comp {X Y Z} f g := homEquiv_comp P hT X.arc Y.arc Z.arc f g

instance toArcFunctor_full (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).Full where
  map_surjective {X Y} := (homEquiv P hT X.arc Y.arc).surjective

instance toArcFunctor_faithful (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).Faithful where
  map_injective {X Y} := (homEquiv P hT X.arc Y.arc).injective

instance toArcFunctor_essSurj (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).EssSurj :=
  CategoryTheory.Functor.essSurj_of_surj (F := toArcFunctor P hT) fun X => ⟨⟨X.as⟩, rfl⟩

instance toArcFunctor_isEquivalence (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).IsEquivalence where

/-- Actual reduced matching foams, after assembling their quantum degrees, are equivalent
to the existing total Arc₀ category (F l.1191–1200, 1206–1211, 1217–1231). -/
def reducedMatchingEquivalence (hT : Transcendental k P.teeVal) :
    TotalMatching (k := k) (E := E) P ≌ Arc₀ P k E := (toArcFunctor P hT).asEquivalence

instance : Preadditive (TotalMatching (k := k) (E := E) P) where
  homGroup X Y := inferInstanceAs
    (AddCommGroup (FoamCat.Reduced.homComplex (matchingCx P X.arc) (matchingCx P Y.arc)).V)
  add_comp X Y Z f f' g :=
    (FoamCat.Reduced.homCompL (matchingCx P X.arc) (matchingCx P Y.arc)
      (matchingCx P Z.arc) g).map_add f f'
  comp_add X Y Z f g g' := LinearMap.congr_fun
    ((FoamCat.Reduced.homCompL (matchingCx P X.arc) (matchingCx P Y.arc)
      (matchingCx P Z.arc)).map_add g g') f

instance : Linear k (TotalMatching (k := k) (E := E) P) where
  homModule X Y := inferInstanceAs
    (Module k (FoamCat.Reduced.homComplex (matchingCx P X.arc) (matchingCx P Y.arc)).V)
  smul_comp X Y Z r f g :=
    (FoamCat.Reduced.homCompL (matchingCx P X.arc) (matchingCx P Y.arc)
      (matchingCx P Z.arc) g).map_smul r f
  comp_smul X Y Z f r g := LinearMap.congr_fun
    ((FoamCat.Reduced.homCompL (matchingCx P X.arc) (matchingCx P Y.arc)
      (matchingCx P Z.arc)).map_smul r g) f

instance toArcFunctor_additive (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).Additive where
  map_add {X Y} f g := (homEquiv P hT X.arc Y.arc).map_add f g

instance toArcFunctor_linear (hT : Transcendental k P.teeVal) :
    (toArcFunctor (E := E) P hT).Linear k where
  map_smul {X Y} f r := (homEquiv P hT X.arc Y.arc).map_smul r f

/-- Restrict the actual reduced foam dg category to any chosen matching family
(F l.1191–1206). -/
def matchingDGOn {I : Type} (A : I → Arc P k E) : DGCat k :=
  FoamCat.Reduced.dgCatOn fun i => matchingCx P (A i)

/-- The comparison on any matching family, with the existing Arc₀ dg structure
(F l.1191–1206). -/
def toArcDGOn (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    DGCat.DGFunctor (matchingDGOn P A) ((Arc₀.dgCat hT).pullback A) where
  obj i := i
  map i j := (toArcDG P hT).map (A i) (A j)
  map_id i := (toArcDG P hT).map_id (A i)
  map_comp i j l f g := (toArcDG P hT).map_comp (A i) (A j) (A l) f g

/-- The inverse dg comparison on any chosen matching family (F l.1191–1206). -/
def fromArcDGOn (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    DGCat.DGFunctor ((Arc₀.dgCat hT).pullback A) (matchingDGOn P A) where
  obj i := i
  map i j := (fromArcDG P hT).map (A i) (A j)
  map_id i := (fromArcDG P hT).map_id (A i)
  map_comp i j l f g := (fromArcDG P hT).map_comp (A i) (A j) (A l) f g

/-- Every matching-family comparison is quasi-fully-faithful (F l.1191–1206). -/
theorem toArcDGOn_quasiFullyFaithful (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) : (toArcDGOn P hT A).IsQuasiFullyFaithful :=
  fun i j => homMap_quasiIso P hT (A i) (A j)

/-- In particular, the noncrossing matching generators of the disk model compare
by actual reduced foam Homs (F l.1201–1211). -/
def noncrossingDGComparison (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m) :
    DGCat.DGFunctor (matchingDGOn P (Matching.toArc P k r))
      ((Arc₀.dgCat (O := Matching.Evens m) hT).pullback (Matching.toArc P k r)) :=
  toArcDGOn P hT (Matching.toArc P k r)

/-- The noncrossing disk comparison is quasi-fully-faithful (F l.1201–1211). -/
theorem noncrossingDGComparison_quasiFullyFaithful (hT : Transcendental k P.teeVal)
    {m : ℕ} (r : Matching m) : (noncrossingDGComparison P hT r).IsQuasiFullyFaithful :=
  toArcDGOn_quasiFullyFaithful P hT (Matching.toArc P k r)

/-- The full category on a specified family, with actual total reduced foam Homs
(F l.1191–1206). -/
abbrev totalMatchingOn {I : Type} (A : I → Arc P k E) :=
  InducedCategory (TotalMatching (k := k) (E := E) P) fun i => ⟨A i⟩

/-- The same object codes with the existing Arc₀ Homs (F l.1201–1211). -/
abbrev arcOn {I : Type} (A : I → Arc P k E) :=
  InducedCategory (Arc₀ P k E) fun i => (Arc₀.reduce P k E).obj (A i)

/-- The comparison restricts to the actual full categories on any matching family
(F l.1191–1206). -/
def toArcOn (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    totalMatchingOn P A ⥤ arcOn P A where
  obj i := i
  map {i j} f := InducedCategory.homMk (homEquiv P hT (A i) (A j) f.hom)
  map_id i := InducedCategory.hom_ext (homEquiv_id P hT (A i))
  map_comp {i j l} f g :=
    InducedCategory.hom_ext (homEquiv_comp P hT (A i) (A j) (A l) f.hom g.hom)

instance toArcOn_full (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    (toArcOn P hT A).Full where
  map_surjective {i j} f :=
    ⟨InducedCategory.homMk ((homEquiv P hT (A i) (A j)).symm f.hom),
      InducedCategory.hom_ext ((homEquiv P hT (A i) (A j)).apply_symm_apply f.hom)⟩

instance toArcOn_faithful (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    (toArcOn P hT A).Faithful where
  map_injective {i j} _ _ h := InducedCategory.hom_ext
    ((homEquiv P hT (A i) (A j)).injective
      (congrArg (fun z : (toArcOn P hT A).obj i ⟶ (toArcOn P hT A).obj j => z.hom) h))

instance toArcOn_isEquivalence (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) : (toArcOn P hT A).IsEquivalence where
  essSurj := CategoryTheory.Functor.essSurj_of_surj (F := toArcOn P hT A) Function.surjective_id

/-- The reduced foam/Arc₀ equivalence on any actual matching family (F l.1191–1211). -/
def matchingFamilyEquivalence (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    totalMatchingOn P A ≌ arcOn P A := (toArcOn P hT A).asEquivalence

/-- The reduced category equivalence on the noncrossing matching family of the disk
model (F Lemma 2.2, l.1201–1211). -/
def noncrossingEquivalence (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m) :
    totalMatchingOn P (Matching.toArc P k r) ≌ arcOn P (Matching.toArc P k r) :=
  matchingFamilyEquivalence P hT (Matching.toArc P k r)

instance toArcOn_additive (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    (toArcOn P hT A).Additive where
  map_add {i j} f g := InducedCategory.hom_ext ((homEquiv P hT (A i) (A j)).map_add f.hom g.hom)

instance toArcOn_linear (hT : Transcendental k P.teeVal) {I : Type} (A : I → Arc P k E) :
    (toArcOn P hT A).Linear k where
  map_smul {i j} f r := InducedCategory.hom_ext ((homEquiv P hT (A i) (A j)).map_smul r f.hom)

/-- The family comparisons are strictly inverse on actual foam Hom complexes
(F l.1191–1206). -/
@[simp] theorem fromArcDGOn_toArcDGOn (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) (i j : I) (x : ((matchingDGOn P A).Hom i j).V) :
    ((fromArcDGOn P hT A).map i j).f (((toArcDGOn P hT A).map i j).f x) = x :=
  homInv_homMap P hT (A i) (A j) x

/-- The family comparisons are strictly inverse on the existing Arc₀ Hom complexes
(F l.1191–1206). -/
@[simp] theorem toArcDGOn_fromArcDGOn (hT : Transcendental k P.teeVal) {I : Type}
    (A : I → Arc P k E) (i j : I) (x : (((Arc₀.dgCat hT).pullback A).Hom i j).V) :
    ((toArcDGOn P hT A).map i j).f (((fromArcDGOn P hT A).map i j).f x) = x :=
  homMap_homInv P hT (A i) (A j) x

end ExoticS4.Gl2.Tangle.MatchingModel
