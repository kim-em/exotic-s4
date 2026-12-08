module

public import ExoticS4.Lib.Annular.MeridionalRefinement
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Shared cuts on strings of substitutions

For a simplicial space of strings, pull a fixed-level open back along *every* vertex.
Restricting a string then preserves the level even when an individual substitution
does not carry every cut on its source to a cut on its target (F l.339–352, 399–426).
The construction concerns ordinary exterior chains with constant coefficients.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open CategoryTheory Opposite Set TopologicalSpace TauCeti AlgebraicTopology
open scoped Simplicial

variable (X : SimplicialObject TopCat.{0}) (U : ℝ → Opens (X _⦋0⦌))

/-- Evaluation at a stage of a string of substitutions (F l.339–342). -/
def stage (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    X.obj n ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n.unop i).op

/-- Restriction evaluates at the corresponding vertex of the original string.
This includes skipping intermediate composites and deleting the initial exterior
(F l.339–342). -/
theorem map_comp_stage {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (i : Fin (m.unop.len + 1)) :
    X.map f ≫ stage X m i = stage X n (f.unop.toOrderHom i) :=
  (X.map_comp f (SimplexCategory.const ⦋0⦌ m.unop i).op).symm

/-- The open of strings on which a single meridional cut works at every stage
(F l.399–401, 421–426). -/
def stringOpen (n : SimplexCategoryᵒᵖ) (t : ℝ) : Opens (X.obj n) where
  carrier := ⋂ i, (stage X n i) ⁻¹' (U t : Set _)
  is_open' := isOpen_iInter_of_finite fun i ↦ (U t).isOpen.preimage (stage X n i).hom.continuous

/-- Every simplicial operator carries shared cuts to shared cuts (F l.339–342, 421–426). -/
theorem mapsTo_stringOpen {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : ℝ) :
    MapsTo (X.map f) (stringOpen X U n t) (stringOpen X U m t) :=
  fun x hx ↦ mem_iInter.mpr fun i ↦
    Eq.mpr (congrArg (· ∈ U t) (ConcreteCategory.congr_hom (map_comp_stage X f i) x))
      (mem_iInter.mp hx (f.unop.toOrderHom i) : stage X n _ x ∈ U t)

variable (k : Type) [CommRing k]

/-- The ordered Čech–singular resolution in the cut direction is simplicial
in the substitution direction (F l.339–342, 421–426). -/
def stringResolution : SimplicialObject (ChainComplex (ModuleCat k) ℕ) where
  obj n := (cechDoubleComplex (stringOpen X U n) (ModuleCat.of k k)).total (ComplexShape.down ℕ)
  map f := cechTotalMap _ _ (X.map f) (mapsTo_stringOpen X U f) _
  map_id n := by simp [X.map_id]
  map_comp f g := by
    simpa only [Functor.map_comp] using
      cechTotalMap_comp _ _ _ (mapsTo_stringOpen X U f) _ _ _ (mapsTo_stringOpen X U g)

/-- Forgetting cuts commutes with all substitutions and restrictions in the given
simplicial space of strings (F l.385, 421–426). -/
def stringAugmentation : stringResolution X U k ⟶
    X ⋙ (singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k) where
  app n := cechTotalAugmentation (stringOpen X U n) _
  naturality _ _ f := cechTotalMap_comp_cechTotalAugmentation _ _ _ (mapsTo_stringOpen X U f) _

section Transport

variable {X U} {Y : SimplicialObject TopCat.{0}} {V : ℝ → Opens (Y _⦋0⦌)}
  (front : X ⟶ Y) (hf : ∀ t, MapsTo (front.app (op ⦋0⦌)) (U t) (V t))

include hf in
/-- Checking transport at vertices suffices to retain every shared cut along the
whole string. A transverse front movement preserving longitudinal coordinates is the
intended application (F l.339–352, 421–430). -/
theorem mapsTo_stringOpen_of_naturality (n : SimplexCategoryᵒᵖ) (t : ℝ) :
    MapsTo (front.app n) (stringOpen X U n t) (stringOpen Y V n t) :=
  fun x hx ↦ mem_iInter.mpr fun i ↦ Eq.mp (congrArg (· ∈ V t) (ConcreteCategory.congr_hom
    (front.naturality (SimplexCategory.const ⦋0⦌ n.unop i).op) x))
      (hf t (mem_iInter.mp hx i))

/-- Transport acts on the cut complexes compatibly with every face of the given
simplicial family, including composing stages (F l.354–368, 421–430). -/
def stringTransport : stringResolution X U k ⟶ stringResolution Y V k where
  app n := cechTotalMap _ _ _ (mapsTo_stringOpen_of_naturality front hf n) _
  naturality n m f := calc
    _ = cechTotalMap _ _ (X.map f ≫ front.app m) _ _ :=
      (cechTotalMap_comp _ _ _ (mapsTo_stringOpen X U f) _ _ _
        (mapsTo_stringOpen_of_naturality front hf m)).symm
    _ = cechTotalMap _ _ (front.app n ≫ Y.map f) _ _ := by
      congr 1
      exact front.naturality f
    _ = _ := cechTotalMap_comp _ _ _ (mapsTo_stringOpen_of_naturality front hf n) _ _ _
      (mapsTo_stringOpen Y V f)

/-- Transport followed by forgetting all levels is ordinary singular transport,
naturally on substitution strings (F l.354–368, 421–430). -/
theorem stringTransport_augmentation :
    stringTransport k front hf ≫ stringAugmentation Y V k =
      stringAugmentation X U k ≫ Functor.whiskerRight front
        ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)) :=
  NatTrans.ext (funext fun n ↦ cechTotalMap_comp_cechTotalAugmentation _ _ _
    (mapsTo_stringOpen_of_naturality front hf n) _)

end Transport

/-- For vertexwise open dense choices, every finite string has a common level in
any prescribed open interval (F l.399–404). No cut is selected globally. -/
theorem exists_stringLevel
    (ho : ∀ v : X _⦋0⦌, IsOpen {t | v ∈ U t})
    (hd : ∀ v : X _⦋0⦌, Dense {t | v ∈ U t})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ∃ t ∈ J, x ∈ stringOpen X U n t :=
  let ⟨t, ht, h⟩ := (dense_iInter_of_isOpen (fun i ↦ ho (stage X n i x))
    (fun i ↦ hd (stage X n i x))).inter_open_nonempty J hJ hne
  ⟨t, ht, mem_iInter.mpr fun i ↦ mem_iInter.mp h i⟩

/-- The augmentation is a quasi-isomorphism after taking the alternating faces of
substitution strings and totalizing with the cut and singular chains (F l.339–342,
405–421). The hypothesis concerns ordinary open covers in each string degree. -/
theorem quasiIso_total_stringAugmentation
    (hc : ∀ n (x : X.obj n), ∃ t, x ∈ stringOpen X U n t) :
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (stringAugmentation X U k)) (ComplexShape.down ℕ)) :=
  (HomologicalComplex₂.quasiIso_total_map_flip_iff _ _).mp
    (HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q ↦
      quasiIso_cechTotalAugmentation (stringOpen X U (op ⦋q⦌)) (ModuleCat.of k k)
        (eq_univ_of_forall fun x ↦ mem_iUnion.mpr (hc _ x)))

section Smooth

open Classical in
/-- Restrict the labels of a fixed-level cover to the chosen collar interval (F l.380–384). -/
def restrictLevels {B : TopCat} (U : ℝ → Opens B) (J : Set ℝ) (t : ℝ) : Opens B :=
  if t ∈ J then U t else ⊥

open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι ν : Type} [Finite ι] [Finite ν]
variable {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ} {center : ν → P → ℝ}
variable (hK : ∀ i, IsCompact (K i)) (hh : ∀ i, ContDiff ℝ ∞ (height i))
  (hc : ∀ j, Continuous (center j))

include hK hh in
/-- For fixed chart data, the good levels before restricting to the collar interval
are dense at *each* parameter (F l.399–401). -/
theorem dense_chartLevels (p : P) :
    Dense {t | (p, t) ∈ goodLevels univ K height center} :=
  dense_iff_inter_open.mpr fun J hJ hne ↦
    let ⟨t, ht, hr, haway⟩ := exists_goodLevel (J := J) hJ hne hK hh (center := center) p
    ⟨t, ht, mem_univ t, hr, haway⟩

/-- The fixed-level opens of a smooth chart, pulled back by a continuous map of
the exterior at a vertex of the string (F l.399–401, 421–426). -/
def chartStageOpen (read : X _⦋0⦌ ⟶ TopCat.of P) (t : ℝ) : Opens (X _⦋0⦌) :=
  Opens.comap read.hom (fixedLevelOpen (B := TopCat.of P) (goodLevels univ K height center)
    (isOpen_goodLevels isOpen_univ hK hh hc) t)

/-- The total chain comparison for a simplicial family evaluated in a compact-strand
chart with finitely many input centers. All cuts lie in the prescribed open collar
interval, including at endpoints of a string (F l.399–426). -/
theorem quasiIso_total_chartStrings (read : X _⦋0⦌ ⟶ TopCat.of P)
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    QuasiIso (HomologicalComplex₂.total.map ((alternatingFaceMapComplex _).map
      (stringAugmentation X (restrictLevels (chartStageOpen X hK hh hc read) J) k))
      (ComplexShape.down ℕ)) := by
  classical
  apply quasiIso_total_stringAugmentation
  intro n x
  obtain ⟨t, ht, h⟩ := exists_stringLevel X (chartStageOpen X hK hh hc read)
    (fun v ↦ (isOpen_goodLevels isOpen_univ hK hh hc).preimage
      ((continuous_const (y := read v)).prodMk continuous_id))
    (fun v ↦ dense_chartLevels hK hh (center := center) (read v)) hJ hne n x
  exact ⟨t, mem_iInter.mpr fun i ↦ by simpa only [restrictLevels, ite_eq_left ht] using mem_iInter.mp h i⟩

end Smooth

/-- Capping the only empty-port input by the nullary empty tangle forgets its center.
A cut chosen on exteriors and preserved by all such caps would equal the cut of the
empty exterior for every input center. Placing the center there is impossible
(F l.354–359, 380–398). -/
theorem no_cap_invariant_center_selector (J : Set ℝ) :
    ¬ ∃ (emptyCut : J) (oneCut : J → J),
      (∀ c, oneCut c ≠ c) ∧ ∀ c, oneCut c = emptyCut :=
  fun ⟨t, _, avoids, cap⟩ ↦ avoids t (cap t)

end ExoticS4.Annular.MeridionalCut
