module

public import ExoticS4.Lib.Annular.SubstitutionLevels
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# Local cuts on the arrows and composites of a string

In a simplicial presentation of exterior arrows, require each arrow to
admit its own local cut. A singular simplex of strings is small if each
of its one-dimensional faces, including long edges, has one cut on the
entire parameter simplex. Different edges can use different levels.

Small chains are functorial for all string faces and degeneracies, even
when deleting a vertex makes a composite into an adjacent edge. The
alternating string complex with simplicial coefficients is unchanged up
to quasi-isomorphism. To use it on the categorical coend of F 354–368,
one must realize the intermediate-tangle arrows and the comparisons
between independent cuts at their shared ends (F 378–438, 498–530).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.IntermediateStringCuts

open CategoryTheory Limits Opposite Set TopologicalSpace AlgebraicTopology TauCeti
open scoped Simplicial

variable {L : Type} (X : SimplicialObject TopCat.{0}) (U : L → Opens (X _⦋1⦌))

/-- One level for each arrow of an n-string, including the identity arrows
and all composites. This indexes an open of the space of strings (F 458–464). -/
abbrev Cuts (n : SimplexCategoryᵒᵖ) := (⦋1⦌ ⟶ n.unop) → L

/-- Simultaneous validity of the individual evaluations in a family.
Only finitely many arrows occur (F 399–404, 498–505). -/
def chart (n : SimplexCategoryᵒᵖ) (t : Cuts (L := L) n) : Set (X.obj n) :=
  ⋂ e : ⦋1⦌ ⟶ n.unop, X.map e.op ⁻¹' (U (t e) : Set _)

theorem isOpen_chart (n : SimplexCategoryᵒᵖ) (t : Cuts (L := L) n) :
    IsOpen (chart X U n t) :=
  isOpen_iInter_of_finite fun e => (U (t e)).isOpen.preimage (X.map e.op).hom.continuous

/-- An open cover on arrows suffices in every string degree (F 399–404,
458–464). No level has to serve every arrow. -/
theorem covers (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) (n : SimplexCategoryᵒᵖ) :
    ⋃ t, chart X U n t = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr
    ⟨fun e => (cover (X.map e.op x)).choose, mem_iInter.mpr
      (fun e => (cover (X.map e.op x)).choose_spec)⟩

/-- Restricting a cut assignment recovers the original composite morphism for
each surviving edge. This also covers repeated vertices (F 498–522). -/
theorem restrict_chart {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : Cuts (L := L) n) :
    MapsTo (X.map f) (chart X U n t) (chart X U m (fun e => t (e ≫ f.unop))) :=
  fun x hx => mem_iInter.mpr fun e =>
    Eq.mp (congrArg (fun y => y ∈ U (t (e ≫ f.unop)))
      (ConcreteCategory.congr_hom (X.map_comp f e.op) x)) (mem_iInter.mp hx (e ≫ f.unop))

/-- Strings on which a single level is admissible for every arrow, including
each object's identity and each composite (F 399–426, 831–854). -/
def sharedOpen (n : SimplexCategoryᵒᵖ) (t : L) : Opens (X.obj n) where
  carrier := chart X U n (fun _ => t)
  is_open' := isOpen_chart X U n _

/-- Forgetting or repeating a vertex keeps a simultaneous choice of level.
In particular the middle face of a two-arrow string keeps its level for the
composite (F 831–854). -/
theorem mapsTo_sharedOpen {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (t : L) :
    MapsTo (X.map f) (sharedOpen X U n t) (sharedOpen X U m t) :=
  restrict_chart X U f (fun _ => t)

/-- Two strictly increasing lists of levels on a parameter simplex admit
the common refinement given by their sorted union. Each level in the union
is valid everywhere on the same simplex (F 378–385, 399–426). -/
theorem mapsTo_sharedOpen_union {n : SimplexCategoryᵒᵖ} {P : Type} (s : P → X.obj n)
    [DecidableEq L] {a b : Finset L}
    (ha : ∀ t ∈ a, MapsTo s univ (sharedOpen X U n t))
    (hb : ∀ t ∈ b, MapsTo s univ (sharedOpen X U n t)) :
    ∀ t ∈ a ∪ b, MapsTo s univ (sharedOpen X U n t) :=
  fun t ht => (Finset.mem_union.mp ht).elim (ha t) (hb t)

section SharedLevels

variable (U₀ : ℝ → Opens (X _⦋1⦌))

/-- If each arrow admits an open dense set of levels, a whole finite string
has a common level in any nonempty open collar interval. The long edges impose
the conditions for the composition faces (F 399–426, 831–854). -/
theorem exists_sharedLevel
    (ho : ∀ a : X _⦋1⦌, IsOpen {t | a ∈ U₀ t})
    (hd : ∀ a : X _⦋1⦌, Dense {t | a ∈ U₀ t})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) :
    ∃ t ∈ J, x ∈ sharedOpen X U₀ n t :=
  let ⟨t, ht, h⟩ := (dense_iInter_of_isOpen (fun e : ⦋1⦌ ⟶ n.unop => ho (X.map e.op x))
    (fun e => hd (X.map e.op x))).inter_open_nonempty J hJ hne
  have he : ∀ e : ⦋1⦌ ⟶ n.unop, t ∈ {u | X.map e.op x ∈ U₀ u} := mem_iInter.mp h
  ⟨t, ht, mem_iInter.mpr he⟩

variable (k : Type) [CommRing k]

/-- Take the alternating substitution differential and totalize with the
chain differential in each string degree (F 199–214, 427–438). -/
abbrev totalStrings : SimplicialObject (ChainComplex (ModuleCat k) ℕ) ⥤
    ChainComplex (ModuleCat k) ℕ :=
  alternatingFaceMapComplex _ ⋙ HomologicalComplex₂.totalFunctor (ModuleCat k)
    (c₁ := ComplexShape.down ℕ) (c₂ := ComplexShape.down ℕ) (ComplexShape.down ℕ)

/-- Resolve each string space by strictly increasing lists of shared good
levels and singular chains in the common fixed-level opens (F 378–426,
831–854). -/
def sharedResolution : SimplicialObject (ChainComplex (ModuleCat k) ℕ) where
  obj n := (cechDoubleComplex (sharedOpen X U₀ n) (ModuleCat.of k k)).total (ComplexShape.down ℕ)
  map f := cechTotalMap _ _ (X.map f) (mapsTo_sharedOpen X U₀ f) _
  map_id n := by simp [X.map_id]
  map_comp f g := by
    simpa only [Functor.map_comp] using
      cechTotalMap_comp _ _ _ (mapsTo_sharedOpen X U₀ f) _ _ _ (mapsTo_sharedOpen X U₀ g)

/-- Forget the list while retaining the entire parameter chain and every
substitution of the string (F 399–426, 831–854). -/
def sharedAugmentation : sharedResolution X U₀ k ⟶
    X ⋙ (singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k) where
  app n := cechTotalAugmentation (sharedOpen X U₀ n) _
  naturality _ _ f := cechTotalMap_comp_cechTotalAugmentation _ _ _ (mapsTo_sharedOpen X U₀ f) _

/-- Subdivision into small singular chains and the ordered Čech contraction
compute the chains of all strings. Naturality of the augmentation permits
totalization with the substitution differential (F 399–426, 831–854). -/
theorem quasiIso_total_sharedAugmentation
    (hc : ∀ n (x : X.obj n), ∃ t, x ∈ sharedOpen X U₀ n t) :
    QuasiIso ((totalStrings k).map (sharedAugmentation X U₀ k)) :=
  (HomologicalComplex₂.quasiIso_total_map_flip_iff _ _).mp
    (HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q =>
      quasiIso_cechTotalAugmentation (sharedOpen X U₀ (op ⦋q⦌)) (ModuleCat.of k k)
        (eq_univ_of_forall fun x => mem_iUnion.mpr (hc _ x)))

end SharedLevels

section Relative

variable {X} {Y : SimplicialObject TopCat.{0}}
  {U₀ : ℝ → Opens (X _⦋1⦌)} {V₀ : ℝ → Opens (Y _⦋1⦌)}
  (f : X ⟶ Y) (hf : ∀ t, MapsTo (f.app (op ⦋1⦌)) (U₀ t) (V₀ t))

include hf in
/-- A face inclusion or other map preserving cut levels on arrows preserves
the same simultaneous levels on all strings (F 831–854). -/
theorem mapsTo_sharedOpen_of_naturality (n : SimplexCategoryᵒᵖ) (t : ℝ) :
    MapsTo (f.app n) (sharedOpen X U₀ n t) (sharedOpen Y V₀ n t) :=
  fun x hx => mem_iInter.mpr fun e =>
    Eq.mp (congrArg (fun y => y ∈ V₀ t) (ConcreteCategory.congr_hom (f.naturality e.op) x))
      (hf t (mem_iInter.mp hx e))

variable (k : Type) [CommRing k]

/-- The same level labels give the chain map for a subfamily of strings,
for example a family restricted to prescribed parameter faces (F 399–426,
831–854). -/
def sharedTransport : sharedResolution X U₀ k ⟶ sharedResolution Y V₀ k where
  app n := cechTotalMap _ _ _ (mapsTo_sharedOpen_of_naturality f hf n) _
  naturality n m g := calc
    _ = cechTotalMap _ _ (X.map g ≫ f.app m) _ _ :=
      (cechTotalMap_comp _ _ _ (mapsTo_sharedOpen X U₀ g) _ _ _
        (mapsTo_sharedOpen_of_naturality f hf m)).symm
    _ = cechTotalMap _ _ (f.app n ≫ Y.map g) _ _ := by
      congr 1
      exact f.naturality g
    _ = _ := cechTotalMap_comp _ _ _ (mapsTo_sharedOpen_of_naturality f hf n) _ _ _
      (mapsTo_sharedOpen Y V₀ g)

/-- Forgetting the levels is natural for such maps before taking either the
substitution differential or the relative chains (F 399–426, 831–854). -/
theorem sharedTransport_augmentation :
    sharedTransport f hf k ≫ sharedAugmentation Y V₀ k =
      sharedAugmentation X U₀ k ≫ Functor.whiskerRight f
        ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)) :=
  NatTrans.ext (funext fun n => cechTotalMap_comp_cechTotalAugmentation _ _ _
    (mapsTo_sharedOpen_of_naturality f hf n) _)

/-- Forget the shared level lists on the relative chains of a family of
strings and its prescribed faces, using the mapping cone for relative chains
(F 399–426, 831–854). -/
def relativeSharedAugmentation :=
  HomologicalComplex.homotopyCofiber.mapArrowHom
    ((totalStrings k).map (sharedTransport f hf k))
    ((totalStrings k).map (Functor.whiskerRight f
      ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k))))
    (fun j => ⟨j + 1, rfl⟩)
    (Arrow.homMk' ((totalStrings k).map (sharedAugmentation X U₀ k))
      ((totalStrings k).map (sharedAugmentation Y V₀ k)) (by
        simpa only [Functor.map_comp] using
          congrArg ((totalStrings k).map) (sharedTransport_augmentation f hf k).symm))

/-- The relative comparison is a quasi-isomorphism when shared levels
cover the family and its face subfamily. In each direction the map at the
prescribed faces retains the same levels as the ambient family (F 399–426,
831–854). -/
theorem quasiIso_relativeSharedAugmentation
    (hX : ∀ n (x : X.obj n), ∃ t, x ∈ sharedOpen X U₀ n t)
    (hY : ∀ n (y : Y.obj n), ∃ t, y ∈ sharedOpen Y V₀ n t) :
    QuasiIso (relativeSharedAugmentation f hf k) := by
  have hSource : QuasiIso ((totalStrings k).map (sharedAugmentation X U₀ k)) :=
    quasiIso_total_sharedAugmentation X U₀ k hX
  have hTarget : QuasiIso ((totalStrings k).map (sharedAugmentation Y V₀ k)) :=
    quasiIso_total_sharedAugmentation Y V₀ k hY
  unfold relativeSharedAugmentation
  refine @HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · simpa only [Arrow.homMk'_left] using hSource
  · simpa only [Arrow.homMk'_right] using hTarget

/-- In the relative comparison with the cover pulled back to the prescribed
faces, only the ambient covering condition is needed. Every cut list pulls
back unchanged (F 399–426, 831–854). -/
theorem quasiIso_relativeSharedAugmentation_comap
    (hc : ∀ n (y : Y.obj n), ∃ t, y ∈ sharedOpen Y V₀ n t) :
    QuasiIso (relativeSharedAugmentation
      (U₀ := fun t => Opens.comap (f.app (op ⦋1⦌)).hom (V₀ t)) (V₀ := V₀)
      f (fun _ _ hx => hx) k) := by
  refine quasiIso_relativeSharedAugmentation _ _ _ ?_ hc
  intro n x
  obtain ⟨t, ht⟩ := hc n (f.app n x)
  exact ⟨t, mem_iInter.mpr fun e =>
    Eq.mpr (congrArg (fun y => y ∈ V₀ t) (ConcreteCategory.congr_hom (f.naturality e.op) x))
      (mem_iInter.mp ht e)⟩

end Relative

/-- Comparing two covers with the same level labels is a quasi-isomorphism
if the smaller opens cover the strings. The map keeps all the levels on
each small simplex (F 421–426, 831–854). -/
theorem quasiIso_total_sharedRefinement {U₀ V₀ : ℝ → Opens (X _⦋1⦌)}
    (k : Type) [CommRing k] (hUV : ∀ t, U₀ t ≤ V₀ t)
    (hc : ∀ n (x : X.obj n), ∃ t, x ∈ sharedOpen X U₀ n t) :
    QuasiIso ((totalStrings k).map
      (sharedTransport (U₀ := U₀) (V₀ := V₀) (𝟙 X) (fun t _ hx => hUV t hx) k)) := by
  have := quasiIso_total_sharedAugmentation X V₀ k fun n x =>
    (hc n x).imp fun t ht => mem_iInter.mpr fun e => hUV t (mem_iInter.mp ht e)
  refine (quasiIso_iff_comp_right _ ((totalStrings k).map (sharedAugmentation X V₀ k))).mp ?_
  rw [← Functor.map_comp,
    sharedTransport_augmentation (U₀ := U₀) (V₀ := V₀) (𝟙 X) (fun t _ hx => hUV t hx) k]
  simpa only [Functor.whiskerRight_id', Category.comp_id] using
    quasiIso_total_sharedAugmentation X U₀ k hc

/-- Independent open dense choices on the same family of strings can be
compared in either direction through the resolution using levels good for
both. This also applies to two sets of cut conditions on a shared face
(F 399–426, 831–854). -/
theorem quasiIso_total_sharedCommonRefinement {A B : ℝ → Opens (X _⦋1⦌)}
    (k : Type) [CommRing k]
    (hoA : ∀ a : X _⦋1⦌, IsOpen {t | a ∈ A t}) (hdA : ∀ a : X _⦋1⦌, Dense {t | a ∈ A t})
    (hoB : ∀ a : X _⦋1⦌, IsOpen {t | a ∈ B t}) (hdB : ∀ a : X _⦋1⦌, Dense {t | a ∈ B t})
    {J : Set ℝ} (hJ : IsOpen J) (hne : J.Nonempty) :
    let A' := MeridionalCut.restrictLevels A J
    let B' := MeridionalCut.restrictLevels B J
    let AB := MeridionalCut.restrictLevels (fun t => A t ⊓ B t) J
    let hA (t : ℝ) : AB t ≤ A' t := by
      by_cases ht : t ∈ J <;> simp [AB, A', ht, MeridionalCut.restrictLevels]
    let hB (t : ℝ) : AB t ≤ B' t := by
      by_cases ht : t ∈ J <;> simp [AB, B', ht, MeridionalCut.restrictLevels]
    QuasiIso ((totalStrings k).map
      (sharedTransport (U₀ := AB) (V₀ := A') (𝟙 X) (fun t _ h => hA t h) k)) ∧
    QuasiIso ((totalStrings k).map
      (sharedTransport (U₀ := AB) (V₀ := B') (𝟙 X) (fun t _ h => hB t h) k)) := by
  have hc n (x : X.obj n) : ∃ t, x ∈ sharedOpen X
      (MeridionalCut.restrictLevels (fun t => A t ⊓ B t) J) n t := by
    obtain ⟨t, ht, hx⟩ := exists_sharedLevel X (fun t => A t ⊓ B t)
      (fun a => (hoA a).inter (hoB a)) (fun a => (hdA a).inter_of_isOpen_right (hdB a) (hoB a))
      hJ hne n x
    exact ⟨t, mem_iInter.mpr fun e => by
      simpa only [MeridionalCut.restrictLevels, ite_eq_left ht] using mem_iInter.mp hx e⟩
  exact ⟨quasiIso_total_sharedRefinement X k _ hc, quasiIso_total_sharedRefinement X k _ hc⟩

/-- Singular parameter simplices small for the individual arrow charts.
The subobjects form a simplicial object in the string direction (F 498–522). -/
def small : SimplicialObject SSet.{0} where
  obj n := (X.obj n).smallSingularSubcomplex (chart X U n)
  map {n m} f := (X.obj n).smallSingularSubcomplexMap _ _ (X.map f)
    (fun t e => t (e ≫ f.unop)) (restrict_chart X U f)
  map_id n := (cancel_mono ((X.obj n).smallSingularSubcomplex (chart X U n)).ι).mp (by simp)
  map_comp {n m p} f g := (cancel_mono ((X.obj p).smallSingularSubcomplex (chart X U p)).ι).mp
    (by simp [Category.assoc])

/-- Forget which open contains the parameter simplex, retaining the
string and its entire singular simplex (F 399–426, 498–522). -/
def inclusion : small X U ⟶ X ⋙ TopCat.toSSet where
  app n := ((X.obj n).smallSingularSubcomplex (chart X U n)).ι
  naturality _ _ _ := TopCat.smallSingularSubcomplexMap_ι _ _ _ _ _

section Coefficients

variable {A : Type 1} [Category.{0} A] [Abelian A] [HasCoproducts.{0} A]
  (K : SimplicialObject A)

/-- Apply the string's coefficient face as well as its singular map.
In particular one can take foam cochain complexes at fixed quantum degree
(F 301–309, 354–368). -/
def chains (Z : SimplicialObject SSet.{0}) : SimplicialObject (ChainComplex A ℕ) :=
  (K.prod' Z) ⋙ Functor.uncurry.obj (SSet.chainComplexFunctor A)

/-- The comparison on strings, natural in every simplicial operator,
including the two end actions (F 378–438, 498–522). -/
def compare : chains K (small X U) ⟶ chains K (X ⋙ TopCat.toSSet) :=
  Functor.whiskerRight (NatTrans.prod' (𝟙 K) (inclusion X U))
    (Functor.uncurry.obj (SSet.chainComplexFunctor A))

/-- The two alternating directions give a quasi-isomorphism with the full
singular strings whenever the local cuts cover the arrow space.
Coefficients can change under faces (F 378–438, 498–522). -/
theorem quasiIso_total (cover : ∀ y : X _⦋1⦌, ∃ l, y ∈ U l) :
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (compare X U K)) (ComplexShape.down ℕ)) :=
  (HomologicalComplex₂.quasiIso_total_map_flip_iff _ _).mp
    (HomologicalComplex₂.quasiIso_total_map_of_rows _ fun n => by
      change QuasiIso (((SSet.chainComplexFunctor A).map (𝟙 (K.obj (op ⦋n⦌)))).app _ ≫
        SSet.chainComplexMap ((X.obj (op ⦋n⦌)).smallSingularSubcomplex (chart X U _)).ι _)
      rw [(SSet.chainComplexFunctor A).map_id, NatTrans.id_app, Category.id_comp]
      exact
        (quasiIso_chainComplexMap_smallSingularSubcomplex_ι (K.obj (op ⦋n⦌))
          (chart X U (op ⦋n⦌)) (isOpen_chart X U _) (covers X U cover _)))

end Coefficients

end ExoticS4.Annular.IntermediateStringCuts
