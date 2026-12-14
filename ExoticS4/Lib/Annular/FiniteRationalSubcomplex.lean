module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
import ExoticS4.Lib.Annular.FiniteComoduleSubcomplex
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Filtered colimits of finite rational subcomplexes

Paper X, §7.2, l.4352 uses the exhaustion of a bounded-below complex by finite
subcomplexes. The finite subrepresentation property at X l.4347 yields a filtered
colimit presentation for any cochain complex of rational comodules. If the ambient
terms vanish below a fixed degree, each finite subcomplex has the same lower bound.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace ExoticS4.Annular

universe u v w

variable {k : Type u} [Field k]
  {H : Type v} [AddCommGroup H] [Module k H] [Coalgebra k H]

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-- A subcomplex with finite-dimensional terms and finite support (X l.4352). -/
abbrev FiniteRationalSubcomplex (K : CochainComplex (ComoduleCat.{u, v, w} k H) ℤ) :=
  { S : ∀ i, Subcomodule k H (K.X i) //
    (∀ i j, (S i).map (K.d i j) ≤ S j) ∧
      (∀ i, Module.Finite k (S i).toSubmodule) ∧ Set.Finite { i | S i ≠ ⊥ } }

namespace FiniteRationalSubcomplex

variable {K L : CochainComplex (ComoduleCat.{u, v, w} k H) ℤ}

/-- The zero subcomplex. -/
instance : Bot (FiniteRationalSubcomplex K) where
  bot := ⟨fun _ => ⊥, fun i j => by rw [Subcomodule.map_bot],
    fun i => Module.Finite.bot k (K.X i), by simp⟩

/-- The sum of two finite subcomplexes is a finite subcomplex. -/
instance : SemilatticeSup (FiniteRationalSubcomplex K) where
  sup S T := ⟨fun i => S.val i ⊔ T.val i, by
    intro i j
    rw [Subcomodule.map_sup]
    exact sup_le (S.property.1 i j |>.trans le_sup_left)
      (T.property.1 i j |>.trans le_sup_right), by
    intro i
    let := S.property.2.1 i
    let := T.property.2.1 i
    exact Subcomodule.sup_finite (S.val i) (T.val i), by
    refine (S.property.2.2.union T.property.2.2).subset fun i hi => ?_
    by_contra h
    have hS : S.val i = ⊥ := not_ne_iff.mp fun hS => h (Or.inl hS)
    have hT : T.val i = ⊥ := not_ne_iff.mp fun hT => h (Or.inr hT)
    exact hi (by simp [hS, hT])⟩
  le_sup_left _ _ i := le_sup_left
  le_sup_right _ _ i := le_sup_right
  sup_le _ _ _ h₁ h₂ i := sup_le (h₁ i) (h₂ i)

instance : OrderBot (FiniteRationalSubcomplex K) where
  bot_le _ _ := bot_le

/-- The restriction of the ambient differential to the subcomodules. -/
def differential (S : FiniteRationalSubcomplex K) (i j : ℤ) :
    ComoduleCat.of k H (S.val i) ⟶ ComoduleCat.of k H (S.val j) :=
  ((K.d i j).comp (S.val i).subtype).codRestrict (S.val j)
    fun x => S.property.1 i j (by
      change (K.d i j) ((S.val i).subtype x) ∈ (S.val i).map (K.d i j)
      rw [Subcomodule.subtype_apply]
      exact Subcomodule.mem_map_of_mem _ x.property)

/-- Given a vector in a finite subcomplex, its restricted differential agrees with the
ambient differential (X l.4352). -/
theorem differential_apply (S : FiniteRationalSubcomplex K) (i j : ℤ) (x : S.val i) :
    ((S.differential i j : Comodule.Hom k H (S.val i) (S.val j)) x : K.X j) = K.d i j x := by
  unfold differential
  exact (Comodule.Hom.codRestrict_apply _ _ _ _).trans
    (congrArg (K.d i j) (Subcomodule.subtype_apply _ _))

/-- The cochain complex of the subcomodules with the restricted differential. -/
def complex (S : FiniteRationalSubcomplex K) :
    CochainComplex (ComoduleCat.{u, v, w} k H) ℤ where
  X i := ComoduleCat.of k H (S.val i)
  d := differential S
  shape i j hij := by
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    change (S.differential i j x : K.X j) = 0
    rw [differential_apply, K.shape i j hij, ComoduleCat.zero_apply]
  d_comp_d' i j l _ _ := by
    apply Comodule.Hom.ext
    intro x
    apply Subtype.ext
    change (S.differential j l (S.differential i j x) : K.X l) = 0
    rw [differential_apply, differential_apply, ← ComoduleCat.comp_apply, K.d_comp_d,
      ComoduleCat.zero_apply]

/-- The inclusion into the ambient complex. -/
def ι (S : FiniteRationalSubcomplex K) : S.complex ⟶ K where
  f i := (S.val i).subtype
  comm' i j _ := by
    apply Comodule.Hom.ext
    intro x
    change ↥(S.val i) at x
    change K.d i j ((S.val i).subtype x) = (S.val j).subtype (S.differential i j x)
    rw [Subcomodule.subtype_apply, Subcomodule.subtype_apply]
    exact (S.differential_apply i j x).symm

/-- A containment induces the termwise inclusions of subcomodules. -/
def inclusion {S T : FiniteRationalSubcomplex K} (h : S ≤ T) : S.complex ⟶ T.complex where
  f i := Subcomodule.inclusion (h i)
  comm' i j _ := by
    apply Comodule.Hom.ext
    intro x
    change ↥(S.val i) at x
    apply Subtype.ext
    change (T.differential i j (Subcomodule.inclusion (h i) x) : K.X j) =
      (Subcomodule.inclusion (h j) (S.differential i j x) : K.X j)
    rw [Subcomodule.inclusion_apply (h j)]
    exact (T.differential_apply i j (Subcomodule.inclusion (h i) x)).trans
      ((congrArg (K.d i j) (by
        simp only [Subcomodule.inclusion_apply, Submodule.coe_inclusion])).trans
        (S.differential_apply i j x).symm)

/-- Given an inclusion of finite subcomplexes, the two maps into the ambient complex agree
after composition with that inclusion (X l.4352). -/
@[simp]
theorem inclusion_comp_ι {S T : FiniteRationalSubcomplex K} (h : S ≤ T) :
    inclusion h ≫ T.ι = S.ι := by
  ext i x
  change ↥(S.val i) at x
  change (T.val i).subtype (Subcomodule.inclusion (h i) x) = (S.val i).subtype x
  simp only [Subcomodule.subtype_apply, Subcomodule.inclusion_apply, Submodule.coe_inclusion]

/-- The diagram of finite subcomplexes ordered by inclusion, as used for exhaustion
in X l.4352. -/
def diagram (K : CochainComplex (ComoduleCat.{u, v, w} k H) ℤ) :
    FiniteRationalSubcomplex K ⥤ CochainComplex (ComoduleCat.{u, v, w} k H) ℤ where
  obj := complex
  map f := inclusion (leOfHom f)
  map_id S := by
    ext i x
    change ↥(S.val i) at x
    apply Subtype.ext
    change (Subcomodule.inclusion (le_refl (S.val i)) x : K.X i) = (x : S.val i).val
    simp only [Subcomodule.inclusion_apply, Submodule.coe_inclusion]
  map_comp {S T V} f g := by
    ext i x
    change ↥(S.val i) at x
    apply Subtype.ext
    change (Subcomodule.inclusion ((leOfHom f).trans (leOfHom g) i) x : K.X i) =
      (Subcomodule.inclusion (N := T.val i) (P := V.val i) (leOfHom g i)
        (Subcomodule.inclusion (leOfHom f i) x) : K.X i)
    simp only [Subcomodule.inclusion_apply, Submodule.coe_inclusion]

/-- The inclusions into the ambient complex form a cocone. -/
def cocone (K : CochainComplex (ComoduleCat.{u, v, w} k H) ℤ) : Cocone (diagram K) where
  pt := K
  ι :=
    { app := ι
      naturality := fun _ _ f => (Category.comp_id _).trans (inclusion_comp_ι (leOfHom f)) }

/-- Given an ambient cochain complex whose terms vanish below degree `b`, the terms of
every finite subcomplex vanish below `b`, as needed for the bounded-below exhaustion
in X l.4352. -/
theorem isStrictlyGE (S : FiniteRationalSubcomplex K) (b : ℤ) [K.IsStrictlyGE b] :
    S.complex.IsStrictlyGE b := by
  refine (S.complex.isStrictlyGE_iff b).2 fun i hi => ?_
  let f : S.complex.X i ⟶ K.X i := (S.ι).f i
  let : Mono f := ConcreteCategory.mono_of_injective f (S.val i).subtype_injective
  exact IsZero.of_mono f (K.isZero_of_isStrictlyGE b i hi)

/-- The degreewise image under a cochain map is a finite subcomplex. -/
def image (φ : K ⟶ L) (S : FiniteRationalSubcomplex K) : FiniteRationalSubcomplex L :=
  ⟨fun i => (S.val i).map (φ.f i), by
    intro i j
    rw [Subcomodule.map_map]
    have h : (L.d i j).comp (φ.f i) = (φ.f j).comp (K.d i j) := φ.comm i j
    rw [h, ← Subcomodule.map_map]
    exact Subcomodule.map_mono _ (S.property.1 i j), by
    intro i
    let := S.property.2.1 i
    exact Subcomodule.map_finite (φ.f i) (S.val i), by
    refine S.property.2.2.subset fun i hi h => ?_
    exact hi (by simp [h])⟩

/-- Given a finite subcomplex, its image under the identity is itself (X l.4352). -/
@[simp]
theorem image_id (S : FiniteRationalSubcomplex K) : S.image (𝟙 K) = S :=
  Subtype.ext (funext fun i => Subcomodule.map_id (S.val i))

/-- Given composable cochain maps, the image of a finite subcomplex under their composite
is its successive image under the two maps (X l.4352). -/
theorem image_comp {M : CochainComplex (ComoduleCat.{u, v, w} k H) ℤ} (φ : K ⟶ L)
    (ψ : L ⟶ M) (S : FiniteRationalSubcomplex K) : S.image (φ ≫ ψ) = (S.image φ).image ψ :=
  Subtype.ext (funext fun i => (Subcomodule.map_map (S.val i) (φ.f i) (ψ.f i)).symm)

/-- A cochain map induces a monotone map of finite subcomplexes by taking images. -/
def imageFunctor (φ : K ⟶ L) : FiniteRationalSubcomplex K ⥤ FiniteRationalSubcomplex L :=
  Monotone.functor (f := image φ) (fun _ _ h i => Subcomodule.map_mono _ (h i))

/-- The cochain map corestricted to the degreewise image of a finite subcomplex. -/
def mapToImage (φ : K ⟶ L) (S : FiniteRationalSubcomplex K) :
    S.complex ⟶ (S.image φ).complex := by
  let g (n : ℤ) : Comodule.Hom k H (S.val n) ((S.image φ).val n) :=
    ((φ.f n).comp (S.val n).subtype).codRestrict ((S.image φ).val n) fun x => by
      change (φ.f n) ((S.val n).subtype x) ∈ (S.val n).map (φ.f n)
      rw [Subcomodule.subtype_apply]
      exact Subcomodule.mem_map_of_mem _ x.property
  have hg (n : ℤ) (y : S.val n) : (g n y : L.X n) = φ.f n y :=
    (Comodule.Hom.codRestrict_apply _ _ _ _).trans
      (congrArg (φ.f n) (Subcomodule.subtype_apply _ _))
  refine ⟨g, fun i j _ => Comodule.Hom.ext fun x => Subtype.ext ?_⟩
  change ↥(S.val i) at x
  change ((S.image φ).differential i j (g i x) : L.X j) =
    (g j (S.differential i j x) : L.X j)
  calc
    _ = L.d i j (g i x : L.X i) := (S.image φ).differential_apply i j _
    _ = L.d i j (φ.f i x) := congrArg (L.d i j) (hg i x)
    _ = φ.f j (K.d i j x) := congrArg (fun f : K.X i ⟶ L.X j => f x) (φ.comm i j)
    _ = φ.f j (S.differential i j x : K.X j) :=
      congrArg (φ.f j) (S.differential_apply i j x).symm
    _ = _ := (hg j _).symm

/-- Given a cochain map and a finite subcomplex, corestriction to its image followed by
inclusion recovers the restriction of the cochain map (X l.4352). -/
@[reassoc (attr := simp)]
theorem mapToImage_comp_ι (φ : K ⟶ L) (S : FiniteRationalSubcomplex K) :
    S.mapToImage φ ≫ (S.image φ).ι = S.ι ≫ φ := by
  ext i x
  change ↥(S.val i) at x
  change ((S.image φ).val i).subtype ((S.mapToImage φ).f i x) = φ.f i ((S.val i).subtype x)
  exact congrArg (fun h : S.complex.X i ⟶ L.X i => h x)
    (Comodule.Hom.subtype_comp_codRestrict ((φ.f i).comp (S.val i).subtype) _ _)

instance (S : FiniteRationalSubcomplex K) : Mono S.ι where
  right_cancellation f g h := by
    ext i x
    apply (S.val i).subtype_injective
    exact congrArg (fun m => m.f i x) h

/-- Corestrictions to the images commute with the inclusion maps between finite subcomplexes. -/
def mapDiagram (φ : K ⟶ L) : diagram K ⟶ imageFunctor φ ⋙ diagram L where
  app S := S.mapToImage φ
  naturality {S T} f := by
    apply (cancel_mono (T.image φ).ι).1
    have h : S.image φ ≤ T.image φ := fun i => Subcomodule.map_mono _ (leOfHom f i)
    change (inclusion (leOfHom f) ≫ T.mapToImage φ) ≫ (T.image φ).ι =
      (S.mapToImage φ ≫ inclusion h) ≫ (T.image φ).ι
    rw [Category.assoc, Category.assoc, mapToImage_comp_ι, inclusion_comp_ι h, mapToImage_comp_ι]
    rw [← Category.assoc, inclusion_comp_ι]

private def isColimitOfUnderlying {J : Type*} [Category* J]
    {F : J ⥤ ComoduleCat.{u, v, w} k H} (c : Cocone F)
    (hc : IsColimit ((forget₂ (ComoduleCat k H) (ModuleCat k)).mapCocone c))
    (hcover : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), c.ι.app j y = x) : IsColimit c := by
  let U := forget₂ (ComoduleCat k H) (ModuleCat k)
  let d (s : Cocone F) := hc.desc (U.mapCocone s)
  have hfac (s : Cocone F) (j : J) :
      (d s).hom.comp (c.ι.app j).toLinearMap = (s.ι.app j).toLinearMap :=
    congrArg ModuleCat.Hom.hom (hc.fac (U.mapCocone s) j)
  let desc (s : Cocone F) : c.pt ⟶ s.pt := by
    let f : c.pt →ₗ[k] s.pt := (d s).hom
    refine ⟨f, LinearMap.ext fun x => ?_⟩
    obtain ⟨j, y, rfl⟩ := hcover x
    let ιc : Comodule.Hom k H (F.obj j) c.pt := c.ι.app j
    let ιs : Comodule.Hom k H (F.obj j) s.pt := s.ι.app j
    have hf : f.comp ιc.toLinearMap = ιs.toLinearMap := hfac s j
    have hy : f (ιc y) = ιs y := LinearMap.congr_fun hf y
    change TensorProduct.map f LinearMap.id (Comodule.coact (ιc y)) =
      Comodule.coact (f (ιc y))
    rw [← ιc.map_coact_apply y, hy, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      LinearMap.id_comp, hf, ιs.map_coact_apply]
  have hdesc (s : Cocone F) : U.map (desc s) = d s := ModuleCat.hom_ext rfl
  refine ⟨desc, ?_, ?_⟩
  · intro s j
    apply U.map_injective
    rw [U.map_comp, hdesc]
    exact hc.fac (U.mapCocone s) j
  · intro s m hm
    apply U.map_injective
    rw [hdesc]
    refine hc.uniq (U.mapCocone s) _ fun j => ?_
    change U.map (c.ι.app j) ≫ U.map m = U.map (s.ι.app j)
    rw [← U.map_comp, hm j]

/-- Given a vector in one degree of a rational cochain complex, the finite subrepresentation
property places it in a finite subcomplex (X l.4347, 4352). -/
theorem exists_mem (n : ℤ) (x : K.X n) : ∃ S : FiniteRationalSubcomplex K, x ∈ S.val n := by
  classical
  let degrees : Finset ℤ := {n}
  let vectors (i : ℤ) (hi : i ∈ degrees) : Finset (K.X i) :=
    {(Finset.mem_singleton.mp hi).symm ▸ x}
  obtain ⟨S, hfinite, hzero, hd, hcontains⟩ :=
    exists_finite_subcomodules_stable_under_d K degrees vectors
  refine ⟨⟨S, hd, hfinite, ?_⟩, ?_⟩
  · exact (degrees ∪ degrees.image (· + 1)).finite_toSet.subset fun i hi => by
      by_contra h
      exact hi (hzero i h)
  · exact hcontains n (Finset.mem_singleton_self n) (by simp [vectors])

/-- In each degree, the inclusions of finite subcomplexes give a colimit cocone in comodules. -/
@[no_expose]
def isColimitEval (n : ℤ) :
    IsColimit ((HomologicalComplex.eval _ _ n).mapCocone (cocone K)) := by
  let c := (HomologicalComplex.eval _ _ n).mapCocone (cocone K)
  have hsurj (x : K.X n) :
      ∃ (S : FiniteRationalSubcomplex K) (y : S.val n), (S.val n).subtype y = x := by
    obtain ⟨S, hx⟩ := exists_mem n x
    exact ⟨S, ⟨x, hx⟩, Subcomodule.subtype_apply _ _⟩
  refine isColimitOfUnderlying c ?_ hsurj
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ hsurj ?_
  intro S x hx
  have hx' : (S.val n).subtype x = 0 := hx
  have hz : x = 0 :=
    (S.val n).subtype_injective (hx'.trans (map_zero (S.val n).subtype).symm)
  refine ⟨S, le_rfl, ?_⟩
  rw [hz]
  exact map_zero _

/-- Given a rational cochain complex, the canonical inclusion cocone presents it as the
filtered colimit of its finite subcomplexes. This gives the exhaustion in X l.4352
and holds for arbitrary cochain complexes of rational comodules. -/
@[no_expose]
def isColimit : IsColimit (cocone K) :=
  HomologicalComplex.isColimitOfEval _ _ isColimitEval

/-- Given a cochain map, the corestrictions to the termwise images induce that map
on the colimit. -/
theorem isColimit_desc_mapDiagram (φ : K ⟶ L) :
    (isColimit (K := K)).desc
      ((Cocone.precompose (mapDiagram φ)).obj ((cocone L).whisker (imageFunctor φ))) = φ := by
  let s := (Cocone.precompose (mapDiagram φ)).obj ((cocone L).whisker (imageFunctor φ))
  exact (isColimit.uniq s φ (fun S => (mapToImage_comp_ι φ S).symm)).symm

end FiniteRationalSubcomplex

end ExoticS4.Annular
