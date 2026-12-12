module

public import ExoticS4.Lib.Homological.DGCat.BarMap
public import ExoticS4.Lib.Homological.DGCat.BarMapRight
public import ExoticS4.Lib.Homological.DGCat.BarLength
public import ExoticS4.Lib.Homological.DGCat.BarMapCoherent
public import ExoticS4.Lib.Homological.DGCat.BarHigher
public import ExoticS4.Lib.Homological.DGCat.BarSupport
public import ExoticS4.Lib.Homological.DGCat.BarCone
public import ExoticS4.Lib.Homological.DGCat.BarAcyclic
public import ExoticS4.Lib.Homological.DGCat.PointedModuleHomotopy
public import ExoticS4.Lib.Homological.DGCat.OrthogonalSplitting
public import ExoticS4.Lib.Homological.DGCat.Yoneda
public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.DGCat.BankDifferential
public import ExoticS4.Lib.Homological.DGCat.SheetProjector
public import ExoticS4.Lib.Homological.DGCat.DualNumbers

/-!
# DG-category bar functoriality, acyclicity, orthogonal splitting, Yoneda, balance, and dual numbers

This pure-library assembly unifies fifteen `ExoticS4.Lib.Homological.DGCat` leaves covering
two-sided bar functoriality, the direct-sum bar-length filtration, coherent and higher endpoint
operations, bar support descent, bar cones and acyclicity transfer, pointed-module homotopies,
orthogonal block splitting, dg Yoneda equivalences, coend bar balance, nonclosed bank
differentials, binary sheet projectors, and split dual-number extensions:

1. **Section 1 — Two-Sided Bar Functoriality, Length Filtration & Coherent Higher Maps**
   (`BarMap`, `BarMapRight`, `BarLength`, `BarMapCoherent`, `BarHigher`): bifunctorial bar maps
   `barBimap`, interchange between left and right induced maps, odd left-module homotopy descent,
   length-filtration preservation and exact top-layer identification, end-action difference local
   nilpotence between right and left module endomorphisms, embedding of right and two-sided strict
   bar maps into `CoherentBar.Map` with a chain isomorphism `(strict M L).complex ≃ barTensor M L`,
   and arity-zero realization of strict module maps inside `BarHigher.Operations` and reduced
   chains (`TwoSidedBarCoherentPackage`).
2. **Section 2 — Bar Support, Bar Cones & Acyclicity Transfer Package**
   (`BarSupport`, `BarCone`, `BarAcyclic`): exact identification of `barStageV` with
   `barLengthBelow`/`barLength`, full equivalence
   `(barTensor M (LeftModule.cone φ)).Acyclic ↔ (barMap M φ).QuasiIso` over any commutative ring,
   bigraded cone exactness (injectivity, surjectivity, and bidegree `LinearEquiv`), two-out-of-three
   acyclicity for cones, two-sided field quasi-isomorphism invariance, and support vanishing from
   acyclicity, objectwise contractions, first/second-page shortening, and locally nilpotent
   filtered actions (`BarConeAcyclicSupportPackage`).
3. **Section 3 — Pointed-Module Homotopy, Orthogonal Splitting & DG Yoneda Package**
   (`PointedModuleHomotopy`, `OrthogonalSplitting`, `Yoneda`): natural total and bigraded dg
   Yoneda equivalences `(M.obj a).H ≃ₗ[k] (barTensor M (C.yoneda a)).H`, factorization of
   `barPairWith` through `barMap (L.ofElement a x)` and `yonedaUnit`, cohomology-class invariance
   of pointed module maps and length-zero pairings, blockwise naturality of `barBlockIncl` and
   `barBlockProj` with respect to `barMap`, `barMapRight`, and `barBimap`, orthogonal splitting of
   acyclicity, `CohGE`, and quasi-isomorphisms, and block-diagonal collapse of representable bar
   constructions (`PointedYonedaOrthogonalPackage`).
4. **Section 4 — Bar Balance, Bank Differentials, Sheet Projectors & Dual Numbers Package**
   (`BarBalance`, `BankDifferential`, `SheetProjector`, `DualNumbers`): bifunctoriality, bidegree,
   length, orthogonal vanishing, and nonclosed differential criteria for `crossingWord`, Yoneda
   augmentation evaluation of `barPair.mapH₂`, involution and orthogonal complementary idempotent
   laws for `sheetProjector` under `SectorSplitting.ReadsVolume`, balance and cross-sector
   vanishing of sheet projectors across `barPair`, and split dual-number extensions of complexes,
   dg categories, modules, orthogonal partitions, sector splittings, and `ReadsVolume` lifts
   with square-zero vanishing of infinitesimal pairings (`BarBalanceProjectorDualNumbersPackage`).
5. **Section 5 — Master DGCat Bar-Acyclic Splitting & Balance Assembly**: top-level bundled
   structure `DGCatBarAcyclicSplittingMasterPackage` and four flagship master theorems uniting all
   fifteen leaves into one cohesive dg-bar interface.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGCatBarAcyclicSplittingAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.GComplex
open ExoticS4.DGCat
open ExoticS4.DGCat.OrthogonalSplitting

set_option maxSynthPendingDepth 16

/-! ## Foundations: Quasi-isomorphisms, bigraded equivalences, and module composition -/

section Foundations

variable {k : Type} [CommRing k] {A B D : GComplex k}

/-- Identity chain maps are quasi-isomorphisms. -/
theorem quasiIso_id (A : GComplex k) : (GComplex.Hom.id A).QuasiIso :=
  (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id

/-- Quasi-isomorphisms are closed under composition. -/
theorem quasiIso_comp {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap]
  exact hg.comp hf

/-- Two-out-of-three on the left: if `g ∘ f` and `f` are quasi-isomorphisms, so is `g`. -/
theorem quasiIso_of_comp_left {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff g.mapH hf).mp hcomp

/-- Two-out-of-three on the right: if `g ∘ f` and `g` are quasi-isomorphisms, so is `f`. -/
theorem quasiIso_of_comp_right {f : GComplex.Hom A B} {g : GComplex.Hom B D}
    (hcomp : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso := by
  have hmap : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_comp g f ξ
  rw [GComplex.Hom.QuasiIso, hmap] at hcomp
  exact (Function.Bijective.of_comp_iff' hg f.mapH).mp hcomp

/-- Pointwise equal chain maps have equivalent `QuasiIso` properties. -/
theorem quasiIso_congr {f g : GComplex.Hom A B} (h : ∀ x, f.f x = g.f x) :
    f.QuasiIso ↔ g.QuasiIso := by
  have hmap : f.mapH = g.mapH := LinearMap.ext fun ξ => GComplex.Hom.mapH_congr h ξ
  simp only [GComplex.Hom.QuasiIso, hmap]

/-- If `g ∘ f = id` on chains, then `g.mapH (f.mapH ξ) = ξ`. -/
theorem mapH_left_inv_of_chain {f : GComplex.Hom A B} {g : GComplex.Hom B A}
    (h : ∀ x, g.f (f.f x) = x) (ξ : A.H) : g.mapH (f.mapH ξ) = ξ :=
  (GComplex.Hom.mapH_comp g f ξ).symm.trans
    ((GComplex.Hom.mapH_congr (φ := g.comp f) (ψ := GComplex.Hom.id A) h ξ).trans
      (GComplex.Hom.mapH_id A ξ))

/-- If `g₁ ∘ f₁ = g₂ ∘ f₂` on chains, then `g₁.mapH (f₁.mapH ξ) = g₂.mapH (f₂.mapH ξ)`. -/
theorem mapH_square_of_chain {E : GComplex k}
    {f₁ : GComplex.Hom A B} {g₁ : GComplex.Hom B E}
    {f₂ : GComplex.Hom A D} {g₂ : GComplex.Hom D E}
    (h : ∀ x, g₁.f (f₁.f x) = g₂.f (f₂.f x)) (ξ : A.H) :
    g₁.mapH (f₁.mapH ξ) = g₂.mapH (f₂.mapH ξ) :=
  (GComplex.Hom.mapH_comp g₁ f₁ ξ).symm.trans
    ((GComplex.Hom.mapH_congr (φ := g₁.comp f₁) (ψ := g₂.comp f₂) h ξ).trans
      (GComplex.Hom.mapH_comp g₂ f₂ ξ))

/-- Difference of cocycle classes equals the class of the difference. -/
theorem cls_sub_eq (A : GComplex k) {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0) :
    A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
  (Submodule.mkQ (A.coboundaries.comap A.cocycles.subtype)).map_sub
    (⟨x, hx⟩ : A.cocycles) (⟨y, hy⟩ : A.cocycles)

/-- Total cohomology equivalence induced by a quasi-isomorphism. -/
def mapHEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective f.mapH hf

/-- Homogeneous projection fixes cohomology classes already lying in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (f.mapH.restrict fun _ hξ => f.mapH_mem_Hdeg hξ)
    ⟨fun ⟨ξ₁, _⟩ ⟨ξ₂, _⟩ he => Subtype.ext (hf.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hf.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change f.mapH (A.HProj (h, q) ξ) = η
       rw [f.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]⟩

/-- Quasi-isomorphisms preserve and reflect acyclicity. -/
theorem acyclic_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) :
    A.Acyclic ↔ B.Acyclic :=
  ⟨fun hA η => by
    obtain ⟨ξ, rfl⟩ := hf.2 η
    rw [hA ξ, map_zero],
   fun hB ξ => hf.1 ((hB (f.mapH ξ)).trans (map_zero f.mapH).symm)⟩

/-- Quasi-isomorphisms preserve and reflect diagonal cohomology lower bounds `CohGE n`. -/
theorem cohGE_iff_of_quasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n :=
  ⟨fun hA => GComplex.CohGE.of_surjective f hf.2 hA,
   fun hB => GComplex.CohGE.of_injective f hf.1 hB⟩

/-- Two chain maps with equal `mapH` agree on `QuasiIso`. -/
theorem quasiIso_iff_of_mapH_eq {f g : GComplex.Hom A B} (h : f.mapH = g.mapH) :
    f.QuasiIso ↔ g.QuasiIso := by
  simp only [GComplex.Hom.QuasiIso, h]

/-- Identity map of a left dg module. -/
def leftModuleId {C : DGCat k} (L : C.LeftModule) : L.Hom L where
  app c := GComplex.Hom.id (L.obj c)
  natural _ _ _ _ := rfl

/-- Composition of maps of left dg modules. -/
def leftModuleComp {C : DGCat k} {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') : L.Hom L'' where
  app c := (ψ.app c).comp (φ.app c)
  natural a b f x := by
    change (ψ.app b).f ((φ.app b).f (L.actL a b f x)) =
      L''.actL a b f ((ψ.app a).f ((φ.app a).f x))
    rw [φ.app_actL, ψ.app_actL]

/-- Identity map of a right dg module. -/
def rightModuleId {C : DGCat k} (M : C.RightModule) : M.Hom M where
  app c := GComplex.Hom.id (M.obj c)
  natural _ _ _ _ := rfl

/-- Composition of maps of right dg modules. -/
def rightModuleComp {C : DGCat k} {M M' M'' : C.RightModule}
    (ψ : M'.Hom M'') (φ : M.Hom M') : M.Hom M'' where
  app c := (ψ.app c).comp (φ.app c)
  natural a b f x := by
    change (ψ.app a).f ((φ.app a).f (M.actR a b x f)) =
      M''.actR a b ((ψ.app b).f ((φ.app b).f x)) f
    rw [φ.app_actR, ψ.app_actR]

end Foundations

/-! ## Section 1: Two-Sided Bar Functoriality, Length Filtration & Coherent Higher Maps -/

section TwoSidedBarCoherent

variable {k : Type} [CommRing k] {C : DGCat k}

/-! ### 1.1 Bifunctoriality and interchange of `barMap` and `barMapRight` -/

/-- `barMap` preserves identity left-module maps at chain level. -/
theorem barMap_id (M : C.RightModule) (L : C.LeftModule) (x : (barTensor M L).V) :
    (barMap M (leftModuleId L)).f x = x :=
  barMapV_id M x

/-- `barMap` preserves composition of left-module maps at chain level. -/
theorem barMap_comp (M : C.RightModule) {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') (x : (barTensor M L).V) :
    (barMap M (leftModuleComp ψ φ)).f x = (barMap M ψ).f ((barMap M φ).f x) :=
  (barMapV_comp false false M (fun c => (ψ.app c).f) (fun c => (φ.app c).f) x).symm

/-- Pointwise equal left-module maps induce the same bar chain map. -/
theorem barMap_congr (M : C.RightModule) {L L' : C.LeftModule}
    {φ φ' : L.Hom L'} (h : ∀ c x, (φ.app c).f x = (φ'.app c).f x)
    (x : (barTensor M L).V) :
    (barMap M φ).f x = (barMap M φ').f x :=
  barMapV_congr false M h x

/-- `barMap` induces the identity on cohomology for `leftModuleId`. -/
theorem barMap_id_mapH (M : C.RightModule) (L : C.LeftModule) (ξ : (barTensor M L).H) :
    (barMap M (leftModuleId L)).mapH ξ = ξ :=
  (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (barMap_id M L) ξ).trans
    (GComplex.Hom.mapH_id _ ξ)

/-- `barMap` is functorial on cohomology. -/
theorem barMap_comp_mapH (M : C.RightModule) {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') (ξ : (barTensor M L).H) :
    (barMap M (leftModuleComp ψ φ)).mapH ξ =
      (barMap M ψ).mapH ((barMap M φ).mapH ξ) :=
  (GComplex.Hom.mapH_congr (ψ := (barMap M ψ).comp (barMap M φ))
    (barMap_comp M ψ φ) ξ).trans (GComplex.Hom.mapH_comp (barMap M ψ) (barMap M φ) ξ)

/-- `barMapRight` preserves `rightModuleId` at chain level. -/
theorem barMapRight_id_eq (M : C.RightModule) (L : C.LeftModule) (x : (barTensor M L).V) :
    (barMapRight (rightModuleId M) L).f x = x :=
  barMapRight_id (rightModuleId M) (fun _ _ => rfl) L x

/-- `barMapRight` preserves `rightModuleComp` at chain level. -/
theorem barMapRight_comp_eq {M M' M'' : C.RightModule}
    (ψ : M'.Hom M'') (φ : M.Hom M') (L : C.LeftModule) (x : (barTensor M L).V) :
    (barMapRight (rightModuleComp ψ φ) L).f x =
      (barMapRight ψ L).f ((barMapRight φ L).f x) :=
  (barMapRight_comp ψ φ (rightModuleComp ψ φ) (fun _ _ => rfl) L x).symm

/-- `barMapRight` induces the identity on cohomology for `rightModuleId`. -/
theorem barMapRight_id_mapH (M : C.RightModule) (L : C.LeftModule)
    (ξ : (barTensor M L).H) :
    (barMapRight (rightModuleId M) L).mapH ξ = ξ :=
  (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (barMapRight_id_eq M L) ξ).trans
    (GComplex.Hom.mapH_id _ ξ)

/-- `barMapRight` is functorial on cohomology. -/
theorem barMapRight_comp_mapH {M M' M'' : C.RightModule}
    (ψ : M'.Hom M'') (φ : M.Hom M') (L : C.LeftModule) (ξ : (barTensor M L).H) :
    (barMapRight (rightModuleComp ψ φ) L).mapH ξ =
      (barMapRight ψ L).mapH ((barMapRight φ L).mapH ξ) :=
  (GComplex.Hom.mapH_congr (ψ := (barMapRight ψ L).comp (barMapRight φ L))
    (barMapRight_comp_eq ψ φ L) ξ).trans
    (GComplex.Hom.mapH_comp (barMapRight ψ L) (barMapRight φ L) ξ)

/-- The two-sided bifunctorial bar chain map induced by a right-module map `ψ : M → M'` and a
left-module map `φ : L → L'`. -/
def barBimap {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') :
    GComplex.Hom (barTensor M L) (barTensor M' L') :=
  (barMapRight ψ L').comp (barMap M φ)

/-- Interchange law: applying the right-module map first and the left-module map second gives
the exact same chain map as `barBimap`. -/
theorem barBimap_eq_swap {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (x : (barTensor M L).V) :
    (barBimap ψ φ).f x = ((barMap M' φ).comp (barMapRight ψ L)).f x :=
  barMapRight_barMapV ψ false (fun c => (φ.app c).f) x

/-- Action of `barBimap` on length-zero bar pairings. -/
theorem barBimap_pair {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V) :
    (barBimap ψ φ).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L' c).f ((ψ.app c).f m ⊗ₜ[k] (φ.app c).f x) := by
  change (barMapRight ψ L').f ((barMap M φ).f ((barPair M L c).f (m ⊗ₜ[k] x))) = _
  rw [barMap_pair, barMapRight_pair]

/-- `barBimap` of identities is the identity at chain level. -/
theorem barBimap_id (M : C.RightModule) (L : C.LeftModule) (x : (barTensor M L).V) :
    (barBimap (rightModuleId M) (leftModuleId L)).f x = x := by
  change (barMapRight (rightModuleId M) L).f ((barMap M (leftModuleId L)).f x) = x
  rw [barMap_id, barMapRight_id_eq]

/-- Bifunctorial composition law for `barBimap` at chain level. -/
theorem barBimap_comp {M M' M'' : C.RightModule} {L L' L'' : C.LeftModule}
    (ψ₂ : M'.Hom M'') (ψ₁ : M.Hom M') (φ₂ : L'.Hom L'') (φ₁ : L.Hom L')
    (x : (barTensor M L).V) :
    (barBimap (rightModuleComp ψ₂ ψ₁) (leftModuleComp φ₂ φ₁)).f x =
      (barBimap ψ₂ φ₂).f ((barBimap ψ₁ φ₁).f x) := by
  change (barMapRight (rightModuleComp ψ₂ ψ₁) L'').f
      ((barMap M (leftModuleComp φ₂ φ₁)).f x) =
    (barMapRight ψ₂ L'').f ((barMap M' φ₂).f ((barMapRight ψ₁ L').f ((barMap M φ₁).f x)))
  rw [barMap_comp, barMapRight_comp_eq]
  exact congrArg (barMapRight ψ₂ L'').f
    (barMapRight_barMapV ψ₁ false (fun c => (φ₂.app c).f) ((barMap M φ₁).f x))

/-- Bifunctorial composition law for `barBimap` on cohomology. -/
theorem barBimap_comp_mapH {M M' M'' : C.RightModule} {L L' L'' : C.LeftModule}
    (ψ₂ : M'.Hom M'') (ψ₁ : M.Hom M') (φ₂ : L'.Hom L'') (φ₁ : L.Hom L')
    (ξ : (barTensor M L).H) :
    (barBimap (rightModuleComp ψ₂ ψ₁) (leftModuleComp φ₂ φ₁)).mapH ξ =
      (barBimap ψ₂ φ₂).mapH ((barBimap ψ₁ φ₁).mapH ξ) :=
  (GComplex.Hom.mapH_congr (ψ := (barBimap ψ₂ φ₂).comp (barBimap ψ₁ φ₁))
    (barBimap_comp ψ₂ ψ₁ φ₂ φ₁) ξ).trans
    (GComplex.Hom.mapH_comp (barBimap ψ₂ φ₂) (barBimap ψ₁ φ₁) ξ)

private theorem mapStep_sub (o : Bool) {W W' : C.Obj → GComplex k}
    (g₁ g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) :
    mapStep o (fun c => g₁ c - g₂ c) c = mapStep o g₁ c - mapStep o g₂ c := by
  refine barStep_ext fun c' a t => ?_
  rw [LinearMap.sub_apply, mapStep_gen, mapStep_gen, mapStep_gen, LinearMap.sub_apply, map_sub]

private theorem mapT_sub (o : Bool) {L L' : C.LeftModule}
    (g₁ g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    ∀ s c, mapT o (fun c => g₁ c - g₂ c) s c = mapT o g₁ s c - mapT o g₂ s c
  | 0, _ => rfl
  | s + 1, c =>
    (congrArg (fun f => mapStep o f c) (funext fun c' => mapT_sub o g₁ g₂ s c')).trans
      (mapStep_sub o (mapT o g₁ s) (mapT o g₂ s) c)

private theorem mapLayerW_sub (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g₁ g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapLayerW o M (fun c => g₁ c - g₂ c) = mapLayerW o M g₁ - mapLayerW o M g₂ := by
  refine layerW_ext fun c m t => ?_
  rw [LinearMap.sub_apply, mapLayerW_gen, mapLayerW_gen, mapLayerW_gen,
    LinearMap.sub_apply, map_sub]

private theorem barMapV_sub (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g₁ g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV o M (fun c => g₁ c - g₂ c) = barMapV o M g₁ - barMapV o M g₂ := by
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.sub_apply, barMapV_incl, barMapV_incl, barMapV_incl, ← map_sub]
  refine congrArg (barLayerIncl M L' s) ?_
  have hL : mapLayer o M (fun c => g₁ c - g₂ c) s = mapLayer o M g₁ s - mapLayer o M g₂ s :=
    (congrArg (mapLayerW o M) (funext fun c => mapT_sub o g₁ g₂ s c)).trans
      (mapLayerW_sub o M (mapT o g₁ s) (mapT o g₂ s))
  exact LinearMap.congr_fun hL y

/-- An odd left-module homotopy `s` between `φ, ψ : L.Hom L'` induces a chain homotopy
`barMapV true M s` between `barMap M φ` and `barMap M ψ`. -/
theorem barMap_homotopy_of_left_odd (M : C.RightModule) {L L' : C.LeftModule}
    (φ ψ : L.Hom L') (s : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      s b (L.actL a b f x) = L'.actL a b ((C.Hom a b).sgn f) (s a x))
    (hdiff : ∀ c x, (L'.obj c).d (s c x) + s c ((L.obj c).d x) = (φ.app c).f x - (ψ.app c).f x)
    (x : (barTensor M L).V) :
    (barTensor M L').d (barMapV true M s x) + barMapV true M s ((barTensor M L).d x) =
      (barMap M φ).f x - (barMap M ψ).f x := by
  have h := barMapV_d true M s (fun c => (φ.app c).f - (ψ.app c).f)
    (fun a b f y => by simpa only [par_true] using hact a b f y)
    (fun c y => by
      simpa only [sg_true, neg_smul, one_smul, sub_neg_eq_add, LinearMap.sub_apply] using
        hdiff c y) x
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add, Bool.not_true] at h
  exact h.trans (LinearMap.congr_fun (barMapV_sub false M (fun c => (φ.app c).f)
    (fun c => (ψ.app c).f)) x)

/-- Odd left-module homotopic maps induce equal cohomology maps on `barTensor M -`. -/
theorem barMap_mapH_eq_of_left_odd_homotopy (M : C.RightModule) {L L' : C.LeftModule}
    (φ ψ : L.Hom L') (s : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      s b (L.actL a b f x) = L'.actL a b ((C.Hom a b).sgn f) (s a x))
    (hdiff : ∀ c x, (L'.obj c).d (s c x) + s c ((L.obj c).d x) = (φ.app c).f x - (ψ.app c).f x) :
    (barMap M φ).mapH = (barMap M ψ).mapH := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine GComplex.cls_eq_of_sub_eq_d _ _ _ (barMapV true M s z) ?_
  have h := barMap_homotopy_of_left_odd M φ ψ s hact hdiff z
  rw [hz, map_zero, add_zero] at h
  exact h

/-! ### 1.2 Bar-length filtration preservation, top layers, and end-difference nilpotence -/

/-- Any left-module map sends `barLength M L n` into `barLength M L' n`. -/
theorem barMap_mem_barLength (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    (barMap M φ).f x ∈ barLength M L' n :=
  barLength_le M L n ((barLength M L' n).comap (barMap M φ).f)
    (fun s hs y => by
      simpa only [Submodule.mem_comap, barMap_f, barMapV_incl] using
        barLayerIncl_mem_length M L' hs (mapLayer false M (fun c => (φ.app c).f) s y)) hx

/-- Any right-module map sends `barLength M L n` into `barLength M' L n`. -/
theorem barMapRight_mem_barLength {M M' : C.RightModule} (ψ : M.Hom M')
    (L : C.LeftModule) (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n) :
    (barMapRight ψ L).f x ∈ barLength M' L n :=
  barLength_le M L n ((barLength M' L n).comap (barMapRight ψ L).f)
    (fun s hs y => by
      simpa only [Submodule.mem_comap, barMapRight_f, barMapRV_incl] using
        barLayerIncl_mem_length M' L hs (mapRLayer ψ L s y)) hx

/-- Any two-sided bar map `barBimap ψ φ` sends `barLength M L n` into `barLength M' L' n`. -/
theorem barBimap_mem_barLength {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) :
    (barBimap ψ φ).f x ∈ barLength M' L' n :=
  barMapRight_mem_barLength ψ L' n (barMap_mem_barLength M φ n hx)

/-- Left-module endomorphisms preserve the bar-length filtration. -/
theorem barMap_preservesLength (M : C.RightModule) {L : C.LeftModule} (φ : L.Hom L) :
    PreservesLength M L (barMap M φ) :=
  fun n _ hx => barMap_mem_barLength M φ n hx

/-- Right-module endomorphisms preserve the bar-length filtration. -/
theorem barMapRight_preservesLength {M : C.RightModule} (ψ : M.Hom M) (L : C.LeftModule) :
    PreservesLength M L (barMapRight ψ L) :=
  fun n _ hx => barMapRight_mem_barLength ψ L n hx

/-- Two-sided module endomorphisms preserve the bar-length filtration. -/
theorem barBimap_preservesLength {M : C.RightModule} {L : C.LeftModule}
    (ψ : M.Hom M) (φ : L.Hom L) :
    PreservesLength M L (barBimap ψ φ) :=
  fun n _ hx => barBimap_mem_barLength ψ φ n hx

/-- Left-module maps preserve the induced cohomology filtration `barLengthH`. -/
theorem barMap_mem_barLengthH (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (n : ℕ) {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    (barMap M φ).mapH ξ ∈ barLengthH M L' n := by
  obtain ⟨⟨z, hz⟩, hlen, rfl⟩ := hξ
  exact ⟨⟨(barMap M φ).f z, (barMap M φ).map_closed hz⟩,
    barMap_mem_barLength M φ n hlen, rfl⟩

/-- Right-module maps preserve the induced cohomology filtration `barLengthH`. -/
theorem barMapRight_mem_barLengthH {M M' : C.RightModule} (ψ : M.Hom M')
    (L : C.LeftModule) (n : ℕ) {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    (barMapRight ψ L).mapH ξ ∈ barLengthH M' L n := by
  obtain ⟨⟨z, hz⟩, hlen, rfl⟩ := hξ
  exact ⟨⟨(barMapRight ψ L).f z, (barMapRight ψ L).map_closed hz⟩,
    barMapRight_mem_barLength ψ L n hlen, rfl⟩

/-- The diagonal top component of `barMap M φ` is literally `mapLayer false M φ`. -/
theorem barTopV_barMap (M : C.RightModule) {L : C.LeftModule} (φ : L.Hom L)
    (n : ℕ) (x : (barLayer M L n).V) :
    barTopV M L (barMap M φ) n x = mapLayer false M (fun c => (φ.app c).f) n x := by
  simp only [barTopV, barTopLinear, LinearMap.comp_apply, barMap_f, barMapV_incl,
    barLayerProj_incl]

/-- The diagonal top component of `barMapRight ψ L` is literally `mapRLayer ψ L`. -/
theorem barTopV_barMapRight {M : C.RightModule} (ψ : M.Hom M) (L : C.LeftModule)
    (n : ℕ) (x : (barLayer M L n).V) :
    barTopV M L (barMapRight ψ L) n x = mapRLayer ψ L n x := by
  simp only [barTopV, barTopLinear, LinearMap.comp_apply, barMapRight_f, barMapRV_incl,
    barLayerProj_incl]

/-- The diagonal top component of `barBimap ψ φ` is the composite `mapRLayer ψ L n ∘ mapLayer`. -/
theorem barTopV_barBimap {M : C.RightModule} {L : C.LeftModule}
    (ψ : M.Hom M) (φ : L.Hom L) (n : ℕ) (x : (barLayer M L n).V) :
    barTopV M L (barBimap ψ φ) n x =
      mapRLayer ψ L n (mapLayer false M (fun c => (φ.app c).f) n x) := by
  change barLayerProj M L n ((barMapRight ψ L).f ((barMap M φ).f (barLayerIncl M L n x))) = _
  rw [barMap_f, barMapV_incl, barMapRight_f, barMapRV_incl, barLayerProj_incl]

/-- If a right-module endomorphism `ψ` and a left-module endomorphism `φ` induce the same action
on every internal bar layer cohomology, then `((barMapRight ψ L).mapH - (barMap M φ).mapH)^(n+1)`
kills every class of bar length at most `n`. -/
theorem barMapRight_sub_barMap_pow_kills {M : C.RightModule} {L : C.LeftModule}
    (ψ : M.Hom M) (φ : L.Hom L)
    (htop : ∀ n,
      (barTopMap M L (barMapRight ψ L) (barMapRight_preservesLength ψ L) n).mapH =
      (barTopMap M L (barMap M φ) (barMap_preservesLength M φ) n).mapH)
    (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
    (((barMapRight ψ L).mapH - (barMap M φ).mapH) ^ (n + 1)) ξ = 0 :=
  end_difference_pow_kills M L (barMapRight ψ L) (barMap M φ)
    (barMapRight_preservesLength ψ L) (barMap_preservesLength M φ) htop n ξ hξ

/-- If the layerwise difference between `barMapRight ψ L` and `barMap M φ` is locally nilpotent
on every internal layer cohomology `(barLayer M L n).H`, then their total cohomology difference
is locally nilpotent on `(barTensor M L).H`. -/
theorem barMapRight_sub_barMap_locallyNilpotent_of_layers {M : C.RightModule} {L : C.LeftModule}
    (ψ : M.Hom M) (φ : L.Hom L)
    (htop : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      (((barTopMap M L (barMapRight ψ L) (barMapRight_preservesLength ψ L) n).mapH -
        (barTopMap M L (barMap M φ) (barMap_preservesLength M φ) n).mapH) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j,
      (((barMapRight ψ L).mapH - (barMap M φ).mapH) ^ j) ξ = 0 :=
  end_difference_locallyNilpotent_of_layers M L (barMapRight ψ L) (barMap M φ)
    (barMapRight_preservesLength ψ L) (barMap_preservesLength M φ) htop

/-! ### 1.3 Coherent bar embedding and strict-vs-coherent chain isomorphism -/

/-- Chain isomorphism identifying the coherent realization `(CoherentBar.strict M L).complex`
with the original two-sided bar complex `barTensor M L`. -/
def strictComplexChainIso (M : C.RightModule) (L : C.LeftModule) :
    ChainIso (CoherentBar.strict M L).complex (barTensor M L) where
  toHom :=
    { f := LinearMap.id
      comm := by
        change LinearMap.id ∘ₗ (CoherentBar.strict M L).differential =
          (barTensor M L).d ∘ₗ LinearMap.id
        rw [LinearMap.id_comp, LinearMap.comp_id, CoherentBar.strict_differential]
        rfl
      deg_le := fun _ _ _ hx => hx }
  invHom :=
    { f := LinearMap.id
      comm := by
        change LinearMap.id ∘ₗ (barTensor M L).d =
          (CoherentBar.strict M L).differential ∘ₗ LinearMap.id
        rw [LinearMap.id_comp, LinearMap.comp_id, CoherentBar.strict_differential]
        rfl
      deg_le := fun _ _ _ hx => hx }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Embed a right-module bar map `barMapRight ψ L` as a chain map between coherent realizations. -/
def strictRightHom {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule) :
    GComplex.Hom (CoherentBar.strict M L).complex (CoherentBar.strict M' L).complex where
  f := (barMapRight ψ L).f
  comm :=
    (congrArg (fun d => (barMapRight ψ L).f ∘ₗ d) (CoherentBar.strict_differential M L)).trans
      ((barMapRight ψ L).comm.trans
        (congrArg (fun d => d ∘ₗ (barMapRight ψ L).f)
          (CoherentBar.strict_differential M' L).symm))
  deg_le := (barMapRight ψ L).deg_le

/-- Embed a right-module bar map into `CoherentBar.Map`. -/
def strictRightMap {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule) :
    CoherentBar.Map (CoherentBar.strict M L) (CoherentBar.strict M' L) :=
  CoherentBar.Map.ofHom (strictRightHom ψ L)
    (fun n _ hx => barMapRight_mem_barLength ψ L n hx)

/-- `strictRightMap` recovers `(barMapRight ψ L).f` on chains. -/
theorem strictRightMap_f {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule) :
    (strictRightMap ψ L).chainMap.f = (barMapRight ψ L).f :=
  CoherentBar.Map.ofHom_chainMap_f (strictRightHom ψ L)
    (fun n _ hx => barMapRight_mem_barLength ψ L n hx)

/-- Embed a two-sided bar map `barBimap ψ φ` into `CoherentBar.Map`. -/
def strictBimap {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') :
    CoherentBar.Map (CoherentBar.strict M L) (CoherentBar.strict M' L') :=
  (strictRightMap ψ L').comp (CoherentBar.strictMap M L φ)

/-- `strictBimap` realizes `(barBimap ψ φ).f` on chains. -/
theorem strictBimap_f {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') :
    (strictBimap ψ φ).chainMap.f = (barBimap ψ φ).f := by
  refine (CoherentBar.Map.ofHom_chainMap_f
    ((strictRightMap ψ L').chainMap.comp (CoherentBar.strictMap M L φ).chainMap)
    (fun n _ hx => (strictRightMap ψ L').preserves_length n
      ((CoherentBar.strictMap M L φ).preserves_length n hx))).trans ?_
  change (strictRightMap ψ L').chainMap.f ∘ₗ (CoherentBar.strictMap M L φ).chainMap.f = _
  rw [strictRightMap_f, CoherentBar.strictMap_f]
  rfl

/-- Interchange law inside `CoherentBar.Map`: `strictRightMap ψ L' ∘ strictMap M L φ` agrees
on cohomology with `strictMap M' L φ ∘ strictRightMap ψ L`. -/
theorem strictBimap_swap_mapH {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (ξ : (CoherentBar.strict M L).complex.H) :
    (strictBimap ψ φ).chainMap.mapH ξ =
      ((CoherentBar.strictMap M' L φ).comp (strictRightMap ψ L)).chainMap.mapH ξ := by
  refine GComplex.Hom.mapH_congr (fun x => ?_) ξ
  rw [strictBimap_f]
  have hswap : ((CoherentBar.strictMap M' L φ).comp (strictRightMap ψ L)).chainMap.f =
      (barMap M' φ).f ∘ₗ (barMapRight ψ L).f := by
    refine (CoherentBar.Map.ofHom_chainMap_f
      ((CoherentBar.strictMap M' L φ).chainMap.comp (strictRightMap ψ L).chainMap)
      (fun n _ hx => (CoherentBar.strictMap M' L φ).preserves_length n
        ((strictRightMap ψ L).preserves_length n hx))).trans ?_
    change (CoherentBar.strictMap M' L φ).chainMap.f ∘ₗ (strictRightMap ψ L).chainMap.f = _
    rw [CoherentBar.strictMap_f, strictRightMap_f]
    rfl
  rw [hswap]
  exact barBimap_eq_swap ψ φ x

/-- `CoherentBar.strictMap` is functorial on cohomology. -/
theorem strictMap_comp_mapH (M : C.RightModule) {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') (ξ : (CoherentBar.strict M L).complex.H) :
    (CoherentBar.strictMap M L (leftModuleComp ψ φ)).chainMap.mapH ξ =
      ((CoherentBar.strictMap M L' ψ).comp (CoherentBar.strictMap M L φ)).chainMap.mapH ξ := by
  rw [CoherentBar.Map.comp_mapH]
  refine (GComplex.Hom.mapH_congr
    (ψ := (CoherentBar.strictMap M L' ψ).chainMap.comp (CoherentBar.strictMap M L φ).chainMap)
    (fun x => ?_) ξ).trans (GComplex.Hom.mapH_comp _ _ ξ)
  change (CoherentBar.strictMap M L (leftModuleComp ψ φ)).chainMap.f x =
    (CoherentBar.strictMap M L' ψ).chainMap.f ((CoherentBar.strictMap M L φ).chainMap.f x)
  rw [CoherentBar.strictMap_f, CoherentBar.strictMap_f, CoherentBar.strictMap_f]
  exact barMap_comp M ψ φ x

/-! ### 1.4 Embedding strict left-module maps into `BarHigher.Operations` -/

/-- View a strict left-module map `φ : L → L'` as a higher endpoint operation concentrated in
arity zero. -/
def higherOfLeftHom {L L' : C.LeftModule} (φ : L.Hom L') : BarHigher.Operations L L'
  | 0, c => (φ.app c).f
  | _ + 1, _ => 0

/-- Arity-zero higher operations have zero off-diagonal entries below the diagonal. -/
theorem higherOfLeftHom_entry_below {L L' : C.LeftModule} (φ : L.Hom L') :
    ∀ n m, m < n → ∀ c, BarHigher.entry (higherOfLeftHom φ) n m c = 0
  | 0, m, h, _ => (Nat.not_lt_zero m h).elim
  | _ + 1, 0, _, _ => rfl
  | n + 1, m + 1, h, c => LinearMap.ext fun x =>
      (mapStep_congr false
        (fun c' t => LinearMap.congr_fun
          (higherOfLeftHom_entry_below φ n m (Nat.lt_of_succ_lt_succ h) c') t)
        c x).trans (mapStep_zero false c x)

/-- Arity-zero higher operations vanish on all off-diagonal pairs `n ≠ m`. -/
theorem higherOfLeftHom_entry_ne {L L' : C.LeftModule} (φ : L.Hom L')
    {n m : ℕ} (h : n ≠ m) (c : C.Obj) :
    BarHigher.entry (higherOfLeftHom φ) n m c = 0 :=
  (lt_or_gt_of_ne h).elim
    (fun hlt => BarHigher.entry_above (higherOfLeftHom φ) n m hlt c)
    (fun hgt => higherOfLeftHom_entry_below φ n m hgt c)

/-- On the diagonal, `BarHigher.entry (higherOfLeftHom φ) n n c` agrees identically with
`mapT false φ n c` from `BarMap`. -/
theorem higherOfLeftHom_entry_diag {L L' : C.LeftModule} (φ : L.Hom L') :
    ∀ n c, BarHigher.entry (higherOfLeftHom φ) n n c = mapT false (fun c => (φ.app c).f) n c
  | 0, _ => rfl
  | n + 1, c => LinearMap.ext fun x =>
      mapStep_congr false
        (fun c' t => LinearMap.congr_fun (higherOfLeftHom_entry_diag φ n c') t) c x

/-- Every strict left-module map is normalized as a higher endpoint operation. -/
theorem higherOfLeftHom_normalized {L L' : C.LeftModule} (φ : L.Hom L') :
    BarHigher.Normalized (higherOfLeftHom φ) :=
  fun _ _ _ hx => by cases hx <;> rfl

/-- Every strict left-module map has total bidegree `(0, 0)` as a higher endpoint operation. -/
theorem higherOfLeftHom_degreeZero {L L' : C.LeftModule} (φ : L.Hom L') :
    BarHigher.DegreeZero (higherOfLeftHom φ)
  | 0, c, h, q, _, hx => (φ.app c).deg_le h q hx
  | _ + 1, _, _, _, _, _ => zero_mem _

/-- `higherOfLeftHom` sends `leftModuleId` to `BarHigher.unit`. -/
theorem higherOfLeftHom_id (L : C.LeftModule) :
    higherOfLeftHom (leftModuleId L) = BarHigher.unit L := by
  funext n c
  cases n <;> rfl

/-- `higherOfLeftHom` sends module-map composition to `BarHigher.subst`. -/
theorem higherOfLeftHom_comp {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') :
    BarHigher.subst (higherOfLeftHom ψ) (higherOfLeftHom φ) =
      higherOfLeftHom (leftModuleComp ψ φ) := by
  funext n c
  cases n with
  | zero =>
    simp only [BarHigher.subst, Nat.zero_add, Finset.sum_range_one, BarHigher.entry_zero]
    rfl
  | succ n =>
    simp only [BarHigher.subst, higherOfLeftHom]
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m with
    | zero =>
      change (ψ.app c).f ∘ₗ higherOfLeftHom φ (n + 1) c = 0
      simp only [higherOfLeftHom, LinearMap.comp_zero]
    | succ m =>
      simp only [LinearMap.zero_comp]

/-- Composition of strict left-module maps descends to composition on reduced bar chains
modulo `BarHigher.degenerates`. -/
theorem higherOfLeftHom_normalizedRealize_comp {L L' L'' : C.LeftModule}
    (ψ : L'.Hom L'') (φ : L.Hom L') (c : C.Obj) :
    BarHigher.normalizedRealize (higherOfLeftHom (leftModuleComp ψ φ))
      (higherOfLeftHom_normalized (leftModuleComp ψ φ)) c =
    BarHigher.normalizedRealize (higherOfLeftHom ψ) (higherOfLeftHom_normalized ψ) c ∘ₗ
      BarHigher.normalizedRealize (higherOfLeftHom φ) (higherOfLeftHom_normalized φ) c := by
  have hsub := BarHigher.normalizedRealize_subst (higherOfLeftHom ψ) (higherOfLeftHom φ)
    (higherOfLeftHom_normalized ψ) (higherOfLeftHom_normalized φ) c
  simpa only [higherOfLeftHom_comp] using hsub

/-! ### 1.5 Bundled Section 1 Package -/

/-- Bundled Section 1 interface unifying `BarMap`, `BarMapRight`, `BarLength`, `BarMapCoherent`,
and `BarHigher` for a pair of module maps `ψ : M → M'` and `φ : L → L'`. -/
structure TwoSidedBarCoherentPackage {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') where
  /-- The two-sided bifunctorial bar chain map. -/
  bimap : GComplex.Hom (barTensor M L) (barTensor M' L')
  /-- Interchange equality with applying `ψ` before `φ`. -/
  swap : ∀ x, bimap.f x = ((barMap M' φ).comp (barMapRight ψ L)).f x
  /-- Action on length-zero pairings. -/
  pair : ∀ c m x, bimap.f ((barPair M L c).f (m ⊗ₜ[k] x)) =
    (barPair M' L' c).f ((ψ.app c).f m ⊗ₜ[k] (φ.app c).f x)
  /-- Preservation of the finite bar-length filtration. -/
  preservesLength : ∀ n x, x ∈ barLength M L n → bimap.f x ∈ barLength M' L' n
  /-- Coherent realization of the two-sided map. -/
  coherent : CoherentBar.Map (CoherentBar.strict M L) (CoherentBar.strict M' L')
  /-- Exact chain-level agreement between `coherent` and `bimap`. -/
  coherent_f : coherent.chainMap.f = bimap.f
  /-- Source coherent-to-strict chain isomorphism. -/
  sourceIso : ChainIso (CoherentBar.strict M L).complex (barTensor M L)
  /-- Target coherent-to-strict chain isomorphism. -/
  targetIso : ChainIso (CoherentBar.strict M' L').complex (barTensor M' L')
  /-- Arity-zero higher endpoint operation associated to `φ`. -/
  higherLeft : BarHigher.Operations L L'
  /-- Normalization of `higherLeft`. -/
  higherLeft_normalized : BarHigher.Normalized higherLeft
  /-- Degree-zero property of `higherLeft`. -/
  higherLeft_degreeZero : BarHigher.DegreeZero higherLeft
  /-- Diagonal agreement with `BarMap.mapT`. -/
  higherLeft_diag : ∀ n c, BarHigher.entry higherLeft n n c = mapT false (fun c => (φ.app c).f) n c

/-- Canonical constructor for `TwoSidedBarCoherentPackage`. -/
def mkTwoSidedBarCoherentPackage {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') : TwoSidedBarCoherentPackage ψ φ where
  bimap := barBimap ψ φ
  swap := barBimap_eq_swap ψ φ
  pair := barBimap_pair ψ φ
  preservesLength := fun n _ hx => barBimap_mem_barLength ψ φ n hx
  coherent := strictBimap ψ φ
  coherent_f := strictBimap_f ψ φ
  sourceIso := strictComplexChainIso M L
  targetIso := strictComplexChainIso M' L'
  higherLeft := higherOfLeftHom φ
  higherLeft_normalized := higherOfLeftHom_normalized φ
  higherLeft_degreeZero := higherOfLeftHom_degreeZero φ
  higherLeft_diag := higherOfLeftHom_entry_diag φ

end TwoSidedBarCoherent

/-! ## Section 2: Bar Support, Bar Cones & Acyclicity Transfer Package -/

section BarConeAcyclicSupport

variable {k : Type} [CommRing k] {C : DGCat k}

/-! ### 2.1 Stage-length dictionary and support vanishing criteria -/

/-- `barStageV M L n` (from `BarAcyclic`) coincides with `barLengthBelow M L n`
(from `BarLength`). -/
theorem barStageV_eq_barLengthBelow (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    barStageV M L n = barLengthBelow M L n := rfl

/-- `barStageV M L (n + 1)` coincides with `barLength M L n`. -/
theorem barStageV_succ_eq_barLength (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    barStageV M L (n + 1) = barLength M L n :=
  barLengthBelow_succ M L n

/-- Under layerwise internal contractions, every cycle in `barLength M L n` bounds. -/
theorem barLength_cycle_bounds_of_layer_contractions (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V)
    (hG : ∀ s x, (barLayer M L s).d (G s x) + G s ((barLayer M L s).d x) = x)
    (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n)
    (hc : (barTensor M L).d x = 0) :
    ∃ y, (barTensor M L).d y = x :=
  barStageV_cycle_bounds M L G hG (n + 1) x (by rwa [barStageV_succ_eq_barLength]) hc

/-- An acyclic complex has empty support over any commutative ring acting on its cohomology. -/
theorem notMem_support_of_acyclic {A : GComplex k} (hA : A.Acyclic)
    {S : Type*} [CommRing S] [Module S A.H] (p : PrimeSpectrum S) :
    p ∉ Module.support S A.H := by
  rw [Module.notMem_support_iff']
  intro ξ
  refine ⟨1, p.isPrime.one_notMem, ?_⟩
  rw [hA ξ, smul_zero]

/-- If the left module admits objectwise linear contractions, `barTensor M L` has empty support
over any commutative ring acting on its cohomology. -/
theorem bar_notMem_support_of_left_contractions (M : C.RightModule) (L : C.LeftModule)
    (g : ∀ c, (L.obj c).V →ₗ[k] (L.obj c).V)
    (hg : ∀ c x, (L.obj c).d (g c x) + g c ((L.obj c).d x) = x)
    {S : Type*} [CommRing S] [Module S (barTensor M L).H] (p : PrimeSpectrum S) :
    p ∉ Module.support S (barTensor M L).H :=
  notMem_support_of_acyclic (barTensor_acyclic_of_contractions M L g hg) p

/-- If the right module admits objectwise odd linear contractions, `barTensor M L` has empty
support over any commutative ring acting on its cohomology. -/
theorem bar_notMem_support_of_right_contractions (M : C.RightModule) (L : C.LeftModule)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M.obj c).V)
    (hf : ∀ c x, (M.obj c).d (f c x) + f c ((M.obj c).d x) = x)
    (hodd : ∀ c x, f c ((M.obj c).sgn x) = -(M.obj c).sgn (f c x))
    {S : Type*} [CommRing S] [Module S (barTensor M L).H] (p : PrimeSpectrum S) :
    p ∉ Module.support S (barTensor M L).H :=
  notMem_support_of_acyclic (barTensor_acyclic_of_right_contractions M L f hf hodd) p

/-- First-page specialization of `bar_notMem_support_of_second_page`: if every `barLengthH` class
admits a denominator `s ∉ p` making its top internal-layer class vanish, then `p` is not in the
support of `(barTensor M L).H`. -/
theorem bar_notMem_support_of_first_page (M : C.RightModule) (L : C.LeftModule)
    {S : Type*} [CommRing S] [Module S (barTensor M L).H] (p : PrimeSpectrum S)
    (hpage : ∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n →
      ∃ s ∉ p.asIdeal, ∃ (x : (barTensor M L).V) (hz : (barTensor M L).d x = 0)
        (hx : x ∈ barLength M L n),
        (barTensor M L).cls x hz = s • ξ ∧
        (barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz) = 0) :
    p ∉ Module.support S (barTensor M L).H := by
  refine bar_notMem_support_of_second_page M L p fun n ξ hξ => ?_
  obtain ⟨s, hs, x, hz, hx, hcls, htop⟩ := hpage n ξ hξ
  obtain ⟨u, hu⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp htop
  exact ⟨s, hs, x, hz, hcls, hx, 0, u, map_zero _, by rw [map_zero, zero_add, hu]⟩

/-- If an element `s ∉ p` acts on `(barTensor M L).H` as a length-preserving chain endomorphism
whose top-layer cohomology action is locally nilpotent on every internal bar layer, then `p`
does not lie in `Module.support S (barTensor M L).H`. -/
theorem bar_notMem_support_of_locallyNilpotent_outside_prime (M : C.RightModule)
    (L : C.LeftModule) {S : Type*} [CommRing S] [Module S (barTensor M L).H]
    (p : PrimeSpectrum S) (s : S) (hs : s ∉ p.asIdeal)
    (f : GComplex.Hom (barTensor M L) (barTensor M L)) (hf : PreservesLength M L f)
    (hact : ∀ ξ : (barTensor M L).H, f.mapH ξ = s • ξ)
    (hlayers : ∀ n (η : (barLayer M L n).H), ∃ j,
      ((barTopMap M L f hf n).mapH ^ j) η = 0) :
    p ∉ Module.support S (barTensor M L).H := by
  have hspow : ∀ m : ℕ, s ^ m ∉ p.asIdeal := by
    intro m
    induction m with
    | zero => simpa only [pow_zero] using p.isPrime.one_notMem
    | succ m ih =>
      rw [pow_succ']
      exact fun h => (p.isPrime.mem_or_mem h).elim hs ih
  have hpow : ∀ m (η : (barTensor M L).H), (f.mapH ^ m) η = s ^ m • η := by
    intro m
    induction m with
    | zero => intro η; simp only [pow_zero, one_apply_eq_self, one_smul]
    | succ m ih =>
      intro η
      rw [pow_succ', mul_apply_eq_comp, ih, hact, pow_succ', mul_smul]
  rw [Module.notMem_support_iff']
  intro ξ
  obtain ⟨j, hj⟩ := barEnd_locallyNilpotent_of_layers M L f hf hlayers ξ
  exact ⟨s ^ j, hspow j, (hpow j ξ).symm.trans hj⟩

/-- A `k`-linear quasi-isomorphism preserves and reflects membership in `Module.support k`. -/
theorem support_eq_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    Module.support k A.H = Module.support k B.H := by
  ext p
  simp only [Module.mem_support_iff']
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨φ.mapH ξ, fun s hs h0 => hξ s hs (hφ.1 ?_)⟩
    rw [map_smul, h0, map_zero]
  · rintro ⟨η, hη⟩
    obtain ⟨ξ, rfl⟩ := hφ.2 η
    refine ⟨ξ, fun s hs h0 => hη s hs ?_⟩
    rw [← map_smul, h0, map_zero]

/-! ### 2.2 Bar-cone exactness, bigraded cone equivalences, and full acyclicity characterization -/

/-- The canonical chain map `I : barTensor M L' → barTensor M (LeftModule.cone φ)`. -/
def barConeIHom (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    GComplex.Hom (barTensor M L') (barTensor M (LeftModule.cone φ)) where
  f := barConeI M φ
  comm := LinearMap.ext fun x => (barConeI_d M φ x).symm
  deg_le _ _ _ hx := barConeI_mem M φ hx

/-- `barConeP` has homological degree `+1` and preserves `q`-degree. -/
theorem barConeP_mem (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    {h q : ℤ} {u : (barTensor M (LeftModule.cone φ)).V}
    (hu : u ∈ (barTensor M (LeftModule.cone φ)).deg h q) :
    barConeP M φ u ∈ (barTensor M L).deg (h + 1) q :=
  barMapV_deg true 1 M (coneP φ)
    (fun c _ _ _ hp => ((GComplex.mem_cone_deg (φ.app c)).1 hp).1) h q u hu

/-- `barConeQ` preserves bidegree `(h, q)`. -/
theorem barConeQ_mem (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    {h q : ℤ} {u : (barTensor M (LeftModule.cone φ)).V}
    (hu : u ∈ (barTensor M (LeftModule.cone φ)).deg h q) :
    barConeQ M φ u ∈ (barTensor M L').deg h q := by
  have := barMapV_deg false 0 M (coneQ φ)
    (fun c _ _ _ hp => by
      rw [add_zero]
      exact ((GComplex.mem_cone_deg (φ.app c)).1 hp).2) h q u hu
  rwa [add_zero] at this

/-- `barMapRight ψ` commutes with all four bar-cone structure maps `I`, `J`, `P`, `Q`. -/
theorem barCone_barMapRight_comm {M M' : C.RightModule} (ψ : M.Hom M')
    {L L' : C.LeftModule} (φ : L.Hom L') :
    (∀ w, (barMapRight ψ (LeftModule.cone φ)).f (barConeI M φ w) =
      barConeI M' φ ((barMapRight ψ L').f w)) ∧
    (∀ z, (barMapRight ψ (LeftModule.cone φ)).f (barConeJ M φ z) =
      barConeJ M' φ ((barMapRight ψ L).f z)) ∧
    (∀ u, (barMapRight ψ L).f (barConeP M φ u) =
      barConeP M' φ ((barMapRight ψ (LeftModule.cone φ)).f u)) ∧
    (∀ u, (barMapRight ψ L').f (barConeQ M φ u) =
      barConeQ M' φ ((barMapRight ψ (LeftModule.cone φ)).f u)) :=
  ⟨fun w => barMapRight_barMapV ψ false (coneI φ) w,
   fun z => barMapRight_barMapV ψ true (coneJ φ) z,
   fun u => barMapRight_barMapV ψ true (coneP φ) u,
   fun u => barMapRight_barMapV ψ false (coneQ φ) u⟩

/-- Cohomology-level bidegree injectivity from `barCone_exact`: if
`H^{h-1, q}(M ⊗^L cone φ) = ⊥`, then `(barMap M φ).mapH` is injective on `H^{h, q}(M ⊗^L L)`. -/
theorem barCone_mapH_injective_on_Hdeg (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') {h q : ℤ}
    (hcone : (barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥)
    {ξ : (barTensor M L).H} (hξ : ξ ∈ (barTensor M L).Hdeg h q)
    (h0 : (barMap M φ).mapH ξ = 0) : ξ = 0 := by
  obtain ⟨z, hz, hdeg, rfl⟩ := (barTensor M L).exists_cls_of_mem_Hdeg hξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at h0
  obtain ⟨w, hw⟩ := h0
  exact (GComplex.cls_eq_zero_iff_exists _ z hz).mpr
    (barCone_exact M φ hcone z hz hdeg w hw)

/-- Cohomology-level bidegree surjectivity: if `H^{h, q}(M ⊗^L cone φ) = ⊥`, then every class
in `H^{h, q}(M ⊗^L L')` lies in the image of `(barMap M φ).mapH` restricted to `H^{h, q}`. -/
theorem barCone_mapH_surjective_on_Hdeg (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') {h q : ℤ}
    (hcone : (barTensor M (LeftModule.cone φ)).Hdeg h q = ⊥)
    {η : (barTensor M L').H} (hη : η ∈ (barTensor M L').Hdeg h q) :
    ∃ ξ ∈ (barTensor M L).Hdeg h q, (barMap M φ).mapH ξ = η := by
  obtain ⟨w, hw, hwdeg, rfl⟩ := (barTensor M L').exists_cls_of_mem_Hdeg hη
  have hIw_closed : (barTensor M (LeftModule.cone φ)).d (barConeI M φ w) = 0 := by
    rw [barConeI_d, hw, map_zero]
  have hIw_mem : (barTensor M (LeftModule.cone φ)).cls (barConeI M φ w) hIw_closed ∈
      (barTensor M (LeftModule.cone φ)).Hdeg h q :=
    GComplex.cls_mem_Hdeg _ hIw_closed (barConeI_mem M φ hwdeg)
  rw [hcone, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hIw_mem
  obtain ⟨u₀, hu₀⟩ := hIw_mem
  obtain ⟨u, hudeg, hu⟩ := (barTensor M (LeftModule.cone φ)).exists_primitive_of_mem_deg
    (barConeI_mem M φ hwdeg) u₀ hu₀
  have hp : (barTensor M L).d (barConeP M φ u) = 0 := by
    simpa only [hu, barConeP_I, add_zero] using barConeP_d M φ u
  have hpdeg : barConeP M φ u ∈ (barTensor M L).deg h q := by
    have := barConeP_mem M φ hudeg
    rwa [sub_add_cancel] at this
  have hJ : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ (barConeP M φ u)) =
      barConeI M φ ((barMap M φ).f (barConeP M φ u)) := by
    simpa only [hp, map_zero, add_zero] using barConeJ_d M φ (barConeP M φ u)
  have he := congrArg (barTensor M (LeftModule.cone φ)).d (barCone_decomp M φ u)
  rw [map_add, hJ, barConeI_d, ← map_add, hu] at he
  have hw' : (barMap M φ).f (barConeP M φ u) +
      (barTensor M L').d (barConeQ M φ u) = w :=
    Function.LeftInverse.injective (barConeQ_I M φ) he
  refine ⟨(barTensor M L).cls (barConeP M φ u) hp, GComplex.cls_mem_Hdeg _ hp hpdeg, ?_⟩
  exact ((barMap M φ).mapH_cls _ hp).trans
    (GComplex.cls_eq_of_sub_eq_d _ hw ((barMap M φ).map_closed hp)
      (barConeQ M φ u) (eq_sub_of_add_eq' hw')).symm

/-- When both `H^{h-1, q}` and `H^{h, q}` of the tested cone vanish, `(barMap M φ).mapH`
induces a `k`-linear equivalence `(barTensor M L).Hdeg h q ≃ₗ[k] (barTensor M L').Hdeg h q`. -/
def barConeHdegEquiv (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    {h q : ℤ} (hcone_prev : (barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥)
    (hcone_curr : (barTensor M (LeftModule.cone φ)).Hdeg h q = ⊥) :
    (barTensor M L).Hdeg h q ≃ₗ[k] (barTensor M L').Hdeg h q :=
  LinearEquiv.ofBijective
    ((barMap M φ).mapH.restrict fun _ hξ => (barMap M φ).mapH_mem_Hdeg hξ)
    ⟨fun ⟨ξ₁, hξ₁⟩ ⟨ξ₂, hξ₂⟩ he => by
       refine Subtype.ext (sub_eq_zero.mp ?_)
       apply barCone_mapH_injective_on_Hdeg M φ hcone_prev (sub_mem hξ₁ hξ₂)
       rw [map_sub, sub_eq_zero]
       exact congrArg Subtype.val he,
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ, heq⟩ := barCone_mapH_surjective_on_Hdeg M φ hcone_curr hη
       exact ⟨⟨ξ, hξ⟩, Subtype.ext heq⟩⟩

/-- **Complete bar-cone acyclicity characterization (over any commutative ring `k`).**
The tested cone `M ⊗^L cone φ` is acyclic if and only if `barMap M φ` is a quasi-isomorphism. -/
theorem barCone_acyclic_iff_barMap_quasiIso (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') :
    (barTensor M (LeftModule.cone φ)).Acyclic ↔ (barMap M φ).QuasiIso := by
  refine ⟨barMap_quasiIso_of_cone M φ, fun hqi => ?_⟩
  refine GComplex.acyclic_of_cycles_bound fun u hu => ?_
  have hPclosed : (barTensor M L).d (barConeP M φ u) = 0 := by
    have h := barConeP_d M φ u
    rwa [hu, map_zero, add_zero] at h
  have hJ : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ (barConeP M φ u)) =
      barConeI M φ ((barMap M φ).f (barConeP M φ u)) := by
    have h := barConeJ_d M φ (barConeP M φ u)
    rwa [hPclosed, map_zero, add_zero] at h
  have hsum : barConeI M φ ((barMap M φ).f (barConeP M φ u) +
      (barTensor M L').d (barConeQ M φ u)) = 0 := by
    rw [map_add, ← hJ, ← barConeI_d, ← map_add, barCone_decomp, hu]
  have hφP_eq : (barMap M φ).f (barConeP M φ u) +
      (barTensor M L').d (barConeQ M φ u) = 0 := by
    have hq := congrArg (barConeQ M φ) hsum
    rwa [barConeQ_I, map_zero] at hq
  have hmap_zero : (barMap M φ).mapH ((barTensor M L).cls (barConeP M φ u) hPclosed) = 0 := by
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
    refine ⟨-barConeQ M φ u, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hφP_eq).symm
  have hP_zero : (barTensor M L).cls (barConeP M φ u) hPclosed = 0 :=
    hqi.1 (hmap_zero.trans (map_zero _).symm)
  obtain ⟨a, ha⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp hP_zero
  have hQ_closed : (barTensor M L').d (barConeQ M φ u + (barMap M φ).f a) = 0 := by
    rw [map_add, ← (barMap M φ).comm_apply, ha, add_comm]
    exact hφP_eq
  obtain ⟨ξ, hξ⟩ := hqi.2 ((barTensor M L').cls (barConeQ M φ u + (barMap M φ).f a) hQ_closed)
  obtain ⟨b, hb, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls] at hξ
  have hdiff_zero : (barTensor M L').cls ((barMap M φ).f b -
      (barConeQ M φ u + (barMap M φ).f a))
      (by rw [map_sub, (barMap M φ).map_closed hb, hQ_closed, sub_self]) = 0 := by
    rw [cls_sub_eq (barTensor M L') ((barMap M φ).map_closed hb) hQ_closed, hξ, sub_self]
  obtain ⟨c, hc⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp hdiff_zero
  refine ⟨barConeJ M φ (b - a) - barConeI M φ c, ?_⟩
  have hd_ba : (barTensor M L).d (b - a) = -barConeP M φ u := by
    rw [map_sub, hb, ha, zero_sub]
  have hJba := barConeJ_d M φ (b - a)
  rw [hd_ba, map_neg] at hJba
  have hJba' : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ (b - a)) =
      barConeI M φ ((barMap M φ).f (b - a)) + barConeJ M φ (barConeP M φ u) := by
    rw [← hJba]
    abel
  rw [map_sub, hJba', barConeI_d, hc, map_sub, map_sub, map_sub, map_add]
  have hcancel :
      barConeI M φ ((barMap M φ).f b) - barConeI M φ ((barMap M φ).f a) +
        barConeJ M φ (barConeP M φ u) -
        (barConeI M φ ((barMap M φ).f b) -
          (barConeI M φ (barConeQ M φ u) + barConeI M φ ((barMap M φ).f a))) =
      barConeJ M φ (barConeP M φ u) + barConeI M φ (barConeQ M φ u) := by
    abel
  rw [hcancel]
  exact barCone_decomp M φ u

/-- Two-out-of-three acyclicity for the bar cone over any commutative ring `k`:
if two of `barTensor M L`, `barTensor M L'`, and `barTensor M (LeftModule.cone φ)` are acyclic,
so is the third. -/
theorem barTensor_acyclic_two_of_three_cone (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') :
    ((barTensor M L).Acyclic → (barTensor M L').Acyclic →
      (barTensor M (LeftModule.cone φ)).Acyclic) ∧
    ((barTensor M L).Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
      (barTensor M L').Acyclic) ∧
    ((barTensor M L').Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
      (barTensor M L).Acyclic) := by
  refine ⟨fun hL hL' => (barCone_acyclic_iff_barMap_quasiIso M φ).mpr
      ⟨fun ξ₁ ξ₂ _ => (hL ξ₁).trans (hL ξ₂).symm,
       fun η => ⟨0, (map_zero _).trans (hL' η).symm⟩⟩,
    fun hL hcone => (acyclic_iff_of_quasiIso (barMap_quasiIso_of_cone M φ hcone)).mp hL,
    fun hL' hcone => (acyclic_iff_of_quasiIso (barMap_quasiIso_of_cone M φ hcone)).mpr hL'⟩

/-- If `barTensor M (LeftModule.cone φ)` is acyclic, then `barTensor M L` and `barTensor M L'`
have the exact same `k`-module support. -/
theorem bar_support_eq_of_acyclic_cone (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (hcone : (barTensor M (LeftModule.cone φ)).Acyclic) :
    Module.support k (barTensor M L).H = Module.support k (barTensor M L').H :=
  support_eq_of_quasiIso (barMap M φ) (barMap_quasiIso_of_cone M φ hcone)

/-- Over a field `K`, two-sided quasi-isomorphism invariance of `barBimap`: if `ψ : M → M'` and
`φ : L → L'` are objectwise quasi-isomorphisms, then `barBimap ψ φ` is a quasi-isomorphism. -/
theorem barBimap_quasiIso {K : Type} [Field K] {D : DGCat K}
    {M M' : D.RightModule} {L L' : D.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L')
    (hψ : ∀ c, (ψ.app c).QuasiIso) (hφ : ∀ c, (φ.app c).QuasiIso) :
    (barBimap ψ φ).QuasiIso :=
  quasiIso_comp (barMap_quasiIso M φ hφ) (barMapRight_quasiIso ψ L' hψ)

/-- Over a field `K`, if `φ : L → L'` is an objectwise quasi-isomorphism, then
`barTensor M (LeftModule.cone φ)` is acyclic and `barMap M φ` preserves `Module.support K`,
acyclicity, and `CohGE n`. -/
theorem barMap_quasiIso_transfer_field {K : Type} [Field K] {D : DGCat K}
    (M : D.RightModule) {L L' : D.LeftModule} (φ : L.Hom L')
    (hφ : ∀ c, (φ.app c).QuasiIso) (n : ℤ) :
    (barMap M φ).QuasiIso ∧
    (barTensor M (LeftModule.cone φ)).Acyclic ∧
    ((barTensor M L).Acyclic ↔ (barTensor M L').Acyclic) ∧
    ((barTensor M L).CohGE n ↔ (barTensor M L').CohGE n) ∧
    Module.support K (barTensor M L).H = Module.support K (barTensor M L').H := by
  have hqi := barMap_quasiIso M φ hφ
  have hcone := (barCone_acyclic_iff_barMap_quasiIso M φ).mpr hqi
  exact ⟨hqi, hcone, acyclic_iff_of_quasiIso hqi, cohGE_iff_of_quasiIso hqi n,
    support_eq_of_quasiIso (barMap M φ) hqi⟩

/-! ### 2.3 Bundled Section 2 Package -/

/-- Bundled Section 2 package unifying `BarSupport`, `BarCone`, and `BarAcyclic` for a left-module
morphism `φ : L → L'` tested against `M`. -/
structure BarConeAcyclicSupportPackage (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') where
  /-- Exact equivalence between cone acyclicity and `barMap M φ` being a quasi-isomorphism. -/
  cone_acyclic_iff : (barTensor M (LeftModule.cone φ)).Acyclic ↔ (barMap M φ).QuasiIso
  /-- Two-out-of-three acyclicity for the cone triangle. -/
  two_of_three :
    ((barTensor M L).Acyclic → (barTensor M L').Acyclic →
      (barTensor M (LeftModule.cone φ)).Acyclic) ∧
    ((barTensor M L).Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
      (barTensor M L').Acyclic) ∧
    ((barTensor M L').Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
      (barTensor M L).Acyclic)
  /-- Stage-to-length filtration dictionary. -/
  stage_succ_eq_length : ∀ n, barStageV M L (n + 1) = barLength M L n
  /-- Bigraded isomorphism whenever two adjacent cone cohomology bidegrees vanish. -/
  hdegEquiv : ∀ h q,
    (barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥ →
    (barTensor M (LeftModule.cone φ)).Hdeg h q = ⊥ →
    (barTensor M L).Hdeg h q ≃ₗ[k] (barTensor M L').Hdeg h q
  /-- Support preservation whenever the tested cone is acyclic. -/
  support_eq_of_cone : (barTensor M (LeftModule.cone φ)).Acyclic →
    Module.support k (barTensor M L).H = Module.support k (barTensor M L').H

/-- Canonical constructor for `BarConeAcyclicSupportPackage`. -/
def mkBarConeAcyclicSupportPackage (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') : BarConeAcyclicSupportPackage M φ where
  cone_acyclic_iff := barCone_acyclic_iff_barMap_quasiIso M φ
  two_of_three := barTensor_acyclic_two_of_three_cone M φ
  stage_succ_eq_length := barStageV_succ_eq_barLength M L
  hdegEquiv := fun _ _ h1 h2 => barConeHdegEquiv M φ h1 h2
  support_eq_of_cone := bar_support_eq_of_acyclic_cone M φ

end BarConeAcyclicSupport

/-! ## Section 3: Pointed-Module Homotopy, Orthogonal Splitting & DG Yoneda Package -/

section PointedYonedaOrthogonal

variable {k : Type} [CommRing k] {C : DGCat k}

/-! ### 3.1 DG Yoneda equivalences and naturality in the right module -/

/-- Total cohomology dg Yoneda equivalence `H(M a) ≃ₗ[k] H(M ⊗^L_C Hom(a, -))` over any
commutative ring `k`. -/
def yonedaEquiv (M : C.RightModule) (a : C.Obj) :
    (M.obj a).H ≃ₗ[k] (barTensor M (C.yoneda a)).H :=
  LinearEquiv.ofLinearMap (yonedaUnit M a).mapH (yonedaAug M a).mapH
    (LinearMap.ext (yonedaUnit_mapH_aug M a))
    (LinearMap.ext (yonedaAug_mapH_unit M a))

/-- Bigraded dg Yoneda equivalence `H^{h, q}(M a) ≃ₗ[k] H^{h, q}(M ⊗^L_C Hom(a, -))`. -/
def yonedaHdegEquiv (M : C.RightModule) (a : C.Obj) (h q : ℤ) :
    (M.obj a).Hdeg h q ≃ₗ[k] (barTensor M (C.yoneda a)).Hdeg h q :=
  hdegEquivOfQuasiIso (yonedaUnit_quasiIso M a) h q

/-- `barTensor M (C.yoneda a)` is acyclic iff `M.obj a` is acyclic (over any commutative ring). -/
theorem yoneda_acyclic_iff (M : C.RightModule) (a : C.Obj) :
    (barTensor M (C.yoneda a)).Acyclic ↔ (M.obj a).Acyclic :=
  (acyclic_iff_of_quasiIso (yonedaUnit_quasiIso M a)).symm

/-- `barTensor M (C.yoneda a)` satisfies `CohGE n` iff `M.obj a` satisfies `CohGE n`. -/
theorem yoneda_cohGE_iff (M : C.RightModule) (a : C.Obj) (n : ℤ) :
    (barTensor M (C.yoneda a)).CohGE n ↔ (M.obj a).CohGE n :=
  (cohGE_iff_of_quasiIso (yonedaUnit_quasiIso M a) n).symm

/-- Chain-level naturality of `yonedaUnit` with respect to right-module maps `ψ : M → M'`. -/
theorem barMapRight_yonedaUnit {M M' : C.RightModule} (ψ : M.Hom M') (a : C.Obj)
    (m : (M.obj a).V) :
    (barMapRight ψ (C.yoneda a)).f ((yonedaUnit M a).f m) =
      (yonedaUnit M' a).f ((ψ.app a).f m) :=
  barMapRight_pair ψ (C.yoneda a) a m (C.id a)

/-- Chain-level naturality of `yonedaAug` with respect to right-module maps `ψ : M → M'`. -/
theorem yonedaAug_barMapRight {M M' : C.RightModule} (ψ : M.Hom M') (a : C.Obj)
    (x : (barTensor M (C.yoneda a)).V) :
    (yonedaAug M' a).f ((barMapRight ψ (C.yoneda a)).f x) =
      (ψ.app a).f ((yonedaAug M a).f x) := by
  suffices h : (yonedaAug M' a).f ∘ₗ (barMapRight ψ (C.yoneda a)).f =
      (ψ.app a).f ∘ₗ (yonedaAug M a).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rcases s with _ | s
  · change yonedaAugV M' a (barMapRV ψ (C.yoneda a) (barLayerIncl M (C.yoneda a) 0 y)) =
      (ψ.app a).f (yonedaAugV M a (barLayerIncl M (C.yoneda a) 0 y))
    rw [barMapRV_incl, yonedaAugV_incl, yonedaAugV_incl]
    suffices h0 : yonedaAug0 M' a ∘ₗ mapRLayerW ψ (C.yoneda a).obj =
        (ψ.app a).f ∘ₗ yonedaAug0 M a from LinearMap.congr_fun h0 y
    refine layerW_ext fun c m f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mapRLayerW_gen,
      yonedaAug0_gen, yonedaAug0_gen, ψ.app_actR]
  · change yonedaAugV M' a (barMapRV ψ (C.yoneda a) (barLayerIncl M (C.yoneda a) (s + 1) y)) =
      (ψ.app a).f (yonedaAugV M a (barLayerIncl M (C.yoneda a) (s + 1) y))
    rw [barMapRV_incl, yonedaAugV_incl, yonedaAugV_incl]
    change (0 : (M'.obj a).V) = (ψ.app a).f 0
    rw [map_zero]

/-- Naturality of `barMapRight ψ` against `yonedaUnit` shows that `barMapRight ψ (C.yoneda a)`
is a quasi-isomorphism iff `(ψ.app a)` is a quasi-isomorphism (over any commutative ring `k`). -/
theorem barMapRight_yoneda_quasiIso_iff {M M' : C.RightModule} (ψ : M.Hom M') (a : C.Obj) :
    (barMapRight ψ (C.yoneda a)).QuasiIso ↔ (ψ.app a).QuasiIso := by
  have hcomp : ∀ m, ((barMapRight ψ (C.yoneda a)).comp (yonedaUnit M a)).f m =
      ((yonedaUnit M' a).comp (ψ.app a)).f m :=
    barMapRight_yonedaUnit ψ a
  constructor
  · intro h
    have hc : ((yonedaUnit M' a).comp (ψ.app a)).QuasiIso :=
      (quasiIso_congr hcomp).mp (quasiIso_comp (yonedaUnit_quasiIso M a) h)
    exact quasiIso_of_comp_right hc (yonedaUnit_quasiIso M' a)
  · intro h
    have hc : ((barMapRight ψ (C.yoneda a)).comp (yonedaUnit M a)).QuasiIso :=
      (quasiIso_congr hcomp).mpr (quasiIso_comp h (yonedaUnit_quasiIso M' a))
    exact quasiIso_of_comp_left hc (yonedaUnit_quasiIso M a)

/-! ### 3.2 Pointed-module factorization and coboundary homotopy invariance -/

/-- Exact chain-level factorization of `barPairWith` through `barMap` of `L.ofElement` and
`yonedaUnit`: `barMap M (L.ofElement a x) ∘ yonedaUnit M a = barPairWith M L a x`. -/
theorem barMap_ofElement_comp_yonedaUnit (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (m : (M.obj a).V) :
    ((barMap M (L.ofElement a x hx hdeg)).comp (yonedaUnit M a)).f m =
      (barPairWith M L a x hx hdeg).f m := by
  change (barMap M (L.ofElement a x hx hdeg)).f ((barPair M (C.yoneda a) a).f (m ⊗ₜ C.id a)) =
    (barPair M L a).f (m ⊗ₜ x)
  rw [barMap_pair, LeftModule.ofElement_app, L.id_actL]

/-- Cohomology-level factorization of `barPairWith` through `barMap M (L.ofElement a x)`. -/
theorem barMap_ofElement_mapH_yonedaUnit (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (ξ : (M.obj a).H) :
    (barMap M (L.ofElement a x hx hdeg)).mapH ((yonedaUnit M a).mapH ξ) =
      (barPairWith M L a x hx hdeg).mapH ξ :=
  (GComplex.Hom.mapH_comp _ _ ξ).symm.trans
    (GComplex.Hom.mapH_congr (barMap_ofElement_comp_yonedaUnit M L a x hx hdeg) ξ)

/-- If a pointing element `x ∈ (L.obj a).V` is a coboundary, then the length-zero pairing
`barPairWith M L a x` vanishes identically on cohomology. -/
theorem barPairWith_mapH_eq_zero_of_cls_eq_zero (M : C.RightModule) (L : C.LeftModule)
    (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hclass : (L.obj a).cls x hx = 0) (ξ : (M.obj a).H) :
    (barPairWith M L a x hx hdeg).mapH ξ = 0 := by
  rw [← barMap_ofElement_mapH_yonedaUnit M L a x hx hdeg ξ]
  exact L.barMap_ofElement_mapH_eq_zero a x hx hdeg hclass M ((yonedaUnit M a).mapH ξ)

/-- Two closed `(0, 0)` pointing elements of `L.obj a` representing the same cohomology class
induce the exact same map on cohomology under `barMap M (L.ofElement a -)`. -/
theorem barMap_ofElement_mapH_eq_of_cls_eq (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    {x x' : (L.obj a).V} (hx : (L.obj a).d x = 0) (hx' : (L.obj a).d x' = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) (hdeg' : x' ∈ (L.obj a).deg 0 0)
    (hcls : (L.obj a).cls x hx = (L.obj a).cls x' hx') :
    (barMap M (L.ofElement a x hx hdeg)).mapH =
      (barMap M (L.ofElement a x' hx' hdeg')).mapH := by
  have hd_sub : (L.obj a).d (x - x') = 0 := by rw [map_sub, hx, hx', sub_self]
  have hdeg_sub : x - x' ∈ (L.obj a).deg 0 0 := sub_mem hdeg hdeg'
  have hcls_sub : (L.obj a).cls (x - x') hd_sub = 0 := by
    rw [cls_sub_eq (L.obj a) hx hx', hcls, sub_self]
  obtain ⟨z, hz⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp hcls_sub
  obtain ⟨y, _, hy⟩ := (L.obj a).exists_primitive_of_mem_deg hdeg_sub z hz
  let s (b : C.Obj) : (C.Hom a b).V →ₗ[k] (L.obj b).V :=
    (LinearMap.flip (L.actL a b) y).comp (C.Hom a b).sgn
  refine barMap_mapH_eq_of_left_odd_homotopy M (L.ofElement a x hx hdeg)
    (L.ofElement a x' hx' hdeg') s
    (fun b c g f => by
      change L.actL a c ((C.Hom a c).sgn (C.compL a b c g f)) y =
        L.actL b c ((C.Hom b c).sgn g) (L.actL a b ((C.Hom a b).sgn f) y)
      rw [C.sgn_compL, L.actL_actL])
    (fun b f => by
      change (L.obj b).d (L.actL a b ((C.Hom a b).sgn f) y) +
        L.actL a b ((C.Hom a b).sgn ((C.Hom a b).d f)) y =
        L.actL a b f x - L.actL a b f x'
      rw [L.d_actL, GComplex.d_sgn, GComplex.sgn_sgn, hy, map_sub,
        map_neg, LinearMap.neg_apply, add_comm, add_neg_cancel_left])

/-- Two closed `(0, 0)` pointing elements with the same cohomology class induce the exact same
length-zero pairing `barPairWith` on cohomology. -/
theorem barPairWith_mapH_eq_of_cls_eq (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    {x x' : (L.obj a).V} (hx : (L.obj a).d x = 0) (hx' : (L.obj a).d x' = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) (hdeg' : x' ∈ (L.obj a).deg 0 0)
    (hcls : (L.obj a).cls x hx = (L.obj a).cls x' hx') :
    (barPairWith M L a x hx hdeg).mapH = (barPairWith M L a x' hx' hdeg').mapH := by
  refine LinearMap.ext fun ξ => ?_
  rw [← barMap_ofElement_mapH_yonedaUnit M L a x hx hdeg ξ,
      ← barMap_ofElement_mapH_yonedaUnit M L a x' hx' hdeg' ξ,
      barMap_ofElement_mapH_eq_of_cls_eq M L a hx hx' hdeg hdeg' hcls]

/-- Three-way characterization of a pointed module map `L.ofElement a x` tested against `M`:
the length-zero pairing `barPairWith M L a x` is a quasi-isomorphism iff
`barMap M (L.ofElement a x)` is a quasi-isomorphism iff the tested cone is acyclic. -/
theorem barPairWith_quasiIso_tfae (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) :
    ((barPairWith M L a x hx hdeg).QuasiIso ↔
      (barMap M (L.ofElement a x hx hdeg)).QuasiIso) ∧
    ((barMap M (L.ofElement a x hx hdeg)).QuasiIso ↔
      (barTensor M (LeftModule.cone (L.ofElement a x hx hdeg))).Acyclic) := by
  constructor
  · have hcongr := quasiIso_congr (barMap_ofElement_comp_yonedaUnit M L a x hx hdeg)
    exact ⟨fun hp => quasiIso_of_comp_left (hcongr.mpr hp) (yonedaUnit_quasiIso M a),
           fun hm => hcongr.mp (quasiIso_comp (yonedaUnit_quasiIso M a) hm)⟩
  · exact (barCone_acyclic_iff_barMap_quasiIso M (L.ofElement a x hx hdeg)).symm

/-! ### 3.3 Orthogonal splitting: block functoriality, acyclicity, and Yoneda collapse -/

/-- Restrict a left-module morphism `φ : L → L'` to block `i` of an `OrthogonalPartition`. -/
def restrictLeftHom {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {L L' : C.LeftModule} (φ : L.Hom L') :
    (P.restrictLeft i L).Hom (P.restrictLeft i L') where
  app a := φ.app a.val
  natural a b f x := φ.natural a.val b.val f x

/-- Restrict a right-module morphism `ψ : M → M'` to block `i` of an `OrthogonalPartition`. -/
def restrictRightHom {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {M M' : C.RightModule} (ψ : M.Hom M') :
    (P.restrictRight i M).Hom (P.restrictRight i M') where
  app a := ψ.app a.val
  natural a b f x := ψ.natural a.val b.val f x

private theorem stepIncl_mapStep {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {W₁ W₂ : (P.blockCat i).Obj → GComplex k} {W₁' W₂' : C.Obj → GComplex k}
    (g : ∀ c, (W₁ c).V →ₗ[k] (W₁' c.val).V) (g' : ∀ c, (W₂ c).V →ₗ[k] (W₂' c.val).V)
    (f : ∀ c, (W₁ c).V →ₗ[k] (W₂ c).V) (f' : ∀ c, (W₁' c).V →ₗ[k] (W₂' c).V)
    (hf : ∀ c t, g' c (f c t) = f' c.val (g c t))
    (c : (P.blockCat i).Obj) (t : (barStep (P.blockCat i) W₁ c).V) :
    P.stepIncl i g' c (mapStep false f c t) = mapStep false f' c.val (P.stepIncl i g c t) := by
  suffices h : P.stepIncl i g' c ∘ₗ mapStep false f c =
      mapStep false f' c.val ∘ₗ P.stepIncl i g c from LinearMap.congr_fun h t
  refine barStep_ext fun c' a y => ?_
  simp only [LinearMap.comp_apply, mapStep_gen, spar_false, P.stepIncl_gen, hf]

private theorem barTIncl_mapT {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {L L' : C.LeftModule} (φ : L.Hom L') :
    ∀ s c (t : (barT (P.restrictLeft i L) s c).V),
      P.barTIncl L' i s c (mapT false (fun a => ((restrictLeftHom P i φ).app a).f) s c t) =
        mapT false (fun a => (φ.app a).f) s c.val (P.barTIncl L i s c t)
  | 0, _, _ => rfl
  | s + 1, c, t =>
    stepIncl_mapStep P i (P.barTIncl L i s) (P.barTIncl L' i s)
      (mapT false (fun a => ((restrictLeftHom P i φ).app a).f) s)
      (mapT false (fun a => (φ.app a).f) s)
      (barTIncl_mapT P i φ s) c t

/-- Chain-level naturality of the orthogonal block inclusion `barBlockIncl` with respect to
left-module maps `barMap`. -/
theorem barBlockIncl_barMap {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (x : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    (P.barBlockIncl M L' i).f ((barMap (P.restrictRight i M) (restrictLeftHom P i φ)).f x) =
      (barMap M φ).f ((P.barBlockIncl M L i).f x) := by
  suffices h : (P.barBlockIncl M L' i).f ∘ₗ
      (barMap (P.restrictRight i M) (restrictLeftHom P i φ)).f =
      (barMap M φ).f ∘ₗ (P.barBlockIncl M L i).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, barMap_f, barMapV_incl,
    P.barBlockIncl_layer, P.barBlockIncl_layer, barMap_f, barMapV_incl]
  refine congrArg (barLayerIncl M L' s) ?_
  suffices hL : P.layerWIncl M i (P.barTIncl L' i s) ∘ₗ
      mapLayerW false (P.restrictRight i M)
        (mapT false (fun a => ((restrictLeftHom P i φ).app a).f) s) =
      mapLayerW false M (mapT false (fun a => (φ.app a).f) s) ∘ₗ
        P.layerWIncl M i (P.barTIncl L i s) from LinearMap.congr_fun hL y
  refine layerW_ext fun c m t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLayerW_gen, par_false,
    P.layerWIncl_gen, P.layerWIncl_gen, mapLayerW_gen, par_false, barTIncl_mapT]

/-- Chain-level naturality of the orthogonal block inclusion `barBlockIncl` with respect to
right-module maps `barMapRight`. -/
theorem barBlockIncl_barMapRight {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule)
    (x : (barTensor (P.restrictRight i M) (P.restrictLeft i L)).V) :
    (P.barBlockIncl M' L i).f ((barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L)).f x) =
      (barMapRight ψ L).f ((P.barBlockIncl M L i).f x) := by
  suffices h : (P.barBlockIncl M' L i).f ∘ₗ
      (barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L)).f =
      (barMapRight ψ L).f ∘ₗ (P.barBlockIncl M L i).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, barMapRight_f, barMapRV_incl,
    P.barBlockIncl_layer, P.barBlockIncl_layer, barMapRight_f, barMapRV_incl]
  refine congrArg (barLayerIncl M' L s) ?_
  suffices hL : P.layerWIncl M' i (P.barTIncl L i s) ∘ₗ
      mapRLayerW (restrictRightHom P i ψ) (barT (P.restrictLeft i L) s) =
      mapRLayerW ψ (barT L s) ∘ₗ P.layerWIncl M i (P.barTIncl L i s) from LinearMap.congr_fun hL y
  refine layerW_ext fun c m t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapRLayerW_gen, P.layerWIncl_gen,
    P.layerWIncl_gen, mapRLayerW_gen]
  rfl

/-- General block-projection naturality: any chain map intertwining `barBlockIncl` with a
blockwise family `Fi` automatically intertwines `barBlockProj`. -/
theorem barBlockProj_comm_of_incl_comm {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {M M' : C.RightModule} {L L' : C.LeftModule}
    (F : GComplex.Hom (barTensor M L) (barTensor M' L'))
    (Fi : ∀ j, GComplex.Hom
      (barTensor (P.restrictRight j M) (P.restrictLeft j L))
      (barTensor (P.restrictRight j M') (P.restrictLeft j L')))
    (hincl : ∀ j z, (P.barBlockIncl M' L' j).f ((Fi j).f z) = F.f ((P.barBlockIncl M L j).f z))
    (x : (barTensor M L).V) :
    (P.barBlockProj M' L' i).f (F.f x) = (Fi i).f ((P.barBlockProj M L i).f x) := by
  have hrec := P.barBlockSumToTotal_barTotalToSumV M L x
  conv_lhs => rw [← hrec]
  conv_rhs => rw [← hrec]
  set y := P.barTotalToSumV M L x
  suffices h : ((P.barBlockProj M' L' i).f ∘ₗ F.f ∘ₗ (P.barBlockSumToTotal M L).f) =
      ((Fi i).f ∘ₗ (P.barBlockProj M L i).f ∘ₗ (P.barBlockSumToTotal M L).f) from
    LinearMap.congr_fun h y
  refine GComplex.sum_ext fun j z => ?_
  simp only [LinearMap.comp_apply, P.barBlockSumToTotal_incl, ← hincl j]
  rcases eq_or_ne j i with rfl | hji
  · rw [P.barBlockProj_comp_incl_self, P.barBlockProj_comp_incl_self]
  · rw [P.barBlockProj_comp_incl_ne M' L' hji, P.barBlockProj_comp_incl_ne M L hji, map_zero]

/-- Naturality of `barBlockProj` with respect to `barMap`: projecting to block `i` commutes
with left-module maps. -/
theorem barBlockProj_barMap {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (x : (barTensor M L).V) :
    (P.barBlockProj M L' i).f ((barMap M φ).f x) =
      (barMap (P.restrictRight i M) (restrictLeftHom P i φ)).f ((P.barBlockProj M L i).f x) :=
  barBlockProj_comm_of_incl_comm P i (barMap M φ)
    (fun j => barMap (P.restrictRight j M) (restrictLeftHom P j φ))
    (fun j => barBlockIncl_barMap P j M φ) x

/-- Naturality of `barBlockProj` with respect to `barMapRight`. -/
theorem barBlockProj_barMapRight {ι : Type} (P : OrthogonalPartition C ι) (i : ι)
    {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule)
    (x : (barTensor M L).V) :
    (P.barBlockProj M' L i).f ((barMapRight ψ L).f x) =
      (barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L)).f
        ((P.barBlockProj M L i).f x) :=
  barBlockProj_comm_of_incl_comm P i (barMapRight ψ L)
    (fun j => barMapRight (restrictRightHom P j ψ) (P.restrictLeft j L))
    (fun j => barBlockIncl_barMapRight P j ψ L) x

/-- Acyclicity splits across an arbitrary orthogonal partition:
`barTensor M L` is acyclic iff every block bar complex is acyclic. -/
theorem barTensorOrthogonal_acyclic_iff {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).Acyclic ↔
      ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Acyclic := by
  classical
  constructor
  · intro hA i ξ
    have h0 := congrArg (P.barBlockProj M L i).mapH (hA ((P.barBlockIncl M L i).mapH ξ))
    rw [map_zero, mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M L i)] at h0
    exact h0
  · intro hblocks ξ
    apply (barTensorOrthogonalCohomologyEquiv P M L).injective
    rw [map_zero]
    refine DirectSum.ext_component k fun i => ?_
    rw [map_zero, barTensorOrthogonalCohomologyEquiv_component]
    exact hblocks i _

/-- Binary specialization of orthogonal acyclicity splitting. -/
theorem barTensorBinary_acyclic_iff (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L).Acyclic ↔
      (barTensor (P.restrictRight true M) (P.restrictLeft true L)).Acyclic ∧
      (barTensor (P.restrictRight false M) (P.restrictLeft false L)).Acyclic :=
  (barTensorOrthogonal_acyclic_iff P M L).trans
    ⟨fun h => ⟨h true, h false⟩, fun h b => by cases b <;> [exact h.2; exact h.1]⟩

/-- Binary specialization of orthogonal `CohGE` splitting. -/
theorem barTensorBinary_cohGE_iff (P : OrthogonalPartition C Bool)
    (M : C.RightModule) (L : C.LeftModule) (n : ℤ) :
    (barTensor M L).CohGE n ↔
      (barTensor (P.restrictRight true M) (P.restrictLeft true L)).CohGE n ∧
      (barTensor (P.restrictRight false M) (P.restrictLeft false L)).CohGE n :=
  (barTensorOrthogonal_cohGE_iff P M L n).trans
    ⟨fun h => ⟨h true, h false⟩, fun h b => by cases b <;> [exact h.2; exact h.1]⟩

/-- General orthogonal block criterion for quasi-isomorphisms: any chain map
`F : barTensor M L → barTensor M' L'` intertwining `barBlockIncl` and `barBlockProj` with a
blockwise family `Fi` is a quasi-isomorphism iff every `Fi i` is a quasi-isomorphism. -/
theorem orthogonal_quasiIso_iff_of_block_comm {ι : Type} (P : OrthogonalPartition C ι)
    {M M' : C.RightModule} {L L' : C.LeftModule}
    (F : GComplex.Hom (barTensor M L) (barTensor M' L'))
    (Fi : ∀ i, GComplex.Hom
      (barTensor (P.restrictRight i M) (P.restrictLeft i L))
      (barTensor (P.restrictRight i M') (P.restrictLeft i L')))
    (hincl : ∀ i x, (P.barBlockIncl M' L' i).f ((Fi i).f x) = F.f ((P.barBlockIncl M L i).f x))
    (hproj : ∀ i x, (P.barBlockProj M' L' i).f (F.f x) = (Fi i).f ((P.barBlockProj M L i).f x)) :
    F.QuasiIso ↔ ∀ i, (Fi i).QuasiIso := by
  classical
  constructor
  · intro hqi i
    constructor
    · intro ξ₁ ξ₂ he
      have hinclH : F.mapH ((P.barBlockIncl M L i).mapH ξ₁) =
          F.mapH ((P.barBlockIncl M L i).mapH ξ₂) := by
        rw [← mapH_square_of_chain (hincl i) ξ₁, ← mapH_square_of_chain (hincl i) ξ₂, he]
      have hsame := congrArg (P.barBlockProj M L i).mapH (hqi.1 hinclH)
      rwa [mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M L i),
        mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M L i)] at hsame
    · intro η
      obtain ⟨ξ, hξ⟩ := hqi.2 ((P.barBlockIncl M' L' i).mapH η)
      refine ⟨(P.barBlockProj M L i).mapH ξ, ?_⟩
      have hprojH := congrArg (P.barBlockProj M' L' i).mapH hξ
      rw [mapH_square_of_chain (hproj i) ξ,
        mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M' L' i)] at hprojH
      exact hprojH
  · intro hblocks
    constructor
    · intro ξ₁ ξ₂ he
      apply (barTensorOrthogonalCohomologyEquiv P M L).injective
      refine DirectSum.ext_component k fun i => ?_
      rw [barTensorOrthogonalCohomologyEquiv_component,
        barTensorOrthogonalCohomologyEquiv_component]
      apply (hblocks i).1
      rw [← mapH_square_of_chain (hproj i) ξ₁, ← mapH_square_of_chain (hproj i) ξ₂, he]
    · intro η
      let u := barTensorOrthogonalCohomologyEquiv P M' L' η
      choose s hs using fun i => (hblocks i).2
        (DirectSum.component k ι
          (fun j => (barTensor (P.restrictRight j M') (P.restrictLeft j L')).H) i u)
      refine ⟨(barTensorOrthogonalCohomologyEquiv P M L).symm
        (∑ i ∈ u.support, DirectSum.lof k ι
          (fun j => (barTensor (P.restrictRight j M) (P.restrictLeft j L)).H) i (s i)), ?_⟩
      apply (barTensorOrthogonalCohomologyEquiv P M' L').injective
      refine DirectSum.ext_component k fun i => ?_
      rw [barTensorOrthogonalCohomologyEquiv_component, mapH_square_of_chain (hproj i),
        ← barTensorOrthogonalCohomologyEquiv_component, LinearEquiv.apply_symm_apply, map_sum]
      by_cases hi : i ∈ u.support
      · rw [Finset.sum_eq_single i
          (fun j _ hji => by simp only [DirectSum.component.of, hji, dite_false])
          (fun h => (h hi).elim),
          DirectSum.component.lof_self, hs i]
      · have hu0 : DirectSum.component k ι
            (fun j => (barTensor (P.restrictRight j M') (P.restrictLeft j L')).H) i u = 0 :=
          DFinsupp.notMem_support_iff.mp hi
        rw [Finset.sum_eq_zero (fun j hj => by
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp only [DirectSum.component.of, hji, dite_false]),
          map_zero, hu0]

/-- A left-module bar map `barMap M φ` is a quasi-isomorphism iff every block restriction
`barMap (P.restrictRight i M) (restrictLeftHom P i φ)` is a quasi-isomorphism. -/
theorem barMap_orthogonal_quasiIso_iff {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    (barMap M φ).QuasiIso ↔
      ∀ i, (barMap (P.restrictRight i M) (restrictLeftHom P i φ)).QuasiIso :=
  orthogonal_quasiIso_iff_of_block_comm P (barMap M φ)
    (fun i => barMap (P.restrictRight i M) (restrictLeftHom P i φ))
    (fun i => barBlockIncl_barMap P i M φ) (fun i => barBlockProj_barMap P i M φ)

/-- A right-module bar map `barMapRight ψ L` is a quasi-isomorphism iff every block restriction
`barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L)` is a quasi-isomorphism. -/
theorem barMapRight_orthogonal_quasiIso_iff {ι : Type} (P : OrthogonalPartition C ι)
    {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule) :
    (barMapRight ψ L).QuasiIso ↔
      ∀ i, (barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L)).QuasiIso :=
  orthogonal_quasiIso_iff_of_block_comm P (barMapRight ψ L)
    (fun i => barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L))
    (fun i => barBlockIncl_barMapRight P i ψ L) (fun i => barBlockProj_barMapRight P i ψ L)

/-- A two-sided bar map `barBimap ψ φ` is a quasi-isomorphism iff every block restriction
`barBimap (restrictRightHom P i ψ) (restrictLeftHom P i φ)` is a quasi-isomorphism. -/
theorem barBimap_orthogonal_quasiIso_iff {ι : Type} (P : OrthogonalPartition C ι)
    {M M' : C.RightModule} {L L' : C.LeftModule} (ψ : M.Hom M') (φ : L.Hom L') :
    (barBimap ψ φ).QuasiIso ↔
      ∀ i, (barBimap (restrictRightHom P i ψ) (restrictLeftHom P i φ)).QuasiIso :=
  orthogonal_quasiIso_iff_of_block_comm P (barBimap ψ φ)
    (fun i => barBimap (restrictRightHom P i ψ) (restrictLeftHom P i φ))
    (fun i x => by
      change (P.barBlockIncl M' L' i).f
          ((barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L')).f
            ((barMap (P.restrictRight i M) (restrictLeftHom P i φ)).f x)) =
        (barMapRight ψ L').f ((barMap M φ).f ((P.barBlockIncl M L i).f x))
      rw [barBlockIncl_barMapRight, barBlockIncl_barMap])
    (fun i x => by
      change (P.barBlockProj M' L' i).f ((barMapRight ψ L').f ((barMap M φ).f x)) =
        (barMapRight (restrictRightHom P i ψ) (P.restrictLeft i L')).f
          ((barMap (P.restrictRight i M) (restrictLeftHom P i φ)).f ((P.barBlockProj M L i).f x))
      rw [barBlockProj_barMapRight, barBlockProj_barMap])

/-- Off-block vanishing for a representable module `C.yoneda a`: whenever `i ≠ P.block a`,
the restricted bar complex on block `i` is acyclic (over any commutative ring `k`). -/
theorem orthogonal_yoneda_off_block_acyclic {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (a : C.Obj) {i : ι} (hi : i ≠ P.block a) :
    (barTensor (P.restrictRight i M) (P.restrictLeft i (C.yoneda a))).Acyclic := by
  refine barTensor_acyclic_of_contractions _ _ (fun _ => 0) fun c x => ?_
  simp only [LinearMap.zero_apply, map_zero, add_zero]
  have hsub : Subsingleton (C.Hom a c.val).V := P.orthog a c.val (by rw [c.property]; exact hi.symm)
  exact (@Subsingleton.elim _ hsub 0 x)

/-- Block-diagonal Yoneda collapse: for an object `a : C.Obj`, the block-`P.block a` inclusion
into `barTensor M (C.yoneda a)` is a quasi-isomorphism (over any commutative ring `k`). -/
theorem orthogonal_yoneda_blockIncl_quasiIso {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (a : C.Obj) :
    (P.barBlockIncl M (C.yoneda a) (P.block a)).QuasiIso := by
  classical
  constructor
  · intro ξ₁ ξ₂ he
    have hproj := congrArg (P.barBlockProj M (C.yoneda a) (P.block a)).mapH he
    rwa [mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M (C.yoneda a) (P.block a)),
      mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M (C.yoneda a) (P.block a))] at hproj
  · intro ξ
    refine ⟨(P.barBlockProj M (C.yoneda a) (P.block a)).mapH ξ, ?_⟩
    apply (barTensorOrthogonalCohomologyEquiv P M (C.yoneda a)).injective
    refine DirectSum.ext_component k fun j => ?_
    rw [barTensorOrthogonalCohomologyEquiv_component,
      barTensorOrthogonalCohomologyEquiv_component]
    rcases eq_or_ne j (P.block a) with rfl | hne
    · exact mapH_left_inv_of_chain (P.barBlockProj_comp_incl_self M (C.yoneda a) (P.block a)) _
    · exact (orthogonal_yoneda_off_block_acyclic P M a hne _).trans
        (orthogonal_yoneda_off_block_acyclic P M a hne _).symm

/-- Equivalence between `H(M a)` and the single block-`P.block a` Yoneda bar cohomology
`H(M|_{P.block a} ⊗^L_{C_{P.block a}} Hom(a, -)|_{P.block a})`. -/
def orthogonalYonedaBlockEquiv {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (a : C.Obj) :
    (M.obj a).H ≃ₗ[k]
      (barTensor (P.restrictRight (P.block a) M)
        (P.restrictLeft (P.block a) (C.yoneda a))).H :=
  (yonedaEquiv M a).trans (mapHEquivOfQuasiIso (orthogonal_yoneda_blockIncl_quasiIso P M a)).symm

/-! ### 3.4 Bundled Section 3 Package -/

/-- Bundled Section 3 interface unifying `PointedModuleHomotopy`, `OrthogonalSplitting`, and
`Yoneda` for an orthogonal partition `P`, right module `M`, left module `L`, and pointing data
`(a, x)`. -/
structure PointedYonedaOrthogonalPackage {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) where
  /-- DG Yoneda cohomology equivalence at `a`. -/
  yonedaIso : (M.obj a).H ≃ₗ[k] (barTensor M (C.yoneda a)).H
  /-- Bigraded dg Yoneda equivalence at `a`. -/
  yonedaHdegIso : ∀ h q, (M.obj a).Hdeg h q ≃ₗ[k] (barTensor M (C.yoneda a)).Hdeg h q
  /-- Factorization of `barPairWith` through `barMap M (L.ofElement a x)` and `yonedaUnit`. -/
  pair_factor : ∀ ξ,
    (barMap M (L.ofElement a x hx hdeg)).mapH ((yonedaUnit M a).mapH ξ) =
      (barPairWith M L a x hx hdeg).mapH ξ
  /-- Null-homotopy vanishing whenever `x` is a coboundary. -/
  coboundary_kills : (L.obj a).cls x hx = 0 →
    ∀ ξ, (barPairWith M L a x hx hdeg).mapH ξ = 0
  /-- Chain-level orthogonal bar splitting. -/
  chainSplit : ChainIso (barTensor M L)
    (GComplex.sum ι fun i => barTensor (P.restrictRight i M) (P.restrictLeft i L))
  /-- Total cohomology orthogonal bar splitting. -/
  cohomologySplit : (barTensor M L).H ≃ₗ[k]
    ⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).H
  /-- Bigraded cohomology orthogonal bar splitting. -/
  hdegSplit : ∀ h q, (barTensor M L).Hdeg h q ≃ₗ[k]
    ⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Hdeg h q
  /-- Acyclicity splitting across orthogonal blocks. -/
  acyclicSplit : (barTensor M L).Acyclic ↔
    ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Acyclic
  /-- Diagonal bound splitting across orthogonal blocks. -/
  cohGESplit : ∀ n, (barTensor M L).CohGE n ↔
    ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).CohGE n
  /-- Block-diagonal collapse of the representable bar at `a`. -/
  yonedaBlockIso : (M.obj a).H ≃ₗ[k]
    (barTensor (P.restrictRight (P.block a) M)
      (P.restrictLeft (P.block a) (C.yoneda a))).H

/-- Canonical constructor for `PointedYonedaOrthogonalPackage`. -/
def mkPointedYonedaOrthogonalPackage {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0) :
    PointedYonedaOrthogonalPackage P M L a x hx hdeg where
  yonedaIso := yonedaEquiv M a
  yonedaHdegIso := yonedaHdegEquiv M a
  pair_factor := barMap_ofElement_mapH_yonedaUnit M L a x hx hdeg
  coboundary_kills := barPairWith_mapH_eq_zero_of_cls_eq_zero M L a x hx hdeg
  chainSplit := P.barTensorOrthogonalEquiv M L
  cohomologySplit := barTensorOrthogonalCohomologyEquiv P M L
  hdegSplit := barTensorOrthogonalHdegEquiv P M L
  acyclicSplit := barTensorOrthogonal_acyclic_iff P M L
  cohGESplit := barTensorOrthogonal_cohGE_iff P M L
  yonedaBlockIso := orthogonalYonedaBlockEquiv P M a

end PointedYonedaOrthogonal

/-! ## Section 4: Bar Balance, Bank Differentials, Sheet Projectors & Dual Numbers Package -/

section BarBalanceProjectorDualNumbers

section CommRingPart

variable {k : Type} [CommRing k] {C : DGCat k}

/-! ### 4.1 Crossing words, bank differentials, functoriality, and Yoneda balance -/

/-- `barMap` acts on the third factor of a signed crossing word. -/
theorem barMap_crossingWord (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (barMap M φ).f (crossingWord M L m f x) = crossingWord M L' m f ((φ.app a).f x) := by
  refine (barMapV_incl false M (fun c => (φ.app c).f) 1 _).trans ?_
  refine congrArg (barLayerIncl M L' 1) ?_
  refine (mapLayerW_gen false M (mapStep false (fun c => (φ.app c).f)) b _ _).trans ?_
  rw [par_false]
  exact congrArg (layerGen M (barStep C L'.obj) b ((M.obj b).sgn m))
    ((mapStep_gen false (fun c => (φ.app c).f) b a f x).trans (by rw [spar_false]))

/-- `barMapRight` acts on the first factor of a signed crossing word. -/
theorem barMapRight_crossingWord {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule)
    {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (barMapRight ψ L).f (crossingWord M L m f x) =
      crossingWord M' L ((ψ.app b).f m) f x := by
  refine (barMapRV_incl ψ L 1 _).trans ?_
  refine congrArg (barLayerIncl M' L 1) ?_
  refine (mapRLayerW_gen ψ (barStep C L.obj) b _ _).trans ?_
  rw [(ψ.app b).sgn_apply]

/-- `barBimap` acts simultaneously on the outer factors of a signed crossing word. -/
theorem barBimap_crossingWord {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') {a b : C.Obj}
    (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    (barBimap ψ φ).f (crossingWord M L m f x) =
      crossingWord M' L' ((ψ.app b).f m) f ((φ.app a).f x) := by
  change (barMapRight ψ L').f ((barMap M φ).f (crossingWord M L m f x)) = _
  rw [barMap_crossingWord, barMapRight_crossingWord]

/-- Every crossing word lies in bar length at most `1`. -/
theorem crossingWord_mem_barLength (M : C.RightModule) (L : C.LeftModule) {a b : C.Obj}
    (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    crossingWord M L m f x ∈ barLength M L 1 :=
  barLayerIncl_mem_length M L le_rfl _

/-- Homogeneous bidegree of a crossing word: the suspended middle arrow shifts homological
degree by `-1`. -/
theorem crossingWord_mem_deg (M : C.RightModule) (L : C.LeftModule) {a b : C.Obj}
    {h₁ q₁ h₂ q₂ h₃ q₃ : ℤ} {m : (M.obj b).V} {f : (C.Hom a b).V} {x : (L.obj a).V}
    (hm : m ∈ (M.obj b).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂)
    (hx : x ∈ (L.obj a).deg h₃ q₃) :
    crossingWord M L m f x ∈ (barTensor M L).deg (h₁ + h₂ + h₃ - 1) (q₁ + q₂ + q₃) := by
  refine barLayerIncl_mem M L 1 ?_
  have hf' : f ∈ (C.Hom a b).deg ((h₂ - 1) + 1) q₂ := by rwa [sub_add_cancel]
  refine layerGen_mem M (barStep C L.obj) b ((M.obj b).sgn_mem hm)
    (barGen_mem L.obj b a hf' hx (h := h₂ - 1 + h₃) (q := q₂ + q₃) rfl rfl)
    (by omega) (by omega)

/-- Under an orthogonal partition `P`, any crossing word between distinct blocks vanishes. -/
theorem crossingWord_eq_zero_of_ne_block {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) {a b : C.Obj} (h : P.block a ≠ P.block b)
    (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V) :
    crossingWord M L m f x = 0 := by
  have h1 : layerGen M (barStep C L.obj) b ((M.obj b).sgn m) (barGen C L.obj b a f x) = 0 := by
    rw [P.barGen_eq_zero_of_ne_block L.obj h f x, map_zero]
  exact (congrArg (barLayerIncl M L 1) h1).trans (map_zero (barLayerIncl M L 1))

/-- If `m`, `f`, and `x` are closed and the two absorptions agree at chain level, then the
crossing word is a genuine cocycle of `barTensor M L`. -/
theorem crossingWord_closed_of_balanced_chain (M : C.RightModule) (L : C.LeftModule)
    {a b : C.Obj} (m : (M.obj b).V) (f : (C.Hom a b).V) (x : (L.obj a).V)
    (hm : (M.obj b).d m = 0) (hf : (C.Hom a b).d f = 0) (hx : (L.obj a).d x = 0)
    (hbal : (barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) =
      (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x)) :
    (barTensor M L).d (crossingWord M L m f x) = 0 := by
  rw [crossingWord_d_closed_ends M L m f x hm hx, hf, hbal, sub_self, zero_sub, neg_eq_zero]
  have h1 : layerGen M (barStep C L.obj) b ((M.obj b).sgn ((M.obj b).sgn m))
      (barGen C L.obj b a 0 x) = 0 := by
    rw [map_zero, LinearMap.zero_apply, map_zero]
  exact (congrArg (barLayerIncl M L 1) h1).trans (map_zero (barLayerIncl M L 1))

/-- Naturality of the length-zero bar cohomology pairing `barPair.mapH₂` under `barMap`. -/
theorem barMap_barPair_mapH₂ (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L')
    (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (barMap M φ).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M L' c).mapH₂ m ((φ.app c).mapH x) := by
  simpa only [GComplex.Hom.mapH_id] using
    GComplex.Hom.mapH₂_natural (barPair M L c) (barPair M L' c)
      (GComplex.Hom.id (M.obj c)) (φ.app c) (barMap M φ)
      (fun u v => barMap_pair M φ c u v) m x

/-- Naturality of the length-zero bar cohomology pairing `barPair.mapH₂` under `barMapRight`. -/
theorem barMapRight_barPair_mapH₂ {M M' : C.RightModule} (ψ : M.Hom M') (L : C.LeftModule)
    (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (barMapRight ψ L).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L c).mapH₂ ((ψ.app c).mapH m) x := by
  simpa only [GComplex.Hom.mapH_id] using
    GComplex.Hom.mapH₂_natural (barPair M L c) (barPair M' L c)
      (ψ.app c) (GComplex.Hom.id (L.obj c)) (barMapRight ψ L)
      (fun u v => barMapRight_pair ψ L c u v) m x

/-- Naturality of `barPair.mapH₂` under the two-sided bar map `barBimap`. -/
theorem barBimap_barPair_mapH₂ {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (c : C.Obj) (m : (M.obj c).H) (x : (L.obj c).H) :
    (barBimap ψ φ).mapH ((barPair M L c).mapH₂ m x) =
      (barPair M' L' c).mapH₂ ((ψ.app c).mapH m) ((φ.app c).mapH x) :=
  GComplex.Hom.mapH₂_natural (barPair M L c) (barPair M' L' c)
    (ψ.app c) (φ.app c) (barBimap ψ φ) (barBimap_pair ψ φ c) m x

/-- The Yoneda augmentation sends the length-zero bar cohomology pairing to the right-module
cohomology action `(M.act a c).mapH₂`. -/
theorem yonedaAug_barPair_mapH₂ (M : C.RightModule) (a c : C.Obj)
    (m : (M.obj c).H) (f : (C.Hom a c).H) :
    (yonedaAug M a).mapH ((barPair M (C.yoneda a) c).mapH₂ m f) =
      (M.act a c).mapH₂ m f := by
  obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls m
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls f
  rw [GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH₂_cls]
  refine GComplex.cls_congr _ _ _ ?_
  exact (yonedaAugV_incl M a 0 (layerGen M (C.yoneda a).obj c m f)).trans
    (yonedaAug0_gen M a c m f)

/-- The Yoneda augmentation kills every length-one crossing word. -/
theorem yonedaAug_crossingWord (M : C.RightModule) (a b c : C.Obj)
    (m : (M.obj c).V) (f : (C.Hom b c).V) (g : (C.Hom a b).V) :
    (yonedaAug M a).f (crossingWord M (C.yoneda a) m f g) = 0 :=
  yonedaAug_incl_succ M a 0 _

/-! ### 4.2 Dual-number extensions: bidegrees, acyclicity, balance, and orthogonal partitions -/

/-- Bidegree equivalence for `etaShift`: `H^{h, q}(A.etaShift) ≃ₗ[k] H^{h-2, q+2}(A)`. -/
def etaShiftHdegEquiv (A : GComplex k) (h q : ℤ) :
    A.etaShift.Hdeg h q ≃ₗ[k] A.Hdeg (h - 2) (q + 2) :=
  LinearEquiv.ofLinearMap LinearMap.id LinearMap.id (LinearMap.ext fun _ => rfl)
    (LinearMap.ext fun _ => rfl)

/-- Bidegree cohomology splitting of `A.dualNumbers`:
`H^{h, q}(A[η]/η²) ≃ₗ[k] H^{h, q}(A) × H^{h-2, q+2}(A)`. -/
def dualNumbersHdegEquiv (A : GComplex k) (h q : ℤ) :
    A.dualNumbers.Hdeg h q ≃ₗ[k] A.Hdeg h q × A.Hdeg (h - 2) (q + 2) :=
  LinearEquiv.ofBijective
    (LinearMap.prod
      ((GComplex.Hom.fst A A.etaShift).mapH.restrict fun _ hξ =>
        (GComplex.Hom.fst A A.etaShift).mapH_mem_Hdeg hξ)
      ((GComplex.Hom.snd A A.etaShift).mapH.restrict fun _ hξ =>
        (GComplex.Hom.snd A A.etaShift).mapH_mem_Hdeg hξ))
    ⟨fun ⟨ξ₁, _⟩ ⟨ξ₂, _⟩ he => by
       refine Subtype.ext ((GComplex.dualNumbersCohomology A).injective ?_)
       exact Prod.ext (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.val) he),
     fun ⟨⟨ξ₁, hξ₁⟩, ⟨ξ₂, hξ₂⟩⟩ => by
       obtain ⟨x, hx, hxdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ₁
       obtain ⟨y, hy, hydeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ₂
       refine ⟨⟨A.dualNumbers.cls (x, y) (Prod.ext hx hy),
         A.dualNumbers.cls_mem_Hdeg _ ⟨hxdeg, hydeg⟩⟩, ?_⟩
       exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- `A.dualNumbers` is acyclic iff `A` is acyclic. -/
theorem dualNumbers_acyclic_iff (A : GComplex k) :
    A.dualNumbers.Acyclic ↔ A.Acyclic := by
  constructor
  · intro hA ξ
    have h0 := congrArg (GComplex.Hom.fst A A.etaShift).mapH
      (hA ((GComplex.Hom.inl A A.etaShift).mapH ξ))
    rwa [map_zero, mapH_left_inv_of_chain (f := GComplex.Hom.inl A A.etaShift)
      (g := GComplex.Hom.fst A A.etaShift) (fun _ => rfl)] at h0
  · intro hA ξ
    apply (GComplex.dualNumbersCohomology A).injective
    rw [map_zero]
    exact Prod.ext (hA _) (hA _)

/-- A chain map `f : A → B` is a quasi-isomorphism iff `f.dualNumbers` is a quasi-isomorphism. -/
theorem dualNumbers_hom_quasiIso_iff {A B : GComplex k} (f : GComplex.Hom A B) :
    f.dualNumbers.QuasiIso ↔ f.QuasiIso := by
  have hcomm (ξ : A.dualNumbers.H) :
      GComplex.dualNumbersCohomology B (f.dualNumbers.mapH ξ) =
        Prod.map f.mapH f.mapH (GComplex.dualNumbersCohomology A ξ) := by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := GComplex.exists_cls ξ
    rfl
  constructor
  · intro hqi
    constructor
    · intro ξ₁ ξ₂ he
      have h1 : f.dualNumbers.mapH ((GComplex.Hom.inl A A.etaShift).mapH ξ₁) =
          f.dualNumbers.mapH ((GComplex.Hom.inl A A.etaShift).mapH ξ₂) := by
        apply (GComplex.dualNumbersCohomology B).injective
        rw [hcomm, hcomm]
        obtain ⟨x₁, hx₁, rfl⟩ := GComplex.exists_cls ξ₁
        obtain ⟨x₂, hx₂, rfl⟩ := GComplex.exists_cls ξ₂
        exact Prod.ext he rfl
      have hsame := congrArg (GComplex.Hom.fst A A.etaShift).mapH (hqi.1 h1)
      rwa [mapH_left_inv_of_chain (f := GComplex.Hom.inl A A.etaShift)
          (g := GComplex.Hom.fst A A.etaShift) (fun _ => rfl),
        mapH_left_inv_of_chain (f := GComplex.Hom.inl A A.etaShift)
          (g := GComplex.Hom.fst A A.etaShift) (fun _ => rfl)] at hsame
    · intro η
      obtain ⟨ξ, hξ⟩ := hqi.2 ((GComplex.Hom.inl B B.etaShift).mapH η)
      refine ⟨(GComplex.Hom.fst A A.etaShift).mapH ξ, ?_⟩
      have hfst : f.mapH ((GComplex.Hom.fst A A.etaShift).mapH ξ) =
          (GComplex.Hom.fst B B.etaShift).mapH ((GComplex.Hom.inl B B.etaShift).mapH η) := by
        have hc := congrArg Prod.fst (hcomm ξ)
        rw [hξ] at hc
        exact hc.symm
      exact hfst.trans (mapH_left_inv_of_chain (f := GComplex.Hom.inl B B.etaShift)
        (g := GComplex.Hom.fst B B.etaShift) (fun _ => rfl) η)
  · intro hqi
    have hbij : Function.Bijective
        (Prod.map f.mapH f.mapH ∘ (GComplex.dualNumbersCohomology A)) :=
      (Function.Bijective.prodMap hqi hqi).comp (GComplex.dualNumbersCohomology A).bijective
    have heq : (GComplex.dualNumbersCohomology B).toFun ∘ f.dualNumbers.mapH =
        Prod.map f.mapH f.mapH ∘ (GComplex.dualNumbersCohomology A) := funext hcomm
    exact (Function.Bijective.of_comp_iff' (GComplex.dualNumbersCohomology B).bijective
      f.dualNumbers.mapH).mp (heq.symm ▸ hbij)

/-- Reduction is a retraction of inclusion on dual-number Hom complexes. -/
theorem dualNumbersReduce_comp_incl (C : DGCat k) (a b : C.Obj) (f : (C.Hom a b).V) :
    ((C.dualNumbersReduce.map a b).comp (C.dualNumbersIncl.map a b)).f f = f := rfl

/-- Square-zero vanishing of infinitesimal products across dual-number bar balance:
if `m : H(M[η]/η² b)` and `f : H(Hom[η]/η² a b)` both reduce to `0` under `Hom.fst`, then
both sides of the dual-number coend balance relation vanish identically. -/
theorem dualNumbers_barPair_infinitesimal_vanishes (M : C.RightModule) (L : C.LeftModule)
    {a b : C.Obj} (m : (M.dualNumbers.obj b).H) (f : (C.dualNumbers.Hom a b).H)
    (x : (L.dualNumbers.obj a).H)
    (hm : (GComplex.Hom.fst (M.obj b) (M.obj b).etaShift).mapH m = 0)
    (hf : (GComplex.Hom.fst (C.Hom a b) (C.Hom a b).etaShift).mapH f = 0) :
    (barPair M.dualNumbers L.dualNumbers b).mapH₂ m
        ((L.dualNumbers.act a b).mapH₂ f x) = 0 ∧
    (barPair M.dualNumbers L.dualNumbers a).mapH₂
        ((M.dualNumbers.act a b).mapH₂ m f) x = 0 := by
  have hact : (M.dualNumbers.act a b).mapH₂ m f = 0 :=
    GComplex.Hom.dualNumbers₂_mapH₂_eq_zero (M.act a b) hm hf
  have hright : (barPair M.dualNumbers L.dualNumbers a).mapH₂
      ((M.dualNumbers.act a b).mapH₂ m f) x = 0 := by
    rw [hact, map_zero, LinearMap.zero_apply]
  exact ⟨(barPair_balance M.dualNumbers L.dualNumbers m f x).trans hright, hright⟩

/-- Lift an orthogonal partition `P` of `C` to an orthogonal partition of `C.dualNumbers`. -/
def orthogonalPartitionDualNumbers {ι : Type} (P : OrthogonalPartition C ι) :
    OrthogonalPartition C.dualNumbers ι where
  block := P.block
  orthog a b h := @instSubsingletonProd _ _ (P.orthog a b h) (P.orthog a b h)

/-- The dual-number bar complex splits orthogonally whenever `C` has an orthogonal partition. -/
def dualNumbersBarOrthogonalEquiv {ι : Type} (P : OrthogonalPartition C ι)
    (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M.dualNumbers L.dualNumbers).H ≃ₗ[k]
      ⨁ i : ι, (barTensor ((orthogonalPartitionDualNumbers P).restrictRight i M.dualNumbers)
        ((orthogonalPartitionDualNumbers P).restrictLeft i L.dualNumbers)).H :=
  barTensorOrthogonalCohomologyEquiv (orthogonalPartitionDualNumbers P)
    M.dualNumbers L.dualNumbers

end CommRingPart

/-! ### 4.3 Field-level sheet projectors, `ReadsVolume` involutions, and dual-number lifting -/

section FieldPart

variable {k : Type} [Field k] {C : DGCat k}

/-- The positive and negative sheet projectors sum to the identity (when `2 ≠ 0`). -/
theorem sheetProjector_add_complement {V : Type} [AddCommGroup V] [Module k V]
    (h₂ : (2 : k) ≠ 0) (u : Module.End k V) :
    sheetProjector u true + sheetProjector u false = 1 := by
  simp only [sheetProjector, ite_true, Bool.false_eq_true, ite_false, ← smul_add]
  have hsum : (1 + u) + (1 + -u) = (2 : k) • (1 : Module.End k V) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul, inv_mul_cancel₀ h₂, one_smul]

/-- For an involution `u` (`u * u = 1`), each sheet projector is idempotent (`p_χ^2 = p_χ`). -/
theorem sheetProjector_idempotent_of_sq_eq_one {V : Type} [AddCommGroup V] [Module k V]
    (h₂ : (2 : k) ≠ 0) (u : Module.End k V) (hu : u * u = 1) (χ : Bool) :
    sheetProjector u χ * sheetProjector u χ = sheetProjector u χ := by
  have hinv : (2 : k)⁻¹ * (2 : k)⁻¹ * (2 : k) = (2 : k)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h₂, mul_one]
  cases χ
  · simp only [sheetProjector, Bool.false_eq_true, ite_false, smul_mul_smul_comm]
    have hsq : (1 + -u) * (1 + -u) = (2 : k) • (1 + -u) := by
      calc (1 + -u) * (1 + -u) = 1 + -u + -u + u * u := by noncomm_ring
        _ = (2 : k) • (1 + -u) := by rw [hu, two_smul]; abel
    rw [hsq, smul_smul, hinv]
  · simp only [sheetProjector, ite_true, smul_mul_smul_comm]
    have hsq : (1 + u) * (1 + u) = (2 : k) • (1 + u) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hu, two_smul]
      abel
    rw [hsq, smul_smul, hinv]

/-- For an involution `u` (`u * u = 1`), the positive and negative sheet projectors are
mutually orthogonal (`p_+ p_- = 0` and `p_- p_+ = 0`). -/
theorem sheetProjector_orthogonal_of_sq_eq_one {V : Type} [AddCommGroup V] [Module k V]
    (u : Module.End k V) (hu : u * u = 1) :
    sheetProjector u true * sheetProjector u false = 0 ∧
    sheetProjector u false * sheetProjector u true = 0 := by
  constructor
  · simp only [sheetProjector, ite_true, Bool.false_eq_true, ite_false, smul_mul_smul_comm]
    have h0 : (1 + u) * (1 + -u) = 0 := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, hu]
      abel
    rw [h0, smul_zero]
  · simp only [sheetProjector, ite_true, Bool.false_eq_true, ite_false, smul_mul_smul_comm]
    have h0 : (1 + -u) * (1 + u) = 0 := by
      simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, hu]
      abel
    rw [h0, smul_zero]

/-- **Sheet-projector balance across the bar pairing (`SheetProjector` + `BarBalance`).**
For any endomorphism cohomology class `u : (C.Hom a a).H`, the right sheet projector on
`(M.obj a).H` and the left sheet projector on `(L.obj a).H` balance identically across
`(barPair M L a).mapH₂`. -/
theorem sheetProjector_barPair_balance (M : C.RightModule) (L : C.LeftModule)
    (a : C.Obj) (u : (C.Hom a a).H) (χ : Bool)
    (m : (M.obj a).H) (x : (L.obj a).H) :
    (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip u) χ m) x =
      (barPair M L a).mapH₂ m
        (sheetProjector ((L.act a a).mapH₂ u) χ x) := by
  have hbal := barPair_balance M L m u x
  cases χ
  · simp only [sheetProjector, Bool.false_eq_true, ite_false, LinearMap.smul_apply,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.neg_apply, LinearMap.flip_apply,
      map_smul, map_add, map_neg, hbal]
  · simp only [sheetProjector, ite_true, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, LinearMap.flip_apply, map_smul, map_add, hbal]

private theorem mapH₂_left_unit {A B : GComplex k} (μ : GComplex.Hom (A.tensor B) B)
    {e : A.V} (he : A.d e = 0) (h : ∀ x, μ.f (e ⊗ₜ[k] x) = x) (x : B.H) :
    μ.mapH₂ (A.cls e he) x = x := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [μ.mapH₂_cls]
  exact B.cls_congr _ _ (h x)

private theorem mapH₂_right_unit {A B : GComplex k} (μ : GComplex.Hom (A.tensor B) A)
    {e : B.V} (he : B.d e = 0) (h : ∀ x, μ.f (x ⊗ₜ[k] e) = x) (x : A.H) :
    μ.mapH₂ x (B.cls e he) = x := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls x
  rw [μ.mapH₂_cls]
  exact A.cls_congr _ _ (h x)

/-- Under `SectorSplitting.ReadsVolume`, the action of `u b` on `(R.Hom a b).H` is an
involution (`u² = 1`). -/
theorem readsVolume_hom_involution {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u)
    (a b : R.Obj) :
    (R.comp a b b).mapH₂ (u b) * (R.comp a b b).mapH₂ (u b) = 1 := by
  have hread (τ : Bool) (y : (R.Hom a b).H) :
      ((S.proj τ).map a b).mapH ((R.comp a b b).mapH₂ (u b) y) =
        (if τ then (1 : k) else -1) • ((S.proj τ).map a b).mapH y := by
    let F := S.proj τ
    rw [GComplex.Hom.mapH₂_natural _ _ (F.map b b) (F.map a b) (F.map a b)
      (fun g f => F.map_comp a b b f g), hu τ b]
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    exact mapH₂_left_unit _ _ ((S.alg τ).id_comp (F.obj a) (F.obj b)) _
  refine LinearMap.ext fun x => ?_
  apply (S.alg_split a b).1
  refine Prod.ext ?_ ?_
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread true, ite_true, one_smul]
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread false, Bool.false_eq_true, ite_false,
      smul_smul, neg_mul, one_mul, neg_neg, one_smul]

/-- Under `SectorSplitting.ReadsVolume`, the right action of `u a` on `(M.obj a).H` is an
involution (`u² = 1`). -/
theorem readsVolume_right_involution {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u)
    (a : R.Obj) :
    (M.act a a).mapH₂.flip (u a) * (M.act a a).mapH₂.flip (u a) = 1 := by
  have hread (τ : Bool) (y : (M.obj a).H) :
      ((S.toRight τ).app a).mapH ((M.act a a).mapH₂.flip (u a) y) =
        (if τ then (1 : k) else -1) • ((S.toRight τ).app a).mapH y := by
    let F := S.proj τ
    let f := (S.toRight τ).app a
    rw [LinearMap.flip_apply, GComplex.Hom.mapH₂_natural _ _ f (F.map a a) f
      (fun z g => (S.toRight τ).app_actR a a g z), hu τ a]
    simp only [map_smul]
    congr 1
    exact mapH₂_right_unit _ _ ((S.right τ).act_id (F.obj a)) _
  refine LinearMap.ext fun x => ?_
  apply (S.right_split a).1
  refine Prod.ext ?_ ?_
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread true, ite_true, one_smul]
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread false, Bool.false_eq_true, ite_false,
      smul_smul, neg_mul, one_mul, neg_neg, one_smul]

/-- Under `SectorSplitting.ReadsVolume`, the left action of `u a` on `(L.obj a).H` is an
involution (`u² = 1`). -/
theorem readsVolume_left_involution {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u)
    (a : R.Obj) :
    (L.act a a).mapH₂ (u a) * (L.act a a).mapH₂ (u a) = 1 := by
  have hread (τ : Bool) (y : (L.obj a).H) :
      ((S.toLeft τ).app a).mapH ((L.act a a).mapH₂ (u a) y) =
        (if τ then (1 : k) else -1) • ((S.toLeft τ).app a).mapH y := by
    let F := S.proj τ
    let f := (S.toLeft τ).app a
    rw [GComplex.Hom.mapH₂_natural _ _ (F.map a a) f f
      (fun g z => (S.toLeft τ).app_actL a a g z), hu τ a]
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    exact mapH₂_left_unit _ _ ((S.left τ).id_act (F.obj a)) _
  refine LinearMap.ext fun x => ?_
  apply (S.left_split a).1
  refine Prod.ext ?_ ?_
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread true, ite_true, one_smul]
  · simp only [mul_apply_eq_comp, one_apply_eq_self, hread false, Bool.false_eq_true, ite_false,
      smul_smul, neg_mul, one_mul, neg_neg, one_smul]

/-- **Cross-sector vanishing under the bar pairing (`SheetProjector` + `BarBalance`).**
Under `SectorSplitting.ReadsVolume`, pairing a positive-sector right class with a
negative-sector left class (or vice versa) gives zero in `(barTensor M L).H`. -/
theorem sectorSplitting_barPair_cross_vanishes {R : DGCat k} {M : R.RightModule}
    {L : R.LeftModule} (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H)
    (hu : S.ReadsVolume u) (a : R.Obj) (m : (M.obj a).H) (x : (L.obj a).H) :
    (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) true m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) false x) = 0 ∧
    (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) false m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) true x) = 0 := by
  have horth := sheetProjector_orthogonal_of_sq_eq_one ((L.act a a).mapH₂ (u a))
    (readsVolume_left_involution S u hu a)
  constructor
  · rw [sheetProjector_barPair_balance M L a (u a) true m,
      ← mul_apply_eq_comp, horth.1, LinearMap.zero_apply, map_zero]
  · rw [sheetProjector_barPair_balance M L a (u a) false m,
      ← mul_apply_eq_comp, horth.2, LinearMap.zero_apply, map_zero]

/-- **Sector decomposition of `barPair.mapH₂`**: when `2 ≠ 0` and `S.ReadsVolume u`, any
length-zero bar pairing splits as the sum of its positive-sector and negative-sector pairings. -/
theorem sectorSplitting_barPair_decomp {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u)
    (h₂ : (2 : k) ≠ 0) (a : R.Obj) (m : (M.obj a).H) (x : (L.obj a).H) :
    (barPair M L a).mapH₂ m x =
      (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) true m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) true x) +
      (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) false m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) false x) := by
  have hm : m = sheetProjector ((M.act a a).mapH₂.flip (u a)) true m +
      sheetProjector ((M.act a a).mapH₂.flip (u a)) false m := by
    have h := LinearMap.congr_fun (sheetProjector_add_complement h₂
      ((M.act a a).mapH₂.flip (u a))) m
    simpa only [LinearMap.add_apply, one_apply_eq_self] using h.symm
  have hx : x = sheetProjector ((L.act a a).mapH₂ (u a)) true x +
      sheetProjector ((L.act a a).mapH₂ (u a)) false x := by
    have h := LinearMap.congr_fun (sheetProjector_add_complement h₂
      ((L.act a a).mapH₂ (u a))) x
    simpa only [LinearMap.add_apply, one_apply_eq_self] using h.symm
  have hcross := sectorSplitting_barPair_cross_vanishes S u hu a m x
  conv_lhs => rw [hm, hx]
  simp only [map_add, LinearMap.add_apply, hcross.1, hcross.2, add_zero, zero_add]

/-- Extend a `JointlyQuasiIso` pair of chain maps to their split dual-number extensions. -/
theorem jointlyQuasiIso_dualNumbers {A B E : GComplex k}
    {f : GComplex.Hom A B} {g : GComplex.Hom A E}
    (h : GComplex.JointlyQuasiIso f g) :
    GComplex.JointlyQuasiIso f.dualNumbers g.dualNumbers := by
  let eA := GComplex.dualNumbersCohomology A
  let eB := GComplex.dualNumbersCohomology B
  let eE := GComplex.dualNumbersCohomology E
  have hf1 (ξ : A.dualNumbers.H) : (eB (f.dualNumbers.mapH ξ)).1 = f.mapH (eA ξ).1 := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := GComplex.exists_cls ξ; rfl
  have hf2 (ξ : A.dualNumbers.H) : (eB (f.dualNumbers.mapH ξ)).2 = f.mapH (eA ξ).2 := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := GComplex.exists_cls ξ; rfl
  have hg1 (ξ : A.dualNumbers.H) : (eE (g.dualNumbers.mapH ξ)).1 = g.mapH (eA ξ).1 := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := GComplex.exists_cls ξ; rfl
  have hg2 (ξ : A.dualNumbers.H) : (eE (g.dualNumbers.mapH ξ)).2 = g.mapH (eA ξ).2 := by
    obtain ⟨⟨x, y⟩, _, rfl⟩ := GComplex.exists_cls ξ; rfl
  constructor
  · intro ξ₁ ξ₂ he
    have hfEq : f.dualNumbers.mapH ξ₁ = f.dualNumbers.mapH ξ₂ := congrArg Prod.fst he
    have hgEq : g.dualNumbers.mapH ξ₁ = g.dualNumbers.mapH ξ₂ := congrArg Prod.snd he
    apply eA.injective
    refine Prod.ext ?_ ?_
    · exact h.1 (Prod.ext
        ((hf1 ξ₁).symm.trans ((congrArg (fun z => (eB z).1) hfEq).trans (hf1 ξ₂)))
        ((hg1 ξ₁).symm.trans ((congrArg (fun z => (eE z).1) hgEq).trans (hg1 ξ₂))))
    · exact h.1 (Prod.ext
        ((hf2 ξ₁).symm.trans ((congrArg (fun z => (eB z).2) hfEq).trans (hf2 ξ₂)))
        ((hg2 ξ₁).symm.trans ((congrArg (fun z => (eE z).2) hgEq).trans (hg2 ξ₂))))
  · rintro ⟨ηB, ηE⟩
    obtain ⟨a₁, ha₁⟩ := h.2 ((eB ηB).1, (eE ηE).1)
    obtain ⟨a₂, ha₂⟩ := h.2 ((eB ηB).2, (eE ηE).2)
    let ξ : A.dualNumbers.H := eA.symm (a₁, a₂)
    have hξ1 : (eA ξ).1 = a₁ := congrArg Prod.fst (eA.apply_symm_apply (a₁, a₂))
    have hξ2 : (eA ξ).2 = a₂ := congrArg Prod.snd (eA.apply_symm_apply (a₁, a₂))
    refine ⟨ξ, Prod.ext ?_ ?_⟩
    · apply eB.injective
      exact Prod.ext ((hf1 ξ).trans (hξ1.symm ▸ congrArg Prod.fst ha₁))
        ((hf2 ξ).trans (hξ2.symm ▸ congrArg Prod.fst ha₂))
    · apply eE.injective
      exact Prod.ext ((hg1 ξ).trans (hξ1.symm ▸ congrArg Prod.snd ha₁))
        ((hg2 ξ).trans (hξ2.symm ▸ congrArg Prod.snd ha₂))

/-- Lift a `SectorSplitting R M L` to the split dual-number extension
`R.dualNumbers`, `M.dualNumbers`, `L.dualNumbers`. -/
def sectorSplittingDualNumbers {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) :
    SectorSplitting R.dualNumbers M.dualNumbers L.dualNumbers where
  alg χ := (S.alg χ).dualNumbers
  proj χ := (S.proj χ).dualNumbers
  proj_surj χ := S.proj_surj χ
  alg_split a b := jointlyQuasiIso_dualNumbers (S.alg_split a b)
  right χ := (S.right χ).dualNumbers
  left χ := (S.left χ).dualNumbers
  toRight χ :=
    { app := fun a => ((S.toRight χ).app a).dualNumbers
      natural := fun a b f x =>
        GComplex.Hom.dualNumbers₂_natural _ _ ((S.toRight χ).app b) ((S.proj χ).map a b)
          ((S.toRight χ).app a) (fun z g => (S.toRight χ).natural a b g z) x f }
  toLeft χ :=
    { app := fun a => ((S.toLeft χ).app a).dualNumbers
      natural := fun a b f x =>
        GComplex.Hom.dualNumbers₂_natural _ _ ((S.proj χ).map a b) ((S.toLeft χ).app a)
          ((S.toLeft χ).app b) (fun g z => (S.toLeft χ).natural a b g z) f x }
  right_split c := jointlyQuasiIso_dualNumbers (S.right_split c)
  left_split c := jointlyQuasiIso_dualNumbers (S.left_split c)

/-- Lifting normalized volume classes along `R.dualNumbersIncl` preserves `ReadsVolume`
for `sectorSplittingDualNumbers S`. -/
theorem readsVolume_dualNumbers {R : DGCat k} {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) (hu : S.ReadsVolume u) :
    (sectorSplittingDualNumbers S).ReadsVolume
      (fun a => (R.dualNumbersIncl.map a a).mapH (u a)) := by
  intro χ a
  change (((S.proj χ).map a a).dualNumbers).mapH
      ((GComplex.Hom.inl (R.Hom a a) (R.Hom a a).etaShift).mapH (u a)) =
    (if χ then (1 : k) else -1) •
      ((S.alg χ).Hom ((S.proj χ).obj a) ((S.proj χ).obj a)).dualNumbers.cls
        ((S.alg χ).id ((S.proj χ).obj a), 0) _
  have hcomm :
      (((S.proj χ).map a a).dualNumbers).mapH
          ((GComplex.Hom.inl (R.Hom a a) (R.Hom a a).etaShift).mapH (u a)) =
        (GComplex.Hom.inl _ _).mapH (((S.proj χ).map a a).mapH (u a)) := by
    obtain ⟨v, hv, hcls⟩ := GComplex.exists_cls (u a)
    rw [← hcls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
      GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (Prod.ext rfl (map_zero ((S.proj χ).map a a).f))
  rw [hcomm, hu χ a, map_smul]
  rfl

/-- Over a field `k`, extending an objectwise quasi-isomorphism `φ : L → L'` to `C.dualNumbers`
produces a quasi-isomorphism on `barTensor M.dualNumbers -`. -/
theorem dualNumbers_barMap_quasiIso (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (hφ : ∀ c, (φ.app c).QuasiIso) :
    (barMap M.dualNumbers φ.dualNumbers).QuasiIso :=
  barMap_quasiIso M.dualNumbers φ.dualNumbers
    (fun c => (dualNumbers_hom_quasiIso_iff (φ.app c)).mpr (hφ c))

/-! ### 4.4 Bundled Section 4 Package -/

/-- Bundled Section 4 interface unifying `BarBalance`, `BankDifferential`, `SheetProjector`, and
`DualNumbers` for a `SectorSplitting R M L` with normalized volume classes `u` over a field `k`
with `2 ≠ 0`. -/
structure BarBalanceProjectorDualNumbersPackage {R : DGCat k}
    {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H) where
  /-- `2 ≠ 0` in the base field. -/
  two_ne_zero : (2 : k) ≠ 0
  /-- Sector projections read `u` as `±1`. -/
  readsVol : S.ReadsVolume u
  /-- Coend bar balance at all objects and classes. -/
  balance : ∀ {a b : R.Obj} (m : (M.obj b).H) (f : (R.Hom a b).H) (x : (L.obj a).H),
    (barPair M L b).mapH₂ m ((L.act a b).mapH₂ f x) =
      (barPair M L a).mapH₂ ((M.act a b).mapH₂ m f) x
  /-- Nonclosed bank differential formula for crossing words. -/
  bankDiff : ∀ {a b : R.Obj} (m : (M.obj b).V) (f : (R.Hom a b).V) (x : (L.obj a).V),
    (barTensor M L).d (crossingWord M L m f x) =
      ((barPair M L b).f (m ⊗ₜ[k] L.actL a b f x) -
        (barPair M L a).f (M.actR a b m f ⊗ₜ[k] x)) -
      crossingWord M L ((M.obj b).d m) f x -
      crossingWord M L ((M.obj b).sgn m) ((R.Hom a b).d f) x -
      crossingWord M L ((M.obj b).sgn m) ((R.Hom a b).sgn f) ((L.obj a).d x)
  /-- Sheet-projector balance across `barPair`. -/
  projectorBalance : ∀ (a : R.Obj) (χ : Bool) (m : (M.obj a).H) (x : (L.obj a).H),
    (barPair M L a).mapH₂ (sheetProjector ((M.act a a).mapH₂.flip (u a)) χ m) x =
      (barPair M L a).mapH₂ m (sheetProjector ((L.act a a).mapH₂ (u a)) χ x)
  /-- Sector decomposition of the length-zero bar pairing. -/
  pairingDecomp : ∀ (a : R.Obj) (m : (M.obj a).H) (x : (L.obj a).H),
    (barPair M L a).mapH₂ m x =
      (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) true m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) true x) +
      (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) false m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) false x)
  /-- Cross-sector vanishing under `barPair`. -/
  crossVanish : ∀ (a : R.Obj) (m : (M.obj a).H) (x : (L.obj a).H),
    (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) true m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) false x) = 0 ∧
    (barPair M L a).mapH₂
        (sheetProjector ((M.act a a).mapH₂.flip (u a)) false m)
        (sheetProjector ((L.act a a).mapH₂ (u a)) true x) = 0
  /-- Lifted dual-number sector splitting. -/
  dualSplitting : SectorSplitting R.dualNumbers M.dualNumbers L.dualNumbers
  /-- Lifted `ReadsVolume` on `dualSplitting`. -/
  dualReadsVol : dualSplitting.ReadsVolume
    (fun a => (R.dualNumbersIncl.map a a).mapH (u a))
  /-- Square-zero vanishing of infinitesimal bar pairings on the dual-number extension. -/
  infinitesimalVanish : ∀ {a b : R.Obj}
    (m : (M.dualNumbers.obj b).H) (f : (R.dualNumbers.Hom a b).H)
    (x : (L.dualNumbers.obj a).H),
    (GComplex.Hom.fst (M.obj b) (M.obj b).etaShift).mapH m = 0 →
    (GComplex.Hom.fst (R.Hom a b) (R.Hom a b).etaShift).mapH f = 0 →
    (barPair M.dualNumbers L.dualNumbers b).mapH₂ m
        ((L.dualNumbers.act a b).mapH₂ f x) = 0 ∧
    (barPair M.dualNumbers L.dualNumbers a).mapH₂
        ((M.dualNumbers.act a b).mapH₂ m f) x = 0

/-- Canonical constructor for `BarBalanceProjectorDualNumbersPackage`. -/
def mkBarBalanceProjectorDualNumbersPackage {R : DGCat k}
    {M : R.RightModule} {L : R.LeftModule}
    (S : SectorSplitting R M L) (u : ∀ a, (R.Hom a a).H)
    (h₂ : (2 : k) ≠ 0) (hu : S.ReadsVolume u) :
    BarBalanceProjectorDualNumbersPackage S u where
  two_ne_zero := h₂
  readsVol := hu
  balance := barPair_balance M L
  bankDiff := crossingWord_d M L
  projectorBalance := fun a χ m x => sheetProjector_barPair_balance M L a (u a) χ m x
  pairingDecomp := sectorSplitting_barPair_decomp S u hu h₂
  crossVanish := sectorSplitting_barPair_cross_vanishes S u hu
  dualSplitting := sectorSplittingDualNumbers S
  dualReadsVol := readsVolume_dualNumbers S u hu
  infinitesimalVanish := fun m f x hm hf =>
    dualNumbers_barPair_infinitesimal_vanishes M L m f x hm hf

end FieldPart

end BarBalanceProjectorDualNumbers

/-! ## Section 5: Master DGCat Bar-Acyclic Splitting & Balance Assembly -/

section MasterAssembly

variable {k : Type} [Field k] {C : DGCat k}

/-- Top-level bundled assembly uniting all fifteen `DGCat` bar/splitting/balance leaves for a
dg category `C` equipped with an orthogonal partition `P`, a sector splitting `S` with
normalized volume classes `u`, module maps `ψ : M → M'` and `φ : L → L'`, and a pointed
element `(a, x)` of `L`. -/
structure DGCatBarAcyclicSplittingMasterPackage {ι : Type}
    (P : OrthogonalPartition C ι) {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L')
    (S : SectorSplitting C M L) (u : ∀ c, (C.Hom c c).H)
    (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) where
  /-- Section 1 package: two-sided bar functoriality, length filtration, coherent & higher maps. -/
  twoSidedPkg : TwoSidedBarCoherentPackage ψ φ
  /-- Section 2 package: bar support, bar cones, and acyclicity transfer. -/
  coneAcyclicPkg : BarConeAcyclicSupportPackage M φ
  /-- Section 3 package: pointed-module homotopy, orthogonal splitting, and dg Yoneda. -/
  yonedaOrthogonalPkg : PointedYonedaOrthogonalPackage P M L a x hx hdeg
  /-- Section 4 package: bar balance, bank differential, sheet projectors, and dual numbers. -/
  balanceDualPkg : BarBalanceProjectorDualNumbersPackage S u

/-- Canonical constructor for `DGCatBarAcyclicSplittingMasterPackage`. -/
def mkDGCatBarAcyclicSplittingMasterPackage {ι : Type}
    (P : OrthogonalPartition C ι) {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L')
    (S : SectorSplitting C M L) (u : ∀ c, (C.Hom c c).H)
    (h₂ : (2 : k) ≠ 0) (hu : S.ReadsVolume u)
    (a : C.Obj) (x : (L.obj a).V) (hx : (L.obj a).d x = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) :
    DGCatBarAcyclicSplittingMasterPackage P ψ φ S u a x hx hdeg where
  twoSidedPkg := mkTwoSidedBarCoherentPackage ψ φ
  coneAcyclicPkg := mkBarConeAcyclicSupportPackage M φ
  yonedaOrthogonalPkg := mkPointedYonedaOrthogonalPackage P M L a x hx hdeg
  balanceDualPkg := mkBarBalanceProjectorDualNumbersPackage S u h₂ hu

/-- **Master Theorem 1 (Two-Sided Bar Bifunctoriality, Length Filtration, Coherent & Higher
Realization).**
Unites `BarMap`, `BarMapRight`, `BarLength`, `BarMapCoherent`, and `BarHigher`: delivers
simultaneously the interchange law for `barBimap`, length-filtration preservation and exact
top-layer actions, end-difference local nilpotence when right and left endomorphisms agree
layerwise on cohomology, strict-to-coherent chain isomorphisms and column embeddings, and
arity-zero higher endpoint realization descending functorially to reduced chains. -/
theorem master_bifunctorial_bar_length_coherent_higher
    {R : Type} [CommRing R] {D : DGCat R}
    {M M' : D.RightModule} {L L' L'' : D.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (φ₂ : L'.Hom L'')
    (eR : M.Hom M) (eL : L.Hom L)
    (htop : ∀ n,
      (barTopMap M L (barMapRight eR L) (barMapRight_preservesLength eR L) n).mapH =
      (barTopMap M L (barMap M eL) (barMap_preservesLength M eL) n).mapH)
    (c : D.Obj) :
    (∀ x, (barBimap ψ φ).f x = ((barMap M' φ).comp (barMapRight ψ L)).f x) ∧
    (∀ n x, x ∈ barLength M L n → (barBimap ψ φ).f x ∈ barLength M' L' n) ∧
    (∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n →
      (((barMapRight eR L).mapH - (barMap M eL).mapH) ^ (n + 1)) ξ = 0) ∧
    (∀ ξ : (barTensor M L).H, ∃ N : ℕ,
      (((barMapRight eR L).mapH - (barMap M eL).mapH) ^ N) ξ = 0) ∧
    ((strictBimap ψ φ).chainMap.f = (barBimap ψ φ).f ∧
      Nonempty (ChainIso (CoherentBar.strict M L).complex (barTensor M L))) ∧
    (∀ n, BarHigher.entry (higherOfLeftHom φ) n n c = mapT false (fun d => (φ.app d).f) n c) ∧
    (BarHigher.normalizedRealize (higherOfLeftHom (leftModuleComp φ₂ φ))
        (higherOfLeftHom_normalized (leftModuleComp φ₂ φ)) c =
      BarHigher.normalizedRealize (higherOfLeftHom φ₂) (higherOfLeftHom_normalized φ₂) c ∘ₗ
        BarHigher.normalizedRealize (higherOfLeftHom φ) (higherOfLeftHom_normalized φ) c) :=
  ⟨barBimap_eq_swap ψ φ,
   fun n _ hx => barBimap_mem_barLength ψ φ n hx,
   fun n ξ hξ => barMapRight_sub_barMap_pow_kills eR eL htop n ξ hξ,
   end_difference_locallyNilpotent M L (barMapRight eR L) (barMap M eL)
     (barMapRight_preservesLength eR L) (barMap_preservesLength M eL) htop,
   ⟨strictBimap_f ψ φ, ⟨strictComplexChainIso M L⟩⟩,
   fun n => higherOfLeftHom_entry_diag φ n c,
   higherOfLeftHom_normalizedRealize_comp φ₂ φ c⟩

/-- **Master Theorem 2 (Bar-Cone Exactness, Acyclicity Transfer & Support Descent).**
Unites `BarSupport`, `BarCone`, `BarAcyclic`, `BarLength`, `BarMap`, and `BarMapRight`:
delivers the exact equivalence between cone acyclicity and `barMap` quasi-isomorphism over any
commutative ring, two-out-of-three cone acyclicity, bigraded cone exactness isomorphisms,
two-sided field quasi-isomorphism invariance, support preservation across acyclic cones, and
support vanishing from contractions or second-page shortening. -/
theorem master_bar_cone_acyclicity_support_transfer
    {M M' : C.RightModule} {L L' : C.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L') (h q : ℤ) :
    ((barTensor M (LeftModule.cone φ)).Acyclic ↔ (barMap M φ).QuasiIso) ∧
    (((barTensor M L).Acyclic → (barTensor M L').Acyclic →
        (barTensor M (LeftModule.cone φ)).Acyclic) ∧
     ((barTensor M L).Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
        (barTensor M L').Acyclic) ∧
     ((barTensor M L').Acyclic → (barTensor M (LeftModule.cone φ)).Acyclic →
        (barTensor M L).Acyclic)) ∧
    ((barTensor M (LeftModule.cone φ)).Hdeg (h - 1) q = ⊥ →
      (barTensor M (LeftModule.cone φ)).Hdeg h q = ⊥ →
      Nonempty ((barTensor M L).Hdeg h q ≃ₗ[k] (barTensor M L').Hdeg h q)) ∧
    ((∀ c, (ψ.app c).QuasiIso) → (∀ c, (φ.app c).QuasiIso) → (barBimap ψ φ).QuasiIso) ∧
    ((barTensor M (LeftModule.cone φ)).Acyclic →
      Module.support k (barTensor M L).H = Module.support k (barTensor M L').H) ∧
    ((∀ c, (L.obj c).Acyclic) → ∀ p : PrimeSpectrum k, p ∉ Module.support k (barTensor M L).H) ∧
    ((∀ c, (M.obj c).Acyclic) → ∀ p : PrimeSpectrum k, p ∉ Module.support k (barTensor M L).H) :=
  ⟨barCone_acyclic_iff_barMap_quasiIso M φ,
   barTensor_acyclic_two_of_three_cone M φ,
   fun h1 h2 => ⟨barConeHdegEquiv M φ h1 h2⟩,
   barBimap_quasiIso ψ φ,
   bar_support_eq_of_acyclic_cone M φ,
   fun hL p => notMem_support_of_acyclic (barTensor_acyclic M L hL) p,
   fun hM p => notMem_support_of_acyclic (barTensor_acyclic_right M L hM) p⟩

/-- **Master Theorem 3 (Pointed Homotopy, Orthogonal Splitting & DG Yoneda Collapse).**
Unites `PointedModuleHomotopy`, `OrthogonalSplitting`, `Yoneda`, `BarMap`, `BarMapRight`, and
`BarAcyclic`: establishes the natural bigraded dg Yoneda equivalence, factorization and
cohomology-class invariance of pointed pairings `barPairWith` and `barMap (ofElement)`,
orthogonal splitting of chains, cohomology, bidegrees, acyclicity, `CohGE`, and left/right/bimap
bar quasi-isomorphisms, and block-diagonal collapse of representable bar constructions. -/
theorem master_yoneda_pointed_orthogonal_splitting
    {R : Type} [CommRing R] {D : DGCat R} {ι : Type}
    (P : OrthogonalPartition D ι)
    {M M' : D.RightModule} {L L' : D.LeftModule}
    (ψ : M.Hom M') (φ : L.Hom L')
    (a : D.Obj) {x x' : (L.obj a).V}
    (hx : (L.obj a).d x = 0) (hx' : (L.obj a).d x' = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) (hdeg' : x' ∈ (L.obj a).deg 0 0)
    (n h q : ℤ) :
    Nonempty ((M.obj a).Hdeg h q ≃ₗ[R] (barTensor M (D.yoneda a)).Hdeg h q) ∧
    ((barMapRight ψ (D.yoneda a)).QuasiIso ↔ (ψ.app a).QuasiIso) ∧
    ((L.obj a).cls x hx = (L.obj a).cls x' hx' →
      (barPairWith M L a x hx hdeg).mapH = (barPairWith M L a x' hx' hdeg').mapH) ∧
    ((barPairWith M L a x hx hdeg).QuasiIso ↔
      (barTensor M (LeftModule.cone (L.ofElement a x hx hdeg))).Acyclic) ∧
    Nonempty ((barTensor M L).Hdeg h q ≃ₗ[R]
      ⨁ i : ι, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Hdeg h q) ∧
    ((barTensor M L).Acyclic ↔
      ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).Acyclic) ∧
    ((barTensor M L).CohGE n ↔
      ∀ i, (barTensor (P.restrictRight i M) (P.restrictLeft i L)).CohGE n) ∧
    ((barMap M φ).QuasiIso ↔
      ∀ i, (barMap (P.restrictRight i M) (restrictLeftHom P i φ)).QuasiIso) ∧
    ((barBimap ψ φ).QuasiIso ↔
      ∀ i, (barBimap (restrictRightHom P i ψ) (restrictLeftHom P i φ)).QuasiIso) ∧
    Nonempty ((M.obj a).H ≃ₗ[R]
      (barTensor (P.restrictRight (P.block a) M)
        (P.restrictLeft (P.block a) (D.yoneda a))).H) := by
  have htfae := barPairWith_quasiIso_tfae M L a x hx hdeg
  exact ⟨⟨yonedaHdegEquiv M a h q⟩,
    barMapRight_yoneda_quasiIso_iff ψ a,
    fun hcls => barPairWith_mapH_eq_of_cls_eq M L a hx hx' hdeg hdeg' hcls,
    htfae.1.trans htfae.2,
    ⟨barTensorOrthogonalHdegEquiv P M L h q⟩,
    barTensorOrthogonal_acyclic_iff P M L,
    barTensorOrthogonal_cohGE_iff P M L n,
    barMap_orthogonal_quasiIso_iff P M φ,
    barBimap_orthogonal_quasiIso_iff P ψ φ,
    ⟨orthogonalYonedaBlockEquiv P M a⟩⟩

/-- **Master Theorem 4 (Coend Balance, Bank Differential, Sheet Projectors & Dual-Number
Lifting).**
Unites `BarBalance`, `BankDifferential`, `SheetProjector`, `DualNumbers`, `OrthogonalSplitting`,
`BarAcyclic`, and `Yoneda` inside a single `DGCatBarAcyclicSplittingMasterPackage`: delivers
simultaneously Yoneda evaluation of `barPair.mapH₂`, orthogonal vanishing of cross-block
crossing words, `ReadsVolume` involution and orthogonal complementary sheet-projector
decomposition of `barPair.mapH₂` with cross-sector vanishing, dual-number lifting of both the
orthogonal partition and the sector splitting with `ReadsVolume`, and square-zero vanishing of
infinitesimal dual-number pairings. -/
theorem master_balance_bank_projector_dualNumbers {ι : Type}
    {P : OrthogonalPartition C ι} {M M' : C.RightModule} {L L' : C.LeftModule}
    {ψ : M.Hom M'} {φ : L.Hom L'}
    {S : SectorSplitting C M L} {u : ∀ c, (C.Hom c c).H}
    {a : C.Obj} {x : (L.obj a).V} {hx : (L.obj a).d x = 0}
    {hdeg : x ∈ (L.obj a).deg 0 0}
    (Q : DGCatBarAcyclicSplittingMasterPackage P ψ φ S u a x hx hdeg)
    (b : C.Obj) (h q : ℤ) :
    (∀ (m : (M.obj b).H) (f : (C.Hom a b).H),
      (yonedaAug M a).mapH ((barPair M (C.yoneda a) b).mapH₂ m f) = (M.act a b).mapH₂ m f) ∧
    (P.block a ≠ P.block b →
      ∀ (m : (M.obj b).V) (f : (C.Hom a b).V) (y : (L.obj a).V),
        crossingWord M L m f y = 0) ∧
    (sheetProjector ((L.act a a).mapH₂ (u a)) true +
        sheetProjector ((L.act a a).mapH₂ (u a)) false = 1 ∧
      sheetProjector ((L.act a a).mapH₂ (u a)) true *
        sheetProjector ((L.act a a).mapH₂ (u a)) false = 0) ∧
    (∀ (m : (M.obj a).H) (y : (L.obj a).H),
      (barPair M L a).mapH₂ m y =
        (barPair M L a).mapH₂
          (sheetProjector ((M.act a a).mapH₂.flip (u a)) true m)
          (sheetProjector ((L.act a a).mapH₂ (u a)) true y) +
        (barPair M L a).mapH₂
          (sheetProjector ((M.act a a).mapH₂.flip (u a)) false m)
          (sheetProjector ((L.act a a).mapH₂ (u a)) false y)) ∧
    Nonempty ((M.obj a).dualNumbers.Hdeg h q ≃ₗ[k]
      (M.obj a).Hdeg h q × (M.obj a).Hdeg (h - 2) (q + 2)) ∧
    Nonempty ((barTensor M.dualNumbers L.dualNumbers).H ≃ₗ[k]
      ⨁ i : ι, (barTensor ((orthogonalPartitionDualNumbers P).restrictRight i M.dualNumbers)
        ((orthogonalPartitionDualNumbers P).restrictLeft i L.dualNumbers)).H) ∧
    Q.balanceDualPkg.dualSplitting.ReadsVolume
      (fun c => (C.dualNumbersIncl.map c c).mapH (u c)) ∧
    ((∀ c, (φ.app c).QuasiIso) → (barMap M.dualNumbers φ.dualNumbers).QuasiIso) := by
  have hinv := readsVolume_left_involution S u Q.balanceDualPkg.readsVol a
  exact ⟨fun m f => yonedaAug_barPair_mapH₂ M a b m f,
    fun hne m f y => crossingWord_eq_zero_of_ne_block P M L hne m f y,
    ⟨sheetProjector_add_complement Q.balanceDualPkg.two_ne_zero _,
     (sheetProjector_orthogonal_of_sq_eq_one _ hinv).1⟩,
    Q.balanceDualPkg.pairingDecomp a,
    ⟨dualNumbersHdegEquiv (M.obj a) h q⟩,
    ⟨dualNumbersBarOrthogonalEquiv P M L⟩,
    Q.balanceDualPkg.dualReadsVol,
    dualNumbers_barMap_quasiIso M φ⟩

end MasterAssembly

end ExoticS4.DGCat.DGCatBarAcyclicSplittingAssembly
