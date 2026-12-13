module

public import ExoticS4.Paper.PageEstimate.Geometry
public import ExoticS4.Paper.PageEstimate.Support
public import ExoticS4.Paper.PageEstimate.TestSupport
public import ExoticS4.Paper.PageEstimate.UpperTruncation
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration
public import ExoticS4.Lib.Homological.DGCat.RestrictionBound
public import ExoticS4.Lib.Homological.DGCat.WidthCounit

/-! # Tested support of the placed four-holed pages -/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The good upper truncations exhaust the original right dg module
(X l.6880–6884). Taking the tested filtration supplies the chain cover and
cohomology convergence of the bars with the left module held fixed. -/
def RightModule.upperTruncationFiltration (M : C.RightModule)
    (hC : C.NonpositiveHomological) : M.Filtration where
  stage n := M.upperTruncation hC n
  next n := M.upperTruncationMap hC (by omega)
  incl n := M.upperTruncationIncl hC n
  incl_next _ _ _ := rfl
  incl_injective _ _ := Subtype.val_injective
  cover a x := by
    obtain ⟨n, hn⟩ := (M.obj a).upperTruncation_exhaustive x
    exact ⟨n, ⟨x, hn⟩, rfl⟩

/-- Restricting the two coefficients along the same-object nonpositive model
preserves the tested diagonal bound (X l.6877–6885). -/
theorem nonpositiveModel_test_cohGE_iff (hC : ∀ a b, (C.Hom a b).CohHLE 0)
    (T : C.RightModule) (L : C.LeftModule) (d : ℤ) :
    (barTensor (C.nonpositiveModelIncl.restrictRight T)
      (C.nonpositiveModelIncl.restrictLeft L)).CohGE d ↔ (barTensor T L).CohGE d := by
  let J := C.nonpositiveModelIncl
  let f := barMap T (J.relativeAug L)
  have hf : f.QuasiIso := barMap_quasiIso T _ fun a =>
    J.relativeAugApp_quasiIso_of_isQuasiFullyFaithful
      (C.nonpositiveModelIncl_quasiFullyFaithful hC) L a
  exact (J.derivedChangeOfRings_cohGE_iff T (J.restrictLeft L) d).symm.trans
    ⟨GComplex.CohGE.of_surjective f hf.2, GComplex.CohGE.of_injective f hf.1⟩

private theorem Hdeg_eq_bot_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (h q : ℤ) : A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  constructor
  · intro hA
    rw [eq_bot_iff]
    intro η hη
    obtain ⟨ξ, rfl⟩ := hφ.2 η
    have hproj : A.HProj (h, q) ξ = 0 := by
      have hm := A.HProj_mem (h, q) ξ
      rw [hA, Submodule.mem_bot] at hm
      exact hm
    obtain ⟨y, hy, hydeg, hyeq⟩ := B.exists_cls_of_mem_Hdeg hη
    have hBproj : B.HProj (h, q) (φ.mapH ξ) = φ.mapH ξ := by
      rw [← hyeq, B.HProj_cls]
      exact B.cls_congr _ hy (B.proj_of_mem (h, q) hydeg)
    rw [Submodule.mem_bot, ← hBproj, ← φ.mapH_HProj (h, q) ξ, hproj, map_zero]
  · intro hB
    rw [eq_bot_iff]
    intro ξ hξ
    have hm := φ.mapH_mem_Hdeg hξ
    rw [hB, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact hφ.1 (hm.trans (map_zero φ.mapH).symm)

/-- Right-handed derived change of rings preserves and reflects vanishing in every bidegree
(X l.6877–6885). -/
theorem DGFunctor.derivedChangeOfRingsRight_Hdeg_eq_bot_iff {D : DGCat k} (F : DGFunctor C D)
    (T : C.RightModule) (P : D.LeftModule) (h q : ℤ) :
    (barTensor (F.induceRight T) P).Hdeg h q = ⊥ ↔
      (barTensor T (F.restrictLeft P)).Hdeg h q = ⊥ := by
  let Q := (Strict.Bimodule.diagonal D).restrictTarget F
  let reassoc : GComplex.Hom (barTensor (F.induceRight T) P) (barTensor T (Q.tensorLeft P)) :=
    Strict.Bimodule.barAssocInv P.asBimodule Q T.asBimodule () ()
  have hReassoc : reassoc.QuasiIso :=
    Strict.Bimodule.barAssocInv_quasiIso P.asBimodule Q T.asBimodule () ()
  let aug := barMap T (F.tensorLeftAug P)
  have hAug : aug.QuasiIso :=
    barMap_quasiIso T (F.tensorLeftAug P) fun a => coyonedaAug_quasiIso P (F.obj a)
  exact (Hdeg_eq_bot_iff_of_quasiIso reassoc hReassoc h q).trans
    (Hdeg_eq_bot_iff_of_quasiIso aug hAug h q)

/-- Inducing a right module along a quasi-fully-faithful functor preserves cohomology in every
bidegree at every object in the image. -/
theorem DGFunctor.induceRight_obj_Hdeg_eq_bot_iff {D : DGCat k} (F : DGFunctor C D)
    (hF : F.IsQuasiFullyFaithful) (T : C.RightModule) (a : C.Obj) (h q : ℤ) :
    ((F.induceRight T).obj (F.obj a)).Hdeg h q = ⊥ ↔ (T.obj a).Hdeg h q = ⊥ := by
  have hu : (yonedaUnit T a).QuasiIso := yonedaUnit_quasiIso T a
  have hv : (barMap T (F.yonedaMap a)).QuasiIso :=
    barMap_quasiIso T (F.yonedaMap a) fun c => hF a c
  exact (Hdeg_eq_bot_iff_of_quasiIso (barMap T (F.yonedaMap a)) hv h q).symm.trans
    (Hdeg_eq_bot_iff_of_quasiIso (yonedaUnit T a) hu h q).symm

/-- Inducing a connective right module along a quasi-fully-faithful functor that is surjective
on objects preserves `CohGE d`. -/
theorem DGFunctor.induceRight_cohGE_of_isQuasiFullyFaithful {D : DGCat k} (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsQuasiFullyFaithful)
    (T : C.RightModule) {d : ℤ} (hT : T.CohGE d) : (F.induceRight T).CohGE d := by
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  have hu : (yonedaUnit T a).QuasiIso := yonedaUnit_quasiIso T a
  have hv : (barMap T (F.yonedaMap a)).QuasiIso :=
    barMap_quasiIso T (F.yonedaMap a) fun c => hF a c
  exact GComplex.CohGE.of_surjective _ hv.2 (GComplex.CohGE.of_surjective _ hu.2 (hT a))

/-- Inducing a right module along a quasi-fully-faithful functor preserves homological upper
bounds `CohHLE n` at every object in the image. -/
theorem DGFunctor.induceRight_cohHLE_of_isQuasiFullyFaithful {D : DGCat k} (F : DGFunctor C D)
    (hF : F.IsQuasiFullyFaithful) (T : C.RightModule) (a : C.Obj) {n : ℤ}
    (hT : (T.obj a).CohHLE n) : ((F.induceRight T).obj (F.obj a)).CohHLE n :=
  fun h q hh => (F.induceRight_obj_Hdeg_eq_bot_iff hF T a h q).mpr (hT h q hh)

/-- Restricting both coefficients along the canonical nonpositive model preserves and reflects
vanishing in every bidegree (X l.6877–6885). -/
theorem nonpositiveModel_test_Hdeg_eq_bot_iff (hC : ∀ a b, (C.Hom a b).CohHLE 0)
    (T : C.RightModule) (L : C.LeftModule) (h q : ℤ) :
    (barTensor (C.nonpositiveModelIncl.restrictRight T)
      (C.nonpositiveModelIncl.restrictLeft L)).Hdeg h q = ⊥ ↔
      (barTensor T L).Hdeg h q = ⊥ := by
  let J := C.nonpositiveModelIncl
  let f := barMap T (J.relativeAug L)
  have hf : f.QuasiIso := barMap_quasiIso T _ fun a =>
    J.relativeAugApp_quasiIso_of_isQuasiFullyFaithful
      (C.nonpositiveModelIncl_quasiFullyFaithful hC) L a
  exact (Hdeg_eq_bot_iff_of_quasiIso (J.derivedChangeOfRings T (J.restrictLeft L))
    (J.derivedChangeOfRings_quasiIso T (J.restrictLeft L)) h q).symm.trans
    (Hdeg_eq_bot_iff_of_quasiIso f hf h q)

end ExoticS4.DGCat

namespace ExoticS4.PageCalculation

variable {k : Type} [Field k]

/-- From bidegree vanishing to the combined-degree bound. -/
theorem cohGE_of_bidegrees (A : GComplex k)
    (vanishes : ∀ h q, h + q < 0 → A.Hdeg h q = ⊥) : A.CohGE 0 :=
  fun n hn => iSup_eq_bot.mpr fun h => vanishes h (n - h) (by omega)

/-- Labels over the same framed link and planar curves after changing the full integral lift
(X l.6886–6903, l.6910–6911, l.7573–7575). The simple reading at each lift is itself
realized on the placed parallel power. -/
def PageTestGeometry.Label.Relift {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}
    (l : G.Label) :=
  {l' : G.Label // l'.link = l.link ∧ l'.presentation.curve = l.presentation.curve}

/-- Changing the lift of a fixed pair of parallel presentations cannot alter either node
intersection count (X l.6886–6903, l.7153–7155). -/
theorem PageTestGeometry.Label.Relift.nodeInt_eq {R : DGCat k} {pt : R.Obj}
    {G : PageTestGeometry R pt} {l : G.Label} (a : l.Relift) :
    G.nodeInt a.val = G.nodeInt l := by
  have carriers := a.val.presentation.carrier_eq.trans
    ((congrArg (fun curve => ⋃ i, G.pages.place i '' curve i) a.property.2).trans
      l.presentation.carrier_eq.symm)
  simp only [PageTestGeometry.nodeInt, PlacedPages.PairPresentation.nodeInt,
    PlacedPages.PairPresentation.width, PlacedPages.PairPresentation.feet, carriers]

/-- The tests of (11.3) for X l.6877–6885 and l.7469–7586. Each value is the derived
bar on a right test truncation and the reflected Hom of an actual lifted label. The
constructor below supplies the truncation comparison over a nonpositive dg model. -/
structure PageTestModel {R : DGCat k} {pt : R.Obj} (G : PageTestGeometry R pt) where
  /-- The good upper homological truncations of the chosen right test. -/
  truncate : R.RightModule → ℕ → R.RightModule
  truncate_connective : ∀ T, T.CohGE 0 → ∀ n, (truncate T n).CohGE 0
  truncate_upper : ∀ T n c, ((truncate T n).obj c).CohHLE n
  /-- A nonzero class in the full tested degree occurs already at a finite truncation
  of the same right test, with the marked link and its lift held fixed. -/
  detect : ∀ T, T.CohGE 0 → ∀ l h q,
    (DGCat.barTensor T (G.test l)).Hdeg h q ≠ ⊥ →
    ∃ n, (DGCat.barTensor (truncate T n) (G.test l)).Hdeg h q ≠ ⊥
  /-- The upper bound, base case and crossing-stack comparison at the actual node cuts. -/
  geometry : ∀ T, T.CohGE 0 → ∀ n,
    IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
      (DGCat.barTensor (truncate T n) (G.test a.val)).Hdeg h q ≠ ⊥)

variable {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}

/-- Over the nonpositive ordinary source model, the page movie bounds need only
be supplied for the canonical bounded-above tests (X l.6877–6885, l.7584–7586). -/
def PageTestModel.ofNonpositive (hR : R.NonpositiveHomological)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor (T.upperTruncation hR n) (G.test a.val)).Hdeg h q ≠ ⊥)) :
    PageTestModel G where
  truncate T n := T.upperTruncation hR n
  truncate_connective T hT n := T.upperTruncation_cohGE hR n 0 hT
  truncate_upper T n c := (T.obj c).upperTruncation_cohHLE n
  detect T _ l h q := ((T.upperTruncationFiltration hR).test (G.test l)).detect_bidegree h q
  geometry := geometry

/-- Theorem 11.1's page-test bound from the fixed geometric counts, the marked
movies and the truncation comparison (X l.7573–7586). -/
theorem PageTestModel.relative_bound {R : DGCat k} {pt : R.Obj} {G : PageTestGeometry R pt}
    (C : PageTestModel G) : ∀ l, (G.test l).HasRelativeBound 0 := by
  intro l T hT
  refine cohGE_of_bidegrees (DGCat.barTensor T (G.test l)) ?_
  intro h q hn
  by_contra hne
  obtain ⟨n, ha⟩ := C.detect T hT l h q hne
  exact (not_le.mpr hn) ((C.geometry T hT n).nonnegative l h q ⟨⟨l, rfl, rfl⟩, ha⟩)

/-- Restrict a `PageTestGeometry R pt` along the canonical nonpositive model
`R.nonpositiveModelIncl : R.nonpositiveModel ⟶ R`, keeping the same exterior, pages,
and reflected link category (X l.6877–6885). -/
def PageTestGeometry.restrictNonpositive (G : PageTestGeometry R pt) :
    PageTestGeometry R.nonpositiveModel pt where
  Exterior := G.Exterior
  inside := G.inside
  inside_open := G.inside_open
  thom := G.thom
  pages := G.pages
  C := G.C
  read := G.read
  vacuum := R.nonpositiveModelIncl.comp G.vacuum
  vacuum_mark := G.vacuum_mark

/-- Canonical bijection between labels of `G` and labels of `G.restrictNonpositive`. -/
def PageTestGeometry.mapLabel (G : PageTestGeometry R pt) :
    G.Label ≃ G.restrictNonpositive.Label where
  toFun l :=
    { presentation := l.presentation
      minimal := l.minimal
      link := l.link
      link_inside := l.link_inside
      link_surface := l.link_surface
      lift := l.lift
      lift_inside := l.lift_inside
      simple := l.simple
      incl := l.incl
      proj := l.proj
      incl_closed := l.incl_closed
      proj_closed := l.proj_closed
      incl_deg := l.incl_deg
      proj_deg := l.proj_deg
      split := l.split }
  invFun l :=
    { presentation := l.presentation
      minimal := l.minimal
      link := l.link
      link_inside := l.link_inside
      link_surface := l.link_surface
      lift := l.lift
      lift_inside := l.lift_inside
      simple := l.simple
      incl := l.incl
      proj := l.proj
      incl_closed := l.incl_closed
      proj_closed := l.proj_closed
      incl_deg := l.incl_deg
      proj_deg := l.proj_deg
      split := l.split }
  left_inv _ := rfl
  right_inv _ := rfl

theorem PageTestGeometry.nodeInt_mapLabel (G : PageTestGeometry R pt) (l : G.Label) :
    G.restrictNonpositive.nodeInt (G.mapLabel l) = G.nodeInt l := rfl

/-- The canonical left-module isomorphism between `G.restrictNonpositive.test (G.mapLabel l)`
and `R.nonpositiveModelIncl.restrictLeft (G.test l)`. -/
def PageTestGeometry.testMapLabelHom (G : PageTestGeometry R pt) (l : G.Label) :
    (G.restrictNonpositive.test (G.mapLabel l)).Hom
      (R.nonpositiveModelIncl.restrictLeft (G.test l)) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

theorem PageTestGeometry.testMapLabel_Hdeg_eq_bot_iff (G : PageTestGeometry R pt)
    (U : R.nonpositiveModel.RightModule) (l : G.Label) (h q : ℤ) :
    (DGCat.barTensor U (G.restrictNonpositive.test (G.mapLabel l))).Hdeg h q = ⊥ ↔
      (DGCat.barTensor U (R.nonpositiveModelIncl.restrictLeft (G.test l))).Hdeg h q = ⊥ := by
  let A := DGCat.barTensor U (G.restrictNonpositive.test (G.mapLabel l))
  let B := DGCat.barTensor U (R.nonpositiveModelIncl.restrictLeft (G.test l))
  let φ : GComplex.Hom A B := DGCat.barMap U (G.testMapLabelHom l)
  have hφ : φ.QuasiIso := DGCat.barMap_quasiIso U (G.testMapLabelHom l) fun _ =>
    (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  constructor
  · intro hA
    rw [eq_bot_iff]
    intro η hη
    obtain ⟨ξ, rfl⟩ := hφ.2 η
    have hproj : A.HProj (h, q) ξ = 0 := by
      have hm := A.HProj_mem (h, q) ξ
      rw [hA, Submodule.mem_bot] at hm
      exact hm
    obtain ⟨y, hy, hydeg, hyeq⟩ := B.exists_cls_of_mem_Hdeg hη
    have hBproj : B.HProj (h, q) (φ.mapH ξ) = φ.mapH ξ := by
      rw [← hyeq, B.HProj_cls]
      exact B.cls_congr _ hy (B.proj_of_mem (h, q) hydeg)
    rw [Submodule.mem_bot, ← hBproj, ← φ.mapH_HProj (h, q) ξ, hproj, map_zero]
  · intro hB
    rw [eq_bot_iff]
    intro ξ hξ
    have hm := φ.mapH_mem_Hdeg hξ
    rw [hB, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact hφ.1 (hm.trans (map_zero φ.mapH).symm)

/-- Transport an `IntersectionSupport` along a pointwise equivalence of support predicates. -/
def IntersectionSupport.congr {Label : Type} {nodeInt : Label → ℕ × ℕ}
    {support₁ support₂ : Label → ℤ → ℤ → Prop}
    (S : IntersectionSupport nodeInt support₂)
    (hsupp : ∀ l h q, support₁ l h q ↔ support₂ l h q) :
    IntersectionSupport nodeInt support₁ where
  upper := S.upper
  bounded l h q hs := S.bounded l h q ((hsupp l h q).mp hs)
  small l h1 h2 h q hs hn :=
    (hsupp l (h + 2) (q - 2)).mpr (S.small l h1 h2 h q ((hsupp l h q).mp hs) hn)
  large l hl ih := by
    obtain ⟨target, htarget⟩ := S.large l hl fun l' hlt h q hs' =>
      ih l' hlt h q ((hsupp l' h q).mpr hs')
    exact ⟨target, fun h q hs hn n =>
      let ⟨h', q', hh', ht⟩ := htarget h q ((hsupp l h q).mp hs) hn n
      ⟨h', q', hh', (hsupp target h' q').mpr ht⟩⟩

/-- Transport an `IntersectionSupport` along a bijection on labels preserving node
intersections and the support predicate. -/
def IntersectionSupport.reindex {Label₁ Label₂ : Type}
    {nodeInt₁ : Label₁ → ℕ × ℕ} {nodeInt₂ : Label₂ → ℕ × ℕ}
    {support₁ : Label₁ → ℤ → ℤ → Prop} {support₂ : Label₂ → ℤ → ℤ → Prop}
    (S : IntersectionSupport nodeInt₂ support₂)
    (e : Label₁ ≃ Label₂)
    (hnode : ∀ l, nodeInt₂ (e l) = nodeInt₁ l)
    (hsupp : ∀ l h q, support₁ l h q ↔ support₂ (e l) h q) :
    IntersectionSupport nodeInt₁ support₁ where
  upper l := S.upper (e l)
  bounded l h q hs := S.bounded (e l) h q ((hsupp l h q).mp hs)
  small l h1 h2 h q hs hn :=
    (hsupp l (h + 2) (q - 2)).mpr (S.small (e l) (by rwa [hnode l]) (by rwa [hnode l]) h q
      ((hsupp l h q).mp hs) hn)
  large l hl ih := by
    have hl' : 2 < (nodeInt₂ (e l)).1 ∨ 2 < (nodeInt₂ (e l)).2 := by rwa [hnode l]
    have ih' : ∀ l', (nodeInt₂ l').1 + (nodeInt₂ l').2 <
        (nodeInt₂ (e l)).1 + (nodeInt₂ (e l)).2 → ∀ h q, support₂ l' h q → 0 ≤ h + q := by
      intro l' hlt h q hs'
      have h1 := e.apply_symm_apply l'
      rw [← h1] at hlt hs'
      have hlt' : (nodeInt₁ (e.symm l')).1 + (nodeInt₁ (e.symm l')).2 <
          (nodeInt₁ l).1 + (nodeInt₁ l).2 := by
        simpa only [hnode (e.symm l'), hnode l] using hlt
      exact ih (e.symm l') hlt' h q ((hsupp (e.symm l') h q).mpr hs')
    obtain ⟨target, htarget⟩ := S.large (e l) hl' ih'
    refine ⟨e.symm target, fun h q hs hn n => ?_⟩
    obtain ⟨h', q', hh', ht⟩ := htarget h q ((hsupp l h q).mp hs) hn n
    exact ⟨h', q', hh', (hsupp (e.symm target) h' q').mpr (by simpa using ht)⟩

theorem inducedTruncation_Hdeg_ne_bot_iff (T : R.RightModule) (n : ℕ)
    (L : R.LeftModule) (h q : ℤ) :
    (DGCat.barTensor
        (R.nonpositiveModelIncl.induceRight
          ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
            R.nonpositiveModel_nonpositive n)) L).Hdeg h q ≠ ⊥ ↔
      (DGCat.barTensor
        ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)
        (R.nonpositiveModelIncl.restrictLeft L)).Hdeg h q ≠ ⊥ :=
  not_congr (R.nonpositiveModelIncl.derivedChangeOfRingsRight_Hdeg_eq_bot_iff _ L h q)

/-- Construct a full `PageTestModel G` over a cohomologically nonpositive source category
`R` (`∀ a b, (R.Hom a b).CohHLE 0`, X l.6877–6885), without assuming chain-level
`R.NonpositiveHomological`. Truncations are formed over `R.nonpositiveModel` and induced
back to `R` via `R.nonpositiveModelIncl.induceRight`. -/
def PageTestModel.ofHomUpper (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)
          (R.nonpositiveModelIncl.restrictLeft (G.test a.val))).Hdeg h q ≠ ⊥)) :
    PageTestModel G where
  truncate T n :=
    R.nonpositiveModelIncl.induceRight
      ((R.nonpositiveModelIncl.restrictRight T).upperTruncation R.nonpositiveModel_nonpositive n)
  truncate_connective T hT n :=
    R.nonpositiveModelIncl.induceRight_cohGE_of_isQuasiFullyFaithful Function.surjective_id
      (R.nonpositiveModelIncl_quasiFullyFaithful hR)
      ((R.nonpositiveModelIncl.restrictRight T).upperTruncation R.nonpositiveModel_nonpositive n)
      ((R.nonpositiveModelIncl.restrictRight T).upperTruncation_cohGE
        R.nonpositiveModel_nonpositive n 0 fun c => hT c)
  truncate_upper T n c :=
    R.nonpositiveModelIncl.induceRight_cohHLE_of_isQuasiFullyFaithful
      (R.nonpositiveModelIncl_quasiFullyFaithful hR)
      ((R.nonpositiveModelIncl.restrictRight T).upperTruncation R.nonpositiveModel_nonpositive n) c
      (((R.nonpositiveModelIncl.restrictRight T).obj c).upperTruncation_cohHLE n)
  detect T _ l h q hne := by
    have hres :
        (DGCat.barTensor (R.nonpositiveModelIncl.restrictRight T)
          (R.nonpositiveModelIncl.restrictLeft (G.test l))).Hdeg h q ≠ ⊥ :=
      mt (DGCat.nonpositiveModel_test_Hdeg_eq_bot_iff hR T (G.test l) h q).mp hne
    obtain ⟨n, hn⟩ :=
      (((R.nonpositiveModelIncl.restrictRight T).upperTruncationFiltration
        R.nonpositiveModel_nonpositive).test
        (R.nonpositiveModelIncl.restrictLeft (G.test l))).detect_bidegree h q hres
    exact ⟨n, (inducedTruncation_Hdeg_ne_bot_iff T n (G.test l) h q).mpr hn⟩
  geometry T hT n :=
    (geometry T hT n).congr fun _ h q =>
      exists_congr fun a => inducedTruncation_Hdeg_ne_bot_iff T n (G.test a.val) h q

/-- Restricting `PageTestGeometry` preserves `Relift` via `mapLabel`. -/
def PageTestGeometry.mapRelift (G : PageTestGeometry R pt) (l : G.Label) :
    l.Relift ≃ (G.mapLabel l).Relift where
  toFun a := ⟨G.mapLabel a.val, a.property.1, a.property.2⟩
  invFun a := ⟨G.mapLabel.symm a.val, a.property.1, a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Construct a full `PageTestModel G` over a cohomologically nonpositive source category
`R` (`∀ a b, (R.Hom a b).CohHLE 0`, X l.6877–6885) from `IntersectionSupport` on
`G.restrictNonpositive`. -/
def PageTestModel.ofHomUpperRestrict (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.restrictNonpositive.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)
          (G.restrictNonpositive.test a.val)).Hdeg h q ≠ ⊥)) :
    PageTestModel G :=
  PageTestModel.ofHomUpper hR fun T hT n =>
    (geometry T hT n).reindex G.mapLabel G.nodeInt_mapLabel fun l h q => by
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨G.mapRelift l a, ?_⟩
        exact mt (G.testMapLabel_Hdeg_eq_bot_iff _ a.val h q).mp ha
      · rintro ⟨a, ha⟩
        refine ⟨(G.mapRelift l).symm a, ?_⟩
        have hEq : G.mapLabel ((G.mapRelift l).symm a).val = a.val :=
          G.mapLabel.apply_symm_apply a.val
        exact mt (G.testMapLabel_Hdeg_eq_bot_iff _ ((G.mapRelift l).symm a).val h q).mpr
          (by rwa [hEq])

/-- Run the bounded-test estimates after replacing the original source by its
nonpositive model. The link, lift, and node counts stay fixed, and the left
coefficient is the restriction of the same marked Hom (X l.6877–6885, l.7584–7586). -/
theorem PageTestModel.relative_bound_of_hom_upper (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (geometry : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      IntersectionSupport G.nodeInt (fun l h q => ∃ a : l.Relift,
        (DGCat.barTensor ((R.nonpositiveModelIncl.restrictRight T).upperTruncation
          R.nonpositiveModel_nonpositive n)
          (R.nonpositiveModelIncl.restrictLeft (G.test a.val))).Hdeg h q ≠ ⊥)) :
    ∀ l, (G.test l).HasRelativeBound 0 :=
  (PageTestModel.ofHomUpper hR geometry).relative_bound

end ExoticS4.PageCalculation
