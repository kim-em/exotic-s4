/-
Paper X, Lemma 11.2 (X 6840–6870): deriving both `CellResolution`s (for `K_O(e)_o` and for the
cofiber of `R'_o → K_O(e)_o`) from a single module-level pointed counit filtration.
-/
module

public import ExoticS4.Paper.Page
public import ExoticS4.Paper.PageEstimate.PointedCounit
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration
public import ExoticS4.Lib.Homological.DGCat.BarBishift
public import ExoticS4.Lib.Homological.DGCat.BarProduct

/-!
# Pointed counit cell resolutions (Lemma X:11.2)

In Paper X, Lemma 11.2 (X 6840–6870), the counit bar resolution of `i 1_D j^R` evaluated at the
vacuum pair gives a single module-level filtration of `K_O(e)_o` whose length-zero term splits as
the direct sum of the regular vacuum block `R'_o` (mapping to `K_O(e)_o` by `1 ↦ k_O`) and the
complementary length-zero blocks. Forming the cofiber of `R'_o → K_O(e)_o` removes the regular
summand at length zero and leaves all positive-length layers unchanged on cohomology.

This file formalizes that reduction unconditionally:

1. **Module-level cell comparisons (`ModuleCellComparison`, `ModuleCellLayer`)**:
   * A module-level retract or objectwise quasi-isomorphism witnessing `cell` as a summand of
     `(test label)⟨a, b⟩` with `a + b = shift : ℕ`, with no quantification over right test
     modules `T`.
   * `ModuleCellComparison.retract` produces the tested cohomology injection required by
     `CellResolution.retract` for every right module `T`.
2. **Transferring `CellResolution` across quasi-isomorphisms (`CellResolution.ofQuasiIso`)**:
   * Any objectwise quasi-isomorphism `aug : Kbar.Hom K` transports `CellResolution` from `Kbar`
     to `K`, and if `aug` sends the regular generator to `kO`, transports `CellResolution` from
     the cofiber on `Kbar` to the cofiber on `K` via `LeftModule.counitVacuumComparison`.
3. **Pointed counit resolution (`PointedCounitResolution`)**:
   * Given a single `LeftModule.Filtration` `barFilt` of `K`, a direct-sum splitting
     `barFilt.stage 0 ≃ C.yoneda pt ⊕ complement` whose regular summand composes to
     `K.ofElement pt kO hkO hdeg`, a `ModuleCellComparison` for the regular block, and
     `ModuleCellLayer`s for `complement` and each positive layer `barFilt.layer (p + 1)`:
   * `PointedCounitResolution.resK` constructs `CellResolution test K`.
   * `PointedCounitResolution.resCone` constructs
     `CellResolution test (LeftModule.cone (K.ofElement pt kO hkO hdeg))`.
   * `PointedCounitResolution.boundZero` deduces Theorem X:11.1 directly from
     `∀ l, (test l).HasRelativeBound 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open GComplex DGCat

/-! ### 1. Filtered-complex and cell-resolution transport -/

section FiltrationTransport

variable {k : Type} [Field k]

/-- Transport `GComplex.Filtered` forward along a quasi-isomorphism `f : A → B`. -/
theorem GComplex.Filtered.of_quasiIso {A B : GComplex k} {g : ℕ → GComplex k}
    (h : GComplex.Filtered A g) (f : GComplex.Hom A B) (hf : f.QuasiIso) :
    GComplex.Filtered B g := by
  obtain ⟨F, h0, hl⟩ := h
  exact ⟨F.postcompose f hf, h0, hl⟩

/-- Transport `GComplex.DoubleFiltered` forward along a quasi-isomorphism `f : A → B`. -/
theorem GComplex.DoubleFiltered.of_quasiIso {A B : GComplex k} {g : ℕ → ℕ → GComplex k}
    (h : GComplex.DoubleFiltered A g) (f : GComplex.Hom A B) (hf : f.QuasiIso) :
    GComplex.DoubleFiltered B g := by
  obtain ⟨F, h0, hl⟩ := h
  exact ⟨F.postcompose f hf, h0, hl⟩

/-- Transport `CellResolution` along an objectwise quasi-isomorphism `f : V → W` of left
dg modules. -/
def CellResolution.ofQuasiIso {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {V W : C.LeftModule} (R : CellResolution test V) (f : V.Hom W)
    (hf : ∀ c, (f.app c).QuasiIso) : CellResolution test W where
  cell := R.cell
  label := R.label
  shift := R.shift
  filtration T := (R.filtration T).of_quasiIso (barMap T f) (barMap_quasiIso T f hf)
  retract := R.retract

end FiltrationTransport

/-! ### 2. Module-level cell comparisons -/

namespace PageCalculation

variable {k : Type} [Field k]

/-- The inverse cohomology isomorphism of a quasi-isomorphism `f : A → B`. -/
def quasiIsoInvH {A B : GComplex k} (f : GComplex.Hom A B) (hf : f.QuasiIso) :
    B.H ≃ₗ[k] A.H :=
  (LinearEquiv.ofBijective f.mapH hf).symm

/-- The inverse of a quasi-isomorphism preserves diagonal degree `Hδ d`. -/
theorem quasiIsoInvH_mem_Hδ {A B : GComplex k} (f : GComplex.Hom A B) (hf : f.QuasiIso)
    {d : ℤ} {x : B.H} (hx : x ∈ B.Hδ d) : quasiIsoInvH f hf x ∈ A.Hδ d := by
  let y := quasiIsoInvH f hf x
  have hfy : f.mapH y = x := (LinearEquiv.ofBijective f.mapH hf).apply_symm_apply x
  change y ∈ A.Hδ d
  obtain ⟨s, hs⟩ := A.exists_sum_HProj y
  rw [hs]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.1 + p.2 = d
  · exact A.Hdeg_le_Hδ hp (A.HProj_mem p y)
  · have hz : f.mapH (A.HProj p y) = 0 := by
      rw [f.mapH_HProj, hfy]
      exact B.HProj_of_mem_Hδ hp hx
    have h0 : A.HProj p y = 0 := hf.1 (hz.trans (map_zero f.mapH).symm)
    rw [h0]
    exact zero_mem _

/-- The identity `H(A⟨a, b⟩) → H(A)` on a bigraded complex, lowering `δ` by `a + b`. -/
def bishiftInvH (A : GComplex k) (a b : ℤ) : (A.bishift a b).H →ₗ[k] A.H := LinearMap.id

theorem bishiftInvH_injective (A : GComplex k) (a b : ℤ) :
    Function.Injective (bishiftInvH A a b) := fun _ _ h => h

theorem bishiftInvH_mem_Hδ (A : GComplex k) (a b d : ℤ) {x : (A.bishift a b).H}
    (hx : x ∈ (A.bishift a b).Hδ d) : bishiftInvH A a b x ∈ A.Hδ (d - (a + b)) := by
  have hsub : (A.bishift a b).Hδ d ≤ A.Hδ (d - (a + b)) := by
    refine iSup_le fun h => ?_
    refine le_trans ?_ (le_iSup (fun h' : ℤ => A.Hdeg h' (d - (a + b) - h')) (h - a))
    have e : d - h - b = d - (a + b) - (h - a) := by omega
    change A.Hdeg (h - a) (d - h - b) ≤ _
    rw [e]
  exact hsub hx

/-- Any quasi-isomorphism `A⟨a, b⟩ → B` yields an injective cohomology map `H(B) → H(A)`
lowering `δ` by `a + b`. -/
theorem exists_shift_inv_of_quasiIso {A B : GComplex k} {a b : ℤ}
    (f : GComplex.Hom (A.bishift a b) B) (hf : f.QuasiIso) :
    ∃ e : B.H →ₗ[k] A.H, Function.Injective e ∧
      ∀ (d : ℤ), ∀ x ∈ B.Hδ d, e x ∈ A.Hδ (d - (a + b)) :=
  ⟨(bishiftInvH A a b).comp (quasiIsoInvH f hf).toLinearMap,
    (bishiftInvH_injective A a b).comp (quasiIsoInvH f hf).injective,
    fun d _ hx => bishiftInvH_mem_Hδ A a b d (quasiIsoInvH_mem_Hδ f hf hx)⟩

/-- A module-level witness that a left dg module `cell` is a retract (up to objectwise
quasi-isomorphism) of a nonnegative shift `(test label)⟨a, b⟩` with `a + b = shift : ℕ`
(Proposition X:9.2, Lemma X:11.2, X 5805–5811, 6847–6851). This carries no quantification over
right test modules `T`. -/
structure ModuleCellComparison {C : DGCat k} {ι : Type} (test : ι → C.LeftModule)
    (cell : C.LeftModule) where
  /-- The test label of which `cell` is a shifted summand. -/
  label : ι
  /-- Homological shift `a` in `⟨a, b⟩`. -/
  a : ℤ
  /-- Quantum shift `b` in `⟨a, b⟩`. -/
  b : ℤ
  /-- Nonnegative total diagonal shift `δ = a + b`. -/
  shift : ℕ
  hshift : a + b = shift
  /-- Intermediate left module quasi-isomorphic to `cell`. -/
  mid : C.LeftModule
  /-- Objectwise quasi-isomorphism from `cell` to `mid`. -/
  toMid : cell.Hom mid
  toMid_quasiIso : ∀ c, (toMid.app c).QuasiIso
  /-- Inclusion into the shifted test module `(test label)⟨a, b⟩`. -/
  incl : mid.Hom ((test label).bishift a b)
  /-- Either `incl` is an objectwise quasi-isomorphism, or it admits a module-level retraction
  whose composite with `incl` is an objectwise quasi-isomorphism. -/
  split : (∀ c, (incl.app c).QuasiIso) ∨
    ∃ retr : ((test label).bishift a b).Hom mid, ∀ c, ((retr.comp incl).app c).QuasiIso

namespace ModuleCellComparison

variable {C : DGCat k} {ι : Type} {test : ι → C.LeftModule} {cell : C.LeftModule}

/-- Construct a `ModuleCellComparison` from an objectwise quasi-isomorphism
`f : cell → (test label)⟨a, b⟩`. -/
def ofQuasiIso (label : ι) (a b : ℤ) (shift : ℕ) (hshift : a + b = shift)
    (f : cell.Hom ((test label).bishift a b)) (hf : ∀ c, (f.app c).QuasiIso) :
    ModuleCellComparison test cell where
  label := label
  a := a
  b := b
  shift := shift
  hshift := hshift
  mid := cell
  toMid := LeftModule.Hom.id cell
  toMid_quasiIso _ := (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  incl := f
  split := Or.inl hf

/-- Construct a `ModuleCellComparison` from a direct module retraction
`incl : cell → (test label)⟨a, b⟩`, `retr : (test label)⟨a, b⟩ → cell`. -/
def ofRetract (label : ι) (a b : ℤ) (shift : ℕ) (hshift : a + b = shift)
    (incl : cell.Hom ((test label).bishift a b))
    (retr : ((test label).bishift a b).Hom cell)
    (hri : ∀ c, ((retr.comp incl).app c).QuasiIso) :
    ModuleCellComparison test cell where
  label := label
  a := a
  b := b
  shift := shift
  hshift := hshift
  mid := cell
  toMid := LeftModule.Hom.id cell
  toMid_quasiIso _ := (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  incl := incl
  split := Or.inr ⟨retr, hri⟩

/-- Pull back a `ModuleCellComparison` along an objectwise quasi-isomorphism `q : cell' → cell`. -/
def precomp {cell' : C.LeftModule} (M : ModuleCellComparison test cell) (q : cell'.Hom cell)
    (hq : ∀ c, (q.app c).QuasiIso) : ModuleCellComparison test cell' where
  label := M.label
  a := M.a
  b := M.b
  shift := M.shift
  hshift := M.hshift
  mid := M.mid
  toMid := M.toMid.comp q
  toMid_quasiIso c := by
    have heq : ((M.toMid.comp q).app c).mapH = (M.toMid.app c).mapH ∘ₗ (q.app c).mapH :=
      LinearMap.ext fun ξ => GComplex.Hom.mapH_comp (M.toMid.app c) (q.app c) ξ
    change Function.Bijective ((M.toMid.comp q).app c).mapH
    rw [heq]
    exact (M.toMid_quasiIso c).comp (hq c)
  incl := M.incl
  split := M.split

/-- Every `ModuleCellComparison` induces the tested cohomology injection required by
`CellResolution.retract`, uniformly for every right test module `T`. -/
theorem retract (M : ModuleCellComparison test cell) (T : C.RightModule) :
    ∃ r : (barTensor T cell).H →ₗ[k] (barTensor T (test M.label)).H,
      Function.Injective r ∧ ∀ (d : ℤ), ∀ x ∈ (barTensor T cell).Hδ d,
        r x ∈ (barTensor T (test M.label)).Hδ (d - M.shift) := by
  obtain ⟨e, he_inj, he_mem⟩ := exists_shift_inv_of_quasiIso
    (barTensorBishift T (test M.label) M.a M.b)
    ((barTensorBishift T (test M.label) M.a M.b).quasiIso_of_bijective
      (barTensorBishift_bijective T (test M.label) M.a M.b))
  let r : (barTensor T cell).H →ₗ[k] (barTensor T (test M.label)).H :=
    e.comp ((barMap T M.incl).mapH.comp (barMap T M.toMid).mapH)
  have htoMid : Function.Injective (barMap T M.toMid).mapH :=
    (barMap_quasiIso T M.toMid M.toMid_quasiIso).1
  have hincl : Function.Injective (barMap T M.incl).mapH := by
    rcases M.split with hq | ⟨retr, hri⟩
    · exact (barMap_quasiIso T M.incl hq).1
    · have hcomp : Function.Injective ((barMap T retr).mapH.comp (barMap T M.incl).mapH) := by
        have hq := barMap_quasiIso T (retr.comp M.incl) hri
        have heq : (barMap T (retr.comp M.incl)).mapH =
            (barMap T retr).mapH.comp (barMap T M.incl).mapH := by
          refine LinearMap.ext fun ξ => ?_
          obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
          rw [LinearMap.comp_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
            GComplex.Hom.mapH_cls]
          exact GComplex.cls_congr _ _ _ (barMapV_comp false false T _ _ x).symm
        rw [← heq]
        exact hq.1
      exact Function.Injective.of_comp hcomp
  refine ⟨r, he_inj.comp (hincl.comp htoMid), fun d x hx => ?_⟩
  have h1 := (barMap T M.toMid).mapH_mem_Hδ hx
  have h2 := (barMap T M.incl).mapH_mem_Hδ h1
  have h3 := he_mem d _ h2
  rwa [M.hshift] at h3

end ModuleCellComparison

/-- A module-level cell filtration of a single layer `L`: an exhaustive increasing
`LeftModule.Filtration` of `L` together with a `ModuleCellComparison` on every sublayer. -/
structure ModuleCellLayer {C : DGCat k} {ι : Type} (test : ι → C.LeftModule)
    (L : C.LeftModule) where
  /-- Exhaustive filtration of the layer `L` by dg submodules. -/
  filt : L.Filtration
  /-- Each sublayer `filt.layer n` is a shifted summand of a test module. -/
  cell : ∀ n, ModuleCellComparison test (filt.layer n)

/-- Testing a `ModuleCellLayer` produces a `GComplex.Filtered` complex for every right test
module `T`. -/
theorem ModuleCellLayer.test_filtered {C : DGCat k} {ι : Type} {test : ι → C.LeftModule}
    {L : C.LeftModule} (M : ModuleCellLayer test L) (T : C.RightModule) :
    GComplex.Filtered (barTensor T L) (fun n => barTensor T (M.filt.layer n)) :=
  ⟨M.filt.test T,
    ⟨_, GComplex.Hom.id _, GComplex.Hom.id _,
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id,
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id⟩,
    M.filt.test_layer T⟩

/-! ### 3. Direct-sum and pointed-cone filtration lemmas -/

section PointedFiltrations

variable {C : DGCat k}

/-- Adding two left-module homomorphisms with the same source and target. -/
def leftModuleHomAdd {A B : C.LeftModule} (f g : A.Hom B) : A.Hom B where
  app c :=
    { f := (f.app c).f + (g.app c).f
      comm := LinearMap.ext fun x => by
        change (f.app c).f ((A.obj c).d x) + (g.app c).f ((A.obj c).d x) =
          (B.obj c).d ((f.app c).f x + (g.app c).f x)
        rw [map_add, (f.app c).comm_apply, (g.app c).comm_apply]
      deg_le := fun h q x hx => add_mem ((f.app c).deg_le h q hx) ((g.app c).deg_le h q hx) }
  natural a b u x := by
    change (f.app b).f (A.actL a b u x) + (g.app b).f (A.actL a b u x) =
      B.actL a b u ((f.app a).f x + (g.app a).f x)
    rw [map_add, f.app_actL, g.app_actL]

/-- Section of `LeftModule.vacuumBlockProjection`: sends `b` in the complementary block to
`(0, keep b)` in `cone unit` (X 6852–6856, 6866–6868). -/
def vacuumBlockSection {U X B : C.LeftModule} (unit : U.Hom X) (keep : B.Hom X) :
    B.Hom (LeftModule.cone unit) :=
  (LeftModule.coneIncl unit).comp keep

/-- When `unit`, `remainder`, `reg`, `keep` witness a direct-sum splitting `X ≃ U ⊕ B`,
`vacuumBlockSection unit keep` is an objectwise quasi-isomorphism `B → cone unit`. -/
theorem vacuumBlockSection_quasiIso {U X B : C.LeftModule} (unit : U.Hom X)
    (remainder : X.Hom B) (zero : ∀ c u, (remainder.app c).f ((unit.app c).f u) = 0)
    (reg : X.Hom U) (keep : B.Hom X)
    (reg_unit : ∀ c u, (reg.app c).f ((unit.app c).f u) = u)
    (rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b)
    (split : ∀ c a, (unit.app c).f ((reg.app c).f a) +
      (keep.app c).f ((remainder.app c).f a) = a) (c : C.Obj) :
    ((vacuumBlockSection unit keep).app c).QuasiIso := by
  let P := (LeftModule.vacuumBlockProjection unit remainder zero).app c
  have hP : P.QuasiIso := GComplex.vacuumBlockProjection_quasiIso (unit.app c) (remainder.app c)
    (zero c) (reg.app c) (keep.app c) (reg_unit c) (rem_keep c) (split c)
  have hcomp : ∀ ξ : (B.obj c).H,
      P.mapH (((vacuumBlockSection unit keep).app c).mapH ξ) = ξ := fun ξ => by
    obtain ⟨b, hb, rfl⟩ := GComplex.exists_cls ξ
    rw [← GComplex.Hom.mapH_comp, GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (rem_keep c b)
  refine ⟨fun x y hxy => ?_, fun η => ?_⟩
  · rw [← hcomp x, ← hcomp y, hxy]
  · refine ⟨P.mapH η, ?_⟩
    exact hP.1 (hcomp _)

/-- Section of `LeftModule.pointedLayerProjection`, as a morphism of left dg modules
(X 6866–6868). -/
def pointedLayerSection {U X Y : C.LeftModule} (unit : U.Hom X) (next : X.Hom Y) :
    (LeftModule.cone next).Hom (LeftModule.cone (LeftModule.pointedNext unit next)) where
  app c := GComplex.pointedLayerSection (unit.app c) (next.app c)
  natural a b f z := by
    obtain ⟨x, y⟩ := z
    change ((0, X.actL a b ((C.Hom a b).sgn f) x), (0, Y.actL a b f y)) =
      ((U.actL a b ((C.Hom a b).sgn ((C.Hom a b).sgn f)) 0,
          X.actL a b ((C.Hom a b).sgn f) x),
        (U.actL a b ((C.Hom a b).sgn f) 0, Y.actL a b f y))
    simp only [map_zero]

/-- `pointedLayerSection` is an objectwise quasi-isomorphism (X 6866–6868). -/
theorem pointedLayerSection_quasiIso {U X Y : C.LeftModule} (unit : U.Hom X) (next : X.Hom Y)
    (c : C.Obj) : ((pointedLayerSection unit next).app c).QuasiIso := by
  let P := (LeftModule.pointedLayerProjection unit next).app c
  have hP : P.QuasiIso := GComplex.pointedLayerProjection_quasiIso (unit.app c) (next.app c)
  have hcomp : ∀ ξ : ((LeftModule.cone next).obj c).H,
      P.mapH (((pointedLayerSection unit next).app c).mapH ξ) = ξ := fun ξ => by
    obtain ⟨z, hxy, rfl⟩ := GComplex.exists_cls ξ
    rw [← GComplex.Hom.mapH_comp, GComplex.Hom.mapH_cls]
    refine GComplex.cls_congr _ _ _ ?_
    rcases z with ⟨x, y⟩
    exact Prod.ext (by change x + (unit.app c).f 0 = x; rw [map_zero, add_zero]) rfl
  refine ⟨fun x y hxy => ?_, fun η => ?_⟩
  · rw [← hcomp x, ← hcomp y, hxy]
  · refine ⟨P.mapH η, ?_⟩
    exact hP.1 (hcomp _)

/-- For any map `next : B → B'`, the projection
`cone (id_U × next : U × B → U × B') → cone next` is an objectwise quasi-isomorphism. -/
private def prodConeSnd (U : C.LeftModule) {B B' : C.LeftModule} (next : B.Hom B') :
    (LeftModule.cone ((LeftModule.prodFst U B).prodMk (next.comp (LeftModule.prodSnd U B)))).Hom
      (LeftModule.cone next) :=
  LeftModule.coneComparison
    ((LeftModule.prodFst U B).prodMk (next.comp (LeftModule.prodSnd U B))) next
    (LeftModule.prodSnd U B) (LeftModule.prodSnd U B') (fun _ _ => rfl)

private theorem prodConeSnd_quasiIso (U : C.LeftModule) {B B' : C.LeftModule} (next : B.Hom B')
    (c : C.Obj) : ((prodConeSnd U next).app c).QuasiIso := by
  let f : GComplex.Hom ((U.prod B).obj c) ((U.prod B').obj c) :=
    ((LeftModule.prodFst U B).prodMk (next.comp (LeftModule.prodSnd U B))).app c
  let proj : GComplex.Hom (GComplex.cone f) (GComplex.cone (next.app c)) :=
    (prodConeSnd U next).app c
  let sec : GComplex.Hom (GComplex.cone (next.app c)) (GComplex.cone f) :=
    GComplex.coneComparison (next.app c) f (GComplex.Hom.inr _ _) (GComplex.Hom.inr _ _)
      (fun _ => rfl)
  have hright : Function.RightInverse sec.mapH proj.mapH := fun ξ => by
    obtain ⟨z, hcl, rfl⟩ := GComplex.exists_cls ξ
    rw [← GComplex.Hom.mapH_comp, GComplex.Hom.mapH_cls]
    rfl
  have hleft : Function.LeftInverse sec.mapH proj.mapH := fun ξ => by
    obtain ⟨z, hcl, rfl⟩ := GComplex.exists_cls ξ
    rw [← GComplex.Hom.mapH_comp, GComplex.Hom.mapH_cls]
    let u : (U.obj c).V := z.1.1
    let b : (B.obj c).V := z.1.2
    let u' : (U.obj c).V := z.2.1
    let b' : (B'.obj c).V := z.2.2
    have h2 : u + (U.obj c).d u' = 0 := by
      have hfst := congrArg (fun p : ((U.prod B).obj c).V × ((U.prod B').obj c).V => p.2.1) hcl
      change u + (U.obj c).d u' = 0 at hfst
      exact hfst
    symm
    let p : ((U.prod B).obj c).V := (u', 0)
    let q : ((U.prod B').obj c).V := (0, 0)
    refine GComplex.cls_eq_of_sub_eq_d _ hcl ((sec.comp proj).map_closed hcl) (p, q) ?_
    rw [GComplex.cone_d_apply]
    change ((-(U.obj c).d u', -(B.obj c).d 0),
      (u' + (U.obj c).d 0, (next.app c).f 0 + (B'.obj c).d 0)) =
      ((u - 0, b - b), (u' - 0, b' - b'))
    simp only [map_zero, neg_zero, add_zero, sub_zero, sub_self]
    exact Prod.ext (Prod.ext (eq_neg_of_add_eq_zero_left h2).symm rfl) rfl
  exact ⟨hleft.injective, hright.surjective⟩

/-- Given a direct-sum splitting `S0 ≃ U ⊕ B` and an exhaustive filtration `FB` of `B`,
construct an exhaustive filtration of `S0` whose stage `0` is `U` and whose positive layers
`n + 1` are quasi-isomorphic to `FB.layer n`. -/
def splitStageZeroFiltration {U S0 B : C.LeftModule}
    (regular : U.Hom S0) (remainder : S0.Hom B)
    (zero : ∀ c u, (remainder.app c).f ((regular.app c).f u) = 0)
    (regProj : S0.Hom U) (keep : B.Hom S0)
    (reg_regular : ∀ c u, (regProj.app c).f ((regular.app c).f u) = u)
    (rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b)
    (split : ∀ c a, (regular.app c).f ((regProj.app c).f a) +
      (keep.app c).f ((remainder.app c).f a) = a)
    (FB : B.Filtration) : S0.Filtration where
  stage
    | 0 => U
    | n + 1 => U.prod (FB.stage n)
  next
    | 0 => LeftModule.prodInl U (FB.stage 0)
    | n + 1 => (LeftModule.prodFst U (FB.stage n)).prodMk
        ((FB.next n).comp (LeftModule.prodSnd U (FB.stage n)))
  incl
    | 0 => regular
    | n + 1 => leftModuleHomAdd
        (regular.comp (LeftModule.prodFst U (FB.stage n)))
        (keep.comp ((FB.incl n).comp (LeftModule.prodSnd U (FB.stage n))))
  incl_next n a x := by
    cases n with
    | zero =>
      change (regular.app a).f x + (keep.app a).f (((FB.incl 0).app a).f 0) = (regular.app a).f x
      rw [map_zero, map_zero, add_zero]
    | succ n =>
      rcases x with ⟨u, b⟩
      change (regular.app a).f u +
          (keep.app a).f (((FB.incl (n + 1)).app a).f (((FB.next n).app a).f b)) =
        (regular.app a).f u + (keep.app a).f (((FB.incl n).app a).f b)
      rw [FB.incl_next]
  incl_injective n a := by
    cases n with
    | zero =>
      intro u₁ u₂ h
      have := congrArg (regProj.app a).f h
      rwa [reg_regular, reg_regular] at this
    | succ n =>
      rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
      change (regular.app a).f u₁ + (keep.app a).f (((FB.incl n).app a).f b₁) =
        (regular.app a).f u₂ + (keep.app a).f (((FB.incl n).app a).f b₂) at h
      have hrem : ((FB.incl n).app a).f b₁ = ((FB.incl n).app a).f b₂ := by
        have := congrArg (remainder.app a).f h
        simp only [map_add, zero, zero_add, rem_keep] at this
        exact this
      have hb : b₁ = b₂ := FB.incl_injective n a hrem
      subst hb
      have hu : (regular.app a).f u₁ = (regular.app a).f u₂ := add_right_cancel h
      have hu' := congrArg (regProj.app a).f hu
      rw [reg_regular, reg_regular] at hu'
      exact Prod.ext hu' rfl
  cover a x := by
    obtain ⟨n, b, hb⟩ := FB.cover a ((remainder.app a).f x)
    refine ⟨n + 1, ((regProj.app a).f x, b), ?_⟩
    change (regular.app a).f ((regProj.app a).f x) +
      (keep.app a).f (((FB.incl n).app a).f b) = x
    rw [hb, split]

/-- Each positive layer of `splitStageZeroFiltration` projects by an objectwise
quasi-isomorphism onto the corresponding layer of `FB`. -/
private def splitStageZeroFiltration_layerProj {U S0 B : C.LeftModule}
    (regular : U.Hom S0) (remainder : S0.Hom B)
    (zero : ∀ c u, (remainder.app c).f ((regular.app c).f u) = 0)
    (regProj : S0.Hom U) (keep : B.Hom S0)
    (reg_regular : ∀ c u, (regProj.app c).f ((regular.app c).f u) = u)
    (rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b)
    (split : ∀ c a, (regular.app c).f ((regProj.app c).f a) +
      (keep.app c).f ((remainder.app c).f a) = a)
    (FB : B.Filtration) :
    ∀ n : ℕ, ((splitStageZeroFiltration regular remainder zero regProj keep reg_regular rem_keep
        split FB).layer (n + 1)).Hom (FB.layer n)
  | 0 => LeftModule.vacuumBlockProjection (LeftModule.prodInl U (FB.stage 0))
      (LeftModule.prodSnd U (FB.stage 0)) (fun _ _ => rfl)
  | n + 1 => prodConeSnd U (FB.next n)

private theorem splitStageZeroFiltration_layerProj_quasiIso {U S0 B : C.LeftModule}
    (regular : U.Hom S0) (remainder : S0.Hom B)
    (zero : ∀ c u, (remainder.app c).f ((regular.app c).f u) = 0)
    (regProj : S0.Hom U) (keep : B.Hom S0)
    (reg_regular : ∀ c u, (regProj.app c).f ((regular.app c).f u) = u)
    (rem_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b)
    (split : ∀ c a, (regular.app c).f ((regProj.app c).f a) +
      (keep.app c).f ((remainder.app c).f a) = a)
    (FB : B.Filtration) (n : ℕ) (c : C.Obj) :
    ((splitStageZeroFiltration_layerProj regular remainder zero regProj keep reg_regular rem_keep
      split FB n).app c).QuasiIso := by
  cases n with
  | zero =>
    exact GComplex.vacuumBlockProjection_quasiIso ((LeftModule.prodInl U (FB.stage 0)).app c)
      ((LeftModule.prodSnd U (FB.stage 0)).app c) (fun _ => rfl)
      ((LeftModule.prodFst U (FB.stage 0)).app c) ((LeftModule.prodInr U (FB.stage 0)).app c)
      (fun _ => rfl) (fun _ => rfl) (fun ⟨_, _⟩ => Prod.ext (add_zero _) (zero_add _))
  | succ n => exact prodConeSnd_quasiIso U (FB.next n) c

/-- The pointed filtration of `LeftModule.cone (K.ofElement pt kO hkO hdeg)` induced by a
filtration `barFilt` of `K` and a regular-block inclusion `regular : C.yoneda pt → barFilt.stage 0`
composing to `K.ofElement pt kO hkO hdeg` (X 6844–6870). -/
def pointedConeFiltration {K : C.LeftModule} (barFilt : K.Filtration) (pt : C.Obj)
    (kO : (K.obj pt).V) (hkO : (K.obj pt).d kO = 0) (hdeg : kO ∈ (K.obj pt).deg 0 0)
    (regular : (C.yoneda pt).Hom (barFilt.stage 0))
    (regular_eq : ∀ c x,
      ((barFilt.incl 0).app c).f ((regular.app c).f x) =
        ((K.ofElement pt kO hkO hdeg).app c).f x) :
    (LeftModule.cone (K.ofElement pt kO hkO hdeg)).Filtration :=
  let unitStage : ∀ p : ℕ, (C.yoneda pt).Hom (barFilt.stage p) := fun p =>
    Nat.rec regular (fun n prev => (barFilt.next n).comp prev) p
  have hunit : ∀ p c x, ((barFilt.incl p).app c).f ((unitStage p).app c |>.f x) =
      ((K.ofElement pt kO hkO hdeg).app c).f x := by
    intro p
    induction p with
    | zero => exact regular_eq
    | succ p ih =>
      intro c x
      exact (barFilt.incl_next p c _).trans (ih c x)
  { stage := fun p => LeftModule.cone (unitStage p)
    next := fun p => LeftModule.pointedNext (unitStage p) (barFilt.next p)
    incl := fun p =>
      LeftModule.coneComparison (unitStage p) (K.ofElement pt kO hkO hdeg)
        (LeftModule.Hom.id (C.yoneda pt)) (barFilt.incl p) (hunit p)
    incl_next := fun p a ⟨u, x⟩ => by
      change (u, ((barFilt.incl (p + 1)).app a).f (((barFilt.next p).app a).f x)) =
        (u, ((barFilt.incl p).app a).f x)
      exact Prod.ext rfl (barFilt.incl_next p a x)
    incl_injective := fun p a ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ h => by
      change (u₁, ((barFilt.incl p).app a).f x₁) = (u₂, ((barFilt.incl p).app a).f x₂) at h
      rcases Prod.mk.inj h with ⟨hu, hx⟩
      exact Prod.ext hu (barFilt.incl_injective p a hx)
    cover := fun a ⟨u, y⟩ => by
      obtain ⟨p, x, hx⟩ := barFilt.cover a y
      exact ⟨p, (u, x), Prod.ext rfl hx⟩ }

end PointedFiltrations

/-! ### 4. Pointed counit resolution (Lemma X:11.2) -/

/-- **A single module-level pointed counit resolution for Lemma X:11.2** (X 6840–6870).
It encodes the bar-length filtration of `K_O(e)_o` (X 6844–6847), the length-zero direct-sum
splitting separating the regular vacuum block `R'_o` (mapping to `K_O(e)_o` by `1 ↦ k_O`,
X 6852–6866) from the complementary length-zero blocks, and module-level cell filtrations of the
regular block, the complementary length-zero blocks, and each positive-length layer.

Both `CellResolution test K` (`resK`) and
`CellResolution test (LeftModule.cone (K.ofElement pt kO hkO hdeg))` (`resCone`) are derived from
this single structure, with no `∀ T`-quantification over right test modules. -/
structure PointedCounitResolution {C : DGCat k} {ι : Type} (test : ι → C.LeftModule)
    (K : C.LeftModule) (pt : C.Obj) (kO : (K.obj pt).V)
    (hkO : (K.obj pt).d kO = 0) (hdeg : kO ∈ (K.obj pt).deg 0 0) where
  /-- The counit bar-length filtration of `K` (X 6844–6847). -/
  barFilt : K.Filtration
  /-- Inclusion of the regular length-zero block `f_0 r_0 ≃ R'_o` (X 6852–6861). -/
  regular : (C.yoneda pt).Hom (barFilt.stage 0)
  /-- The regular summand sends the identity of `pt` to the empty filling `k_O` (X 6862–6866). -/
  regular_id : ((barFilt.incl 0).app pt).f ((regular.app pt).f (C.id pt)) = kO
  /-- The complementary length-zero blocks (X 6854–6856, 6866–6868). -/
  complement : C.LeftModule
  /-- Projection from length zero onto the complementary blocks. -/
  remainder : (barFilt.stage 0).Hom complement
  /-- Projection from length zero onto the regular block. -/
  regProj : (barFilt.stage 0).Hom (C.yoneda pt)
  /-- Inclusion of the complementary blocks into length zero. -/
  keep : complement.Hom (barFilt.stage 0)
  remainder_regular : ∀ c u, (remainder.app c).f ((regular.app c).f u) = 0
  regProj_regular : ∀ c u, (regProj.app c).f ((regular.app c).f u) = u
  remainder_keep : ∀ c b, (remainder.app c).f ((keep.app c).f b) = b
  split_zero : ∀ c a, (regular.app c).f ((regProj.app c).f a) +
    (keep.app c).f ((remainder.app c).f a) = a
  /-- The regular block is a shifted summand of a test module (the empty page `e_B ∪ e_C` at
  shift `0`, X 6857–6861). -/
  regularCell : ModuleCellComparison test (C.yoneda pt)
  /-- Cell filtration of the complementary length-zero blocks (X 6866–6868). -/
  complementCells : ModuleCellLayer test complement
  /-- Cell filtration of each positive-length layer `barFilt.layer (p + 1)` (X 6847–6851). -/
  positiveCells : ∀ p, ModuleCellLayer test (barFilt.layer (p + 1))

namespace PointedCounitResolution

variable {C : DGCat k} {ι : Type} {test : ι → C.LeftModule} {K : C.LeftModule}
  {pt : C.Obj} {kO : (K.obj pt).V} {hkO : (K.obj pt).d kO = 0}
  {hdeg : kO ∈ (K.obj pt).deg 0 0} (R : PointedCounitResolution test K pt kO hkO hdeg)

/-- Naturality propagates `regular_id` to every morphism from `pt`: the composite
`C.yoneda pt → barFilt.stage 0 → K` equals `K.ofElement pt kO hkO hdeg` (X 6860–6866). -/
theorem regular_eq (c : C.Obj) (x : (C.Hom pt c).V) :
    ((R.barFilt.incl 0).app c).f ((R.regular.app c).f x) =
      ((K.ofElement pt kO hkO hdeg).app c).f x := by
  have hact := LeftModule.counitVacuum_natural ((R.barFilt.incl 0).comp R.regular) pt c
    (C.id pt) kO R.regular_id x
  have hid : (C.yoneda pt).actL pt c x (C.id pt) = x := C.comp_id pt c x
  rw [hid] at hact
  exact hact

/-- The stage-zero filtration of `barFilt.stage 0` separating `C.yoneda pt` at index `0` from
the sublayers of `complementCells` at indices `n + 1`. -/
def stageZeroFilt : (R.barFilt.stage 0).Filtration :=
  splitStageZeroFiltration R.regular R.remainder R.remainder_regular R.regProj R.keep
    R.regProj_regular R.remainder_keep R.split_zero R.complementCells.filt

/-- The cells of the resolution of `K`. -/
def cellK : ℕ → ℕ → C.LeftModule
  | 0, 0 => C.yoneda pt
  | 0, n + 1 => R.complementCells.filt.layer n
  | p + 1, n => (R.positiveCells p).filt.layer n

/-- Module-level cell comparisons for the cells of `K`. -/
def cellKComp : ∀ p n, ModuleCellComparison test (R.cellK p n)
  | 0, 0 => R.regularCell
  | 0, n + 1 => R.complementCells.cell n
  | p + 1, n => (R.positiveCells p).cell n

private theorem resK_stageZero_filtered (T : C.RightModule) :
    GComplex.Filtered (barTensor T (R.barFilt.stage 0)) (fun n => barTensor T (R.cellK 0 n)) := by
  refine ⟨R.stageZeroFilt.test T, ?_, fun n => ?_⟩
  · change QuasiIsomorphic (barTensor T (C.yoneda pt)) (barTensor T (C.yoneda pt))
    exact ⟨barTensor T (C.yoneda pt), GComplex.Hom.id _, GComplex.Hom.id _,
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id,
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id⟩
  · change QuasiIsomorphic (barTensor T (R.complementCells.filt.layer n))
      (GComplex.cone ((R.stageZeroFilt.test T).next n))
    let pn : (R.stageZeroFilt.layer (n + 1)).Hom (R.complementCells.filt.layer n) :=
      splitStageZeroFiltration_layerProj R.regular R.remainder R.remainder_regular R.regProj R.keep
        R.regProj_regular R.remainder_keep R.split_zero R.complementCells.filt n
    have hpn : (barMap T pn).QuasiIso :=
      barMap_quasiIso T pn (splitStageZeroFiltration_layerProj_quasiIso R.regular R.remainder
        R.remainder_regular R.regProj R.keep R.regProj_regular R.remainder_keep R.split_zero
        R.complementCells.filt n)
    have hcone : (leftBarCone T (R.stageZeroFilt.next n)).QuasiIso :=
      leftBarCone_quasiIso T (R.stageZeroFilt.next n)
    have hcomp : ((barMap T pn).comp (leftBarCone T (R.stageZeroFilt.next n))).QuasiIso := by
      have heq : ((barMap T pn).comp (leftBarCone T (R.stageZeroFilt.next n))).mapH =
          (barMap T pn).mapH ∘ₗ (leftBarCone T (R.stageZeroFilt.next n)).mapH :=
        LinearMap.ext fun ξ => GComplex.Hom.mapH_comp _ _ ξ
      change Function.Bijective
        ((barMap T pn).comp (leftBarCone T (R.stageZeroFilt.next n))).mapH
      rw [heq]
      exact hpn.comp hcone
    exact ⟨GComplex.cone ((R.stageZeroFilt.test T).next n),
      (barMap T pn).comp (leftBarCone T (R.stageZeroFilt.next n)),
      GComplex.Hom.id _, hcomp,
      (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id⟩

/-- **Lemma X:11.2, first resolution**: the cell resolution of `K_O(e)_o` by the page-pair
tests (X 6844–6851). -/
def resK : CellResolution test K where
  cell := R.cellK
  label p n := (R.cellKComp p n).label
  shift p n := (R.cellKComp p n).shift
  filtration T := by
    refine ⟨R.barFilt.test T, R.resK_stageZero_filtered T, fun p => ?_⟩
    let f := leftBarCone T (R.barFilt.next p)
    have hf := leftBarCone_bijective T (R.barFilt.next p)
    let g := f.inverse hf
    have hg : g.QuasiIso := g.quasiIso_of_bijective (LinearEquiv.ofBijective f.f hf).symm.bijective
    exact ((R.positiveCells p).test_filtered T).of_quasiIso g hg
  retract p n T := (R.cellKComp p n).retract T

/-- The cells of the resolution of the vacuum cofiber. -/
def cellCone : ℕ → ℕ → C.LeftModule
  | 0, n => R.complementCells.filt.layer n
  | p + 1, n => (R.positiveCells p).filt.layer n

/-- Module-level cell comparisons for the cells of the vacuum cofiber. -/
def cellConeComp : ∀ p n, ModuleCellComparison test (R.cellCone p n)
  | 0, n => R.complementCells.cell n
  | p + 1, n => (R.positiveCells p).cell n

/-- **Lemma X:11.2, second resolution**: the cell resolution of the cofiber of `R'_o → K_O(e)_o`
obtained from the exact same pointed counit bar filtration by removing the length-zero regular
summand (X 6852–6870). -/
def resCone : CellResolution test (LeftModule.cone (K.ofElement pt kO hkO hdeg)) where
  cell := R.cellCone
  label p n := (R.cellConeComp p n).label
  shift p n := (R.cellConeComp p n).shift
  filtration T := by
    let Fcone := pointedConeFiltration R.barFilt pt kO hkO hdeg R.regular R.regular_eq
    refine ⟨Fcone.test T, ?_, fun p => ?_⟩
    · exact (R.complementCells.test_filtered T).of_quasiIso
        (barMap T (vacuumBlockSection R.regular R.keep))
        (barMap_quasiIso T _ (vacuumBlockSection_quasiIso R.regular R.remainder
          R.remainder_regular R.regProj R.keep R.regProj_regular R.remainder_keep R.split_zero))
    · let unitStage : ∀ q : ℕ, (C.yoneda pt).Hom (R.barFilt.stage q) := fun q =>
        Nat.rec R.regular (fun n prev => (R.barFilt.next n).comp prev) q
      have hsec := (R.positiveCells p).test_filtered T
      have h1 := hsec.of_quasiIso
        (barMap T (pointedLayerSection (unitStage p) (R.barFilt.next p)))
        (barMap_quasiIso T _ (pointedLayerSection_quasiIso (unitStage p) (R.barFilt.next p)))
      let f := leftBarCone T (Fcone.next p)
      have hf := leftBarCone_bijective T (Fcone.next p)
      let g := f.inverse hf
      have hg : g.QuasiIso :=
        g.quasiIso_of_bijective (LinearEquiv.ofBijective f.f hf).symm.bijective
      exact h1.of_quasiIso g hg
  retract p n T := (R.cellConeComp p n).retract T

/-- **Lemma X:11.2 / Theorem X:11.1**: if every page-pair test module has relative bound `0`,
then both `K` and the cofiber of `R'_o → K` have relative bound `0` (X 6840–6870). -/
theorem boundZero (R : PointedCounitResolution test K pt kO hkO hdeg)
    (h : ∀ l, (test l).HasRelativeBound 0) :
    K.HasRelativeBound 0 ∧
      (LeftModule.cone (K.ofElement pt kO hkO hdeg)).HasRelativeBound 0 :=
  ⟨R.resK.hasRelativeBound h, R.resCone.hasRelativeBound h⟩

/-- When the counit bar resolves a module `Kbar` equipped with an objectwise quasi-isomorphism
`aug : Kbar → K` sending the regular generator `regGen` to `kO` (X 6862–6866), both
`CellResolution`s transfer to `K` and its vacuum cofiber. -/
def resKOfAug {Kbar : C.LeftModule} {regGen : (Kbar.obj pt).V}
    {hreg : (Kbar.obj pt).d regGen = 0} {hregDeg : regGen ∈ (Kbar.obj pt).deg 0 0}
    (Rbar : PointedCounitResolution test Kbar pt regGen hreg hregDeg)
    (aug : Kbar.Hom K) (haug : ∀ c, (aug.app c).QuasiIso) :
    CellResolution test K :=
  Rbar.resK.ofQuasiIso aug haug

/-- Transfer of the cofiber cell resolution along an augmentation quasi-isomorphism
`aug : Kbar → K` carrying `regGen` to `kO` (X 6862–6870). -/
def resConeOfAug {Kbar : C.LeftModule} {regGen : (Kbar.obj pt).V}
    {hreg : (Kbar.obj pt).d regGen = 0} {hregDeg : regGen ∈ (Kbar.obj pt).deg 0 0}
    (Rbar : PointedCounitResolution test Kbar pt regGen hreg hregDeg)
    (aug : Kbar.Hom K) (haug : ∀ c, (aug.app c).QuasiIso)
    (hmarked : (aug.app pt).f regGen = kO) :
    CellResolution test (LeftModule.cone (K.ofElement pt kO hkO hdeg)) :=
  Rbar.resCone.ofQuasiIso
    (LeftModule.counitVacuumComparison aug pt regGen kO hreg hkO hregDeg hdeg hmarked)
    (fun c => GComplex.coneComparison_quasiIso _ _ _ _
      (LeftModule.counitVacuum_natural aug pt c regGen kO hmarked)
      ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) (haug c))

end PointedCounitResolution

end PageCalculation

end ExoticS4
