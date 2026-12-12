module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension
public import ExoticS4.Lib.Homological.DGCat.Bishift
public import ExoticS4.Lib.Homological.DGCat.BishiftCone
public import ExoticS4.Lib.Homological.DGCat.ConeExtension
public import ExoticS4.Lib.Homological.DGCat.RestrictionBound
public import ExoticS4.Lib.Homological.DGCat.ConeComposition
public import ExoticS4.Lib.Homological.DGCat.BarProduct
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Homological.DGCat.MarkedInduction
public import ExoticS4.Lib.Homological.DGCat.BarBishift
public import ExoticS4.Lib.Homological.DGCat.SectorInduction

/-!
# DG-category bishifts, bar cones, filtrations, and derived induction

This pure-library assembly unifies fifteen `ExoticS4.Lib.Homological.DGCat` leaves covering
commutative-square cone comparisons, left bar cones, tensor-left bimodule cofibers, left-module
suspensions and remainder projections, bigraded bishifts and shifted Yoneda representability,
cone/suspension bishift commutation, cone extensions and projections, strict restriction bounds,
cofiber composition bounds, finite bar products and joint quasi-isomorphisms, exhaustive module
filtrations and double filtrations, derived-induction cones, marked localization induction,
bar-bishift commutation, and sector-induction sections and augmentations:

1. **Section 1 — Cone Comparison, Left Bar Cone, Tensor-Left Cone & Suspension Package**
   (`ConeComparison`, `LeftBarCone`, `TensorLeftCone`, `LeftModuleSuspension`): functoriality,
   naturality, bigraded equivalences, acyclicity, and relative-bound transfer for
   `coneComparison`, naturality of `leftBarCone` with respect to `coneComparison`, objectwise and
   tested-bar equivalences for `Hom.tensorLeftCofiber`, exact cohomology-shift equivalences for
   `barTensorSuspend` and `LeftModule.suspend`, functorial suspension maps, and relative-bound
   transfer across `LeftModule.remainderProjection` (`ConeComparisonBarSuspensionPackage`).
2. **Section 2 — Bigraded Bishifts, Bishift Cones, Cone Extensions & Composition**
   (`Bishift`, `BishiftCone`, `ConeExtension`, `RestrictionBound`, `ConeComposition`): explicit
   chain-level module isomorphism `LeftModule.suspend L ≃ L.bishift (-1) 0` via the parity
   operator, diagonal-degree shift formulas `Hδ m (A⟨a, b⟩) = Hδ (m - (a + b)) A`, additivity and
   Yoneda round-trip for shifted representables, exact commutation of bishifts with cones,
   suspensions, and `coneComparison`, cohomology-vanishing existence criteria for
   `LeftModule.coneExtend`, full exactness characterization and `min`-bound composition for cones,
   and two-sided strict restriction of relative bounds and cones
   (`BishiftConeExtensionCompositionPackage`).
3. **Section 3 — Bar Product, Bar Module Filtration & Bar Bishift Commutation**
   (`BarProduct`, `BarModuleFiltration`, `BarBishift`): binary product splitting of `Hdeg`,
   `CohGE`, `Acyclic`, and `HasRelativeBound` on both sides, objectwise `JointlyQuasiIso` transfer
   and cancellation, relative-bound descent and lowest-degree stage-zero injectivity across single
   and double exhaustive module filtrations, bishifted and restricted module filtrations, and full
   bigraded/diagonal/relative-bound commutation of `barTensorBishift` and `tensorLeftBishift`
   (`BarProductFiltrationBishiftPackage`).
4. **Section 4 — Induced Cone, Marked Induction & Sector Induction Package**
   (`InducedCone`, `MarkedInduction`, `SectorInduction`): functoriality, naturality with
   `coneComparison`, bishift compatibility, and relative-bound transfer for
   `tensorLeftModuleCone`, tested and cone-tested `CohGE`/acyclicity/relative-bound propagation
   for `MarkedInduction` (including cap-map criteria and bishifted cones), length-zero pair
   round-trip and `inducedAug` evaluation of change-of-rings sections, identification of
   `inducedAug` with `inducedCapMap`, co-Yoneda detection, and joint quasi-isomorphism sector
   splitting (`InducedMarkedSectorPackage`).
5. **Section 5 — Master DGCat Bishift, Bar-Cone & Induction Unifying Assembly**: top-level bundled
   structure `DGCatBishiftBarConeMasterPackage` and four flagship master theorems uniting all
   fifteen leaves into one cohesive derived induction and cone-bound interface.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lib.Homological.DGCat.DGCatBishiftBarConeAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.GComplex
open ExoticS4.DGCat
open ExoticS4.Strict
open ExoticS4.Strict.Bimodule

set_option maxSynthPendingDepth 16

/-! ## Foundations: Quasi-isomorphisms, bigraded equivalences, and shifts -/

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

/-- Total cohomology equivalence induced by a quasi-isomorphism. -/
def mapHEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective f.mapH hf

/-- Homogeneous projection fixes cohomology classes already lying in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, _, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIso {f : GComplex.Hom A B} (hf : f.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (f.mapH.restrict fun _ hξ => f.mapH_mem_Hdeg hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hf.1 (congrArg Subtype.val he)),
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

/-- Quasi-isomorphic complexes (connected by a roof of quasi-isomorphisms) have equivalent
acyclicity. -/
theorem acyclic_iff_of_quasiIsomorphic (h : GComplex.QuasiIsomorphic A B) :
    A.Acyclic ↔ B.Acyclic := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact (acyclic_iff_of_quasiIso hf).symm.trans (acyclic_iff_of_quasiIso hg)

/-- Quasi-isomorphic complexes have equivalent diagonal cohomology bounds `CohGE n`. -/
theorem cohGE_iff_of_quasiIsomorphic (h : GComplex.QuasiIsomorphic A B) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact (cohGE_iff_of_quasiIso hf n).symm.trans (cohGE_iff_of_quasiIso hg n)

/-- A chain map is a quasi-isomorphism if and only if its mapping cone is acyclic. -/
theorem quasiIso_iff_acyclic_cone (f : GComplex.Hom A B) :
    f.QuasiIso ↔ (GComplex.cone f).Acyclic :=
  ⟨f.acyclic_cone, f.quasiIso_of_acyclic_cone⟩

/-- An acyclic complex satisfies `CohGE n` for every integer `n`. -/
theorem cohGE_of_acyclic {A : GComplex k} (hA : A.Acyclic) (n : ℤ) : A.CohGE n := by
  intro i _
  rw [eq_bot_iff]
  intro ξ _
  exact (Submodule.mem_bot k).mpr (hA ξ)

/-- The parity operator gives a chain isomorphism `A.shift → A.bishift (-1) 0`. -/
def shiftToBishift (A : GComplex k) : GComplex.Hom A.shift (A.bishift (-1) 0) where
  f := A.sgn
  comm := LinearMap.ext fun (x : A.V) => by
    change A.sgn (-A.d x) = A.d (A.sgn x)
    exact (map_neg A.sgn (A.d x)).trans (GComplex.d_sgn A x).symm
  deg_le h q x hx := by
    change A.sgn x ∈ A.deg (h - -1) (q - 0)
    rw [sub_neg_eq_add, sub_zero]
    exact A.sgn_mem hx

/-- The parity operator gives the inverse chain isomorphism `A.bishift (-1) 0 → A.shift`. -/
def bishiftToShift (A : GComplex k) : GComplex.Hom (A.bishift (-1) 0) A.shift where
  f := A.sgn
  comm := LinearMap.ext fun (x : A.V) => by
    change A.sgn (A.d x) = -A.d (A.sgn x)
    rw [GComplex.d_sgn, neg_neg]
  deg_le h q x hx := by
    have hx' : x ∈ A.deg (h - -1) (q - 0) := hx
    rw [sub_neg_eq_add, sub_zero] at hx'
    exact A.sgn_mem hx'

/-- `shiftToBishift` is bijective on chains and hence a quasi-isomorphism. -/
theorem shiftToBishift_quasiIso (A : GComplex k) : (shiftToBishift A).QuasiIso :=
  (shiftToBishift A).quasiIso_of_bijective
    ⟨Function.LeftInverse.injective A.sgn_sgn, Function.RightInverse.surjective A.sgn_sgn⟩

/-- `bishiftToShift` is bijective on chains and hence a quasi-isomorphism. -/
theorem bishiftToShift_quasiIso (A : GComplex k) : (bishiftToShift A).QuasiIso :=
  (bishiftToShift A).quasiIso_of_bijective
    ⟨Function.LeftInverse.injective A.sgn_sgn, Function.RightInverse.surjective A.sgn_sgn⟩

/-- Bigraded cohomology equivalence `H^{h - a, q - b}(A) ≃ₗ[k] H^{h, q}(A⟨a, b⟩)`. -/
def bishiftHdegEquiv (A : GComplex k) (a b h q : ℤ) :
    A.Hdeg (h - a) (q - b) ≃ₗ[k] (A.bishift a b).Hdeg h q where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Acyclicity is invariant under bigraded shifts. -/
theorem bishift_acyclic_iff (A : GComplex k) (a b : ℤ) :
    (A.bishift a b).Acyclic ↔ A.Acyclic :=
  Iff.rfl

/-- Bigraded cohomology equivalence `H^{h, q}(A[1]) ≃ₗ[k] H^{h + 1, q}(A)`. -/
def shiftHdegEquiv (A : GComplex k) (h q : ℤ) : A.shift.Hdeg h q ≃ₗ[k] A.Hdeg (h + 1) q :=
  ((hdegEquivOfQuasiIso (shiftToBishift_quasiIso A) h q).trans
    (bishiftHdegEquiv A (-1) 0 h q).symm).trans
    (LinearEquiv.ofEq _ _ (by rw [sub_neg_eq_add, sub_zero]))

/-- Diagonal cohomology of a bigraded shift shifts index by `a + b`. -/
theorem bishift_Hδ_eq (A : GComplex k) (a b m : ℤ) :
    (A.bishift a b).Hδ m = A.Hδ (m - (a + b)) := by
  unfold GComplex.Hδ
  refine le_antisymm ?_ ?_
  · refine iSup_le fun h => ?_
    rw [GComplex.bishift_Hdeg]
    refine le_iSup_of_le (h - a) ?_
    have heq : m - h - b = m - (a + b) - (h - a) := by ring
    rw [heq]
    exact le_rfl
  · refine iSup_le fun h => ?_
    refine le_iSup_of_le (h + a) ?_
    rw [GComplex.bishift_Hdeg]
    have h1 : h + a - a = h := by ring
    have h2 : m - (h + a) - b = m - (a + b) - h := by ring
    rw [h1, h2]
    exact le_rfl

/-- A bigraded shift `A⟨a, b⟩` satisfies `CohGE n` iff `A` satisfies `CohGE (n - (a + b))`. -/
theorem bishift_cohGE_iff (A : GComplex k) (a b n : ℤ) :
    (A.bishift a b).CohGE n ↔ A.CohGE (n - (a + b)) := by
  constructor
  · intro hA m hm
    have h := hA (m + (a + b)) (by omega)
    rw [bishift_Hδ_eq, add_sub_cancel_right] at h
    exact h
  · intro hA m hm
    rw [bishift_Hδ_eq]
    exact hA (m - (a + b)) (by omega)

/-- The suspension `A[1]` satisfies `CohGE n` iff `A` satisfies `CohGE (n + 1)`. -/
theorem shift_cohGE_iff (A : GComplex k) (n : ℤ) :
    A.shift.CohGE n ↔ A.CohGE (n + 1) := by
  rw [cohGE_iff_of_quasiIso (shiftToBishift_quasiIso A) n, bishift_cohGE_iff]
  have heq : n - (-1 + 0) = n + 1 := by ring
  rw [heq]

/-- The suspension `A[1]` is acyclic iff `A` is acyclic. -/
theorem shift_acyclic_iff (A : GComplex k) : A.shift.Acyclic ↔ A.Acyclic :=
  (acyclic_iff_of_quasiIso (shiftToBishift_quasiIso A)).trans (bishift_acyclic_iff A (-1) 0)

/-- Identity map of a right dg module. -/
def rightHomId {C : DGCat k} (M : C.RightModule) : M.Hom M where
  app c := GComplex.Hom.id (M.obj c)
  natural _ _ _ _ := rfl

/-- Composition of maps of right dg modules. -/
def rightHomComp {C : DGCat k} {M M' M'' : C.RightModule}
    (ψ : M'.Hom M'') (φ : M.Hom M') : M.Hom M'' where
  app c := (ψ.app c).comp (φ.app c)
  natural a b f x := by
    change (ψ.app a).f ((φ.app a).f (M.actR a b x f)) =
      M''.actR a b ((ψ.app b).f ((φ.app b).f x)) f
    rw [φ.app_actR, ψ.app_actR]

end Foundations

/-! ## Section 1: Cone Comparison, Left Bar Cone, Tensor-Left Cone & Suspension Package -/

section ConeComparisonBarSuspension

variable {k : Type} [CommRing k]

/-! ### 1.1 Functoriality and quasi-isomorphism transfer for `coneComparison` -/

/-- `coneComparison` on an identity square is the identity on chains. -/
theorem coneComparison_id_apply {A B : GComplex k} (f : GComplex.Hom A B)
    (p : (GComplex.cone f).V) :
    (GComplex.coneComparison f f (GComplex.Hom.id A) (GComplex.Hom.id B)
      (fun _ => rfl)).f p = p := by
  rcases p with ⟨a, b⟩
  rfl

/-- `coneComparison` respects vertical composition of commutative squares on chains. -/
theorem coneComparison_comp_apply {A B A' B' A'' B'' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B') (h : GComplex.Hom A'' B'')
    (u₁ : GComplex.Hom A A') (v₁ : GComplex.Hom B B')
    (w₁ : ∀ a, v₁.f (f.f a) = g.f (u₁.f a))
    (u₂ : GComplex.Hom A' A'') (v₂ : GComplex.Hom B' B'')
    (w₂ : ∀ a, v₂.f (g.f a) = h.f (u₂.f a))
    (p : (GComplex.cone f).V) :
    (GComplex.coneComparison g h u₂ v₂ w₂).f
        ((GComplex.coneComparison f g u₁ v₁ w₁).f p) =
      (GComplex.coneComparison f h (u₂.comp u₁) (v₂.comp v₁)
        (fun a => (congrArg v₂.f (w₁ a)).trans (w₂ (u₁.f a)))).f p := by
  rcases p with ⟨a, b⟩
  rfl

/-- `coneComparison` commutes with `coneIncl` at the chain level. -/
theorem coneComparison_coneIncl_apply {A B A' B' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (u : GComplex.Hom A A') (v : GComplex.Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a)) (b : B.V) :
    (GComplex.coneComparison f g u v w).f ((GComplex.coneIncl f).f b) =
      (GComplex.coneIncl g).f (v.f b) := by
  change (u.f 0, v.f b) = (0, v.f b)
  rw [map_zero]

/-- `coneComparison` commutes with `coneIncl` on cohomology. -/
theorem coneComparison_coneIncl_mapH {A B A' B' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (u : GComplex.Hom A A') (v : GComplex.Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a)) (ξ : B.H) :
    (GComplex.coneComparison f g u v w).mapH ((GComplex.coneIncl f).mapH ξ) =
      (GComplex.coneIncl g).mapH (v.mapH ξ) :=
  mapH_square_of_chain (coneComparison_coneIncl_apply f g u v w) ξ

/-- Bigraded cohomology equivalence induced by a quasi-isomorphic commutative square. -/
def coneComparisonHdegEquiv {A B A' B' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (u : GComplex.Hom A A') (v : GComplex.Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a))
    (hu : u.QuasiIso) (hv : v.QuasiIso) (h q : ℤ) :
    (GComplex.cone f).Hdeg h q ≃ₗ[k] (GComplex.cone g).Hdeg h q :=
  hdegEquivOfQuasiIso (GComplex.coneComparison_quasiIso f g u v w hu hv) h q

/-- Acyclicity of cones transfers across a quasi-isomorphic commutative square. -/
theorem coneComparison_acyclic_iff {A B A' B' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (u : GComplex.Hom A A') (v : GComplex.Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a))
    (hu : u.QuasiIso) (hv : v.QuasiIso) :
    (GComplex.cone f).Acyclic ↔ (GComplex.cone g).Acyclic :=
  acyclic_iff_of_quasiIso (GComplex.coneComparison_quasiIso f g u v w hu hv)

/-- Diagonal cohomology lower bounds transfer across a quasi-isomorphic commutative square. -/
theorem coneComparison_cohGE_iff {A B A' B' : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A' B')
    (u : GComplex.Hom A A') (v : GComplex.Hom B B')
    (w : ∀ a, v.f (f.f a) = g.f (u.f a))
    (hu : u.QuasiIso) (hv : v.QuasiIso) (n : ℤ) :
    (GComplex.cone f).CohGE n ↔ (GComplex.cone g).CohGE n :=
  cohGE_iff_of_quasiIso (GComplex.coneComparison_quasiIso f g u v w hu hv) n

/-- Objectwise quasi-isomorphisms in a commutative square of left modules induce an objectwise
quasi-isomorphism of left-module cones. -/
theorem leftModule_coneComparison_quasiIso {C : DGCat k} {L M L' M' : C.LeftModule}
    (f : L.Hom M) (g : L'.Hom M') (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (hu : ∀ a, (u.app a).QuasiIso) (hv : ∀ a, (v.app a).QuasiIso) (a : C.Obj) :
    ((LeftModule.coneComparison f g u v w).app a).QuasiIso :=
  GComplex.coneComparison_quasiIso (f.app a) (g.app a) (u.app a) (v.app a) (w a) (hu a) (hv a)

/-- Objectwise quasi-isomorphisms in a commutative square of right modules induce an objectwise
quasi-isomorphism of right-module cones. -/
theorem rightModule_coneComparison_quasiIso {C : DGCat k} {L M L' M' : C.RightModule}
    (f : L.Hom M) (g : L'.Hom M') (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (hu : ∀ a, (u.app a).QuasiIso) (hv : ∀ a, (v.app a).QuasiIso) (a : C.Obj) :
    ((RightModule.coneComparison f g u v w).app a).QuasiIso :=
  GComplex.coneComparison_quasiIso (f.app a) (g.app a) (u.app a) (v.app a) (w a) (hu a) (hv a)

/-- Over a field, relative bounds of left-module cones transfer across any objectwise
quasi-isomorphic commutative square. -/
theorem leftModule_coneComparison_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L M L' M' : C.LeftModule} (f : L.Hom M) (g : L'.Hom M') (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (hu : ∀ a, (u.app a).QuasiIso) (hv : ∀ a, (v.app a).QuasiIso) (n : ℤ) :
    (LeftModule.cone f).HasRelativeBound n ↔ (LeftModule.cone g).HasRelativeBound n :=
  LeftModule.HasRelativeBound.of_quasiIso (LeftModule.coneComparison f g u v w)
    (leftModule_coneComparison_quasiIso f g u v w hu hv) n

/-- Over a field, relative bounds of right-module cones transfer across any objectwise
quasi-isomorphic commutative square. -/
theorem rightModule_coneComparison_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L M L' M' : C.RightModule} (f : L.Hom M) (g : L'.Hom M') (u : L.Hom L') (v : M.Hom M')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (hu : ∀ a, (u.app a).QuasiIso) (hv : ∀ a, (v.app a).QuasiIso) (n : ℤ) :
    (RightModule.cone f).HasRelativeBound n ↔ (RightModule.cone g).HasRelativeBound n :=
  RightModule.HasRelativeBound.of_quasiIso (RightModule.coneComparison f g u v w)
    (rightModule_coneComparison_quasiIso f g u v w hu hv) n

/-! ### 1.2 Left bar cone equivalence and naturality with `coneComparison` -/

/-- Total cohomology equivalence `(cone (barMap M φ)).H ≃ₗ[k] (barTensor M (cone φ)).H`. -/
def leftBarConeEquiv {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule} (φ : L.Hom L') :
    (GComplex.cone (barMap M φ)).H ≃ₗ[k] (barTensor M (LeftModule.cone φ)).H :=
  mapHEquivOfQuasiIso (leftBarCone_quasiIso M φ)

/-- Bigraded cohomology equivalence
`(cone (barMap M φ)).Hdeg h q ≃ₗ[k] (barTensor M (cone φ)).Hdeg h q`. -/
def leftBarConeHdegEquiv {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (h q : ℤ) :
    (GComplex.cone (barMap M φ)).Hdeg h q ≃ₗ[k]
      (barTensor M (LeftModule.cone φ)).Hdeg h q :=
  hdegEquivOfQuasiIso (leftBarCone_quasiIso M φ) h q

/-- `barTensor M (LeftModule.cone φ)` is acyclic iff `cone (barMap M φ)` is acyclic. -/
theorem leftBarCone_acyclic_iff {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') :
    (GComplex.cone (barMap M φ)).Acyclic ↔ (barTensor M (LeftModule.cone φ)).Acyclic :=
  acyclic_iff_of_quasiIso (leftBarCone_quasiIso M φ)

/-- `barMap M φ` is a quasi-isomorphism iff `barTensor M (LeftModule.cone φ)` is acyclic. -/
theorem barMap_quasiIso_iff_barTensor_cone_acyclic {C : DGCat k} (M : C.RightModule)
    {L L' : C.LeftModule} (φ : L.Hom L') :
    (barMap M φ).QuasiIso ↔ (barTensor M (LeftModule.cone φ)).Acyclic :=
  (quasiIso_iff_acyclic_cone (barMap M φ)).trans (leftBarCone_acyclic_iff M φ)

/-- Diagonal cohomology lower bounds of `cone (barMap M φ)` and
`barTensor M (LeftModule.cone φ)` coincide. -/
theorem leftBarCone_cohGE_iff {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (n : ℤ) :
    (GComplex.cone (barMap M φ)).CohGE n ↔ (barTensor M (LeftModule.cone φ)).CohGE n :=
  cohGE_iff_of_quasiIso (leftBarCone_quasiIso M φ) n

/-- Testing a commutative square of left modules produces a commutative square of `barMap`s. -/
theorem barMap_square {C : DGCat k} (M : C.RightModule) {L P L' P' : C.LeftModule}
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (x : (barTensor M L).V) :
    (barMap M v).f ((barMap M f).f x) = (barMap M g).f ((barMap M u).f x) := by
  simp only [barMap_f]
  rw [barMapV_comp false false M, barMapV_comp false false M]
  exact barMapV_congr false M w x

/-- **Naturality of `leftBarCone` with respect to `coneComparison`**: testing the module
`coneComparison` intertwines `leftBarCone` with the chain-level `coneComparison` of tested
maps. -/
theorem leftBarCone_natural_coneComparison {C : DGCat k} (M : C.RightModule)
    {L P L' P' : C.LeftModule} (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (p : (GComplex.cone (barMap M f)).V) :
    (barMap M (LeftModule.coneComparison f g u v w)).f ((leftBarCone M f).f p) =
      (leftBarCone M g).f
        ((GComplex.coneComparison (barMap M f) (barMap M g) (barMap M u) (barMap M v)
          (barMap_square M f g u v w)).f p) := by
  rcases p with ⟨x, y⟩
  change (barMap M (LeftModule.coneComparison f g u v w)).f (barConeJ M f x + barConeI M f y) =
    barConeJ M g ((barMap M u).f x) + barConeI M g ((barMap M v).f y)
  rw [map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · change barMapV false M (fun a => ((LeftModule.coneComparison f g u v w).app a).f)
        (barMapV true M (coneJ f) x) =
      barMapV true M (coneJ g) (barMapV false M (fun a => (u.app a).f) x)
    rw [barMapV_comp false true M, barMapV_comp true false M]
    refine barMapV_congr true M (fun a z => ?_) x
    change ((u.app a).f z, (v.app a).f 0) = ((u.app a).f z, 0)
    rw [map_zero]
  · change barMapV false M (fun a => ((LeftModule.coneComparison f g u v w).app a).f)
        (barMapV false M (coneI f) y) =
      barMapV false M (coneI g) (barMapV false M (fun a => (v.app a).f) y)
    rw [barMapV_comp false false M, barMapV_comp false false M]
    refine barMapV_congr false M (fun a z => ?_) y
    change ((u.app a).f 0, (v.app a).f z) = (0, (v.app a).f z)
    rw [map_zero]

/-- If `barMap M u` and `barMap M v` are quasi-isomorphisms in a commutative square of left
modules, then `barMap M (LeftModule.coneComparison f g u v w)` is also a quasi-isomorphism. -/
theorem barMap_coneComparison_quasiIso {C : DGCat k} (M : C.RightModule)
    {L P L' P' : C.LeftModule} (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    (hu : (barMap M u).QuasiIso) (hv : (barMap M v).QuasiIso) :
    (barMap M (LeftModule.coneComparison f g u v w)).QuasiIso := by
  have hcomp : ((barMap M (LeftModule.coneComparison f g u v w)).comp
      (leftBarCone M f)).QuasiIso := by
    rw [quasiIso_congr
      (g := (leftBarCone M g).comp
        (GComplex.coneComparison (barMap M f) (barMap M g) (barMap M u) (barMap M v)
          (barMap_square M f g u v w)))
      (leftBarCone_natural_coneComparison M f g u v w)]
    exact quasiIso_comp
      (GComplex.coneComparison_quasiIso _ _ _ _ (barMap_square M f g u v w) hu hv)
      (leftBarCone_quasiIso M g)
  exact quasiIso_of_comp_left hcomp (leftBarCone_quasiIso M f)

/-! ### 1.3 Tensor-left bimodule cofibers and bar-cone equivalences -/

/-- Bigraded cohomology equivalence between the evaluated bimodule cofiber
`φ.cofiber.tensorLeft X` and the left-module cone `LeftModule.cone (φ.tensorLeft X)`. -/
def tensorLeftCofiberHdegEquiv {C D : DGCat k} {P Q : Bimodule C D} (φ : Bimodule.Hom P Q)
    (X : C.LeftModule) (d : D.Obj) (h q : ℤ) :
    ((φ.cofiber.tensorLeft X).obj d).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone (φ.tensorLeft X)).obj d).Hdeg h q :=
  hdegEquivOfQuasiIso (φ.tensorLeftCofiber_quasiIso X d) h q

/-- Objectwise acyclicity equivalence for `Hom.tensorLeftCofiber`. -/
theorem tensorLeftCofiber_acyclic_iff {C D : DGCat k} {P Q : Bimodule C D}
    (φ : Bimodule.Hom P Q) (X : C.LeftModule) (d : D.Obj) :
    ((φ.cofiber.tensorLeft X).obj d).Acyclic ↔
      ((LeftModule.cone (φ.tensorLeft X)).obj d).Acyclic :=
  acyclic_iff_of_quasiIso (φ.tensorLeftCofiber_quasiIso X d)

/-- Objectwise `CohGE` equivalence for `Hom.tensorLeftCofiber`. -/
theorem tensorLeftCofiber_cohGE_iff {C D : DGCat k} {P Q : Bimodule C D}
    (φ : Bimodule.Hom P Q) (X : C.LeftModule) (n : ℤ) :
    (φ.cofiber.tensorLeft X).CohGE n ↔ (LeftModule.cone (φ.tensorLeft X)).CohGE n :=
  ⟨fun h d => (cohGE_iff_of_quasiIso (φ.tensorLeftCofiber_quasiIso X d) n).mp (h d),
   fun h d => (cohGE_iff_of_quasiIso (φ.tensorLeftCofiber_quasiIso X d) n).mpr (h d)⟩

/-- Over a field, `φ.cofiber.tensorLeft X` and `LeftModule.cone (φ.tensorLeft X)` share the
exact same relative bounds. -/
theorem tensorLeftCofiber_hasRelativeBound_iff {K : Type} [Field K] {C D : DGCat K}
    {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) (X : C.LeftModule) (n : ℤ) :
    (φ.cofiber.tensorLeft X).HasRelativeBound n ↔
      (LeftModule.cone (φ.tensorLeft X)).HasRelativeBound n :=
  LeftModule.HasRelativeBound.of_quasiIso (φ.tensorLeftCofiber X)
    (φ.tensorLeftCofiber_quasiIso X) n

/-- Over a field, testing the bimodule cofiber `φ.cofiber.tensorLeft X` against any right
`D`-module `M` is bigraded quasi-isomorphic to `cone (barMap M (φ.tensorLeft X))`. -/
def barTensorTensorLeftCofiberHdegEquiv {K : Type} [Field K] {C D : DGCat K}
    {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) (X : C.LeftModule) (M : D.RightModule)
    (h q : ℤ) :
    (barTensor M (φ.cofiber.tensorLeft X)).Hdeg h q ≃ₗ[K]
      (GComplex.cone (barMap M (φ.tensorLeft X))).Hdeg h q :=
  (hdegEquivOfQuasiIso
    (barMap_quasiIso M (φ.tensorLeftCofiber X) (φ.tensorLeftCofiber_quasiIso X)) h q).trans
    (leftBarConeHdegEquiv M (φ.tensorLeft X) h q).symm

/-- Over a field, `barTensor M (φ.cofiber.tensorLeft X)` satisfies `CohGE n` iff
`cone (barMap M (φ.tensorLeft X))` does. -/
theorem barTensor_tensorLeftCofiber_cohGE_iff {K : Type} [Field K] {C D : DGCat K}
    {P Q : Bimodule C D} (φ : Bimodule.Hom P Q) (X : C.LeftModule) (M : D.RightModule)
    (n : ℤ) :
    (barTensor M (φ.cofiber.tensorLeft X)).CohGE n ↔
      (GComplex.cone (barMap M (φ.tensorLeft X))).CohGE n :=
  (cohGE_iff_of_quasiIso
    (barMap_quasiIso M (φ.tensorLeftCofiber X) (φ.tensorLeftCofiber_quasiIso X)) n).trans
    (leftBarCone_cohGE_iff M (φ.tensorLeft X) n).symm

/-! ### 1.4 Left-module suspension, `barTensorSuspend`, and `remainderProjection` -/

/-- Functorial suspension of a left-module morphism: the same underlying linear map, shifted
in bidegree. -/
def suspendMap {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L') :
    L.suspend.Hom L'.suspend where
  app c :=
    { f := (φ.app c).f
      comm := LinearMap.ext fun (x : (L.obj c).V) => by
        change (φ.app c).f (-(L.obj c).d x) = -(L'.obj c).d ((φ.app c).f x)
        rw [map_neg, (φ.app c).comm_apply]
      deg_le := fun h q x hx => (φ.app c).deg_le (h + 1) q hx }
  natural a b g (x : (L.obj a).V) := by
    change (φ.app b).f (L.suspend.actL a b g x) = L'.suspend.actL a b g ((φ.app a).f x)
    rw [L.suspend_actL, L'.suspend_actL]
    exact φ.app_actL a b ((C.Hom a b).sgn g) x

/-- `barTensorSuspend` is a quasi-isomorphism over any commutative ring. -/
theorem barTensorSuspend_quasiIso {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) :
    (barTensorSuspend M L).QuasiIso :=
  (barTensorSuspend M L).quasiIso_of_bijective (barTensorSuspend_bijective M L)

/-- Bigraded cohomology equivalence
`H^{h + 1, q}(barTensor M L) ≃ₗ[k] H^{h, q}(barTensor M L.suspend)`. -/
def barTensorSuspendHdegEquiv {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (h q : ℤ) :
    (barTensor M L).Hdeg (h + 1) q ≃ₗ[k] (barTensor M L.suspend).Hdeg h q :=
  (shiftHdegEquiv (barTensor M L) h q).symm.trans
    (hdegEquivOfQuasiIso (barTensorSuspend_quasiIso M L) h q)

/-- Naturality of `barTensorSuspend` with respect to `suspendMap φ` on chains. -/
theorem barTensorSuspend_natural {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (x : (barTensor M L).V) :
    (barMap M (suspendMap φ)).f ((barTensorSuspend M L).f x) =
      (barTensorSuspend M L').f ((barMap M φ).f x) :=
  (barMapV_comp false true M (L := L) (L' := L.suspend) (L'' := L'.suspend)
    (fun c => ((suspendMap φ).app c).f) (fun _ => LinearMap.id) x).trans
    ((barMapV_congr true M (L := L) (L' := L'.suspend) (fun _ _ => rfl) x).trans
      (barMapV_comp true false M (L := L) (L' := L') (L'' := L'.suspend)
        (fun _ => LinearMap.id) (fun c => (φ.app c).f) x).symm)

/-- Testing a suspended left module shifts the diagonal cohomology bound by `+1`. -/
theorem barTensorSuspend_cohGE_iff {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (n : ℤ) :
    (barTensor M L.suspend).CohGE n ↔ (barTensor M L).CohGE (n + 1) :=
  (cohGE_iff_of_quasiIso (barTensorSuspend_quasiIso M L) n).symm.trans
    (shift_cohGE_iff (barTensor M L) n)

/-- Testing a suspended left module preserves and reflects acyclicity. -/
theorem barTensorSuspend_acyclic_iff {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) :
    (barTensor M L.suspend).Acyclic ↔ (barTensor M L).Acyclic :=
  (acyclic_iff_of_quasiIso (barTensorSuspend_quasiIso M L)).symm.trans
    (shift_acyclic_iff (barTensor M L))

/-- A left module's suspension has relative bound `n` iff the module has relative bound `n + 1`. -/
theorem leftModule_suspend_hasRelativeBound_iff {C : DGCat k} (L : C.LeftModule) (n : ℤ) :
    L.suspend.HasRelativeBound n ↔ L.HasRelativeBound (n + 1) :=
  ⟨fun h M hM => (barTensorSuspend_cohGE_iff M L n).mp (h M hM),
   fun h M hM => (barTensorSuspend_cohGE_iff M L n).mpr (h M hM)⟩

/-- If `v ∘ u` is an objectwise quasi-isomorphism of left modules, then
`LeftModule.remainderProjection u v : cone v → (cone u).suspend` is an objectwise
quasi-isomorphism. -/
theorem leftModule_remainderProjection_quasiIso {C : DGCat k} {L P Q : C.LeftModule}
    (u : L.Hom P) (v : P.Hom Q) (h : ∀ c, ((v.comp u).app c).QuasiIso) (c : C.Obj) :
    ((LeftModule.remainderProjection u v).app c).QuasiIso :=
  GComplex.remainderProjection_quasiIso (u.app c) (v.app c) (h c)

/-- Over a field, if `v ∘ u` is an objectwise quasi-isomorphism of left modules, then the tested
cofiber of `v` has diagonal bound `n` iff the tested cofiber of `u` has diagonal bound `n + 1`. -/
theorem barTensor_remainderProjection_cohGE_iff {K : Type} [Field K] {C : DGCat K}
    {L P Q : C.LeftModule} (u : L.Hom P) (v : P.Hom Q)
    (h : ∀ c, ((v.comp u).app c).QuasiIso) (M : C.RightModule) (n : ℤ) :
    (barTensor M (LeftModule.cone v)).CohGE n ↔
      (barTensor M (LeftModule.cone u)).CohGE (n + 1) :=
  (cohGE_iff_of_quasiIso
    (barMap_quasiIso M (LeftModule.remainderProjection u v)
      (leftModule_remainderProjection_quasiIso u v h)) n).trans
    (barTensorSuspend_cohGE_iff M (LeftModule.cone u) n)

/-- Over a field, if `v ∘ u` is an objectwise quasi-isomorphism of left modules, then
`LeftModule.cone v` has relative bound `n` iff `LeftModule.cone u` has relative bound `n + 1`. -/
theorem leftModule_remainderProjection_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L P Q : C.LeftModule} (u : L.Hom P) (v : P.Hom Q)
    (h : ∀ c, ((v.comp u).app c).QuasiIso) (n : ℤ) :
    (LeftModule.cone v).HasRelativeBound n ↔ (LeftModule.cone u).HasRelativeBound (n + 1) :=
  (LeftModule.HasRelativeBound.of_quasiIso (LeftModule.remainderProjection u v)
    (leftModule_remainderProjection_quasiIso u v h) n).trans
    (leftModule_suspend_hasRelativeBound_iff (LeftModule.cone u) n)

/-! ### 1.5 Bundled Section 1 Package -/

/-- Bundled package uniting `ConeComparison`, `LeftBarCone`, `TensorLeftCone`, and
`LeftModuleSuspension` for a commutative square of left modules, a bimodule morphism evaluated on
a left module, and a split composite `v ∘ u` of left modules over a field. -/
structure ConeComparisonBarSuspensionPackage {K : Type} [Field K] {C D : DGCat K}
    {L P L' P' Q : C.LeftModule} (M : C.RightModule) (M' : D.RightModule)
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    {B₁ B₂ : Bimodule C D} (φ : Bimodule.Hom B₁ B₂)
    (u₀ : L.Hom P) (v₀ : P.Hom Q) where
  /-- Naturality of `leftBarCone` against `coneComparison` on chains. -/
  leftBarNatural :
    ∀ p, (barMap M (LeftModule.coneComparison f g u v w)).f ((leftBarCone M f).f p) =
      (leftBarCone M g).f
        ((GComplex.coneComparison (barMap M f) (barMap M g) (barMap M u) (barMap M v)
          (barMap_square M f g u v w)).f p)
  /-- Acyclicity equivalence `barMap M f` quasi-iso iff tested module cone acyclic. -/
  barConeAcyclic : (barMap M f).QuasiIso ↔ (barTensor M (LeftModule.cone f)).Acyclic
  /-- Bigraded equivalence for `leftBarCone`. -/
  leftBarHdeg : ∀ h q,
    (GComplex.cone (barMap M f)).Hdeg h q ≃ₗ[K] (barTensor M (LeftModule.cone f)).Hdeg h q
  /-- Relative-bound equivalence between bimodule cofiber tensor and left-module cone. -/
  tensorLeftCofiberBound : ∀ n,
    (φ.cofiber.tensorLeft L).HasRelativeBound n ↔
      (LeftModule.cone (φ.tensorLeft L)).HasRelativeBound n
  /-- Tested-bar `CohGE` equivalence for the bimodule cofiber. -/
  barTensorCofiberCohGE : ∀ n,
    (barTensor M' (φ.cofiber.tensorLeft L)).CohGE n ↔
      (GComplex.cone (barMap M' (φ.tensorLeft L))).CohGE n
  /-- Bigraded equivalence for `barTensorSuspend`. -/
  suspendHdeg : ∀ h q,
    (barTensor M L).Hdeg (h + 1) q ≃ₗ[K] (barTensor M L.suspend).Hdeg h q
  /-- Relative-bound shift for `LeftModule.suspend`. -/
  suspendBound : ∀ n, L.suspend.HasRelativeBound n ↔ L.HasRelativeBound (n + 1)
  /-- Relative-bound shift for `LeftModule.remainderProjection` when `v₀ ∘ u₀` is an objectwise
  quasi-isomorphism. -/
  remainderBound : (∀ c, ((v₀.comp u₀).app c).QuasiIso) →
    ∀ n, (LeftModule.cone v₀).HasRelativeBound n ↔ (LeftModule.cone u₀).HasRelativeBound (n + 1)

/-- Canonical constructor for `ConeComparisonBarSuspensionPackage`. -/
def mkConeComparisonBarSuspensionPackage {K : Type} [Field K] {C D : DGCat K}
    {L P L' P' Q : C.LeftModule} (M : C.RightModule) (M' : D.RightModule)
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ a x, (v.app a).f ((f.app a).f x) = (g.app a).f ((u.app a).f x))
    {B₁ B₂ : Bimodule C D} (φ : Bimodule.Hom B₁ B₂)
    (u₀ : L.Hom P) (v₀ : P.Hom Q) :
    ConeComparisonBarSuspensionPackage M M' f g u v w φ u₀ v₀ where
  leftBarNatural := leftBarCone_natural_coneComparison M f g u v w
  barConeAcyclic := barMap_quasiIso_iff_barTensor_cone_acyclic M f
  leftBarHdeg := leftBarConeHdegEquiv M f
  tensorLeftCofiberBound := tensorLeftCofiber_hasRelativeBound_iff φ L
  barTensorCofiberCohGE := barTensor_tensorLeftCofiber_cohGE_iff φ L M'
  suspendHdeg := barTensorSuspendHdegEquiv M L
  suspendBound := leftModule_suspend_hasRelativeBound_iff L
  remainderBound h := leftModule_remainderProjection_hasRelativeBound_iff u₀ v₀ h

end ConeComparisonBarSuspension

/-! ## Section 2: Bigraded Bishifts, Bishift Cones, Cone Extensions & Composition -/

section BishiftConeExtensionComposition

variable {k : Type} [CommRing k]

/-! ### 2.1 Bigraded shifts, explicit suspension-bishift isomorphism, and shifted Yoneda -/

/-- **Explicit left-module isomorphism `L.suspend → L.bishift (-1) 0`** via the parity operator
of `L`, realizing the remark in `Bishift` connecting `LeftModule.suspend` with `bishift (-1) 0`. -/
def leftModuleSuspendToBishift {C : DGCat k} (L : C.LeftModule) :
    L.suspend.Hom (L.bishift (-1) 0) where
  app c := shiftToBishift (L.obj c)
  natural a b g (x : (L.obj a).V) := by
    have h := (L.act a b).sgn_apply (((C.Hom a b).sgn g) ⊗ₜ[k] x)
    rw [GComplex.tensor_sgn_tmul, GComplex.sgn_sgn] at h
    exact (congrArg (L.obj b).sgn (L.suspend_actL a b g x)).trans h.symm

/-- Inverse left-module isomorphism `L.bishift (-1) 0 → L.suspend` via the parity operator. -/
def leftModuleBishiftToSuspend {C : DGCat k} (L : C.LeftModule) :
    (L.bishift (-1) 0).Hom L.suspend where
  app c := bishiftToShift (L.obj c)
  natural a b g x := by
    change (L.obj b).sgn ((L.bishift (-1) 0).actL a b g x) =
      L.suspend.actL a b g ((L.obj a).sgn x)
    rw [L.suspend_actL, L.bishift_actL]
    have h := (L.act a b).sgn_apply (g ⊗ₜ[k] x)
    rw [GComplex.tensor_sgn_tmul] at h
    exact h.symm

/-- `leftModuleSuspendToBishift` and `leftModuleBishiftToSuspend` are strict inverses on chains. -/
theorem leftModuleSuspendToBishift_inv {C : DGCat k} (L : C.LeftModule) (c : C.Obj)
    (x : (L.obj c).V) :
    ((leftModuleBishiftToSuspend L).app c).f (((leftModuleSuspendToBishift L).app c).f x) = x ∧
      ((leftModuleSuspendToBishift L).app c).f (((leftModuleBishiftToSuspend L).app c).f x) = x :=
  ⟨(L.obj c).sgn_sgn x, (L.obj c).sgn_sgn x⟩

/-- `leftModuleSuspendToBishift` is an objectwise quasi-isomorphism. -/
theorem leftModuleSuspendToBishift_quasiIso {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    ((leftModuleSuspendToBishift L).app c).QuasiIso :=
  shiftToBishift_quasiIso (L.obj c)

/-- `leftModuleBishiftToSuspend` is an objectwise quasi-isomorphism. -/
theorem leftModuleBishiftToSuspend_quasiIso {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    ((leftModuleBishiftToSuspend L).app c).QuasiIso :=
  bishiftToShift_quasiIso (L.obj c)

/-- Objectwise diagonal bound for a bigraded shift of a left module. -/
theorem leftModule_bishift_cohGE_iff {C : DGCat k} (L : C.LeftModule) (a b n : ℤ) :
    (L.bishift a b).CohGE n ↔ L.CohGE (n - (a + b)) :=
  ⟨fun h c => (bishift_cohGE_iff (L.obj c) a b n).mp (h c),
   fun h c => (bishift_cohGE_iff (L.obj c) a b n).mpr (h c)⟩

/-- Iterated bishift comparison `((L⟨a₁, b₁⟩)⟨a₂, b₂⟩) → L⟨a₁ + a₂, b₁ + b₂⟩`. -/
def leftModuleBishiftAdd {C : DGCat k} (L : C.LeftModule) (a₁ b₁ a₂ b₂ : ℤ) :
    ((L.bishift a₁ b₁).bishift a₂ b₂).Hom (L.bishift (a₁ + a₂) (b₁ + b₂)) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (L.obj c).deg (h - a₂ - a₁) (q - b₂ - b₁) := hx
        change x ∈ (L.obj c).deg (h - (a₁ + a₂)) (q - (b₁ + b₂))
        rwa [show h - (a₁ + a₂) = h - a₂ - a₁ by ring,
          show q - (b₁ + b₂) = q - b₂ - b₁ by ring] }
  natural _ _ _ _ := rfl

/-- Inverse iterated bishift comparison `L⟨a₁ + a₂, b₁ + b₂⟩ → ((L⟨a₁, b₁⟩)⟨a₂, b₂⟩)`. -/
def leftModuleBishiftAddInv {C : DGCat k} (L : C.LeftModule) (a₁ b₁ a₂ b₂ : ℤ) :
    (L.bishift (a₁ + a₂) (b₁ + b₂)).Hom ((L.bishift a₁ b₁).bishift a₂ b₂) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (L.obj c).deg (h - (a₁ + a₂)) (q - (b₁ + b₂)) := hx
        change x ∈ (L.obj c).deg (h - a₂ - a₁) (q - b₂ - b₁)
        rwa [show h - a₂ - a₁ = h - (a₁ + a₂) by ring,
          show q - b₂ - b₁ = q - (b₁ + b₂) by ring] }
  natural _ _ _ _ := rfl

/-- `leftModuleBishiftAdd` is an objectwise quasi-isomorphism. -/
theorem leftModuleBishiftAdd_quasiIso {C : DGCat k} (L : C.LeftModule) (a₁ b₁ a₂ b₂ : ℤ)
    (c : C.Obj) :
    ((leftModuleBishiftAdd L a₁ b₁ a₂ b₂).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- Inverse of `LeftModule.unshiftZero`: `L → L⟨0, 0⟩`. -/
def leftModuleShiftZero {C : DGCat k} (L : C.LeftModule) : L.Hom (L.bishift 0 0) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        change x ∈ (L.obj c).deg (h - 0) (q - 0)
        rwa [sub_zero, sub_zero] }
  natural _ _ _ _ := rfl

/-- `leftModuleShiftZero` is an objectwise quasi-isomorphism. -/
theorem leftModuleShiftZero_quasiIso {C : DGCat k} (L : C.LeftModule) (c : C.Obj) :
    ((leftModuleShiftZero L).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- Shifted Yoneda round-trip: reconstructing a map out of `Hom(X, -)⟨a, b⟩` from its
`unitImage` recovers the original map pointwise, and evaluating `ofShiftedElement` at the
identity recovers `x`. -/
theorem shiftedYoneda_roundtrip {C : DGCat k} (L : C.LeftModule) (X : C.Obj) (a b : ℤ)
    (ψ : ((C.yoneda X).bishift a b).Hom L) (x : (L.obj X).V)
    (hx : (L.obj X).d x = 0) (hdeg : x ∈ (L.obj X).deg a b) :
    (∀ c f, ((L.ofShiftedElement X a b ψ.unitImage ψ.unitImage_closed ψ.unitImage_mem).app c).f f =
      (ψ.app c).f f) ∧
    (L.ofShiftedElement X a b x hx hdeg).unitImage = x :=
  ⟨fun c f => (ψ.app_shiftedYoneda c f).symm, L.id_actL X x⟩

/-- Naturality of `ofShiftedElement` under postcomposition by a left-module morphism `φ`. -/
theorem ofShiftedElement_comp {C : DGCat k} {L M : C.LeftModule} (φ : L.Hom M)
    (X : C.Obj) (a b : ℤ) (x : (L.obj X).V) (hx : (L.obj X).d x = 0)
    (hdeg : x ∈ (L.obj X).deg a b) (c : C.Obj) (f : (C.Hom X c).V) :
    ((φ.comp (L.ofShiftedElement X a b x hx hdeg)).app c).f f =
      ((M.ofShiftedElement X a b ((φ.app X).f x) ((φ.app X).map_closed hx)
        ((φ.app X).map_mem_deg hdeg)).app c).f f :=
  φ.app_actL X c f x

/-! ### 2.2 Exactness of bigraded shifts on cones, suspensions, and squares -/

/-- Functoriality of `LeftModule.Hom.bishift` on identities and composites at chain level. -/
theorem leftModule_Hom_bishift_functorial {C : DGCat k} {L P Q : C.LeftModule}
    (f : L.Hom P) (g : P.Hom Q) (a b : ℤ) (c : C.Obj) (x : (L.obj c).V) :
    (((LeftModule.Hom.id L).bishift a b).app c).f x = x ∧
      (((g.comp f).bishift a b).app c).f x =
        ((g.bishift a b).comp (f.bishift a b) |>.app c).f x :=
  ⟨rfl, rfl⟩

/-- `LeftModule.coneBishift` and `LeftModule.coneBishiftInv` are strict inverses on chains. -/
theorem coneBishift_inv_apply {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ)
    (c : C.Obj) (p : ((LeftModule.cone φ).obj c).V) :
    ((LeftModule.coneBishiftInv φ a b).app c).f
        (((LeftModule.coneBishift φ a b).app c).f p) = p ∧
      ((LeftModule.coneBishift φ a b).app c).f
        (((LeftModule.coneBishiftInv φ a b).app c).f p) = p :=
  ⟨rfl, rfl⟩

/-- Bigraded cohomology equivalence
`H^{h, q}(cone(φ⟨a, b⟩)(c)) ≃ₗ[k] H^{h - a, q - b}(cone(φ)(c))`. -/
def coneBishiftHdegEquiv {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ)
    (c : C.Obj) (h q : ℤ) :
    ((LeftModule.cone (φ.bishift a b)).obj c).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone φ).obj c).Hdeg (h - a) (q - b) :=
  (hdegEquivOfQuasiIso (LeftModule.coneBishift_quasiIso φ a b c) h q).trans
    (LinearEquiv.ofEq _ _ (GComplex.bishift_Hdeg ((LeftModule.cone φ).obj c) a b h q))

/-- Inverse of `LeftModule.suspendBishift`: `(M⟨a, b⟩)[1] → (M[1])⟨a, b⟩`. -/
def suspendBishiftInv {C : DGCat k} (M : C.LeftModule) (a b : ℤ) :
    (M.bishift a b).suspend.Hom (M.suspend.bishift a b) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (M.obj c).deg (h + 1 - a) (q - b) := hx
        change x ∈ (M.obj c).deg (h - a + 1) (q - b)
        rwa [show h - a + 1 = h + 1 - a by ring] }
  natural _ _ _ _ := rfl

/-- `suspendBishiftInv` is an objectwise quasi-isomorphism. -/
theorem suspendBishiftInv_quasiIso {C : DGCat k} (M : C.LeftModule) (a b : ℤ) (c : C.Obj) :
    ((suspendBishiftInv M a b).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- Bigraded cohomology equivalence
`H^{h, q}((M[1])⟨a, b⟩(c)) ≃ₗ[k] H^{h, q}((M⟨a, b⟩)[1](c))`. -/
def suspendBishiftHdegEquiv {C : DGCat k} (M : C.LeftModule) (a b : ℤ) (c : C.Obj) (h q : ℤ) :
    ((M.suspend.bishift a b).obj c).Hdeg h q ≃ₗ[k]
      ((M.bishift a b).suspend.obj c).Hdeg h q :=
  hdegEquivOfQuasiIso (M.suspendBishift_quasiIso a b c) h q

/-- Over a field, `cone(φ⟨a, b⟩)` and `(cone φ)⟨a, b⟩` have the same relative bounds. -/
theorem coneBishift_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L L' : C.LeftModule} (φ : L.Hom L') (a b n : ℤ) :
    (LeftModule.cone (φ.bishift a b)).HasRelativeBound n ↔
      ((LeftModule.cone φ).bishift a b).HasRelativeBound n :=
  LeftModule.HasRelativeBound.of_quasiIso (LeftModule.coneBishift φ a b)
    (LeftModule.coneBishift_quasiIso φ a b) n

/-- Over a field, `(M[1])⟨a, b⟩` and `(M⟨a, b⟩)[1]` have the same relative bounds. -/
theorem suspendBishift_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    (M : C.LeftModule) (a b n : ℤ) :
    (M.suspend.bishift a b).HasRelativeBound n ↔ ((M.bishift a b).suspend).HasRelativeBound n :=
  LeftModule.HasRelativeBound.of_quasiIso (M.suspendBishift a b) (M.suspendBishift_quasiIso a b) n

/-- Shifting a commutative square of left modules commutes with `LeftModule.coneBishift` and
`LeftModule.coneComparison` on chains. -/
theorem coneBishift_natural_coneComparison {C : DGCat k} {L P L' P' : C.LeftModule}
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x))
    (a b : ℤ) (c : C.Obj) (p : ((LeftModule.cone (f.bishift a b)).obj c).V) :
    (((LeftModule.coneComparison f g u v w).bishift a b).app c).f
        (((LeftModule.coneBishift f a b).app c).f p) =
      ((LeftModule.coneBishift g a b).app c).f
        (((LeftModule.coneComparison (f.bishift a b) (g.bishift a b)
          (u.bishift a b) (v.bishift a b) w).app c).f p) :=
  rfl

/-! ### 2.3 Cone extensions, cone projections, and shifted Yoneda existence -/

/-- The composite `L' → cone φ → L[1]` vanishes identically on chains. -/
theorem coneProj_comp_coneIncl_apply {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L')
    (c : C.Obj) (y : (L'.obj c).V) :
    (((LeftModule.coneProj φ).comp (LeftModule.coneIncl φ)).app c).f y = 0 :=
  rfl

/-- On tested bars, `barMap M (coneProj φ) ∘ barMap M (coneIncl φ) = 0`. -/
theorem barMap_coneProj_comp_coneIncl {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (x : (barTensor M L').V) :
    (barMap M (LeftModule.coneProj φ)).f ((barMap M (LeftModule.coneIncl φ)).f x) = 0 := by
  simp only [barMap_f]
  rw [barMapV_comp false false M]
  exact (barMapV_congr false M (fun _ _ => rfl) x).trans (barMapV_zero false M x)

/-- On cohomology, `LeftModule.coneExtend` restricts to `φ` along `LeftModule.coneIncl`. -/
theorem coneExtend_comp_coneIncl_mapH {C : DGCat k} {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) (w : (M.obj X).V)
    (hw : (M.obj X).d w = (φ.comp ψ).unitImage) (hdeg : w ∈ (M.obj X).deg (a - 1) b)
    (c : C.Obj) (ξ : (N.obj c).H) :
    ((LeftModule.coneExtend ψ φ w hw hdeg).app c).mapH
        (((LeftModule.coneIncl ψ).app c).mapH ξ) =
      (φ.app c).mapH ξ :=
  (GComplex.Hom.mapH_comp _ _ ξ).symm.trans
    (GComplex.Hom.mapH_congr (LeftModule.coneExtend_coneIncl ψ φ w hw hdeg c) ξ)

/-- On tested bars, `barMap T (coneExtend ψ φ w hw hdeg)` restricts to `barMap T φ` along
`barMap T (coneIncl ψ)`. -/
theorem barMap_coneExtend_comp_coneIncl {C : DGCat k} (T : C.RightModule)
    {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) (w : (M.obj X).V)
    (hw : (M.obj X).d w = (φ.comp ψ).unitImage) (hdeg : w ∈ (M.obj X).deg (a - 1) b)
    (z : (barTensor T N).V) :
    (barMap T (LeftModule.coneExtend ψ φ w hw hdeg)).f
        ((barMap T (LeftModule.coneIncl ψ)).f z) =
      (barMap T φ).f z := by
  simp only [barMap_f]
  rw [barMapV_comp false false T]
  exact barMapV_congr false T (LeftModule.coneExtend_coneIncl ψ φ w hw hdeg) z

/-- **Cohomological criterion for `LeftModule.coneExtend`**: if the cohomology class of
`(φ.comp ψ).unitImage` vanishes in `H(M X)`, then `φ : N → M` admits a left-module extension
`cone ψ → M` restricting strictly to `φ` on `N`. -/
theorem exists_coneExtend_of_unitImage_cls_eq_zero {C : DGCat k} {N M : C.LeftModule}
    {X : C.Obj} {a b : ℤ} (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M)
    (h0 : (M.obj X).cls (φ.comp ψ).unitImage (φ.comp ψ).unitImage_closed = 0) :
    ∃ ext : (LeftModule.cone ψ).Hom M,
      ∀ c z, (ext.app c).f (((LeftModule.coneIncl ψ).app c).f z) = (φ.app c).f z := by
  obtain ⟨w₀, hw₀⟩ := (GComplex.cls_eq_zero_iff_exists (M.obj X) _ _).mp h0
  obtain ⟨w, hwdeg, hw⟩ :=
    (M.obj X).exists_primitive_of_mem_deg (φ.comp ψ).unitImage_mem w₀ hw₀
  exact ⟨LeftModule.coneExtend ψ φ w hw hwdeg, LeftModule.coneExtend_coneIncl ψ φ w hw hwdeg⟩

/-- If `H^{a, b}(M X) = ⊥`, every left-module map `φ : N → M` automatically extends over the
cone of any map `ψ : Hom(X, -)⟨a, b⟩ → N`. -/
theorem exists_coneExtend_of_Hdeg_eq_bot {C : DGCat k} {N M : C.LeftModule}
    {X : C.Obj} {a b : ℤ} (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M)
    (hbot : (M.obj X).Hdeg a b = ⊥) :
    ∃ ext : (LeftModule.cone ψ).Hom M,
      ∀ c z, (ext.app c).f (((LeftModule.coneIncl ψ).app c).f z) = (φ.app c).f z := by
  have hmem : (M.obj X).cls (φ.comp ψ).unitImage (φ.comp ψ).unitImage_closed ∈
      (M.obj X).Hdeg a b :=
    GComplex.cls_mem_Hdeg (M.obj X) (φ.comp ψ).unitImage_closed (φ.comp ψ).unitImage_mem
  rw [hbot, Submodule.mem_bot] at hmem
  exact exists_coneExtend_of_unitImage_cls_eq_zero ψ φ hmem

/-- **Exactness of `H(cone φ) → H(L[1])` via `coneProj`**: a class `ξ ∈ H^{h, q}(L c)` killed
by `φ.app c` lifts along `coneProj` to a class of bidegree `(h - 1, q)` in `(cone φ)(c)`. -/
theorem exists_coneProj_lift_of_mapH_eq_zero {C : DGCat k} {L L' : C.LeftModule} (φ : L.Hom L')
    (c : C.Obj) {h q : ℤ} {ξ : (L.obj c).H} (hξ : ξ ∈ (L.obj c).Hdeg h q)
    (h0 : (φ.app c).mapH ξ = 0) :
    ∃ (p : ((LeftModule.cone φ).obj c).V), ((LeftModule.cone φ).obj c).d p = 0 ∧
      p ∈ ((LeftModule.cone φ).obj c).deg (h - 1) q ∧
        ((LeftModule.coneProj φ).app c).f p = p.1 ∧
        ∃ ha : (L.obj c).d p.1 = 0, (L.obj c).cls p.1 ha = ξ := by
  obtain ⟨a, b, ha, hc, hdeg, hcls⟩ := (φ.app c).exists_cone_of_mapH_eq_zero hξ h0
  exact ⟨(a, b), hc, hdeg, rfl, ha, hcls⟩

/-! ### 2.4 Strict restriction bounds and cofiber composition -/

section StrictRestrictionComposition

variable {K : Type} [Field K]

/-- Right-handed derived change-of-rings gives a `QuasiIsomorphic` roof between
`barTensor (F.induceRight T) P` and `barTensor T (F.restrictLeft P)`. -/
theorem derivedChangeOfRingsRight_quasiIsomorphic {C D : DGCat K} (F : DGFunctor C D)
    (T : C.RightModule) (P : D.LeftModule) :
    GComplex.QuasiIsomorphic (barTensor (F.induceRight T) P)
      (barTensor T (F.restrictLeft P)) := by
  let Q := (Bimodule.diagonal D).restrictTarget F
  let reassoc : GComplex.Hom (barTensor (F.induceRight T) P) (barTensor T (Q.tensorLeft P)) :=
    Bimodule.barAssocInv P.asBimodule Q T.asBimodule () ()
  have hReassoc : reassoc.QuasiIso :=
    Bimodule.barAssocInv_quasiIso P.asBimodule Q T.asBimodule () ()
  let aug := barMap T (F.tensorLeftAug P)
  have hAug : aug.QuasiIso :=
    barMap_quasiIso T (F.tensorLeftAug P) fun a => coyonedaAug_quasiIso P (F.obj a)
  exact ⟨barTensor (F.induceRight T) P, GComplex.Hom.id _, aug.comp reassoc,
    quasiIso_id _, quasiIso_comp hReassoc hAug⟩

/-- Right-handed derived change-of-rings preserves and reflects acyclicity. -/
theorem derivedChangeOfRingsRight_acyclic_iff {C D : DGCat K} (F : DGFunctor C D)
    (T : C.RightModule) (P : D.LeftModule) :
    (barTensor (F.induceRight T) P).Acyclic ↔ (barTensor T (F.restrictLeft P)).Acyclic :=
  acyclic_iff_of_quasiIsomorphic (derivedChangeOfRingsRight_quasiIsomorphic F T P)

/-- Left-handed derived change-of-rings preserves and reflects acyclicity. -/
theorem derivedChangeOfRings_acyclic_iff {C D : DGCat K} (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) :
    (barTensor M (F.induceLeft X)).Acyclic ↔ (barTensor (F.restrictRight M) X).Acyclic :=
  acyclic_iff_of_quasiIso (F.derivedChangeOfRings_quasiIso M X)

/-- **Full exactness characterization of cone bounds**: `(cone f).CohGE n` holds iff `f` is
surjective on `Hδ m` for every `m < n` and injective on `Hδ m` for every `m ≤ n`. -/
theorem cone_cohGE_iff_surj_inj {A B : GComplex K} (f : GComplex.Hom A B) (n : ℤ) :
    (GComplex.cone f).CohGE n ↔
      (∀ m < n, ∀ η ∈ B.Hδ m, ∃ ξ ∈ A.Hδ m, f.mapH ξ = η) ∧
      (∀ m ≤ n, ∀ ξ ∈ A.Hδ m, f.mapH ξ = 0 → ξ = 0) :=
  ⟨fun hf => ⟨fun _ hm _ hη => f.surjectiveBelow_of_cone hf hm hη,
    fun _ hm ξ hξ h0 => GComplex.injective_of_cone_cohGE f (hf.mono hm) ξ hξ h0⟩,
   fun ⟨hsurj, hinj⟩ => f.cone_cohGE_of_exact hsurj hinj⟩

/-- Composite cone bound with asymmetric lower bounds `n` and `m`: the composite inherits
`min n m`. -/
theorem cone_comp_cohGE_min {A B D : GComplex K} (f : GComplex.Hom A B) (g : GComplex.Hom B D)
    {n m : ℤ} (hf : (GComplex.cone f).CohGE n) (hg : (GComplex.cone g).CohGE m) :
    (GComplex.cone (g.comp f)).CohGE (min n m) :=
  f.cone_comp_cohGE g (hf.mono (min_le_left n m)) (hg.mono (min_le_right n m))

/-- Asymmetric relative-bound composition for cones of left modules: `cone (g ∘ f)` inherits
`min n m`. -/
theorem leftModule_cone_comp_hasRelativeBound_min {C : DGCat K} {L P Q : C.LeftModule}
    (f : L.Hom P) (g : P.Hom Q) {n m : ℤ}
    (hf : (LeftModule.cone f).HasRelativeBound n)
    (hg : (LeftModule.cone g).HasRelativeBound m) :
    (LeftModule.cone (g.comp f)).HasRelativeBound (min n m) :=
  LeftModule.HasRelativeBound.cone_comp f g (g.comp f) (fun _ _ => rfl)
    (fun T hT => (hf T hT).mono (min_le_left n m))
    (fun T hT => (hg T hT).mono (min_le_right n m))

/-- Asymmetric relative-bound composition for cones of right modules: `cone (g ∘ f)` inherits
`min n m`. -/
theorem rightModule_cone_comp_hasRelativeBound_min {C : DGCat K} {L P Q : C.RightModule}
    (f : L.Hom P) (g : P.Hom Q) {n m : ℤ}
    (hf : (RightModule.cone f).HasRelativeBound n)
    (hg : (RightModule.cone g).HasRelativeBound m) :
    (RightModule.cone (rightHomComp g f)).HasRelativeBound (min n m) :=
  RightModule.HasRelativeBound.cone_comp f g (rightHomComp g f) (fun _ _ => rfl)
    (fun T hT => (hf T hT).mono (min_le_left n m))
    (fun T hT => (hg T hT).mono (min_le_right n m))

/-- **Cross-leaf (`RestrictionBound` × `ConeComposition`)**: restricting a left-module map along
a strict object-surjective functor preserves relative bounds on its cone. -/
theorem leftModule_restrictCone_of_strict {C D : DGCat K} (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    {P Q : D.LeftModule} (g : P.Hom Q) {n : ℤ}
    (hg : (LeftModule.cone g).HasRelativeBound n) :
    (LeftModule.cone (F.restrictLeftMap g)).HasRelativeBound n :=
  LeftModule.HasRelativeBound.restrictCone F g (hg.restrictAlongStrict F hsurj hF)

/-- **Cross-leaf (`RestrictionBound` × `ConeComposition`)**: restricting a right-module map along
a strict object-surjective functor preserves relative bounds on its cone. -/
theorem rightModule_restrictCone_of_strict {C D : DGCat K} (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    {P Q : D.RightModule} (g : P.Hom Q) {n : ℤ}
    (hg : (RightModule.cone g).HasRelativeBound n) :
    (RightModule.cone (F.restrictRightMap g)).HasRelativeBound n :=
  RightModule.HasRelativeBound.restrictCone F g (hg.restrict_of_strict F hsurj hF)

/-- Restricting a composite of two left-module maps along a strict object-surjective functor
inherits the minimum relative bound of their cones. -/
theorem leftModule_restrictCone_comp_of_strict {C D : DGCat K} (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    {P Q R : D.LeftModule} (f : P.Hom Q) (g : Q.Hom R) {n m : ℤ}
    (hf : (LeftModule.cone f).HasRelativeBound n)
    (hg : (LeftModule.cone g).HasRelativeBound m) :
    (LeftModule.cone (F.restrictLeftMap (g.comp f))).HasRelativeBound (min n m) :=
  leftModule_restrictCone_of_strict F hsurj hF (g.comp f)
    (leftModule_cone_comp_hasRelativeBound_min f g hf hg)

/-- Chained strict restriction of right-module relative bounds along a composite of two strict
object-surjective dg functors. -/
theorem rightModule_restrictComposite_of_strict {C D E : DGCat K}
    (F : DGFunctor C D) (hsurjF : Function.Surjective F.obj) (hF : F.IsStrict)
    (G : DGFunctor D E) (hsurjG : Function.Surjective G.obj) (hG : G.IsStrict)
    {M : E.RightModule} {n : ℤ} (hM : M.HasRelativeBound n) :
    ((F.comp G).restrictRight M).HasRelativeBound n := by
  let φ : (F.restrictRight (G.restrictRight M)).Hom ((F.comp G).restrictRight M) :=
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  exact (RightModule.HasRelativeBound.of_quasiIso φ
    (fun _ => quasiIso_id _) n).mp
    ((hM.restrict_of_strict G hsurjG hG).restrict_of_strict F hsurjF hF)

/-- Chained strict restriction of left-module relative bounds along a composite of two strict
object-surjective dg functors. -/
theorem leftModule_restrictComposite_of_strict {C D E : DGCat K}
    (F : DGFunctor C D) (hsurjF : Function.Surjective F.obj) (hF : F.IsStrict)
    (G : DGFunctor D E) (hsurjG : Function.Surjective G.obj) (hG : G.IsStrict)
    {L : E.LeftModule} {n : ℤ} (hL : L.HasRelativeBound n) :
    ((F.comp G).restrictLeft L).HasRelativeBound n :=
  LeftModule.HasRelativeBound.restrictCompositeAlongStrict F hsurjF hF G
    (hL.restrictAlongStrict G hsurjG hG)

end StrictRestrictionComposition

/-! ### 2.5 Bundled Section 2 Package -/

/-- Bundled package uniting `Bishift`, `BishiftCone`, `ConeExtension`, `RestrictionBound`, and
`ConeComposition` for a shifted representable arrow, composable left-module maps, and a strict
object-surjective dg functor. -/
structure BishiftConeExtensionCompositionPackage {K : Type} [Field K] {C D : DGCat K}
    (F : DGFunctor C D) {L P Q : D.LeftModule} (f : L.Hom P) (g : P.Hom Q)
    {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) where
  /-- Explicit objectwise quasi-isomorphism `L.suspend ≃ L.bishift (-1) 0`. -/
  suspendBishiftIso : ∀ c, ((leftModuleSuspendToBishift L).app c).QuasiIso
  /-- Bigraded cohomology equivalence `cone(f⟨a, b⟩) ≃ (cone f)⟨a, b⟩`. -/
  coneBishiftHdeg : ∀ c h q,
    ((LeftModule.cone (f.bishift a b)).obj c).Hdeg h q ≃ₗ[K]
      ((LeftModule.cone f).obj c).Hdeg (h - a) (q - b)
  /-- Relative-bound equivalence `cone(f⟨a, b⟩)` vs `(cone f)⟨a, b⟩`. -/
  coneBishiftBound : ∀ n,
    (LeftModule.cone (f.bishift a b)).HasRelativeBound n ↔
      ((LeftModule.cone f).bishift a b).HasRelativeBound n
  /-- Relative-bound equivalence `(L[1])⟨a, b⟩` vs `(L⟨a, b⟩)[1]`. -/
  suspendBishiftBound : ∀ n,
    (L.suspend.bishift a b).HasRelativeBound n ↔ ((L.bishift a b).suspend).HasRelativeBound n
  /-- Existence of a left-module extension over `cone ψ` whenever the class of
  `(φ.comp ψ).unitImage` vanishes. -/
  coneExtendCriterion :
    (M.obj X).cls (φ.comp ψ).unitImage (φ.comp ψ).unitImage_closed = 0 →
      ∃ ext : (LeftModule.cone ψ).Hom M,
        ∀ c z, (ext.app c).f (((LeftModule.coneIncl ψ).app c).f z) = (φ.app c).f z
  /-- Composite cone relative bound with `min n m`. -/
  coneCompBound : ∀ {n m : ℤ},
    (LeftModule.cone f).HasRelativeBound n → (LeftModule.cone g).HasRelativeBound m →
      (LeftModule.cone (g.comp f)).HasRelativeBound (min n m)
  /-- Strict restriction preserves relative bounds of left-module cones. -/
  strictRestrictCone : Function.Surjective F.obj → F.IsStrict → ∀ {n : ℤ},
    (LeftModule.cone f).HasRelativeBound n →
      (LeftModule.cone (F.restrictLeftMap f)).HasRelativeBound n
  /-- Right-handed derived change-of-rings acyclicity equivalence. -/
  rightChangeOfRingsAcyclic : ∀ T : C.RightModule,
    (barTensor (F.induceRight T) L).Acyclic ↔ (barTensor T (F.restrictLeft L)).Acyclic

/-- Canonical constructor for `BishiftConeExtensionCompositionPackage`. -/
def mkBishiftConeExtensionCompositionPackage {K : Type} [Field K] {C D : DGCat K}
    (F : DGFunctor C D) {L P Q : D.LeftModule} (f : L.Hom P) (g : P.Hom Q)
    {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) :
    BishiftConeExtensionCompositionPackage F f g ψ φ where
  suspendBishiftIso := leftModuleSuspendToBishift_quasiIso L
  coneBishiftHdeg := coneBishiftHdegEquiv f a b
  coneBishiftBound := coneBishift_hasRelativeBound_iff f a b
  suspendBishiftBound := suspendBishift_hasRelativeBound_iff L a b
  coneExtendCriterion := exists_coneExtend_of_unitImage_cls_eq_zero ψ φ
  coneCompBound := fun hf hg => leftModule_cone_comp_hasRelativeBound_min f g hf hg
  strictRestrictCone := fun hsurj hF {_} hf => leftModule_restrictCone_of_strict F hsurj hF f hf
  rightChangeOfRingsAcyclic T := derivedChangeOfRingsRight_acyclic_iff F T L

end BishiftConeExtensionComposition

/-! ## Section 3: Bar Product, Bar Module Filtration & Bar Bishift Commutation -/

section BarProductFiltrationBishift

variable {k : Type} [CommRing k]

/-! ### 3.1 Binary products, joint quasi-isomorphisms, and relative-bound splitting -/

/-- Bigraded cohomology equivalence `H^{h, q}(A × B) ≃ₗ[k] H^{h, q}(A) × H^{h, q}(B)`. -/
def prodHdegEquiv (A B : GComplex k) (h q : ℤ) :
    (A.prod B).Hdeg h q ≃ₗ[k] A.Hdeg h q × B.Hdeg h q :=
  LinearEquiv.ofBijective
    (LinearMap.prod
      ((GComplex.Hom.fst A B).mapH.restrict fun _ hξ => (GComplex.Hom.fst A B).mapH_mem_Hdeg hξ)
      ((GComplex.Hom.snd A B).mapH.restrict fun _ hξ => (GComplex.Hom.snd A B).mapH_mem_Hdeg hξ))
    ⟨fun ⟨ξ₁, _⟩ ⟨ξ₂, _⟩ he => by
      have hpair : ((GComplex.Hom.fst A B).mapH ξ₁, (GComplex.Hom.snd A B).mapH ξ₁) =
          ((GComplex.Hom.fst A B).mapH ξ₂, (GComplex.Hom.snd A B).mapH ξ₂) :=
        Prod.ext (congrArg (fun p => p.1.val) he) (congrArg (fun p => p.2.val) he)
      exact Subtype.ext ((GComplex.prod_jointlyQuasiIso A B).1 hpair),
     fun ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩ => by
       obtain ⟨ξ, hξ⟩ := (GComplex.prod_jointlyQuasiIso A B).2 (η₁, η₂)
       have hξ1 : (GComplex.Hom.fst A B).mapH ξ = η₁ := congrArg Prod.fst hξ
       have hξ2 : (GComplex.Hom.snd A B).mapH ξ = η₂ := congrArg Prod.snd hξ
       refine ⟨⟨(A.prod B).HProj (h, q) ξ, (A.prod B).HProj_mem (h, q) ξ⟩, ?_⟩
       apply Prod.ext <;> apply Subtype.ext
       · change (GComplex.Hom.fst A B).mapH ((A.prod B).HProj (h, q) ξ) = η₁
         rw [(GComplex.Hom.fst A B).mapH_HProj, hξ1, hproj_of_mem_hdeg A hη₁]
       · change (GComplex.Hom.snd A B).mapH ((A.prod B).HProj (h, q) ξ) = η₂
         rw [(GComplex.Hom.snd A B).mapH_HProj, hξ2, hproj_of_mem_hdeg B hη₂]⟩

/-- Acyclicity splits across a binary product of complexes. -/
theorem prod_acyclic_iff (A B : GComplex k) :
    (A.prod B).Acyclic ↔ A.Acyclic ∧ B.Acyclic := by
  have hbij := GComplex.prod_jointlyQuasiIso A B
  constructor
  · intro hAB
    refine ⟨fun η => ?_, fun η => ?_⟩
    · obtain ⟨ξ, hξ⟩ := hbij.2 (η, 0)
      have h1 : (GComplex.Hom.fst A B).mapH ξ = η := congrArg Prod.fst hξ
      rw [hAB ξ, map_zero] at h1
      exact h1.symm
    · obtain ⟨ξ, hξ⟩ := hbij.2 (0, η)
      have h2 : (GComplex.Hom.snd A B).mapH ξ = η := congrArg Prod.snd hξ
      rw [hAB ξ, map_zero] at h2
      exact h2.symm
  · rintro ⟨hA, hB⟩ ξ
    exact hbij.1 (Prod.ext
      ((hA _).trans (map_zero (GComplex.Hom.fst A B).mapH).symm)
      ((hB _).trans (map_zero (GComplex.Hom.snd A B).mapH).symm))

/-- Diagonal cohomology bounds `CohGE n` split across a binary product of complexes. -/
theorem prod_cohGE_iff (A B : GComplex k) (n : ℤ) :
    (A.prod B).CohGE n ↔ A.CohGE n ∧ B.CohGE n := by
  have hfst : Function.Surjective (GComplex.Hom.fst A B).mapH := fun η =>
    let ⟨ξ, hξ⟩ := (GComplex.prod_jointlyQuasiIso A B).2 (η, 0)
    ⟨ξ, congrArg Prod.fst hξ⟩
  have hsnd : Function.Surjective (GComplex.Hom.snd A B).mapH := fun η =>
    let ⟨ξ, hξ⟩ := (GComplex.prod_jointlyQuasiIso A B).2 (0, η)
    ⟨ξ, congrArg Prod.snd hξ⟩
  constructor
  · intro hAB
    exact ⟨GComplex.CohGE.of_surjective (GComplex.Hom.fst A B) hfst hAB,
      GComplex.CohGE.of_surjective (GComplex.Hom.snd A B) hsnd hAB⟩
  · rintro ⟨hA, hB⟩ m hm
    rw [eq_bot_iff]
    intro ξ hξ
    rw [Submodule.mem_bot]
    have h1 : (GComplex.Hom.fst A B).mapH ξ = 0 := by
      have hm1 := (GComplex.Hom.fst A B).mapH_mem_Hδ hξ
      rwa [hA m hm, Submodule.mem_bot] at hm1
    have h2 : (GComplex.Hom.snd A B).mapH ξ = 0 := by
      have hm2 := (GComplex.Hom.snd A B).mapH_mem_Hδ hξ
      rwa [hB m hm, Submodule.mem_bot] at hm2
    exact (GComplex.prod_jointlyQuasiIso A B).1 (Prod.ext
      (h1.trans (map_zero (GComplex.Hom.fst A B).mapH).symm)
      (h2.trans (map_zero (GComplex.Hom.snd A B).mapH).symm))

/-- A `JointlyQuasiIso` pair `(f, g)` splits `CohGE n` of the source into the two targets. -/
theorem jointlyQuasiIso_cohGE_iff {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom A D} (h : GComplex.JointlyQuasiIso f g) (n : ℤ) :
    A.CohGE n ↔ B.CohGE n ∧ D.CohGE n :=
  (cohGE_iff_of_quasiIso (GComplex.jointlyQuasiIso_iff_prodMk.mp h) n).trans
    (prod_cohGE_iff B D n)

/-- A `JointlyQuasiIso` pair `(f, g)` splits acyclicity of the source into the two targets. -/
theorem jointlyQuasiIso_acyclic_iff {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom A D} (h : GComplex.JointlyQuasiIso f g) :
    A.Acyclic ↔ B.Acyclic ∧ D.Acyclic :=
  (acyclic_iff_of_quasiIso (GComplex.jointlyQuasiIso_iff_prodMk.mp h)).trans
    (prod_acyclic_iff B D)

/-- Bigraded cohomology equivalence induced by a `JointlyQuasiIso` pair. -/
def jointlyQuasiIsoHdegEquiv {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom A D} (h : GComplex.JointlyQuasiIso f g) (hdeg q : ℤ) :
    A.Hdeg hdeg q ≃ₗ[k] B.Hdeg hdeg q × D.Hdeg hdeg q :=
  (hdegEquivOfQuasiIso (GComplex.jointlyQuasiIso_iff_prodMk.mp h) hdeg q).trans
    (prodHdegEquiv B D hdeg q)

/-- Testing a binary product of left modules splits `CohGE n` across the two factors. -/
theorem barTensor_leftProd_cohGE_iff {C : DGCat k} (T : C.RightModule)
    (L P : C.LeftModule) (n : ℤ) :
    (barTensor T (L.prod P)).CohGE n ↔ (barTensor T L).CohGE n ∧ (barTensor T P).CohGE n :=
  jointlyQuasiIso_cohGE_iff (barMap_prod_jointlyQuasiIso T L P) n

/-- Testing a binary product of left modules splits acyclicity across the two factors. -/
theorem barTensor_leftProd_acyclic_iff {C : DGCat k} (T : C.RightModule)
    (L P : C.LeftModule) :
    (barTensor T (L.prod P)).Acyclic ↔ (barTensor T L).Acyclic ∧ (barTensor T P).Acyclic :=
  jointlyQuasiIso_acyclic_iff (barMap_prod_jointlyQuasiIso T L P)

/-- Testing a binary product of right modules splits `CohGE n` across the two factors. -/
theorem barTensor_rightProd_cohGE_iff {C : DGCat k} (M P : C.RightModule)
    (L : C.LeftModule) (n : ℤ) :
    (barTensor (M.prod P) L).CohGE n ↔ (barTensor M L).CohGE n ∧ (barTensor P L).CohGE n :=
  jointlyQuasiIso_cohGE_iff (barMapRight_prod_jointlyQuasiIso M P L) n

/-- Testing a binary product of right modules splits acyclicity across the two factors. -/
theorem barTensor_rightProd_acyclic_iff {C : DGCat k} (M P : C.RightModule)
    (L : C.LeftModule) :
    (barTensor (M.prod P) L).Acyclic ↔ (barTensor M L).Acyclic ∧ (barTensor P L).Acyclic :=
  jointlyQuasiIso_acyclic_iff (barMapRight_prod_jointlyQuasiIso M P L)

/-- Relative bounds split across binary products of left modules over any commutative ring. -/
theorem leftModule_prod_hasRelativeBound_iff {C : DGCat k} (L P : C.LeftModule) (n : ℤ) :
    (L.prod P).HasRelativeBound n ↔ L.HasRelativeBound n ∧ P.HasRelativeBound n :=
  ⟨fun h => ⟨fun T hT => ((barTensor_leftProd_cohGE_iff T L P n).mp (h T hT)).1,
    fun T hT => ((barTensor_leftProd_cohGE_iff T L P n).mp (h T hT)).2⟩,
   fun ⟨hL, hP⟩ T hT => (barTensor_leftProd_cohGE_iff T L P n).mpr ⟨hL T hT, hP T hT⟩⟩

/-- Relative bounds split across binary products of right modules over any commutative ring. -/
theorem rightModule_prod_hasRelativeBound_iff {C : DGCat k} (M P : C.RightModule) (n : ℤ) :
    (M.prod P).HasRelativeBound n ↔ M.HasRelativeBound n ∧ P.HasRelativeBound n :=
  ⟨fun h => ⟨fun T hT => ((barTensor_rightProd_cohGE_iff M P T n).mp (h T hT)).1,
    fun T hT => ((barTensor_rightProd_cohGE_iff M P T n).mp (h T hT)).2⟩,
   fun ⟨hM, hP⟩ T hT => (barTensor_rightProd_cohGE_iff M P T n).mpr ⟨hM T hT, hP T hT⟩⟩

/-- Over a field, an objectwise jointly quasi-isomorphic pair of left-module maps splits relative
bounds of the source into the two targets. -/
theorem leftModule_jointlyQuasiIso_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L P Q : C.LeftModule} (v : L.Hom P) (w : L.Hom Q)
    (h : ∀ a, GComplex.JointlyQuasiIso (v.app a) (w.app a)) (n : ℤ) :
    L.HasRelativeBound n ↔ P.HasRelativeBound n ∧ Q.HasRelativeBound n :=
  ⟨fun hL => ⟨fun T hT =>
      ((jointlyQuasiIso_cohGE_iff (barMap_jointlyQuasiIso T v w h) n).mp (hL T hT)).1,
    fun T hT =>
      ((jointlyQuasiIso_cohGE_iff (barMap_jointlyQuasiIso T v w h) n).mp (hL T hT)).2⟩,
   fun ⟨hP, hQ⟩ T hT =>
     (jointlyQuasiIso_cohGE_iff (barMap_jointlyQuasiIso T v w h) n).mpr ⟨hP T hT, hQ T hT⟩⟩

/-- Over a field, an objectwise jointly quasi-isomorphic pair of right-module maps splits
relative bounds of the source into the two targets. -/
theorem rightModule_jointlyQuasiIso_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L P Q : C.RightModule} (v : L.Hom P) (w : L.Hom Q)
    (h : ∀ a, GComplex.JointlyQuasiIso (v.app a) (w.app a)) (n : ℤ) :
    L.HasRelativeBound n ↔ P.HasRelativeBound n ∧ Q.HasRelativeBound n :=
  ⟨fun hL => ⟨fun T hT =>
      ((jointlyQuasiIso_cohGE_iff (barMapRight_jointlyQuasiIso v w h T) n).mp (hL T hT)).1,
    fun T hT =>
      ((jointlyQuasiIso_cohGE_iff (barMapRight_jointlyQuasiIso v w h T) n).mp (hL T hT)).2⟩,
   fun ⟨hP, hQ⟩ T hT =>
     (jointlyQuasiIso_cohGE_iff (barMapRight_jointlyQuasiIso v w h T) n).mpr ⟨hP T hT, hQ T hT⟩⟩

/-- Cancelling two objectwise jointly quasi-isomorphic splittings of a left module yields
objectwise quasi-isomorphisms and relative-bound equivalences on both factors. -/
theorem leftModule_jointlyQuasiIso_cancel_hasRelativeBound {K : Type} [Field K] {C : DGCat K}
    {L P Q P' Q' : C.LeftModule}
    (f : L.Hom P) (g : L.Hom Q) (f' : L.Hom P') (g' : L.Hom Q')
    (h : ∀ a, GComplex.JointlyQuasiIso (f.app a) (g.app a))
    (h' : ∀ a, GComplex.JointlyQuasiIso (f'.app a) (g'.app a))
    (v : P.Hom P') (w : Q.Hom Q')
    (hv : ∀ a ξ, (v.app a).mapH ((f.app a).mapH ξ) = (f'.app a).mapH ξ)
    (hw : ∀ a ξ, (w.app a).mapH ((g.app a).mapH ξ) = (g'.app a).mapH ξ) (n : ℤ) :
    (∀ a, (v.app a).QuasiIso ∧ (w.app a).QuasiIso) ∧
      (P.HasRelativeBound n ↔ P'.HasRelativeBound n) ∧
      (Q.HasRelativeBound n ↔ Q'.HasRelativeBound n) := by
  have hcancel : ∀ a, (v.app a).QuasiIso ∧ (w.app a).QuasiIso :=
    fun a => (h a).cancel_pair (h' a) (v.app a) (w.app a) (hv a) (hw a)
  exact ⟨hcancel,
    LeftModule.HasRelativeBound.of_quasiIso v (fun a => (hcancel a).1) n,
    LeftModule.HasRelativeBound.of_quasiIso w (fun a => (hcancel a).2) n⟩

/-! ### 3.2 Exhaustive module filtrations, double filtrations, and bound descent -/

section ModuleFiltrations

variable {K : Type} [Field K]

/-- **Single-filtration relative-bound descent for left modules**: if every layer of an
exhaustive filtration `F : L.Filtration` has relative bound `d`, then `L` has relative bound
`d`. -/
theorem leftModule_filtration_hasRelativeBound {C : DGCat K} {L : C.LeftModule}
    (F : L.Filtration) {d : ℤ} (hl : ∀ n, (F.layer n).HasRelativeBound d) :
    L.HasRelativeBound d := by
  intro T hT
  refine (F.test T).cohGE (hl 0 T hT) fun n => ?_
  exact GComplex.CohGE.of_quasiIsomorphic (F.test_layer T n) (hl (n + 1) T hT)

/-- **Single-filtration relative-bound descent for right modules**: if every layer of an
exhaustive filtration `F : M.Filtration` has relative bound `d`, then `M` has relative bound
`d`. -/
theorem rightModule_filtration_hasRelativeBound {C : DGCat K} {M : C.RightModule}
    (F : M.Filtration) {d : ℤ} (hl : ∀ n, (F.layer n).HasRelativeBound d) :
    M.HasRelativeBound d := by
  intro T hT
  refine (F.test T).cohGE (hl 0 T hT) fun n => ?_
  exact GComplex.CohGE.of_quasiIsomorphic (F.test_layer T n) (hl (n + 1) T hT)

/-- **Double-filtration relative-bound descent for left modules**: if every double-filtration
layer `(I p).layer n` has relative bound `d`, then `L` has relative bound `d`. -/
theorem leftModule_doubleFiltration_hasRelativeBound {C : DGCat K} {L : C.LeftModule}
    (F : L.Filtration) (I : ∀ p, (F.layer p).Filtration) {d : ℤ}
    (hl : ∀ p n, ((I p).layer n).HasRelativeBound d) :
    L.HasRelativeBound d :=
  fun T hT => (F.test_doubleFiltered I T).cohGE fun p n => hl p n T hT

/-- **Double-filtration relative-bound descent for right modules**: if every double-filtration
layer `(I p).layer n` has relative bound `d`, then `M` has relative bound `d`. -/
theorem rightModule_doubleFiltration_hasRelativeBound {C : DGCat K} {M : C.RightModule}
    (F : M.Filtration) (I : ∀ p, (F.layer p).Filtration) {d : ℤ}
    (hl : ∀ p n, ((I p).layer n).HasRelativeBound d) :
    M.HasRelativeBound d :=
  fun T hT => (F.test_doubleFiltered I T).cohGE fun p n => hl p n T hT

/-- **Lowest-degree stage-zero injectivity for left-module filtrations**: if all positive layers
`F.layer (n + 1)` have relative bound `d`, then for every connective right test `T`,
`barMap T (F.incl 0)` is injective on `Hδ d`. -/
theorem leftModule_filtration_incl_zero_injective {C : DGCat K} {L : C.LeftModule}
    (F : L.Filtration) {d : ℤ} (hl : ∀ n, (F.layer (n + 1)).HasRelativeBound d)
    (T : C.RightModule) (hT : T.CohGE 0)
    (η : (barTensor T (F.stage 0)).H) (hη : η ∈ (barTensor T (F.stage 0)).Hδ d)
    (h0 : (barMap T (F.incl 0)).mapH η = 0) : η = 0 :=
  (F.test T).incl_zero_injective
    (fun n => GComplex.CohGE.of_quasiIsomorphic (F.test_layer T n) (hl n T hT)) η hη h0

/-- **Lowest-degree stage-zero injectivity for right-module filtrations**: if all positive layers
`F.layer (n + 1)` have relative bound `d`, then for every connective left test `T`,
`barMapRight (F.incl 0) T` is injective on `Hδ d`. -/
theorem rightModule_filtration_incl_zero_injective {C : DGCat K} {M : C.RightModule}
    (F : M.Filtration) {d : ℤ} (hl : ∀ n, (F.layer (n + 1)).HasRelativeBound d)
    (T : C.LeftModule) (hT : T.CohGE 0)
    (η : (barTensor (F.stage 0) T).H) (hη : η ∈ (barTensor (F.stage 0) T).Hδ d)
    (h0 : (barMapRight (F.incl 0) T).mapH η = 0) : η = 0 :=
  (F.test T).incl_zero_injective
    (fun n => GComplex.CohGE.of_quasiIsomorphic (F.test_layer T n) (hl n T hT)) η hη h0

/-- **Bigraded shift of an exhaustive left-module filtration**: shifting every stage and map of
`F : L.Filtration` by `(a, b)` yields an exhaustive filtration of `L.bishift a b`. -/
def leftModuleFiltrationBishift {C : DGCat K} {L : C.LeftModule}
    (F : L.Filtration) (a b : ℤ) : (L.bishift a b).Filtration where
  stage n := (F.stage n).bishift a b
  next n := (F.next n).bishift a b
  incl n := (F.incl n).bishift a b
  incl_next := F.incl_next
  incl_injective := F.incl_injective
  cover := F.cover

/-- Positive layers of `leftModuleFiltrationBishift F a b` are objectwise quasi-isomorphic to
shifted layers of `F` via `LeftModule.coneBishift`. -/
theorem leftModuleFiltrationBishift_layer_quasiIso {C : DGCat K} {L : C.LeftModule}
    (F : L.Filtration) (a b : ℤ) (n : ℕ) (c : C.Obj) :
    ((LeftModule.coneBishift (F.next n) a b).app c).QuasiIso :=
  LeftModule.coneBishift_quasiIso (F.next n) a b c

/-- **Restriction of an exhaustive left-module filtration** along a dg functor `G : C → D`,
using `G.restrictLeftMap`. -/
def leftModuleFiltrationRestrict {C D : DGCat K} (G : DGFunctor C D) {L : D.LeftModule}
    (F : L.Filtration) : (G.restrictLeft L).Filtration where
  stage n := G.restrictLeft (F.stage n)
  next n := G.restrictLeftMap (F.next n)
  incl n := G.restrictLeftMap (F.incl n)
  incl_next n a x := F.incl_next n (G.obj a) x
  incl_injective n a := F.incl_injective n (G.obj a)
  cover a x := F.cover (G.obj a) x

/-- Postcomposing a complex filtration with a quasi-isomorphism preserves lower bounds from
stage zero and the layers. -/
theorem filtration_postcompose_cohGE {A B : GComplex K} (F : GComplex.Filtration A)
    (f : GComplex.Hom A B) (hf : f.QuasiIso) {d : ℤ}
    (h0 : (F.stage 0).CohGE d) (hl : ∀ n, (GComplex.cone (F.next n)).CohGE d) :
    B.CohGE d :=
  (F.postcompose f hf).cohGE h0 hl

end ModuleFiltrations

/-! ### 3.3 Bar-bishift commutation, bigraded equivalences, and relative-bound shifts -/

/-- `barTensorBishift M L a b` is a quasi-isomorphism over any commutative ring. -/
theorem barTensorBishift_quasiIso {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (a b : ℤ) :
    (barTensorBishift M L a b).QuasiIso :=
  (barTensorBishift M L a b).quasiIso_of_bijective (barTensorBishift_bijective M L a b)

/-- Bigraded cohomology equivalence
`H^{h - a, q - b}(M ⊗ᴸ L) ≃ₗ[k] H^{h, q}(M ⊗ᴸ L⟨a, b⟩)`. -/
def barTensorBishiftHdegEquiv {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (a b h q : ℤ) :
    (barTensor M L).Hdeg (h - a) (q - b) ≃ₗ[k] (barTensor M (L.bishift a b)).Hdeg h q :=
  (bishiftHdegEquiv (barTensor M L) a b h q).trans
    (hdegEquivOfQuasiIso (barTensorBishift_quasiIso M L a b) h q)

/-- Naturality of `barTensorBishift` with respect to a left-module morphism `φ : L → L'` on
chains. -/
theorem barTensorBishift_natural {C : DGCat k} (M : C.RightModule) {L L' : C.LeftModule}
    (φ : L.Hom L') (a b : ℤ) (x : (barTensor M L).V) :
    (barMap M (φ.bishift a b)).f ((barTensorBishift M L a b).f x) =
      (barTensorBishift M L' a b).f ((barMap M φ).f x) := by
  change barMapV false M (L := L.bishift a b) (L' := L'.bishift a b) (fun c => (φ.app c).f)
      (barMapV false M (L := L) (L' := L.bishift a b) (fun _ => LinearMap.id) x) =
    barMapV false M (L := L') (L' := L'.bishift a b) (fun _ => LinearMap.id)
      (barMapV false M (L := L) (L' := L') (fun c => (φ.app c).f) x)
  rw [barMapV_comp false false M, barMapV_comp false false M]
  exact barMapV_congr false M (fun _ _ => rfl) x

/-- `barTensor M (L.bishift a b)` satisfies `CohGE n` iff `barTensor M L` satisfies
`CohGE (n - (a + b))`. -/
theorem barTensorBishift_cohGE_iff {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (a b n : ℤ) :
    (barTensor M (L.bishift a b)).CohGE n ↔ (barTensor M L).CohGE (n - (a + b)) :=
  (cohGE_iff_of_quasiIso (barTensorBishift_quasiIso M L a b) n).symm.trans
    (bishift_cohGE_iff (barTensor M L) a b n)

/-- `barTensor M (L.bishift a b)` is acyclic iff `barTensor M L` is acyclic. -/
theorem barTensorBishift_acyclic_iff {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
    (a b : ℤ) :
    (barTensor M (L.bishift a b)).Acyclic ↔ (barTensor M L).Acyclic :=
  (acyclic_iff_of_quasiIso (barTensorBishift_quasiIso M L a b)).symm.trans
    (bishift_acyclic_iff (barTensor M L) a b)

/-- **Relative-bound shift law**: `L⟨a, b⟩` has relative bound `n` iff `L` has relative bound
`n - (a + b)`. -/
theorem leftModule_bishift_hasRelativeBound_iff {C : DGCat k} (L : C.LeftModule) (a b n : ℤ) :
    (L.bishift a b).HasRelativeBound n ↔ L.HasRelativeBound (n - (a + b)) :=
  ⟨fun h M hM => (barTensorBishift_cohGE_iff M L a b n).mp (h M hM),
   fun h M hM => (barTensorBishift_cohGE_iff M L a b n).mpr (h M hM)⟩

/-- Additive form of the relative-bound shift law: `L⟨a, b⟩` has relative bound `d + (a + b)`
iff `L` has relative bound `d`. -/
theorem leftModule_bishift_hasRelativeBound_add_iff {C : DGCat k} (L : C.LeftModule)
    (a b d : ℤ) :
    (L.bishift a b).HasRelativeBound (d + (a + b)) ↔ L.HasRelativeBound d := by
  rw [leftModule_bishift_hasRelativeBound_iff, add_sub_cancel_right]

/-- **Cross-leaf (`BishiftCone` × `BarBishift`)**: over a field, `cone(φ⟨a, b⟩)` has relative
bound `n` iff `cone φ` has relative bound `n - (a + b)`. -/
theorem leftModule_cone_bishift_hasRelativeBound_iff {K : Type} [Field K] {C : DGCat K}
    {L L' : C.LeftModule} (φ : L.Hom L') (a b n : ℤ) :
    (LeftModule.cone (φ.bishift a b)).HasRelativeBound n ↔
      (LeftModule.cone φ).HasRelativeBound (n - (a + b)) :=
  (coneBishift_hasRelativeBound_iff φ a b n).trans
    (leftModule_bishift_hasRelativeBound_iff (LeftModule.cone φ) a b n)

/-- Bigraded cohomology equivalence for `Bimodule.tensorLeftBishift`:
`H^{h - a, q - b}((P ⊗ᴸ X)(d)) ≃ₗ[k] H^{h, q}((P ⊗ᴸ X⟨a, b⟩)(d))`. -/
def tensorLeftBishiftHdegEquiv {C D : DGCat k} (P : Bimodule C D) (X : C.LeftModule)
    (a b : ℤ) (d : D.Obj) (h q : ℤ) :
    ((P.tensorLeft X).obj d).Hdeg (h - a) (q - b) ≃ₗ[k]
      ((P.tensorLeft (X.bishift a b)).obj d).Hdeg h q :=
  barTensorBishiftHdegEquiv (P.right d) X a b h q

/-- Objectwise `CohGE` shift law for `Bimodule.tensorLeftBishift`. -/
theorem tensorLeftBishift_cohGE_iff {C D : DGCat k} (P : Bimodule C D) (X : C.LeftModule)
    (a b n : ℤ) :
    (P.tensorLeft (X.bishift a b)).CohGE n ↔ (P.tensorLeft X).CohGE (n - (a + b)) :=
  ⟨fun h d => (barTensorBishift_cohGE_iff (P.right d) X a b n).mp (h d),
   fun h d => (barTensorBishift_cohGE_iff (P.right d) X a b n).mpr (h d)⟩

/-- Over a field, `P.tensorLeft (X⟨a, b⟩)` has relative bound `n` iff `P.tensorLeft X` has
relative bound `n - (a + b)`. -/
theorem tensorLeftBishift_hasRelativeBound_iff {K : Type} [Field K] {C D : DGCat K}
    (P : Bimodule C D) (X : C.LeftModule) (a b n : ℤ) :
    (P.tensorLeft (X.bishift a b)).HasRelativeBound n ↔
      (P.tensorLeft X).HasRelativeBound (n - (a + b)) :=
  (LeftModule.HasRelativeBound.of_quasiIso (P.tensorLeftBishift X a b)
    (P.tensorLeftBishift_quasiIso X a b) n).symm.trans
    (leftModule_bishift_hasRelativeBound_iff (P.tensorLeft X) a b n)

/-- **Cross-leaf (`BarModuleFiltration` × `BarBishift` × `BishiftCone`)**: if every layer of
`F : L.Filtration` has relative bound `d`, then `L⟨a, b⟩` has relative bound `d + (a + b)`. -/
theorem leftModule_filtration_bishift_hasRelativeBound {K : Type} [Field K] {C : DGCat K}
    {L : C.LeftModule} (F : L.Filtration) (a b d : ℤ)
    (hl : ∀ n, (F.layer n).HasRelativeBound d) :
    (L.bishift a b).HasRelativeBound (d + (a + b)) :=
  (leftModule_bishift_hasRelativeBound_add_iff L a b d).mpr
    (leftModule_filtration_hasRelativeBound F hl)

/-- **Cross-leaf (`BarProduct` × `BarBishift`)**: testing a bishifted binary product of left
modules splits `CohGE n` into `CohGE (n - (a + b))` on each factor. -/
theorem barTensorBishift_leftProd_cohGE_iff {C : DGCat k} (M : C.RightModule)
    (L P : C.LeftModule) (a b n : ℤ) :
    (barTensor M ((L.prod P).bishift a b)).CohGE n ↔
      (barTensor M L).CohGE (n - (a + b)) ∧ (barTensor M P).CohGE (n - (a + b)) :=
  (barTensorBishift_cohGE_iff M (L.prod P) a b n).trans
    (barTensor_leftProd_cohGE_iff M L P (n - (a + b)))

/-! ### 3.4 Bundled Section 3 Package -/

/-- Bundled package uniting `BarProduct`, `BarModuleFiltration`, and `BarBishift` for a pair
of left modules, a filtration of `L`, a bimodule `B`, and a bigraded shift `(a, b)`. -/
structure BarProductFiltrationBishiftPackage {K : Type} [Field K] {C D : DGCat K}
    (M : C.RightModule) (L P : C.LeftModule) (F : L.Filtration)
    (B : Bimodule C D) (a b : ℤ) where
  /-- Binary product relative-bound splitting for left modules. -/
  leftProdBound : ∀ n, (L.prod P).HasRelativeBound n ↔ L.HasRelativeBound n ∧ P.HasRelativeBound n
  /-- Tested binary product `CohGE` splitting. -/
  barProdCohGE : ∀ n,
    (barTensor M (L.prod P)).CohGE n ↔ (barTensor M L).CohGE n ∧ (barTensor M P).CohGE n
  /-- Filtration descent of relative bounds for `F`. -/
  filtrationBound : ∀ {d : ℤ}, (∀ n, (F.layer n).HasRelativeBound d) → L.HasRelativeBound d
  /-- Lowest-degree stage-zero injectivity under positive-layer bounds. -/
  stageZeroInjective : ∀ {d : ℤ}, (∀ n, (F.layer (n + 1)).HasRelativeBound d) →
    M.CohGE 0 → ∀ η ∈ (barTensor M (F.stage 0)).Hδ d,
      (barMap M (F.incl 0)).mapH η = 0 → η = 0
  /-- Shifted filtration of `L⟨a, b⟩`. -/
  bishiftedFiltration : (L.bishift a b).Filtration
  /-- Bigraded equivalence for `barTensorBishift`. -/
  barBishiftHdeg : ∀ h q,
    (barTensor M L).Hdeg (h - a) (q - b) ≃ₗ[K] (barTensor M (L.bishift a b)).Hdeg h q
  /-- Relative-bound shift law for `L⟨a, b⟩`. -/
  bishiftBound : ∀ n, (L.bishift a b).HasRelativeBound n ↔ L.HasRelativeBound (n - (a + b))
  /-- Relative-bound shift law for `B.tensorLeft (L⟨a, b⟩)`. -/
  tensorLeftBishiftBound : ∀ n,
    (B.tensorLeft (L.bishift a b)).HasRelativeBound n ↔
      (B.tensorLeft L).HasRelativeBound (n - (a + b))
  /-- Combined filtration + bishift relative-bound descent. -/
  filtrationBishiftBound : ∀ {d : ℤ}, (∀ n, (F.layer n).HasRelativeBound d) →
    (L.bishift a b).HasRelativeBound (d + (a + b))

/-- Canonical constructor for `BarProductFiltrationBishiftPackage`. -/
def mkBarProductFiltrationBishiftPackage {K : Type} [Field K] {C D : DGCat K}
    (M : C.RightModule) (L P : C.LeftModule) (F : L.Filtration)
    (B : Bimodule C D) (a b : ℤ) :
    BarProductFiltrationBishiftPackage M L P F B a b where
  leftProdBound := leftModule_prod_hasRelativeBound_iff L P
  barProdCohGE := barTensor_leftProd_cohGE_iff M L P
  filtrationBound hl := leftModule_filtration_hasRelativeBound F hl
  stageZeroInjective hl hM η hη h0 :=
    leftModule_filtration_incl_zero_injective F hl M hM η hη h0
  bishiftedFiltration := leftModuleFiltrationBishift F a b
  barBishiftHdeg := barTensorBishiftHdegEquiv M L a b
  bishiftBound := leftModule_bishift_hasRelativeBound_iff L a b
  tensorLeftBishiftBound := tensorLeftBishift_hasRelativeBound_iff B L a b
  filtrationBishiftBound hl := leftModule_filtration_bishift_hasRelativeBound F a b _ hl

end BarProductFiltrationBishift

/-! ## Section 4: Induced Cone, Marked Induction & Sector Induction Package -/

section InducedMarkedSector

variable {k : Type} [CommRing k]

/-! ### 4.1 Derived induction on cones and bimodule functoriality -/

/-- `P.mapTensorLeft` preserves identity left-module morphisms on chains. -/
theorem mapTensorLeft_id {C D : DGCat k} (P : Bimodule C D) (X : C.LeftModule) (d : D.Obj)
    (x : ((P.tensorLeft X).obj d).V) :
    ((P.mapTensorLeft (LeftModule.Hom.id X)).app d).f x = x :=
  barMapV_id (P.right d) x

/-- `P.mapTensorLeft` preserves composition of left-module morphisms on chains. -/
theorem mapTensorLeft_comp {C D : DGCat k} (P : Bimodule C D) {X Y Z : C.LeftModule}
    (f : X.Hom Y) (g : Y.Hom Z) (d : D.Obj) (x : ((P.tensorLeft X).obj d).V) :
    ((P.mapTensorLeft (g.comp f)).app d).f x =
      ((P.mapTensorLeft g).app d).f (((P.mapTensorLeft f).app d).f x) :=
  (barMapV_comp false false (P.right d) (fun c => (g.app c).f) (fun c => (f.app c).f) x).symm

/-- Over a field, `P.mapTensorLeft` preserves objectwise quasi-isomorphisms. -/
theorem mapTensorLeft_quasiIso {K : Type} [Field K] {C D : DGCat K} (P : Bimodule C D)
    {X Y : C.LeftModule} (φ : X.Hom Y) (hφ : ∀ c, (φ.app c).QuasiIso) (d : D.Obj) :
    ((P.mapTensorLeft φ).app d).QuasiIso :=
  barMap_quasiIso (P.right d) φ hφ

/-- `P.tensorLeftModuleCone φ` is an objectwise quasi-isomorphism over any commutative ring. -/
theorem tensorLeftModuleCone_quasiIso {C D : DGCat k} (P : Bimodule C D)
    {X Y : C.LeftModule} (φ : X.Hom Y) (d : D.Obj) :
    ((P.tensorLeftModuleCone φ).app d).QuasiIso :=
  ((P.tensorLeftModuleCone φ).app d).quasiIso_of_bijective (P.tensorLeftModuleCone_bijective φ d)

/-- Bigraded cohomology equivalence
`H^{h, q}((cone (P.mapTensorLeft φ))(d)) ≃ₗ[k] H^{h, q}((P.tensorLeft (cone φ))(d))`. -/
def tensorLeftModuleConeHdegEquiv {C D : DGCat k} (P : Bimodule C D) {X Y : C.LeftModule}
    (φ : X.Hom Y) (d : D.Obj) (h q : ℤ) :
    ((LeftModule.cone (P.mapTensorLeft φ)).obj d).Hdeg h q ≃ₗ[k]
      ((P.tensorLeft (LeftModule.cone φ)).obj d).Hdeg h q :=
  hdegEquivOfQuasiIso (tensorLeftModuleCone_quasiIso P φ d) h q

/-- Objectwise `CohGE` equivalence between `cone (P.mapTensorLeft φ)` and
`P.tensorLeft (cone φ)`. -/
theorem tensorLeftModuleCone_cohGE_iff {C D : DGCat k} (P : Bimodule C D) {X Y : C.LeftModule}
    (φ : X.Hom Y) (n : ℤ) :
    (LeftModule.cone (P.mapTensorLeft φ)).CohGE n ↔
      (P.tensorLeft (LeftModule.cone φ)).CohGE n :=
  ⟨fun h d => (cohGE_iff_of_quasiIso (tensorLeftModuleCone_quasiIso P φ d) n).mp (h d),
   fun h d => (cohGE_iff_of_quasiIso (tensorLeftModuleCone_quasiIso P φ d) n).mpr (h d)⟩

/-- Over a field, `LeftModule.cone (P.mapTensorLeft φ)` and `P.tensorLeft (LeftModule.cone φ)`
have identical relative bounds. -/
theorem tensorLeftModuleCone_hasRelativeBound_iff {K : Type} [Field K] {C D : DGCat K}
    (P : Bimodule C D) {X Y : C.LeftModule} (φ : X.Hom Y) (n : ℤ) :
    (LeftModule.cone (P.mapTensorLeft φ)).HasRelativeBound n ↔
      (P.tensorLeft (LeftModule.cone φ)).HasRelativeBound n :=
  LeftModule.HasRelativeBound.of_quasiIso (P.tensorLeftModuleCone φ)
    (tensorLeftModuleCone_quasiIso P φ) n

/-- **Cross-leaf (`InducedCone` × `ConeComparison` × `LeftBarCone`)**: `tensorLeftModuleCone`
is natural with respect to `LeftModule.coneComparison` on chains at every target object `d`. -/
theorem tensorLeftModuleCone_natural_coneComparison {C D : DGCat k} (P : Bimodule C D)
    {X Y X' Y' : C.LeftModule} (f : X.Hom Y) (g : X'.Hom Y') (u : X.Hom X') (v : Y.Hom Y')
    (w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x)) (d : D.Obj)
    (p : ((LeftModule.cone (P.mapTensorLeft f)).obj d).V) :
    ((P.mapTensorLeft (LeftModule.coneComparison f g u v w)).app d).f
        (((P.tensorLeftModuleCone f).app d).f p) =
      ((P.tensorLeftModuleCone g).app d).f
        (((LeftModule.coneComparison (P.mapTensorLeft f) (P.mapTensorLeft g)
          (P.mapTensorLeft u) (P.mapTensorLeft v)
          (fun e x => barMap_square (P.right e) f g u v w x)).app d).f p) :=
  leftBarCone_natural_coneComparison (P.right d) f g u v w p

/-- **Cross-leaf (`InducedCone` × `BishiftCone` × `BarBishift`)**: over a field, derived
induction of a bishifted cone `P.tensorLeft (cone (φ⟨a, b⟩))` has relative bound `n` iff
`LeftModule.cone (P.mapTensorLeft φ)` has relative bound `n - (a + b)`. -/
theorem tensorLeftModuleCone_bishift_hasRelativeBound_iff {K : Type} [Field K] {C D : DGCat K}
    (P : Bimodule C D) {X Y : C.LeftModule} (φ : X.Hom Y) (a b n : ℤ) :
    (P.tensorLeft (LeftModule.cone (φ.bishift a b))).HasRelativeBound n ↔
      (LeftModule.cone (P.mapTensorLeft φ)).HasRelativeBound (n - (a + b)) := by
  have h1 : (P.tensorLeft (LeftModule.cone (φ.bishift a b))).HasRelativeBound n ↔
      (P.tensorLeft ((LeftModule.cone φ).bishift a b)).HasRelativeBound n :=
    LeftModule.HasRelativeBound.of_quasiIso
      (P.mapTensorLeft (LeftModule.coneBishift φ a b))
      (mapTensorLeft_quasiIso P _ (LeftModule.coneBishift_quasiIso φ a b)) n
  exact h1.trans
    ((tensorLeftBishift_hasRelativeBound_iff P (LeftModule.cone φ) a b n).trans
      (tensorLeftModuleCone_hasRelativeBound_iff P φ (n - (a + b))).symm)

/-- Length-zero suspended-pair cohomology formula for `P.tensorLeftModuleCone φ`: for a
closed suspended pair `(m ⊗ x, 0)`, the comparison sends `[(m ⊗ x, 0)]` to
`[sgn(m) ⊗ (x, 0)]`. -/
theorem tensorLeftModuleCone_suspendedPair_mapH {C D : DGCat k} (P : Bimodule C D)
    {X Y : C.LeftModule} (φ : X.Hom Y) (c : C.Obj) (d : D.Obj)
    (m : (P.obj c d).V) (x : (X.obj c).V)
    (hL : ((LeftModule.cone (P.mapTensorLeft φ)).obj d).d
      ((barPair (P.right d) X c).f (m ⊗ₜ[k] x), 0) = 0)
    (hR : ((P.tensorLeft (LeftModule.cone φ)).obj d).d
      ((barPair (P.right d) (LeftModule.cone φ) c).f
        (((P.obj c d).sgn m) ⊗ₜ[k] (x, 0))) = 0) :
    ((P.tensorLeftModuleCone φ).app d).mapH
        (((LeftModule.cone (P.mapTensorLeft φ)).obj d).cls _ hL) =
      ((P.tensorLeft (LeftModule.cone φ)).obj d).cls _ hR :=
  (GComplex.Hom.mapH_cls ((P.tensorLeftModuleCone φ).app d) _ hL).trans
    (GComplex.cls_congr _ _ hR (P.tensorLeftModuleCone_suspendedPair φ c d m x))

/-! ### 4.2 Marked induction, cap comparisons, and relative-bound propagation -/

section MarkedAndSector

variable {K : Type} [Field K]

/-- Derived induction `F.induceLeft` always preserves relative bounds over a field, because
restriction `F.restrictRight` preserves connectivity `CohGE 0` of right test modules. -/
theorem induceLeft_hasRelativeBound {C D : DGCat K} (F : DGFunctor C D) {L : C.LeftModule}
    {n : ℤ} (hL : L.HasRelativeBound n) : (F.induceLeft L).HasRelativeBound n :=
  fun T hT => (F.derivedChangeOfRings_cohGE_iff T L n).mpr (hL (F.restrictRight T) fun _ => hT _)

/-- `P.coneMap` is an objectwise quasi-isomorphism for every `P : MarkedInduction F η η'`. -/
theorem markedInduction_coneMap_quasiIso {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (d : D.Obj) :
    (P.coneMap.app d).QuasiIso :=
  GComplex.coneComparison_quasiIso _ _ _ _ (P.square d)
    (Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor F) a d) (P.quasiIso d)

/-- `MarkedInduction.test` transfers diagonal cohomology lower bounds `CohGE n`. -/
theorem markedInduction_test_cohGE_iff {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (T : D.RightModule) (n : ℤ) :
    (barTensor (F.restrictRight T) L).CohGE n ↔ (barTensor T L').CohGE n :=
  cohGE_iff_of_quasiIsomorphic (P.test T) n

/-- `MarkedInduction.test` transfers acyclicity. -/
theorem markedInduction_test_acyclic_iff {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (T : D.RightModule) :
    (barTensor (F.restrictRight T) L).Acyclic ↔ (barTensor T L').Acyclic :=
  acyclic_iff_of_quasiIsomorphic (P.test T)

/-- `MarkedInduction.testCone` transfers diagonal cohomology lower bounds `CohGE n`. -/
theorem markedInduction_testCone_cohGE_iff {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (T : D.RightModule) (n : ℤ) :
    (barTensor (F.restrictRight T) (LeftModule.cone η)).CohGE n ↔
      (barTensor T (LeftModule.cone η')).CohGE n :=
  cohGE_iff_of_quasiIsomorphic (P.testCone T) n

/-- `MarkedInduction.testCone` transfers acyclicity. -/
theorem markedInduction_testCone_acyclic_iff {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (T : D.RightModule) :
    (barTensor (F.restrictRight T) (LeftModule.cone η)).Acyclic ↔
      (barTensor T (LeftModule.cone η')).Acyclic :=
  acyclic_iff_of_quasiIsomorphic (P.testCone T)

/-- `MarkedInduction.testConeAt` transfers diagonal cohomology lower bounds at an identified
target object `b = F.obj a`. -/
theorem markedInduction_testConeAt_cohGE_iff {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {b : D.Obj} (e : F.obj a = b) {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} (θ : (D.yoneda b).Hom L')
    (P : F.MarkedInduction η (e.symm ▸ θ)) (T : D.RightModule) (n : ℤ) :
    (barTensor (F.restrictRight T) (LeftModule.cone η)).CohGE n ↔
      (barTensor T (LeftModule.cone θ)).CohGE n :=
  cohGE_iff_of_quasiIsomorphic (P.testConeAt e θ T) n

/-- **Relative-bound propagation along `MarkedInduction`**: relative bounds propagate from `L`
to `L'` and from `LeftModule.cone η` to `LeftModule.cone η'`. -/
theorem markedInduction_hasRelativeBound {C D : DGCat K} {F : DGFunctor C D} {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (n : ℤ) :
    (L.HasRelativeBound n → L'.HasRelativeBound n) ∧
      ((LeftModule.cone η).HasRelativeBound n → (LeftModule.cone η').HasRelativeBound n) :=
  ⟨fun hL T hT => (markedInduction_test_cohGE_iff P T n).mp (hL (F.restrictRight T) fun _ => hT _),
   fun hC T hT =>
     (markedInduction_testCone_cohGE_iff P T n).mp (hC (F.restrictRight T) fun _ => hT _)⟩

/-- **Cross-leaf (`MarkedInduction` × `BishiftCone` × `BarBishift`)**: shifting the marked cones
by `(a', b')` shifts the tested `CohGE` equivalence of `MarkedInduction.testCone` by
`a' + b'`. -/
theorem markedInduction_testCone_bishift_cohGE_iff {C D : DGCat K} {F : DGFunctor C D}
    {a : C.Obj} {L : C.LeftModule} {L' : D.LeftModule}
    {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}
    (P : F.MarkedInduction η η') (T : D.RightModule) (a' b' n : ℤ) :
    (barTensor (F.restrictRight T) (LeftModule.cone (η.bishift a' b'))).CohGE n ↔
      (barTensor T (LeftModule.cone (η'.bishift a' b'))).CohGE n := by
  have h1 : (barTensor (F.restrictRight T) (LeftModule.cone (η.bishift a' b'))).CohGE n ↔
      (barTensor (F.restrictRight T) (LeftModule.cone η)).CohGE (n - (a' + b')) :=
    (cohGE_iff_of_quasiIso
      (barMap_quasiIso (F.restrictRight T) (LeftModule.coneBishift η a' b')
        (LeftModule.coneBishift_quasiIso η a' b')) n).trans
      (barTensorBishift_cohGE_iff (F.restrictRight T) (LeftModule.cone η) a' b' n)
  have h2 : (barTensor T (LeftModule.cone (η'.bishift a' b'))).CohGE n ↔
      (barTensor T (LeftModule.cone η')).CohGE (n - (a' + b')) :=
    (cohGE_iff_of_quasiIso
      (barMap_quasiIso T (LeftModule.coneBishift η' a' b')
        (LeftModule.coneBishift_quasiIso η' a' b')) n).trans
      (barTensorBishift_cohGE_iff T (LeftModule.cone η') a' b' n)
  exact h1.trans ((markedInduction_testCone_cohGE_iff P T (n - (a' + b'))).trans h2.symm)

/-! ### 4.3 Sector induction: change-of-rings sections, `inducedAug`, and product splitting -/

/-- `DGFunctor.inducedAug` and `DGFunctor.inducedCapMap` coincide identically on chains at every
target object `d`, directly linking `SectorInduction` and `MarkedInduction`. -/
theorem inducedAug_eq_inducedCapMap {C D : DGCat K} (F : DGFunctor C D)
    {X : C.LeftModule} {L : D.LeftModule} (v : X.Hom (F.restrictLeft L))
    (d : D.Obj) (z : ((F.induceLeft X).obj d).V) :
    ((F.inducedAug X L v).app d).f z = ((F.inducedCapMap v).app d).f z :=
  rfl

/-- Evaluating `F.inducedAug` on an empty word with the target identity recovers `v.app c`. -/
theorem inducedAug_pair_id {C D : DGCat K} (F : DGFunctor C D)
    (X : C.LeftModule) (L : D.LeftModule) (v : X.Hom (F.restrictLeft L))
    (c : C.Obj) (x : (X.obj c).V) :
    ((F.inducedAug X L v).app (F.obj c)).f
        ((barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
          (D.id (F.obj c) ⊗ₜ[K] x)) =
      (v.app c).f x :=
  (F.inducedAug_pair X L v (F.obj c) c (D.id (F.obj c)) x).trans (L.id_actL (F.obj c) _)

/-- **Cross-leaf (`SectorInduction` × `DerivedChangeOfRings`)**: there exists a quasi-isomorphic
section `s` of `F.derivedChangeOfRings M X` whose composition with `F.derivedChangeOfRings M X`
is the identity on every length-zero pair `m ⊗ x`, and whose composition with
`barMap M (F.inducedAug X L v)` sends `m ⊗ x` to `m ⊗ v(x)`. -/
theorem exists_changeOfRings_section_roundtrip_and_aug {C D : DGCat K} (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) (L : D.LeftModule)
    (v : X.Hom (F.restrictLeft L)) :
    ∃ s : GComplex.Hom (barTensor (F.restrictRight M) X) (barTensor M (F.induceLeft X)),
      s.QuasiIso ∧
        (∀ c (m : (M.obj (F.obj c)).V) (x : (X.obj c).V),
          (F.derivedChangeOfRings M X).f
              (s.f ((barPair (F.restrictRight M) X c).f (m ⊗ₜ[K] x))) =
            (barPair (F.restrictRight M) X c).f (m ⊗ₜ[K] x)) ∧
        (∀ c (m : (M.obj (F.obj c)).V) (x : (X.obj c).V),
          (barMap M (F.inducedAug X L v)).f
              (s.f ((barPair (F.restrictRight M) X c).f (m ⊗ₜ[K] x))) =
            (barPair M L (F.obj c)).f (m ⊗ₜ[K] (v.app c).f x)) := by
  obtain ⟨s, hs, hpair⟩ := F.exists_changeOfRings_section M X
  refine ⟨s, hs, ?_, ?_⟩
  · intro c m x
    rw [hpair c m x, F.derivedChangeOfRings_pair M X c (F.obj c) m (D.id (F.obj c)) x,
      M.actR_id (F.obj c) m]
  · intro c m x
    exact (congrArg (barMap M (F.inducedAug X L v)).f (hpair c m x)).trans
      ((barMap_pair M (F.inducedAug X L v) (F.obj c) m _).trans
        (congrArg (barPair M L (F.obj c)).f
          (congrArg (m ⊗ₜ[K] ·) (inducedAug_pair_id F X L v c x))))

/-- **Cross-leaf (`SectorInduction` × `MarkedInduction`)**: a basepoint-preserving cap map
`v : L → F.restrictLeft L'` whose `F.inducedAug L L' v` is an objectwise quasi-isomorphism
constructs a `MarkedInduction F η η'` directly. -/
def markedInductionOfInducedAug {C D : DGCat K} (F : DGFunctor C D) {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    (η : (C.yoneda a).Hom L) (η' : (D.yoneda (F.obj a)).Hom L')
    (v : L.Hom (F.restrictLeft L'))
    (hpt : (v.app a).f ((η.app a).f (C.id a)) = (η'.app (F.obj a)).f (D.id (F.obj a)))
    (hv : ∀ d, ((F.inducedAug L L' v).app d).QuasiIso) :
    F.MarkedInduction η η' :=
  DGFunctor.MarkedInduction.ofCapMap v hpt hv

/-- **Co-Yoneda quasi-isomorphism criterion for `inducedAug`**: the composite
`((F.inducedAug X L v).app (F.obj c)) ∘ (barMapRight (F.coyonedaMap c) X)` is a
quasi-isomorphism iff `v.app c` is a quasi-isomorphism. -/
theorem inducedAug_coyoneda_quasiIso_iff {C D : DGCat K} (F : DGFunctor C D)
    (X : C.LeftModule) (L : D.LeftModule) (v : X.Hom (F.restrictLeft L)) (c : C.Obj) :
    (((F.inducedAug X L v).app (F.obj c)).comp (barMapRight (F.coyonedaMap c) X)).QuasiIso ↔
      (v.app c).QuasiIso := by
  have hmap : (((F.inducedAug X L v).app (F.obj c)).comp
      (barMapRight (F.coyonedaMap c) X)).mapH =
      ((v.app c).comp (coyonedaAug X c)).mapH :=
    LinearMap.ext fun ξ =>
      (GComplex.Hom.mapH_comp ((F.inducedAug X L v).app (F.obj c))
        (barMapRight (F.coyonedaMap c) X) ξ).trans
        ((F.inducedAug_coyoneda X L v c ξ).trans
          (GComplex.Hom.mapH_comp (v.app c) (coyonedaAug X c) ξ).symm)
  have heq : (((F.inducedAug X L v).app (F.obj c)).comp
      (barMapRight (F.coyonedaMap c) X)).QuasiIso ↔
      ((v.app c).comp (coyonedaAug X c)).QuasiIso := by
    simp only [GComplex.Hom.QuasiIso, hmap]
    exact Iff.rfl
  exact heq.trans
    ⟨fun h => quasiIso_of_comp_left h (coyonedaAug_quasiIso X c),
     fun hv => quasiIso_comp (coyonedaAug_quasiIso X c) hv⟩

/-- **Cross-leaf (`SectorInduction` × `BarProduct`)**: if two induced augmentations
`F.inducedAug X L₁ v₁` and `F.inducedAug X L₂ v₂` are objectwise jointly quasi-isomorphic,
then for every right module `M`, the change-of-rings section `s` splits
`barTensor (F.restrictRight M) X` jointly quasi-isomorphically into `barTensor M L₁` and
`barTensor M L₂`, splitting `CohGE n` and preserving empty-word pairings on both factors. -/
theorem sectorInduction_prod_split {C D : DGCat K} (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) (L₁ L₂ : D.LeftModule)
    (v₁ : X.Hom (F.restrictLeft L₁)) (v₂ : X.Hom (F.restrictLeft L₂))
    (hsplit : ∀ d, GComplex.JointlyQuasiIso
      ((F.inducedAug X L₁ v₁).app d) ((F.inducedAug X L₂ v₂).app d)) (n : ℤ) :
    ((barTensor (F.restrictRight M) X).CohGE n ↔
      (barTensor M L₁).CohGE n ∧ (barTensor M L₂).CohGE n) ∧
    ∃ s : GComplex.Hom (barTensor (F.restrictRight M) X) (barTensor M (F.induceLeft X)),
      GComplex.JointlyQuasiIso
        ((barMap M (F.inducedAug X L₁ v₁)).comp s)
        ((barMap M (F.inducedAug X L₂ v₂)).comp s) ∧
      (∀ c (m : (M.obj (F.obj c)).V) (x : (X.obj c).V),
        ((barMap M (F.inducedAug X L₁ v₁)).comp s).f
            ((barPair (F.restrictRight M) X c).f (m ⊗ₜ[K] x)) =
          (barPair M L₁ (F.obj c)).f (m ⊗ₜ[K] (v₁.app c).f x)) ∧
      (∀ c (m : (M.obj (F.obj c)).V) (x : (X.obj c).V),
        ((barMap M (F.inducedAug X L₂ v₂)).comp s).f
            ((barPair (F.restrictRight M) X c).f (m ⊗ₜ[K] x)) =
          (barPair M L₂ (F.obj c)).f (m ⊗ₜ[K] (v₂.app c).f x)) := by
  have hj := barMap_jointlyQuasiIso M (F.inducedAug X L₁ v₁) (F.inducedAug X L₂ v₂) hsplit
  obtain ⟨s, hs, hpair⟩ := F.exists_changeOfRings_section M X
  have hjs := hj.comp hs
  refine ⟨jointlyQuasiIso_cohGE_iff hjs n, s, hjs, ?_, ?_⟩
  · intro c m x
    exact (congrArg (barMap M (F.inducedAug X L₁ v₁)).f (hpair c m x)).trans
      ((barMap_pair M (F.inducedAug X L₁ v₁) (F.obj c) m _).trans
        (congrArg (barPair M L₁ (F.obj c)).f
          (congrArg (m ⊗ₜ[K] ·) (inducedAug_pair_id F X L₁ v₁ c x))))
  · intro c m x
    exact (congrArg (barMap M (F.inducedAug X L₂ v₂)).f (hpair c m x)).trans
      ((barMap_pair M (F.inducedAug X L₂ v₂) (F.obj c) m _).trans
        (congrArg (barPair M L₂ (F.obj c)).f
          (congrArg (m ⊗ₜ[K] ·) (inducedAug_pair_id F X L₂ v₂ c x))))

/-! ### 4.4 Bundled Section 4 Package -/

/-- Bundled package uniting `InducedCone`, `MarkedInduction`, and `SectorInduction` for a
dg functor `F : C → D`, a marked induction `P : MarkedInduction F η η'`, a right test module
`T : D.RightModule`, and a sector augmentation `v : L → F.restrictLeft L'`. -/
structure InducedMarkedSectorPackage {C D : DGCat K} (F : DGFunctor C D) {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    (η : (C.yoneda a).Hom L) (η' : (D.yoneda (F.obj a)).Hom L')
    (P : F.MarkedInduction η η') (T : D.RightModule)
    (v : L.Hom (F.restrictLeft L')) where
  /-- Bigraded equivalence for `tensorLeftModuleCone` on `Bimodule.ofFunctor F`. -/
  inducedConeHdeg : ∀ d h q,
    ((LeftModule.cone ((Bimodule.ofFunctor F).mapTensorLeft η)).obj d).Hdeg h q ≃ₗ[K]
      ((F.induceLeft (LeftModule.cone η)).obj d).Hdeg h q
  /-- Relative-bound equivalence between `cone (mapTensorLeft η)` and `induceLeft (cone η)`. -/
  inducedConeBound : ∀ n,
    (LeftModule.cone ((Bimodule.ofFunctor F).mapTensorLeft η)).HasRelativeBound n ↔
      (F.induceLeft (LeftModule.cone η)).HasRelativeBound n
  /-- Objectwise quasi-isomorphism of `P.coneMap`. -/
  coneMapQuasiIso : ∀ d, (P.coneMap.app d).QuasiIso
  /-- Tested `CohGE` equivalence from `P.test T`. -/
  markedTestCohGE : ∀ n, (barTensor (F.restrictRight T) L).CohGE n ↔ (barTensor T L').CohGE n
  /-- Tested cone `CohGE` equivalence from `P.testCone T`. -/
  markedTestConeCohGE : ∀ n,
    (barTensor (F.restrictRight T) (LeftModule.cone η)).CohGE n ↔
      (barTensor T (LeftModule.cone η')).CohGE n
  /-- Relative-bound propagation from `L` and `cone η` to `L'` and `cone η'`. -/
  markedRelativeBound : ∀ n,
    (L.HasRelativeBound n → L'.HasRelativeBound n) ∧
      ((LeftModule.cone η).HasRelativeBound n → (LeftModule.cone η').HasRelativeBound n)
  /-- Change-of-rings section with length-zero roundtrip and `inducedAug` evaluation. -/
  sectionRoundtripAndAug :
    ∃ s : GComplex.Hom (barTensor (F.restrictRight T) L) (barTensor T (F.induceLeft L)),
      s.QuasiIso ∧
        (∀ c (m : (T.obj (F.obj c)).V) (x : (L.obj c).V),
          (F.derivedChangeOfRings T L).f
              (s.f ((barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x))) =
            (barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x)) ∧
        (∀ c (m : (T.obj (F.obj c)).V) (x : (L.obj c).V),
          (barMap T (F.inducedAug L L' v)).f
              (s.f ((barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x))) =
            (barPair T L' (F.obj c)).f (m ⊗ₜ[K] (v.app c).f x))
  /-- Co-Yoneda quasi-isomorphism characterization for `F.inducedAug L L' v`. -/
  coyonedaQuasiIso : ∀ c,
    (((F.inducedAug L L' v).app (F.obj c)).comp (barMapRight (F.coyonedaMap c) L)).QuasiIso ↔
      (v.app c).QuasiIso

/-- Canonical constructor for `InducedMarkedSectorPackage`. -/
def mkInducedMarkedSectorPackage {C D : DGCat K} (F : DGFunctor C D) {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule}
    (η : (C.yoneda a).Hom L) (η' : (D.yoneda (F.obj a)).Hom L')
    (P : F.MarkedInduction η η') (T : D.RightModule)
    (v : L.Hom (F.restrictLeft L')) :
    InducedMarkedSectorPackage F η η' P T v where
  inducedConeHdeg := tensorLeftModuleConeHdegEquiv (Bimodule.ofFunctor F) η
  inducedConeBound := tensorLeftModuleCone_hasRelativeBound_iff (Bimodule.ofFunctor F) η
  coneMapQuasiIso := markedInduction_coneMap_quasiIso P
  markedTestCohGE := markedInduction_test_cohGE_iff P T
  markedTestConeCohGE := markedInduction_testCone_cohGE_iff P T
  markedRelativeBound := markedInduction_hasRelativeBound P
  sectionRoundtripAndAug := exists_changeOfRings_section_roundtrip_and_aug F T L L' v
  coyonedaQuasiIso := inducedAug_coyoneda_quasiIso_iff F L L' v

end MarkedAndSector

end InducedMarkedSector

/-! ## Section 5: Master DGCat Bishift, Bar-Cone & Induction Unifying Assembly -/

section MasterAssembly

variable {K : Type} [Field K]

/-- Top-level master bundled structure unifying all fifteen `DGCat` bishift, bar-cone,
filtration, and derived-induction leaves into a single interface. -/
structure DGCatBishiftBarConeMasterPackage {C D : DGCat K} (F : DGFunctor C D)
    {L P L' P' Q : C.LeftModule} {L₀ P₀ Q₀ : D.LeftModule}
    (M : C.RightModule) (T : D.RightModule)
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x))
    {B₁ B₂ : Bimodule C D} (φ : Bimodule.Hom B₁ B₂)
    (u₀ : L.Hom P) (v₀ : P.Hom Q)
    (f₀ : L₀.Hom P₀) (g₀ : P₀.Hom Q₀)
    {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) (φext : L.Hom P)
    (Fil : L.Filtration)
    (η : (C.yoneda X).Hom L) (η' : (D.yoneda (F.obj X)).Hom L₀)
    (MI : F.MarkedInduction η η') (vsec : L.Hom (F.restrictLeft L₀)) where
  /-- Section 1 package: cone comparisons, left bar cones, tensor-left cofibers, and
  suspensions. -/
  coneBarSuspPkg : ConeComparisonBarSuspensionPackage M T f g u v w φ u₀ v₀
  /-- Section 2 package: bigraded bishifts, bishift cones, cone extensions, strict restriction,
  and cone composition. -/
  bishiftExtCompPkg : BishiftConeExtensionCompositionPackage F f₀ g₀ ψ φext
  /-- Section 3 package: bar products, exhaustive module filtrations, and bar-bishift
  commutation. -/
  prodFilBishiftPkg : BarProductFiltrationBishiftPackage M L P Fil (Bimodule.ofFunctor F) a b
  /-- Section 4 package: induced cones, marked induction, and sector induction. -/
  inducedMarkedSecPkg : InducedMarkedSectorPackage F η η' MI T vsec

/-- Canonical constructor for `DGCatBishiftBarConeMasterPackage`. -/
def mkDGCatBishiftBarConeMasterPackage {C D : DGCat K} (F : DGFunctor C D)
    {L P L' P' Q : C.LeftModule} {L₀ P₀ Q₀ : D.LeftModule}
    (M : C.RightModule) (T : D.RightModule)
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x))
    {B₁ B₂ : Bimodule C D} (φ : Bimodule.Hom B₁ B₂)
    (u₀ : L.Hom P) (v₀ : P.Hom Q)
    (f₀ : L₀.Hom P₀) (g₀ : P₀.Hom Q₀)
    {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom L) (φext : L.Hom P)
    (Fil : L.Filtration)
    (η : (C.yoneda X).Hom L) (η' : (D.yoneda (F.obj X)).Hom L₀)
    (MI : F.MarkedInduction η η') (vsec : L.Hom (F.restrictLeft L₀)) :
    DGCatBishiftBarConeMasterPackage F M T f g u v w φ u₀ v₀ f₀ g₀ ψ φext Fil η η' MI vsec where
  coneBarSuspPkg := mkConeComparisonBarSuspensionPackage M T f g u v w φ u₀ v₀
  bishiftExtCompPkg := mkBishiftConeExtensionCompositionPackage F f₀ g₀ ψ φext
  prodFilBishiftPkg := mkBarProductFiltrationBishiftPackage M L P Fil (Bimodule.ofFunctor F) a b
  inducedMarkedSecPkg := mkInducedMarkedSectorPackage F η η' MI T vsec

/-- **Master Theorem 1 (Cone Comparison, Left Bar Cone, Tensor-Left Cofiber, Suspension &
Bishift Commutation).**
Unites `ConeComparison`, `LeftBarCone`, `TensorLeftCone`, `LeftModuleSuspension`, `Bishift`,
`BishiftCone`, and `BarBishift`: delivers simultaneously the naturality of `leftBarCone` with
respect to `coneComparison`, quasi-isomorphism invariance of tested cone comparisons, bimodule
tensor-left cofiber bounds, the explicit parity isomorphism `L.suspend ≃ L.bishift (-1) 0`,
remainder-projection bound shifts, and bigraded bishift commutation with cones, suspensions,
and derived tensor products. -/
theorem master_cone_comparison_bar_suspension_bishift {C D : DGCat K}
    {L P L' P' Q : C.LeftModule} (M : C.RightModule) (T : D.RightModule)
    (f : L.Hom P) (g : L'.Hom P') (u : L.Hom L') (v : P.Hom P')
    (w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x))
    {B₁ B₂ : Bimodule C D} (φ : Bimodule.Hom B₁ B₂)
    (u₀ : L.Hom P) (v₀ : P.Hom Q) (a b n h q : ℤ) :
    ((barMap M u).QuasiIso → (barMap M v).QuasiIso →
      (barMap M (LeftModule.coneComparison f g u v w)).QuasiIso) ∧
    ((barMap M f).QuasiIso ↔ (barTensor M (LeftModule.cone f)).Acyclic) ∧
    ((barTensor T (φ.cofiber.tensorLeft L)).CohGE n ↔
      (GComplex.cone (barMap T (φ.tensorLeft L))).CohGE n) ∧
    (∀ c, ((leftModuleSuspendToBishift L).app c).QuasiIso) ∧
    (L.suspend.HasRelativeBound n ↔ L.HasRelativeBound (n + 1)) ∧
    ((∀ c, ((v₀.comp u₀).app c).QuasiIso) →
      ((LeftModule.cone v₀).HasRelativeBound n ↔ (LeftModule.cone u₀).HasRelativeBound (n + 1))) ∧
    ((LeftModule.cone (f.bishift a b)).HasRelativeBound n ↔
      (LeftModule.cone f).HasRelativeBound (n - (a + b))) ∧
    Nonempty ((barTensor M L).Hdeg (h - a) (q - b) ≃ₗ[K] (barTensor M (L.bishift a b)).Hdeg h q) :=
  ⟨barMap_coneComparison_quasiIso M f g u v w,
   barMap_quasiIso_iff_barTensor_cone_acyclic M f,
   barTensor_tensorLeftCofiber_cohGE_iff φ L T n,
   leftModuleSuspendToBishift_quasiIso L,
   leftModule_suspend_hasRelativeBound_iff L n,
   fun hc => leftModule_remainderProjection_hasRelativeBound_iff u₀ v₀ hc n,
   leftModule_cone_bishift_hasRelativeBound_iff f a b n,
   ⟨barTensorBishiftHdegEquiv M L a b h q⟩⟩

/-- **Master Theorem 2 (Shifted Yoneda, Cone Extensions, Strict Restriction & Cofiber
Composition).**
Unites `Bishift`, `ConeExtension`, `RestrictionBound`, `ConeComposition`, and `LeftBarCone`:
delivers simultaneously the shifted Yoneda round-trip, the cohomological extension criterion
for `LeftModule.coneExtend`, the full injectivity/surjectivity characterization of cone `CohGE`,
asymmetric `min`-bound cofiber composition for left and right modules, two-sided strict
restriction of relative bounds and cones, and right-handed derived change-of-rings acyclicity. -/
theorem master_cone_extension_strict_restriction_composition {C D : DGCat K}
    (F : DGFunctor C D) {L P Q : D.LeftModule} (f : L.Hom P) (g : P.Hom Q)
    {M₁ M₂ : D.RightModule} (r : M₁.Hom M₂)
    {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) (n m : ℤ) :
    (∀ c h, ((N.ofShiftedElement X a b ψ.unitImage ψ.unitImage_closed ψ.unitImage_mem).app c).f h =
      (ψ.app c).f h) ∧
    ((M.obj X).Hdeg a b = ⊥ →
      ∃ ext : (LeftModule.cone ψ).Hom M,
        ∀ c z, (ext.app c).f (((LeftModule.coneIncl ψ).app c).f z) = (φ.app c).f z) ∧
    (∀ {A B : GComplex K} (u : GComplex.Hom A B),
      (GComplex.cone u).CohGE n ↔
        (∀ j < n, ∀ η ∈ B.Hδ j, ∃ ξ ∈ A.Hδ j, u.mapH ξ = η) ∧
        (∀ j ≤ n, ∀ ξ ∈ A.Hδ j, u.mapH ξ = 0 → ξ = 0)) ∧
    ((LeftModule.cone f).HasRelativeBound n → (LeftModule.cone g).HasRelativeBound m →
      (LeftModule.cone (g.comp f)).HasRelativeBound (min n m)) ∧
    (Function.Surjective F.obj → F.IsStrict →
      (LeftModule.cone f).HasRelativeBound n → (LeftModule.cone g).HasRelativeBound m →
        (LeftModule.cone (F.restrictLeftMap (g.comp f))).HasRelativeBound (min n m)) ∧
    (Function.Surjective F.obj → F.IsStrict →
      (RightModule.cone r).HasRelativeBound n →
        (RightModule.cone (F.restrictRightMap r)).HasRelativeBound n) ∧
    (∀ T : C.RightModule,
      (barTensor (F.induceRight T) L).Acyclic ↔ (barTensor T (F.restrictLeft L)).Acyclic) :=
  ⟨(shiftedYoneda_roundtrip N X a b ψ ψ.unitImage ψ.unitImage_closed ψ.unitImage_mem).1,
   exists_coneExtend_of_Hdeg_eq_bot ψ φ,
   fun u => cone_cohGE_iff_surj_inj u n,
   leftModule_cone_comp_hasRelativeBound_min f g,
   fun hsurj hF hf hg => leftModule_restrictCone_comp_of_strict F hsurj hF f g hf hg,
   fun hsurj hF hr => rightModule_restrictCone_of_strict F hsurj hF r hr,
   fun T => derivedChangeOfRingsRight_acyclic_iff F T L⟩

/-- **Master Theorem 3 (Bar Products, Exhaustive Module Filtrations & Bar-Bishift Descent).**
Unites `BarProduct`, `BarModuleFiltration`, `BarBishift`, `Bishift`, `BishiftCone`, and
`LeftBarCone`: delivers simultaneously two-sided binary-product splitting of `HasRelativeBound`,
objectwise `JointlyQuasiIso` relative-bound splitting, single- and double-filtration relative-bound
descent on both sides, lowest-degree stage-zero injectivity, and bishifted filtration and
bimodule tensor-left shift laws. -/
theorem master_bar_product_filtration_bishift_descent {C D : DGCat K}
    (M₁ M₂ : C.RightModule) (L₁ L₂ : C.LeftModule)
    (F : L₁.Filtration) (I : ∀ p, (F.layer p).Filtration)
    (FR : M₁.Filtration) (IR : ∀ p, (FR.layer p).Filtration)
    (B : Bimodule C D) (a b n d : ℤ) :
    ((L₁.prod L₂).HasRelativeBound n ↔ L₁.HasRelativeBound n ∧ L₂.HasRelativeBound n) ∧
    ((M₁.prod M₂).HasRelativeBound n ↔ M₁.HasRelativeBound n ∧ M₂.HasRelativeBound n) ∧
    ((∀ p q, ((I p).layer q).HasRelativeBound d) → L₁.HasRelativeBound d) ∧
    ((∀ p q, ((IR p).layer q).HasRelativeBound d) → M₁.HasRelativeBound d) ∧
    ((∀ j, (F.layer (j + 1)).HasRelativeBound d) → M₁.CohGE 0 →
      ∀ η ∈ (barTensor M₁ (F.stage 0)).Hδ d, (barMap M₁ (F.incl 0)).mapH η = 0 → η = 0) ∧
    ((∀ j, (F.layer j).HasRelativeBound d) → (L₁.bishift a b).HasRelativeBound (d + (a + b))) ∧
    ((barTensor M₁ ((L₁.prod L₂).bishift a b)).CohGE n ↔
      (barTensor M₁ L₁).CohGE (n - (a + b)) ∧ (barTensor M₁ L₂).CohGE (n - (a + b))) ∧
    ((B.tensorLeft (L₁.bishift a b)).HasRelativeBound n ↔
      (B.tensorLeft L₁).HasRelativeBound (n - (a + b))) :=
  ⟨leftModule_prod_hasRelativeBound_iff L₁ L₂ n,
   rightModule_prod_hasRelativeBound_iff M₁ M₂ n,
   leftModule_doubleFiltration_hasRelativeBound F I,
   rightModule_doubleFiltration_hasRelativeBound FR IR,
   fun hl hM η hη h0 => leftModule_filtration_incl_zero_injective F hl M₁ hM η hη h0,
   leftModule_filtration_bishift_hasRelativeBound F a b d,
   barTensorBishift_leftProd_cohGE_iff M₁ L₁ L₂ a b n,
   tensorLeftBishift_hasRelativeBound_iff B L₁ a b n⟩

/-- **Master Theorem 4 (Induced Cones, Marked Induction & Sector Induction Assembly).**
Unites `InducedCone`, `MarkedInduction`, `SectorInduction`, `ConeComparison`, `BarProduct`,
`BarBishift`, and `RestrictionBound` inside a `DGCatBishiftBarConeMasterPackage`: delivers
simultaneously the bishifted induced-cone bound law, marked induction tested and bishifted-cone
`CohGE` equivalences and relative-bound propagation, change-of-rings section length-zero roundtrip
and `inducedAug` evaluation, co-Yoneda detection, and joint quasi-isomorphism sector splitting. -/
theorem master_induced_cone_marked_sector_assembly {C D : DGCat K} {F : DGFunctor C D}
    {L P L' P' Q : C.LeftModule} {L₀ P₀ Q₀ : D.LeftModule}
    {M : C.RightModule} {T : D.RightModule}
    {f : L.Hom P} {g : L'.Hom P'} {u : L.Hom L'} {v : P.Hom P'}
    {w : ∀ c x, (v.app c).f ((f.app c).f x) = (g.app c).f ((u.app c).f x)}
    {B₁ B₂ : Bimodule C D} {φ : Bimodule.Hom B₁ B₂}
    {u₀ : L.Hom P} {v₀ : P.Hom Q}
    {f₀ : L₀.Hom P₀} {g₀ : P₀.Hom Q₀}
    {X : C.Obj} {a b : ℤ}
    {ψ : ((C.yoneda X).bishift a b).Hom L} {φext : L.Hom P}
    {Fil : L.Filtration}
    {η : (C.yoneda X).Hom L} {η' : (D.yoneda (F.obj X)).Hom L₀}
    {MI : F.MarkedInduction η η'} {vsec : L.Hom (F.restrictLeft L₀)}
    (MP : DGCatBishiftBarConeMasterPackage F M T f g u v w φ u₀ v₀ f₀ g₀ ψ φext Fil η η' MI vsec)
    (L₁ L₂ : D.LeftModule) (v₁ : L.Hom (F.restrictLeft L₁)) (v₂ : L.Hom (F.restrictLeft L₂))
    (n : ℤ) :
    (((Bimodule.ofFunctor F).tensorLeft (LeftModule.cone (η.bishift a b))).HasRelativeBound n ↔
      (LeftModule.cone ((Bimodule.ofFunctor F).mapTensorLeft η)).HasRelativeBound (n - (a + b))) ∧
    ((barTensor (F.restrictRight T) (LeftModule.cone (η.bishift a b))).CohGE n ↔
      (barTensor T (LeftModule.cone (η'.bishift a b))).CohGE n) ∧
    ((L.HasRelativeBound n → L₀.HasRelativeBound n) ∧
      ((LeftModule.cone η).HasRelativeBound n → (LeftModule.cone η').HasRelativeBound n)) ∧
    (∃ s : GComplex.Hom (barTensor (F.restrictRight T) L) (barTensor T (F.induceLeft L)),
      s.QuasiIso ∧
        (∀ c (m : (T.obj (F.obj c)).V) (x : (L.obj c).V),
          (F.derivedChangeOfRings T L).f
              (s.f ((barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x))) =
            (barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x)) ∧
        (∀ c (m : (T.obj (F.obj c)).V) (x : (L.obj c).V),
          (barMap T (F.inducedAug L L₀ vsec)).f
              (s.f ((barPair (F.restrictRight T) L c).f (m ⊗ₜ[K] x))) =
            (barPair T L₀ (F.obj c)).f (m ⊗ₜ[K] (vsec.app c).f x))) ∧
    (∀ c, (((F.inducedAug L L₀ vsec).app (F.obj c)).comp
      (barMapRight (F.coyonedaMap c) L)).QuasiIso ↔ (vsec.app c).QuasiIso) ∧
    ((∀ d, GComplex.JointlyQuasiIso
        ((F.inducedAug L L₁ v₁).app d) ((F.inducedAug L L₂ v₂).app d)) →
      ((barTensor (F.restrictRight T) L).CohGE n ↔
        (barTensor T L₁).CohGE n ∧ (barTensor T L₂).CohGE n)) :=
  ⟨tensorLeftModuleCone_bishift_hasRelativeBound_iff (Bimodule.ofFunctor F) η a b n,
   markedInduction_testCone_bishift_cohGE_iff MI T a b n,
   MP.inducedMarkedSecPkg.markedRelativeBound n,
   MP.inducedMarkedSecPkg.sectionRoundtripAndAug,
   MP.inducedMarkedSecPkg.coyonedaQuasiIso,
   fun hsplit => (sectorInduction_prod_split F T L L₁ L₂ v₁ v₂ hsplit n).1⟩

end MasterAssembly

end ExoticS4.Lib.Homological.DGCat.DGCatBishiftBarConeAssembly
