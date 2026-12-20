module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Homological.DGCat.RelativeBarTerms
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Homological.DGCat.RelativeBarEdge
public import ExoticS4.Lib.Homological.DGCat.RelativeConeComparison
public import ExoticS4.Lib.Homological.DGCat.RelativeRemainderBound
public import ExoticS4.Lib.Homological.DGCat.RelativeTermCohomology
public import ExoticS4.Lib.Homological.DGCat.RelativeSkeleta
public import ExoticS4.Lib.Homological.DGCat.RelativeSkeletonLayers
public import ExoticS4.Lib.Homological.DGCat.RelativeBarConvergence
public import ExoticS4.Lib.Homological.DGCat.RelativeBarShift
public import ExoticS4.Lib.Homological.DGCat.RelativeBarSupport
public import ExoticS4.Lib.Homological.DGCat.RelativeStringClasses
public import ExoticS4.Lib.Homological.DGCat.BarFiltration
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage

/-!
# Relative bar augmentation tower, skeletal convergence, spectral pages, and string support descent

This pure-library assembly unifies fifteen `ExoticS4.Lib.Homological.DGCat` leaves covering the
normalized relative bar resolution, its fiber skeleta, the bar-length spectral pages `E₁`/`E₂`,
and support descent on disjoint-vertex symbol strings (Paper F l.3017–3048 and Paper X
l.253–258, 3803–3811, 6424–6451, 8148–8153):

1. **`RelativeBarAugmentationTowerPackage`** (split augmentation, edge injectivity, and remainder
   quasi-isomorphism): unifies `RelativeBarLayers`, `RelativeBarTerms`, `RelativeBarCounit`,
   `RelativeBarEdge`, `RelativeConeComparison`, and `RelativeRemainderBound` into an inductive
   augmentation-remainder package preserving `HasRelativeBound` at every stage, exposing
   arbitrary-degree relative edge injectivity (`barTensor_restrict_injective_of_strict_at_bound`)
   and bidegree remainder comparisons (`remainderProjectionHdegEquiv`).
2. **`RelativeSkeletaConvergencePackage`** (skeleta fiber layers and eventual remainder vanishing):
   combines `RelativeSkeleta`, `RelativeSkeletonLayers`, `RelativeBarConvergence`, and
   `RelativeBarShift` to establish exact bigraded layer equivalences
   `(F.relativeTestedInduction M L n).Hdeg h q ≃ₗ[k] (F.shiftedRelativeLayer M L n).Hdeg h q`,
   finite-stage stabilization of tested relative skeleta in any fixed bidegree `(h, q)`, and
   cohomology isomorphism with the target derived tensor `barTensor M L`.
3. **`BarLengthSpectralPagePackage`** (bar-length filtration, `E₁`/`E₂` differentials, and
   page-two vanishing): packages `BarFiltration` and `BarLengthPage`, identifying the subcomplex
   filtration image with `barLengthH`, constructing the canonical edge map `E₂^0 → H(barTensor)`,
   and proving explicit shortening, homogeneous bidegree vanishing, global `E₂`-vanishing, and
   support detection criteria for total-bar classes from `E₁` and `E₂`.
4. **`RelativeStringSupportDescentPackage`** (Paper F l.3022–3048 support detection on
   disjoint-vertex strings): unifies `RelativeTermCohomology`, `RelativeBarSupport`, and
   `RelativeStringClasses` to prove that any prime in `Module.support R (barTensor M L).H`
   descends to the support of a fixed-string relative term indexed by a finite symbol tuple
   `σ : Fin (i + 1) → C.Obj` with nontrivial final coefficient `L.obj (F.obj (σ (Fin.last i)))`.
5. **Combined theorems** connecting all four packages.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.RelativeBarSkeletaSupportAssembly

open TensorProduct DirectSum Filter
open ExoticS4
open ExoticS4.Strict
open ExoticS4.GComplex
open ExoticS4.DGCat

set_option maxSynthPendingDepth 16

/-! ## Section 1: Bigraded cohomology, shifts, and filtration stabilization foundations -/

section BigradedFoundations

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-- Homogeneous cohomology projection fixes classes already in that bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ he => Subtype.ext (hφ.1 (congrArg Subtype.val he)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (A.HProj (h, q) ξ) = η
       rw [φ.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]⟩

/-- Evaluating `hdegEquivOfQuasiIso` recovers `φ.mapH`. -/
theorem hdegEquivOfQuasiIso_apply (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ)
    (ξ : A.Hdeg h q) : ((hdegEquivOfQuasiIso φ hφ h q ξ : B.Hdeg h q) : B.H) = φ.mapH ξ :=
  rfl

/-- A span of quasi-isomorphisms induces a linear equivalence in every bidegree `(h, q)`. -/
def hdegEquivOfQuasiIsomorphic (hAB : GComplex.QuasiIsomorphic A B) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  let _Z := Classical.choose hAB
  let f := Classical.choose (Classical.choose_spec hAB)
  let g := Classical.choose (Classical.choose_spec (Classical.choose_spec hAB))
  let hfg := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hAB))
  (hdegEquivOfQuasiIso f hfg.1 h q).symm.trans (hdegEquivOfQuasiIso g hfg.2 h q)

private theorem eq_bot_of_linearEquiv_bot {M N : Type*}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {S : Submodule k M} {T : Submodule k N} (e : S ≃ₗ[k] T) (hS : S = ⊥) : T = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have h1 : (e.symm ⟨y, hy⟩ : M) ∈ (⊥ : Submodule k M) := hS ▸ (e.symm ⟨y, hy⟩).property
  have h2 : e.symm ⟨y, hy⟩ = 0 := Subtype.ext ((Submodule.mem_bot k).mp h1)
  have h3 : (⟨y, hy⟩ : T) = 0 := by
    rw [← e.apply_symm_apply ⟨y, hy⟩, h2, e.map_zero]
  exact congrArg Subtype.val h3

/-- Vanishing in bidegree `(h, q)` is invariant under `GComplex.QuasiIsomorphic`. -/
theorem hdeg_eq_bot_iff_of_quasiIsomorphic (hAB : GComplex.QuasiIsomorphic A B) (h q : ℤ) :
    A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ :=
  let e := hdegEquivOfQuasiIsomorphic hAB h q
  ⟨eq_bot_of_linearEquiv_bot e, eq_bot_of_linearEquiv_bot e.symm⟩

/-- A diagonal lower bound `A.CohGE n` forces `A.Hdeg h q = ⊥` whenever `h + q < n`. -/
theorem hdeg_eq_bot_of_cohGE (A : GComplex k) {n h q : ℤ} (hA : A.CohGE n) (hlt : h + q < n) :
    A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have hmem : ξ ∈ A.Hδ (h + q) :=
    Submodule.mem_iSup_of_mem h (by simpa only [add_sub_cancel_left] using hξ)
  rwa [hA (h + q) hlt] at hmem

/-- The homological suspension shifts bidegree `(h + 1, q)` to `(h, q)` on cohomology. -/
def shiftHdegEquiv (A : GComplex k) (h q : ℤ) : A.Hdeg (h + 1) q ≃ₗ[k] A.shift.Hdeg h q where
  toFun ξ := ⟨A.shiftCohomology ξ.val, by
    obtain ⟨x, hx, hdeg, hξ⟩ := A.exists_cls_of_mem_Hdeg ξ.property
    rw [← hξ, GComplex.shiftCohomology_cls]
    exact A.shift.cls_mem_Hdeg (neg_eq_zero.mpr hx) hdeg⟩
  map_add' _ _ := Subtype.ext (A.shiftCohomology.map_add _ _)
  map_smul' _ _ := Subtype.ext (A.shiftCohomology.map_smul _ _)
  invFun η := ⟨A.shiftCohomology.symm η.val, by
    obtain ⟨x, hx, hdeg, hη⟩ := A.shift.exists_cls_of_mem_Hdeg η.property
    have hinv : A.shiftCohomology.symm (A.shift.cls x hx) = A.cls x (neg_eq_zero.mp hx) :=
      A.shiftCohomology.injective
        ((A.shiftCohomology.apply_symm_apply _).trans
          (GComplex.shiftCohomology_cls A x (neg_eq_zero.mp hx)).symm)
    rw [← hη, hinv]
    exact A.cls_mem_Hdeg (neg_eq_zero.mp hx) hdeg⟩
  left_inv ξ := Subtype.ext (A.shiftCohomology.symm_apply_apply ξ.val)
  right_inv η := Subtype.ext (A.shiftCohomology.apply_symm_apply η.val)

/-- Evaluating `shiftHdegEquiv` agrees with `shiftCohomology`. -/
theorem shiftHdegEquiv_apply (A : GComplex k) (h q : ℤ) (ξ : A.Hdeg (h + 1) q) :
    ((shiftHdegEquiv A h q ξ : A.shift.Hdeg h q) : A.shift.H) = A.shiftCohomology ξ :=
  rfl

/-- Iterating homological suspension `n` times shifts bidegree `(h + n, q)` to `(h, q)`. -/
def iterateShiftHdegEquiv (A : GComplex k) :
    ∀ (n : ℕ) (h q : ℤ), A.Hdeg (h + n) q ≃ₗ[k] ((GComplex.shift^[n]) A).Hdeg h q
  | 0, h, q => LinearEquiv.ofEq _ _ (by simp)
  | n + 1, h, q =>
    (LinearEquiv.ofEq _ _ (by push_cast; ring_nf)).trans
      ((iterateShiftHdegEquiv A n (h + 1) q).trans
        (shiftHdegEquiv ((GComplex.shift^[n]) A) h q))

/-- Quantum regrading shifts cohomology bidegree `(h, q - j)` to `(h, q)`. -/
def qshiftHdegEquiv (A : GComplex k) (j h q : ℤ) :
    A.Hdeg h (q - j) ≃ₗ[k] (A.qshift j).Hdeg h q :=
  LinearEquiv.ofBijective
    ((LinearMap.id : A.H →ₗ[k] (A.qshift j).H).restrict fun _ hξ => hξ)
    ⟨fun _ _ he => Subtype.ext (congrArg Subtype.val he),
     fun ⟨η, hη⟩ => ⟨⟨η, hη⟩, rfl⟩⟩

/-- For maps `A → B → C` whose composite is a quasi-isomorphism, `remainderProjection` identifies
`(cone v).Hdeg h q` with `(cone u).Hdeg (h + 1) q`. -/
def remainderProjectionHdegEquiv (u : GComplex.Hom A B) (v : GComplex.Hom B C)
    (huv : (v.comp u).QuasiIso) (h q : ℤ) :
    (GComplex.cone v).Hdeg h q ≃ₗ[k] (GComplex.cone u).Hdeg (h + 1) q :=
  (hdegEquivOfQuasiIso (GComplex.remainderProjection u v)
    (GComplex.remainderProjection_quasiIso u v huv) h q).trans
    (shiftHdegEquiv (GComplex.cone u) h q).symm

end BigradedFoundations

section ConeAndFiltrationStabilization

variable {k : Type} [Field k] {A B : GComplex k}

/-- Exactness of `H^{h-1,q}(cone φ) → H^{h,q}(A) → H^{h,q}(B)` at `H^{h,q}(A)`. -/
theorem eq_zero_of_mem_Hdeg_of_cone_Hdeg (φ : GComplex.Hom A B) {h q : ℤ}
    (hC : (GComplex.cone φ).Hdeg (h - 1) q = ⊥) {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q)
    (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨a, ha, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b₀, hb₀, hdb₀⟩ := B.exists_primitive_of_mem_deg (φ.deg_le h q hdeg) b hb
  have hc : (GComplex.cone φ).d ((a, -b₀) : A.V × B.V) = 0 := by
    rw [GComplex.cone_d_apply, ha, map_neg, hdb₀]
    simp
  have hmem : (GComplex.cone φ).cls _ hc ∈ (GComplex.cone φ).Hdeg (h - 1) q :=
    (GComplex.cone φ).cls_mem_Hdeg hc
      ((GComplex.mem_cone_deg φ).mpr ⟨by rwa [sub_add_cancel], neg_mem hb₀⟩)
  rw [hC, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hmem
  obtain ⟨⟨a'', b''⟩, he⟩ := hmem
  rw [GComplex.cone_d_apply] at he
  have e1 := congrArg Prod.fst he
  simp only at e1
  exact (GComplex.cls_eq_zero_iff_exists A a ha).mpr ⟨-a'', by rw [map_neg, e1]⟩

/-- Exactness of `H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)` at `H^{h,q}(B)`. -/
theorem exists_mem_Hdeg_of_cone_Hdeg (φ : GComplex.Hom A B) {h q : ℤ}
    (hC : (GComplex.cone φ).Hdeg h q = ⊥) {η : B.H} (hη : η ∈ B.Hdeg h q) :
    ∃ ξ ∈ A.Hdeg h q, φ.mapH ξ = η := by
  have hz : (GComplex.coneIncl φ).mapH η = 0 := by
    have hm := (GComplex.coneIncl φ).mapH_mem_Hdeg hη
    rwa [hC, Submodule.mem_bot] at hm
  obtain ⟨ξ, hξ⟩ := GComplex.exists_mapH_eq_of_coneIncl φ hz
  refine ⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ, ?_⟩
  rw [φ.mapH_HProj, hξ, hproj_of_mem_hdeg B hη]

/-- A chain map whose cone vanishes in bidegrees `(h - 1, q)` and `(h, q)` induces a bijection
between `A.Hdeg h q` and `B.Hdeg h q`. -/
theorem bijOn_mapH_Hdeg_of_cone (φ : GComplex.Hom A B) {h q : ℤ}
    (h₁ : (GComplex.cone φ).Hdeg (h - 1) q = ⊥) (h₂ : (GComplex.cone φ).Hdeg h q = ⊥) :
    Set.BijOn φ.mapH (A.Hdeg h q) (B.Hdeg h q) := by
  refine ⟨fun ξ hξ => φ.mapH_mem_Hdeg hξ, fun ξ hξ ξ' hξ' he => ?_, fun η hη => ?_⟩
  · refine sub_eq_zero.mp (eq_zero_of_mem_Hdeg_of_cone_Hdeg φ h₁ (sub_mem hξ hξ') ?_)
    rw [map_sub, he, sub_self]
  · obtain ⟨ξ, hξ, rfl⟩ := exists_mem_Hdeg_of_cone_Hdeg φ h₂ hη
    exact ⟨ξ, hξ, rfl⟩

/-- Linear equivalence on `Hdeg h q` induced by a chain map whose cone vanishes in
bidegrees `(h - 1, q)` and `(h, q)`. -/
def hdegEquivOfConeVanishing (φ : GComplex.Hom A B) {h q : ℤ}
    (h₁ : (GComplex.cone φ).Hdeg (h - 1) q = ⊥) (h₂ : (GComplex.cone φ).Hdeg h q = ⊥) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    (Set.BijOn.bijective (bijOn_mapH_Hdeg_of_cone φ h₁ h₂))

/-- Compatibility of a filtration's inclusions with a single transition map on cohomology. -/
theorem filtration_incl_mapH_next (Φ : GComplex.Filtration A) (n : ℕ) (ξ : (Φ.stage n).H) :
    (Φ.incl (n + 1)).mapH ((Φ.next n).mapH ξ) = (Φ.incl n).mapH ξ := by
  rw [← GComplex.Hom.mapH_comp]
  exact GComplex.Hom.mapH_congr (fun x => Φ.incl_next n x) ξ

/-- Compatibility of a filtration's inclusions with iterated transition maps on cohomology. -/
theorem filtration_incl_mapH_trans (Φ : GComplex.Filtration A) (n : ℕ) (ξ : (Φ.stage n).H) :
    ∀ m, (Φ.incl (n + m)).mapH (Φ.trans n m ξ) = (Φ.incl n).mapH ξ
  | 0 => rfl
  | m + 1 =>
    (filtration_incl_mapH_next Φ (n + m) (Φ.trans n m ξ)).trans
      (filtration_incl_mapH_trans Φ n ξ m)

/-- Iterated transition maps of a filtration preserve every bidegree `(h, q)`. -/
theorem filtration_trans_mem_Hdeg (Φ : GComplex.Filtration A) (n : ℕ) {h q : ℤ}
    {ξ : (Φ.stage n).H} (hξ : ξ ∈ (Φ.stage n).Hdeg h q) :
    ∀ m, Φ.trans n m ξ ∈ (Φ.stage (n + m)).Hdeg h q
  | 0 => hξ
  | m + 1 => (Φ.next (n + m)).mapH_mem_Hdeg (filtration_trans_mem_Hdeg Φ n hξ m)

/-- If all transition cones from stage `N` onward vanish in bidegrees `(h - 1, q)` and `(h, q)`,
then iterated transition maps starting at any `n ≥ N` are injective on `H^{h,q}`. -/
theorem filtration_eq_zero_of_trans_eq_zero_of_vanishing (Φ : GComplex.Filtration A)
    {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N, (GComplex.cone (Φ.next n)).Hdeg (h - 1) q = ⊥ ∧
      (GComplex.cone (Φ.next n)).Hdeg h q = ⊥)
    {n : ℕ} (hn : N ≤ n) :
    ∀ (m : ℕ) (ξ : (Φ.stage n).H), ξ ∈ (Φ.stage n).Hdeg h q → Φ.trans n m ξ = 0 → ξ = 0
  | 0, _, _, h0 => h0
  | m + 1, ξ, hξ, h0 => by
    refine filtration_eq_zero_of_trans_eq_zero_of_vanishing Φ hvan hn m ξ hξ ?_
    have hv := hvan (n + m) (le_trans hn (Nat.le_add_right n m))
    refine (bijOn_mapH_Hdeg_of_cone (Φ.next (n + m)) hv.1 hv.2).injOn
      (filtration_trans_mem_Hdeg Φ n hξ m) (zero_mem _) ?_
    rw [map_zero]
    exact h0

/-- If all transition cones from stage `N` onward vanish in bidegrees `(h - 1, q)` and `(h, q)`,
then every class in `H^{h,q}(stage (n + m))` for `n ≥ N` comes from `stage n` up to the maps
to `A`. -/
theorem filtration_exists_incl_mapH_eq_of_vanishing (Φ : GComplex.Filtration A)
    {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N, (GComplex.cone (Φ.next n)).Hdeg (h - 1) q = ⊥ ∧
      (GComplex.cone (Φ.next n)).Hdeg h q = ⊥)
    {n : ℕ} (hn : N ≤ n) :
    ∀ (m : ℕ) (η : (Φ.stage (n + m)).H), η ∈ (Φ.stage (n + m)).Hdeg h q →
      ∃ ξ ∈ (Φ.stage n).Hdeg h q, (Φ.incl n).mapH ξ = (Φ.incl (n + m)).mapH η
  | 0, η, hη => ⟨η, hη, rfl⟩
  | m + 1, η, hη => by
    have hv := hvan (n + m) (le_trans hn (Nat.le_add_right n m))
    obtain ⟨η', hη', rfl⟩ := (bijOn_mapH_Hdeg_of_cone (Φ.next (n + m)) hv.1 hv.2).surjOn hη
    obtain ⟨ξ, hξ, he⟩ := filtration_exists_incl_mapH_eq_of_vanishing Φ hvan hn m η' hη'
    exact ⟨ξ, hξ, he.trans (filtration_incl_mapH_next Φ (n + m) η').symm⟩

/-- General finite-stage stabilization of an exhaustive separated filtration in a single
bidegree `(h, q)`: once all transition cones from stage `N` onward vanish in `(h - 1, q)` and
`(h, q)`, the inclusion from any stage `n ≥ N` induces a bijection on `H^{h,q}`. -/
theorem filtration_incl_bijOn_Hdeg_of_vanishing (Φ : GComplex.Filtration A)
    {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N, (GComplex.cone (Φ.next n)).Hdeg (h - 1) q = ⊥ ∧
      (GComplex.cone (Φ.next n)).Hdeg h q = ⊥)
    {n : ℕ} (hn : N ≤ n) :
    Set.BijOn (Φ.incl n).mapH ((Φ.stage n).Hdeg h q) (A.Hdeg h q) := by
  refine ⟨fun ξ hξ => (Φ.incl n).mapH_mem_Hdeg hξ, fun ξ hξ ξ' hξ' he => ?_, fun η hη => ?_⟩
  · refine sub_eq_zero.mp ?_
    have h0 : (Φ.incl n).mapH (ξ - ξ') = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨m, hm⟩ := Φ.separated n (ξ - ξ') h0
    exact filtration_eq_zero_of_trans_eq_zero_of_vanishing Φ hvan hn m _ (sub_mem hξ hξ') hm
  · obtain ⟨n', η', rfl⟩ := Φ.exhaustive η
    have hη' : (Φ.incl n').mapH ((Φ.stage n').HProj (h, q) η') = (Φ.incl n').mapH η' := by
      rw [GComplex.Hom.mapH_HProj, hproj_of_mem_hdeg A hη]
    have hmem := (Φ.stage n').HProj_mem (h, q) η'
    rw [← hη']
    rcases le_total n' n with hle | hle
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact ⟨_, filtration_trans_mem_Hdeg Φ n' hmem m, filtration_incl_mapH_trans Φ n' _ m⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact filtration_exists_incl_mapH_eq_of_vanishing Φ hvan hn m _ hmem

/-- Linear equivalence `(Φ.stage n).Hdeg h q ≃ₗ[k] A.Hdeg h q` above a bidegree stabilization
threshold `N`. -/
def filtrationHdegEquivOfVanishing (Φ : GComplex.Filtration A) {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N, (GComplex.cone (Φ.next n)).Hdeg (h - 1) q = ⊥ ∧
      (GComplex.cone (Φ.next n)).Hdeg h q = ⊥)
    {n : ℕ} (hn : N ≤ n) : (Φ.stage n).Hdeg h q ≃ₗ[k] A.Hdeg h q :=
  LinearEquiv.ofBijective
    ((Φ.incl n).mapH.restrict fun _ hξ => (Φ.incl n).mapH_mem_Hdeg hξ)
    (Set.BijOn.bijective (filtration_incl_bijOn_Hdeg_of_vanishing Φ hvan hn))

/-- Evaluating `filtrationHdegEquivOfVanishing` recovers `(Φ.incl n).mapH`. -/
theorem filtrationHdegEquivOfVanishing_apply (Φ : GComplex.Filtration A) {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N, (GComplex.cone (Φ.next n)).Hdeg (h - 1) q = ⊥ ∧
      (GComplex.cone (Φ.next n)).Hdeg h q = ⊥)
    {n : ℕ} (hn : N ≤ n) (ξ : (Φ.stage n).Hdeg h q) :
    ((filtrationHdegEquivOfVanishing Φ hvan hn ξ : A.Hdeg h q) : A.H) = (Φ.incl n).mapH ξ :=
  rfl

end ConeAndFiltrationStabilization

/-! ## Section 2: `RelativeBarAugmentationTowerPackage` -/

section AugmentationTower

section CommRingLayer

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- For a strict dg functor, every left slice of `F.relativeCofiber` has relative bound `1`. -/
theorem relativeCofiber_left_hasRelativeBound (F : DGFunctor C D) (hF : F.IsStrict) (a : C.Obj) :
    (F.relativeCofiber.left a).HasRelativeBound 1 := by
  rw [F.relativeCofiber_left]
  exact (hF a).1

/-- For a strict dg functor, every right slice of `F.relativeCofiber` has relative bound `1`. -/
theorem relativeCofiber_right_hasRelativeBound (F : DGFunctor C D) (hF : F.IsStrict) (a : C.Obj) :
    (F.relativeCofiber.right a).HasRelativeBound 1 := by
  rw [F.relativeCofiber_right]
  exact (hF a).2

/-- Testing `F.relativeLeftTerm L n` against any right module `M` with `M.CohGE m` gives the
diagonal lower bound `d + m + n`. -/
theorem relativeLeftTerm_cohGE_of_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d)
    (n : ℕ) (M : C.RightModule) {m : ℤ} (hM : M.CohGE m) :
    (barTensor M (F.relativeLeftTerm L n)).CohGE (d + m + n) := by
  induction n generalizing M m with
  | zero => simpa [DGFunctor.relativeLeftTerm] using hL.add_test_bound M hM
  | succ n ih =>
    have h := ih (F.relativeCofiber.tensorRight M) (F.relativeCofiber_test_cohGE hF M hM)
    have ha := barModuleAssoc_quasiIso M F.relativeCofiber (F.relativeLeftTerm L n)
    have h' := GComplex.CohGE.of_injective _ ha.1 h
    simpa only [DGFunctor.relativeLeftTerm, Nat.cast_succ, add_assoc, add_comm, add_left_comm]
      using h'

/-- Each iterated relative left term `F.relativeLeftTerm L n` has relative bound `d + n`. -/
theorem relativeLeftTerm_hasRelativeBound (F : DGFunctor C D) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.relativeLeftTerm L n).HasRelativeBound (d + n) := by
  intro M hM
  simpa only [add_zero] using relativeLeftTerm_cohGE_of_cohGE F hF L hL n M hM

/-- Objectwise bidegree comparison from the restricted `(n + 1)`-th remainder to the suspended
cone of the relative diagonal unit at stage `n`. -/
def relativeRemainderProjectionHdegEquiv (F : DGFunctor C D) (L : D.LeftModule)
    (n : ℕ) (a : C.Obj) (h q : ℤ) :
    ((F.restrictLeft (F.relativeRemainder L (n + 1))).obj a).Hdeg h q ≃ₗ[k]
      ((LeftModule.cone (F.relativeUnit (F.restrictLeft (F.relativeRemainder L n)))).obj a).Hdeg
        (h + 1) q :=
  (hdegEquivOfQuasiIso ((F.relativeRemainderProjection (F.relativeRemainder L n)).app a)
    (F.relativeRemainderProjection_quasiIso (F.relativeRemainder L n) a) h q).trans
    (shiftHdegEquiv
      ((LeftModule.cone
        (F.relativeUnit (F.restrictLeft (F.relativeRemainder L n)))).obj a) h q).symm

/-- Every target object admits a chain null-homotopy for the `n`-th relative remainder step
whenever `F.obj` is surjective. -/
theorem relativeRemainderStep_contract_all (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (L : D.LeftModule) (n : ℕ) (d : D.Obj) :
    ∃ h : ((F.relativeRemainder L n).obj d).V →ₗ[k]
        ((F.relativeRemainder L (n + 1)).obj d).V,
      ∀ x, ((F.relativeRemainder L (n + 1)).obj d).d (h x) +
        h (((F.relativeRemainder L n).obj d).d x) =
          ((F.relativeRemainderStep L n).app d).f x := by
  obtain ⟨c, rfl⟩ := hsurj d
  exact F.relativeRemainderStep_contract L n c

end CommRingLayer

section FieldLayer

variable {k : Type} [Field k] {C D : DGCat k}

/-- Testing the induced `n`-th relative layer `F.relativeLayer L n` against any right module
`M` with `M.CohGE m` yields diagonal bound `d + m + n`. -/
theorem relativeLayer_cohGE_of_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (barTensor M (F.relativeLayer L n)).CohGE (d + m + n) :=
  (F.derivedChangeOfRings_cohGE_iff M (F.relativeLeftTerm L n) (d + m + n)).2
    (relativeLeftTerm_cohGE_of_cohGE F hF L hL n (F.restrictRight M) (fun c => hM (F.obj c)))

/-- Each induced relative layer `F.relativeLayer L n` has relative bound `d + n`. -/
theorem relativeLayer_hasRelativeBound (F : DGFunctor C D) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.relativeLayer L n).HasRelativeBound (d + n) := by
  intro M hM
  simpa only [add_zero] using relativeLayer_cohGE_of_cohGE F hF M hM L hL n

private theorem iterate_shift_cohGE_aux {T : GComplex k} {e : ℤ} (n : ℕ)
    (hT : T.CohGE (e + n)) : ((GComplex.shift^[n]) T).CohGE e := by
  induction n generalizing T with
  | zero => simpa using hT
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((GComplex.shift_cohGE_iff T (e + n)).2
      (by simpa only [Nat.cast_succ, add_assoc] using hT))

/-- The shifted relative layer `F.shiftedRelativeLayer M L n` has diagonal lower bound `d + m`
whenever `M.CohGE m` and `(F.restrictLeft L).HasRelativeBound d`. -/
theorem shiftedRelativeLayer_cohGE_of_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.shiftedRelativeLayer M L n).CohGE (d + m) :=
  iterate_shift_cohGE_aux n (relativeLayer_cohGE_of_cohGE F hF M hM L hL n)

/-- Inductive preservation of `HasRelativeBound d` on the restricted remainders at every stage
`n` of the augmentation tower. -/
theorem relativeRemainder_restricted_hasRelativeBound (F : DGFunctor C D) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) :
    ∀ n : ℕ, (F.restrictLeft (F.relativeRemainder L n)).HasRelativeBound d
  | 0 => hL
  | n + 1 =>
    F.relativeRemainder_hasRelativeBound hF (F.relativeRemainder L n)
      (relativeRemainder_restricted_hasRelativeBound F hF L hL n)

/-- Every remainder `F.relativeRemainder L n` retains the target relative bound `d`. -/
theorem relativeRemainder_hasRelativeBound_target (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.relativeRemainder L n).HasRelativeBound d :=
  LeftModule.hasRelativeBound_of_strict F hsurj hF (F.relativeRemainder L n) d
    (relativeRemainder_restricted_hasRelativeBound F hF L hL n)

/-- Every tested remainder `barTensor M (F.relativeRemainder L n)` has diagonal bound `d + m`
whenever `M.CohGE m`. -/
theorem relativeTestedRemainder_cohGE (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (barTensor M (F.relativeRemainder L n)).CohGE (d + m) :=
  (relativeRemainder_hasRelativeBound_target F hsurj hF L hL n).add_test_bound M hM

/-- Every tested induced term `F.relativeTestedInduction M L n` has diagonal bound `d + m`
whenever `M.CohGE m`. -/
theorem relativeTestedInduction_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.relativeTestedInduction M L n).CohGE (d + m) :=
  (F.derivedChangeOfRings_cohGE_iff M (F.restrictLeft (F.relativeRemainder L n)) (d + m)).2
    ((relativeRemainder_restricted_hasRelativeBound F hF L hL n).add_test_bound
      (F.restrictRight M) (fun c => hM (F.obj c)))

/-- The cone of the tested augmentation `barMap M (F.relativeAug (F.relativeRemainder L n))`
satisfies `CohGE (d + m)` at every stage `n`. -/
theorem relativeAugCone_cohGE (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (GComplex.cone (barMap M (F.relativeAug (F.relativeRemainder L n)))).CohGE (d + m) :=
  GComplex.CohGE.of_injective _ (leftBarCone_quasiIso M (F.relativeAug _)).1
    (relativeTestedRemainder_cohGE F hsurj hF M hM L hL (n + 1))

/-- The bar reassociation inverse used in the relative bar edge section. -/
def relativeEdgeAssocInv (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule) :
    GComplex.Hom (barTensor ((Bimodule.ofFunctor F).tensorRight M) X)
      (barTensor M (F.induceLeft X)) :=
  Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()

/-- The graded linear section of `F.derivedChangeOfRings M X`, obtained by inserting the target
identity into the representable Yoneda factor and reassociating. -/
def relativeEdgeLinearSection (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule) :
    (barTensor (F.restrictRight M) X).V →ₗ[k] (barTensor M (F.induceLeft X)).V :=
  (relativeEdgeAssocInv F M X).f ∘ₗ
    barMapFirst (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
      (fun c => (yonedaUnit M (F.obj c)).f) X

/-- `relativeEdgeLinearSection` is a right inverse to `F.derivedChangeOfRings M X`. -/
theorem relativeEdgeLinearSection_section (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (x : (barTensor (F.restrictRight M) X).V) :
    (F.derivedChangeOfRings M X).f (relativeEdgeLinearSection F M X x) = x := by
  let P := Bimodule.ofFunctor F
  let y := barMapFirst (M := F.restrictRight M) (M' := P.tensorRight M)
    (fun c => (yonedaUnit M (F.obj c)).f) X x
  have ha := Bimodule.barAssoc_inv_apply X.asBimodule P M.asBimodule () () y
  change (barMapRight (F.tensorRightAug M) X).f
    ((Bimodule.barAssoc X.asBimodule P M.asBimodule () ()).f
      ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f y)) = x
  rw [ha, Bimodule.barMapRight_first]
  change (barMapFirst (fun c => ((F.tensorRightAug M).app c).f) X ∘ₗ
    barMapFirst (fun c => (yonedaUnit M (F.obj c)).f) X) x = x
  erw [barMapFirst_comp (M := F.restrictRight M) (M' := P.tensorRight M)
    (M'' := F.restrictRight M) (fun c => ((F.tensorRightAug M).app c).f)
    (fun c => (yonedaUnit M (F.obj c)).f) X]
  exact (LinearMap.congr_fun (barMapFirst_congr (L := X)
    (g' := fun _ => LinearMap.id) (fun c m => yonedaAug_unit M (F.obj c) m)) x).trans
      (LinearMap.congr_fun (barMapFirst_id (F.restrictRight M) X) x)

/-- `relativeEdgeLinearSection` preserves every bigraded piece. -/
theorem relativeEdgeLinearSection_deg (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (h q : ℤ) (x : (barTensor (F.restrictRight M) X).V)
    (hx : x ∈ (barTensor (F.restrictRight M) X).deg h q) :
    relativeEdgeLinearSection F M X x ∈ (barTensor M (F.induceLeft X)).deg h q := by
  apply (relativeEdgeAssocInv F M X).map_mem_deg
  simpa only [zero_add] using barMapFirst_bideg 0 0
    (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
    (fun c => (yonedaUnit M (F.obj c)).f)
    (fun c a b z hz => by
      change (yonedaUnit M (F.obj c)).f z ∈ (barTensor M (D.yoneda (F.obj c))).deg (0 + a) (0 + b)
      rw [zero_add, zero_add]
      exact (yonedaUnit M (F.obj c)).map_mem_deg hz)
    X h q x hx

/-- The length-zero pair lift factoring `relativeEdgeLinearSection` on empty bar words. -/
def relativeEdgePairLift (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj (F.obj c)).tensor (X.obj c)) (barTensor M (F.induceLeft X)) :=
  (relativeEdgeAssocInv F M X).comp
    ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).comp
      ((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))))

private theorem relativeEdgeLinearSection_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (z : (M.obj (F.obj c)).V ⊗[k] (X.obj c).V) :
    relativeEdgeLinearSection F M X ((barPair (F.restrictRight M) X c).f z) =
      (relativeEdgePairLift F M X c).f z := by
  suffices h : relativeEdgeLinearSection F M X ∘ₗ (barPair (F.restrictRight M) X c).f =
      (relativeEdgePairLift F M X c).f from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun m x => ?_
  change (Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()).f
    (barMapFirst (fun a => (yonedaUnit M (F.obj a)).f) X
      (barLayerIncl (F.restrictRight M) X 0 (layerGen (F.restrictRight M) X.obj c m x))) =
    (Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x)))
  erw [barMapFirst_incl, mapFirstLayerW_gen, GComplex.Hom.tensorMap_tmul]
  rfl

private theorem relativeEdgePairLift_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (X.obj c).V) :
    (relativeEdgePairLift F M X c).f (m ⊗ₜ[k] x) =
      (barPair M (F.induceLeft X) (F.obj c)).f
        (m ⊗ₜ[k] (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
          (D.id (F.obj c) ⊗ₜ[k] x)) := by
  change (Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x))) = _
  erw [GComplex.Hom.tensorMap_tmul, yonedaUnit_f]
  exact Bimodule.BarReassociate.assocV_gen X.asBimodule (Bimodule.ofFunctor F)
    M.asBimodule () () 0 c 0 (F.obj c) m (D.id (F.obj c)) x

/-- Generalized relative bar edge injectivity for arbitrary diagonal bounds `d` and `m`:
under strict change of rings, there is a chain map preserving length-zero pairs that is
injective on `Hδ (d + m)`. -/
theorem barTensor_restrict_injective_of_strict_at_bound (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (L : D.LeftModule)
    {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) :
    ∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L),
      (∀ (c : C.Obj) (u : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (u ⊗ₜ[k] x)) =
          (barPair M L (F.obj c)).f (u ⊗ₜ[k] x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft L)).Hδ (d + m),
        Φ.mapH η = 0 → η = 0 := by
  let X := F.restrictLeft L
  let ε := F.relativeAug L
  let f := F.derivedChangeOfRings M X
  obtain ⟨s, hs, hp⟩ := f.exists_chain_section_preserving (F.derivedChangeOfRings_quasiIso M X)
    (relativeEdgeLinearSection F M X) (relativeEdgeLinearSection_section F M X)
    (relativeEdgeLinearSection_deg F M X)
  have hε : (GComplex.cone (barMap M ε)).CohGE (d + m) :=
    relativeAugCone_cohGE F hsurj hF M hM L hL 0
  refine ⟨(barMap M ε).comp s, ?_, ?_⟩
  · intro c u x
    let p := barPair (F.restrictRight M) X c
    let z := u ⊗ₜ[k] x
    let q := relativeEdgePairLift F M X c
    have hpz := relativeEdgeLinearSection_pair F M X c z
    have hpd := relativeEdgeLinearSection_pair F M X c
      (((M.obj (F.obj c)).tensor (X.obj c)).d z)
    have hdef : (barTensor M (F.induceLeft X)).d (relativeEdgeLinearSection F M X (p.f z)) =
        relativeEdgeLinearSection F M X ((barTensor (F.restrictRight M) X).d (p.f z)) :=
      (congrArg (barTensor M (F.induceLeft X)).d hpz).trans ((q.comm_apply z).symm.trans
        (hpd.symm.trans (congrArg (relativeEdgeLinearSection F M X) (p.comm_apply z))))
    change (barMap M ε).f (s.f (p.f z)) = _
    refine (congrArg (barMap M ε).f
      ((hp _ hdef).trans (hpz.trans (relativeEdgePairLift_pair F M X c u x)))).trans ?_
    let v : ((F.induceLeft X).obj (F.obj c)).V :=
      (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f (D.id (F.obj c) ⊗ₜ[k] x)
    have hv : (ε.app (F.obj c)).f v = x :=
      (F.relativeAugApp_pair L (F.obj c) c (D.id (F.obj c)) x).trans (L.id_actL (F.obj c) x)
    have hpair := barMapV_pair false M (L := F.induceLeft X) (L' := L)
      (fun d => (ε.app d).f) (F.obj c) u v
    simp only [par_false] at hpair
    exact hpair.trans (congrArg (fun y => (barPair M L (F.obj c)).f (u ⊗ₜ[k] y)) hv)
  · intro η hη hz
    rw [GComplex.Hom.mapH_comp] at hz
    have hs0 := GComplex.injective_of_cone_cohGE (barMap M ε) hε _ (s.mapH_mem_Hδ hη) hz
    have hf : (f.comp s).mapH η = η :=
      (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) hs η).trans (GComplex.Hom.mapH_id _ η)
    rw [GComplex.Hom.mapH_comp, hs0, map_zero] at hf
    exact hf.symm

/-- At every stage `n` of the augmentation tower, the tested augmentation
`barMap M (F.relativeAug (F.relativeRemainder L n))` is injective on `Hδ (d + m)`. -/
theorem barMap_relativeAug_injective_at_bound (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (L : D.LeftModule)
    {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ)
    {η : (F.relativeTestedInduction M L n).H}
    (hη : η ∈ (F.relativeTestedInduction M L n).Hδ (d + m))
    (hz : (barMap M (F.relativeAug (F.relativeRemainder L n))).mapH η = 0) : η = 0 :=
  GComplex.injective_of_cone_cohGE _ (relativeAugCone_cohGE F hsurj hF M hM L hL n) η hη hz

/-- Below diagonal degree `d + m`, each tested remainder step is injective on cohomology. -/
theorem barMap_relativeRemainderStep_injective_below (F : DGFunctor C D) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (L : D.LeftModule)
    {d e : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (he : e < d + m) (n : ℕ)
    {ξ : (barTensor M (F.relativeRemainder L n)).H}
    (hξ : ξ ∈ (barTensor M (F.relativeRemainder L n)).Hδ e)
    (hz : (barMap M (F.relativeRemainderStep L n)).mapH ξ = 0) : ξ = 0 := by
  let f := barMap M (F.relativeAug (F.relativeRemainder L n))
  obtain ⟨η, hη⟩ := F.exists_mapH_eq_of_relativeRemainderStep M L n hz
  obtain ⟨η', hη', hηeq⟩ := f.exists_mem_Hδ_of_mapH_mem (hη.symm ▸ hξ)
  rw [relativeTestedInduction_cohGE F hF M hM L hL n e he, Submodule.mem_bot] at hη'
  exact hη.symm.trans (hηeq.symm.trans (by rw [hη', map_zero]))

/-- Below diagonal degree `d + m`, every iterated remainder transition `relativeRemainderTrans`
is injective on cohomology. -/
theorem relativeRemainderTrans_injective_below (F : DGFunctor C D) (hF : F.IsStrict)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (L : D.LeftModule)
    {d e : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (he : e < d + m) (i : ℕ) :
    ∀ (r : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H},
      ξ ∈ (barTensor M (F.relativeRemainder L i)).Hδ e →
      (F.relativeRemainderTrans M L i r).mapH ξ = 0 → ξ = 0
  | 0, ξ, _, h0 => by
    change (GComplex.Hom.id _).mapH ξ = 0 at h0
    simpa only [GComplex.Hom.mapH_id] using h0
  | r + 1, ξ, hξ, h0 => by
    have hz := (GComplex.Hom.mapH_comp (barMap M (F.relativeRemainderStep L (i + r)))
      (F.relativeRemainderTrans M L i r) ξ).symm.trans h0
    exact relativeRemainderTrans_injective_below F hF M hM L hL he i r hξ
      (barMap_relativeRemainderStep_injective_below F hF M hM L hL he (i + r)
        ((F.relativeRemainderTrans M L i r).mapH_mem_Hδ hξ) hz)

/-- Inductive augmentation-remainder tower package for a strict, object-surjective dg functor
`F : DGFunctor C D` and a left `D`-module `L` whose restriction has relative bound `d`. -/
structure RelativeBarAugmentationTowerPackage
    (F : DGFunctor C D) (L : D.LeftModule) (d : ℤ) where
  /-- The relative cofiber bimodule `cofib(C → D(F -, F -))`. -/
  cofiber : Bimodule C C
  /-- Identification of `cofiber` with `F.relativeCofiber`. -/
  cofiber_eq : cofiber = F.relativeCofiber
  /-- The stage-`n` relative augmentation map. -/
  augMap : ∀ n : ℕ,
    (F.induceLeft (F.restrictLeft (F.relativeRemainder L n))).Hom (F.relativeRemainder L n)
  /-- The stage-`n` chain section of the augmentation at a source lift. -/
  augSec : ∀ (n : ℕ) (c : C.Obj),
    GComplex.Hom ((F.relativeRemainder L n).obj (F.obj c))
      ((F.induceLeft (F.restrictLeft (F.relativeRemainder L n))).obj (F.obj c))
  /-- Object surjectivity of `F`. -/
  surj : Function.Surjective F.obj
  /-- Strictness of `F`. -/
  strict : F.IsStrict
  /-- Initial relative bound on `F.restrictLeft L`. -/
  init_bound : (F.restrictLeft L).HasRelativeBound d
  /-- Every left slice of `F.relativeCofiber` has relative bound `1`. -/
  cofiber_left_bound : ∀ a : C.Obj, (F.relativeCofiber.left a).HasRelativeBound 1
  /-- Every right slice of `F.relativeCofiber` has relative bound `1`. -/
  cofiber_right_bound : ∀ a : C.Obj, (F.relativeCofiber.right a).HasRelativeBound 1
  /-- Each relative left term has relative bound `d + n`. -/
  leftTerm_bound : ∀ n : ℕ, (F.relativeLeftTerm L n).HasRelativeBound (d + n)
  /-- Each induced relative layer has relative bound `d + n`. -/
  layer_bound : ∀ n : ℕ, (F.relativeLayer L n).HasRelativeBound (d + n)
  /-- Each restricted remainder preserves the relative bound `d`. -/
  restricted_remainder_bound :
    ∀ n : ℕ, (F.restrictLeft (F.relativeRemainder L n)).HasRelativeBound d
  /-- Each target remainder retains the relative bound `d`. -/
  target_remainder_bound : ∀ n : ℕ, (F.relativeRemainder L n).HasRelativeBound d
  /-- Split section at every stage and every source lift. -/
  aug_section : ∀ (n : ℕ) (c : C.Obj) (x : ((F.relativeRemainder L n).obj (F.obj c)).V),
    ((augMap n).app (F.obj c)).f ((augSec n c).f x) = x
  /-- Objectwise cohomology surjectivity of the augmentation at every stage. -/
  aug_surjective : ∀ (n : ℕ) (e : D.Obj),
    Function.Surjective ((augMap n).app e).mapH
  /-- Objectwise quasi-isomorphism of the restricted remainder projection at every stage. -/
  remainderProjection_qiso : ∀ (n : ℕ) (a : C.Obj),
    ((F.relativeRemainderProjection (F.relativeRemainder L n)).app a).QuasiIso
  /-- Null-homotopy of every remainder step at every target object. -/
  step_contract : ∀ (n : ℕ) (e : D.Obj),
    ∃ h : ((F.relativeRemainder L n).obj e).V →ₗ[k]
        ((F.relativeRemainder L (n + 1)).obj e).V,
      ∀ x, ((F.relativeRemainder L (n + 1)).obj e).d (h x) +
        h (((F.relativeRemainder L n).obj e).d x) =
          ((F.relativeRemainderStep L n).app e).f x
  /-- Relative edge injectivity in diagonal degree `d + m` at every remainder stage. -/
  edge_injective : ∀ (n : ℕ) (M : D.RightModule) (m : ℤ), M.CohGE m →
    ∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft (F.relativeRemainder L n)))
        (barTensor M (F.relativeRemainder L n)),
      (∀ (c : C.Obj) (u : (M.obj (F.obj c)).V) (x : ((F.relativeRemainder L n).obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft (F.relativeRemainder L n)) c).f
          (u ⊗ₜ[k] x)) = (barPair M (F.relativeRemainder L n) (F.obj c)).f (u ⊗ₜ[k] x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft (F.relativeRemainder L n))).Hδ (d + m),
        Φ.mapH η = 0 → η = 0

/-- Canonical constructor for `RelativeBarAugmentationTowerPackage`. -/
def mkRelativeBarAugmentationTowerPackage (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) :
    RelativeBarAugmentationTowerPackage F L d where
  cofiber := F.relativeCofiber
  cofiber_eq := rfl
  augMap n := F.relativeAug (F.relativeRemainder L n)
  augSec n c := F.relativeAugSection (F.relativeRemainder L n) c
  surj := hsurj
  strict := hF
  init_bound := hL
  cofiber_left_bound := relativeCofiber_left_hasRelativeBound F hF
  cofiber_right_bound := relativeCofiber_right_hasRelativeBound F hF
  leftTerm_bound := relativeLeftTerm_hasRelativeBound F hF L hL
  layer_bound := relativeLayer_hasRelativeBound F hF L hL
  restricted_remainder_bound := relativeRemainder_restricted_hasRelativeBound F hF L hL
  target_remainder_bound := relativeRemainder_hasRelativeBound_target F hsurj hF L hL
  aug_section n c x := F.relativeAug_section (F.relativeRemainder L n) c x
  aug_surjective n e := F.relativeAug_mapH_surjective (F.relativeRemainder L n) hsurj e
  remainderProjection_qiso n a :=
    F.relativeRemainderProjection_quasiIso (F.relativeRemainder L n) a
  step_contract n e := relativeRemainderStep_contract_all F hsurj L n e
  edge_injective n M _ hM :=
    barTensor_restrict_injective_of_strict_at_bound F hsurj hF M hM (F.relativeRemainder L n)
      (relativeRemainder_restricted_hasRelativeBound F hF L hL n)

namespace RelativeBarAugmentationTowerPackage

variable {F : DGFunctor C D} {L : D.LeftModule} {d : ℤ}

/-- At `d = 0` and connective `M`, the stage-zero edge specializes to
`barTensor_restrict_injective_of_strict`. -/
theorem stageZero_edge_of_connective (P₀ : RelativeBarAugmentationTowerPackage F L 0)
    (M : D.RightModule) (hM : M.CohGE 0) :
    ∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L),
      (∀ (c : C.Obj) (u : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (u ⊗ₜ[k] x)) =
          (barPair M L (F.obj c)).f (u ⊗ₜ[k] x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft L)).Hδ 0, Φ.mapH η = 0 → η = 0 :=
  barTensor_restrict_injective_of_strict F P₀.surj P₀.strict M hM L P₀.init_bound

/-- Testing any remainder against a quantum-regraded right module shifts its lower bound by `j`. -/
theorem testedRemainder_qshift_cohGE (P : RelativeBarAugmentationTowerPackage F L d)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (j : ℤ) (n : ℕ) :
    (barTensor (M.qshift j) (F.relativeRemainder L n)).CohGE (d + m + j) :=
  (barTensor_qshift_cohGE_iff M (F.relativeRemainder L n) j (d + m + j)).2
    (by simpa only [add_sub_cancel_right] using
      (P.target_remainder_bound n).add_test_bound M hM)

/-- Every shifted relative layer tested against `M` with `M.CohGE m` satisfies `CohGE (d + m)`. -/
theorem shiftedLayer_cohGE (P : RelativeBarAugmentationTowerPackage F L d)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (n : ℕ) :
    (F.shiftedRelativeLayer M L n).CohGE (d + m) :=
  shiftedRelativeLayer_cohGE_of_cohGE F P.strict M hM L P.init_bound n

/-- Every tested augmentation map is injective on `Hδ (d + m)`. -/
theorem aug_injective (P : RelativeBarAugmentationTowerPackage F L d)
    (M : D.RightModule) {m : ℤ} (hM : M.CohGE m) (n : ℕ)
    {η : (F.relativeTestedInduction M L n).H}
    (hη : η ∈ (F.relativeTestedInduction M L n).Hδ (d + m))
    (hz : (barMap M (F.relativeAug (F.relativeRemainder L n))).mapH η = 0) : η = 0 :=
  barMap_relativeAug_injective_at_bound F P.surj P.strict M hM L P.init_bound n hη hz

/-- Every tested remainder transition map is injective below diagonal degree `d + m`. -/
theorem remainderTrans_injective_below (P : RelativeBarAugmentationTowerPackage F L d)
    (M : D.RightModule) {m e : ℤ} (hM : M.CohGE m)
    (he : e < d + m) (i r : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H}
    (hξ : ξ ∈ (barTensor M (F.relativeRemainder L i)).Hδ e)
    (hz : (F.relativeRemainderTrans M L i r).mapH ξ = 0) : ξ = 0 :=
  relativeRemainderTrans_injective_below F P.strict M hM L P.init_bound he i r hξ hz

end RelativeBarAugmentationTowerPackage

end FieldLayer

end AugmentationTower

/-! ## Section 3: `RelativeSkeletaConvergencePackage` -/

section SkeletaConvergence

variable {k : Type} [Field k] {C D : DGCat k}

/-- Exact bigraded identification of the `n`-th restricted remainder with the `n`-th relative left
term shifted by `+n` in homological degree. -/
def relativeRemainderHdegEquiv (F : DGFunctor C D) (L : D.LeftModule) :
    ∀ (n : ℕ) (M : C.RightModule) (h q : ℤ),
      (barTensor M (F.restrictLeft (F.relativeRemainder L n))).Hdeg h q ≃ₗ[k]
        (barTensor M (F.relativeLeftTerm L n)).Hdeg (h + n) q
  | 0, M, h, q =>
    LinearEquiv.ofEq _ _ (by simp [DGFunctor.relativeRemainder, DGFunctor.relativeLeftTerm]; rfl)
  | n + 1, M, h, q =>
    let Y := F.relativeRemainder L n
    let X := F.restrictLeft Y
    let P := F.relativeCofiber
    let K := LeftModule.cone (F.relativeUnit X)
    let p := F.relativeRemainderProjection Y
    let a := F.relativeDiagonalMap.tensorLeftCofiber X
    let σ := barTensorSuspend M K
    (hdegEquivOfQuasiIso (barMap M p)
      (barMap_quasiIso M p (F.relativeRemainderProjection_quasiIso Y)) h q).trans
      ((hdegEquivOfQuasiIso σ
        (σ.quasiIso_of_bijective (barTensorSuspend_bijective M K)) h q).symm.trans
        ((shiftHdegEquiv (barTensor M K) h q).symm.trans
          ((hdegEquivOfQuasiIso (barMap M a)
            (barMap_quasiIso M a (F.relativeDiagonalMap.tensorLeftCofiber_quasiIso X))
              (h + 1) q).symm.trans
            ((hdegEquivOfQuasiIso (barModuleAssoc M P X) (barModuleAssoc_quasiIso M P X)
              (h + 1) q).trans
              ((relativeRemainderHdegEquiv F L n (P.tensorRight M) (h + 1) q).trans
                ((LinearEquiv.ofEq _ _ (by push_cast; ring_nf)).trans
                  (hdegEquivOfQuasiIso (barModuleAssoc M P (F.relativeLeftTerm L n))
                    (barModuleAssoc_quasiIso M P (F.relativeLeftTerm L n))
                      (h + (n + 1 : ℕ)) q).symm))))))

/-- Exact bigraded identification of the `n`-th tested induced term with the `n`-th relative left
term shifted by `+n` in homological degree. -/
def testedRelativeTermHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (h q : ℤ) :
    (F.relativeTestedInduction M L n).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L n)).Hdeg (h + n) q :=
  (hdegEquivOfQuasiIso (F.derivedChangeOfRings M (F.restrictLeft (F.relativeRemainder L n)))
    (F.derivedChangeOfRings_quasiIso M (F.restrictLeft (F.relativeRemainder L n))) h q).trans
    (relativeRemainderHdegEquiv F L n (F.restrictRight M) h q)

/-- Exact bigraded identification of `F.relativeTestedInduction M L n` with
`F.shiftedRelativeLayer M L n` in every bidegree `(h, q)`. -/
def testedRelativeTermShiftedHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (h q : ℤ) :
    (F.relativeTestedInduction M L n).Hdeg h q ≃ₗ[k]
      (F.shiftedRelativeLayer M L n).Hdeg h q :=
  (testedRelativeTermHdegEquiv F M L n h q).trans
    ((hdegEquivOfQuasiIso (F.derivedChangeOfRings M (F.relativeLeftTerm L n))
      (F.derivedChangeOfRings_quasiIso M (F.relativeLeftTerm L n)) (h + n) q).symm.trans
      (iterateShiftHdegEquiv (barTensor M (F.relativeLayer L n)) n h q))

/-- The zeroth relative skeleton computes the restricted bar tensor in every bidegree `(h, q)`. -/
def relativeSkeletonZeroHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (h q : ℤ) :
    (F.relativeSkeleton M L 0).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.restrictLeft L)).Hdeg h q :=
  (hdegEquivOfQuasiIsomorphic (F.relativeSkeleton_zero M L) h q).symm.trans
    ((testedRelativeTermHdegEquiv F M L 0 h q).trans
      (LinearEquiv.ofEq _ _ (by simp [DGFunctor.relativeLeftTerm]; rfl)))

/-- The transition cone between the `n`-th and `(n + 1)`-th relative skeleta is identified in
every bidegree `(h, q)` with the `(n + 1)`-th relative left term in bidegree `(h + (n + 1), q)`. -/
def relativeSkeletonLayerHdegEquiv (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (h q : ℤ) :
    (GComplex.cone (F.relativeSkeletonNext M L n)).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg (h + (n + 1 : ℕ)) q :=
  (hdegEquivOfQuasiIsomorphic (F.relativeSkeleton_layer M L n) h q).symm.trans
    (testedRelativeTermHdegEquiv F M L (n + 1) h q)

/-- Vanishing of the transition cone in bidegree `(h, q)` is equivalent to vanishing of the
`(n + 1)`-th relative left term in bidegree `(h + (n + 1), q)`. -/
theorem relativeSkeletonLayer_hdeg_eq_bot_iff (F : DGFunctor C D) (M : D.RightModule)
    (L : D.LeftModule) (n : ℕ) (h q : ℤ) :
    (GComplex.cone (F.relativeSkeletonNext M L n)).Hdeg h q = ⊥ ↔
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg (h + (n + 1 : ℕ)) q =
        ⊥ :=
  let e := relativeSkeletonLayerHdegEquiv F M L n h q
  ⟨eq_bot_of_linearEquiv_bot e, eq_bot_of_linearEquiv_bot e.symm⟩

/-- Compatibility of the tested cone model `leftBarCone` with `relativeRemainderStep` on
the target summand. -/
theorem relativeStep_coneIncl_eq (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (n : ℕ) (x : (F.relativeTestedRemainder M L n).V) :
    (leftBarCone M (F.relativeAug (F.relativeRemainder L n))).f (0, x) =
      (barMap M (F.relativeRemainderStep L n)).f x := by
  change barConeJ M _ 0 + barConeI M _ x = _
  rw [map_zero, zero_add]
  rfl

/-- Explicit bar-length bound for remainder vanishing: any class in `barLengthH` of length at
most `n` dies after `n + 1` steps of `relativeRemainderTrans`. -/
theorem relativeRemainderTrans_zero_of_barLengthH (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    (i n : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H}
    (hξ : ξ ∈ barLengthH M (F.relativeRemainder L i) n) :
    (F.relativeRemainderTrans M L i (n + 1)).mapH ξ = 0 := by
  have hstep : ∀ (r m : ℕ), ξ ∈ barLengthH M (F.relativeRemainder L i) (r + m) →
      (F.relativeRemainderTrans M L i r).mapH ξ ∈
        barLengthH M (F.relativeRemainder L (i + r)) m := by
    intro r
    induction r with
    | zero =>
      intro m hm
      change (GComplex.Hom.id _).mapH ξ ∈ barLengthH M (F.relativeRemainder L i) m
      simpa only [GComplex.Hom.mapH_id, Nat.zero_add] using hm
    | succ r ih =>
      intro m hm
      have h' := ih (m + 1) (by simpa only [Nat.succ_add, Nat.add_succ] using hm)
      change ((barMap M (F.relativeRemainderStep L (i + r))).comp
        (F.relativeRemainderTrans M L i r)).mapH ξ ∈
          barLengthH M (F.relativeRemainder L (i + r + 1)) m
      rw [GComplex.Hom.mapH_comp]
      simpa only [barLengthBelowH_succ] using
        F.relativeRemainderStep_lowers hsurj M L (i + r) (m + 1) h'
  have h0 := hstep n 0 (Nat.add_zero n ▸ hξ)
  have hz := F.relativeRemainderStep_lowers hsurj M L (i + n) 0 h0
  simpa only [DGFunctor.relativeRemainderTrans, GComplex.Hom.mapH_comp, barLengthBelowH_zero,
    Submodule.mem_bot] using hz

/-- If the tested relative left terms vanish in bidegrees `(h - 1 + (n + 1), q)` and
`(h + (n + 1), q)` for all `n ≥ N`, then the `n`-th relative skeleton is linearly isomorphic to
the target derived tensor `barTensor M L` in bidegree `(h, q)` for every `n ≥ N`. -/
def relativeSkeletonInclHdegEquivOfLayerVanishing (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    {N : ℕ} {h q : ℤ}
    (hvan : ∀ n ≥ N,
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg
          (h - 1 + (n + 1 : ℕ)) q = ⊥ ∧
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg
          (h + (n + 1 : ℕ)) q = ⊥)
    {n : ℕ} (hn : N ≤ n) :
    (F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q :=
  filtrationHdegEquivOfVanishing (F.relativeSkeletonFiltration M L hsurj)
    (fun m hm => ⟨(relativeSkeletonLayer_hdeg_eq_bot_iff F M L m (h - 1) q).2 (hvan m hm).1,
      (relativeSkeletonLayer_hdeg_eq_bot_iff F M L m h q).2 (hvan m hm).2⟩) hn

/-- Adjacent skeleton transition isomorphism in bidegree `(h, q)` above the vanishing threshold. -/
def relativeSkeletonNextHdegEquivOfLayerVanishing (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {n : ℕ} {h q : ℤ}
    (h₁ : (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg
      (h - 1 + (n + 1 : ℕ)) q = ⊥)
    (h₂ : (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg
      (h + (n + 1 : ℕ)) q = ⊥) :
    (F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (F.relativeSkeleton M L (n + 1)).Hdeg h q :=
  hdegEquivOfConeVanishing (F.relativeSkeletonNext M L n)
    ((relativeSkeletonLayer_hdeg_eq_bot_iff F M L n (h - 1) q).2 h₁)
    ((relativeSkeletonLayer_hdeg_eq_bot_iff F M L n h q).2 h₂)

/-- Finite-stage stabilization of tested relative skeleta under a uniform homological upper bound
`c` on the relative left terms in quantum degree `q`: for every `n` with `c + 1 - h < n + 1`,
`F.relativeSkeletonIncl M L n` induces an isomorphism
`(F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q`. -/
def relativeSkeletonStabilizesOfHomologicalBound (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    {c h q : ℤ}
    (hc : ∀ (r : ℕ) (h' : ℤ), c < h' →
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L r)).Hdeg h' q = ⊥)
    {n : ℕ} (hn : c + 1 - h < (n : ℤ) + 1) :
    (F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q :=
  relativeSkeletonInclHdegEquivOfLayerVanishing F hsurj M L (N := n)
    (fun m hm => ⟨hc (m + 1) (h - 1 + (m + 1 : ℕ)) (by push_cast; omega),
      hc (m + 1) (h + (m + 1 : ℕ)) (by push_cast; omega)⟩) le_rfl

/-- Evaluating `relativeSkeletonStabilizesOfHomologicalBound` recovers
`(F.relativeSkeletonIncl M L n).mapH`. -/
theorem relativeSkeletonStabilizesOfHomologicalBound_apply (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule)
    {c h q : ℤ}
    (hc : ∀ (r : ℕ) (h' : ℤ), c < h' →
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L r)).Hdeg h' q = ⊥)
    {n : ℕ} (hn : c + 1 - h < (n : ℤ) + 1)
    (ξ : (F.relativeSkeleton M L n).Hdeg h q) :
    ((relativeSkeletonStabilizesOfHomologicalBound F hsurj M L hc hn ξ :
      (barTensor M L).Hdeg h q) : (barTensor M L).H) =
      (F.relativeSkeletonIncl M L n).mapH ξ :=
  rfl

/-- Canonical inclusion of the desuspended target `B.unshift` into `GComplex.fiber f`. -/
def fiberIncl {A B : GComplex k} (f : GComplex.Hom A B) :
    GComplex.Hom B.unshift (GComplex.fiber f) where
  f := LinearMap.inr k A.V B.V
  comm := LinearMap.ext fun (b : B.V) => by
    change ((0 : A.V), -B.d b) = (GComplex.fiber f).d (0, b)
    rw [GComplex.fiber_d_apply, map_zero, map_zero, zero_add]
  deg_le _ _ _ hb := (GComplex.mem_cone_deg f).mpr ⟨zero_mem _, hb⟩

/-- Direct bidegree isomorphism `(F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q`
whenever the `(n + 1)`-th tested remainder vanishes in bidegrees `(h - 1, q)` and `(h, q)`. -/
def relativeSkeletonInclHdegEquivOfRemainderVanishing (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {n : ℕ} {h q : ℤ}
    (h₁ : (F.relativeTestedRemainder M L (n + 1)).Hdeg (h - 1) q = ⊥)
    (h₂ : (F.relativeTestedRemainder M L (n + 1)).Hdeg h q = ⊥) :
    (F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q := by
  let f := F.relativeToTestedRemainder M L (n + 1)
  let B := F.relativeTestedRemainder M L (n + 1)
  refine LinearEquiv.ofBijective
    ((F.relativeSkeletonIncl M L n).mapH.restrict fun _ hξ =>
      (F.relativeSkeletonIncl M L n).mapH_mem_Hdeg hξ)
    ⟨?_, ?_⟩
  · rintro ⟨ξ, hξ⟩ ⟨ξ', hξ'⟩ he
    apply Subtype.ext
    refine sub_eq_zero.mp ?_
    have he' : (F.relativeSkeletonIncl M L n).mapH ξ = (F.relativeSkeletonIncl M L n).mapH ξ' :=
      congrArg Subtype.val he
    have h0 : (F.relativeSkeletonIncl M L n).mapH (ξ - ξ') = 0 := by
      rw [map_sub, he', sub_self]
    obtain ⟨b, hb, hcls⟩ := GComplex.exists_fiber_cls_of_proj_zero f (ξ - ξ') h0
    have hinc : (fiberIncl f).mapH (B.unshift.cls b (neg_eq_zero.mpr hb)) = ξ - ξ' :=
      hcls.symm
    have hunshift_bot : B.unshift.Hdeg h q = ⊥ := by
      rw [eq_bot_iff]
      intro η hη
      obtain ⟨x, hx, hdeg, rfl⟩ := B.unshift.exists_cls_of_mem_Hdeg hη
      let x' : B.V := x
      have hx' : B.d x' = 0 := neg_eq_zero.mp hx
      have hmem : B.cls x' hx' ∈ B.Hdeg (h - 1) q := B.cls_mem_Hdeg hx' hdeg
      rw [h₁, Submodule.mem_bot, GComplex.cls_eq_zero_iff_exists] at hmem
      obtain ⟨y, hy⟩ := hmem
      exact (Submodule.mem_bot k).mpr
        ((GComplex.cls_eq_zero_iff_exists B.unshift x hx).mpr
          ⟨-y, by change -B.d (-y) = x'; rw [map_neg, neg_neg, hy]⟩)
    have hproj_zero : B.unshift.HProj (h, q) (B.unshift.cls b (neg_eq_zero.mpr hb)) = 0 := by
      have hm := B.unshift.HProj_mem (h, q) (B.unshift.cls b (neg_eq_zero.mpr hb))
      rwa [hunshift_bot, Submodule.mem_bot] at hm
    have hfinal : (F.relativeSkeleton M L n).HProj (h, q) (ξ - ξ') = 0 := by
      rw [← hinc]
      change (GComplex.fiber f).HProj (h, q)
        ((fiberIncl f).mapH (B.unshift.cls b (neg_eq_zero.mpr hb))) = 0
      rw [← (fiberIncl f).mapH_HProj, hproj_zero, map_zero]
    exact (hproj_of_mem_hdeg (F.relativeSkeleton M L n) (sub_mem hξ hξ')).symm.trans hfinal
  · rintro ⟨η, hη⟩
    have hf0 : f.mapH η = 0 := by
      have hm := f.mapH_mem_Hdeg hη
      rwa [h₂, Submodule.mem_bot] at hm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : (F.relativeSkeleton M L n).H,
        (F.relativeSkeletonIncl M L n).mapH ξ = η :=
      GComplex.exists_fiberProj_eq f η hf0
    refine ⟨⟨(F.relativeSkeleton M L n).HProj (h, q) ξ,
      (F.relativeSkeleton M L n).HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
    change (F.relativeSkeletonIncl M L n).mapH ((F.relativeSkeleton M L n).HProj (h, q) ξ) = η
    rw [(F.relativeSkeletonIncl M L n).mapH_HProj, hξ, hproj_of_mem_hdeg _ hη]

/-- Skeleta convergence package combining `RelativeSkeleta`, `RelativeSkeletonLayers`,
`RelativeBarConvergence`, and `RelativeBarShift`. -/
structure RelativeSkeletaConvergencePackage
    (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule) where
  /-- Object surjectivity of `F`. -/
  surj : Function.Surjective F.obj
  /-- The exhaustive, separated skeletal filtration of `barTensor M L`. -/
  filtration : GComplex.Filtration (barTensor M L)
  /-- Stage `n` of the filtration is `F.relativeSkeleton M L n`. -/
  stage_eq : ∀ n, filtration.stage n = F.relativeSkeleton M L n
  /-- Zeroth skeleton identification with `F.relativeTestedInduction M L 0`. -/
  zero_qiso : GComplex.QuasiIsomorphic (F.relativeTestedInduction M L 0) (F.relativeSkeleton M L 0)
  /-- Transition cone identification with `F.relativeTestedInduction M L (n + 1)`. -/
  layer_qiso : ∀ n,
    GComplex.QuasiIsomorphic (F.relativeTestedInduction M L (n + 1))
      (GComplex.cone (F.relativeSkeletonNext M L n))
  /-- Exact bigraded identification of the zeroth skeleton. -/
  zeroHdegEquiv : ∀ h q : ℤ,
    (F.relativeSkeleton M L 0).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.restrictLeft L)).Hdeg h q
  /-- Exact bigraded identification of the `n`-th transition cone. -/
  layerHdegEquiv : ∀ (n : ℕ) (h q : ℤ),
    (GComplex.cone (F.relativeSkeletonNext M L n)).Hdeg h q ≃ₗ[k]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L (n + 1))).Hdeg (h + (n + 1 : ℕ)) q
  /-- Exact bigraded identification of tested inductions with shifted relative layers. -/
  shiftedHdegEquiv : ∀ (n : ℕ) (h q : ℤ),
    (F.relativeTestedInduction M L n).Hdeg h q ≃ₗ[k]
      (F.shiftedRelativeLayer M L n).Hdeg h q
  /-- Every remainder step lowers the bar-length filtration on cohomology. -/
  step_lowers : ∀ (i n : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H},
    ξ ∈ barLengthH M (F.relativeRemainder L i) n →
      (barMap M (F.relativeRemainderStep L i)).mapH ξ ∈
        barLengthBelowH M (F.relativeRemainder L (i + 1)) n
  /-- Every tested remainder class eventually vanishes in `relativeRemainderTrans`. -/
  eventually_zero : ∀ (i : ℕ) (ξ : (barTensor M (F.relativeRemainder L i)).H),
    ∃ r : ℕ, (F.relativeRemainderTrans M L i r).mapH ξ = 0
  /-- Explicit bound: a class of bar length `≤ n` dies in `n + 1` remainder steps. -/
  zero_of_barLength : ∀ (i n : ℕ) {ξ : (barTensor M (F.relativeRemainder L i)).H},
    ξ ∈ barLengthH M (F.relativeRemainder L i) n →
      (F.relativeRemainderTrans M L i (n + 1)).mapH ξ = 0
  /-- Quantum shift characterization for the target derived tensor. -/
  qshift_cohGE_iff : ∀ j n : ℤ,
    (barTensor (M.qshift j) L).CohGE n ↔ (barTensor M L).CohGE (n - j)

/-- Canonical constructor for `RelativeSkeletaConvergencePackage`. -/
def mkRelativeSkeletaConvergencePackage (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (M : D.RightModule) (L : D.LeftModule) :
    RelativeSkeletaConvergencePackage F M L where
  surj := hsurj
  filtration := F.relativeSkeletonFiltration M L hsurj
  stage_eq _ := rfl
  zero_qiso := F.relativeSkeleton_zero M L
  layer_qiso := F.relativeSkeleton_layer M L
  zeroHdegEquiv := relativeSkeletonZeroHdegEquiv F M L
  layerHdegEquiv := relativeSkeletonLayerHdegEquiv F M L
  shiftedHdegEquiv := testedRelativeTermShiftedHdegEquiv F M L
  step_lowers i n {_} hξ := F.relativeRemainderStep_lowers hsurj M L i n hξ
  eventually_zero i ξ := F.relativeRemainderTrans_eventually_zero hsurj M L i ξ
  zero_of_barLength i n {_} hξ := relativeRemainderTrans_zero_of_barLengthH F hsurj M L i n hξ
  qshift_cohGE_iff := barTensor_qshift_cohGE_iff M L

namespace RelativeSkeletaConvergencePackage

variable {F : DGFunctor C D} {M : D.RightModule} {L : D.LeftModule}

/-- Under a uniform homological upper bound `c` in quantum degree `q`, the `n`-th relative
skeleton computes `(barTensor M L).Hdeg h q` for every `n` with `c + 1 - h < n + 1`. -/
def stabilizeOfHomologicalBound (S : RelativeSkeletaConvergencePackage F M L) {c h q : ℤ}
    (hc : ∀ (r : ℕ) (h' : ℤ), c < h' →
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L r)).Hdeg h' q = ⊥)
    {n : ℕ} (hn : c + 1 - h < (n : ℤ) + 1) :
    (F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q :=
  relativeSkeletonStabilizesOfHomologicalBound F S.surj M L hc hn

/-- Under strictness and diagonal lower bounds `M.CohGE m` and
`(F.restrictLeft L).HasRelativeBound d`,
every relative skeleton, every transition cone, and `barTensor M L` all satisfy `CohGE (d + m)`,
and the stage-zero skeleton injects into `barTensor M L` on `Hδ (d + m)`. -/
theorem strict_bounds_and_stageZero_injective (S : RelativeSkeletaConvergencePackage F M L)
    (hF : F.IsStrict) {m d : ℤ} (hM : M.CohGE m) (hL : (F.restrictLeft L).HasRelativeBound d) :
    (∀ n, (F.relativeSkeleton M L n).CohGE (d + m)) ∧
    (∀ n, (GComplex.cone (F.relativeSkeletonNext M L n)).CohGE (d + m)) ∧
    (barTensor M L).CohGE (d + m) ∧
    (∀ η ∈ (F.relativeSkeleton M L 0).Hδ (d + m),
      (F.relativeSkeletonIncl M L 0).mapH η = 0 → η = 0) := by
  have h0 : (F.relativeSkeleton M L 0).CohGE (d + m) :=
    GComplex.CohGE.of_quasiIsomorphic S.zero_qiso
      (relativeTestedInduction_cohGE F hF M hM L hL 0)
  have hl : ∀ n, (GComplex.cone (F.relativeSkeletonNext M L n)).CohGE (d + m) := fun n =>
    GComplex.CohGE.of_quasiIsomorphic (S.layer_qiso n)
      (relativeTestedInduction_cohGE F hF M hM L hL (n + 1))
  let Φ := F.relativeSkeletonFiltration M L S.surj
  refine ⟨fun n => Φ.stage_cohGE h0 hl n, hl, Φ.cohGE h0 hl,
    fun η hη hz => Φ.incl_zero_injective hl η hη hz⟩

/-- Below diagonal degree `d + m`, every skeleton and the target bar vanish in bidegree `(h, q)`
so the inclusion induces the zero equivalence already at stage `0`. -/
theorem hdeg_vanish_below_bound (S : RelativeSkeletaConvergencePackage F M L) (hF : F.IsStrict)
    {m d h q : ℤ} (hM : M.CohGE m) (hL : (F.restrictLeft L).HasRelativeBound d)
    (hlt : h + q < d + m) (n : ℕ) :
    (F.relativeSkeleton M L n).Hdeg h q = ⊥ ∧ (barTensor M L).Hdeg h q = ⊥ := by
  have hb := S.strict_bounds_and_stageZero_injective hF hM hL
  exact ⟨hdeg_eq_bot_of_cohGE _ (hb.1 n) hlt, hdeg_eq_bot_of_cohGE _ hb.2.2.1 hlt⟩

end RelativeSkeletaConvergencePackage

end SkeletaConvergence

/-! ## Section 4: `BarLengthSpectralPagePackage` -/

section BarLengthSpectralPage

section CommRingPage

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The length-zero bar layer includes as a bijective bigraded chain map into the zeroth
subcomplex `barSubcomplex M L 0`. -/
def barLayerZeroToSubcomplexZero :
    GComplex.Hom (barLayer M L 0) (barSubcomplex M L 0).complex where
  f := (barLayerIncl M L 0).codRestrict (barLength M L 0)
    (fun x => barLayerIncl_mem_length M L le_rfl x)
  comm := LinearMap.ext fun x => Subtype.ext (barTensor_d_layerIncl_zero M L x).symm
  deg_le _ _ _ hx := by
    change barLayerIncl M L 0 _ ∈ (barTensor M L).deg _ _
    rw [barLayerIncl_eq]
    exact (barLayerToSum M L 0).deg_le _ _ hx

/-- The map `barLayerZeroToSubcomplexZero` is bijective on chains. -/
theorem barLayerZeroToSubcomplexZero_bijective :
    Function.Bijective (barLayerZeroToSubcomplexZero M L).f := by
  constructor
  · intro x y hxy
    have h1 : barLayerIncl M L 0 x = barLayerIncl M L 0 y := congrArg Subtype.val hxy
    have h2 := congrArg (barLayerProj M L 0) h1
    simpa only [barLayerProj_incl] using h2
  · rintro ⟨x, hx⟩
    refine ⟨barLayerProj M L 0 x, Subtype.ext ?_⟩
    have her := barErase_mem M L 0 hx
    rw [barLengthBelow_zero, Submodule.mem_bot] at her
    exact (sub_eq_zero.mp her).symm

/-- `barLayerZeroToSubcomplexZero` is a quasi-isomorphism over any commutative ring. -/
theorem barLayerZeroToSubcomplexZero_quasiIso :
    (barLayerZeroToSubcomplexZero M L).QuasiIso :=
  (barLayerZeroToSubcomplexZero M L).quasiIso_of_bijective
    (barLayerZeroToSubcomplexZero_bijective M L)

/-- The image of the `n`-th subcomplex inclusion on cohomology equals `barLengthH M L n`. -/
theorem barSubcomplex_incl_range_eq_barLengthH (n : ℕ) :
    LinearMap.range (barSubcomplex M L n).incl.mapH = barLengthH M L n := by
  ext ξ
  constructor
  · rintro ⟨η, rfl⟩
    obtain ⟨⟨x, hx⟩, hz, rfl⟩ := GComplex.exists_cls η
    exact ⟨⟨x, congrArg Subtype.val hz⟩, hx, rfl⟩
  · rintro ⟨⟨x, hz⟩, hx, rfl⟩
    exact ⟨(barSubcomplex M L n).complex.cls ⟨x, hx⟩ (Subtype.ext hz), rfl⟩

/-- First-page boundaries lie inside first-page cycles for every bar length. -/
theorem barPageOneBoundaries_le_cycles (n : ℕ) :
    LinearMap.range (barPageOneD M L n) ≤ barPageOneCycles M L n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨η, rfl⟩
    exact barPageOneD_sq M L n η

/-- The leading `E₂` class of a total bar cycle of length at most `n`. -/
def barPageTwoTop (n : ℕ) (x : (barTensor M L).V) (hx : x ∈ barLength M L n)
    (hz : (barTensor M L).d x = 0) : barPageTwo M L n :=
  barPageTwoClass M L n (barPageOneTop M L n x hx hz)

/-- The canonical edge map from `E₂^0` into total bar cohomology `(barTensor M L).H`. -/
def barPageTwoZeroToH : barPageTwo M L 0 →ₗ[k] (barTensor M L).H :=
  Submodule.liftQ _
    (((barSubcomplex M L 0).incl.comp (barLayerZeroToSubcomplexZero M L)).mapH.comp
      (barPageOneCycles M L 0).subtype)
    (by
      rintro ⟨ξ, _⟩ ⟨η, hη⟩
      obtain ⟨v, hv, rfl⟩ := GComplex.exists_cls η
      change ((barSubcomplex M L 0).incl.comp (barLayerZeroToSubcomplexZero M L)).mapH ξ = 0
      have hξ : ξ = barPageOneD M L 0 ((barLayer M L 1).cls v hv) := hη.symm
      rw [hξ, barPageOneD_cls, GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
      refine ⟨barLayerIncl M L 1 v, ?_⟩
      exact bar_d_incl_of_layer_cycle M L 0 v hv)

/-- Evaluating `barPageTwoZeroToH` on a length-zero internal cycle class gives the class of its
inclusion into `barTensor M L`. -/
theorem barPageTwoZeroToH_apply_cls (x : (barLayer M L 0).V) (hx : (barLayer M L 0).d x = 0) :
    barPageTwoZeroToH M L
        (barPageTwoClass M L 0 ⟨(barLayer M L 0).cls x hx, Submodule.mem_top⟩) =
      (barTensor M L).cls (barLayerIncl M L 0 x)
        (by rw [barTensor_d_layerIncl_zero, hx, map_zero]) :=
  rfl

/-- The range of the edge map `barPageTwoZeroToH` is precisely `barLengthH M L 0`. -/
theorem barPageTwoZeroToH_range :
    LinearMap.range (barPageTwoZeroToH M L) = barLengthH M L 0 := by
  ext ξ
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨⟨η, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls η
    have hzd : (barTensor M L).d (barLayerIncl M L 0 x) = 0 := by
      rw [barTensor_d_layerIncl_zero, hx, map_zero]
    exact ⟨⟨barLayerIncl M L 0 x, hzd⟩, barLayerIncl_mem_length M L le_rfl x, rfl⟩
  · rintro ⟨⟨x, hz⟩, hx, rfl⟩
    have her := barErase_mem M L 0 hx
    rw [barLengthBelow_zero, Submodule.mem_bot] at her
    have heq : barLayerIncl M L 0 (barLayerProj M L 0 x) = x := (sub_eq_zero.mp her).symm
    have hclosed : (barLayer M L 0).d (barLayerProj M L 0 x) = 0 :=
      barLayerProj_closed M L 0 hx hz
    refine ⟨barPageTwoClass M L 0 ⟨(barLayer M L 0).cls _ hclosed, Submodule.mem_top⟩, ?_⟩
    exact (barPageTwoZeroToH_apply_cls M L _ hclosed).trans (GComplex.cls_congr _ _ _ heq)

/-- If `barPageTwo M L k` is subsingleton for every `k ≤ n`, then `barLengthH M L n = ⊥`. -/
theorem barLengthH_eq_bot_of_pageTwo_subsingleton :
    ∀ n : ℕ, (∀ k ≤ n, Subsingleton (barPageTwo M L k)) → barLengthH M L n = ⊥
  | 0, h => by
    have : Subsingleton (barPageTwo M L 0) := h 0 le_rfl
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, hz⟩, hx, rfl⟩
    have h0 : barPageTwoTop M L 0 x hx hz = 0 := Subsingleton.elim _ _
    have hbelow := barLengthH_lower_of_pageTwo_zero M L 0 hx hz h0
    rwa [barLengthBelowH_zero] at hbelow
  | n + 1, h => by
    have : Subsingleton (barPageTwo M L (n + 1)) := h (n + 1) le_rfl
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, hz⟩, hx, rfl⟩
    have h0 : barPageTwoTop M L (n + 1) x hx hz = 0 := Subsingleton.elim _ _
    have hbelow := barLengthH_lower_of_pageTwo_zero M L (n + 1) hx hz h0
    rw [barLengthBelowH_succ,
      barLengthH_eq_bot_of_pageTwo_subsingleton n (fun k hk => h k (Nat.le_succ_of_le hk))]
      at hbelow
    exact hbelow

/-- Global `E₂`-vanishing criterion: if `barPageTwo M L n` vanishes for every bar length `n`,
then total bar cohomology `(barTensor M L).H` is trivial. -/
theorem barTensor_H_subsingleton_of_pageTwo_subsingleton
    (h : ∀ n : ℕ, Subsingleton (barPageTwo M L n)) : Subsingleton (barTensor M L).H := by
  refine ⟨fun ξ η => sub_eq_zero.mp ?_⟩
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L (ξ - η)
  rw [barLengthH_eq_bot_of_pageTwo_subsingleton M L n (fun k _ => h k), Submodule.mem_bot] at hn
  exact hn

/-- Contrapositive detection on `E₂`: any nonzero total bar class of length `≤ n` forces some
second-page group `barPageTwo M L k` (`k ≤ n`) to be nontrivial. -/
theorem exists_nontrivial_barPageTwo_of_nonzero {n : ℕ} {ξ : (barTensor M L).H}
    (hξ : ξ ∈ barLengthH M L n) (hne : ξ ≠ 0) :
    ∃ k ≤ n, Nontrivial (barPageTwo M L k) := by
  by_contra h
  push Not at h
  rw [barLengthH_eq_bot_of_pageTwo_subsingleton M L n h, Submodule.mem_bot] at hξ
  exact hne hξ

/-- If every positive bar-length `E₂` page vanishes, the edge map `E₂^0 → H(barTensor M L)` is
surjective. -/
theorem barPageTwoZeroToH_surjective_of_pos_vanishing
    (hpos : ∀ n : ℕ, Subsingleton (barPageTwo M L (n + 1))) :
    Function.Surjective (barPageTwoZeroToH M L) := by
  have hdrop : ∀ n : ℕ, barLengthH M L n ≤ barLengthH M L 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have : Subsingleton (barPageTwo M L (n + 1)) := hpos n
      rintro _ ⟨⟨x, hz⟩, hx, rfl⟩
      have h0 : barPageTwoTop M L (n + 1) x hx hz = 0 := Subsingleton.elim _ _
      have hbelow := barLengthH_lower_of_pageTwo_zero M L (n + 1) hx hz h0
      rw [barLengthBelowH_succ] at hbelow
      exact ih hbelow
  intro ξ
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  have h0 : ξ ∈ LinearMap.range (barPageTwoZeroToH M L) := by
    rw [barPageTwoZeroToH_range]
    exact hdrop n hn
  exact h0

/-- Homogeneous projection preserves cycles in `barLengthH M L n`. -/
theorem hproj_mem_barLengthH (n : ℕ) (p : ℤ × ℤ) {ξ : (barTensor M L).H}
    (hξ : ξ ∈ barLengthH M L n) : (barTensor M L).HProj p ξ ∈ barLengthH M L n := by
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  have hzd : (barTensor M L).d ((barTensor M L).proj p x) = 0 := by
    rw [GComplex.d_proj_shift, hz, map_zero]
  exact ⟨⟨(barTensor M L).proj p x, hzd⟩, barLength_proj M L n p hx, rfl⟩

/-- Homogeneous length descent from `E₁`: if `(barLayer M L k).Hdeg h q = ⊥` for all `k ≤ n`,
then every class in `(barTensor M L).Hdeg h q ∩ barLengthH M L n` vanishes. -/
theorem hdeg_inter_barLengthH_eq_bot_of_layer_Hdeg :
    ∀ n : ℕ, ∀ {h q : ℤ}, (∀ k ≤ n, (barLayer M L k).Hdeg h q = ⊥) →
      ∀ {ξ : (barTensor M L).H}, ξ ∈ (barTensor M L).Hdeg h q → ξ ∈ barLengthH M L n → ξ = 0
  | 0, h, q, hl, ξ, hdeg, hlen => by
    have hlen' := hproj_mem_barLengthH M L 0 (h, q) hlen
    rw [hproj_of_mem_hdeg _ hdeg] at hlen'
    obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hlen'
    let x' := (barTensor M L).proj (h, q) x
    have hx' : x' ∈ barLength M L 0 := barLength_proj M L 0 (h, q) hx
    have hz' : (barTensor M L).d x' = 0 := by rw [GComplex.d_proj_shift, hz, map_zero]
    have hcls_eq : (barTensor M L).cls x hz = (barTensor M L).cls x' hz' :=
      (hproj_of_mem_hdeg (barTensor M L) hdeg).symm.trans (GComplex.HProj_cls _ _ _ _)
    have htop_mem : (barLayer M L 0).cls (barLayerProj M L 0 x')
        (barLayerProj_closed M L 0 hx' hz') ∈ (barLayer M L 0).Hdeg h q := by
      refine (barLayer M L 0).cls_mem_Hdeg _ ?_
      have her := barErase_mem M L 0 hx'
      rw [barLengthBelow_zero, Submodule.mem_bot] at her
      have hinc : barLayerIncl M L 0 (barLayerProj M L 0 x') = x' := (sub_eq_zero.mp her).symm
      have hxm : x' ∈ (barTensor M L).deg h q := (barTensor M L).proj_mem (h, q) x
      have hsum : barLayerIncl M L 0 (barLayerProj M L 0 x') ∈ (barTensor M L).deg h q :=
        hinc.symm ▸ hxm
      have hproj0 := congrArg (barLayerProj M L 0)
        ((barTensor M L).proj_of_mem (h, q) hsum)
      have hcomm : (barTensor M L).proj (h, q) (barLayerIncl M L 0 (barLayerProj M L 0 x')) =
          barLayerIncl M L 0 ((barLayer M L 0).proj (h, q) (barLayerProj M L 0 x')) := by
        rw [barLayerIncl_eq, barLayerIncl_eq]
        exact ((barLayerToSum M L 0).proj_apply (h, q) (barLayerProj M L 0 x')).symm
      rw [hcomm, barLayerProj_incl, barLayerProj_incl] at hproj0
      exact hproj0 ▸ (barLayer M L 0).proj_mem (h, q) (barLayerProj M L 0 x')
    rw [hl 0 le_rfl, Submodule.mem_bot] at htop_mem
    have htop0 : barPageTwoTop M L 0 x' hx' hz' = 0 := by
      change barPageTwoClass M L 0 ⟨_, _⟩ = 0
      rw [barPageTwoClass_eq_zero_iff]
      exact ⟨0, (map_zero _).trans htop_mem.symm⟩
    have hbelow := barLengthH_lower_of_pageTwo_zero M L 0 hx' hz' htop0
    rw [barLengthBelowH_zero, Submodule.mem_bot] at hbelow
    exact hcls_eq.trans hbelow
  | n + 1, h, q, hl, ξ, hdeg, hlen => by
    obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hlen
    let x' := (barTensor M L).proj (h, q) x
    have hx' : x' ∈ barLength M L (n + 1) := barLength_proj M L (n + 1) (h, q) hx
    have hz' : (barTensor M L).d x' = 0 := by rw [GComplex.d_proj_shift, hz, map_zero]
    have hcls_eq : (barTensor M L).cls x hz = (barTensor M L).cls x' hz' :=
      (hproj_of_mem_hdeg (barTensor M L) hdeg).symm.trans (GComplex.HProj_cls _ _ _ _)
    have htop_deg : barLayerProj M L (n + 1) x' ∈ (barLayer M L (n + 1)).deg h q := by
      have hxm : x' ∈ (barTensor M L).deg h q := (barTensor M L).proj_mem (h, q) x
      have hproj_comm : ∀ y : (barTensor M L).V,
          barLayerProj M L (n + 1) ((barTensor M L).proj (h, q) y) =
            (barLayer M L (n + 1)).proj (h, q) (barLayerProj M L (n + 1) y) := by
        intro y
        suffices he : barLayerProj M L (n + 1) ∘ₗ (barTensor M L).proj (h, q) =
            (barLayer M L (n + 1)).proj (h, q) ∘ₗ barLayerProj M L (n + 1) from
          LinearMap.congr_fun he y
        refine barTensor_ext fun s z => ?_
        change barLayerProj M L (n + 1) ((barTensor M L).proj (h, q) (barLayerIncl M L s z)) =
          (barLayer M L (n + 1)).proj (h, q) (barLayerProj M L (n + 1) (barLayerIncl M L s z))
        have hinc : (barTensor M L).proj (h, q) (barLayerIncl M L s z) =
            barLayerIncl M L s ((barLayer M L s).proj (h, q) z) := by
          rw [barLayerIncl_eq, barLayerIncl_eq]
          exact ((barLayerToSum M L s).proj_apply (h, q) z).symm
        rw [hinc]
        rcases eq_or_ne s (n + 1) with rfl | hne
        · simp only [barLayerProj_incl]
        · simp only [barLayerProj_incl_ne M L hne, map_zero]
      have h1 := congrArg (barLayerProj M L (n + 1)) ((barTensor M L).proj_of_mem (h, q) hxm)
      rw [hproj_comm] at h1
      exact h1 ▸ (barLayer M L (n + 1)).proj_mem (h, q) (barLayerProj M L (n + 1) x')
    have htop_mem : (barLayer M L (n + 1)).cls (barLayerProj M L (n + 1) x')
        (barLayerProj_closed M L (n + 1) hx' hz') ∈ (barLayer M L (n + 1)).Hdeg h q :=
      (barLayer M L (n + 1)).cls_mem_Hdeg _ htop_deg
    rw [hl (n + 1) le_rfl, Submodule.mem_bot] at htop_mem
    have htop0 : barPageTwoTop M L (n + 1) x' hx' hz' = 0 := by
      change barPageTwoClass M L (n + 1) ⟨_, _⟩ = 0
      rw [barPageTwoClass_eq_zero_iff]
      exact ⟨0, (map_zero _).trans htop_mem.symm⟩
    have hbelow := barLengthH_lower_of_pageTwo_zero M L (n + 1) hx' hz' htop0
    rw [barLengthBelowH_succ] at hbelow
    exact hcls_eq.trans
      (hdeg_inter_barLengthH_eq_bot_of_layer_Hdeg n (fun k hk => hl k (Nat.le_succ_of_le hk))
        (hcls_eq ▸ hdeg) hbelow)

/-- Bidegree vanishing of total bar cohomology from `E₁`: if `(barLayer M L n).Hdeg h q = ⊥` for
all bar lengths `n`, then `(barTensor M L).Hdeg h q = ⊥`. -/
theorem barTensor_Hdeg_eq_bot_of_layer_Hdeg_eq_bot {h q : ℤ}
    (hl : ∀ n : ℕ, (barLayer M L n).Hdeg h q = ⊥) : (barTensor M L).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  exact hdeg_inter_barLengthH_eq_bot_of_layer_Hdeg M L n (fun k _ => hl k) hξ hn

/-- Diagonal lower bound propagation from the internal layers `E₁` to `barTensor M L`. -/
theorem barTensor_cohGE_of_layer_cohGE {d : ℤ} (hl : ∀ n : ℕ, (barLayer M L n).CohGE d) :
    (barTensor M L).CohGE d := by
  intro m hm
  rw [eq_bot_iff]
  refine iSup_le fun h => ?_
  rw [barTensor_Hdeg_eq_bot_of_layer_Hdeg_eq_bot M L (fun n =>
    hdeg_eq_bot_of_cohGE (barLayer M L n) (hl n) (by omega))]

/-- The identity map induces the identity on `barPageOneMap`. -/
theorem barPageOneMap_id (n : ℕ) :
    barPageOneMap M L LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) n = LinearMap.id := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  simp only [barPageOneMap, GComplex.mapTotalH_cls, LinearMap.id_apply]
  refine GComplex.cls_congr _ _ _ ?_
  change barLayerProj M L n (barLayerIncl M L n x) = x
  exact barLayerProj_incl M L n x

/-- The identity map induces the identity on `barPageTwoMap`. -/
theorem barPageTwoMap_id (n : ℕ) :
    barPageTwoMap M L LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) n = LinearMap.id := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change barPageTwoClass M L n
      (barPageOneCycleMap M L LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) n ξ) =
    barPageTwoClass M L n ξ
  congr 1
  apply Subtype.ext
  change barPageOneMap M L LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) n ξ.val = ξ.val
  rw [barPageOneMap_id, LinearMap.id_apply]

/-- Contrapositive `E₂` support detection (Paper F l.3039–3048): any prime in
`Module.support S (barTensor M L).H` descends to `Module.support S (barPageTwo M L n)` for some
bar length `n`, provided the `S`-action admits length-preserving chain lifts inducing the actions
on total cohomology and on `E₂`. -/
theorem exists_mem_support_barPageTwo {S : Type*} [CommRing S] [Module S (barTensor M L).H]
    [∀ n, Module S (barPageTwo M L n)] (p : PrimeSpectrum S)
    (lift : S → (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hLength : ∀ s, PreservesLengthLinear M L (lift s))
    (hComm : ∀ s x, lift s ((barTensor M L).d x) = (barTensor M L).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s n ξ, barPageTwoMap M L (lift s) (hLength s) (hComm s) n ξ = s • ξ)
    (hp : p ∈ Module.support S (barTensor M L).H) :
    ∃ n : ℕ, p ∈ Module.support S (barPageTwo M L n) := by
  by_contra h
  push Not at h
  exact bar_notMem_support_of_barPageTwo M L p lift hLength hComm hTotal hPage h hp

end CommRingPage

section FieldPage

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- Unified bar-length filtration and `E₁`/`E₂` spectral-page package for `barTensor M L`. -/
structure BarLengthSpectralPagePackage where
  /-- Exhaustive, separated bar-length filtration on `barTensor M L`. -/
  filtration : GComplex.Filtration (barTensor M L)
  /-- Stage `n` is the `n`-th bar-length subcomplex. -/
  stage_eq : ∀ n, filtration.stage n = (barSubcomplex M L n).complex
  /-- The image of the `n`-th filtration inclusion on cohomology is `barLengthH M L n`. -/
  incl_range : ∀ n, LinearMap.range (filtration.incl n).mapH = barLengthH M L n
  /-- Identification of `barLayer M L 0` with stage `0`. -/
  layerZero_qiso : (barLayerZeroToSubcomplexZero M L).QuasiIso
  /-- First-page differential squares to zero. -/
  d1_sq : ∀ (n : ℕ) (ξ : (barLayer M L (n + 2)).H),
    barPageOneD M L n (barPageOneD M L (n + 1) ξ) = 0
  /-- First-page differential has bidegree `(1, 0)`. -/
  d1_bideg : ∀ (n : ℕ) {h q : ℤ} {ξ : (barLayer M L (n + 1)).H},
    ξ ∈ (barLayer M L (n + 1)).Hdeg h q →
      barPageOneD M L n ξ ∈ (barLayer M L n).Hdeg (h + 1) q
  /-- First-page boundaries lie inside first-page cycles. -/
  boundaries_le_cycles : ∀ n, LinearMap.range (barPageOneD M L n) ≤ barPageOneCycles M L n
  /-- Exact criterion for vanishing of a class on `E₂`. -/
  pageTwo_eq_zero_iff : ∀ (n : ℕ) (ξ : barPageOneCycles M L n),
    barPageTwoClass M L n ξ = 0 ↔ ∃ η, barPageOneD M L n η = ξ.val
  /-- Shortening criterion from vanishing on `E₂`. -/
  lower_of_pageTwo_zero : ∀ (n : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0),
    barPageTwoTop M L n x hx hz = 0 → (barTensor M L).cls x hz ∈ barLengthBelowH M L n
  /-- Canonical edge map from `E₂^0` into total bar cohomology. -/
  edgeZero : barPageTwo M L 0 →ₗ[k] (barTensor M L).H
  /-- The image of the edge map `E₂^0 → H(barTensor M L)` is `barLengthH M L 0`. -/
  edgeZero_range : LinearMap.range edgeZero = barLengthH M L 0
  /-- Global `E₂`-vanishing kills total bar cohomology. -/
  vanish_of_pageTwo : (∀ n, Subsingleton (barPageTwo M L n)) → Subsingleton (barTensor M L).H
  /-- Bidegree vanishing from `E₁`. -/
  hdeg_vanish_of_pageOne : ∀ {h q : ℤ},
    (∀ n, (barLayer M L n).Hdeg h q = ⊥) → (barTensor M L).Hdeg h q = ⊥

/-- Canonical constructor for `BarLengthSpectralPagePackage`. -/
def mkBarLengthSpectralPagePackage : BarLengthSpectralPagePackage M L where
  filtration := barFiltration M L
  stage_eq _ := rfl
  incl_range := barSubcomplex_incl_range_eq_barLengthH M L
  layerZero_qiso := barLayerZeroToSubcomplexZero_quasiIso M L
  d1_sq := barPageOneD_sq M L
  d1_bideg n {_ _ _} hξ := barPageOneD_mem_Hdeg M L n hξ
  boundaries_le_cycles := barPageOneBoundaries_le_cycles M L
  pageTwo_eq_zero_iff := barPageTwoClass_eq_zero_iff M L
  lower_of_pageTwo_zero n {_} hx hz h0 := barLengthH_lower_of_pageTwo_zero M L n hx hz h0
  edgeZero := barPageTwoZeroToH M L
  edgeZero_range := barPageTwoZeroToH_range M L
  vanish_of_pageTwo := barTensor_H_subsingleton_of_pageTwo_subsingleton M L
  hdeg_vanish_of_pageOne hl := barTensor_Hdeg_eq_bot_of_layer_Hdeg_eq_bot M L hl

namespace BarLengthSpectralPagePackage

variable {M L}

/-- Any prime in `Module.support S (barTensor M L).H` is detected on `barPageTwo M L n` for some
length `n`, given compatible length-preserving lifts of the `S`-action. -/
theorem detect_support_on_pageTwo (_E : BarLengthSpectralPagePackage M L)
    {S : Type*} [CommRing S] [Module S (barTensor M L).H]
    [∀ n, Module S (barPageTwo M L n)] (p : PrimeSpectrum S)
    (lift : S → (barTensor M L).V →ₗ[k] (barTensor M L).V)
    (hLength : ∀ s, PreservesLengthLinear M L (lift s))
    (hComm : ∀ s x, lift s ((barTensor M L).d x) = (barTensor M L).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s n ξ, barPageTwoMap M L (lift s) (hLength s) (hComm s) n ξ = s • ξ)
    (hp : p ∈ Module.support S (barTensor M L).H) :
    ∃ n : ℕ, p ∈ Module.support S (barPageTwo M L n) :=
  exists_mem_support_barPageTwo M L p lift hLength hComm hTotal hPage hp

/-- Every nonzero class in `(barTensor M L).H` witnesses a nontrivial `E₂` page at some finite
bar length. -/
theorem exists_nontrivial_pageTwo_of_nonzero (_E : BarLengthSpectralPagePackage M L)
    {ξ : (barTensor M L).H} (hne : ξ ≠ 0) :
    ∃ n : ℕ, Nontrivial (barPageTwo M L n) := by
  obtain ⟨m, hm⟩ := barLengthH_exhaustive M L ξ
  obtain ⟨k, _, hk⟩ := exists_nontrivial_barPageTwo_of_nonzero M L hm hne
  exact ⟨k, hk⟩

/-- If `E₂^n = 0` for all `n ≥ 1`, then the edge map `E₂^0 → H(barTensor M L)` is surjective. -/
theorem edgeZero_surjective_of_pos_vanishing (E : BarLengthSpectralPagePackage M L)
    (hpos : ∀ n : ℕ, Subsingleton (barPageTwo M L (n + 1))) :
    Function.Surjective E.edgeZero := by
  intro ξ
  have hmem : ξ ∈ barLengthH M L 0 := by
    obtain ⟨q, hq⟩ := barPageTwoZeroToH_surjective_of_pos_vanishing M L hpos ξ
    rw [← barPageTwoZeroToH_range M L]
    exact ⟨q, hq⟩
  rw [← E.edgeZero_range] at hmem
  exact hmem

end BarLengthSpectralPagePackage

end FieldPage

end BarLengthSpectralPage

/-! ## Section 5: `RelativeStringSupportDescentPackage` -/

section RelativeStringSupportDescent

section GeneralSupportDescent

variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]

/-- If a family of `R`-submodules `S j` generates `N` (`⨆ j, S j = ⊤`), then any prime in
`Module.support R N` lies in `Module.support R (S j)` for some index `j`. -/
theorem exists_mem_support_of_iSup_eq_top {ι : Type*} (S : ι → Submodule R N)
    (hgen : (⨆ j, S j) = ⊤) {p : PrimeSpectrum R} (hp : p ∈ Module.support R N) :
    ∃ j : ι, p ∈ Module.support R (S j) := by
  by_contra hnone
  push Not at hnone
  let K : Submodule R N :=
    { carrier := { x : N | ∃ r ∉ p.asIdeal, r • x = 0 }
      zero_mem' := ⟨1, (Ideal.ne_top_iff_one p.asIdeal).mp p.isPrime.ne_top, smul_zero 1⟩
      add_mem' := fun {x y} ⟨rx, hrx, hx⟩ ⟨ry, hry, hy⟩ =>
        ⟨rx * ry, fun h => (p.isPrime.mem_or_mem h).elim hrx hry, by
          rw [smul_add, mul_comm rx ry, mul_smul, hx, smul_zero, zero_add,
            mul_comm ry rx, mul_smul, hy, smul_zero]⟩
      smul_mem' := fun s {x} ⟨r, hr, hx⟩ =>
        ⟨r, hr, by rw [smul_comm, hx, smul_zero]⟩ }
  have hle : (⨆ j, S j) ≤ K := by
    refine iSup_le fun j x hx => ?_
    obtain ⟨r, hr, hrx⟩ := (Module.notMem_support_iff'.mp (hnone j)) ⟨x, hx⟩
    exact ⟨r, hr, congrArg Subtype.val hrx⟩
  rw [hgen] at hle
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
  obtain ⟨r, hr, hrx⟩ := hle (Submodule.mem_top : x ∈ (⊤ : Submodule R N))
  exact hx r hr hrx

/-- Exact decomposition of `Module.support R N` over any generating family of `R`-submodules. -/
theorem support_eq_iUnion_of_iSup_eq_top {ι : Type*} (S : ι → Submodule R N)
    (hgen : (⨆ j, S j) = ⊤) :
    Module.support R N = ⋃ j, Module.support R (S j) := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · exact exists_mem_support_of_iSup_eq_top S hgen
  · rintro ⟨j, hj⟩
    exact Module.support_subset_of_injective (S j).subtype Subtype.val_injective hj

/-- If a prime is absent from every generating submodule, it is absent from `N`. -/
theorem notMem_support_of_iSup_eq_top {ι : Type*} (S : ι → Submodule R N)
    (hgen : (⨆ j, S j) = ⊤) {p : PrimeSpectrum R}
    (hnone : ∀ j, p ∉ Module.support R (S j)) : p ∉ Module.support R N := fun hp =>
  let ⟨j, hj⟩ := exists_mem_support_of_iSup_eq_top S hgen hp
  hnone j hj

/-- A module whose support over `R` is empty is subsingleton. -/
theorem subsingleton_of_support_empty (h : ∀ p : PrimeSpectrum R, p ∉ Module.support R N) :
    Subsingleton N := by
  have hempty : Module.support R N = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
  exact (Module.support_eq_empty_iff (R := R) (M := N)).mp hempty

end GeneralSupportDescent

section StringSupport

variable {k : Type} [Field k] {C D : DGCat k}

/-- Cohomology-level eventual stabilization from `barMapV_eventually_id`: if a filter-directed
family of left-module endomorphisms is pointwise eventually the identity on chains, then on
cohomology `(barMap M (f i)).mapH` is eventually the identity on every class `ξ`. -/
theorem barMap_mapH_eventually_id {I : Type} {l : Filter I} (M : C.RightModule)
    (L : C.LeftModule) (f : I → L.Hom L)
    (h : ∀ a x, ∀ᶠ i in l, ((f i).app a).f x = x) (ξ : (barTensor M L).H) :
    ∀ᶠ i in l, (barMap M (f i)).mapH ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  refine (barMapV_eventually_id M L (fun i a => ((f i).app a).f) h x).mono fun i hi => ?_
  rw [(barMap M (f i)).mapH_cls]
  exact GComplex.cls_congr _ _ _ hi

/-- Uniform eventual stabilization of `(barMap M (f i)).mapH` on any finite set of cohomology
classes. -/
theorem barMap_mapH_eventually_id_finset {I : Type} {l : Filter I} (M : C.RightModule)
    (L : C.LeftModule) (f : I → L.Hom L)
    (h : ∀ a x, ∀ᶠ i in l, ((f i).app a).f x = x) (S : Finset (barTensor M L).H) :
    ∀ᶠ i in l, ∀ ξ ∈ S, (barMap M (f i)).mapH ξ = ξ := by
  classical
  refine Finset.induction_on S
    (Eventually.of_forall fun _ _ hmem => (Finset.notMem_empty _ hmem).elim)
    (fun a s _ ih => ?_)
  exact ((barMap_mapH_eventually_id M L f h a).and ih).mono fun i ⟨ha, hs⟩ ξ hξ => by
    rcases Finset.mem_insert.mp hξ with rfl | hmem
    · exact ha
    · exact hs ξ hmem

/-- An `R`-linear endomorphism wrapper for `RelativeString.classOperator` when the exterior
ring action commutes with the fixed-string class operators. -/
def fixedStringEndo (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (s : RelativeString.Vertices C.Obj i)
    (hsmul : ∀ (r : R) (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    (barTensor M (F.relativeLeftTerm L i)).H →ₗ[R]
      (barTensor M (F.relativeLeftTerm L i)).H where
  toFun := RelativeString.classOperator F L hC M i s
  map_add' := map_add _
  map_smul' := hsmul

/-- The fixed-string `R`-submodule indexed by a recursive vertex string `s : Vertices C.Obj i`. -/
def fixedStringSubmodule (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (s : RelativeString.Vertices C.Obj i)
    (hsmul : ∀ (r : R) (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    Submodule R (barTensor M (F.relativeLeftTerm L i)).H :=
  LinearMap.range (fixedStringEndo F L hC M i s hsmul)

/-- The fixed-string `R`-submodule indexed by a finite symbol tuple `σ : Fin (i + 1) → C.Obj`
via `RelativeString.tupleEquiv`. -/
def fixedStringTupleSubmodule (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (σ : Fin (i + 1) → C.Obj)
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    Submodule R (barTensor M (F.relativeLeftTerm L i)).H :=
  fixedStringSubmodule F L hC M i ((RelativeString.tupleEquiv i).symm σ)
    (hsmul ((RelativeString.tupleEquiv i).symm σ))

/-- The fixed-string `R`-submodules jointly generate the cohomology of the `i`-th relative left
term. -/
theorem iSup_fixedStringSubmodule_eq_top (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    (⨆ s : RelativeString.Vertices C.Obj i, fixedStringSubmodule F L hC M i s (hsmul s)) = ⊤ := by
  refine top_unique fun ξ _ => ?_
  obtain ⟨t, ht⟩ := RelativeString.exists_sum_classes F L hC M i ξ
  rw [← ht]
  refine Submodule.sum_mem _ fun s _ => ?_
  exact Submodule.mem_iSup_of_mem s ⟨ξ, rfl⟩

/-- Reindexing along `RelativeString.tupleEquiv i`, the tuple-indexed fixed-string `R`-submodules
jointly generate the cohomology of the `i`-th relative left term. -/
theorem iSup_fixedStringTupleSubmodule_eq_top (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    (⨆ σ : Fin (i + 1) → C.Obj, fixedStringTupleSubmodule F L hC M i σ hsmul) = ⊤ := by
  refine top_unique fun ξ _ => ?_
  obtain ⟨t, ht⟩ := RelativeString.exists_sum_classes F L hC M i ξ
  rw [← ht]
  refine Submodule.sum_mem _ fun s _ => ?_
  refine Submodule.mem_iSup_of_mem (RelativeString.tupleEquiv i s) ?_
  refine ⟨ξ, ?_⟩
  change RelativeString.classOperator F L hC M i
    ((RelativeString.tupleEquiv i).symm (RelativeString.tupleEquiv i s)) ξ = _
  rw [(RelativeString.tupleEquiv i).symm_apply_apply]

/-- A symbol tuple whose final vertex has zero `L`-coefficient contributes the zero submodule. -/
theorem fixedStringTupleSubmodule_eq_bot_of_last_zero (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (σ : Fin (i + 1) → C.Obj)
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ)
    (hz : ∀ z : (L.obj (F.obj (σ (Fin.last i)))).V, z = 0) :
    fixedStringTupleSubmodule F L hC M i σ hsmul = ⊥ := by
  let s := (RelativeString.tupleEquiv i).symm σ
  have hlast : RelativeString.last s = σ (Fin.last i) := by
    have h1 := RelativeString.tupleEquiv_last s
    have h2 : RelativeString.tupleEquiv i s = σ :=
      (RelativeString.tupleEquiv i).apply_symm_apply σ
    rw [h2] at h1
    exact h1.symm
  have hzero : RelativeString.classOperator F L hC M i s = 0 :=
    RelativeString.classOperator_zero_of_last F L hC M i s (fun z => by
      have hcast : ∀ z' : (L.obj (F.obj (RelativeString.last s))).V, z' = 0 := by
        rw [hlast]
        exact hz
      exact hcast z)
  rw [eq_bot_iff]
  rintro _ ⟨ξ, rfl⟩
  rw [Submodule.mem_bot]
  change RelativeString.classOperator F L hC M i s ξ = 0
  rw [hzero, LinearMap.zero_apply]

/-- Exact union formula for the support of the `i`-th relative left term over all finite symbol
tuples `σ : Fin (i + 1) → C.Obj`. -/
theorem support_relativeLeftTerm_eq_iUnion_tuples (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ) :
    Module.support R (barTensor M (F.relativeLeftTerm L i)).H =
      ⋃ σ : Fin (i + 1) → C.Obj,
        Module.support R (fixedStringTupleSubmodule F L hC M i σ hsmul) :=
  support_eq_iUnion_of_iSup_eq_top _ (iSup_fixedStringTupleSubmodule_eq_top F L hC M i hsmul)

/-- Any prime in the support of the `i`-th relative left term lies in the support of a concrete
fixed-string tuple submodule whose final object has a nonzero `L`-value. -/
theorem exists_tuple_mem_support_relativeLeftTerm (F : DGFunctor C D) (L : D.LeftModule)
    (hC : RelativeString.DisjointVertices C) (M : C.RightModule)
    {R : Type*} [CommRing R]
    (i : ℕ) [Module R (barTensor M (F.relativeLeftTerm L i)).H]
    (hsmul : ∀ (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor M (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC M i s (r • ξ) =
        r • RelativeString.classOperator F L hC M i s ξ)
    {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R (barTensor M (F.relativeLeftTerm L i)).H) :
    ∃ σ : Fin (i + 1) → C.Obj,
      p ∈ Module.support R (fixedStringTupleSubmodule F L hC M i σ hsmul) ∧
      ∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0 := by
  obtain ⟨σ, hσ⟩ :=
    exists_mem_support_of_iSup_eq_top _ (iSup_fixedStringTupleSubmodule_eq_top F L hC M i hsmul) hp
  refine ⟨σ, hσ, ?_⟩
  by_contra hzero
  push Not at hzero
  have hbot := fixedStringTupleSubmodule_eq_bot_of_last_zero F L hC M i σ hsmul hzero
  obtain ⟨⟨ξ, hξ⟩, hsupp⟩ := Module.mem_support_iff'.mp hσ
  rw [hbot, Submodule.mem_bot] at hξ
  exact hsupp 1 ((Ideal.ne_top_iff_one p.asIdeal).mp p.isPrime.ne_top)
    (Subtype.ext (by simp [hξ]))

/-- Full Paper F l.3022–3048 support descent from `barTensor M L` through the augmentation tower
and derived relative term comparisons down to a fixed-string submodule on a finite symbol tuple
`σ : Fin (i + 1) → C.Obj` with nontrivial final coefficient. -/
theorem exists_tuple_mem_support_of_barTensor (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hC : RelativeString.DisjointVertices C)
    (M : D.RightModule) (L : D.LeftModule) {R : Type*} [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]
    (aug : ∀ i, (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H →ₗ[R]
      (barTensor M (F.relativeRemainder L i)).H)
    (step : ∀ i, (barTensor M (F.relativeRemainder L i)).H →ₗ[R]
      (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (hterm : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    (hsmul : ∀ i (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC (F.restrictRight M) i s (r • ξ) =
        r • RelativeString.classOperator F L hC (F.restrictRight M) i s ξ)
    {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      p ∈ Module.support R (F.relativeTestedInduction M L i).H ∧
      p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H ∧
      p ∈ Module.support R
        (fixedStringTupleSubmodule F L hC (F.restrictRight M) i σ (hsmul i)) ∧
      ∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0 := by
  obtain ⟨i, hi_ind⟩ := F.exists_mem_support_relativeAug hsurj M L aug step haug hstep p hp
  let e : (F.relativeTestedInduction M L i).H ≃ₗ[R]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
    { (F.testedRelativeTermCohomology M L i).toAddEquiv with map_smul' := hterm i }
  have hi_term : p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
    Module.support_subset_of_injective e.toLinearMap e.injective hi_ind
  obtain ⟨σ, hσ, hz⟩ :=
    exists_tuple_mem_support_relativeLeftTerm F L hC (F.restrictRight M) i (hsmul i) hi_term
  exact ⟨i, σ, hi_ind, hi_term, hσ, hz⟩

/-- Disjoint-vertex string support descent package (Paper F l.3022–3048). -/
structure RelativeStringSupportDescentPackage
    (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)
    (R : Type*) [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H] where
  /-- Object surjectivity of `F`. -/
  surj : Function.Surjective F.obj
  /-- The source symbol category has disjoint vertices. -/
  disjoint : RelativeString.DisjointVertices C
  /-- `R`-linear augmentation maps on cohomology. -/
  aug : ∀ i, (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H →ₗ[R]
    (barTensor M (F.relativeRemainder L i)).H
  /-- `R`-linear remainder step maps on cohomology. -/
  step : ∀ i, (barTensor M (F.relativeRemainder L i)).H →ₗ[R]
    (barTensor M (F.relativeRemainder L (i + 1))).H
  /-- Compatibility of `aug` with `F.relativeAug`. -/
  haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η
  /-- Compatibility of `step` with `F.relativeRemainderStep`. -/
  hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ
  /-- `R`-linearity of `F.testedRelativeTermCohomology M L i`. -/
  hterm : ∀ i (r : R) ξ,
    F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ
  /-- `R`-linearity of the fixed-string class operators. -/
  hsmul : ∀ i (s : RelativeString.Vertices C.Obj i) (r : R)
    (ξ : (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H),
    RelativeString.classOperator F L disjoint (F.restrictRight M) i s (r • ξ) =
      r • RelativeString.classOperator F L disjoint (F.restrictRight M) i s ξ

/-- Canonical constructor for `RelativeStringSupportDescentPackage`. -/
def mkRelativeStringSupportDescentPackage
    (F : DGFunctor C D) (hsurj : Function.Surjective F.obj)
    (hC : RelativeString.DisjointVertices C)
    (M : D.RightModule) (L : D.LeftModule)
    (R : Type*) [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]
    (aug : ∀ i, (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H →ₗ[R]
      (barTensor M (F.relativeRemainder L i)).H)
    (step : ∀ i, (barTensor M (F.relativeRemainder L i)).H →ₗ[R]
      (barTensor M (F.relativeRemainder L (i + 1))).H)
    (haug : ∀ i η, aug i η = (barMap M (F.relativeAug (F.relativeRemainder L i))).mapH η)
    (hstep : ∀ i ξ, step i ξ = (barMap M (F.relativeRemainderStep L i)).mapH ξ)
    (hterm : ∀ i (r : R) ξ,
      F.testedRelativeTermCohomology M L i (r • ξ) = r • F.testedRelativeTermCohomology M L i ξ)
    (hsmul : ∀ i (s : RelativeString.Vertices C.Obj i) (r : R)
      (ξ : (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H),
      RelativeString.classOperator F L hC (F.restrictRight M) i s (r • ξ) =
        r • RelativeString.classOperator F L hC (F.restrictRight M) i s ξ) :
    RelativeStringSupportDescentPackage F M L R where
  surj := hsurj
  disjoint := hC
  aug := aug
  step := step
  haug := haug
  hstep := hstep
  hterm := hterm
  hsmul := hsmul

namespace RelativeStringSupportDescentPackage

variable {F : DGFunctor C D} {M : D.RightModule} {L : D.LeftModule}
variable {R : Type*} [CommRing R]
variable [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
variable [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
variable [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]

/-- The fixed-string submodule associated to length `i` and finite symbol tuple
`σ : Fin (i + 1) → C.Obj`. -/
def tupleSubmodule (Dpkg : RelativeStringSupportDescentPackage F M L R)
    (i : ℕ) (σ : Fin (i + 1) → C.Obj) :
    Submodule R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
  fixedStringTupleSubmodule F L Dpkg.disjoint (F.restrictRight M) i σ (Dpkg.hsmul i)

/-- The `R`-linear equivalence identifying the `i`-th tested induced term with the `i`-th
relative left term. -/
def termEquivR (Dpkg : RelativeStringSupportDescentPackage F M L R) (i : ℕ) :
    (F.relativeTestedInduction M L i).H ≃ₗ[R]
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
  { (F.testedRelativeTermCohomology M L i).toAddEquiv with map_smul' := Dpkg.hterm i }

/-- Step-1 descent to a tested induced term (`RelativeBarSupport`). -/
theorem descent_to_aug (Dpkg : RelativeStringSupportDescentPackage F M L R)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ i : ℕ, p ∈ Module.support R (F.relativeTestedInduction M L i).H :=
  F.exists_mem_support_relativeAug Dpkg.surj M L Dpkg.aug Dpkg.step Dpkg.haug Dpkg.hstep p hp

/-- Step-2 descent to a relative left term (`RelativeTermCohomology`). -/
theorem descent_to_leftTerm (Dpkg : RelativeStringSupportDescentPackage F M L R)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ i : ℕ, p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H :=
  F.exists_mem_support_relativeLeftTerm Dpkg.surj M L Dpkg.aug Dpkg.step Dpkg.haug Dpkg.hstep
    Dpkg.hterm p hp

/-- Step-3 full descent to a fixed-string tuple submodule with nontrivial final coefficient. -/
theorem descent_to_tuple (Dpkg : RelativeStringSupportDescentPackage F M L R)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    ∃ (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      p ∈ Module.support R (F.relativeTestedInduction M L i).H ∧
      p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H ∧
      p ∈ Module.support R (Dpkg.tupleSubmodule i σ) ∧
      ∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0 :=
  exists_tuple_mem_support_of_barTensor F Dpkg.surj Dpkg.disjoint M L
    Dpkg.aug Dpkg.step Dpkg.haug Dpkg.hstep Dpkg.hterm Dpkg.hsmul hp

/-- Support of the `i`-th relative left term equals the union of supports over all symbol tuples. -/
theorem support_leftTerm_eq_iUnion (Dpkg : RelativeStringSupportDescentPackage F M L R) (i : ℕ) :
    Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H =
      ⋃ σ : Fin (i + 1) → C.Obj, Module.support R (Dpkg.tupleSubmodule i σ) :=
  support_relativeLeftTerm_eq_iUnion_tuples F L Dpkg.disjoint (F.restrictRight M) i (Dpkg.hsmul i)

/-- Dual non-support criterion: if a prime `p` avoids the support of every fixed-string tuple
with nontrivial final coefficient, then
`p ∉ Module.support R (barTensor M (F.relativeRemainder L 0)).H`. -/
theorem notMem_support_of_tuples (Dpkg : RelativeStringSupportDescentPackage F M L R)
    {p : PrimeSpectrum R}
    (h : ∀ (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      (∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0) →
        p ∉ Module.support R (Dpkg.tupleSubmodule i σ)) :
    p ∉ Module.support R (barTensor M (F.relativeRemainder L 0)).H := fun hp => by
  obtain ⟨i, σ, _, _, hσ, hz⟩ := Dpkg.descent_to_tuple hp
  exact h i σ hz hσ

/-- Global vanishing from fixed-string support emptiness: if every fixed-string tuple with
nontrivial final coefficient has empty support, then `(barTensor M L).H` is trivial. -/
theorem barTensor_H_subsingleton_of_tuples (Dpkg : RelativeStringSupportDescentPackage F M L R)
    (h : ∀ (p : PrimeSpectrum R) (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      (∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0) →
        p ∉ Module.support R (Dpkg.tupleSubmodule i σ)) :
    Subsingleton (barTensor M L).H :=
  subsingleton_of_support_empty (R := R) (N := (barTensor M (F.relativeRemainder L 0)).H)
    fun p => Dpkg.notMem_support_of_tuples (h p)

end RelativeStringSupportDescentPackage

end StringSupport

end RelativeStringSupportDescent

/-! ## Section 6: Combined summary structure and theorems -/

section MasterAssembly

variable {k : Type} [Field k] {C D : DGCat k}

/-- Combined summary structure collecting the augmentation-remainder tower, relative skeleta
convergence, and bar-length spectral pages for `(F, M, L)`. -/
structure RelativeBarSkeletaSupportMasterPackage
    (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule) (d : ℤ) where
  /-- The inductive augmentation-remainder tower package. -/
  tower : RelativeBarAugmentationTowerPackage F L d
  /-- The relative skeleta convergence package. -/
  skeleta : RelativeSkeletaConvergencePackage F M L
  /-- The bar-length spectral page package on `barTensor M L`. -/
  spectral : BarLengthSpectralPagePackage M L

/-- Canonical constructor for `RelativeBarSkeletaSupportMasterPackage`. -/
def mkRelativeBarSkeletaSupportMasterPackage (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) (L : D.LeftModule) {d : ℤ}
    (hL : (F.restrictLeft L).HasRelativeBound d) :
    RelativeBarSkeletaSupportMasterPackage F M L d where
  tower := mkRelativeBarAugmentationTowerPackage F hsurj hF L hL
  skeleta := mkRelativeSkeletaConvergencePackage F hsurj M L
  spectral := mkBarLengthSpectralPagePackage M L

/-- **Strict Tower, Skeleta Bounds, Layer Equivalences & Edge Injectivity.**
Given `P : RelativeBarSkeletaSupportMasterPackage F M L d` and `hM : M.CohGE m`, combines
`RelativeBarAugmentationTowerPackage` and `RelativeSkeletaConvergencePackage`: establishes
diagonal lower bounds `d + m` across all remainders, shifted layers, relative skeleta,
transition cones, and the target derived tensor, together with stage-zero skeleton injectivity,
arbitrary-stage relative edge injectivity, and quantum-shift transport. -/
theorem master_strict_tower_skeleta_bounds_and_edge (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {d m : ℤ}
    (P : RelativeBarSkeletaSupportMasterPackage F M L d) (hM : M.CohGE m) :
    (∀ n, (F.relativeLeftTerm L n).HasRelativeBound (d + n)) ∧
    (∀ n, (F.relativeRemainder L n).HasRelativeBound d) ∧
    (∀ n, (F.shiftedRelativeLayer M L n).CohGE (d + m)) ∧
    (∀ n, (F.relativeSkeleton M L n).CohGE (d + m)) ∧
    (∀ n, (GComplex.cone (F.relativeSkeletonNext M L n)).CohGE (d + m)) ∧
    (barTensor M L).CohGE (d + m) ∧
    (∀ j : ℤ, (barTensor (M.qshift j) L).CohGE (d + m + j)) ∧
    (∀ η ∈ (F.relativeSkeleton M L 0).Hδ (d + m),
      (F.relativeSkeletonIncl M L 0).mapH η = 0 → η = 0) ∧
    (∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L),
      (∀ (c : C.Obj) (u : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (u ⊗ₜ[k] x)) =
          (barPair M L (F.obj c)).f (u ⊗ₜ[k] x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft L)).Hδ (d + m),
        Φ.mapH η = 0 → η = 0) := by
  have hs := P.skeleta.strict_bounds_and_stageZero_injective P.tower.strict hM P.tower.init_bound
  refine ⟨P.tower.leftTerm_bound, P.tower.target_remainder_bound,
    P.tower.shiftedLayer_cohGE M hM, hs.1, hs.2.1, hs.2.2.1, ?_, hs.2.2.2,
    P.tower.edge_injective 0 M m hM⟩
  intro j
  exact (P.skeleta.qshift_cohGE_iff j (d + m + j)).2
    (by simpa only [add_sub_cancel_right] using hs.2.2.1)

/-- **Skeletal Stabilization & Spectral Page Collapse.**
Given `P : RelativeBarSkeletaSupportMasterPackage F M L d` and a uniform upper homological
vanishing bound `hc`, above the homological stabilization threshold `c + 1 - h < n + 1` the
`n`-th relative skeleton is canonically isomorphic to `(barTensor M L).Hdeg h q`; consequently,
global `E₂`-vanishing kills the stabilized skeleton in bidegree `(h, q)`, and conversely any
nonzero class in the stabilized skeleton detects a nontrivial `E₂` page `barPageTwo M L r`. -/
theorem master_skeleta_stabilization_and_spectral_collapse (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {d c h q : ℤ}
    (P : RelativeBarSkeletaSupportMasterPackage F M L d)
    (hc : ∀ (r : ℕ) (h' : ℤ), c < h' →
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L r)).Hdeg h' q = ⊥)
    {n : ℕ} (hn : c + 1 - h < (n : ℤ) + 1) :
    Nonempty ((F.relativeSkeleton M L n).Hdeg h q ≃ₗ[k] (barTensor M L).Hdeg h q) ∧
    ((∀ r : ℕ, Subsingleton (barPageTwo M L r)) → (F.relativeSkeleton M L n).Hdeg h q = ⊥) ∧
    (∀ ξ : (F.relativeSkeleton M L n).Hdeg h q, (ξ : (F.relativeSkeleton M L n).H) ≠ 0 →
      ∃ r : ℕ, Nontrivial (barPageTwo M L r)) := by
  let e := P.skeleta.stabilizeOfHomologicalBound hc hn
  refine ⟨⟨e⟩, ?_, ?_⟩
  · intro hsub
    have htriv : Subsingleton (barTensor M L).H := P.spectral.vanish_of_pageTwo hsub
    have hbot : (barTensor M L).Hdeg h q = ⊥ := by
      rw [eq_bot_iff]
      intro y _
      exact (Submodule.mem_bot k).mpr (Subsingleton.elim y 0)
    exact eq_bot_of_linearEquiv_bot e.symm hbot
  · intro ξ hne
    have himg : (e ξ : (barTensor M L).H) ≠ 0 := by
      intro hz
      have h0 : e ξ = 0 := Subtype.ext hz
      have h1 : ξ = 0 := by
        rw [← e.symm_apply_apply ξ, h0, e.symm.map_zero]
      exact hne (congrArg Subtype.val h1)
    exact P.spectral.exists_nontrivial_pageTwo_of_nonzero himg

/-- **Four-Package Support Descent: Bar Complex to Symbol Tuples & `E₂`.**
Given `P : RelativeBarSkeletaSupportMasterPackage F M L d` together with the `R`-module
compatibility hypotheses on the remainder and induced terms, any prime
`p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H` descends to:
1. a tested induced term `F.relativeTestedInduction M L i` (quasi-isomorphic to the stage-`0`
   skeleton when `i = 0` or the `(i - 1)`-th skeleton layer cone when `i ≥ 1`),
2. the `i`-th relative left term `barTensor (F.restrictRight M) (F.relativeLeftTerm L i)`,
3. a concrete fixed-string submodule indexed by a finite symbol tuple `σ : Fin (i + 1) → C.Obj`
   with nontrivial final `L`-coefficient, and
4. a second-page group `barPageTwo M L r` for some bar length `r : ℕ`. -/
theorem master_support_descent_bar_to_tuple_and_pageTwo (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {d : ℤ}
    (P : RelativeBarSkeletaSupportMasterPackage F M L d)
    {R : Type*} [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]
    [∀ r, Module R (barPageTwo M (F.relativeRemainder L 0) r)]
    (Dpkg : RelativeStringSupportDescentPackage F M L R)
    (lift : R → (barTensor M (F.relativeRemainder L 0)).V →ₗ[k]
      (barTensor M (F.relativeRemainder L 0)).V)
    (hLength : ∀ s, PreservesLengthLinear M (F.relativeRemainder L 0) (lift s))
    (hComm : ∀ s x, lift s ((barTensor M (F.relativeRemainder L 0)).d x) =
      (barTensor M (F.relativeRemainder L 0)).d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s r ξ,
      barPageTwoMap M (F.relativeRemainder L 0) (lift s) (hLength s) (hComm s) r ξ = s • ξ)
    {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R (barTensor M (F.relativeRemainder L 0)).H) :
    (∃ (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      p ∈ Module.support R (F.relativeTestedInduction M L i).H ∧
      p ∈ Module.support R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H ∧
      p ∈ Module.support R (Dpkg.tupleSubmodule i σ) ∧
      (∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0) ∧
      (∀ h q : ℤ, Nonempty ((F.relativeTestedInduction M L i).Hdeg h q ≃ₗ[k]
        (F.shiftedRelativeLayer M L i).Hdeg h q))) ∧
    (∃ r : ℕ, p ∈ Module.support R (barPageTwo M (F.relativeRemainder L 0) r)) := by
  obtain ⟨i, σ, hi_ind, hi_term, hσ, hz⟩ := Dpkg.descent_to_tuple hp
  obtain ⟨r, hr⟩ := exists_mem_support_barPageTwo M (F.relativeRemainder L 0) p
    lift hLength hComm hTotal hPage hp
  exact ⟨⟨i, σ, hi_ind, hi_term, hσ, hz, fun h q => ⟨P.skeleta.shiftedHdegEquiv i h q⟩⟩, ⟨r, hr⟩⟩

/-- **Vanishing of Bar Cohomology & Stabilized Relative Skeleta from Disjoint-Vertex String
Support Emptiness.**
Given `P : RelativeBarSkeletaSupportMasterPackage F M L d`, the `R`-module compatibility
hypotheses, a stabilization threshold `hc`, and the hypothesis that no prime lies in the support
of any fixed-string tuple submodule with nontrivial final coefficient, `(barTensor M L).H` is
trivial and every stabilized relative skeleton vanishes in bidegree `(h, q)`. -/
theorem master_vanishing_from_string_supports (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) {d c h q : ℤ}
    (P : RelativeBarSkeletaSupportMasterPackage F M L d)
    {R : Type*} [CommRing R]
    [∀ i, Module R (barTensor M (F.relativeRemainder L i)).H]
    [∀ i, Module R (barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L i)))).H]
    [∀ i, Module R (barTensor (F.restrictRight M) (F.relativeLeftTerm L i)).H]
    (Dpkg : RelativeStringSupportDescentPackage F M L R)
    (hsupp : ∀ (p : PrimeSpectrum R) (i : ℕ) (σ : Fin (i + 1) → C.Obj),
      (∃ z : (L.obj (F.obj (σ (Fin.last i)))).V, z ≠ 0) →
        p ∉ Module.support R (Dpkg.tupleSubmodule i σ))
    (hc : ∀ (r : ℕ) (h' : ℤ), c < h' →
      (barTensor (F.restrictRight M) (F.relativeLeftTerm L r)).Hdeg h' q = ⊥)
    {n : ℕ} (hn : c + 1 - h < (n : ℤ) + 1) :
    Subsingleton (barTensor M L).H ∧ (F.relativeSkeleton M L n).Hdeg h q = ⊥ := by
  have htriv : Subsingleton (barTensor M L).H := Dpkg.barTensor_H_subsingleton_of_tuples hsupp
  refine ⟨htriv, ?_⟩
  let e := P.skeleta.stabilizeOfHomologicalBound hc hn
  have hbot : (barTensor M L).Hdeg h q = ⊥ := by
    rw [eq_bot_iff]
    intro y _
    exact (Submodule.mem_bot k).mpr (Subsingleton.elim y 0)
  exact eq_bot_of_linearEquiv_bot e.symm hbot

end MasterAssembly

end ExoticS4.DGCat.RelativeBarSkeletaSupportAssembly
