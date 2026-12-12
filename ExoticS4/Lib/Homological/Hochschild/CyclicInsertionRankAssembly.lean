module

public import ExoticS4.Lib.Homological.FirstPageRank
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Homological.Survival
public import ExoticS4.Lib.Homological.UpperBound
public import ExoticS4.Lib.Homological.Kunneth
public import ExoticS4.Lib.Homological.Hochschild.BalancedInsertion
public import ExoticS4.Lib.Homological.Hochschild.Identities
public import ExoticS4.Lib.Homological.Hochschild.CyclicContraction
public import ExoticS4.Lib.Homological.Hochschild.Normalization
public import ExoticS4.Lib.Homological.Hochschild.RelativeComplex
public import ExoticS4.Lib.Homological.Hochschild.Functoriality
public import ExoticS4.Lib.Homological.Hochschild.Evaluation
public import ExoticS4.Lib.Homological.Hochschild.Descent
public import ExoticS4.Lib.Homological.Hochschild.UnreducedDescent
public import ExoticS4.Lib.Homological.Hochschild.SlotProjection
public import ExoticS4.Lib.Homological.Hochschild.LengthZero

/-!
# Cyclic bar contraction, balanced insertion functoriality, and first-page rank assembly

This pure-library assembly bridges the cyclic Hochschild normalization/contraction
complexes, functorial balanced disk insertions, and the filtered first-page rank and
survival bounds of Paper F Theorem 7.1 (l.≈4352–4353, l.2591–2595) and Paper X
(l.3980–4007, l.5857–5864, l.8132–8155):

1. **Unified reduced vs. unreduced cyclic bar normalization & contraction package
   (`CyclicBarNormalizationPackage`)**: combines `Normalization`, `CyclicContraction`,
   `RelativeComplex`, `Identities`, `Descent`, `UnreducedDescent`, `SlotProjection`,
   and `Functoriality` into a single quasi-isomorphic triangle between positive,
   unreduced, and relative normalized cyclic chains, with bidegree cohomology
   equivalences, support bounds (`CohGE 0` and `CohHLE 0`), slot-projection extraction,
   and dg-functor transport.
2. **Functoriality and marking transport for `BalancedInsertion` & `Evaluation`**:
   constructs precomposition along any `DGFunctor`, postcomposition along any
   `GComplex.Hom`, interchange laws, lifts to relative and unreduced cyclic complexes,
   preservation of `kills_degree` and `mapH_identityClass`, and `(0, q)` nonvanishing
   and lower-rank criteria for homogeneous endomorphism classes.
3. **Filtered first-page rank & cone-sum bounds (`FirstPageRankPackage`)**: unifies
   `FirstPageRank`, `Filtration`, `SkeletalConvergence`, `Survival`, `UpperBound`,
   and `Kunneth`, giving cone-sum rank inequalities, skeletal stabilization, filtration
   upper-bound propagation, `JointlyQuasiIso` rank additivity, Künneth nonvanishing,
   and strict/sector survival lower rank bounds.
4. **Combined cyclic-evaluation survival & rank theorem**: given a balanced
   insertion witnessing a nonvanishing `(0, q)` class and a first-page rank package,
   yields simultaneous lower (`≥ 1`) and upper (`≤ D`) rank bounds, finite-dimensionality,
   and rank-one spanning rigidity when `D = 1`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Homological.CyclicInsertionRankAssembly

open TensorProduct DirectSum
open ExoticS4
open ExoticS4.DGCat
open ExoticS4.Hochschild

/-! ## General bigraded cohomology equivalences and rank helpers -/

section BigradedHelpers

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-- Over any commutative ring, the homogeneous cohomology projection fixes classes in
its own bidegree. -/
theorem hproj_of_mem_hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [GComplex.HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

/-- A quasi-isomorphism restricts to a linear equivalence in every bidegree `(h, q)`
over any commutative ring. -/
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

/-- A joint quasi-isomorphism `A → B × C` decomposes each bidegree `A.Hdeg h q` as a
product `B.Hdeg h q × C.Hdeg h q`. -/
def hdegEquivOfJointlyQuasiIso (f : GComplex.Hom A B) (g : GComplex.Hom A C)
    (hfg : GComplex.JointlyQuasiIso f g) (h q : ℤ) :
    A.Hdeg h q ≃ₗ[k] B.Hdeg h q × C.Hdeg h q :=
  LinearEquiv.ofBijective
    (LinearMap.prod
      (f.mapH.restrict fun _ hξ => f.mapH_mem_Hdeg hξ)
      (g.mapH.restrict fun _ hξ => g.mapH_mem_Hdeg hξ))
    ⟨fun ⟨x, _⟩ ⟨y, _⟩ he => by
      apply Subtype.ext
      apply hfg.1
      exact Prod.ext (congrArg (Subtype.val ∘ Prod.fst) he)
        (congrArg (Subtype.val ∘ Prod.snd) he),
     fun ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩ => by
      obtain ⟨ξ, hξ⟩ := hfg.2 (η₁, η₂)
      have h1 : f.mapH ξ = η₁ := congrArg Prod.fst hξ
      have h2 : g.mapH ξ = η₂ := congrArg Prod.snd hξ
      refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, ?_⟩
      ext
      · change f.mapH (A.HProj (h, q) ξ) = η₁
        rw [f.mapH_HProj, h1, hproj_of_mem_hdeg B hη₁]
      · change g.mapH (A.HProj (h, q) ξ) = η₂
        rw [g.mapH_HProj, h2, hproj_of_mem_hdeg C hη₂]⟩

/-- If a complex vanishes in bidegree `(h, q)` at the chain level, then its cohomology
in bidegree `(h, q)` vanishes. -/
theorem hdeg_eq_bot_of_deg_eq_bot (A : GComplex k) {h q : ℤ} (hdeg : A.deg h q = ⊥) :
    A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hmem, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [hdeg, Submodule.mem_bot] at hmem
  subst hmem
  exact (Submodule.mem_bot k).mpr ((A.cls_congr hx (map_zero A.d) rfl).trans
    (map_zero (Submodule.mkQ _)))

/-- If `A.deg h q = ⊥` whenever `h + q < d`, then `A.CohGE d`. -/
theorem cohGE_of_deg_eq_bot (A : GComplex k) {d : ℤ}
    (hdeg : ∀ h q : ℤ, h + q < d → A.deg h q = ⊥) : A.CohGE d := by
  intro m hm
  rw [eq_bot_iff]
  refine iSup_le fun h => ?_
  have hbot : A.Hdeg h (m - h) = ⊥ :=
    hdeg_eq_bot_of_deg_eq_bot A (hdeg h (m - h) (by omega))
  simp [hbot]

/-- If `A.deg h q = ⊥` whenever `b < h`, then `A.CohHLE b`. -/
theorem cohHLE_of_deg_eq_bot (A : GComplex k) {b : ℤ}
    (hdeg : ∀ h q : ℤ, b < h → A.deg h q = ⊥) : A.CohHLE b :=
  fun h q hh => hdeg_eq_bot_of_deg_eq_bot A (hdeg h q hh)

end BigradedHelpers

section FieldRankHelpers

variable {k : Type} [Field k] {A B C : GComplex k}

/-- Quasi-isomorphic complexes have equal cohomology rank in every bidegree. -/
theorem rank_hdeg_eq_of_quasiIso (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) (h q : ℤ) :
    Module.rank k (A.Hdeg h q) = Module.rank k (B.Hdeg h q) :=
  (hdegEquivOfQuasiIso φ hφ h q).rank_eq

/-- A joint quasi-isomorphism `A → B × C` adds the bidegree cohomology ranks. -/
theorem rank_hdeg_eq_add_of_jointlyQuasiIso (f : GComplex.Hom A B) (g : GComplex.Hom A C)
    (hfg : GComplex.JointlyQuasiIso f g) (h q : ℤ) :
    Module.rank k (A.Hdeg h q) =
      Module.rank k (B.Hdeg h q) + Module.rank k (C.Hdeg h q) := by
  rw [(hdegEquivOfJointlyQuasiIso f g hfg h q).rank_eq, rank_prod']

/-- Congruent bidegree indices have equal cohomology rank. -/
theorem rank_hdeg_congr {h₁ h₂ q₁ q₂ : ℤ} (hh : h₁ = h₂) (hq : q₁ = q₂) :
    Module.rank k (A.Hdeg h₁ q₁) = Module.rank k (A.Hdeg h₂ q₂) := by
  subst hh
  subst hq
  rfl

/-- A nonzero cohomology class in `A.Hdeg h q` certifies `1 ≤ Module.rank k (A.Hdeg h q)`. -/
theorem one_le_rank_hdeg_of_ne_zero {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q)
    (hne : ξ ≠ 0) : (1 : Cardinal) ≤ Module.rank k (A.Hdeg h q) := by
  have hv : (⟨ξ, hξ⟩ : A.Hdeg h q) ≠ 0 := fun h0 => hne (congrArg Subtype.val h0)
  have hind : LinearIndependent k (fun _ : Unit => (⟨ξ, hξ⟩ : A.Hdeg h q)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hs : s = {()} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨by cases i; exact hi, fun x _ => by cases x; rfl⟩
    subst hs
    simp only [Finset.sum_singleton] at hg
    cases i
    exact (smul_eq_zero.mp hg).resolve_right hv
  simpa using hind.cardinal_le_rank

/-- A vanishing bidegree has rank zero. -/
theorem rank_hdeg_eq_zero_of_eq_bot {h q : ℤ} (hbot : A.Hdeg h q = ⊥) :
    Module.rank k (A.Hdeg h q) = 0 := by
  have : Subsingleton (A.Hdeg h q) := ⟨fun x y => by
    apply Subtype.ext
    have hx : (x : A.H) = 0 := (Submodule.mem_bot k).mp (hbot ▸ x.property)
    have hy : (y : A.H) = 0 := (Submodule.mem_bot k).mp (hbot ▸ y.property)
    exact hx.trans hy.symm⟩
  exact rank_subsingleton' k (A.Hdeg h q)

/-- Below a `CohGE` threshold, every bidegree cohomology rank vanishes. -/
theorem rank_hdeg_eq_zero_of_cohGE {d h q : ℤ} (hA : A.CohGE d) (hl : h + q < d) :
    Module.rank k (A.Hdeg h q) = 0 := by
  refine rank_hdeg_eq_zero_of_eq_bot ?_
  rw [eq_bot_iff]
  exact (A.Hdeg_le_Hδ rfl).trans (by rw [hA (h + q) hl])

/-- Above a `CohHLE` threshold, every bidegree cohomology rank vanishes. -/
theorem rank_hdeg_eq_zero_of_cohHLE {b h q : ℤ} (hA : A.CohHLE b) (hh : b < h) :
    Module.rank k (A.Hdeg h q) = 0 :=
  rank_hdeg_eq_zero_of_eq_bot (hA h q hh)

/-- If a bidegree has rank `≤ 1` and contains a nonzero class `ξ`, then its rank is
exactly `1` and `ξ` spans the bidegree. -/
theorem rank_eq_one_and_span_of_ne_zero {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q)
    (hne : ξ ≠ 0) (hle : Module.rank k (A.Hdeg h q) ≤ 1) :
    Module.rank k (A.Hdeg h q) = 1 ∧
      ∀ η ∈ A.Hdeg h q, ∃ c : k, c • ξ = η := by
  have hge : (1 : Cardinal) ≤ Module.rank k (A.Hdeg h q) :=
    one_le_rank_hdeg_of_ne_zero hξ hne
  have heq : Module.rank k (A.Hdeg h q) = 1 := le_antisymm hle hge
  refine ⟨heq, fun η hη => ?_⟩
  have : FiniteDimensional k (A.Hdeg h q) :=
    Module.rank_lt_aleph0_iff.mp (heq.trans_lt Cardinal.one_lt_aleph0)
  have hfin : Module.finrank k (A.Hdeg h q) = 1 :=
    Nat.cast_inj.mp (by rw [Module.finrank_eq_rank, heq, Nat.cast_one])
  let v : A.Hdeg h q := ⟨ξ, hξ⟩
  have hv : v ≠ 0 := fun h0 => hne (congrArg Subtype.val h0)
  have hspan : Submodule.span k ({v} : Set (A.Hdeg h q)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hfin.symm)
  have hmem : (⟨η, hη⟩ : A.Hdeg h q) ∈ Submodule.span k ({v} : Set (A.Hdeg h q)) := by
    rw [hspan]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, congrArg Subtype.val hc⟩

end FieldRankHelpers

/-! ## 1. Unified reduced vs. unreduced cyclic bar normalization & contraction package -/

section CyclicBarNormalization

variable {k : Type} [CommRing k]

/-- Bundled comparison triangle between the positive cyclic complex `Hochschild.complex C`,
the full unreduced cyclic complex `Unreduced.complex C`, and the relative quotient
`Unreduced.relativeComplex C`, together with the contracting homotopy on `Unreduced.degenerates C`
and all quasi-isomorphism certificates (Paper X l.3980–3984). -/
structure CyclicBarNormalizationPackage (C : DGCat k) where
  /-- Inclusion of positive cyclic tensors into unreduced cyclic tensors. -/
  insertMap : GComplex.Hom (Hochschild.complex C) (Unreduced.complex C)
  /-- Normalization projection from unreduced cyclic tensors to positive cyclic tensors. -/
  projectMap : GComplex.Hom (Unreduced.complex C) (Hochschild.complex C)
  /-- Quotient map from unreduced cyclic tensors to the relative normalized complex. -/
  mkQMap : GComplex.Hom (Unreduced.complex C) (Unreduced.relativeComplex C)
  /-- Transport inclusion from positive cyclic tensors to the relative normalized complex. -/
  relInsertMap : GComplex.Hom (Hochschild.complex C) (Unreduced.relativeComplex C)
  /-- Transport projection from the relative normalized complex to positive cyclic tensors. -/
  relProjectMap : GComplex.Hom (Unreduced.relativeComplex C) (Hochschild.complex C)
  /-- Explicit contracting homotopy on the degenerate subcomplex. -/
  contractingHomotopy : Unreduced.Chains C →ₗ[k] Unreduced.Chains C
  /-- `projectMap` is a left inverse to `insertMap`. -/
  project_comp_insert : projectMap.f ∘ₗ insertMap.f = LinearMap.id
  /-- Strong deformation retraction identity on unreduced chains. -/
  sdr : Unreduced.boundary C ∘ₗ contractingHomotopy +
      contractingHomotopy ∘ₗ Unreduced.boundary C =
    LinearMap.id - Unreduced.normalize C
  /-- `normalize` factors as `insertMap` after `projectMap`. -/
  normalize_eq : Unreduced.normalize C = insertMap.f ∘ₗ projectMap.f
  /-- `normalize` is idempotent. -/
  normalize_idempotent : Unreduced.normalize C ∘ₗ Unreduced.normalize C = Unreduced.normalize C
  /-- The kernel of `projectMap` is exactly the degenerate submodule. -/
  ker_project : LinearMap.ker projectMap.f = Unreduced.degenerates C
  /-- The kernel of `normalize` is exactly the degenerate submodule. -/
  ker_normalize : LinearMap.ker (Unreduced.normalize C) = Unreduced.degenerates C
  /-- The contracting homotopy lands in the degenerate submodule. -/
  homotopy_mem_degenerates : ∀ x, contractingHomotopy x ∈ Unreduced.degenerates C
  /-- The contracting homotopy has bidegree `(-1, 0)`. -/
  homotopy_bidegree : ∀ {h q : ℤ} {x : Unreduced.Chains C},
    x ∈ (Unreduced.complex C).deg h q →
      contractingHomotopy x ∈ (Unreduced.complex C).deg (h - 1) q
  /-- The relative transport maps are mutually inverse on relative chains. -/
  relInsert_comp_relProject : relInsertMap.f ∘ₗ relProjectMap.f = LinearMap.id
  /-- The relative transport maps are mutually inverse on positive chains. -/
  relProject_comp_relInsert : relProjectMap.f ∘ₗ relInsertMap.f = LinearMap.id
  /-- `mkQMap` factors as `relInsertMap` after `projectMap`. -/
  mkQ_eq_comp : mkQMap = relInsertMap.comp projectMap
  /-- `insertMap` is a quasi-isomorphism. -/
  insert_quasiIso : insertMap.QuasiIso
  /-- `projectMap` is a quasi-isomorphism. -/
  project_quasiIso : projectMap.QuasiIso
  /-- `mkQMap` is a quasi-isomorphism. -/
  mkQ_quasiIso : mkQMap.QuasiIso
  /-- `relInsertMap` is a quasi-isomorphism. -/
  relInsert_quasiIso : relInsertMap.QuasiIso
  /-- `relProjectMap` is a quasi-isomorphism. -/
  relProject_quasiIso : relProjectMap.QuasiIso

/-- Canonical normalization and contraction package for any dg category with scalar
weight-zero arrows (`Unreduced.ScalarWeightZero C`). -/
def CyclicBarNormalizationPackage.standard (C : DGCat k) [Unreduced.ScalarWeightZero C] :
    CyclicBarNormalizationPackage C where
  insertMap := Unreduced.insertHom C
  projectMap := Unreduced.projectHom C
  mkQMap := Unreduced.mkQHom C
  relInsertMap := Unreduced.relativeInsert C
  relProjectMap := Unreduced.relativeProject C
  contractingHomotopy := Unreduced.homotopy C
  project_comp_insert := Unreduced.project_insert C
  sdr := Unreduced.boundary_comp_homotopy_add C
  normalize_eq := rfl
  normalize_idempotent := Unreduced.normalize_idempotent C
  ker_project := Unreduced.ker_project C
  ker_normalize := Unreduced.ker_normalize C
  homotopy_mem_degenerates := Unreduced.homotopy_mem_degenerates
  homotopy_bidegree := fun hx => Unreduced.homotopy_mem_degree hx
  relInsert_comp_relProject := Unreduced.relativeInsert_project C
  relProject_comp_relInsert := Unreduced.relativeProject_insert C
  mkQ_eq_comp := rfl
  insert_quasiIso := Unreduced.insertHom_quasiIso C
  project_quasiIso := Unreduced.projectHom_quasiIso C
  mkQ_quasiIso := Unreduced.mkQHom_quasiIso C
  relInsert_quasiIso :=
    (Unreduced.quasiIso_of_homotopyEquiv (Unreduced.relativeInsert C)
      (Unreduced.relativeProject C) 0 (Unreduced.relativeProject_insert C)
      (by simp [Unreduced.relativeInsert_project])).1
  relProject_quasiIso :=
    (Unreduced.quasiIso_of_homotopyEquiv (Unreduced.relativeInsert C)
      (Unreduced.relativeProject C) 0 (Unreduced.relativeProject_insert C)
      (by simp [Unreduced.relativeInsert_project])).2

namespace CyclicBarNormalizationPackage

variable {C : DGCat k} (P : CyclicBarNormalizationPackage C)

/-- Linear equivalence on total cohomology from positive to unreduced cyclic chains. -/
def positiveToUnreducedH : (Hochschild.complex C).H ≃ₗ[k] (Unreduced.complex C).H :=
  LinearEquiv.ofBijective P.insertMap.mapH P.insert_quasiIso

/-- Linear equivalence on total cohomology from unreduced to positive cyclic chains. -/
def unreducedToPositiveH : (Unreduced.complex C).H ≃ₗ[k] (Hochschild.complex C).H :=
  LinearEquiv.ofBijective P.projectMap.mapH P.project_quasiIso

/-- Linear equivalence on total cohomology from unreduced to relative cyclic chains. -/
def unreducedToRelativeH : (Unreduced.complex C).H ≃ₗ[k] (Unreduced.relativeComplex C).H :=
  LinearEquiv.ofBijective P.mkQMap.mapH P.mkQ_quasiIso

/-- Linear equivalence on total cohomology from positive to relative cyclic chains. -/
def positiveToRelativeH : (Hochschild.complex C).H ≃ₗ[k] (Unreduced.relativeComplex C).H :=
  LinearEquiv.ofBijective P.relInsertMap.mapH P.relInsert_quasiIso

/-- Bidegree cohomology equivalence between positive and unreduced cyclic chains. -/
def hdegEquivUnreduced (h q : ℤ) :
    (Hochschild.complex C).Hdeg h q ≃ₗ[k] (Unreduced.complex C).Hdeg h q :=
  hdegEquivOfQuasiIso P.insertMap P.insert_quasiIso h q

/-- Bidegree cohomology equivalence between positive and relative normalized cyclic chains. -/
def hdegEquivRelative (h q : ℤ) :
    (Hochschild.complex C).Hdeg h q ≃ₗ[k] (Unreduced.relativeComplex C).Hdeg h q :=
  hdegEquivOfQuasiIso P.relInsertMap P.relInsert_quasiIso h q

/-- Bidegree cohomology equivalence between unreduced and relative normalized cyclic chains. -/
def unreducedHdegEquivRelative (h q : ℤ) :
    (Unreduced.complex C).Hdeg h q ≃ₗ[k] (Unreduced.relativeComplex C).Hdeg h q :=
  hdegEquivOfQuasiIso P.mkQMap P.mkQ_quasiIso h q

/-- On cohomology, `projectMap` is a left inverse to `insertMap`. -/
theorem project_comp_insert_mapH (ξ : (Hochschild.complex C).H) :
    P.projectMap.mapH (P.insertMap.mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp]
  exact (GComplex.Hom.mapH_congr (fun x => LinearMap.congr_fun P.project_comp_insert x) ξ).trans
    (GComplex.Hom.mapH_id _ ξ)

/-- On cohomology, `insertMap` is also a right inverse to `projectMap`. -/
theorem insert_comp_project_mapH (η : (Unreduced.complex C).H) :
    P.insertMap.mapH (P.projectMap.mapH η) = η := by
  apply P.project_quasiIso.1
  exact P.project_comp_insert_mapH (P.projectMap.mapH η)

/-- The cohomology triangle commutes: `mkQMap` equals `relInsertMap` after `projectMap`. -/
theorem mkQ_mapH_eq_relInsert_project (η : (Unreduced.complex C).H) :
    P.mkQMap.mapH η = P.relInsertMap.mapH (P.projectMap.mapH η) := by
  rw [P.mkQ_eq_comp, GComplex.Hom.mapH_comp]

/-- On positive classes, `mkQMap ∘ insertMap` agrees with `relInsertMap` on cohomology. -/
theorem mkQ_insert_mapH_eq_relInsert (ξ : (Hochschild.complex C).H) :
    P.mkQMap.mapH (P.insertMap.mapH ξ) = P.relInsertMap.mapH ξ := by
  rw [P.mkQ_mapH_eq_relInsert_project, P.project_comp_insert_mapH]

/-- The positive cyclic complex has nonnegative diagonal cohomology (`CohGE 0`). -/
theorem positive_cohGE_zero (C : DGCat k) : (Hochschild.complex C).CohGE 0 :=
  cohGE_of_deg_eq_bot (Hochschild.complex C) (fun _ _ hq => Hochschild.complex_degree_delta hq)

/-- The positive cyclic complex has nonpositive homological cohomology (`CohHLE 0`). -/
theorem positive_cohHLE_zero (C : DGCat k) : (Hochschild.complex C).CohHLE 0 :=
  cohHLE_of_deg_eq_bot (Hochschild.complex C) (fun _ _ hh => Hochschild.complex_degree_h hh)

/-- The unreduced cyclic complex has nonpositive homological cohomology (`CohHLE 0`). -/
theorem unreduced_cohHLE_zero (C : DGCat k) : (Unreduced.complex C).CohHLE 0 :=
  cohHLE_of_deg_eq_bot (Unreduced.complex C) (fun _ _ hh => Unreduced.degree_h hh)

/-- The relative normalized complex has nonnegative diagonal cohomology (`CohGE 0`). -/
theorem relative_cohGE_zero (C : DGCat k) : (Unreduced.relativeComplex C).CohGE 0 :=
  cohGE_of_deg_eq_bot (Unreduced.relativeComplex C)
    (fun _ _ hq => Unreduced.relativeComplex_degree_delta C hq)

/-- The relative normalized complex has nonpositive homological cohomology (`CohHLE 0`). -/
theorem relative_cohHLE_zero (C : DGCat k) : (Unreduced.relativeComplex C).CohHLE 0 :=
  cohHLE_of_deg_eq_bot (Unreduced.relativeComplex C)
    (fun _ _ hh => Unreduced.relativeComplex_degree_h C hh)

/-- The unreduced cyclic complex inherits `CohGE 0` through the normalization retraction. -/
theorem unreduced_cohGE_zero (P : CyclicBarNormalizationPackage C) :
    (Unreduced.complex C).CohGE 0 :=
  GComplex.CohGE.of_surjective P.insertMap P.insert_quasiIso.2 (positive_cohGE_zero C)

/-- Every closed degenerate unreduced chain bounds an explicit degenerate primitive via
the contracting homotopy. -/
theorem degenerate_cycle_primitive {x : Unreduced.Chains C}
    (hx : x ∈ Unreduced.degenerates C) (hclosed : Unreduced.boundary C x = 0) :
    P.contractingHomotopy x ∈ Unreduced.degenerates C ∧
      Unreduced.boundary C (P.contractingHomotopy x) = x := by
  refine ⟨P.homotopy_mem_degenerates x, ?_⟩
  have hnorm : Unreduced.normalize C x = 0 :=
    LinearMap.mem_ker.mp (P.ker_normalize.symm ▸ hx)
  have hsdr := LinearMap.congr_fun P.sdr x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, hclosed, map_zero, add_zero, hnorm, sub_zero] at hsdr
  exact hsdr

end CyclicBarNormalizationPackage

/-- Over a field, the positive, unreduced, and relative normalized cyclic complexes have
identical cohomology rank in every bidegree `(h, q)`. -/
theorem cyclic_ranks_eq {K : Type} [Field K] {C : DGCat K}
    (P : CyclicBarNormalizationPackage C) (h q : ℤ) :
    Module.rank K ((Hochschild.complex C).Hdeg h q) =
      Module.rank K ((Unreduced.complex C).Hdeg h q) ∧
    Module.rank K ((Hochschild.complex C).Hdeg h q) =
      Module.rank K ((Unreduced.relativeComplex C).Hdeg h q) :=
  ⟨(P.hdegEquivUnreduced h q).rank_eq, (P.hdegEquivRelative h q).rank_eq⟩

/-- Every degree-`(0, q)` positive cyclic chain is automatically a cocycle because positive
homological chain degrees vanish. -/
theorem positive_boundary_eq_zero_of_deg_zero {C : DGCat k} {q : ℤ}
    {x : Hochschild.Chains C} (hx : x ∈ Hochschild.degree C 0 q) :
    Hochschild.boundary C x = 0 := by
  have hmem : Hochschild.boundary C x ∈ Hochschild.degree C 1 q := by
    simpa using Hochschild.boundary_mem hx
  rwa [Hochschild.degree_h C (by omega), Submodule.mem_bot] at hmem

/-- Bundled length-two cyclic sign check, descended square-zero, and maximal-length
first-internal-face slot extraction (Paper X l.3980–4007). -/
theorem cyclic_boundary_identities_and_first_face {C : DGCat k} {a b c e : C.Obj}
    (g : Arrow C e a) (hg : g.weight = 0) (f : Arrow C a b) (hf : f.weight = 1)
    (f' : Arrow C b c) (hf' : f'.weight = 1) (s : Hochschild.Path C c e) :
    (Hochschild.boundary C ∘ₗ Hochschild.boundary C = 0) ∧
    (Unreduced.boundary C ∘ₗ Unreduced.boundary C = 0) ∧
    Hochschild.projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
      (Hochschild.boundary C
        (Hochschild.tensor C
          (Hochschild.cyclic C g (.cons f (by omega) (.cons f' (by omega) s))))) =
      -Hochschild.tensor C
        (Hochschild.cyclic C g (.cons (f.comp f') (by simp [hf, hf']) s)) :=
  ⟨Hochschild.boundary_sq C, Unreduced.boundary_sq C,
    Hochschild.first_internal_face g hg f hf f' hf' s⟩

/-- Length-two formal boundary formula and pre-quotient square-zero check paired with
descended square-zero on the tensor quotient. -/
theorem length_two_boundary_and_sq_zero {C : DGCat k} {a b c : C.Obj}
    (g : Arrow C c a) (f : Arrow C a b) (hf : 0 < f.weight)
    (f' : Arrow C b c) (hf' : 0 < f'.weight) :
    Hochschild.Word.boundary
        (⟨a, ⟨c, g, .cons f hf (.cons f' hf' (.nil c))⟩⟩ : Hochschild.Word C) =
      Finsupp.single ⟨b, ⟨c, g.comp f, .cons f' hf' (.nil c)⟩⟩ 1 -
        Finsupp.single
          ⟨a, ⟨c, g, .cons (f.comp f') (Nat.add_pos_left hf _) (.nil c)⟩⟩ 1 +
          Finsupp.single ⟨a, ⟨b, f'.comp g, .cons f hf (.nil b)⟩⟩ 1 ∧
    Hochschild.rawBoundary C
      (Hochschild.Word.boundary
        (⟨a, ⟨c, g, .cons f hf (.cons f' hf' (.nil c))⟩⟩ : Hochschild.Word C)) = 0 :=
  ⟨Hochschild.boundary_two g f hf f' hf', Hochschild.boundary_sq_two g f hf f' hf'⟩

/-- Functorial transport on positive cyclic cohomology preserves the identity class of
every object. -/
theorem mapHom_mapH_identityClass {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) :
    (Hochschild.mapHom F).mapH (Hochschild.identityClass C a) =
      Hochschild.identityClass D (F.obj a) := by
  change (Hochschild.complex D).cls
      (Hochschild.mapChains F (Hochschild.tensor C (Hochschild.identityWord C a))) _ = _
  refine (Hochschild.complex D).cls_congr _ _ ?_
  rw [Hochschild.mapChains_tensor, Hochschild.Word.map_identityWord]

/-- Functorial transport on positive cyclic cohomology preserves the identity dg functor. -/
theorem mapHom_id_mapH (C : DGCat k) (ξ : (Hochschild.complex C).H) :
    (Hochschild.mapHom (DGFunctor.id C)).mapH ξ = ξ := by
  refine (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) (fun x => ?_) ξ).trans
    (GComplex.Hom.mapH_id _ ξ)
  change Hochschild.mapChains (DGFunctor.id C) x = x
  rw [Hochschild.mapChains_id]
  rfl

/-- Functorial transport on positive cyclic cohomology respects dg-functor composition. -/
theorem mapHom_comp_mapH {C D E : DGCat k} (F : DGFunctor C D) (G : DGFunctor D E)
    (ξ : (Hochschild.complex C).H) :
    (Hochschild.mapHom (F.comp G)).mapH ξ =
      (Hochschild.mapHom G).mapH ((Hochschild.mapHom F).mapH ξ) := by
  rw [← GComplex.Hom.mapH_comp]
  refine GComplex.Hom.mapH_congr (fun x => ?_) ξ
  change Hochschild.mapChains (F.comp G) x =
    Hochschild.mapChains G (Hochschild.mapChains F x)
  rw [Hochschild.mapChains_comp]
  rfl

/-- Transport of a dg functor to the full unreduced cyclic complex via normalization
packages on source and target. -/
def mapUnreducedHom {C D : DGCat k} (F : DGFunctor C D)
    (PC : CyclicBarNormalizationPackage C) (PD : CyclicBarNormalizationPackage D) :
    GComplex.Hom (Unreduced.complex C) (Unreduced.complex D) :=
  PD.insertMap.comp ((Hochschild.mapHom F).comp PC.projectMap)

/-- Unreduced cyclic transport intertwines positive inclusion on the nose at chain level. -/
theorem mapUnreducedHom_insert {C D : DGCat k} (F : DGFunctor C D)
    (PC : CyclicBarNormalizationPackage C) (PD : CyclicBarNormalizationPackage D)
    (x : (Hochschild.complex C).V) :
    (mapUnreducedHom F PC PD).f (PC.insertMap.f x) =
      PD.insertMap.f ((Hochschild.mapHom F).f x) := by
  change PD.insertMap.f ((Hochschild.mapHom F).f ((PC.projectMap.f ∘ₗ PC.insertMap.f) x)) = _
  rw [PC.project_comp_insert]
  rfl

/-- Unreduced cyclic transport is a quasi-isomorphism whenever positive cyclic transport is. -/
theorem mapUnreducedHom_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (PC : CyclicBarNormalizationPackage C) (PD : CyclicBarNormalizationPackage D)
    (hF : (Hochschild.mapHom F).QuasiIso) :
    (mapUnreducedHom F PC PD).QuasiIso := by
  change Function.Bijective (PD.insertMap.comp ((Hochschild.mapHom F).comp PC.projectMap)).mapH
  rw [Unreduced.mapH_comp, Unreduced.mapH_comp]
  exact PD.insert_quasiIso.comp (hF.comp PC.project_quasiIso)

end CyclicBarNormalization

/-! ## 2. Functoriality and marking transport for `BalancedInsertion` & `Evaluation` -/

section BalancedInsertionFunctoriality

variable {k : Type} [CommRing k]

/-- Length-zero cyclic word built from any homogeneous endomorphism `g : Arrow C a a`. -/
def endoWord {C : DGCat k} {a : C.Obj} (g : Arrow C a a) : Hochschild.Word C :=
  Hochschild.cyclic C g (.nil a)

/-- The length-zero cyclic tensor of any homogeneous endomorphism is a cocycle. -/
theorem endo_closed {C : DGCat k} {a : C.Obj} (g : Arrow C a a) :
    (Hochschild.complex C).d (Hochschild.tensor C (endoWord g)) = 0 :=
  (Hochschild.boundary_tensor (endoWord g)).trans (map_zero (Hochschild.relations C).mkQ)

/-- The cohomology class in `H^{0, g.weight}` of a homogeneous endomorphism `g : Arrow C a a`. -/
def endoClass {C : DGCat k} {a : C.Obj} (g : Arrow C a a) : (Hochschild.complex C).H :=
  (Hochschild.complex C).cls (Hochschild.tensor C (endoWord g)) (endo_closed g)

/-- The endomorphism class `endoClass g` lies in bidegree `(0, g.weight)`. -/
theorem endoClass_mem_hdeg {C : DGCat k} {a : C.Obj} (g : Arrow C a a) :
    endoClass g ∈ (Hochschild.complex C).Hdeg 0 (g.weight : ℤ) := by
  refine (Hochschild.complex C).cls_mem_Hdeg (endo_closed g) ?_
  change Hochschild.tensor C (endoWord g) ∈ Hochschild.degree C 0 (g.weight : ℤ)
  simpa only [endoWord, Hochschild.cyclic, Hochschild.Word.degree, Hochschild.OpenWord.hdeg,
    Hochschild.OpenWord.weight, Hochschild.Path.length, Hochschild.Path.weight,
    Nat.cast_zero, neg_zero, add_zero] using Hochschild.tensor_mem_degree (endoWord g)

/-- For the identity arrow, `endoClass` recovers `Hochschild.identityClass`. -/
theorem endoClass_identityArrow (C : DGCat k) (a : C.Obj) :
    endoClass (Hochschild.identityArrow C a) = Hochschild.identityClass C a :=
  rfl

/-- The identity class lies in bidegree `(0, 0)`. -/
theorem identityClass_mem_hdeg (C : DGCat k) (a : C.Obj) :
    Hochschild.identityClass C a ∈ (Hochschild.complex C).Hdeg 0 0 := by
  have h := endoClass_mem_hdeg (Hochschild.identityArrow C a)
  rw [endoClass_identityArrow] at h
  exact h

/-- Functorial transport sends `endoClass g` to `endoClass (g.map F)`. -/
theorem mapHom_mapH_endoClass {C D : DGCat k} (F : DGFunctor C D) {a : C.Obj}
    (g : Arrow C a a) :
    (Hochschild.mapHom F).mapH (endoClass g) = endoClass (g.map F) := by
  change (Hochschild.complex D).cls
      (Hochschild.mapChains F (Hochschild.tensor C (endoWord g))) _ = _
  refine (Hochschild.complex D).cls_congr _ _ ?_
  rw [Hochschild.mapChains_tensor]
  rfl

/-- A strict `BalancedInsertion` evaluates `endoClass g` to the class of `T.trace a g.val`. -/
theorem balancedInsertion_mapH_endoClass {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) {a : C.Obj} (g : Arrow C a a) :
    T.chainMap.mapH (endoClass g) = V.cls (T.trace a g.val) (T.closed a g) := by
  change V.cls (T.raw (Finsupp.single (endoWord g) 1)) _ = _
  refine V.cls_congr _ _ ?_
  simp [endoWord, Hochschild.cyclic, BalancedInsertion.value]

/-- A strict `BalancedInsertion` kills every cohomology class of nonzero homological degree. -/
theorem balancedInsertion_mapH_eq_zero_of_h_ne_zero {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) {h q : ℤ} (hh : h ≠ 0) {ξ : (Hochschild.complex C).H}
    (hξ : ξ ∈ (Hochschild.complex C).Hdeg h q) :
    T.chainMap.mapH ξ = 0 := by
  obtain ⟨x, hx, hdeg, rfl⟩ := (Hochschild.complex C).exists_cls_of_mem_Hdeg hξ
  change V.cls (T.linearMap x) _ = 0
  exact (V.cls_congr _ (map_zero V.d) (T.kills_degree hh hdeg)).trans
    (map_zero (Submodule.mkQ _))

/-! ### Precomposition and postcomposition for `Evaluation` -/

/-- Pull back a general cyclic `Evaluation D V` along a dg functor `F : DGFunctor C D`. -/
def evaluationPrecompose {C D : DGCat k} {V : GComplex k} (F : DGFunctor C D)
    (E : Evaluation D V) : Evaluation C V where
  raw := E.raw ∘ₗ Hochschild.rawMap F
  multilinear _ hx := E.multilinear _ (Hochschild.rawMap_relation F hx)
  homogeneous w := by
    simp only [LinearMap.comp_apply, Hochschild.rawMap_single]
    rw [← Hochschild.Word.map_degree F w]
    exact E.homogeneous (w.map F)
  equation w := by
    simp only [LinearMap.comp_apply, Hochschild.Word.map_boundary, Hochschild.rawMap_single]
    exact E.equation (w.map F)

/-- Precomposition of an `Evaluation` agrees with precomposition of chain maps. -/
theorem evaluationPrecompose_chainMap_f {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (E : Evaluation D V) :
    (evaluationPrecompose F E).chainMap.f = E.chainMap.f ∘ₗ (Hochschild.mapHom F).f :=
  LinearMap.ext ((Hochschild.relations C).mkQ_surjective.forall.2 fun _ => rfl)

/-- On cohomology, precomposing an `Evaluation` along `F` factors through `(mapHom F).mapH`. -/
theorem evaluationPrecompose_mapH {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (E : Evaluation D V) (ξ : (Hochschild.complex C).H) :
    (evaluationPrecompose F E).chainMap.mapH ξ =
      E.chainMap.mapH ((Hochschild.mapHom F).mapH ξ) :=
  (GComplex.Hom.mapH_congr
    (fun x => LinearMap.congr_fun (evaluationPrecompose_chainMap_f F E) x) ξ).trans
    (GComplex.Hom.mapH_comp E.chainMap (Hochschild.mapHom F) ξ)

/-- Precomposing an `Evaluation` transports the identity-class evaluation along `F.obj`. -/
theorem evaluationPrecompose_mapH_identityClass {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (E : Evaluation D V) (a : C.Obj) :
    (evaluationPrecompose F E).chainMap.mapH (Hochschild.identityClass C a) =
      E.chainMap.mapH (Hochschild.identityClass D (F.obj a)) := by
  rw [evaluationPrecompose_mapH, mapHom_mapH_identityClass]

/-- Precomposition and postcomposition on `Evaluation` strictly commute at the raw level. -/
theorem evaluation_precompose_postcompose_raw {C D : DGCat k} {V W : GComplex k}
    (F : DGFunctor C D) (E : Evaluation D V) (φ : GComplex.Hom V W) :
    ((evaluationPrecompose F E).postcompose φ).raw =
      (evaluationPrecompose F (E.postcompose φ)).raw :=
  rfl

/-- Interchange law on cohomology for precomposition and postcomposition of `Evaluation`. -/
theorem evaluation_precompose_postcompose_mapH {C D : DGCat k} {V W : GComplex k}
    (F : DGFunctor C D) (E : Evaluation D V) (φ : GComplex.Hom V W)
    (ξ : (Hochschild.complex C).H) :
    ((evaluationPrecompose F E).postcompose φ).chainMap.mapH ξ =
      (evaluationPrecompose F (E.postcompose φ)).chainMap.mapH ξ := by
  rw [Evaluation.postcompose_mapH, evaluationPrecompose_mapH, evaluationPrecompose_mapH,
    Evaluation.postcompose_mapH]

/-! ### Precomposition and postcomposition for `BalancedInsertion` -/

/-- Pull back a strict `BalancedInsertion D V` along a dg functor `F : DGFunctor C D`. -/
def balancedInsertionPrecompose {C D : DGCat k} {V : GComplex k} (F : DGFunctor C D)
    (T : BalancedInsertion D V) : BalancedInsertion C V where
  trace a := T.trace (F.obj a) ∘ₗ (F.map a a).f
  closed a g := T.closed (F.obj a) (g.map F)
  homogeneous a g := T.homogeneous (F.obj a) (g.map F)
  balance a b g f := by
    change T.trace (F.obj b) ((F.map b b).f (g.comp f).val) =
      T.trace (F.obj a) ((F.map a a).f (f.comp g).val)
    have h1 : (F.map b b).f (g.comp f).val = ((g.map F).comp (f.map F)).val :=
      congrArg Arrow.val (Arrow.map_comp F g f)
    have h2 : (F.map a a).f (f.comp g).val = ((f.map F).comp (g.map F)).val :=
      congrArg Arrow.val (Arrow.map_comp F f g)
    rw [h1, h2]
    exact T.balance (F.obj a) (F.obj b) (g.map F) (f.map F)

/-- Push forward a strict `BalancedInsertion C V` along a chain map `φ : GComplex.Hom V W`. -/
def balancedInsertionPostcompose {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) : BalancedInsertion C W where
  trace a := φ.f ∘ₗ T.trace a
  closed a g := φ.map_closed (T.closed a g)
  homogeneous a g := φ.deg_le 0 g.weight (T.homogeneous a g)
  balance a b g f := congrArg φ.f (T.balance a b g f)

/-- Simultaneous functorial pullback along `F` and chain-map pushforward along `φ`. -/
def balancedInsertionTransport {C D : DGCat k} {V W : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) (φ : GComplex.Hom V W) :
    BalancedInsertion C W :=
  balancedInsertionPostcompose (balancedInsertionPrecompose F T) φ

/-- Precomposition on `BalancedInsertion` agrees with `evaluationPrecompose` on raw chains. -/
theorem balancedInsertionPrecompose_raw {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) :
    (balancedInsertionPrecompose F T).raw = (evaluationPrecompose F T.evaluation).raw := by
  refine Finsupp.lhom_ext fun w r => ?_
  rw [← Finsupp.smul_single_one w r]
  simp only [map_smul, LinearMap.comp_apply, BalancedInsertion.raw_single, one_smul,
    evaluationPrecompose, BalancedInsertion.evaluation, Hochschild.rawMap_single]
  congr 1
  rcases w with ⟨a, b, g, p⟩
  cases p <;> rfl

/-- Postcomposition on `BalancedInsertion` agrees with `Evaluation.postcompose` on raw chains. -/
theorem balancedInsertionPostcompose_raw {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) :
    (balancedInsertionPostcompose T φ).raw = (T.evaluation.postcompose φ).raw := by
  refine Finsupp.lhom_ext fun w r => ?_
  rw [← Finsupp.smul_single_one w r]
  simp only [map_smul, LinearMap.comp_apply, BalancedInsertion.raw_single, one_smul,
    Evaluation.postcompose, BalancedInsertion.evaluation]
  congr 1
  rcases w with ⟨a, b, g, p⟩
  cases p with
  | nil => rfl
  | cons _ _ _ => exact (map_zero φ.f).symm

/-- Precomposition of `BalancedInsertion` factors on chain maps through `Hochschild.mapHom F`. -/
theorem balancedInsertionPrecompose_chainMap_f {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) :
    (balancedInsertionPrecompose F T).chainMap.f = T.chainMap.f ∘ₗ (Hochschild.mapHom F).f := by
  refine LinearMap.ext ((Hochschild.relations C).mkQ_surjective.forall.2 fun x => ?_)
  exact (LinearMap.congr_fun (balancedInsertionPrecompose_raw F T) x).trans
    (LinearMap.congr_fun (evaluationPrecompose_chainMap_f F T.evaluation)
      ((Hochschild.relations C).mkQ x))

/-- Postcomposition of `BalancedInsertion` factors on chain maps through `φ`. -/
theorem balancedInsertionPostcompose_chainMap_f {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) :
    (balancedInsertionPostcompose T φ).chainMap.f = φ.f ∘ₗ T.chainMap.f := by
  refine LinearMap.ext ((Hochschild.relations C).mkQ_surjective.forall.2 fun x => ?_)
  exact (LinearMap.congr_fun (balancedInsertionPostcompose_raw T φ) x).trans
    (LinearMap.congr_fun (T.evaluation.postcompose_chainMap_f φ)
      ((Hochschild.relations C).mkQ x))

/-- On cohomology, precomposition of `BalancedInsertion` factors through `(mapHom F).mapH`. -/
theorem balancedInsertionPrecompose_mapH {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) (ξ : (Hochschild.complex C).H) :
    (balancedInsertionPrecompose F T).chainMap.mapH ξ =
      T.chainMap.mapH ((Hochschild.mapHom F).mapH ξ) :=
  (GComplex.Hom.mapH_congr
    (fun x => LinearMap.congr_fun (balancedInsertionPrecompose_chainMap_f F T) x) ξ).trans
    (GComplex.Hom.mapH_comp T.chainMap (Hochschild.mapHom F) ξ)

/-- On cohomology, postcomposition of `BalancedInsertion` factors through `φ.mapH`. -/
theorem balancedInsertionPostcompose_mapH {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) (ξ : (Hochschild.complex C).H) :
    (balancedInsertionPostcompose T φ).chainMap.mapH ξ = φ.mapH (T.chainMap.mapH ξ) :=
  (GComplex.Hom.mapH_congr
    (fun x => LinearMap.congr_fun (balancedInsertionPostcompose_chainMap_f T φ) x) ξ).trans
    (GComplex.Hom.mapH_comp φ T.chainMap ξ)

/-- Precomposition and postcomposition of `BalancedInsertion` strictly commute. -/
theorem balancedInsertion_precompose_postcompose_eq {C D : DGCat k} {V W : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) (φ : GComplex.Hom V W) :
    balancedInsertionPostcompose (balancedInsertionPrecompose F T) φ =
      balancedInsertionPrecompose F (balancedInsertionPostcompose T φ) :=
  rfl

/-- Precomposition preserves `kills_degree`: nonzero homological degrees vanish. -/
theorem balancedInsertionPrecompose_kills_degree {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) {h q : ℤ} (hh : h ≠ 0)
    {x : Hochschild.Chains C} (hx : x ∈ Hochschild.degree C h q) :
    (balancedInsertionPrecompose F T).linearMap x = 0 :=
  (balancedInsertionPrecompose F T).kills_degree hh hx

/-- Postcomposition preserves `kills_degree`: nonzero homological degrees vanish. -/
theorem balancedInsertionPostcompose_kills_degree {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) {h q : ℤ} (hh : h ≠ 0)
    {x : Hochschild.Chains C} (hx : x ∈ Hochschild.degree C h q) :
    (balancedInsertionPostcompose T φ).linearMap x = 0 :=
  (balancedInsertionPostcompose T φ).kills_degree hh hx

/-- Functorial transport of `mapH_identityClass` along `F : DGFunctor C D`. -/
theorem balancedInsertionPrecompose_mapH_identityClass {C D : DGCat k} {V : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) (a : C.Obj) :
    (balancedInsertionPrecompose F T).chainMap.mapH (Hochschild.identityClass C a) =
      V.cls (T.trace (F.obj a) (D.id (F.obj a)))
        (T.closed (F.obj a) (Hochschild.identityArrow D (F.obj a))) := by
  rw [balancedInsertionPrecompose_mapH, mapHom_mapH_identityClass, T.mapH_identityClass]

/-- Functorial transport of `mapH_identityClass` along `φ : GComplex.Hom V W`. -/
theorem balancedInsertionPostcompose_mapH_identityClass {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (φ : GComplex.Hom V W) (a : C.Obj) :
    (balancedInsertionPostcompose T φ).chainMap.mapH (Hochschild.identityClass C a) =
      W.cls (φ.f (T.trace a (C.id a)))
        (φ.map_closed (T.closed a (Hochschild.identityArrow C a))) := by
  rw [balancedInsertionPostcompose_mapH, T.mapH_identityClass]
  rfl

/-- Simultaneous marking transport along a dg functor `F` and a chain map `φ`. -/
theorem balancedInsertionTransport_mapH_identityClass_of_marking {C D : DGCat k}
    {V W : GComplex k} (F : DGFunctor C D) (T : BalancedInsertion D V)
    (φ : GComplex.Hom V W) (a : C.Obj) (insertion : W.V) (hi : W.d insertion = 0)
    (hmark : φ.f (T.trace (F.obj a) (D.id (F.obj a))) = insertion) :
    (balancedInsertionTransport F T φ).chainMap.mapH (Hochschild.identityClass C a) =
      W.cls insertion hi := by
  rw [balancedInsertionTransport, balancedInsertionPostcompose_mapH,
    balancedInsertionPrecompose_mapH_identityClass]
  exact W.cls_congr _ hi hmark

/-- Functoriality laws for `balancedInsertionPrecompose` and `balancedInsertionPostcompose`:
identities and compositions act strictly on `BalancedInsertion`. -/
theorem balancedInsertion_functor_laws {C D E : DGCat k} {U V W : GComplex k}
    (F : DGFunctor C D) (G : DGFunctor D E) (T : BalancedInsertion E U)
    (φ : GComplex.Hom U V) (ψ : GComplex.Hom V W) :
    balancedInsertionPrecompose (DGFunctor.id E) T = T ∧
    balancedInsertionPrecompose (F.comp G) T =
      balancedInsertionPrecompose F (balancedInsertionPrecompose G T) ∧
    balancedInsertionPostcompose T (GComplex.Hom.id U) = T ∧
    balancedInsertionPostcompose T (ψ.comp φ) =
      balancedInsertionPostcompose (balancedInsertionPostcompose T φ) ψ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Lift a `BalancedInsertion` to the relative normalized cyclic complex. -/
def balancedInsertionRelativeMap {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) : GComplex.Hom (Unreduced.relativeComplex C) V :=
  T.chainMap.comp (Unreduced.relativeProject C)

/-- Lift a `BalancedInsertion` to the full unreduced cyclic complex via a normalization
package. -/
def balancedInsertionUnreducedMap {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (P : CyclicBarNormalizationPackage C) :
    GComplex.Hom (Unreduced.complex C) V :=
  T.chainMap.comp P.projectMap

/-- The unreduced lift of a `BalancedInsertion` vanishes on the degenerate submodule. -/
theorem balancedInsertionUnreducedMap_degenerate {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (P : CyclicBarNormalizationPackage C)
    {x : Unreduced.Chains C} (hx : x ∈ Unreduced.degenerates C) :
    (balancedInsertionUnreducedMap T P).f x = 0 := by
  change T.chainMap.f (P.projectMap.f x) = 0
  have h0 : P.projectMap.f x = 0 := LinearMap.mem_ker.mp (P.ker_project.symm ▸ hx)
  rw [h0, map_zero]

/-- On the inserted endomorphism class, the unreduced lift recovers the exact trace class. -/
theorem balancedInsertionUnreducedMap_mapH_insert_endoClass {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (P : CyclicBarNormalizationPackage C)
    {a : C.Obj} (g : Arrow C a a) :
    (balancedInsertionUnreducedMap T P).mapH (P.insertMap.mapH (endoClass g)) =
      V.cls (T.trace a g.val) (T.closed a g) := by
  rw [balancedInsertionUnreducedMap, GComplex.Hom.mapH_comp, P.project_comp_insert_mapH,
    balancedInsertion_mapH_endoClass]

/-! ### Nonvanishing criteria for cyclic endomorphism and identity classes -/

/-- Nonvanishing criterion for any `(0, g.weight)` endomorphism class via a `BalancedInsertion`. -/
theorem endoClass_ne_zero_of_balancedInsertion {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) {a : C.Obj} (g : Arrow C a a)
    (hne : V.cls (T.trace a g.val) (T.closed a g) ≠ 0) :
    endoClass g ≠ 0 ∧ T.chainMap.mapH (endoClass g) ≠ 0 := by
  have himg : T.chainMap.mapH (endoClass g) ≠ 0 := by
    rw [balancedInsertion_mapH_endoClass]
    exact hne
  exact ⟨fun h0 => himg (by rw [h0, map_zero]), himg⟩

/-- Nonvanishing criterion for `identityClass C a` from a marked `BalancedInsertion`. -/
theorem identityClass_ne_zero_of_marking {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (a : C.Obj) (insertion : V.V) (hi : V.d insertion = 0)
    (hmark : T.trace a (C.id a) = insertion) (hne : V.cls insertion hi ≠ 0) :
    Hochschild.identityClass C a ≠ 0 ∧ T.chainMap.mapH (Hochschild.identityClass C a) ≠ 0 := by
  have himg : T.chainMap.mapH (Hochschild.identityClass C a) ≠ 0 := by
    rw [T.mapH_identityClass_of_marking a insertion hi hmark]
    exact hne
  exact ⟨fun h0 => himg (by rw [h0, map_zero]), himg⟩

/-- Transported nonvanishing: if a transported insertion evaluates an object identity to a
nonzero class in `W`, then the identity class is nonzero in both `C` and `D` and its image
is nonzero in `W`. -/
theorem identityClass_ne_zero_of_transport {C D : DGCat k} {V W : GComplex k}
    (F : DGFunctor C D) (T : BalancedInsertion D V) (φ : GComplex.Hom V W) (a : C.Obj)
    (hne : W.cls (φ.f (T.trace (F.obj a) (D.id (F.obj a))))
      (φ.map_closed (T.closed (F.obj a) (Hochschild.identityArrow D (F.obj a)))) ≠ 0) :
    Hochschild.identityClass C a ≠ 0 ∧
      Hochschild.identityClass D (F.obj a) ≠ 0 ∧
      (balancedInsertionTransport F T φ).chainMap.mapH (Hochschild.identityClass C a) ≠ 0 := by
  have himg : (balancedInsertionTransport F T φ).chainMap.mapH
      (Hochschild.identityClass C a) ≠ 0 := by
    rw [balancedInsertionTransport, balancedInsertionPostcompose_mapH,
      balancedInsertionPrecompose_mapH_identityClass]
    exact hne
  have hC : Hochschild.identityClass C a ≠ 0 := fun h0 => himg (by rw [h0, map_zero])
  have hD : Hochschild.identityClass D (F.obj a) ≠ 0 := by
    intro h0
    apply himg
    rw [balancedInsertionTransport, balancedInsertionPostcompose_mapH,
      balancedInsertionPrecompose_mapH, mapHom_mapH_identityClass, h0, map_zero, map_zero]
  exact ⟨hC, hD, himg⟩

/-- Normalized length-zero diagonal functionals already separate the identity tensors at
chain level (from `LengthZero`). -/
theorem identityTensor_ne_zero_of_lengthZero {C : DGCat k} [Nontrivial k]
    (τ : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k) (hτ : ∀ a, τ a (C.id a) = 1) (a : C.Obj) :
    Hochschild.tensor C (Hochschild.identityWord C a) ≠ 0 := by
  intro h0
  have heq : Hochschild.lengthZero τ (Hochschild.tensor C (Hochschild.identityWord C a)) = 0 := by
    rw [h0, map_zero]
  have hval : Hochschild.lengthZero τ (Hochschild.tensor C (Hochschild.identityWord C a)) =
      Finsupp.single a (1 : k) := by
    simp [Hochschild.identityWord, Hochschild.cyclic, Hochschild.lengthZeroValue,
      Hochschild.identityArrow, hτ]
  have hsingle : (Finsupp.single a (1 : k) : C.Obj →₀ k) a = 0 := by
    rw [← hval, heq]
    rfl
  simp at hsingle

end BalancedInsertionFunctoriality

/-! ## 3. Filtered first-page rank, skeletal convergence, Künneth, and survival bounds -/

section FirstPageRankAssembly

variable {k : Type} [Field k]

/-- A filtered complex `A` equipped with a finite bidegree window `bidegrees` and a uniform
finite upper bound `bound : ℕ` on the first-page total rank (Paper F Theorem 7.1,
l.≈4352–4353). -/
structure FirstPageRankPackage (A : GComplex k) where
  /-- The exhaustive increasing filtration on `A`. -/
  filtration : GComplex.Filtration A
  /-- The finite set of bidegrees over which the total rank is bounded. -/
  bidegrees : Finset (ℤ × ℤ)
  /-- The finite uniform upper bound on the first page. -/
  bound : ℕ
  /-- The total rank of stage `0` plus the first `n` layer cones is bounded by `bound`. -/
  firstPage_le : ∀ n : ℕ,
    ∑ p ∈ bidegrees, Module.rank k ((filtration.stage 0).Hdeg p.1 p.2) +
      ∑ i ∈ Finset.range n,
        ∑ p ∈ bidegrees, Module.rank k ((GComplex.cone (filtration.next i)).Hdeg p.1 p.2) ≤
      bound

namespace FirstPageRankPackage

variable {A : GComplex k} (P : FirstPageRankPackage A)

/-- Every finite skeleton satisfies the first-page total rank bound over `P.bidegrees`. -/
theorem stage_sum_rank_le (n : ℕ) :
    ∑ p ∈ P.bidegrees, Module.rank k ((P.filtration.stage n).Hdeg p.1 p.2) ≤ P.bound :=
  (P.filtration.sum_rank_stage_Hdeg_le P.bidegrees n).trans (P.firstPage_le n)

/-- The filtered colimit `A` satisfies the first-page total rank bound over `P.bidegrees`. -/
theorem total_sum_rank_le :
    ∑ p ∈ P.bidegrees, Module.rank k (A.Hdeg p.1 p.2) ≤ P.bound :=
  P.filtration.sum_rank_Hdeg_le_of_firstPage P.bidegrees P.firstPage_le

/-- Each individual bidegree `(h, q) ∈ P.bidegrees` has cohomology rank at most `P.bound`. -/
theorem bidegree_rank_le {h q : ℤ} (hp : (h, q) ∈ P.bidegrees) :
    Module.rank k (A.Hdeg h q) ≤ P.bound :=
  (Finset.single_le_sum (f := fun r : ℤ × ℤ => Module.rank k (A.Hdeg r.1 r.2))
    (fun _ _ => zero_le) hp).trans P.total_sum_rank_le

/-- Each bidegree `(h, q) ∈ P.bidegrees` is finite-dimensional over `k`. -/
theorem finiteDimensional_hdeg {h q : ℤ} (hp : (h, q) ∈ P.bidegrees) :
    FiniteDimensional k (A.Hdeg h q) :=
  Module.rank_lt_aleph0_iff.mp ((P.bidegree_rank_le hp).trans_lt Cardinal.natCast_lt_aleph0)

/-- Each bidegree `(h, q) ∈ P.bidegrees` is exhausted by a single finite stage. -/
theorem exists_stage_exhausting {h q : ℤ} (hp : (h, q) ∈ P.bidegrees) :
    ∃ n, A.Hdeg h q ≤ P.filtration.imageHdeg n h q := by
  have : FiniteDimensional k (A.Hdeg h q) := P.finiteDimensional_hdeg hp
  exact P.filtration.exists_Hdeg_le_imageHdeg

/-- Construct a single-bidegree `FirstPageRankPackage` from a first-page bound at `(h, q)`. -/
def singleton (F : GComplex.Filtration A) (h q : ℤ) (D : ℕ)
    (hD : ∀ n : ℕ, Module.rank k ((F.stage 0).Hdeg h q) +
      ∑ i ∈ Finset.range n, Module.rank k ((GComplex.cone (F.next i)).Hdeg h q) ≤ D) :
    FirstPageRankPackage A where
  filtration := F
  bidegrees := {(h, q)}
  bound := D
  firstPage_le n := by simpa using hD n

/-- Transfer the total rank bound of `P` to any complex quasi-isomorphic to `A`. -/
theorem sum_rank_le_of_quasiIso {B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    ∑ p ∈ P.bidegrees, Module.rank k (B.Hdeg p.1 p.2) ≤ P.bound := by
  have heq : ∑ p ∈ P.bidegrees, Module.rank k (B.Hdeg p.1 p.2) =
      ∑ p ∈ P.bidegrees, Module.rank k (A.Hdeg p.1 p.2) :=
    Finset.sum_congr rfl fun p _ => (rank_hdeg_eq_of_quasiIso φ hφ p.1 p.2).symm
  rw [heq]
  exact P.total_sum_rank_le

/-- Transfer the total rank bound of `P` across a joint quasi-isomorphism `A → B × C`:
the sum of total ranks of both factors is bounded by `P.bound`. -/
theorem sum_rank_add_le_of_jointlyQuasiIso {B C : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom A C)
    (hfg : GComplex.JointlyQuasiIso f g) :
    ∑ p ∈ P.bidegrees, Module.rank k (B.Hdeg p.1 p.2) +
      ∑ p ∈ P.bidegrees, Module.rank k (C.Hdeg p.1 p.2) ≤ P.bound := by
  rw [← Finset.sum_add_distrib]
  have heq : ∑ p ∈ P.bidegrees,
      (Module.rank k (B.Hdeg p.1 p.2) + Module.rank k (C.Hdeg p.1 p.2)) =
      ∑ p ∈ P.bidegrees, Module.rank k (A.Hdeg p.1 p.2) :=
    Finset.sum_congr rfl fun p _ =>
      (rank_hdeg_eq_add_of_jointlyQuasiIso f g hfg p.1 p.2).symm
  rw [heq]
  exact P.total_sum_rank_le

end FirstPageRankPackage

/-- Homological upper bounds propagate along a single cone exact sequence. -/
theorem cohHLE_of_cone {A B : GComplex k} (φ : GComplex.Hom A B) {b : ℤ}
    (hA : A.CohHLE b) (hC : (GComplex.cone φ).CohHLE b) : B.CohHLE b := by
  intro h q hh
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, hξ, rfl⟩ := GComplex.exists_mem_Hdeg_of_cone_Hdeg φ (hC h q hh) hη
  rw [hA h q hh, Submodule.mem_bot] at hξ
  rw [hξ, map_zero]
  exact Submodule.zero_mem _

/-- Homological upper bounds propagate through every stage of an exhaustive filtration and
onto its filtered colimit. -/
theorem filtration_cohHLE {A : GComplex k} (F : GComplex.Filtration A) {b : ℤ}
    (h0 : (F.stage 0).CohHLE b) (hl : ∀ n, (GComplex.cone (F.next n)).CohHLE b) :
    (∀ n, (F.stage n).CohHLE b) ∧ A.CohHLE b := by
  have hstage : ∀ n, (F.stage n).CohHLE b := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact cohHLE_of_cone (F.next n) ih (hl n)
  refine ⟨hstage, fun h q hh => ?_⟩
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨n, η, hη, rfl⟩ := F.exists_mem_imageHdeg hξ
  have hη0 : η = 0 := (Submodule.mem_bot k).mp (hstage n h q hh ▸ hη)
  rw [hη0, map_zero]
  exact Submodule.zero_mem _

/-- Under skeletal layer bounds `(cone (F.next m)).CohHLE (-(m + 1))`, once `1 - h < n + 1`
the `n`-th stage computes the exact cohomology rank of `A` in bidegree `(h, q)`, and all
later layers contribute rank `0`. -/
theorem skeletal_rank_stabilization {A : GComplex k} (F : GComplex.Filtration A)
    (hl : ∀ m : ℕ, (GComplex.cone (F.next m)).CohHLE (-((m : ℤ) + 1)))
    {n : ℕ} {h : ℤ} (hn : 1 - h < (n : ℤ) + 1) (q : ℤ) :
    Module.rank k ((F.stage n).Hdeg h q) = Module.rank k (A.Hdeg h q) ∧
      ∀ m : ℕ, n ≤ m → Module.rank k ((GComplex.cone (F.next m)).Hdeg h q) = 0 := by
  refine ⟨(F.HdegEquiv hl hn q).rank_eq, fun m hm => ?_⟩
  refine rank_hdeg_eq_zero_of_cohHLE (hl m) ?_
  omega

/-- When all filtration layers satisfy `CohGE d`, stage `0` injects into `A` on every
bidegree `(h, q)` with `h + q = d`, giving a lower rank bound on `A.Hdeg h q`. -/
theorem rank_stage_zero_le_of_layer_cohGE {A : GComplex k} (F : GComplex.Filtration A)
    {d h q : ℤ} (hl : ∀ n, (GComplex.cone (F.next n)).CohGE d) (hd : h + q = d) :
    Module.rank k ((F.stage 0).Hdeg h q) ≤ Module.rank k (A.Hdeg h q) := by
  let inclRestr : (F.stage 0).Hdeg h q →ₗ[k] A.Hdeg h q :=
    (F.incl 0).mapH.restrict fun _ hξ => (F.incl 0).mapH_mem_Hdeg hξ
  have hinj : Function.Injective inclRestr := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ he
    apply Subtype.ext
    have hval : (F.incl 0).mapH x = (F.incl 0).mapH y := congrArg Subtype.val he
    refine sub_eq_zero.mp (F.incl_zero_injective hl (x - y)
      ((F.stage 0).Hdeg_le_Hδ hd (sub_mem hx hy)) ?_)
    rw [map_sub, hval, sub_self]
  exact LinearMap.rank_le_of_injective inclRestr hinj

/-! ### Künneth bidegree nonvanishing and tensor upper bounds -/

/-- The Künneth map sends `H^{h₁, q₁}(A) ⊗ H^{h₂, q₂}(B)` into `H^{h₁ + h₂, q₁ + q₂}(A ⊗ B)`. -/
theorem kunnethMap_mem_hdeg {A B : GComplex k} {h₁ q₁ h₂ q₂ : ℤ} {x : A.H} {y : B.H}
    (hx : x ∈ A.Hdeg h₁ q₁) (hy : y ∈ B.Hdeg h₂ q₂) :
    GComplex.kunnethMap A B (x ⊗ₜ[k] y) ∈ (A.tensor B).Hdeg (h₁ + h₂) (q₁ + q₂) := by
  obtain ⟨a, ha, da, rfl⟩ := A.exists_cls_of_mem_Hdeg hx
  obtain ⟨b, hb, db, rfl⟩ := B.exists_cls_of_mem_Hdeg hy
  rw [GComplex.kunnethMap_cls A B ha hb]
  exact (A.tensor B).cls_mem_Hdeg (GComplex.tensor_closed ha hb)
    (GComplex.tmul_mem_tensorDeg A B da db rfl rfl)

/-- Over a field, the tensor product of two nonzero cohomology classes is nonzero under the
Künneth isomorphism, yielding a lower rank bound `≥ 1` in the summed bidegree. -/
theorem kunneth_nonvanishing_and_rank {A B : GComplex k} {h₁ q₁ h₂ q₂ : ℤ}
    {x : A.H} {y : B.H} (hx : x ∈ A.Hdeg h₁ q₁) (hy : y ∈ B.Hdeg h₂ q₂)
    (hxne : x ≠ 0) (hyne : y ≠ 0) :
    GComplex.kunnethMap A B (x ⊗ₜ[k] y) ≠ 0 ∧
      (1 : Cardinal) ≤ Module.rank k ((A.tensor B).Hdeg (h₁ + h₂) (q₁ + q₂)) := by
  have existsDual : ∀ {M : Type} [AddCommGroup M] [Module k M] (v : M),
      v ≠ 0 → ∃ f : M →ₗ[k] k, f v = 1 := by
    intro M _ _ v hv
    have hinj : Function.Injective (LinearMap.toSpanSingleton k M v) := by
      intro r s hrs
      have hsub : (r - s) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hrs
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
    obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton k M v).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
    exact ⟨f, by simpa using LinearMap.congr_fun hf 1⟩
  have htmul : (x ⊗ₜ[k] y : A.H ⊗[k] B.H) ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := existsDual x hxne
    obtain ⟨g, hg⟩ := existsDual y hyne
    have hfg : TensorProduct.map f g (x ⊗ₜ[k] y) = (1 : k) ⊗ₜ[k] (1 : k) := by
      rw [TensorProduct.map_tmul, hf, hg]
    have h1 : TensorProduct.lid k k (TensorProduct.map f g (x ⊗ₜ[k] y)) = 0 := by
      rw [h0, map_zero, map_zero]
    rw [hfg, TensorProduct.lid_tmul, one_smul] at h1
    exact one_ne_zero h1
  have hne : GComplex.kunnethMap A B (x ⊗ₜ[k] y) ≠ 0 := by
    intro hz
    apply htmul
    exact (GComplex.kunnethMap_bijective A B).1 (hz.trans (map_zero _).symm)
  exact ⟨hne, one_le_rank_hdeg_of_ne_zero (kunnethMap_mem_hdeg hx hy) hne⟩

/-- Combined Künneth survival and `UpperBound.CohHLE.tensor` vanishing for tensor products. -/
theorem kunneth_rank_and_upperBound {A B : GComplex k} {a b h₁ q₁ h₂ q₂ : ℤ}
    (hA : A.CohHLE a) (hB : B.CohHLE b)
    {x : A.H} {y : B.H} (hx : x ∈ A.Hdeg h₁ q₁) (hy : y ∈ B.Hdeg h₂ q₂)
    (hxne : x ≠ 0) (hyne : y ≠ 0) :
    (1 : Cardinal) ≤ Module.rank k ((A.tensor B).Hdeg (h₁ + h₂) (q₁ + q₂)) ∧
      (A.tensor B).CohHLE (a + b) ∧
      ∀ h q : ℤ, a + b < h → Module.rank k ((A.tensor B).Hdeg h q) = 0 :=
  ⟨(kunneth_nonvanishing_and_rank hx hy hxne hyne).2, hA.tensor hB,
    fun _ _ hh => rank_hdeg_eq_zero_of_cohHLE (hA.tensor hB) hh⟩

/-! ### Strict survival and sector survival lower rank bounds -/

/-- Under the hypotheses of `DGCat.survival_of_strict`, pairing with `x` is injective on
every diagonal-zero bidegree `H^{h, q}(M(F a))` (`h + q = 0`), giving a lower rank bound
on `(barTensor M L).Hdeg h q`. -/
theorem rank_le_barTensor_of_survival_of_strict {C D : DGCat k} (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (L : D.LeftModule) (a : C.Obj)
    (x : (L.obj (F.obj a)).V) (hx : (L.obj (F.obj a)).d x = 0)
    (hdeg : x ∈ (L.obj (F.obj a)).deg 0 0)
    (hL : (F.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((F.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0)
    (M : D.RightModule) (hM : M.CohGE 0) {h q : ℤ} (hd : h + q = 0) :
    Module.rank k ((M.obj (F.obj a)).Hdeg h q) ≤
      Module.rank k ((barTensor M L).Hdeg h q) := by
  have hsurv := (DGCat.survival_of_strict F hsurj hF L a x hx hdeg hL hcone).2 M hM
  let pairRestr : (M.obj (F.obj a)).Hdeg h q →ₗ[k] (barTensor M L).Hdeg h q :=
    (barPairWith M L (F.obj a) x hx hdeg).mapH.restrict fun _ hξ =>
      (barPairWith M L (F.obj a) x hx hdeg).mapH_mem_Hdeg hξ
  have hinj : Function.Injective pairRestr := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ he
    apply Subtype.ext
    have hval : (barPairWith M L (F.obj a) x hx hdeg).mapH u =
        (barPairWith M L (F.obj a) x hx hdeg).mapH v := congrArg Subtype.val he
    refine sub_eq_zero.mp (hsurv (u - v) ((M.obj (F.obj a)).Hdeg_le_Hδ hd (sub_mem hu hv)) ?_)
    rw [map_sub, hval, sub_self]
  exact LinearMap.rank_le_of_injective pairRestr hinj

/-- Under `DGCat.sector_survival`, a nonzero positive-sector class in `(M.obj c).Hdeg h q`
(`h + q = 0`) survives in `(barTensor M L).Hdeg h q` with rank `≥ 1`, while the total
bidegree rank splits additively across the two sign sectors. -/
theorem barTensor_sector_survival_rank {F' R : DGCat k} (G : DGFunctor F' R)
    (M : R.RightModule) (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj)
    (c : R.Obj) (hc : G.obj a = c) (x : (L.obj c).V) (hx : (L.obj c).d x = 0)
    (hdeg : x ∈ (L.obj c).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a (L.elemAt hc x)
      (L.elemAt_closed hc hx) (L.elemAt_deg hc hdeg))).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app c).mapH ((L.obj c).cls x hx) = 0)
    (hM : M.CohGE 0) {h q : ℤ} (hd : h + q = 0)
    {ξ : (M.obj c).H} (hξ : ξ ∈ (M.obj c).Hdeg h q)
    (hξpos : ((S.toRight false).app c).mapH ξ = 0) (hξne : ξ ≠ 0) :
    (barPairWith M L c x hx hdeg).mapH ξ ≠ 0 ∧
      (1 : Cardinal) ≤ Module.rank k ((barTensor M L).Hdeg h q) ∧
      Module.rank k ((barTensor M L).Hdeg h q) =
        Module.rank k ((barTensor (S.right true) (S.left true)).Hdeg h q) +
          Module.rank k ((barTensor (S.right false) (S.left false)).Hdeg h q) := by
  have hsurv := DGCat.sector_survival G M L S a c hc x hx hdeg hstrict hsurj hL hcone hplus hM
  have himg : (barPairWith M L c x hx hdeg).mapH ξ ≠ 0 := fun h0 =>
    hξne (hsurv.2 ξ ((M.obj c).Hdeg_le_Hδ hd hξ) hξpos h0)
  have hrank : (1 : Cardinal) ≤ Module.rank k ((barTensor M L).Hdeg h q) :=
    one_le_rank_hdeg_of_ne_zero ((barPairWith M L c x hx hdeg).mapH_mem_Hdeg hξ) himg
  obtain ⟨Φ, _, hsplit⟩ := S.barTensor_split
  exact ⟨himg, hrank, rank_hdeg_eq_add_of_jointlyQuasiIso (Φ true) (Φ false) hsplit h q⟩

end FirstPageRankAssembly

/-! ## 4. Combined cyclic-evaluation survival & rank theorem -/

section EndToEndAssembly

variable {k : Type} [Field k]

/-- **Cyclic-evaluation survival and rank bounds in bidegree `(0, q)`**:
given `T : BalancedInsertion C V` detecting a homogeneous endomorphism `g : Arrow C a a` of
weight `q := g.weight` (`hne : V.cls (T.trace a g.val) (T.closed a g) ≠ 0`) and
`P : FirstPageRankPackage V` covering `(0, q)` (`hmem`), yields simultaneous lower rank (`≥ 1`)
survival on both source and target, upper rank (`≤ P.bound`) and finite-dimensionality on the
target, and vanishing on all nonzero homological degrees of the insertion. -/
theorem cyclic_evaluation_survival_and_rank_bounds {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (P : FirstPageRankPackage V)
    {a : C.Obj} (g : Arrow C a a)
    (hmem : ((0 : ℤ), (g.weight : ℤ)) ∈ P.bidegrees)
    (hne : V.cls (T.trace a g.val) (T.closed a g) ≠ 0) :
    endoClass g ≠ 0 ∧
      T.chainMap.mapH (endoClass g) = V.cls (T.trace a g.val) (T.closed a g) ∧
      (1 : Cardinal) ≤ Module.rank k ((Hochschild.complex C).Hdeg 0 (g.weight : ℤ)) ∧
      (1 : Cardinal) ≤ Module.rank k (V.Hdeg 0 (g.weight : ℤ)) ∧
      Module.rank k (V.Hdeg 0 (g.weight : ℤ)) ≤ P.bound ∧
      (1 : Cardinal) ≤ ∑ p ∈ P.bidegrees, Module.rank k (V.Hdeg p.1 p.2) ∧
      ∑ p ∈ P.bidegrees, Module.rank k (V.Hdeg p.1 p.2) ≤ P.bound ∧
      FiniteDimensional k (V.Hdeg 0 (g.weight : ℤ)) ∧
      (∀ (h q : ℤ), h ≠ 0 → ∀ ξ ∈ (Hochschild.complex C).Hdeg h q, T.chainMap.mapH ξ = 0) := by
  have hnePair := endoClass_ne_zero_of_balancedInsertion T g hne
  have hsrc : (1 : Cardinal) ≤ Module.rank k ((Hochschild.complex C).Hdeg 0 (g.weight : ℤ)) :=
    one_le_rank_hdeg_of_ne_zero (endoClass_mem_hdeg g) hnePair.1
  have htgt : (1 : Cardinal) ≤ Module.rank k (V.Hdeg 0 (g.weight : ℤ)) :=
    one_le_rank_hdeg_of_ne_zero (T.chainMap.mapH_mem_Hdeg (endoClass_mem_hdeg g)) hnePair.2
  have hsumge : (1 : Cardinal) ≤ ∑ p ∈ P.bidegrees, Module.rank k (V.Hdeg p.1 p.2) :=
    htgt.trans (Finset.single_le_sum (f := fun q : ℤ × ℤ => Module.rank k (V.Hdeg q.1 q.2))
      (fun _ _ => zero_le) hmem)
  exact ⟨hnePair.1, balancedInsertion_mapH_endoClass T g, hsrc, htgt, P.bidegree_rank_le hmem,
    hsumge, P.total_sum_rank_le, P.finiteDimensional_hdeg hmem,
    fun _ _ hh _ hξ => balancedInsertion_mapH_eq_zero_of_h_ne_zero T hh hξ⟩

/-- **Exact rank-one rigidity in bidegree `(0, q)`**: when the first-page rank bound in
bidegree `(0, g.weight)` is `1` and a `BalancedInsertion` evaluates `g` to a nonzero class,
`V.Hdeg 0 (g.weight)` has rank exactly `1` and is spanned by `T.chainMap.mapH (endoClass g)`. -/
theorem cyclic_evaluation_rank_one_rigidity {C : DGCat k} {V : GComplex k}
    (T : BalancedInsertion C V) (F : GComplex.Filtration V)
    {a : C.Obj} (g : Arrow C a a)
    (hD : ∀ n : ℕ, Module.rank k ((F.stage 0).Hdeg 0 (g.weight : ℤ)) +
      ∑ i ∈ Finset.range n,
        Module.rank k ((GComplex.cone (F.next i)).Hdeg 0 (g.weight : ℤ)) ≤ (1 : ℕ))
    (hne : V.cls (T.trace a g.val) (T.closed a g) ≠ 0) :
    Module.rank k (V.Hdeg 0 (g.weight : ℤ)) = 1 ∧
      ∀ η ∈ V.Hdeg 0 (g.weight : ℤ), ∃ c : k, c • T.chainMap.mapH (endoClass g) = η := by
  let P := FirstPageRankPackage.singleton F 0 (g.weight : ℤ) 1 hD
  have hle : Module.rank k (V.Hdeg 0 (g.weight : ℤ)) ≤ 1 := by
    have h := P.bidegree_rank_le (h := 0) (q := (g.weight : ℤ))
      (by simp [P, FirstPageRankPackage.singleton])
    exact h.trans (by simp [P, FirstPageRankPackage.singleton])
  have hneImg := (endoClass_ne_zero_of_balancedInsertion T g hne).2
  exact rank_eq_one_and_span_of_ne_zero
    (T.chainMap.mapH_mem_Hdeg (endoClass_mem_hdeg g)) hneImg hle

/-- **Unified cyclic normalization + balanced-insertion + first-page rank theorem**:
combining `CyclicBarNormalizationPackage C`, a transported `BalancedInsertion` along
`F : DGFunctor C D` and `φ : GComplex.Hom V W`, and a `FirstPageRankPackage W` covering
`(0, g.weight)` simultaneously certifies:
- equality and `≥ 1` lower bounds on all three cyclic ranks (positive, unreduced, relative)
  of `C` in bidegree `(0, g.weight)`;
- `1 ≤ Module.rank k (W.Hdeg 0 (g.weight)) ≤ P.bound` and finite-dimensionality of
  `W.Hdeg 0 (g.weight)`;
- `CohGE 0` and `CohHLE 0` vanishing on all three cyclic complexes. -/
theorem unified_cyclic_normalization_insertion_rank_bounds {C D : DGCat k} {V W : GComplex k}
    (N : CyclicBarNormalizationPackage C) (F : DGFunctor C D)
    (T : BalancedInsertion D V) (φ : GComplex.Hom V W)
    (P : FirstPageRankPackage W) {a : C.Obj} (g : Arrow C a a)
    (hmem : ((0 : ℤ), (g.weight : ℤ)) ∈ P.bidegrees)
    (hne : W.cls (φ.f (T.trace (F.obj a) ((F.map a a).f g.val)))
      (φ.map_closed (T.closed (F.obj a) (g.map F))) ≠ 0) :
    (1 : Cardinal) ≤ Module.rank k ((Hochschild.complex C).Hdeg 0 (g.weight : ℤ)) ∧
      (1 : Cardinal) ≤ Module.rank k ((Unreduced.complex C).Hdeg 0 (g.weight : ℤ)) ∧
      (1 : Cardinal) ≤ Module.rank k ((Unreduced.relativeComplex C).Hdeg 0 (g.weight : ℤ)) ∧
      (1 : Cardinal) ≤ Module.rank k (W.Hdeg 0 (g.weight : ℤ)) ∧
      Module.rank k (W.Hdeg 0 (g.weight : ℤ)) ≤ P.bound ∧
      FiniteDimensional k (W.Hdeg 0 (g.weight : ℤ)) ∧
      (Unreduced.complex C).CohGE 0 ∧
      (Unreduced.complex C).CohHLE 0 := by
  let T' : BalancedInsertion C W := balancedInsertionTransport F T φ
  have hmain := cyclic_evaluation_survival_and_rank_bounds T' P g hmem hne
  have hranks := cyclic_ranks_eq N 0 (g.weight : ℤ)
  refine ⟨hmain.2.2.1, hranks.1 ▸ hmain.2.2.1, hranks.2 ▸ hmain.2.2.1,
    hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1,
    N.unreduced_cohGE_zero, CyclicBarNormalizationPackage.unreduced_cohHLE_zero C⟩

/-- **Identity-class specialization at bidegree `(0, 0)` with marking verification**:
under `ScalarWeightZero C`, a marked balanced insertion `T.trace a (C.id a) = insertion`
with nonvanishing class `V.cls insertion hi ≠ 0` and a first-page bound `P` covering `(0, 0)`
gives simultaneous lower (`≥ 1`) and upper (`≤ P.bound`) bounds in bidegree `(0, 0)` on the
target and all three cyclic complexes. -/
theorem identity_class_cyclic_rank_assembly {C : DGCat k} [Unreduced.ScalarWeightZero C]
    {V : GComplex k} (T : BalancedInsertion C V) (P : FirstPageRankPackage V)
    (a : C.Obj) (insertion : V.V) (hi : V.d insertion = 0)
    (hmark : T.trace a (C.id a) = insertion) (hne : V.cls insertion hi ≠ 0)
    (hmem : ((0 : ℤ), (0 : ℤ)) ∈ P.bidegrees) :
    Hochschild.identityClass C a ≠ 0 ∧
      T.chainMap.mapH (Hochschild.identityClass C a) = V.cls insertion hi ∧
      (1 : Cardinal) ≤ Module.rank k ((Hochschild.complex C).Hdeg 0 0) ∧
      (1 : Cardinal) ≤ Module.rank k ((Unreduced.complex C).Hdeg 0 0) ∧
      (1 : Cardinal) ≤ Module.rank k ((Unreduced.relativeComplex C).Hdeg 0 0) ∧
      (1 : Cardinal) ≤ Module.rank k (V.Hdeg 0 0) ∧
      Module.rank k (V.Hdeg 0 0) ≤ P.bound := by
  have hne' : V.cls (T.trace a (Hochschild.identityArrow C a).val)
      (T.closed a (Hochschild.identityArrow C a)) ≠ 0 := by
    intro h0
    apply hne
    exact (V.cls_congr (T.closed a (Hochschild.identityArrow C a)) hi hmark).symm.trans h0
  have hN := CyclicBarNormalizationPackage.standard C
  have hw : ((Hochschild.identityArrow C a).weight : ℤ) = 0 := by
    simp [Hochschild.identityArrow]
  have hmain := cyclic_evaluation_survival_and_rank_bounds T P (Hochschild.identityArrow C a)
    (hw.symm ▸ hmem) hne'
  have hranks := cyclic_ranks_eq hN 0 0
  have hsrc : (1 : Cardinal) ≤ Module.rank k ((Hochschild.complex C).Hdeg 0 0) :=
    rank_hdeg_congr (A := Hochschild.complex C) rfl hw ▸ hmain.2.2.1
  have htgt : (1 : Cardinal) ≤ Module.rank k (V.Hdeg 0 0) :=
    rank_hdeg_congr (A := V) rfl hw ▸ hmain.2.2.2.1
  have hub : Module.rank k (V.Hdeg 0 0) ≤ P.bound :=
    rank_hdeg_congr (A := V) rfl hw ▸ hmain.2.2.2.2.1
  exact ⟨hmain.1, T.mapH_identityClass_of_marking a insertion hi hmark,
    hsrc, hranks.1 ▸ hsrc, hranks.2 ▸ hsrc, htgt, hub⟩

/-- **Cyclic evaluation + Künneth + filtered upper bound**: tensoring a detected `(0, q)`
cyclic target `V` with any complex `W` carrying a nonzero class in `W.Hdeg 0 q'` produces a
surviving Künneth class in `(V.tensor W).Hdeg 0 (q + q')` with rank `≥ 1`, while preserving
first-page upper bounds on `V` and homological upper bounds on `V.tensor W`. -/
theorem cyclic_evaluation_kunneth_survival {C : DGCat k} {V W : GComplex k}
    (T : BalancedInsertion C V) (P : FirstPageRankPackage V)
    {a : C.Obj} (g : Arrow C a a)
    (hmem : ((0 : ℤ), (g.weight : ℤ)) ∈ P.bidegrees)
    (hne : V.cls (T.trace a g.val) (T.closed a g) ≠ 0)
    {bV bW q' : ℤ} (hV : V.CohHLE bV) (hW : W.CohHLE bW)
    {y : W.H} (hy : y ∈ W.Hdeg 0 q') (hyne : y ≠ 0) :
    (1 : Cardinal) ≤ Module.rank k (V.Hdeg 0 (g.weight : ℤ)) ∧
      Module.rank k (V.Hdeg 0 (g.weight : ℤ)) ≤ P.bound ∧
      GComplex.kunnethMap V W (T.chainMap.mapH (endoClass g) ⊗ₜ[k] y) ≠ 0 ∧
      (1 : Cardinal) ≤ Module.rank k ((V.tensor W).Hdeg 0 ((g.weight : ℤ) + q')) ∧
      (V.tensor W).CohHLE (bV + bW) := by
  have hmain := cyclic_evaluation_survival_and_rank_bounds T P g hmem hne
  have hneImg := (endoClass_ne_zero_of_balancedInsertion T g hne).2
  have hkun := kunneth_nonvanishing_and_rank
    (T.chainMap.mapH_mem_Hdeg (endoClass_mem_hdeg g)) hy hneImg hyne
  refine ⟨hmain.2.2.2.1, hmain.2.2.2.2.1, hkun.1, ?_, hV.tensor hW⟩
  exact rank_hdeg_congr (A := V.tensor W) (zero_add 0) rfl ▸ hkun.2

/-- **Sector-survival + first-page rank sandwich on `barTensor M L`**: when a two-sided bar
complex `barTensor M L` admits both a `SectorSplitting` survival witness at bidegree `(0, 0)`
and a `FirstPageRankPackage` covering `(0, 0)`, its `(0, 0)` cohomology rank is sandwiched
between `1` and `P.bound` and splits additively across the two sign sectors. -/
theorem barTensor_sector_survival_firstPage_sandwich {F' R : DGCat k} (G : DGFunctor F' R)
    (M : R.RightModule) (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj)
    (c : R.Obj) (hc : G.obj a = c) (x : (L.obj c).V) (hx : (L.obj c).d x = 0)
    (hdeg : x ∈ (L.obj c).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a (L.elemAt hc x)
      (L.elemAt_closed hc hx) (L.elemAt_deg hc hdeg))).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app c).mapH ((L.obj c).cls x hx) = 0)
    (hM : M.CohGE 0)
    (P : FirstPageRankPackage (barTensor M L))
    (hmem : ((0 : ℤ), (0 : ℤ)) ∈ P.bidegrees)
    {ξ : (M.obj c).H} (hξ : ξ ∈ (M.obj c).Hdeg 0 0)
    (hξpos : ((S.toRight false).app c).mapH ξ = 0) (hξne : ξ ≠ 0) :
    (1 : Cardinal) ≤ Module.rank k ((barTensor M L).Hdeg 0 0) ∧
      Module.rank k ((barTensor M L).Hdeg 0 0) ≤ P.bound ∧
      Module.rank k ((barTensor (S.right true) (S.left true)).Hdeg 0 0) +
        Module.rank k ((barTensor (S.right false) (S.left false)).Hdeg 0 0) ≤ P.bound := by
  have hs := barTensor_sector_survival_rank G M L S a c hc x hx hdeg hstrict hsurj hL hcone
    hplus hM (by omega) hξ hξpos hξne
  have hub := P.bidegree_rank_le hmem
  exact ⟨hs.2.1, hub, hs.2.2 ▸ hub⟩

end EndToEndAssembly

end ExoticS4.Homological.CyclicInsertionRankAssembly
