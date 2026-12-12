/-
Assembly of normalized cyclic trace functoriality, symmetric monoidal Eilenberg–Zilber shuffle
coherence, strict unital twisted-trace dg categories, and the cone-identity / cuff-orbit /
closed-word slide bridge (Paper F §2.4 & §3; Paper X l.4115–4127, 4413–4435, 5857–5898;
Route S K.9).
-/
module

public import ExoticS4.Lib.Strict.TraceComplex
public import ExoticS4.Lib.Strict.TraceMap
public import ExoticS4.Lib.Strict.TraceQuasiIso
public import ExoticS4.Lib.Strict.TracePushforward
public import ExoticS4.Lib.Strict.TraceAlexanderWhitney
public import ExoticS4.Lib.Strict.TraceShuffle
public import ExoticS4.Lib.Strict.TraceShuffleNormalized
public import ExoticS4.Lib.Strict.TraceShuffleCoherence
public import ExoticS4.Lib.Strict.TraceShuffleSymmetry
public import ExoticS4.Lib.Strict.TraceCategory
public import ExoticS4.Lib.Strict.TraceCategoryUnit
public import ExoticS4.Lib.Strict.TraceConeIdentity
public import ExoticS4.Lib.Strict.TraceOrbitContraction
public import ExoticS4.Lib.Strict.TraceSlide
public import ExoticS4.Lib.Strict.TraceLengthBound

/-!
# Cyclic trace, symmetric-monoidal Eilenberg–Zilber shuffle, and twisted trace dg-category assembly

This pure-library assembly unifies fifteen strict normalized-trace leaves of `ExoticS4/Lib/Strict/`
into four interoperable packages and a top-level master bridge:

1. **`NormalizedTraceFunctorialityPackage`** (`TraceComplex`, `TraceMap`, `TracePushforward`,
   `TraceQuasiIso`, `TraceLengthBound`): bridges `mapHom` and `pushHom`, establishes functoriality
   of `BalancedEval` under pushforward/pullback/postcomposition, constructs canonical `H` and
   `Hdeg h q` linear equivalences from objectwise coefficient quasi-isomorphisms, and descends
   internal-layer homological upper bounds (`CohHLE` / `Hdeg = ⊥`) across quasi-isomorphic
   normalized cyclic traces.
2. **`CyclicEilenbergZilberShufflePackage`** (`TraceAlexanderWhitney`, `TraceShuffle`,
   `TraceShuffleNormalized`, `TraceShuffleCoherence`, `TraceShuffleSymmetry`): unifies the
   strict Eilenberg–Zilber deformation retract (`ezDeformationRetract`) with strict naturality,
   associativity, left/right unitality, and Koszul braiding of `shuffle`, constructs left and
   right triple Eilenberg–Zilber deformation retracts, transfers all four monoidal coherence laws
   to `alexanderWhitney` on cohomology, builds bidegree `Hdeg` isomorphisms, and over a field
   produces the braided Künneth trace equivalence.
3. **`TwistedTraceDGCatUnitPackage`** (`TraceCategory`, `TraceCategoryUnit`): packages strict
   associativity and unitality of `twistedTrace` and `trace`, relates `twistedTraceComp` and
   `twistedTraceStack` via the Koszul sign, constructs the strict dg-functor isomorphism between
   `trace M` and `twistedTrace M (StrictSeamTwist.identity A)`, and connects Hom-complex
   cohomology and `CohHLE` bounds to internal cyclic layers.
4. **`TraceConeOrbitSlideBridge`** (`TraceConeIdentity`, `TraceOrbitContraction`, `TraceSlide`):
   transports `DiskSlide` readings, `Passage` cut boundaries, and `fusion_boundary` relations
   along arbitrary bimodule morphisms and seam pushforwards, proves that `ResidueBead` cycles
   represent `identityClass`, and transports cone identity triangles, residue-bead boundaries,
   and closed-word slides across cuff orbit contractions (`contractOrbit`).
5. **Master unifying coherence (`CyclicTraceShuffleCategoryMaster`)**: connects all four packages,
   factoring twisted-trace stacking cohomology through the Eilenberg–Zilber equivalence and
   establishing simultaneous coherence of cuff orbit contraction, external shuffles, cone
   triangles, residue beads, slides, balanced evaluations, and length bounds.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.CyclicTraceShuffleCategoryAssembly

open DGCat GComplex TensorProduct

/-! ## 1. `NormalizedTraceFunctorialityPackage` -/

section HomologicalHelpers

variable {k : Type} [CommRing k]

/-- The homogeneous cohomology projection fixes every class already lying in `A.Hdeg h q`. -/
theorem hProj_of_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨x, hx, hxdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [A.HProj_cls (h, q) x hx]
  exact A.cls_congr _ hx (A.proj_of_mem (h, q) hxdeg)

/-- Composition of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_comp {A B C : GComplex k} {f : GComplex.Hom A B} {g : GComplex.Hom B C}
    (hf : f.QuasiIso) (hg : g.QuasiIso) : (g.comp f).QuasiIso :=
  hg.comp hf

/-- Two chain maps that are inverses on cohomology are both quasi-isomorphisms. -/
theorem quasiIso_of_mapH_inv {A B : GComplex k} (f : GComplex.Hom A B) (g : GComplex.Hom B A)
    (hfg : ∀ y, f.mapH (g.mapH y) = y) (hgf : ∀ x, g.mapH (f.mapH x) = x) :
    f.QuasiIso ∧ g.QuasiIso :=
  ⟨⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩,
   ⟨Function.LeftInverse.injective hfg, Function.RightInverse.surjective hgf⟩⟩

/-- For any deformation retract `r`, `r.project.mapH` is left-inverse to `r.embed.mapH`. -/
theorem retract_project_mapH_embed {A B : GComplex k} (r : DeformationRetract A B) (ξ : B.H) :
    r.project.mapH (r.embed.mapH ξ) = ξ := by
  have hcomp : r.project.comp r.embed = GComplex.Hom.id B :=
    GComplex.Hom.ext (LinearMap.ext r.project_include)
  rw [← GComplex.Hom.mapH_comp, hcomp, GComplex.Hom.mapH_id]

/-- For any deformation retract `r`, `r.embed.mapH` is left-inverse to `r.project.mapH`. -/
theorem retract_embed_mapH_project {A B : GComplex k} (r : DeformationRetract A B) (η : A.H) :
    r.embed.mapH (r.project.mapH η) = η := by
  obtain ⟨x, hx, rfl⟩ := A.exists_cls η
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  symm
  refine A.cls_eq_of_sub_eq_d hx _ (r.homotopy x) ?_
  have hcon := r.contract x
  rw [hx, map_zero, add_zero] at hcon
  exact hcon

/-- A quasi-isomorphism directly witnesses `GComplex.QuasiIsomorphic`. -/
theorem quasiIsomorphic_of_quasiIso {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso) :
    GComplex.QuasiIsomorphic A B :=
  ⟨A, GComplex.Hom.id A, φ,
    (GComplex.Hom.id A).quasiIso_of_bijective Function.bijective_id, hφ⟩

/-- Total cohomology `k`-linear isomorphism induced by a quasi-isomorphism. -/
def hEquivOfQuasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso) :
    A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective φ.mapH hφ

@[simp] theorem hEquivOfQuasiIso_apply {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (ξ : A.H) :
    hEquivOfQuasiIso φ hφ ξ = φ.mapH ξ :=
  rfl

/-- A quasi-isomorphism preserves and reflects membership in `Hdeg h q`. -/
theorem mapH_mem_Hdeg_iff {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    {h q : ℤ} {ξ : A.H} :
    φ.mapH ξ ∈ B.Hdeg h q ↔ ξ ∈ A.Hdeg h q := by
  constructor
  · intro hmem
    have hproj : φ.mapH (A.HProj (h, q) ξ) = φ.mapH ξ := by
      rw [φ.mapH_HProj, hProj_of_mem_Hdeg B hmem]
    have heq : A.HProj (h, q) ξ = ξ := hφ.1 hproj
    rw [← heq]
    exact A.HProj_mem (h, q) ξ
  · exact φ.mapH_mem_Hdeg

/-- Every quasi-isomorphism induces a `k`-linear isomorphism on each bidegree `Hdeg h q`. -/
def hdegEquivOfQuasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (h q : ℤ) : A.Hdeg h q ≃ₗ[k] B.Hdeg h q :=
  LinearEquiv.ofBijective
    (φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ)
    ⟨fun x y hxy => Subtype.ext (hφ.1 (congrArg Subtype.val hxy)),
     fun ⟨η, hη⟩ => by
       obtain ⟨ξ, hξ⟩ := hφ.2 η
       refine ⟨⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ⟩, Subtype.ext ?_⟩
       change φ.mapH (A.HProj (h, q) ξ) = η
       rw [φ.mapH_HProj, hξ, hProj_of_mem_Hdeg B hη]⟩

@[simp] theorem hdegEquivOfQuasiIso_apply {A B : GComplex k} (φ : GComplex.Hom A B)
    (hφ : φ.QuasiIso) (h q : ℤ) (ξ : A.Hdeg h q) :
    (hdegEquivOfQuasiIso φ hφ h q ξ : B.H) = φ.mapH ξ :=
  rfl

/-- Bidegree vanishing transfers in both directions across any quasi-isomorphism. -/
theorem hdeg_eq_bot_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (h q : ℤ) :
    A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  constructor
  · intro hA
    rw [eq_bot_iff]
    intro η hη
    obtain ⟨⟨ξ, hξ⟩, hmap⟩ := (hdegEquivOfQuasiIso φ hφ h q).surjective ⟨η, hη⟩
    rw [hA, Submodule.mem_bot] at hξ
    have hval : φ.mapH ξ = η := congrArg Subtype.val hmap
    rw [Submodule.mem_bot, ← hval, hξ, map_zero]
  · intro hB
    rw [eq_bot_iff]
    intro ξ hξ
    have hη : φ.mapH ξ ∈ B.Hdeg h q := φ.mapH_mem_Hdeg hξ
    rw [hB, Submodule.mem_bot] at hη
    exact (Submodule.mem_bot k).2 (hφ.1 (hη.trans (map_zero φ.mapH).symm))

/-- Homological upper bounds `CohHLE` transfer in both directions across any quasi-isomorphism. -/
theorem cohHLE_iff_of_quasiIso {A B : GComplex k} (φ : GComplex.Hom A B) (hφ : φ.QuasiIso)
    (upper : ℤ) :
    A.CohHLE upper ↔ B.CohHLE upper :=
  ⟨fun hA h q hh => (hdeg_eq_bot_iff_of_quasiIso φ hφ h q).mp (hA h q hh),
   fun hB h q hh => (hdeg_eq_bot_iff_of_quasiIso φ hφ h q).mpr (hB h q hh)⟩

end HomologicalHelpers

section TraceFunctoriality

variable {k : Type} [CommRing k]

/-- View a strict bimodule morphism `φ : P → Q` over a fixed dg-category `C` as a pushforward
coefficient map over `DGFunctor.id C`. -/
def asPushCoefficient {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    Bimodule.Hom P ((Q.restrictSource (DGFunctor.id C)).restrictTarget (DGFunctor.id C)) where
  app a b := φ.app a b
  natural_right a b d x f := φ.natural_right a b d x f
  natural_left c d e g x := φ.natural_left c d e g x

/-- On raw bar tails, pushing along `DGFunctor.id C` agrees with `mapT false`. -/
private theorem pushBarT_asPushCoefficient {C : DGCat k} {P Q : Bimodule C C}
    (φ : Bimodule.Hom P Q) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (x : (barT (P.left a) n c).V),
      ((DGFunctor.id C).pushBarT (Trace.pushLeft (asPushCoefficient φ) a) n c).f x =
        mapT false (L := P.left a) (L' := Q.left a) (fun d => ((φ.left a).app d).f) n c x
  | 0, _, _ => rfl
  | n + 1, c, x => by
    refine LinearMap.congr_fun (GComplex.sum_ext (A := fun b =>
      (C.Hom b c).shift.tensor (barT (P.left a) n b)) fun b y => ?_) x
    refine TensorProduct.inductionOn y (fun f t => ?_) (fun u v hu hv => by
      simp only [map_add, hu, hv])
    change ((DGFunctor.id C).pushBarT (Trace.pushLeft (asPushCoefficient φ) a) (n + 1) c).f
        (barGen C (barT (P.left a) n) c b f t) =
      mapStep false (mapT false (L := P.left a) (L' := Q.left a)
        (fun d => ((φ.left a).app d).f) n) c (barGen C (barT (P.left a) n) c b f t)
    rw [DGFunctor.pushBarT_gen, mapStep_gen, spar_false]
    change barGen C (barT (Q.left a) n) c b f
        (((DGFunctor.id C).pushBarT (Trace.pushLeft (asPushCoefficient φ) a) n b).f t) =
      barGen C (barT (Q.left a) n) c b f
        (mapT false (L := P.left a) (L' := Q.left a) (fun d => ((φ.left a).app d).f) n b t)
    rw [pushBarT_asPushCoefficient φ a n b t]

/-- `Trace.pushHom` along `DGFunctor.id C` recovers `Trace.mapHom` strictly on normalized
cyclic chains. -/
theorem pushHom_asPushCoefficient {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    Trace.pushHom (asPushCoefficient φ) = Trace.mapHom φ := by
  refine GComplex.Hom.ext (LinearMap.ext ((Trace.normalize_surjective P).forall.2 fun x => ?_))
  have hraw : Trace.normalize Q (Trace.rawMap φ x) = Trace.map φ (Trace.normalize P x) :=
    LinearMap.congr_fun (Trace.normalize_rawMap φ) x
  change Trace.pushNormalized (asPushCoefficient φ) (Trace.normalize P x) =
    Trace.map φ (Trace.normalize P x)
  rw [Trace.pushNormalized_normalize, ← hraw]
  refine congrArg (Trace.normalize Q) ?_
  suffices h : (Trace.pushRaw (asPushCoefficient φ)).f = Trace.rawMap φ from
    LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := Trace.rawLayerComplex P) fun n y => ?_
  change (Trace.pushRawInternal (asPushCoefficient φ)).f
      (GComplex.sumIncl (Trace.rawLayerComplex P) n y) =
    Trace.rawMap φ (GComplex.sumIncl (Trace.rawLayerComplex P) n y)
  rw [Trace.pushRawInternal_incl, Trace.rawMap_incl]
  refine congrArg (GComplex.sumIncl (Trace.rawLayerComplex Q) n) ?_
  suffices h2 : (Trace.pushRawLayer (asPushCoefficient φ) n).f = Trace.rawLayerMap φ n from
    LinearMap.congr_fun h2 y
  refine GComplex.sum_ext (A := fun a => barT (P.left a) n a) fun a z => ?_
  change (Trace.pushRawLayer (asPushCoefficient φ) n).f
      (GComplex.sumIncl (fun a => barT (P.left a) n a) a z) =
    Trace.rawLayerMap φ n (GComplex.sumIncl (fun a => barT (P.left a) n a) a z)
  rw [Trace.pushRawLayer_incl, Trace.rawLayerMap_incl]
  exact congrArg (GComplex.sumIncl (fun a => barT (Q.left a) n a) a)
    (pushBarT_asPushCoefficient φ a n a z)

/-- `Trace.mapHom` sends a length-one cyclic generator `[sf | x]` to `[sf | φ(x)]`. -/
theorem mapHom_insertOne {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (a b : C.Obj) (f : (C.Hom b a).V) (x : (P.obj a b).V) :
    (Trace.mapHom φ).f (Trace.insertOne P a b f x) =
      Trace.insertOne Q a b f ((φ.app a b).f x) := by
  rw [← pushHom_asPushCoefficient φ, Trace.pushHom_insertOne]
  rfl

/-- `Trace.mapHom` sends a length-two cyclic generator `[sg | sf | x]` to `[sg | sf | φ(x)]`. -/
theorem mapHom_insertTwo {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (a b c : C.Obj) (f : (C.Hom b a).V) (g : (C.Hom c b).V) (x : (P.obj a c).V) :
    (Trace.mapHom φ).f (Trace.insertTwo P a b c f g x) =
      Trace.insertTwo Q a b c f g ((φ.app a c).f x) := by
  let z : Trace.RawChains P :=
    GComplex.sumIncl (Trace.rawLayerComplex P) 2
      (Trace.rawGen P 1 a b f (barGen C (P.left a).obj b c g x))
  have hraw : Trace.normalize Q (Trace.rawMap φ z) = Trace.map φ (Trace.normalize P z) :=
    LinearMap.congr_fun (Trace.normalize_rawMap φ) z
  change Trace.map φ (Trace.normalize P z) = _
  rw [← hraw]
  refine congrArg (Trace.normalize Q) ?_
  change Trace.rawMap φ (GComplex.sumIncl (Trace.rawLayerComplex P) 2
      (Trace.rawGen P 1 a b f (barGen C (P.left a).obj b c g x))) =
    GComplex.sumIncl (Trace.rawLayerComplex Q) 2
      (Trace.rawGen Q 1 a b f (barGen C (Q.left a).obj b c g ((φ.app a c).f x)))
  rw [Trace.rawMap_incl]
  refine congrArg (GComplex.sumIncl (Trace.rawLayerComplex Q) 2) ?_
  change Trace.rawLayerMap φ 2
      (GComplex.sumIncl (fun d => barT (P.left d) 2 d) a
        (barGen C (barT (P.left a) 1) a b f (barGen C (barT (P.left a) 0) b c g x))) =
    GComplex.sumIncl (fun d => barT (Q.left d) 2 d) a
      (barGen C (barT (Q.left a) 1) a b f
        (barGen C (barT (Q.left a) 0) b c g ((φ.app a c).f x)))
  rw [Trace.rawLayerMap_incl]
  refine congrArg (GComplex.sumIncl (fun d => barT (Q.left d) 2 d) a) ?_
  change mapStep false (mapStep false (fun d => ((φ.left a).app d).f)) a
      (barGen C (barT (P.left a) 1) a b f (barGen C (P.left a).obj b c g x)) = _
  erw [mapStep_gen, spar_false, mapStep_gen, spar_false]

/-- Postcompose a seam pushforward coefficient map with a strict bimodule morphism on the target. -/
def postcompPushCoefficient {C D : DGCat k} {P : Bimodule C C} {Q R : Bimodule D D}
    {F : DGFunctor C D}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q R) :
    Bimodule.Hom P ((R.restrictSource F).restrictTarget F) where
  app a b := (ψ.app (F.obj a) (F.obj b)).comp (φ.app a b)
  natural_right a b d x f :=
    (congrArg (ψ.app (F.obj a) (F.obj d)).f (φ.natural_right a b d x f)).trans
      (ψ.natural_right (F.obj a) (F.obj b) (F.obj d) ((φ.app b d).f x) ((F.map a b).f f))
  natural_left c d e g x :=
    (congrArg (ψ.app (F.obj c) (F.obj e)).f (φ.natural_left c d e g x)).trans
      (ψ.natural_left (F.obj c) (F.obj d) (F.obj e) ((F.map d e).f g) ((φ.app c d).f x))

/-- Precompose a seam pushforward coefficient map with a strict bimodule morphism on the source. -/
def precompPushCoefficient {C D : DGCat k} {P P' : Bimodule C C} {Q : Bimodule D D}
    {F : DGFunctor C D}
    (φ : Bimodule.Hom P P')
    (ψ : Bimodule.Hom P' ((Q.restrictSource F).restrictTarget F)) :
    Bimodule.Hom P ((Q.restrictSource F).restrictTarget F) :=
  ψ.comp φ

/-- Composing a trace pushforward with a target `Trace.mapHom` is a single trace pushforward. -/
theorem mapHom_comp_pushHom {C D : DGCat k} {P : Bimodule C C} {Q R : Bimodule D D}
    {F : DGFunctor C D}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q R) :
    (Trace.mapHom ψ).comp (Trace.pushHom φ) =
      Trace.pushHom (postcompPushCoefficient φ ψ) := by
  rw [← pushHom_asPushCoefficient ψ, ← Trace.pushHom_comp φ (asPushCoefficient ψ)]
  refine GComplex.Hom.ext (LinearMap.ext fun u => ?_)
  refine Trace.pushHom_eq_of_components ((DGFunctor.id D).compFunctor F) F rfl P R
    (Trace.compPushCoefficient φ (asPushCoefficient ψ)) (postcompPushCoefficient φ ψ)
    (fun _ _ _ => rfl) u

/-- Composing a trace pushforward with a source `Trace.mapHom` is a single trace pushforward. -/
theorem pushHom_comp_mapHom {C D : DGCat k} {P P' : Bimodule C C} {Q : Bimodule D D}
    {F : DGFunctor C D}
    (φ : Bimodule.Hom P P')
    (ψ : Bimodule.Hom P' ((Q.restrictSource F).restrictTarget F)) :
    (Trace.pushHom ψ).comp (Trace.mapHom φ) =
      Trace.pushHom (precompPushCoefficient φ ψ) := by
  rw [← pushHom_asPushCoefficient φ, ← Trace.pushHom_comp (asPushCoefficient φ) ψ]
  refine GComplex.Hom.ext (LinearMap.ext fun u => ?_)
  refine Trace.pushHom_eq_of_components (F.compFunctor (DGFunctor.id C)) F rfl P Q
    (Trace.compPushCoefficient (asPushCoefficient φ) ψ) (precompPushCoefficient φ ψ)
    (fun _ _ _ => rfl) u

/-- Cyclic balance transports along any normalized trace pushforward `Trace.pushHom φ`. -/
theorem pushHom_cls_actL_eq_cls_actR {C D : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {F : DGFunctor C D} (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂)
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    (Trace.pushHom φ).mapH
        ((Trace.complex P).cls (Trace.insertZero P a ((P.left a).actL b a f x))
          (Trace.d_actL_closed P a b hdf hdx)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        (Trace.pushHom φ).mapH
          ((Trace.complex P).cls (Trace.insertZero P b ((P.right b).actR b a x f))
            (Trace.d_actR_closed P a b hdf hdx)) := by
  rw [Trace.cls_actL_eq_cls_actR P a b hf hx hdf hdx, map_zsmul]

/-- Pull back a strictly balanced evaluation along a seam functor and coefficient map. -/
def pullbackBalancedEvalPush {C D : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {V : GComplex k} {F : DGFunctor C D}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (E : Trace.BalancedEval Q V) : Trace.BalancedEval P V where
  app a := (E.app (F.obj a)).comp (φ.app a a)
  balance a b {h₁ q₁ h₂ q₂ f x} hf hx := by
    have hL := φ.natural_left a b a f x
    have hR := φ.natural_right b a b x f
    change (E.app (F.obj a)).f ((φ.app a a).f ((P.left a).actL b a f x)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        (E.app (F.obj b)).f ((φ.app b b).f ((P.right b).actR b a x f))
    erw [hL, hR]
    exact E.balance (F.obj a) (F.obj b) ((F.map b a).map_mem_deg hf) ((φ.app a b).map_mem_deg hx)

/-- Pull back a strictly balanced evaluation along a strict bimodule morphism. -/
def pullbackBalancedEvalMap {C : DGCat k} {P Q : Bimodule C C} {V : GComplex k}
    (φ : Bimodule.Hom P Q) (E : Trace.BalancedEval Q V) : Trace.BalancedEval P V :=
  pullbackBalancedEvalPush (asPushCoefficient φ) E

/-- Postcompose a strictly balanced evaluation with a bigraded chain map. -/
def postcompBalancedEval {C : DGCat k} {P : Bimodule C C} {V W : GComplex k}
    (E : Trace.BalancedEval P V) (g : GComplex.Hom V W) : Trace.BalancedEval P W where
  app a := g.comp (E.app a)
  balance a b {h₁ q₁ h₂ q₂ f x} hf hx := by
    change g.f ((E.app a).f ((P.left a).actL b a f x)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) • g.f ((E.app b).f ((P.right b).actR b a x f))
    rw [E.balance a b hf hx, map_zsmul]

/-- Pulling back a balanced evaluation along a pushforward agrees strictly with precomposing
its universal chain map with `Trace.pushHom φ`. -/
theorem pullbackBalancedEvalPush_chainMap {C D : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {V : GComplex k} {F : DGFunctor C D}
    (φ : Bimodule.Hom P ((Q.restrictSource F).restrictTarget F))
    (E : Trace.BalancedEval Q V) :
    (pullbackBalancedEvalPush φ E).chainMap = E.chainMap.comp (Trace.pushHom φ) := by
  refine GComplex.Hom.ext (LinearMap.ext ((Trace.normalize_surjective P).forall.2 fun z => ?_))
  suffices h :
      (pullbackBalancedEvalPush φ E).evalLinear ∘ₗ Trace.normalize P =
        E.evalLinear ∘ₗ Trace.pushNormalized φ ∘ₗ Trace.normalize P from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := Trace.rawLayerComplex P) fun n y => ?_
  rcases n with _ | n
  · suffices h0 :
        ((pullbackBalancedEvalPush φ E).evalLinear ∘ₗ Trace.normalize P ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex P) 0) =
          (E.evalLinear ∘ₗ Trace.pushNormalized φ ∘ₗ Trace.normalize P ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex P) 0) from
      LinearMap.congr_fun h0 y
    refine GComplex.sum_ext (A := fun a => barT (P.left a) 0 a) fun a x => ?_
    have hnorm : Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
        (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x)) = Trace.insertZero P a x := by
      rw [Trace.normalize_incl, Trace.normalizeLayer_incl, Trace.insertZero_eq_sumIncl]
      rfl
    change (pullbackBalancedEvalPush φ E).evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
          (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x))) =
      E.evalLinear ((Trace.pushHom φ).f
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
          (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x))))
    rw [hnorm, Trace.pushHom_insertZero, Trace.BalancedEval.evalLinear_insertZero,
      Trace.BalancedEval.evalLinear_insertZero]
    rfl
  · change (pullbackBalancedEvalPush φ E).evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) (n + 1) y)) =
      E.evalLinear (Trace.pushNormalized φ
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) (n + 1) y)))
    rw [Trace.pushNormalized_normalize, Trace.normalize_incl]
    change (pullbackBalancedEvalPush φ E).evalLinear
        (GComplex.sumIncl (Trace.layerComplex P) (n + 1) _) =
      E.evalLinear (Trace.normalize Q
        ((Trace.pushRawInternal φ).f (GComplex.sumIncl (Trace.rawLayerComplex P) (n + 1) y)))
    rw [Trace.pushRawInternal_incl, Trace.normalize_incl,
      Trace.BalancedEval.evalLinear_incl_succ, Trace.BalancedEval.evalLinear_incl_succ]

/-- Pulling back a balanced evaluation along a bimodule morphism commutes with `Trace.mapHom`. -/
theorem pullbackBalancedEvalMap_chainMap {C : DGCat k} {P Q : Bimodule C C} {V : GComplex k}
    (φ : Bimodule.Hom P Q) (E : Trace.BalancedEval Q V) :
    (pullbackBalancedEvalMap φ E).chainMap = E.chainMap.comp (Trace.mapHom φ) := by
  rw [pullbackBalancedEvalMap, pullbackBalancedEvalPush_chainMap, pushHom_asPushCoefficient]

/-- Postcomposing a balanced evaluation with a chain map `g` commutes with `chainMap`. -/
theorem postcompBalancedEval_chainMap {C : DGCat k} {P : Bimodule C C} {V W : GComplex k}
    (E : Trace.BalancedEval P V) (g : GComplex.Hom V W) :
    (postcompBalancedEval E g).chainMap = g.comp E.chainMap := by
  refine GComplex.Hom.ext (LinearMap.ext ((Trace.normalize_surjective P).forall.2 fun z => ?_))
  suffices h :
      (postcompBalancedEval E g).evalLinear ∘ₗ Trace.normalize P =
        g.f ∘ₗ E.evalLinear ∘ₗ Trace.normalize P from
    LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := Trace.rawLayerComplex P) fun n y => ?_
  rcases n with _ | n
  · suffices h0 :
        ((postcompBalancedEval E g).evalLinear ∘ₗ Trace.normalize P ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex P) 0) =
          (g.f ∘ₗ E.evalLinear ∘ₗ Trace.normalize P ∘ₗ
            GComplex.sumIncl (Trace.rawLayerComplex P) 0) from
      LinearMap.congr_fun h0 y
    refine GComplex.sum_ext (A := fun a => barT (P.left a) 0 a) fun a x => ?_
    have hnorm : Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
        (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x)) = Trace.insertZero P a x := by
      rw [Trace.normalize_incl, Trace.normalizeLayer_incl, Trace.insertZero_eq_sumIncl]
      rfl
    change (postcompBalancedEval E g).evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
          (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x))) =
      g.f (E.evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) 0
          (GComplex.sumIncl (fun a => barT (P.left a) 0 a) a x))))
    rw [hnorm, Trace.BalancedEval.evalLinear_insertZero, Trace.BalancedEval.evalLinear_insertZero]
    rfl
  · change (postcompBalancedEval E g).evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) (n + 1) y)) =
      g.f (E.evalLinear
        (Trace.normalize P (GComplex.sumIncl (Trace.rawLayerComplex P) (n + 1) y)))
    rw [Trace.normalize_incl, Trace.BalancedEval.evalLinear_incl_succ,
      Trace.BalancedEval.evalLinear_incl_succ, map_zero]

/-- A strictly balanced evaluation maps cyclic-balance pairs to signed-equal cohomology classes. -/
theorem balancedEval_mapH_actL_eq_actR {C : DGCat k} {P : Bimodule C C} {V : GComplex k}
    (E : Trace.BalancedEval P V) (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂)
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    E.chainMap.mapH
        ((Trace.complex P).cls (Trace.insertZero P a ((P.left a).actL b a f x))
          (Trace.d_actL_closed P a b hdf hdx)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        E.chainMap.mapH
          ((Trace.complex P).cls (Trace.insertZero P b ((P.right b).actR b a x f))
            (Trace.d_actR_closed P a b hdf hdx)) := by
  rw [Trace.cls_actL_eq_cls_actR P a b hf hx hdf hdx, map_zsmul]

/-- Ring-level pushforward datum packaging a seam dg-functor and cyclic coefficient morphism. -/
structure TracePushforwardDatum {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) where
  /-- The underlying dg-functor on seam categories. -/
  functor : DGFunctor C D
  /-- Strict bimodule map into the restricted target coefficient. -/
  coeff : Bimodule.Hom P ((Q.restrictSource functor).restrictTarget functor)

namespace TracePushforwardDatum

/-- The induced chain map on normalized cyclic complexes. -/
def chainMap {C D : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    (D₀ : TracePushforwardDatum P Q) : GComplex.Hom (Trace.complex P) (Trace.complex Q) :=
  Trace.pushHom D₀.coeff

/-- Identity pushforward datum on `P`. -/
def id {C : DGCat k} (P : Bimodule C C) : TracePushforwardDatum P P where
  functor := DGFunctor.id C
  coeff := Trace.idPushCoefficient P

/-- Composite of two composable trace pushforward data. -/
def comp {C D E : DGCat k} {P : Bimodule C C} {Q : Bimodule D D} {R : Bimodule E E}
    (D₂ : TracePushforwardDatum Q R) (D₁ : TracePushforwardDatum P Q) :
    TracePushforwardDatum P R where
  functor := D₂.functor.compFunctor D₁.functor
  coeff := Trace.compPushCoefficient D₁.coeff D₂.coeff

/-- Promote a strict bimodule morphism over the same seam category to a pushforward datum. -/
def ofBimoduleHom {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) :
    TracePushforwardDatum P Q where
  functor := DGFunctor.id C
  coeff := asPushCoefficient φ

@[simp] theorem chainMap_id {C : DGCat k} (P : Bimodule C C) :
    (TracePushforwardDatum.id P).chainMap = GComplex.Hom.id (Trace.complex P) :=
  Trace.pushHom_id P

@[simp] theorem chainMap_comp {C D E : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {R : Bimodule E E} (D₂ : TracePushforwardDatum Q R) (D₁ : TracePushforwardDatum P Q) :
    (D₂.comp D₁).chainMap = D₂.chainMap.comp D₁.chainMap :=
  Trace.pushHom_comp D₁.coeff D₂.coeff

@[simp] theorem chainMap_ofBimoduleHom {C : DGCat k} {P Q : Bimodule C C}
    (φ : Bimodule.Hom P Q) :
    (TracePushforwardDatum.ofBimoduleHom φ).chainMap = Trace.mapHom φ :=
  pushHom_asPushCoefficient φ

/-- External tensor product of two pushforward data along product seam categories. -/
def boxtimes {C D C' D' : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}
    {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (D₁ : TracePushforwardDatum P P') (D₂ : TracePushforwardDatum Q Q') :
    TracePushforwardDatum (P.boxtimes Q) (P'.boxtimes Q') where
  functor := D₁.functor.tensor D₂.functor
  coeff := D₁.coeff.boxtimesAlong D₁.functor D₂.functor D₂.coeff

end TracePushforwardDatum

end TraceFunctoriality

section NormalizedTraceFunctorialityField

variable {k : Type} [Field k]

/-- Unified functoriality, quasi-isomorphism invariance, balanced-evaluation compatibility, and
internal-layer homological upper-bound descent package for normalized cyclic traces over a field
(Paper F §2.4; Paper X l.5857–5898). -/
structure NormalizedTraceFunctorialityPackage {C : DGCat k}
    (P Q : Bimodule C C) where
  /-- The underlying strict bimodule morphism on cyclic coefficients. -/
  coeff : Bimodule.Hom P Q
  /-- Objectwise quasi-isomorphism hypothesis on coefficient Hom complexes. -/
  objQuasiIso : ∀ a b : C.Obj, (coeff.app a b).QuasiIso

namespace NormalizedTraceFunctorialityPackage

variable {C : DGCat k} {P Q R : Bimodule C C}

/-- Identity package on any cyclic bimodule `P`. -/
def id (P : Bimodule C C) : NormalizedTraceFunctorialityPackage P P where
  coeff := Bimodule.Hom.id P
  objQuasiIso a b := (GComplex.Hom.id (P.obj a b)).quasiIso_of_bijective Function.bijective_id

/-- Compose two normalized-trace functoriality packages. -/
def comp (Φ₂ : NormalizedTraceFunctorialityPackage Q R)
    (Φ₁ : NormalizedTraceFunctorialityPackage P Q) :
    NormalizedTraceFunctorialityPackage P R where
  coeff := Φ₂.coeff.comp Φ₁.coeff
  objQuasiIso a b := quasiIso_comp (Φ₁.objQuasiIso a b) (Φ₂.objQuasiIso a b)

/-- Twist a functoriality package on the covariant slot by an endofunctor `T : C → C`. -/
def twist (Φ : NormalizedTraceFunctorialityPackage P Q) (T : DGFunctor C C) :
    NormalizedTraceFunctorialityPackage (P.twist T) (Q.twist T) where
  coeff :=
    { app := fun a b => Φ.coeff.app a (T.obj b)
      natural_right := fun a b d x f => Φ.coeff.natural_right a b (T.obj d) x f
      natural_left := fun c d e g x =>
        Φ.coeff.natural_left c (T.obj d) (T.obj e) ((T.map d e).f g) x }
  objQuasiIso a b := Φ.objQuasiIso a (T.obj b)

/-- The induced chain map on normalized cyclic traces. -/
def traceHom (Φ : NormalizedTraceFunctorialityPackage P Q) :
    GComplex.Hom (Trace.complex P) (Trace.complex Q) :=
  Trace.mapHom Φ.coeff

/-- As a pushforward datum over `DGFunctor.id C`. -/
def toPushforwardDatum (Φ : NormalizedTraceFunctorialityPackage P Q) :
    TracePushforwardDatum P Q :=
  TracePushforwardDatum.ofBimoduleHom Φ.coeff

@[simp] theorem traceHom_id (P : Bimodule C C) :
    (NormalizedTraceFunctorialityPackage.id P).traceHom = GComplex.Hom.id (Trace.complex P) :=
  Trace.mapHom_id

@[simp] theorem traceHom_comp (Φ₂ : NormalizedTraceFunctorialityPackage Q R)
    (Φ₁ : NormalizedTraceFunctorialityPackage P Q) :
    (Φ₂.comp Φ₁).traceHom = Φ₂.traceHom.comp Φ₁.traceHom :=
  Trace.mapHom_comp Φ₂.coeff Φ₁.coeff

/-- The induced normalized trace map is a quasi-isomorphism. -/
theorem traceQuasiIso (Φ : NormalizedTraceFunctorialityPackage P Q) :
    Φ.traceHom.QuasiIso :=
  Trace.mapHom_quasiIso Φ.coeff Φ.objQuasiIso

/-- The normalized trace complexes of `P` and `Q` are quasi-isomorphic. -/
theorem quasiIsomorphic (Φ : NormalizedTraceFunctorialityPackage P Q) :
    GComplex.QuasiIsomorphic (Trace.complex P) (Trace.complex Q) :=
  quasiIsomorphic_of_quasiIso Φ.traceQuasiIso

/-- Canonical cohomology isomorphism `(Trace.complex P).H ≃ₗ[k] (Trace.complex Q).H`. -/
def cohomologyEquiv (Φ : NormalizedTraceFunctorialityPackage P Q) :
    (Trace.complex P).H ≃ₗ[k] (Trace.complex Q).H :=
  hEquivOfQuasiIso Φ.traceHom Φ.traceQuasiIso

/-- Canonical bidegree cohomology isomorphism in every `(h, q) : ℤ × ℤ`. -/
def hdegEquiv (Φ : NormalizedTraceFunctorialityPackage P Q) (h q : ℤ) :
    (Trace.complex P).Hdeg h q ≃ₗ[k] (Trace.complex Q).Hdeg h q :=
  hdegEquivOfQuasiIso Φ.traceHom Φ.traceQuasiIso h q

/-- Bidegree vanishing of all source internal layers descends to both `P` and `Q`. -/
theorem hdeg_eq_bot_of_source_layers (Φ : NormalizedTraceFunctorialityPackage P Q)
    {h q : ℤ} (bound : ∀ n, (Trace.layerComplex P n).Hdeg h q = ⊥) :
    (Trace.complex P).Hdeg h q = ⊥ ∧ (Trace.complex Q).Hdeg h q = ⊥ := by
  have hP := Trace.hdeg_eq_bot_of_layers P bound
  exact ⟨hP, (hdeg_eq_bot_iff_of_quasiIso Φ.traceHom Φ.traceQuasiIso h q).mp hP⟩

/-- Bidegree vanishing of all target internal layers descends to both `P` and `Q`. -/
theorem hdeg_eq_bot_of_target_layers (Φ : NormalizedTraceFunctorialityPackage P Q)
    {h q : ℤ} (bound : ∀ n, (Trace.layerComplex Q n).Hdeg h q = ⊥) :
    (Trace.complex P).Hdeg h q = ⊥ ∧ (Trace.complex Q).Hdeg h q = ⊥ := by
  have hQ := Trace.hdeg_eq_bot_of_layers Q bound
  exact ⟨(hdeg_eq_bot_iff_of_quasiIso Φ.traceHom Φ.traceQuasiIso h q).mpr hQ, hQ⟩

/-- Uniform layer upper bounds on `P` descend to `CohHLE` on both `P` and `Q`. -/
theorem cohHLE_of_source_layers (Φ : NormalizedTraceFunctorialityPackage P Q)
    {upper : ℤ} (bound : ∀ n, (Trace.layerComplex P n).CohHLE upper) :
    (Trace.complex P).CohHLE upper ∧ (Trace.complex Q).CohHLE upper := by
  have hP := Trace.cohHLE_of_layer P bound
  exact ⟨hP, (cohHLE_iff_of_quasiIso Φ.traceHom Φ.traceQuasiIso upper).mp hP⟩

/-- Uniform layer upper bounds on `Q` descend to `CohHLE` on both `P` and `Q`. -/
theorem cohHLE_of_target_layers (Φ : NormalizedTraceFunctorialityPackage P Q)
    {upper : ℤ} (bound : ∀ n, (Trace.layerComplex Q n).CohHLE upper) :
    (Trace.complex P).CohHLE upper ∧ (Trace.complex Q).CohHLE upper := by
  have hQ := Trace.cohHLE_of_layer Q bound
  exact ⟨(cohHLE_iff_of_quasiIso Φ.traceHom Φ.traceQuasiIso upper).mpr hQ, hQ⟩

/-- Pullback of a strictly balanced evaluation intertwines `cohomologyEquiv`. -/
theorem balancedEval_mapH_compat (Φ : NormalizedTraceFunctorialityPackage P Q)
    {V : GComplex k} (E : Trace.BalancedEval Q V) (ξ : (Trace.complex P).H) :
    (pullbackBalancedEvalMap Φ.coeff E).chainMap.mapH ξ =
      E.chainMap.mapH (Φ.cohomologyEquiv ξ) := by
  rw [pullbackBalancedEvalMap_chainMap, GComplex.Hom.mapH_comp]
  rfl

/-- Compatibility of `cohomologyEquiv` with length-zero insertion and cyclic balance. -/
theorem cohomologyEquiv_cls_actL_eq_cls_actR (Φ : NormalizedTraceFunctorialityPackage P Q)
    (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ} {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (P.obj a b).deg h₂ q₂)
    (hdf : (C.Hom b a).d f = 0) (hdx : (P.obj a b).d x = 0) :
    Φ.cohomologyEquiv
        ((Trace.complex P).cls (Trace.insertZero P a ((P.left a).actL b a f x))
          (Trace.d_actL_closed P a b hdf hdx)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) •
        Φ.cohomologyEquiv
          ((Trace.complex P).cls (Trace.insertZero P b ((P.right b).actR b a x f))
            (Trace.d_actR_closed P a b hdf hdx)) := by
  change Φ.traceHom.mapH _ = _
  rw [Trace.cls_actL_eq_cls_actR P a b hf hx hdf hdx, map_zsmul]
  rfl

end NormalizedTraceFunctorialityPackage

end NormalizedTraceFunctorialityField

/-! ## 2. `CyclicEilenbergZilberShufflePackage` -/

section EilenbergZilberShuffle

variable {k : Type} [CommRing k]

/-- Strict chain-level section identity `alexanderWhitney ∘ shuffle = id` as a `GComplex.Hom`
equation. -/
theorem alexanderWhitney_comp_shuffle_hom {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) :
    (Trace.alexanderWhitney P Q).comp (Trace.shuffle P Q) =
      GComplex.Hom.id ((Trace.complex P).tensor (Trace.complex Q)) :=
  GComplex.Hom.ext (LinearMap.ext (Trace.alexanderWhitney_comp_shuffle P Q))

/-- On cohomology, `alexanderWhitney ∘ shuffle = id`. -/
theorem aw_mapH_comp_shuffle_mapH {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (ξ : ((Trace.complex P).tensor (Trace.complex Q)).H) :
    (Trace.alexanderWhitney P Q).mapH ((Trace.shuffle P Q).mapH ξ) = ξ :=
  retract_project_mapH_embed (Trace.ezDeformationRetract P Q) ξ

/-- On cohomology, `shuffle ∘ alexanderWhitney = id` via `ezDeformationRetract`. -/
theorem shuffle_mapH_comp_aw_mapH {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (η : (Trace.complex (P.boxtimes Q)).H) :
    (Trace.shuffle P Q).mapH ((Trace.alexanderWhitney P Q).mapH η) = η :=
  retract_embed_mapH_project (Trace.ezDeformationRetract P Q) η

/-- Left-associated triple Eilenberg–Zilber deformation retract over any commutative ring `k`. -/
def ezTripleRetractLeft {C D E : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (R : Bimodule E E) :
    DeformationRetract (Trace.complex ((P.boxtimes Q).boxtimes R))
      (((Trace.complex P).tensor (Trace.complex Q)).tensor (Trace.complex R)) :=
  (Trace.ezDeformationRetract (P.boxtimes Q) R).trans
    ((Trace.ezDeformationRetract P Q).tensor (DeformationRetract.id (Trace.complex R)))

/-- Right-associated triple Eilenberg–Zilber deformation retract over any commutative ring `k`. -/
def ezTripleRetractRight {C D E : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (R : Bimodule E E) :
    DeformationRetract (Trace.complex (P.boxtimes (Q.boxtimes R)))
      ((Trace.complex P).tensor ((Trace.complex Q).tensor (Trace.complex R))) :=
  (Trace.ezDeformationRetract P (Q.boxtimes R)).trans
    ((DeformationRetract.id (Trace.complex P)).tensor (Trace.ezDeformationRetract Q R))

/-- Strict `GComplex.Hom` equation expressing naturality of the normalized cyclic shuffle. -/
theorem shuffle_natural_hom {C D C' D' : DGCat k}
    {P : Bimodule C C} {Q : Bimodule D D} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G)) :
    (Trace.pushHom (φ.boxtimesAlong F G ψ)).comp (Trace.shuffle P Q) =
      (Trace.shuffle P' Q').comp ((Trace.pushHom φ).tensorMap (Trace.pushHom ψ)) :=
  GComplex.Hom.ext (TensorProduct.ext' fun x y => by
    change (Trace.pushHom (φ.boxtimesAlong F G ψ)).f ((Trace.shuffle P Q).f (x ⊗ₜ[k] y)) =
      (Trace.shuffle P' Q').f (((Trace.pushHom φ).tensorMap (Trace.pushHom ψ)).f (x ⊗ₜ[k] y))
    rw [GComplex.Hom.tensorMap_tmul]
    exact Trace.shuffle_natural F G φ ψ x y)

/-- Strict `GComplex.Hom` equation expressing associativity of the normalized cyclic shuffle. -/
theorem shuffle_assoc_hom {C D E : DGCat k}
    (P : Bimodule C C) (Q : Bimodule D D) (R : Bimodule E E) :
    (Trace.pushHom (P.boxtimesAssocHom Q R)).comp (ezTripleRetractLeft P Q R).embed =
      (ezTripleRetractRight P Q R).embed.comp
        (GComplex.tensorAssoc (Trace.complex P) (Trace.complex Q) (Trace.complex R)) := by
  refine GComplex.Hom.ext (TensorProduct.ext' fun xy z => ?_)
  refine TensorProduct.inductionOn xy (fun x y => ?_) (fun u v hu hv => by
    simp only [TensorProduct.add_tmul, map_add, hu, hv])
  change (Trace.pushHom (P.boxtimesAssocHom Q R)).f
      ((Trace.shuffle (P.boxtimes Q) R).f
        (((Trace.shuffle P Q).tensorMap (GComplex.Hom.id (Trace.complex R))).f
          ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) =
    (Trace.shuffle P (Q.boxtimes R)).f
      (((GComplex.Hom.id (Trace.complex P)).tensorMap (Trace.shuffle Q R)).f
        ((GComplex.tensorAssoc (Trace.complex P) (Trace.complex Q) (Trace.complex R)).f
          ((x ⊗ₜ[k] y) ⊗ₜ[k] z)))
  rw [GComplex.Hom.tensorMap_tmul]
  change (Trace.pushHom (P.boxtimesAssocHom Q R)).f
      ((Trace.shuffle (P.boxtimes Q) R).f ((Trace.shuffle P Q).f (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    (Trace.shuffle P (Q.boxtimes R)).f (x ⊗ₜ[k] (Trace.shuffle Q R).f (y ⊗ₜ[k] z))
  exact Trace.shuffle_assoc P Q R x y z

/-- Double Koszul braiding and double seam exchange recover the original cyclic shuffle. -/
theorem shuffle_braid_involutive {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) :
    ((Trace.swapSeams Q P).comp (Trace.swapSeams P Q)).comp (Trace.shuffle P Q) =
      (Trace.shuffle P Q).comp
        ((GComplex.koszulHom (Trace.complex Q) (Trace.complex P)).comp
          (GComplex.koszulHom (Trace.complex P) (Trace.complex Q))) := by
  rw [Trace.swapSeams_cancel, GComplex.koszulHom_cancel]
  exact GComplex.Hom.ext (LinearMap.ext fun _ => rfl)

/-- Cohomology naturality of the normalized cyclic Alexander–Whitney map, deduced by inverting
`shuffle_natural` on cohomology through `ezDeformationRetract`. -/
theorem alexanderWhitney_mapH_natural {C D C' D' : DGCat k}
    {P : Bimodule C C} {Q : Bimodule D D} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G))
    (η : (Trace.complex (P.boxtimes Q)).H) :
    ((Trace.pushHom φ).tensorMap (Trace.pushHom ψ)).mapH
        ((Trace.alexanderWhitney P Q).mapH η) =
      (Trace.alexanderWhitney P' Q').mapH
        ((Trace.pushHom (φ.boxtimesAlong F G ψ)).mapH η) := by
  have hsh := congrArg (fun f : GComplex.Hom _ _ => f.mapH ((Trace.alexanderWhitney P Q).mapH η))
    (shuffle_natural_hom F G φ ψ)
  simp only [GComplex.Hom.mapH_comp] at hsh
  rw [shuffle_mapH_comp_aw_mapH P Q η] at hsh
  have haw := congrArg (Trace.alexanderWhitney P' Q').mapH hsh
  rw [aw_mapH_comp_shuffle_mapH P' Q'] at haw
  exact haw.symm

/-- Cohomology coassociativity of the normalized cyclic Alexander–Whitney map. -/
theorem alexanderWhitney_mapH_assoc {C D E : DGCat k}
    (P : Bimodule C C) (Q : Bimodule D D) (R : Bimodule E E)
    (η : (Trace.complex ((P.boxtimes Q).boxtimes R)).H) :
    (GComplex.tensorAssoc (Trace.complex P) (Trace.complex Q) (Trace.complex R)).mapH
        ((ezTripleRetractLeft P Q R).project.mapH η) =
      (ezTripleRetractRight P Q R).project.mapH
        ((Trace.pushHom (P.boxtimesAssocHom Q R)).mapH η) := by
  have hsh := congrArg (fun f : GComplex.Hom _ _ =>
      f.mapH ((ezTripleRetractLeft P Q R).project.mapH η))
    (shuffle_assoc_hom P Q R)
  simp only [GComplex.Hom.mapH_comp] at hsh
  rw [retract_embed_mapH_project (ezTripleRetractLeft P Q R) η] at hsh
  have haw := congrArg (ezTripleRetractRight P Q R).project.mapH hsh
  rw [retract_project_mapH_embed (ezTripleRetractRight P Q R)] at haw
  exact haw.symm

/-- Cohomology symmetry of the normalized cyclic Alexander–Whitney map under seam exchange
and Koszul braiding. -/
theorem alexanderWhitney_mapH_braid {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (η : (Trace.complex (P.boxtimes Q)).H) :
    (GComplex.koszulHom (Trace.complex P) (Trace.complex Q)).mapH
        ((Trace.alexanderWhitney P Q).mapH η) =
      (Trace.alexanderWhitney Q P).mapH ((Trace.swapSeams P Q).mapH η) := by
  have hsh := congrArg (fun f : GComplex.Hom _ _ => f.mapH ((Trace.alexanderWhitney P Q).mapH η))
    (Trace.shuffle_braid P Q)
  simp only [GComplex.Hom.mapH_comp] at hsh
  rw [shuffle_mapH_comp_aw_mapH P Q η] at hsh
  have haw := congrArg (Trace.alexanderWhitney Q P).mapH hsh
  rw [aw_mapH_comp_shuffle_mapH Q P] at haw
  exact haw.symm

/-- Left unitality of `alexanderWhitney` on cohomology against `inlCoefficient`. -/
theorem alexanderWhitney_mapH_unitLeft {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (a : C.Obj) (x : (P.obj a a).V) (hx : x ∈ (P.obj a a).deg 0 0) (hd : (P.obj a a).d x = 0)
    (y : (Trace.complex Q).V) (hy : (Trace.complex Q).d y = 0) :
    (Trace.alexanderWhitney P Q).mapH
        ((Trace.pushHom (Trace.inlCoefficient P Q a x hx hd)).mapH ((Trace.complex Q).cls y hy)) =
      ((Trace.complex P).tensor (Trace.complex Q)).cls
        (Trace.insertZero P a x ⊗ₜ[k] y) (by
          rw [GComplex.tensor_d_tmul, Trace.complex_d_insertZero, hd, map_zero,
            TensorProduct.zero_tmul, hy, TensorProduct.tmul_zero, add_zero]) := by
  have hcl :
      ((Trace.complex P).tensor (Trace.complex Q)).d (Trace.insertZero P a x ⊗ₜ[k] y) = 0 := by
    rw [GComplex.tensor_d_tmul, Trace.complex_d_insertZero, hd, map_zero,
      TensorProduct.zero_tmul, hy, TensorProduct.tmul_zero, add_zero]
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine ((Trace.complex P).tensor (Trace.complex Q)).cls_congr _ hcl ?_
  rw [← Trace.shuffle_unitLeft P Q a x hx hd y, Trace.alexanderWhitney_comp_shuffle]

/-- Right unitality of `alexanderWhitney` on cohomology against `inrCoefficient`. -/
theorem alexanderWhitney_mapH_unitRight {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    (b : D.Obj) (y : (Q.obj b b).V) (hy : y ∈ (Q.obj b b).deg 0 0) (hd : (Q.obj b b).d y = 0)
    (x : (Trace.complex P).V) (hx : (Trace.complex P).d x = 0) :
    (Trace.alexanderWhitney P Q).mapH
        ((Trace.pushHom (Trace.inrCoefficient P Q b y hy hd)).mapH ((Trace.complex P).cls x hx)) =
      ((Trace.complex P).tensor (Trace.complex Q)).cls
        (x ⊗ₜ[k] Trace.insertZero Q b y) (by
          rw [GComplex.tensor_d_tmul, hx, TensorProduct.zero_tmul, Trace.complex_d_insertZero,
            hd, map_zero, TensorProduct.tmul_zero, add_zero]) := by
  have hcl :
      ((Trace.complex P).tensor (Trace.complex Q)).d (x ⊗ₜ[k] Trace.insertZero Q b y) = 0 := by
    rw [GComplex.tensor_d_tmul, hx, TensorProduct.zero_tmul, Trace.complex_d_insertZero,
      hd, map_zero, TensorProduct.tmul_zero, add_zero]
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine ((Trace.complex P).tensor (Trace.complex Q)).cls_congr _ hcl ?_
  rw [← Trace.shuffle_unitRight P Q b y hy hd x, Trace.alexanderWhitney_comp_shuffle]

/-- Unified symmetric-monoidal Eilenberg–Zilber shuffle package for normalized cyclic traces
over any commutative ring `k` (Route S K.9; F l.254–266, 562–576; X l.4115–4127). -/
structure CyclicEilenbergZilberShufflePackage {C D : DGCat k}
    (P : Bimodule C C) (Q : Bimodule D D) where
  /-- The strict bigraded Eilenberg–Zilber deformation retract. -/
  retract : DeformationRetract (Trace.complex (P.boxtimes Q))
    ((Trace.complex P).tensor (Trace.complex Q))
  /-- The retract's projection is the normalized cyclic Alexander–Whitney map. -/
  project_eq : retract.project = Trace.alexanderWhitney P Q
  /-- The retract's embedding is the normalized cyclic Eilenberg–Zilber shuffle. -/
  embed_eq : retract.embed = Trace.shuffle P Q
  /-- `alexanderWhitney` is a quasi-isomorphism. -/
  awQuasiIso : (Trace.alexanderWhitney P Q).QuasiIso
  /-- `shuffle` is a quasi-isomorphism. -/
  shuffleQuasiIso : (Trace.shuffle P Q).QuasiIso
  /-- Simultaneous seam exchange is a quasi-isomorphism. -/
  swapQuasiIso : (Trace.swapSeams P Q).QuasiIso

namespace CyclicEilenbergZilberShufflePackage

variable {C D : DGCat k} {P : Bimodule C C} {Q : Bimodule D D}

/-- Canonical Eilenberg–Zilber shuffle package for any pair of cyclic bimodules. -/
def ofCoefficients (P : Bimodule C C) (Q : Bimodule D D) :
    CyclicEilenbergZilberShufflePackage P Q where
  retract := Trace.ezDeformationRetract P Q
  project_eq := rfl
  embed_eq := rfl
  awQuasiIso := Trace.alexanderWhitney_quasiIso P Q
  shuffleQuasiIso := Trace.shuffle_quasiIso P Q
  swapQuasiIso := Trace.swapSeams_quasiIso P Q

/-- Swap the two seam factors in a `CyclicEilenbergZilberShufflePackage`. -/
def symm (_ : CyclicEilenbergZilberShufflePackage P Q) :
    CyclicEilenbergZilberShufflePackage Q P :=
  ofCoefficients Q P

/-- Explicit total cohomology isomorphism whose forward map is `shuffle.mapH` and inverse is
`alexanderWhitney.mapH`. -/
def cohomologyEquiv (_ : CyclicEilenbergZilberShufflePackage P Q) :
    ((Trace.complex P).tensor (Trace.complex Q)).H ≃ₗ[k] (Trace.complex (P.boxtimes Q)).H :=
  LinearEquiv.ofLinearMap (Trace.shuffle P Q).mapH (Trace.alexanderWhitney P Q).mapH
    (LinearMap.ext (shuffle_mapH_comp_aw_mapH P Q))
    (LinearMap.ext (aw_mapH_comp_shuffle_mapH P Q))

@[simp] theorem cohomologyEquiv_apply (E : CyclicEilenbergZilberShufflePackage P Q)
    (ξ : ((Trace.complex P).tensor (Trace.complex Q)).H) :
    E.cohomologyEquiv ξ = (Trace.shuffle P Q).mapH ξ :=
  rfl

@[simp] theorem cohomologyEquiv_symm_apply (E : CyclicEilenbergZilberShufflePackage P Q)
    (η : (Trace.complex (P.boxtimes Q)).H) :
    E.cohomologyEquiv.symm η = (Trace.alexanderWhitney P Q).mapH η :=
  rfl

/-- Explicit bidegree cohomology isomorphism in every `(h, q) : ℤ × ℤ`, with inverse given by
`alexanderWhitney.mapH`. -/
def hdegEquiv (_ : CyclicEilenbergZilberShufflePackage P Q) (h q : ℤ) :
    ((Trace.complex P).tensor (Trace.complex Q)).Hdeg h q ≃ₗ[k]
      (Trace.complex (P.boxtimes Q)).Hdeg h q :=
  LinearEquiv.ofLinearMap
    ((Trace.shuffle P Q).mapH.restrict fun _ hξ => (Trace.shuffle P Q).mapH_mem_Hdeg hξ)
    ((Trace.alexanderWhitney P Q).mapH.restrict fun _ hη =>
      (Trace.alexanderWhitney P Q).mapH_mem_Hdeg hη)
    (LinearMap.ext fun ⟨η, _⟩ => Subtype.ext (shuffle_mapH_comp_aw_mapH P Q η))
    (LinearMap.ext fun ⟨ξ, _⟩ => Subtype.ext (aw_mapH_comp_shuffle_mapH P Q ξ))

@[simp] theorem hdegEquiv_apply (E : CyclicEilenbergZilberShufflePackage P Q) (h q : ℤ)
    (ξ : ((Trace.complex P).tensor (Trace.complex Q)).Hdeg h q) :
    (E.hdegEquiv h q ξ : (Trace.complex (P.boxtimes Q)).H) = (Trace.shuffle P Q).mapH ξ :=
  rfl

@[simp] theorem hdegEquiv_symm_apply (E : CyclicEilenbergZilberShufflePackage P Q) (h q : ℤ)
    (η : (Trace.complex (P.boxtimes Q)).Hdeg h q) :
    (E.hdegEquiv h q).symm η =
      ⟨(Trace.alexanderWhitney P Q).mapH η, (Trace.alexanderWhitney P Q).mapH_mem_Hdeg η.prop⟩ :=
  rfl

/-- Bidegree cohomology isomorphism induced by simultaneous seam exchange `swapSeams`. -/
def swapHdegEquiv (E : CyclicEilenbergZilberShufflePackage P Q) (h q : ℤ) :
    (Trace.complex (P.boxtimes Q)).Hdeg h q ≃ₗ[k] (Trace.complex (Q.boxtimes P)).Hdeg h q :=
  hdegEquivOfQuasiIso (Trace.swapSeams P Q) E.swapQuasiIso h q

/-- The bidegree shuffle equivalence intertwines the Koszul braiding with `swapSeams`. -/
theorem braid_compat (E : CyclicEilenbergZilberShufflePackage P Q)
    (ξ : ((Trace.complex P).tensor (Trace.complex Q)).H) :
    (Trace.swapSeams P Q).mapH (E.cohomologyEquiv ξ) =
      E.symm.cohomologyEquiv
        ((GComplex.koszulHom (Trace.complex P) (Trace.complex Q)).mapH ξ) := by
  have h := congrArg (fun f : GComplex.Hom _ _ => f.mapH ξ) (Trace.shuffle_braid P Q)
  simpa only [GComplex.Hom.mapH_comp, cohomologyEquiv_apply] using h

/-- Length-zero roundtrip for `shuffle` and `alexanderWhitney`. -/
theorem insertZero_roundtrip (_ : CyclicEilenbergZilberShufflePackage P Q)
    (a : C.Obj) (b : D.Obj) (x : (P.obj a a).V) (y : (Q.obj b b).V) :
    (Trace.shuffle P Q).f (Trace.insertZero P a x ⊗ₜ[k] Trace.insertZero Q b y) =
        Trace.insertZero (P.boxtimes Q) (a, b) (x ⊗ₜ[k] y) ∧
      (Trace.alexanderWhitney P Q).f (Trace.insertZero (P.boxtimes Q) (a, b) (x ⊗ₜ[k] y)) =
        Trace.insertZero P a x ⊗ₜ[k] Trace.insertZero Q b y :=
  ⟨Trace.shuffle_insertZero P Q a b x y, Trace.alexanderWhitney_insertZero P Q a b x y⟩

/-- Homological upper bounds `CohHLE` match identically between `Trace.complex (P.boxtimes Q)`
and `(Trace.complex P).tensor (Trace.complex Q)`. -/
theorem cohHLE_iff (E : CyclicEilenbergZilberShufflePackage P Q) (upper : ℤ) :
    (Trace.complex (P.boxtimes Q)).CohHLE upper ↔
      ((Trace.complex P).tensor (Trace.complex Q)).CohHLE upper :=
  cohHLE_iff_of_quasiIso (Trace.alexanderWhitney P Q) E.awQuasiIso upper

/-- Naturality of `cohomologyEquiv` along any pair of `TracePushforwardDatum` maps. -/
theorem natural_cohomologyEquiv {C' D' : DGCat k} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (E : CyclicEilenbergZilberShufflePackage P Q)
    (E' : CyclicEilenbergZilberShufflePackage P' Q')
    (D₁ : TracePushforwardDatum P P') (D₂ : TracePushforwardDatum Q Q')
    (ξ : ((Trace.complex P).tensor (Trace.complex Q)).H) :
    (D₁.boxtimes D₂).chainMap.mapH (E.cohomologyEquiv ξ) =
      E'.cohomologyEquiv ((D₁.chainMap.tensorMap D₂.chainMap).mapH ξ) := by
  have h := congrArg (fun f : GComplex.Hom _ _ => f.mapH ξ)
    (shuffle_natural_hom D₁.functor D₂.functor D₁.coeff D₂.coeff)
  simpa only [GComplex.Hom.mapH_comp, cohomologyEquiv_apply, TracePushforwardDatum.boxtimes,
    TracePushforwardDatum.chainMap] using h

end CyclicEilenbergZilberShufflePackage

end EilenbergZilberShuffle

section EilenbergZilberKunnethField

variable {k : Type} [Field k]

/-- Over a field, the cyclic Eilenberg–Zilber shuffle combined with the Künneth theorem yields
the canonical isomorphism `(Trace.complex P).H ⊗[k] (Trace.complex Q).H ≃ₗ[k]
(Trace.complex (P.boxtimes Q)).H`. -/
def kunnethTraceEquiv {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D) :
    (Trace.complex P).H ⊗[k] (Trace.complex Q).H ≃ₗ[k] (Trace.complex (P.boxtimes Q)).H :=
  (Trace.shuffle P Q).splitKunneth (Trace.shuffle_quasiIso P Q)

/-- On pure tensors of cohomology classes, `kunnethTraceEquiv` is `shuffle` on representatives. -/
theorem kunnethTraceEquiv_tmul_cls {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    {x : (Trace.complex P).V} {y : (Trace.complex Q).V}
    (hx : (Trace.complex P).d x = 0) (hy : (Trace.complex Q).d y = 0) :
    kunnethTraceEquiv P Q ((Trace.complex P).cls x hx ⊗ₜ[k] (Trace.complex Q).cls y hy) =
      (Trace.complex (P.boxtimes Q)).cls ((Trace.shuffle P Q).f (x ⊗ₜ[k] y))
        ((Trace.shuffle P Q).map_closed (by
          rw [GComplex.tensor_d_tmul, hx, hy, TensorProduct.zero_tmul,
            TensorProduct.tmul_zero, add_zero])) :=
  ((Trace.shuffle P Q).splitKunneth_tmul (Trace.shuffle_quasiIso P Q)
    ((Trace.complex P).cls x hx) ((Trace.complex Q).cls y hy)).trans
    ((Trace.shuffle P Q).mapH₂_cls hx hy)

/-- `kunnethTraceEquiv` respects bigradings by adding homological and quantum degrees. -/
theorem kunnethTraceEquiv_mem_Hdeg {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    {h₁ q₁ h₂ q₂ : ℤ} {ξ : (Trace.complex P).H} {η : (Trace.complex Q).H}
    (hξ : ξ ∈ (Trace.complex P).Hdeg h₁ q₁) (hη : η ∈ (Trace.complex Q).Hdeg h₂ q₂) :
    kunnethTraceEquiv P Q (ξ ⊗ₜ[k] η) ∈
      (Trace.complex (P.boxtimes Q)).Hdeg (h₁ + h₂) (q₁ + q₂) :=
  (Trace.shuffle P Q).splitKunneth_mem_Hdeg (Trace.shuffle_quasiIso P Q) hξ hη

/-- Naturality of the Künneth–Eilenberg–Zilber trace isomorphism under trace pushforwards. -/
theorem kunnethTraceEquiv_natural {C D C' D' : DGCat k}
    {P : Bimodule C C} {Q : Bimodule D D} {P' : Bimodule C' C'} {Q' : Bimodule D' D'}
    (F : DGFunctor C C') (G : DGFunctor D D')
    (φ : Bimodule.Hom P ((P'.restrictSource F).restrictTarget F))
    (ψ : Bimodule.Hom Q ((Q'.restrictSource G).restrictTarget G))
    (z : (Trace.complex P).H ⊗[k] (Trace.complex Q).H) :
    (Trace.pushHom (φ.boxtimesAlong F G ψ)).mapH (kunnethTraceEquiv P Q z) =
      kunnethTraceEquiv P' Q'
        (TensorProduct.map (Trace.pushHom φ).mapH (Trace.pushHom ψ).mapH z) := by
  change (Trace.pushHom (φ.boxtimesAlong F G ψ)).mapH
      ((Trace.shuffle P Q).mapH (GComplex.kunnethMap (Trace.complex P) (Trace.complex Q) z)) =
    (Trace.shuffle P' Q').mapH (GComplex.kunnethMap (Trace.complex P') (Trace.complex Q')
      (TensorProduct.map (Trace.pushHom φ).mapH (Trace.pushHom ψ).mapH z))
  have hsh := congrArg (fun f : GComplex.Hom _ _ =>
      f.mapH (GComplex.kunnethMap (Trace.complex P) (Trace.complex Q) z))
    (shuffle_natural_hom F G φ ψ)
  simp only [GComplex.Hom.mapH_comp] at hsh
  rw [hsh]
  have hkun := LinearMap.congr_fun
    (GComplex.kunnethMap_natural (Trace.pushHom φ) (Trace.pushHom ψ)) z
  exact congrArg (Trace.shuffle P' Q').mapH hkun

/-- Braiding of the Künneth–Eilenberg–Zilber trace isomorphism on homogeneous classes. -/
theorem kunnethTraceEquiv_braid {C D : DGCat k} (P : Bimodule C C) (Q : Bimodule D D)
    {h₁ q₁ h₂ q₂ : ℤ} {ξ : (Trace.complex P).H} {η : (Trace.complex Q).H}
    (hξ : ξ ∈ (Trace.complex P).Hdeg h₁ q₁) (hη : η ∈ (Trace.complex Q).Hdeg h₂ q₂) :
    (Trace.swapSeams P Q).mapH (kunnethTraceEquiv P Q (ξ ⊗ₜ[k] η)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) • kunnethTraceEquiv Q P (η ⊗ₜ[k] ξ) := by
  change (Trace.swapSeams P Q).mapH
      ((Trace.shuffle P Q).mapH
        (GComplex.kunnethMap (Trace.complex P) (Trace.complex Q) (ξ ⊗ₜ[k] η))) = _
  have hbr := congrArg (fun f : GComplex.Hom _ _ =>
      f.mapH (GComplex.kunnethMap (Trace.complex P) (Trace.complex Q) (ξ ⊗ₜ[k] η)))
    (Trace.shuffle_braid P Q)
  simp only [GComplex.Hom.mapH_comp] at hbr
  rw [hbr, GComplex.kunnethMap_koszul hξ hη, map_zsmul]
  rfl

end EilenbergZilberKunnethField

/-! ## 3. `TwistedTraceDGCatUnitPackage` -/

section TwistedTraceCategory

variable {k : Type} [CommRing k] {A : DGBicat k}

/-- Twisted trace composition equals horizontal stacking up to the Koszul exchange sign
`(-1)^{|v||u|}` on homogeneous chains (F l.562–576; X l.5857–5864). -/
theorem twistedTraceComp_eq_stack (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist)
    {u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V}
    {v : (DGBicat.twistedTraceHom M T.toSeamTwist y z).V}
    {hu qu hv qv : ℤ}
    (hu_mem : u ∈ (DGBicat.twistedTraceHom M T.toSeamTwist x y).deg hu qu)
    (hv_mem : v ∈ (DGBicat.twistedTraceHom M T.toSeamTwist y z).deg hv qv) :
    (DGBicat.twistedTraceComp M T x y z).f (v ⊗ₜ[k] u) =
      (Int.negOnePow (hv * hu) : ℤ) •
        (DGBicat.twistedTraceStack M T x y z).f (u ⊗ₜ[k] v) :=
  (congrArg (DGBicat.twistedTraceStack M T x y z).f
      (GComplex.koszul_tmul _ _ hv_mem hu_mem)).trans
    (map_zsmul (DGBicat.twistedTraceStack M T x y z).f _ _)

/-- Earlier unit law for `twistedTraceStack`. -/
theorem twistedTraceStack_unitEarlier (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V) :
    (DGBicat.twistedTraceStack M T x x y).f (DGBicat.twistedTraceUnit M T x ⊗ₜ[k] u) = u := by
  let U := DGBicat.twistedTraceHom M T.toSeamTwist x y
  let e := DGBicat.twistedTraceUnit M T x
  suffices h : (DGBicat.twistedTraceStack M T x x y).f ∘ₗ
      TensorProduct.mk k (DGBicat.twistedTraceHom M T.toSeamTwist x x).V U.V e = LinearMap.id
    from LinearMap.congr_fun h u
  refine U.hom_ext fun h q v hv => ?_
  have hcomp := twistedTraceComp_eq_stack M T x x y (DGBicat.twistedTraceUnit_deg M T x) hv
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] at hcomp
  exact hcomp.symm.trans (DGBicat.twistedTraceComp_unitEarlier M T x y v)

/-- Later unit law for `twistedTraceStack`. -/
theorem twistedTraceStack_unitLater (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V) :
    (DGBicat.twistedTraceStack M T x y y).f (u ⊗ₜ[k] DGBicat.twistedTraceUnit M T y) = u := by
  let U := DGBicat.twistedTraceHom M T.toSeamTwist x y
  let e := DGBicat.twistedTraceUnit M T y
  suffices h : (DGBicat.twistedTraceStack M T x y y).f ∘ₗ
      (TensorProduct.mk k U.V (DGBicat.twistedTraceHom M T.toSeamTwist y y).V).flip e = LinearMap.id
    from LinearMap.congr_fun h u
  refine U.hom_ext fun h q v hv => ?_
  have hcomp := twistedTraceComp_eq_stack M T x y y hv (DGBicat.twistedTraceUnit_deg M T y)
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hcomp
  exact hcomp.symm.trans (DGBicat.twistedTraceComp_unitLater M T x y v)

/-- Strict associativity for `twistedTraceStack`, deduced from `twistedTraceComp_assoc` and
the Koszul sign relation `twistedTraceComp_eq_stack`. -/
theorem twistedTraceStack_assoc (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z w : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V)
    (v : (DGBicat.twistedTraceHom M T.toSeamTwist y z).V)
    (t : (DGBicat.twistedTraceHom M T.toSeamTwist z w).V) :
    (DGBicat.twistedTraceStack M T x z w).f
        ((DGBicat.twistedTraceStack M T x y z).f (u ⊗ₜ[k] v) ⊗ₜ[k] t) =
      (DGBicat.twistedTraceStack M T x y w).f
        (u ⊗ₜ[k] (DGBicat.twistedTraceStack M T y z w).f (v ⊗ₜ[k] t)) := by
  let U := DGBicat.twistedTraceHom M T.toSeamTwist x y
  let V := DGBicat.twistedTraceHom M T.toSeamTwist y z
  let W := DGBicat.twistedTraceHom M T.toSeamTwist z w
  let lhs := (DGBicat.twistedTraceStack M T x z w).f ∘ₗ
    TensorProduct.map (DGBicat.twistedTraceStack M T x y z).f (LinearMap.id : W.V →ₗ[k] W.V)
  let rhs := (DGBicat.twistedTraceStack M T x y w).f ∘ₗ
    TensorProduct.map (LinearMap.id : U.V →ₗ[k] U.V) (DGBicat.twistedTraceStack M T y z w).f ∘ₗ
      (GComplex.tensorAssoc U V W).f
  suffices h : lhs = rhs from LinearMap.congr_fun h ((u ⊗ₜ[k] v) ⊗ₜ[k] t)
  refine GComplex.tensor_hom_ext₃ U V W fun hu qu hv qv ht qt u' v' t' hu_m hv_m ht_m => ?_
  have hassoc := DGBicat.twistedTraceComp_assoc M T x y z w u' v' t'
  have htv : (DGBicat.twistedTraceComp M T y z w).f (t' ⊗ₜ[k] v') ∈
      (DGBicat.twistedTraceHom M T.toSeamTwist y w).deg (ht + hv) (qt + qv) :=
    (DGBicat.twistedTraceComp M T y z w).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ ht_m hv_m rfl rfl)
  have hvu : (DGBicat.twistedTraceComp M T x y z).f (v' ⊗ₜ[k] u') ∈
      (DGBicat.twistedTraceHom M T.toSeamTwist x z).deg (hv + hu) (qv + qu) :=
    (DGBicat.twistedTraceComp M T x y z).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hv_m hu_m rfl rfl)
  have htmul_zsmul : ∀ (n : ℤ) (a : U.V) (b : (DGBicat.twistedTraceHom M T.toSeamTwist y w).V),
      a ⊗ₜ[k] (n • b) = n • (a ⊗ₜ[k] b) := fun n a b =>
    map_zsmul (TensorProduct.mk k _ _ a) n b
  have hzsmul_tmul : ∀ (n : ℤ) (a : (DGBicat.twistedTraceHom M T.toSeamTwist x z).V) (b : W.V),
      (n • a) ⊗ₜ[k] b = n • (a ⊗ₜ[k] b) := fun n a b =>
    map_zsmul ((TensorProduct.mk k _ _).flip b) n a
  rw [twistedTraceComp_eq_stack M T x y w hu_m htv,
    twistedTraceComp_eq_stack M T x z w hvu ht_m,
    twistedTraceComp_eq_stack M T y z w hv_m ht_m,
    twistedTraceComp_eq_stack M T x y z hu_m hv_m,
    htmul_zsmul, hzsmul_tmul, map_zsmul, map_zsmul,
    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add] at hassoc
  have hsign : (ht + hv) * hu + ht * hv = ht * (hv + hu) + hv * hu := by ring
  rw [hsign] at hassoc
  have hsq : ∀ (u : ℤˣ) (x : (DGBicat.twistedTraceHom M T.toSeamTwist x w).V),
      (u : ℤ) • ((u : ℤ) • x) = x := fun u x => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hcancel := congrArg ((Int.negOnePow (ht * (hv + hu) + hv * hu) : ℤ) • ·) hassoc
  rw [hsq, hsq] at hcancel
  exact hcancel.symm

/-- Coefficient comparison from ordinary trace to identity-twist trace and back is the identity. -/
theorem fromIdentity_toIdentity (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) (u : (DGBicat.traceHom M x y).V) :
    (Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x y)).f
      ((Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M x y)).f u) = u := by
  let φ := DGBicat.ordinaryToIdentityCoefficient M x y
  let ψ := DGBicat.identityToOrdinaryCoefficient M x y
  have h : ψ.comp φ = Bimodule.Hom.id (M.homBimodule x.2 y.2) :=
    Bimodule.Hom.ext fun _ _ _ => rfl
  exact (LinearMap.congr_fun (congrArg GComplex.Hom.f (Trace.mapHom_comp ψ φ).symm) u).trans
    (LinearMap.congr_fun (congrArg GComplex.Hom.f
      ((congrArg Trace.mapHom h).trans (Trace.mapHom_id (P := M.homBimodule x.2 y.2)))) u)

/-- Strict dg-functor from the ordinary normalized trace category `trace M` to the identity-twist
trace category `twistedTrace M (StrictSeamTwist.identity A)`. -/
def ordinaryToIdentityFunctor (M : A.BimoduleFamily) :
    DGFunctor (DGBicat.trace M) (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A)) where
  obj x := x
  map x y := Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M x y)
  map_id x := DGBicat.toIdentity_fromIdentity M x x
    (DGBicat.twistedTraceUnit M (DGBicat.StrictSeamTwist.identity A) x)
  map_comp x y z f g := by
    change (Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M x z)).f
        ((Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x z)).f
          ((DGBicat.twistedTraceComp M (DGBicat.StrictSeamTwist.identity A) x y z).f
            (((Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M y z)).tensorMap
              (Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M x y))).f (g ⊗ₜ[k] f)))) = _
    rw [DGBicat.toIdentity_fromIdentity, GComplex.Hom.tensorMap_tmul]
    rfl

/-- Strict dg-functor from `twistedTrace M (StrictSeamTwist.identity A)` back to `trace M`. -/
def identityToOrdinaryFunctor (M : A.BimoduleFamily) :
    DGFunctor (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A)) (DGBicat.trace M) where
  obj x := x
  map x y := Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x y)
  map_id _ := rfl
  map_comp x y z f g := by
    change (Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x z)).f
        ((DGBicat.twistedTraceComp M (DGBicat.StrictSeamTwist.identity A) x y z).f
          (g ⊗ₜ[k] f)) =
      (Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x z)).f
        ((DGBicat.twistedTraceComp M (DGBicat.StrictSeamTwist.identity A) x y z).f
          (((Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M y z)).tensorMap
            (Trace.mapHom (DGBicat.ordinaryToIdentityCoefficient M x y))).f
              ((Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M y z)).f g ⊗ₜ[k]
                (Trace.mapHom (DGBicat.identityToOrdinaryCoefficient M x y)).f f)))
    rw [GComplex.Hom.tensorMap_tmul, DGBicat.toIdentity_fromIdentity,
      DGBicat.toIdentity_fromIdentity]

/-- Extensionality for dg-functors with identical object maps. -/
private theorem dgFunctor_ext {C D : DGCat k} {F G : DGFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ a b, HEq (F.map a b) (G.map a b)) : F = G := by
  cases F
  cases G
  simp only at hobj hmap
  subst hobj
  congr
  funext a b
  exact eq_of_heq (hmap a b)

/-- `identityToOrdinaryFunctor ∘ ordinaryToIdentityFunctor = id` strictly as dg-functors. -/
theorem ordinaryToIdentity_comp_identityToOrdinary (M : A.BimoduleFamily) :
    (ordinaryToIdentityFunctor M).comp (identityToOrdinaryFunctor M) =
      DGFunctor.id (DGBicat.trace M) :=
  dgFunctor_ext rfl fun x y => heq_of_eq <|
    GComplex.Hom.ext (LinearMap.ext (fromIdentity_toIdentity M x y))

/-- `ordinaryToIdentityFunctor ∘ identityToOrdinaryFunctor = id` strictly as dg-functors. -/
theorem identityToOrdinary_comp_ordinaryToIdentity (M : A.BimoduleFamily) :
    (identityToOrdinaryFunctor M).comp (ordinaryToIdentityFunctor M) =
      DGFunctor.id (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A)) :=
  dgFunctor_ext rfl fun x y => heq_of_eq <|
    GComplex.Hom.ext (LinearMap.ext (DGBicat.toIdentity_fromIdentity M x y))

/-- Objectwise Hom maps of `ordinaryToIdentityFunctor` are bijective, hence quasi-isomorphisms. -/
theorem ordinaryToIdentity_hom_quasiIso (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) :
    ((ordinaryToIdentityFunctor M).map x y).QuasiIso :=
  ((ordinaryToIdentityFunctor M).map x y).quasiIso_of_bijective
    ⟨(show Function.LeftInverse ((identityToOrdinaryFunctor M).map x y).f
          ((ordinaryToIdentityFunctor M).map x y).f from
        fromIdentity_toIdentity M x y).injective,
     (show Function.RightInverse ((identityToOrdinaryFunctor M).map x y).f
          ((ordinaryToIdentityFunctor M).map x y).f from
        DGBicat.toIdentity_fromIdentity M x y).surjective⟩

/-- Bidegree cohomology equivalence between ordinary and identity-twist trace Hom complexes. -/
def ordinaryToIdentityHdegEquiv (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) (h q : ℤ) :
    (DGBicat.traceHom M x y).Hdeg h q ≃ₗ[k]
      (DGBicat.twistedTraceHom M (DGBicat.SeamTwist.identity A) x y).Hdeg h q :=
  hdegEquivOfQuasiIso ((ordinaryToIdentityFunctor M).map x y)
    (ordinaryToIdentity_hom_quasiIso M x y) h q

/-- Uniform internal-layer homological upper bounds descend to `twistedTraceHom`. -/
theorem twistedTraceHom_cohHLE_of_layers (M : A.BimoduleFamily) (T : DGBicat.SeamTwist A)
    (x y : DGBicat.TwistedTraceObj M T) {upper : ℤ}
    (bound : ∀ n,
      (Trace.layerComplex (DGBicat.twistedTraceCoefficient M T x y) n).CohHLE upper) :
    (DGBicat.twistedTraceHom M T x y).CohHLE upper :=
  Trace.cohHLE_of_layer (DGBicat.twistedTraceCoefficient M T x y) bound

/-- Uniform internal-layer homological upper bounds descend to `traceHom`. -/
theorem traceHom_cohHLE_of_layers (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) {upper : ℤ}
    (bound : ∀ n, (Trace.layerComplex (M.homBimodule x.2 y.2) n).CohHLE upper) :
    (DGBicat.traceHom M x y).CohHLE upper :=
  Trace.cohHLE_of_layer (M.homBimodule x.2 y.2) bound

/-- `CohHLE` on `traceHom` is equivalent to `CohHLE` on identity-twist `twistedTraceHom`. -/
theorem traceHom_cohHLE_iff_identityTwist (M : A.BimoduleFamily)
    (x y : Σ p : A.Conf, (M.Cat p p).Obj) (upper : ℤ) :
    (DGBicat.traceHom M x y).CohHLE upper ↔
      (DGBicat.twistedTraceHom M (DGBicat.SeamTwist.identity A) x y).CohHLE upper :=
  cohHLE_iff_of_quasiIso ((ordinaryToIdentityFunctor M).map x y)
    (ordinaryToIdentity_hom_quasiIso M x y) upper

/-- Length-zero composition on twisted trace cohomology classes preserves the signed
coefficient composition formula. -/
theorem twistedTraceComp_insert_cls (M : A.BimoduleFamily) (T : A.StrictSeamTwist)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (a : (A.Cat x.1 y.1).Obj) (b : (A.Cat y.1 z.1).Obj)
    {u : ((DGBicat.twistedTraceCoefficient M T.toSeamTwist x y).obj a a).V}
    {v : ((DGBicat.twistedTraceCoefficient M T.toSeamTwist y z).obj b b).V}
    {hu qu hv qv : ℤ}
    (hu_mem : u ∈ ((DGBicat.twistedTraceCoefficient M T.toSeamTwist x y).obj a a).deg hu qu)
    (hv_mem : v ∈ ((DGBicat.twistedTraceCoefficient M T.toSeamTwist y z).obj b b).deg hv qv)
    (hdu : ((DGBicat.twistedTraceCoefficient M T.toSeamTwist x y).obj a a).d u = 0)
    (hdv : ((DGBicat.twistedTraceCoefficient M T.toSeamTwist y z).obj b b).d v = 0) :
    (DGBicat.twistedTraceComp M T x y z).mapH
        (((DGBicat.twistedTraceHom M T.toSeamTwist y z).tensor
            (DGBicat.twistedTraceHom M T.toSeamTwist x y)).cls
          ((DGBicat.twistedTraceInsert M T.toSeamTwist y z b).f v ⊗ₜ[k]
            (DGBicat.twistedTraceInsert M T.toSeamTwist x y a).f u)
          (by
            rw [GComplex.tensor_d_tmul,
              (DGBicat.twistedTraceInsert M T.toSeamTwist y z b).map_closed hdv,
              (DGBicat.twistedTraceInsert M T.toSeamTwist x y a).map_closed hdu,
              TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero])) =
      (Int.negOnePow (hv * hu) : ℤ) •
        (DGBicat.twistedTraceHom M T.toSeamTwist x z).cls
          ((DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
            ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v)))
          ((DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).map_closed
            ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).map_closed (by
              rw [GComplex.tensor_d_tmul, hdu, hdv, TensorProduct.zero_tmul,
                TensorProduct.tmul_zero, add_zero]))) := by
  rw [GComplex.Hom.mapH_cls]
  have hcl : (DGBicat.twistedTraceHom M T.toSeamTwist x z).d
      ((DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
        ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v))) = 0 :=
    (DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).map_closed
      ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).map_closed (by
        rw [GComplex.tensor_d_tmul, hdu, hdv, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, add_zero]))
  have hsmul :
      (Int.negOnePow (hv * hu) : ℤ) •
        (DGBicat.twistedTraceHom M T.toSeamTwist x z).cls
          ((DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
            ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v))) hcl =
      (DGBicat.twistedTraceHom M T.toSeamTwist x z).cls
        ((Int.negOnePow (hv * hu) : ℤ) •
          (DGBicat.twistedTraceInsert M T.toSeamTwist x z (A.mulObj a b)).f
            ((DGBicat.twistedTraceComposeCoefficients M T x y z a a b b).f (u ⊗ₜ[k] v)))
        (by rw [map_zsmul, hcl, smul_zero]) := rfl
  rw [hsmul]
  exact (DGBicat.twistedTraceHom M T.toSeamTwist x z).cls_congr _ _
    (DGBicat.twistedTraceComp_insert M T x y z a b hu_mem hv_mem)

/-- Unified strict associative and unital dg-category package for cyclic self-gluing with a
strict seam twist `T` (Paper F l.263–266, 562–576; Paper X l.5857–5864). -/
structure TwistedTraceDGCatUnitPackage (M : A.BimoduleFamily) (T : A.StrictSeamTwist) where
  /-- The strict dg category of normalized twisted traces. -/
  twistedCat : DGCat k
  /-- The strict dg category of ordinary normalized traces. -/
  ordinaryCat : DGCat k
  /-- Identification `twistedCat = twistedTrace M T`. -/
  twistedCat_eq : twistedCat = DGBicat.twistedTrace M T
  /-- Identification `ordinaryCat = trace M`. -/
  ordinaryCat_eq : ordinaryCat = DGBicat.trace M
  /-- Strict associativity of twisted trace composition. -/
  twisted_assoc : ∀ (x y z w : DGBicat.TwistedTraceObj M T.toSeamTwist)
      (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V)
      (v : (DGBicat.twistedTraceHom M T.toSeamTwist y z).V)
      (t : (DGBicat.twistedTraceHom M T.toSeamTwist z w).V),
    (DGBicat.twistedTraceComp M T x y w).f
        ((DGBicat.twistedTraceComp M T y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
      (DGBicat.twistedTraceComp M T x z w).f
        (t ⊗ₜ[k] (DGBicat.twistedTraceComp M T x y z).f (v ⊗ₜ[k] u))
  /-- Strict earlier unit law for twisted trace composition. -/
  twisted_unitEarlier : ∀ (x y : DGBicat.TwistedTraceObj M T.toSeamTwist)
      (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V),
    (DGBicat.twistedTraceComp M T x x y).f (u ⊗ₜ[k] DGBicat.twistedTraceUnit M T x) = u
  /-- Strict later unit law for twisted trace composition. -/
  twisted_unitLater : ∀ (x y : DGBicat.TwistedTraceObj M T.toSeamTwist)
      (u : (DGBicat.twistedTraceHom M T.toSeamTwist x y).V),
    (DGBicat.twistedTraceComp M T x y y).f (DGBicat.twistedTraceUnit M T y ⊗ₜ[k] u) = u
  /-- Strict associativity of ordinary trace composition. -/
  ordinary_assoc : ∀ (x y z w : Σ p : A.Conf, (M.Cat p p).Obj)
      (u : (DGBicat.traceHom M x y).V)
      (v : (DGBicat.traceHom M y z).V)
      (t : (DGBicat.traceHom M z w).V),
    (DGBicat.traceComp M x y w).f ((DGBicat.traceComp M y z w).f (t ⊗ₜ[k] v) ⊗ₜ[k] u) =
      (DGBicat.traceComp M x z w).f (t ⊗ₜ[k] (DGBicat.traceComp M x y z).f (v ⊗ₜ[k] u))
  /-- Strict earlier unit law for ordinary trace composition. -/
  ordinary_unitEarlier : ∀ (x y : Σ p : A.Conf, (M.Cat p p).Obj)
      (u : (DGBicat.traceHom M x y).V),
    (DGBicat.traceComp M x x y).f (u ⊗ₜ[k] DGBicat.traceUnit M x) = u
  /-- Strict later unit law for ordinary trace composition. -/
  ordinary_unitLater : ∀ (x y : Σ p : A.Conf, (M.Cat p p).Obj)
      (u : (DGBicat.traceHom M x y).V),
    (DGBicat.traceComp M x y y).f (DGBicat.traceUnit M y ⊗ₜ[k] u) = u
  /-- Strict dg-functor from `trace M` to `twistedTrace M (StrictSeamTwist.identity A)`. -/
  toIdentity : DGFunctor (DGBicat.trace M)
    (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A))
  /-- Strict inverse dg-functor back to `trace M`. -/
  fromIdentity : DGFunctor
    (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A)) (DGBicat.trace M)
  /-- Roundtrip `fromIdentity ∘ toIdentity = id`. -/
  to_comp_from : toIdentity.comp fromIdentity = DGFunctor.id (DGBicat.trace M)
  /-- Roundtrip `toIdentity ∘ fromIdentity = id`. -/
  from_comp_to : fromIdentity.comp toIdentity =
    DGFunctor.id (DGBicat.twistedTrace M (DGBicat.StrictSeamTwist.identity A))

namespace TwistedTraceDGCatUnitPackage

variable {M : A.BimoduleFamily} {T : A.StrictSeamTwist}

/-- Canonical strict dg-category package for any bimodule family `M` and strict seam twist `T`. -/
def ofBimoduleFamily (M : A.BimoduleFamily) (T : A.StrictSeamTwist) :
    TwistedTraceDGCatUnitPackage M T where
  twistedCat := DGBicat.twistedTrace M T
  ordinaryCat := DGBicat.trace M
  twistedCat_eq := rfl
  ordinaryCat_eq := rfl
  twisted_assoc := DGBicat.twistedTraceComp_assoc M T
  twisted_unitEarlier := DGBicat.twistedTraceComp_unitEarlier M T
  twisted_unitLater := DGBicat.twistedTraceComp_unitLater M T
  ordinary_assoc := DGBicat.traceComp_assoc M
  ordinary_unitEarlier := DGBicat.traceComp_unitEarlier M
  ordinary_unitLater := DGBicat.traceComp_unitLater M
  toIdentity := ordinaryToIdentityFunctor M
  fromIdentity := identityToOrdinaryFunctor M
  to_comp_from := ordinaryToIdentity_comp_identityToOrdinary M
  from_comp_to := identityToOrdinary_comp_ordinaryToIdentity M

/-- On any composable triple, the Eilenberg–Zilber shuffle package for the two Hom coefficients
controls the twisted-trace stacking map. -/
def stackShufflePackage (_ : TwistedTraceDGCatUnitPackage M T)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist) :
    CyclicEilenbergZilberShufflePackage
      (DGBicat.twistedTraceCoefficient M T.toSeamTwist x y)
      (DGBicat.twistedTraceCoefficient M T.toSeamTwist y z) :=
  CyclicEilenbergZilberShufflePackage.ofCoefficients _ _

/-- Twisted-trace stacking on cohomology factors strictly through the Eilenberg–Zilber shuffle
equivalence and the stacking coefficient pushforward. -/
theorem stack_mapH_factorization (P : TwistedTraceDGCatUnitPackage M T)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (ξ : ((DGBicat.twistedTraceHom M T.toSeamTwist x y).tensor
      (DGBicat.twistedTraceHom M T.toSeamTwist y z)).H) :
    (DGBicat.twistedTraceStack M T x y z).mapH ξ =
      (Trace.pushHom (DGBicat.twistedTraceComposeModule M T x y z)).mapH
        ((P.stackShufflePackage x y z).cohomologyEquiv ξ) := by
  change ((Trace.pushHom (DGBicat.twistedTraceComposeModule M T x y z)).comp
    (Trace.shuffle _ _)).mapH ξ = _
  rw [GComplex.Hom.mapH_comp]
  rfl

/-- Precomposing twisted-trace stacking with `alexanderWhitney` on cohomology recovers the
stacking coefficient pushforward `Trace.pushHom (twistedTraceComposeModule M T x y z)`. -/
theorem stack_mapH_comp_aw (_ : TwistedTraceDGCatUnitPackage M T)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (η : (Trace.complex
      ((DGBicat.twistedTraceCoefficient M T.toSeamTwist x y).boxtimes
        (DGBicat.twistedTraceCoefficient M T.toSeamTwist y z))).H) :
    (DGBicat.twistedTraceStack M T x y z).mapH
        ((Trace.alexanderWhitney
            (DGBicat.twistedTraceCoefficient M T.toSeamTwist x y)
            (DGBicat.twistedTraceCoefficient M T.toSeamTwist y z)).mapH η) =
      (Trace.pushHom (DGBicat.twistedTraceComposeModule M T x y z)).mapH η := by
  change ((Trace.pushHom (DGBicat.twistedTraceComposeModule M T x y z)).comp
    (Trace.shuffle _ _)).mapH ((Trace.alexanderWhitney _ _).mapH η) = _
  rw [GComplex.Hom.mapH_comp, shuffle_mapH_comp_aw_mapH]

end TwistedTraceDGCatUnitPackage

end TwistedTraceCategory

/-! ## 4. `TraceConeOrbitSlideBridge` -/

section ConeOrbitSlideTransport

variable {k : Type} [CommRing k]

/-- Transport a `DiskArrow` along a dg-functor `F : DGFunctor C D`. -/
def pushDiskArrow {C D : DGCat k} (F : DGFunctor C D) {a b : C.Obj} {q : ℤ}
    (f : Trace.DiskArrow (C := C) a b q) :
    Trace.DiskArrow (C := D) (F.obj a) (F.obj b) q where
  val := (F.map a b).f f.val
  deg := (F.map a b).map_mem_deg f.deg
  closed := (F.map a b).map_closed f.closed

@[simp] theorem pushDiskArrow_id {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) :
    pushDiskArrow F (Trace.DiskArrow.id a) = Trace.DiskArrow.id (F.obj a) := by
  change Trace.DiskArrow.mk _ _ _ = Trace.DiskArrow.mk _ _ _
  congr 1
  exact F.map_id a

@[simp] theorem pushDiskArrow_comp {C D : DGCat k} (F : DGFunctor C D)
    {a b c : C.Obj} {q r : ℤ}
    (g : Trace.DiskArrow (C := C) b c r) (f : Trace.DiskArrow (C := C) a b q) :
    pushDiskArrow F (g.comp f) = (pushDiskArrow F g).comp (pushDiskArrow F f) := by
  change Trace.DiskArrow.mk _ _ _ = Trace.DiskArrow.mk _ _ _
  congr 1
  exact F.map_comp a b c f.val g.val

/-- Map a `DiskSlide` on `P` forward along a strict bimodule morphism `φ : Bimodule.Hom P Q`. -/
def mapDiskSlide {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (S : Trace.DiskSlide P) : Trace.DiskSlide Q where
  app a := (φ.app a a).f (S.app a)
  deg a := (φ.app a a).map_mem_deg (S.deg a)
  closed a := (φ.app a a).map_closed (S.closed a)

theorem mapDiskSlide_returning {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (S : Trace.DiskSlide P) {a b : C.Obj} {q : ℤ} (f : Trace.DiskArrow (C := C) b a q) :
    (mapDiskSlide φ S).returning f = (φ.app b a).f (S.returning f) :=
  (φ.natural_right b a a (S.app a) f.val).symm

theorem mapDiskSlide_reading {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (S : Trace.DiskSlide P) {a : C.Obj} {q : ℤ} (f : Trace.DiskArrow (C := C) a a q) :
    (mapDiskSlide φ S).reading f = (Trace.mapHom φ).f (S.reading f) := by
  rw [Trace.DiskSlide.reading, Trace.DiskSlide.reading, Trace.mapHom_insertZero,
    mapDiskSlide_returning]

theorem mapDiskSlide_readingClass {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (S : Trace.DiskSlide P) {a : C.Obj} {q : ℤ} (f : Trace.DiskArrow (C := C) a a q) :
    (mapDiskSlide φ S).readingClass f = (Trace.mapHom φ).mapH (S.readingClass f) := by
  rw [Trace.DiskSlide.readingClass, Trace.DiskSlide.readingClass, GComplex.Hom.mapH_cls]
  exact (Trace.complex Q).cls_congr _ _ (mapDiskSlide_reading φ S f)

theorem mapDiskSlide_defect {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    (S : Trace.DiskSlide P) {a b : C.Obj} {q : ℤ} (f : Trace.DiskArrow (C := C) a b q) :
    (mapDiskSlide φ S).defect f = (φ.app a b).f (S.defect f) := by
  rw [Trace.DiskSlide.defect, Trace.DiskSlide.defect, map_sub, mapDiskSlide_returning]
  exact congrArg (· - (φ.app a b).f (S.returning f))
    (φ.natural_left a a b f.val (S.app a)).symm

/-- Transport a local slide `Passage` along a strict bimodule morphism `φ : Bimodule.Hom P Q`. -/
def mapPassage {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    {S : Trace.DiskSlide P} {a b : C.Obj} {q : ℤ} {f : Trace.DiskArrow (C := C) a b q}
    (H : S.Passage f) : (mapDiskSlide φ S).Passage f where
  val := (φ.app a b).f H.val
  deg := (φ.app a b).map_mem_deg H.deg
  boundary := by
    rw [← (φ.app a b).comm_apply, H.boundary, mapDiskSlide_defect]

/-- Transporting a `Passage` commutes strictly on chains with its cut-change primitive `cut`. -/
theorem mapPassage_cut {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    {S : Trace.DiskSlide P} {a b : C.Obj} {q r : ℤ} {f : Trace.DiskArrow (C := C) a b q}
    (H : S.Passage f) (u : Trace.DiskArrow (C := C) b a r) :
    (mapPassage φ H).cut u = (Trace.mapHom φ).f (H.cut u) := by
  rw [Trace.DiskSlide.Passage.cut, Trace.DiskSlide.Passage.cut, map_sub,
    mapHom_insertOne, Trace.mapHom_insertZero, mapDiskSlide_returning]
  exact congrArg (Trace.insertOne Q b a f.val ((φ.app b a).f (S.returning u)) -
      Trace.insertZero Q b ·)
    (φ.natural_right b a b H.val u.val).symm

/-- Transporting passages commutes strictly with pasting. -/
theorem mapPassage_pasted {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    {S : Trace.DiskSlide P} {a b c : C.Obj} {q r : ℤ}
    {f : Trace.DiskArrow (C := C) a b q} {g : Trace.DiskArrow (C := C) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) :
    (mapPassage φ Hf).pasted (mapPassage φ Hg) = mapPassage φ (Hf.pasted Hg) := by
  change Trace.DiskSlide.Passage.mk _ _ _ = Trace.DiskSlide.Passage.mk _ _ _
  congr 1
  change (show (Q.obj a c).V from (Q.left a).actL b c g.val ((φ.app a b).f Hf.val)) +
      (show (Q.obj a c).V from (Q.right c).actR a b ((φ.app b c).f Hg.val) f.val) =
    (φ.app a c).f
      ((show (P.obj a c).V from (P.left a).actL b c g.val Hf.val) +
        (show (P.obj a c).V from (P.right c).actR a b Hg.val f.val))
  rw [map_add]
  exact congrArg₂ (· + ·) (φ.natural_left a b c g.val Hf.val).symm
    (φ.natural_right a b c Hg.val f.val).symm

/-- Transporting a passage commutes strictly on chains with the length-two fusion primitive. -/
theorem mapPassage_fusion {C : DGCat k} {P Q : Bimodule C C} (φ : Bimodule.Hom P Q)
    {S : Trace.DiskSlide P} {a b c : C.Obj} {q r u : ℤ}
    {f : Trace.DiskArrow (C := C) a b q} (Hf : S.Passage f)
    (g : Trace.DiskArrow (C := C) b c r) (v : Trace.DiskArrow (C := C) c a u)
    (Qhom : (P.obj a c).V) :
    (mapPassage φ Hf).fusion g v ((φ.app a c).f Qhom) =
      (Trace.mapHom φ).f (Hf.fusion g v Qhom) := by
  rw [Trace.DiskSlide.Passage.fusion, Trace.DiskSlide.Passage.fusion, map_sub, map_sub,
    mapHom_insertTwo, mapHom_insertOne, Trace.mapHom_insertZero, mapDiskSlide_returning]
  have h1 : (Q.right b).actR c a ((φ.app a b).f Hf.val) v.val =
      (φ.app c b).f ((P.right b).actR c a Hf.val v.val) :=
    (φ.natural_right c a b Hf.val v.val).symm
  have h2 : (Q.right c).actR c a ((φ.app a c).f Qhom) v.val =
      (φ.app c c).f ((P.right c).actR c a Qhom v.val) :=
    (φ.natural_right c a c Qhom v.val).symm
  change Trace.insertTwo Q c b a g.val f.val ((φ.app c a).f (S.returning v)) -
      Trace.insertOne Q c b g.val ((Q.right b).actR c a ((φ.app a b).f Hf.val) v.val) -
      Trace.insertZero Q c ((Q.right c).actR c a ((φ.app a c).f Qhom) v.val) =
    Trace.insertTwo Q c b a g.val f.val ((φ.app c a).f (S.returning v)) -
      Trace.insertOne Q c b g.val ((φ.app c b).f ((P.right b).actR c a Hf.val v.val)) -
      Trace.insertZero Q c ((φ.app c c).f ((P.right c).actR c a Qhom v.val))
  rw [h1, h2]

/-- The diagonal identity `DiskSlide` on `Bimodule.diagonal C`. -/
def identityDiskSlide (C : DGCat k) : Trace.DiskSlide (Bimodule.diagonal C) where
  app a := C.id a
  deg a := C.id_deg a
  closed a := C.id_closed a

/-- Reading the identity arrow in `identityDiskSlide C` recovers `Trace.identityClass a`. -/
theorem identityDiskSlide_readingClass_eq_identityClass (C : DGCat k) (a : C.Obj) :
    (identityDiskSlide C).readingClass (Trace.DiskArrow.id a) = Trace.identityClass a := by
  have hid := Trace.push_identityClass (J := Trace.idPushCoefficient (Bimodule.diagonal C)) a
  rw [Trace.pushHom_id, GComplex.Hom.mapH_id] at hid
  rw [hid, Trace.DiskSlide.readingClass]
  refine (Trace.complex (Bimodule.diagonal C)).cls_congr _ _ ?_
  rw [Trace.DiskSlide.reading_id]
  rfl

/-- Cone identity triangle expressed directly on `identityDiskSlide.readingClass`. -/
theorem coneBlocks_identityDiskSlide_triangle {C : DGCat k} {X₁ Y K X : C.Obj}
    (B : Trace.ConeBlocks X₁ Y K)
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    (identityDiskSlide C).readingClass (Trace.DiskArrow.id K) =
      (identityDiskSlide C).readingClass (Trace.DiskArrow.id Y) -
        (identityDiskSlide C).readingClass (Trace.DiskArrow.id X) := by
  simp only [identityDiskSlide_readingClass_eq_identityClass]
  exact B.identityClass_triangle hf hg hdf hdg hfg hgf

/-- The normalized residue-bead primitive bounds the difference between the normalized bead cycle
and the length-zero straight identity. -/
theorem residueBead_normalized_boundary {C : DGCat k} {S Q : C.Obj}
    (B : Trace.ResidueBead S Q) :
    (Trace.complex (Bimodule.diagonal C)).d
        (Trace.normalize (Bimodule.diagonal C) B.rawPrimitive) =
      Trace.normalize (Bimodule.diagonal C) B.rawCycle -
        Trace.insertZero (Bimodule.diagonal C) S (C.id S) := by
  have hsew := B.sew_boundary (Trace.idPushCoefficient (Bimodule.diagonal C))
  rw [Trace.pushHom_id] at hsew
  exact hsew

/-- The normalized residue-bead chain is a cycle in `Trace.complex (Bimodule.diagonal C)`. -/
theorem residueBead_normalizedCycle_closed {C : DGCat k} {S Q : C.Obj}
    (B : Trace.ResidueBead S Q) :
    (Trace.complex (Bimodule.diagonal C)).d
      (Trace.normalize (Bimodule.diagonal C) B.rawCycle) = 0 := by
  have hdd : (Trace.complex (Bimodule.diagonal C)).d
      ((Trace.complex (Bimodule.diagonal C)).d
        (Trace.normalize (Bimodule.diagonal C) B.rawPrimitive)) = 0 :=
    GComplex.d_d _ _
  rw [residueBead_normalized_boundary B, map_sub, sub_eq_zero,
    Trace.complex_d_insertZero] at hdd
  change _ = Trace.insertZero (Bimodule.diagonal C) S ((C.Hom S S).d (C.id S)) at hdd
  rw [C.id_closed, map_zero] at hdd
  exact hdd

/-- The cohomology class of the normalized residue-bead cycle in `Trace.complex (diagonal C)`
equals `Trace.identityClass S`. -/
theorem residueBead_cycleClass_eq_identityClass {C : DGCat k} {S Q : C.Obj}
    (B : Trace.ResidueBead S Q) :
    (Trace.complex (Bimodule.diagonal C)).cls
        (Trace.normalize (Bimodule.diagonal C) B.rawCycle)
        (residueBead_normalizedCycle_closed B) =
      Trace.identityClass S := by
  rw [← identityDiskSlide_readingClass_eq_identityClass C S, Trace.DiskSlide.readingClass]
  refine (Trace.complex (Bimodule.diagonal C)).cls_eq_of_sub_eq_d _ _
    (Trace.normalize (Bimodule.diagonal C) B.rawPrimitive) ?_
  rw [residueBead_normalized_boundary B, Trace.DiskSlide.reading_id]
  rfl

/-- Exterior coefficient map obtained by postcomposing a diagonal insertion into
`orbitCoefficient F G` with the cuff orbit contraction `orbitContract F G`. -/
def contractExteriorCoeff {C A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H)) :
    Bimodule.Hom (Bimodule.diagonal C)
      ((((Bimodule.diagonal A).twist (F.compFunctor G)).restrictSource H).restrictTarget H) :=
  postcompPushCoefficient J (Trace.orbitContract F G)

/-- Composing a diagonal exterior pushforward into `orbitCoefficient F G` with `contractOrbit`
equals the single pushforward along `contractExteriorCoeff F G J`. -/
theorem contractOrbit_comp_pushHom {C A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H)) :
    (Trace.contractOrbit F G).comp (Trace.pushHom J) =
      Trace.pushHom (contractExteriorCoeff F G J) :=
  mapHom_comp_pushHom J (Trace.orbitContract F G)

/-- Cuff orbit contraction carries `ConeBlocks.exteriorPrimitive` term-by-term to the exterior
primitive for `contractExteriorCoeff F G J`. -/
theorem coneBlocks_contractOrbit_exteriorPrimitive {C A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {X₁ Y K : C.Obj} (B : Trace.ConeBlocks X₁ Y K) :
    (Trace.contractOrbit F G).f (B.exteriorPrimitive J) =
      B.exteriorPrimitive (contractExteriorCoeff F G J) := by
  rw [← B.push_primitive J, ← B.push_primitive (contractExteriorCoeff F G J)]
  exact LinearMap.congr_fun (congrArg GComplex.Hom.f (contractOrbit_comp_pushHom F G J)) _

/-- Cone identity triangle transports cleanly across cuff orbit contraction `contractOrbit F G`. -/
theorem coneBlocks_contractOrbit_identity_triangle {C A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {X₁ Y K X : C.Obj} (B : Trace.ConeBlocks X₁ Y K)
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    (Trace.contractOrbit F G).mapH ((Trace.pushHom J).mapH (Trace.identityClass K)) =
      (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass Y) -
        (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass X) := by
  rw [← GComplex.Hom.mapH_comp, contractOrbit_comp_pushHom F G J]
  exact B.exterior_identity_triangle (contractExteriorCoeff F G J) hf hg hdf hdg hfg hgf

/-- Cuff orbit contraction transports a `ResidueBead` boundary relation to the contracted
twisted-trace complex. -/
theorem residueBead_contractOrbit_sew_boundary {C A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {S Q : C.Obj} (RB : Trace.ResidueBead S Q) :
    (Trace.twistedComplex (Bimodule.diagonal A) (F.compFunctor G)).d
        ((Trace.contractOrbit F G).f ((Trace.pushHom J).f
          (Trace.normalize (Bimodule.diagonal C) RB.rawPrimitive))) =
      (show Trace.Chains ((Bimodule.diagonal A).twist (F.compFunctor G)) from
          (Trace.contractOrbit F G).f ((Trace.pushHom J).f
            (Trace.normalize (Bimodule.diagonal C) RB.rawCycle))) -
        Trace.insertZero ((Bimodule.diagonal A).twist (F.compFunctor G)) (H.obj S)
          (((Trace.orbitContract F G).app (H.obj S) (H.obj S)).f ((J.app S S).f (C.id S))) := by
  have hcomp := LinearMap.congr_fun (congrArg GComplex.Hom.f (contractOrbit_comp_pushHom F G J))
  change (Trace.complex ((Bimodule.diagonal A).twist (F.compFunctor G))).d
      (((Trace.contractOrbit F G).comp (Trace.pushHom J)).f
        (Trace.normalize (Bimodule.diagonal C) RB.rawPrimitive)) =
    (show Trace.Chains ((Bimodule.diagonal A).twist (F.compFunctor G)) from
      ((Trace.contractOrbit F G).comp (Trace.pushHom J)).f
        (Trace.normalize (Bimodule.diagonal C) RB.rawCycle)) -
      Trace.insertZero ((Bimodule.diagonal A).twist (F.compFunctor G)) (H.obj S)
        (((Trace.orbitContract F G).app (H.obj S) (H.obj S)).f ((J.app S S).f (C.id S)))
  rw [hcomp, hcomp]
  exact RB.sew_boundary (contractExteriorCoeff F G J)

/-- In cohomology, the contracted sewn residue-bead cycle equals the contracted identity class
of the straight strand `S`. -/
theorem residueBead_contractOrbit_cycleClass {C A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {S Q : C.Obj} (RB : Trace.ResidueBead S Q) :
    (Trace.contractOrbit F G).mapH ((Trace.pushHom J).mapH
        ((Trace.complex (Bimodule.diagonal C)).cls
          (Trace.normalize (Bimodule.diagonal C) RB.rawCycle)
          (residueBead_normalizedCycle_closed RB))) =
      (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass S) := by
  rw [residueBead_cycleClass_eq_identityClass RB, ← GComplex.Hom.mapH_comp,
    contractOrbit_comp_pushHom F G J]

/-- Contract a `DiskSlide` on `orbitCoefficient F G` to a `DiskSlide` on the twisted diagonal
bimodule `(Bimodule.diagonal A).twist (F.compFunctor G)`. -/
def contractOrbitSlide {A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    (S : Trace.DiskSlide (Trace.orbitCoefficient F G)) :
    Trace.DiskSlide ((Bimodule.diagonal A).twist (F.compFunctor G)) :=
  mapDiskSlide (Trace.orbitContract F G) S

/-- Contract a slide `Passage` on `orbitCoefficient F G` across `orbitContract F G`. -/
def contractOrbitPassage {A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    {S : Trace.DiskSlide (Trace.orbitCoefficient F G)} {a b : A.Obj} {q : ℤ}
    {f : Trace.DiskArrow (C := A) a b q} (H : S.Passage f) :
    (contractOrbitSlide F G S).Passage f :=
  mapPassage (Trace.orbitContract F G) H

/-- When a slide component on `orbitCoefficient F G` is a length-zero inner pair `y ⊗ x`,
its contracted value is the explicit composite `(F y) ∘ x` in `A`. -/
theorem contractOrbitSlide_app_pair {A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    (S : Trace.DiskSlide (Trace.orbitCoefficient F G)) (a : A.Obj) (b : B.Obj)
    (x : (A.Hom a (F.obj b)).V) (y : (B.Hom b (G.obj a)).V)
    (hS : S.app a =
      (barPair (B.coyoneda (G.obj a))
        (((Bimodule.diagonal A).restrictTarget F).left a) b).f (y ⊗ₜ[k] x)) :
    (contractOrbitSlide F G S).app a =
      A.compL a (F.obj b) (F.obj (G.obj a)) ((F.map b (G.obj a)).f y) x := by
  change ((Trace.orbitContract F G).app a a).f (S.app a) = _
  rw [hS]
  exact Trace.orbitContract_pair F G a a b x y

/-- Contracted slide readings commute with `contractOrbit F G` and respect cyclic cut changes. -/
theorem contractOrbitSlide_cut_class {A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    {S : Trace.DiskSlide (Trace.orbitCoefficient F G)} {a b : A.Obj} {q r : ℤ}
    {f : Trace.DiskArrow (C := A) a b q} (H : S.Passage f)
    (u : Trace.DiskArrow (C := A) b a r) :
    (Trace.contractOrbit F G).mapH (S.readingClass (f.comp u)) =
      (Trace.contractOrbit F G).mapH (S.readingClass (u.comp f)) ∧
      (contractOrbitSlide F G S).readingClass (f.comp u) =
        (contractOrbitSlide F G S).readingClass (u.comp f) := by
  refine ⟨congrArg (Trace.contractOrbit F G).mapH (H.cut_class u), ?_⟩
  exact (contractOrbitPassage F G H).cut_class u

/-- Contracted fusion boundary identity on the twisted diagonal trace complex. -/
theorem contractOrbitSlide_fusion_boundary {A B : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    {S : Trace.DiskSlide (Trace.orbitCoefficient F G)} {a b c : A.Obj} {q r u : ℤ}
    {f : Trace.DiskArrow (C := A) a b q} {g : Trace.DiskArrow (C := A) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) (Hgf : S.Passage (g.comp f))
    (v : Trace.DiskArrow (C := A) c a u) (Qhom : ((Trace.orbitCoefficient F G).obj a c).V)
    (hQ : ((Trace.orbitCoefficient F G).obj a c).d Qhom = Hgf.val - (Hf.pasted Hg).val) :
    (Trace.twistedComplex (Bimodule.diagonal A) (F.compFunctor G)).d
        ((contractOrbitPassage F G Hf).fusion g v (((Trace.orbitContract F G).app a c).f Qhom)) =
      (contractOrbitPassage F G Hgf).cut v -
        (contractOrbitPassage F G Hf).cut (v.comp g) -
        (contractOrbitPassage F G Hg).cut (f.comp v) := by
  refine (contractOrbitPassage F G Hf).fusion_boundary (contractOrbitPassage F G Hg)
    (contractOrbitPassage F G Hgf) v (((Trace.orbitContract F G).app a c).f Qhom) ?_
  rw [← ((Trace.orbitContract F G).app a c).comm_apply, hQ, map_sub]
  change ((Trace.orbitContract F G).app a c).f Hgf.val -
      ((Trace.orbitContract F G).app a c).f (Hf.pasted Hg).val =
    (mapPassage (Trace.orbitContract F G) Hgf).val -
      ((mapPassage (Trace.orbitContract F G) Hf).pasted
        (mapPassage (Trace.orbitContract F G) Hg)).val
  rw [mapPassage_pasted (Trace.orbitContract F G) Hf Hg]
  rfl

end ConeOrbitSlideTransport

section TraceConeOrbitSlideBridgeField

variable {k : Type} [Field k]

/-- Unified bridge over a field `k` connecting cuff orbit contraction (`TraceOrbitContraction`),
cone identity triangles and residue beads (`TraceConeIdentity`), and closed-word disk slides
(`TraceSlide`) via `NormalizedTraceFunctorialityPackage` (Paper F l.2564–2601; Paper X
l.4413–4435, 5865–5874). -/
structure TraceConeOrbitSlideBridge {A B : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) where
  /-- The underlying functoriality package for the cuff orbit contraction morphism. -/
  functoriality : NormalizedTraceFunctorialityPackage
    (Trace.orbitCoefficient F G) ((Bimodule.diagonal A).twist (F.compFunctor G))
  /-- Identification of the coefficient morphism with `orbitContract F G`. -/
  coeff_eq : functoriality.coeff = Trace.orbitContract F G
  /-- The outer trace contraction `contractOrbit F G` is a quasi-isomorphism. -/
  orbitQuasiIso : (Trace.contractOrbit F G).QuasiIso

namespace TraceConeOrbitSlideBridge

variable {A B : DGCat k} {F : DGFunctor B A} {G : DGFunctor A B}

/-- Canonical bridge for any pair of cuff transports `F : B → A` and `G : A → B`. -/
def ofTransports (F : DGFunctor B A) (G : DGFunctor A B) :
    TraceConeOrbitSlideBridge F G where
  functoriality :=
    { coeff := Trace.orbitContract F G
      objQuasiIso := Trace.orbitContract_app_quasiIso F G }
  coeff_eq := rfl
  orbitQuasiIso := Trace.contractOrbit_quasiIso F G

/-- Cohomology isomorphism induced by cuff orbit contraction. -/
def cohomologyEquiv (Br : TraceConeOrbitSlideBridge F G) :
    (Trace.complex (Trace.orbitCoefficient F G)).H ≃ₗ[k]
      (Trace.twistedComplex (Bimodule.diagonal A) (F.compFunctor G)).H :=
  hEquivOfQuasiIso (Trace.contractOrbit F G) Br.orbitQuasiIso

/-- Bidegree cohomology isomorphism induced by cuff orbit contraction in every `(h, q)`. -/
def hdegEquiv (Br : TraceConeOrbitSlideBridge F G) (h q : ℤ) :
    (Trace.complex (Trace.orbitCoefficient F G)).Hdeg h q ≃ₗ[k]
      (Trace.twistedComplex (Bimodule.diagonal A) (F.compFunctor G)).Hdeg h q :=
  hdegEquivOfQuasiIso (Trace.contractOrbit F G) Br.orbitQuasiIso h q

/-- Homological upper bounds `CohHLE` match identically across cuff orbit contraction. -/
theorem cohHLE_iff (Br : TraceConeOrbitSlideBridge F G) (upper : ℤ) :
    (Trace.complex (Trace.orbitCoefficient F G)).CohHLE upper ↔
      (Trace.twistedComplex (Bimodule.diagonal A) (F.compFunctor G)).CohHLE upper :=
  cohHLE_iff_of_quasiIso (Trace.contractOrbit F G) Br.orbitQuasiIso upper

/-- Because `contractOrbit F G` is a quasi-isomorphism over a field, two closed-word slide
readings in `orbitCoefficient F G` represent the same cohomology class if and only if their
contracted readings in `(diagonal A).twist (F ∘ G)` do. -/
theorem slide_readingClass_eq_iff (Br : TraceConeOrbitSlideBridge F G)
    (S : Trace.DiskSlide (Trace.orbitCoefficient F G)) {a b : A.Obj} {q r : ℤ}
    (f : Trace.DiskArrow (C := A) a a q) (g : Trace.DiskArrow (C := A) b b r) :
    S.readingClass f = S.readingClass g ↔
      (contractOrbitSlide F G S).readingClass f = (contractOrbitSlide F G S).readingClass g := by
  rw [contractOrbitSlide, mapDiskSlide_readingClass, mapDiskSlide_readingClass]
  exact ⟨fun h => congrArg (Trace.contractOrbit F G).mapH h, fun h => Br.orbitQuasiIso.1 h⟩

/-- A `ConeBlocks` exterior identity triangle in `orbitCoefficient F G` holds on cohomology
precisely in compatibility with its contracted image in `twistedComplex (diagonal A) (F ∘ G)`. -/
theorem cone_identity_triangle_iff (Br : TraceConeOrbitSlideBridge F G) {C : DGCat k}
    {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {X₁ Y K X : C.Obj} (B : Trace.ConeBlocks X₁ Y K)
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X) :
    (Trace.pushHom J).mapH (Trace.identityClass K) =
        (Trace.pushHom J).mapH (Trace.identityClass Y) -
          (Trace.pushHom J).mapH (Trace.identityClass X) ∧
      Br.cohomologyEquiv ((Trace.pushHom J).mapH (Trace.identityClass K)) =
        (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass Y) -
          (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass X) :=
  ⟨B.exterior_identity_triangle J hf hg hdf hdg hfg hgf,
   coneBlocks_contractOrbit_identity_triangle F G J B hf hg hdf hdg hfg hgf⟩

/-- A `ResidueBead` sewn into `orbitCoefficient F G` maps under `Br.cohomologyEquiv` to the
contracted identity class of the straight strand `S`. -/
theorem residueBead_cohomologyEquiv (Br : TraceConeOrbitSlideBridge F G) {C : DGCat k}
    {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {S Q : C.Obj} (RB : Trace.ResidueBead S Q) :
    Br.cohomologyEquiv ((Trace.pushHom J).mapH
        ((Trace.complex (Bimodule.diagonal C)).cls
          (Trace.normalize (Bimodule.diagonal C) RB.rawCycle)
          (residueBead_normalizedCycle_closed RB))) =
      (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass S) :=
  residueBead_contractOrbit_cycleClass F G J RB

end TraceConeOrbitSlideBridge

end TraceConeOrbitSlideBridgeField

/-! ## 5. Master Unifying Package and Cross-Package Coherence Theorems -/

section MasterAssembly

variable {k : Type} [Field k]

/-- External coefficient map combining `orbitContract F G` on the first seam factor with the
identity on an independent second cyclic bimodule `Q`. -/
def orbitContractExternalCoeff {A B E : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B)
    (Q : Bimodule E E) :
    Bimodule.Hom ((Trace.orbitCoefficient F G).boxtimes Q)
      (((((Bimodule.diagonal A).twist (F.compFunctor G)).boxtimes Q).restrictSource
        ((DGFunctor.id A).tensor (DGFunctor.id E))).restrictTarget
        ((DGFunctor.id A).tensor (DGFunctor.id E))) :=
  (asPushCoefficient (Trace.orbitContract F G)).boxtimesAlong
    (DGFunctor.id A) (DGFunctor.id E) (Trace.idPushCoefficient Q)

/-- Shuffling a cuff orbit complex with an independent cyclic bimodule `Q` commutes strictly with
cuff orbit contraction `contractOrbit F G`. -/
theorem orbitContract_external_shuffle_natural {A B E : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E) :
    (Trace.pushHom (orbitContractExternalCoeff F G Q)).comp
        (Trace.shuffle (Trace.orbitCoefficient F G) Q) =
      (Trace.shuffle ((Bimodule.diagonal A).twist (F.compFunctor G)) Q).comp
        ((Trace.contractOrbit F G).tensorMap (GComplex.Hom.id (Trace.complex Q))) := by
  have hnat := shuffle_natural_hom (DGFunctor.id A) (DGFunctor.id E)
    (asPushCoefficient (Trace.orbitContract F G)) (Trace.idPushCoefficient Q)
  rw [pushHom_asPushCoefficient, Trace.pushHom_id] at hnat
  exact hnat

/-- Over a field, cuff orbit contraction stabilized by an independent external factor `Q` is a
quasi-isomorphism on simultaneous normalized cyclic traces. -/
theorem orbitContract_external_pushHom_quasiIso {A B E : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E) :
    (Trace.pushHom (orbitContractExternalCoeff F G Q)).QuasiIso := by
  have hten :
      ((Trace.contractOrbit F G).tensorMap (GComplex.Hom.id (Trace.complex Q))).QuasiIso :=
    GComplex.Hom.tensorMap_quasiIso (Trace.contractOrbit_quasiIso F G)
      ((GComplex.Hom.id (Trace.complex Q)).quasiIso_of_bijective Function.bijective_id)
  have hrhs :
      ((Trace.shuffle ((Bimodule.diagonal A).twist (F.compFunctor G)) Q).comp
        ((Trace.contractOrbit F G).tensorMap (GComplex.Hom.id (Trace.complex Q)))).QuasiIso :=
    quasiIso_comp hten (Trace.shuffle_quasiIso _ Q)
  have hlhs :
      ((Trace.pushHom (orbitContractExternalCoeff F G Q)).comp
        (Trace.shuffle (Trace.orbitCoefficient F G) Q)).QuasiIso := by
    rw [orbitContract_external_shuffle_natural]
    exact hrhs
  have hcomp :
      (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH =
        (((Trace.pushHom (orbitContractExternalCoeff F G Q)).comp
          (Trace.shuffle (Trace.orbitCoefficient F G) Q)).comp
        (Trace.alexanderWhitney (Trace.orbitCoefficient F G) Q)).mapH := by
    refine LinearMap.ext fun η => ?_
    rw [GComplex.Hom.mapH_comp, GComplex.Hom.mapH_comp, shuffle_mapH_comp_aw_mapH]
  change Function.Bijective (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
  rw [hcomp]
  exact hlhs.comp (Trace.alexanderWhitney_quasiIso (Trace.orbitCoefficient F G) Q)

/-- Bidegree cohomology equivalence for cuff orbit contraction stabilized by an independent
external cyclic bimodule `Q`. -/
def orbitContractExternalHdegEquiv {A B E : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E) (h q : ℤ) :
    (Trace.complex ((Trace.orbitCoefficient F G).boxtimes Q)).Hdeg h q ≃ₗ[k]
      (Trace.complex (((Bimodule.diagonal A).twist (F.compFunctor G)).boxtimes Q)).Hdeg h q :=
  hdegEquivOfQuasiIso (Trace.pushHom (orbitContractExternalCoeff F G Q))
    (orbitContract_external_pushHom_quasiIso F G Q) h q

/-- Simultaneous Alexander–Whitney naturality for stabilized cuff orbit contraction
on cohomology. -/
theorem orbitContract_external_aw_mapH {A B E : DGCat k}
    (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E)
    (η : (Trace.complex ((Trace.orbitCoefficient F G).boxtimes Q)).H) :
    ((Trace.contractOrbit F G).tensorMap (GComplex.Hom.id (Trace.complex Q))).mapH
        ((Trace.alexanderWhitney (Trace.orbitCoefficient F G) Q).mapH η) =
      (Trace.alexanderWhitney ((Bimodule.diagonal A).twist (F.compFunctor G)) Q).mapH
        ((Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH η) := by
  have h := alexanderWhitney_mapH_natural (DGFunctor.id A) (DGFunctor.id E)
    (asPushCoefficient (Trace.orbitContract F G)) (Trace.idPushCoefficient Q) η
  rw [pushHom_asPushCoefficient, Trace.pushHom_id] at h
  exact h

/-- Master unifying assembly combining all four packages over a field `k`:
1. `NormalizedTraceFunctorialityPackage` (for the cuff orbit contraction),
2. `CyclicEilenbergZilberShufflePackage` (for external shuffles with an auxiliary factor `Q`),
3. `TwistedTraceDGCatUnitPackage` (for strict unital twisted & ordinary trace dg-categories), and
4. `TraceConeOrbitSlideBridge` (for cone triangles, residue beads, and closed-word slides). -/
structure CyclicTraceShuffleCategoryMaster {A₀ : DGBicat k}
    (M : A₀.BimoduleFamily) (T : A₀.StrictSeamTwist)
    {A B E : DGCat k} (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E) where
  /-- Strict associative and unital twisted/ordinary trace dg-category package. -/
  categoryPkg : TwistedTraceDGCatUnitPackage M T
  /-- Cone-identity, residue-bead, and closed-word slide bridge across cuff orbit contraction. -/
  coneOrbitSlide : TraceConeOrbitSlideBridge F G
  /-- Symmetric monoidal Eilenberg–Zilber shuffle package before cuff orbit contraction. -/
  sourceShuffle : CyclicEilenbergZilberShufflePackage (Trace.orbitCoefficient F G) Q
  /-- Symmetric monoidal Eilenberg–Zilber shuffle package after cuff orbit contraction. -/
  targetShuffle : CyclicEilenbergZilberShufflePackage
    ((Bimodule.diagonal A).twist (F.compFunctor G)) Q

namespace CyclicTraceShuffleCategoryMaster

variable {A₀ : DGBicat k} {M : A₀.BimoduleFamily} {T : A₀.StrictSeamTwist}
variable {A B E : DGCat k} {F : DGFunctor B A} {G : DGFunctor A B} {Q : Bimodule E E}

/-- Canonical constructor assembling all four packages from `(M, T, F, G, Q)`. -/
def build (M : A₀.BimoduleFamily) (T : A₀.StrictSeamTwist)
    (F : DGFunctor B A) (G : DGFunctor A B) (Q : Bimodule E E) :
    CyclicTraceShuffleCategoryMaster M T F G Q where
  categoryPkg := TwistedTraceDGCatUnitPackage.ofBimoduleFamily M T
  coneOrbitSlide := TraceConeOrbitSlideBridge.ofTransports F G
  sourceShuffle := CyclicEilenbergZilberShufflePackage.ofCoefficients _ Q
  targetShuffle := CyclicEilenbergZilberShufflePackage.ofCoefficients _ Q

/-- Master coherence theorem #1: twisted-trace composition decomposes through the Koszul braiding,
the Eilenberg–Zilber shuffle equivalence, and horizontal stacking, while `trace M` is strictly
dg-isomorphic to `twistedTrace M (StrictSeamTwist.identity A₀)` with uniform layer `CohHLE`
descent. -/
theorem master_category_ez_coherence (Ω : CyclicTraceShuffleCategoryMaster M T F G Q)
    (x y z : DGBicat.TwistedTraceObj M T.toSeamTwist)
    (ξ : ((DGBicat.twistedTraceHom M T.toSeamTwist y z).tensor
      (DGBicat.twistedTraceHom M T.toSeamTwist x y)).H)
    {upper : ℤ}
    (hLayer : ∀ n,
      (Trace.layerComplex (DGBicat.twistedTraceCoefficient M T.toSeamTwist x z) n).CohHLE upper) :
    (DGBicat.twistedTraceComp M T x y z).mapH ξ =
        (Trace.pushHom (DGBicat.twistedTraceComposeModule M T x y z)).mapH
          ((Ω.categoryPkg.stackShufflePackage x y z).cohomologyEquiv
            ((GComplex.koszulHom
              (DGBicat.twistedTraceHom M T.toSeamTwist y z)
              (DGBicat.twistedTraceHom M T.toSeamTwist x y)).mapH ξ)) ∧
      (DGBicat.twistedTraceHom M T.toSeamTwist x z).CohHLE upper ∧
      Ω.categoryPkg.toIdentity.comp Ω.categoryPkg.fromIdentity =
        DGFunctor.id (DGBicat.trace M) := by
  refine ⟨?_, twistedTraceHom_cohHLE_of_layers M T.toSeamTwist x z hLayer,
    Ω.categoryPkg.to_comp_from⟩
  change ((DGBicat.twistedTraceStack M T x y z).comp (GComplex.koszulHom _ _)).mapH ξ = _
  rw [GComplex.Hom.mapH_comp]
  exact Ω.categoryPkg.stack_mapH_factorization x y z _

/-- Master coherence theorem #2: external Eilenberg–Zilber shuffling, Künneth decomposition,
braided seam exchange, cuff orbit contraction, balanced evaluation pullback, and internal-layer
homological upper-bound descent all commute compatibly. -/
theorem master_orbit_shuffle_eval_coherence (Ω : CyclicTraceShuffleCategoryMaster M T F G Q)
    {V : GComplex k}
    (Ev : Trace.BalancedEval (((Bimodule.diagonal A).twist (F.compFunctor G)).boxtimes Q) V)
    (ξ : (Trace.complex (Trace.orbitCoefficient F G)).H) (η : (Trace.complex Q).H)
    {upper : ℤ}
    (hLayer : ∀ n,
      (Trace.layerComplex ((Trace.orbitCoefficient F G).boxtimes Q) n).CohHLE upper) :
    (pullbackBalancedEvalPush (orbitContractExternalCoeff F G Q) Ev).chainMap.mapH
          (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q (ξ ⊗ₜ[k] η)) =
        Ev.chainMap.mapH
          (kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
            (Ω.coneOrbitSlide.cohomologyEquiv ξ ⊗ₜ[k] η)) ∧
      (Trace.complex (((Bimodule.diagonal A).twist (F.compFunctor G)).boxtimes Q)).CohHLE upper ∧
      ((Trace.complex ((Bimodule.diagonal A).twist (F.compFunctor G))).tensor
        (Trace.complex Q)).CohHLE upper := by
  have h1 :
      (pullbackBalancedEvalPush (orbitContractExternalCoeff F G Q) Ev).chainMap.mapH
          (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q (ξ ⊗ₜ[k] η)) =
        Ev.chainMap.mapH
          (kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
            (Ω.coneOrbitSlide.cohomologyEquiv ξ ⊗ₜ[k] η)) := by
    rw [pullbackBalancedEvalPush_chainMap, GComplex.Hom.mapH_comp]
    have hnat :
        (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
            (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q (ξ ⊗ₜ[k] η)) =
          kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
            (TensorProduct.map (Trace.contractOrbit F G).mapH
              (GComplex.Hom.id (Trace.complex Q)).mapH (ξ ⊗ₜ[k] η)) := by
      have h0 := kunnethTraceEquiv_natural (DGFunctor.id A) (DGFunctor.id E)
        (asPushCoefficient (Trace.orbitContract F G)) (Trace.idPushCoefficient Q) (ξ ⊗ₜ[k] η)
      rw [pushHom_asPushCoefficient, Trace.pushHom_id] at h0
      exact h0
    change Ev.chainMap.mapH
        ((Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
          (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q (ξ ⊗ₜ[k] η))) = _
    rw [hnat, TensorProduct.map_tmul, GComplex.Hom.mapH_id]
    rfl
  have hsrc : (Trace.complex ((Trace.orbitCoefficient F G).boxtimes Q)).CohHLE upper :=
    Trace.cohHLE_of_layer _ hLayer
  have htgt :
      (Trace.complex (((Bimodule.diagonal A).twist (F.compFunctor G)).boxtimes Q)).CohHLE upper :=
    (cohHLE_iff_of_quasiIso (Trace.pushHom (orbitContractExternalCoeff F G Q))
      (orbitContract_external_pushHom_quasiIso F G Q) upper).mp hsrc
  have hten :
      ((Trace.complex ((Bimodule.diagonal A).twist (F.compFunctor G))).tensor
        (Trace.complex Q)).CohHLE upper :=
    (Ω.targetShuffle.cohHLE_iff upper).mp htgt
  exact ⟨h1, htgt, hten⟩

/-- Master coherence theorem #3: cone identity triangles, residue-bead cohomology classes, and
closed-word disk slides on `orbitCoefficient F G` transport simultaneously across cuff orbit
contraction and stabilize faithfully under the Künneth–Eilenberg–Zilber shuffle with any
cohomology class `ζ : (Trace.complex Q).H`. -/
theorem master_cone_bead_slide_orbit_coherence (Ω : CyclicTraceShuffleCategoryMaster M T F G Q)
    {C : DGCat k} {H : DGFunctor C A}
    (J : Bimodule.Hom (Bimodule.diagonal C)
      (((Trace.orbitCoefficient F G).restrictSource H).restrictTarget H))
    {X₁ Y K X : C.Obj} (CB : Trace.ConeBlocks X₁ Y K)
    {f : (C.Hom X X₁).V} {g : (C.Hom X₁ X).V}
    (hf : f ∈ (C.Hom X X₁).deg (-1) 0) (hg : g ∈ (C.Hom X₁ X).deg 1 0)
    (hdf : (C.Hom X X₁).d f = 0) (hdg : (C.Hom X₁ X).d g = 0)
    (hfg : C.compL X₁ X X₁ f g = C.id X₁) (hgf : C.compL X X₁ X g f = C.id X)
    {Sobj Qobj : C.Obj} (RB : Trace.ResidueBead Sobj Qobj)
    (DS : Trace.DiskSlide (Trace.orbitCoefficient F G))
    {a b : A.Obj} {q r : ℤ} {u : Trace.DiskArrow (C := A) a b q}
    (P : DS.Passage u) (v : Trace.DiskArrow (C := A) b a r)
    (ζ : (Trace.complex Q).H) :
    (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
          (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q
            ((Trace.pushHom J).mapH (Trace.identityClass K) ⊗ₜ[k] ζ)) =
        kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
          (((Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass Y) -
            (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass X)) ⊗ₜ[k] ζ) ∧
      Ω.coneOrbitSlide.cohomologyEquiv ((Trace.pushHom J).mapH
          ((Trace.complex (Bimodule.diagonal C)).cls
            (Trace.normalize (Bimodule.diagonal C) RB.rawCycle)
            (residueBead_normalizedCycle_closed RB))) =
        (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass Sobj) ∧
      (contractOrbitSlide F G DS).readingClass (u.comp v) =
        (contractOrbitSlide F G DS).readingClass (v.comp u) := by
  have hcone :
      (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
          (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q
            ((Trace.pushHom J).mapH (Trace.identityClass K) ⊗ₜ[k] ζ)) =
        kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
          (((Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass Y) -
            (Trace.pushHom (contractExteriorCoeff F G J)).mapH (Trace.identityClass X)) ⊗ₜ[k]
              ζ) := by
    have hnat :
        (Trace.pushHom (orbitContractExternalCoeff F G Q)).mapH
            (kunnethTraceEquiv (Trace.orbitCoefficient F G) Q
              ((Trace.pushHom J).mapH (Trace.identityClass K) ⊗ₜ[k] ζ)) =
          kunnethTraceEquiv ((Bimodule.diagonal A).twist (F.compFunctor G)) Q
            ((Trace.contractOrbit F G).mapH ((Trace.pushHom J).mapH (Trace.identityClass K)) ⊗ₜ[k]
              ζ) := by
      have h0 := kunnethTraceEquiv_natural (DGFunctor.id A) (DGFunctor.id E)
        (asPushCoefficient (Trace.orbitContract F G)) (Trace.idPushCoefficient Q)
        ((Trace.pushHom J).mapH (Trace.identityClass K) ⊗ₜ[k] ζ)
      rw [pushHom_asPushCoefficient, Trace.pushHom_id, TensorProduct.map_tmul,
        GComplex.Hom.mapH_id] at h0
      exact h0
    rw [hnat, coneBlocks_contractOrbit_identity_triangle F G J CB hf hg hdf hdg hfg hgf]
  exact ⟨hcone,
    Ω.coneOrbitSlide.residueBead_cohomologyEquiv J RB,
    (contractOrbitSlide_cut_class F G P v).2⟩

end CyclicTraceShuffleCategoryMaster

end MasterAssembly

end ExoticS4.Strict.CyclicTraceShuffleCategoryAssembly
