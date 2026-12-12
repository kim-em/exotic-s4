/-
Unified assembly of the skein lasagna module, diffeomorphism functoriality, Koszul signed-input
transport, four-ball radial compression and interior disk puncturing, framed torus parallel-pair
caps, Khovanov nullary-shell vacuum grading, scalar specialization, and the S⁴ rank-one
obstruction (MWW §§4–5; Paper X l.62–80, 202–210, 269–272; Paper F l.199–210, 1272–1302; G.3b).
-/
module

public import ExoticS4.Lib.Lasagna.Surface
public import ExoticS4.Lib.Lasagna.Filling
public import ExoticS4.Lib.Lasagna.Skein
public import ExoticS4.Lib.Lasagna.Module
public import ExoticS4.Lib.Lasagna.Map
public import ExoticS4.Lib.Lasagna.Ball
public import ExoticS4.Lib.Lasagna.Compress
public import ExoticS4.Lib.Lasagna.Puncture
public import ExoticS4.Lib.Lasagna.Sphere
public import ExoticS4.Lib.Lasagna.Torus
public import ExoticS4.Lib.Lasagna.Khovanov
public import ExoticS4.Lib.Lasagna.KhovanovVacuum
public import ExoticS4.Lib.Lasagna.SignedInputs
public import ExoticS4.Lib.Lasagna.Scalar

/-!
# Skein Lasagna Sphere Assembly

This module bridges the fourteen pure-library modules of `ExoticS4.Lib.Lasagna` into a single
cohesive mathematical assembly in five sections:

1. **Skein Lasagna Functoriality & Signed-Input Transport (`SkeinFunctorTransportPackage`):**
   Proves identity, composition, and inverse functor laws for `SurfaceData.map`,
   `SurfaceData.IsMapOf`, `Filling.map`, `Skein.map`, and `Skein.mapEquiv`; adds finite-sum and
   zero-label linearity in `Skein` and `LasagnaAlgebra`; proves symmetry, involution, even-degree
   triviality, and order-preserving triviality for `SignedInputs.signOfPositions` and
   `SignedInputs.sign` (explicitly connecting `SignedIsotopy.ordered` / `SignedSubst.ordered` to
   their homogeneous counterparts); and upgrades `SignedInputs.transport` to a functorial family
   of linear equivalences `transportEquiv` compatible with `SignedInputs.atOrder`.

2. **Four-Ball Radial Compression, Puncturing & S⁴ Rank-One (`SphereCompressionPackage`):**
   Proves group laws for `scaleDiffeo` and `Filling.scale`, deduces invariance of `A.ev` and
   `Skein.mk` under *every* positive scaling `t > 0` (`Skein.map (scaleDiffeo t ht) = id`),
   establishes linear and sequential two-disk puncturing laws for `Filling.DiskChart.puncture` and
   `DiskChart.after`, builds the linear map `cappedMap` from `H ∅` into `Skein A W o c` with
   chart-independence under `span_empty`, and combines ball compression with `Sphere` to establish
   `finrank ≤ 1`, empty-span surjectivity, pairwise linear dependence on `S⁴`, and transport of
   the rank-one bound to any manifold diffeomorphic to `standardS4`.

3. **Framed Torus Parallel-Pairs & Lasagna Theory Cap (`TorusCapLasagnaPackage`):**
   Establishes exact multiplicity cardinality (`2 * j` normal points), monotonicity, transversality
   of `torusGerm`, and closed-disk / open half-disk support of `Filling.torusPairs`; defines
   diffeomorphism pushforward `torusCapMap` of `TorusCap` and proves exact pushforward equivariance
   of `torusSurface`, `Filling.torusPairs`, and `LasagnaTheory.torusPairs`; constructs the explicit
   empty-link line equivalence `k ≃ₗ[k] T.algebra.H FramedLink.empty`; and derives proportionality
   and G.3b exotic-sphere detection from linearly independent torus parallel-pair classes.

4. **Khovanov Nullary-Shell Vacuum & Scalar Specialization (`KhovanovVacuumCertification` &
   `ScalarSpecializationPackage`):**
   Certifies homological degree-zero preservation for `KhovanovBallReading.ofNullaryShell` and
   `KhovanovBallReadings.eval` on the empty ball, discharges `KhovanovLasagnaLaws.empty_eval` from
   a normalized stationary radial reading via `KhovanovBallReading.vacuum_evaluate`, links
   `khovanovLasagnaAlgebra` with `ballEquiv` and `T.cobordismMap`, constructs the global
   diffeomorphism-invariant scalar evaluation functional `scalarSkeinEval` on *every* oriented
   four-manifold, and uses it to prove exact sharpness of the `S⁴` rank-one bound
   (`Skein (LasagnaAlgebra.scalar K) standardS4 o c ≃ₗ[K] K`, `rank = 1`, `finrank = 1`).

5. **Master Unifying Assembly (`SkeinLasagnaSphereSystem`):**
   Unifies all four packages for an arbitrary `LasagnaTheory k`, specializes to both
   `khovanovLasagnaTheory` and `LasagnaTheory.scalar`, and states the top-level master theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Lasagna.SkeinLasagnaSphereAssembly

open scoped Manifold ContDiff Topology BigOperators TensorProduct
open Metric Set Filter TauCeti.Manifold.Orientation
open CategoryTheory Gl2.Tangle Movie
open ExoticS4.Lasagna.SignedInputs

/-! ### Section 1: Skein Lasagna Functoriality & Signed-Input Transport Package -/

section FunctorialityAndTransport

section SurfaceAndFillingFunctor

variable {W₁ W₂ W₃ : Type}
  [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
  [TopologicalSpace W₃] [ChartedSpace E4 W₃] [IsManifold (𝓡 4) ∞ W₃]

omit [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁] in
/-- Pushing surface data forward along the identity equivalence is the identity. -/
@[simp] theorem surfaceData_map_refl (S : SurfaceData W₁) :
    S.map (Equiv.refl W₁) = S := by
  cases S
  simp [SurfaceData.map]

omit [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
  [TopologicalSpace W₃] [ChartedSpace E4 W₃] [IsManifold (𝓡 4) ∞ W₃] in
/-- Pushing surface data forward respects composition of equivalences. -/
theorem surfaceData_map_trans (S : SurfaceData W₁) (e₁ : W₁ ≃ W₂) (e₂ : W₂ ≃ W₃) :
    (S.map e₁).map e₂ = S.map (e₁.trans e₂) := by
  cases S
  simp [SurfaceData.map, Set.image_image]
  rfl

omit [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂] in
/-- The empty surface data pushes forward to the empty surface data. -/
@[simp] theorem surfaceData_map_empty (e : W₁ ≃ W₂) :
    (SurfaceData.empty W₁).map e = SurfaceData.empty W₂ := by
  simp [SurfaceData.empty, SurfaceData.map]

private theorem filling_ext {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)} {c : SurfaceData W₁}
    {F₁ F₂ : Filling H W₁ o c}
    (hn : F₁.n = F₂.n) (hchart : HEq F₁.chart F₂.chart)
    (hlink : HEq F₁.link F₂.link) (hlabel : HEq F₁.label F₂.label)
    (hsurf : F₁.surface = F₂.surface) : F₁ = F₂ := by
  cases F₁
  cases F₂
  cases hn
  cases hchart
  cases hlink
  cases hlabel
  cases hsurf
  rfl

omit [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁] in
/-- Every boundary surface germ is its own push-forward along the identity equivalence. -/
theorem isMapOf_refl (c : SurfaceData W₁) : c.IsMapOf (Equiv.refl W₁) c :=
  Eventually.of_forall fun _ => ⟨rfl, Iff.rfl⟩

omit [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
  [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
  [ChartedSpace E4 W₃] [IsManifold (𝓡 4) ∞ W₃] in
/-- Boundary-condition transport along homeomorphisms composes transitively. -/
theorem isMapOf_trans {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂} {c₃ : SurfaceData W₃}
    {φ₁ : W₁ ≃ₜ W₂} {φ₂ : W₂ ≃ₜ W₃}
    (h₁ : c₂.IsMapOf φ₁.toEquiv c₁) (h₂ : c₃.IsMapOf φ₂.toEquiv c₂) :
    c₃.IsMapOf (φ₁.trans φ₂).toEquiv c₁ := by
  have h₁' := eventually_cocompact_symm φ₂ h₁
  filter_upwards [h₂, h₁'] with x hx₂ hx₁
  exact ⟨hx₂.1.trans hx₁.1, hx₂.2.trans hx₁.2⟩

/-- Orientation preservation holds everywhere for the identity diffeomorphism. -/
theorem isOrientationPreservingAt_diffeo_refl
    (o : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)) (x : W₁) :
    IsOrientationPreservingAt o o (Diffeomorph.refl (𝓡 4) W₁ ∞) x :=
  isOrientationPreservingAt_id o x

/-- Orientation preservation composes along a composition of diffeomorphisms. -/
theorem isOrientationPreservingAt_diffeo_trans
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {o₃ : TauCeti.Manifold.Orientation (𝓡 4) W₃ (Fin 4)}
    {φ₁ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂} {φ₂ : W₂ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₃}
    (hφ₁ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ₁ x)
    (hφ₂ : ∀ x, IsOrientationPreservingAt o₂ o₃ φ₂ x) (x : W₁) :
    IsOrientationPreservingAt o₁ o₃ (φ₁.trans φ₂) x :=
  (hφ₂ (φ₁ x)).comp (hφ₁ x)

/-- Orientation preservation passes to the inverse of a diffeomorphism. -/
theorem isOrientationPreservingAt_diffeo_symm
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂}
    (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x) (x' : W₂) :
    IsOrientationPreservingAt o₂ o₁ φ.symm x' :=
  (hφ (φ.symm x')).diffeomorph_symm (by simp)

/-- Pushing a lasagna filling forward along the identity diffeomorphism returns the same filling. -/
theorem filling_map_refl {H : FramedLink → Type}
    {o : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)} {c : SurfaceData W₁}
    (F : Filling H W₁ o c)
    (hφ : ∀ x, IsOrientationPreservingAt o o (Diffeomorph.refl (𝓡 4) W₁ ∞) x)
    (hc : c.IsMapOf (Diffeomorph.refl (𝓡 4) W₁ ∞).toEquiv c) :
    F.map (Diffeomorph.refl (𝓡 4) W₁ ∞) hφ hc = F :=
  filling_ext rfl HEq.rfl HEq.rfl HEq.rfl (surfaceData_map_refl F.surface)

/-- Pushing a lasagna filling forward respects composition of orientation-preserving
diffeomorphisms. -/
theorem filling_map_trans {H : FramedLink → Type}
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {o₃ : TauCeti.Manifold.Orientation (𝓡 4) W₃ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂} {c₃ : SurfaceData W₃}
    (F : Filling H W₁ o₁ c₁)
    (φ₁ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ₁ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ₁ x)
    (hc₁ : c₂.IsMapOf φ₁.toEquiv c₁)
    (φ₂ : W₂ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₃) (hφ₂ : ∀ x, IsOrientationPreservingAt o₂ o₃ φ₂ x)
    (hc₂ : c₃.IsMapOf φ₂.toEquiv c₂) :
    (F.map φ₁ hφ₁ hc₁).map φ₂ hφ₂ hc₂ =
      F.map (φ₁.trans φ₂) (isOrientationPreservingAt_diffeo_trans hφ₁ hφ₂)
        (isMapOf_trans (φ₁ := φ₁.toHomeomorph) (φ₂ := φ₂.toHomeomorph) hc₁ hc₂) :=
  filling_ext rfl HEq.rfl HEq.rfl HEq.rfl
    (surfaceData_map_trans F.surface φ₁.toEquiv φ₂.toEquiv)

/-- Pushing the empty filling forward along an orientation-preserving diffeomorphism yields the
empty filling of the target manifold. -/
theorem filling_map_empty {H : FramedLink → Type}
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂}
    (hc₁ : ∀ᶠ x in cocompact W₁, (0 : E2) = c₁.f x ∧ x ∉ c₁.carrier)
    (hc₂ : ∀ᶠ x in cocompact W₂, (0 : E2) = c₂.f x ∧ x ∉ c₂.carrier)
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hmap : c₂.IsMapOf φ.toEquiv c₁) :
    (Filling.empty H o₁ c₁ hc₁).map φ hφ hmap = Filling.empty H o₂ c₂ hc₂ :=
  filling_ext rfl (heq_of_eq (funext fun i => i.elim0)) HEq.rfl HEq.rfl
    (surfaceData_map_empty φ.toEquiv)

/-- `Filling.map` does not depend on the proof terms for orientation preservation or boundary
compatibility. -/
theorem filling_map_proof_irrel {H : FramedLink → Type}
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂}
    (F : Filling H W₁ o₁ c₁) (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂)
    (hφ₁ hφ₂ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc₁ hc₂ : c₂.IsMapOf φ.toEquiv c₁) :
    F.map φ hφ₁ hc₁ = F.map φ hφ₂ hc₂ := rfl

end SurfaceAndFillingFunctor

section SkeinFunctorAndMultilinearity

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k}
  {W₁ W₂ W₃ : Type}
  [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
  [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
  [TopologicalSpace W₃] [ChartedSpace E4 W₃] [IsManifold (𝓡 4) ∞ W₃]
  {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
  {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
  {o₃ : TauCeti.Manifold.Orientation (𝓡 4) W₃ (Fin 4)}
  {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂} {c₃ : SurfaceData W₃}

/-- A lasagna algebra evaluates any ball filling with a zero label to zero. -/
theorem lasagnaAlgebra_ev_update_zero {ℓ : FramedLink}
    (G : BallFilling A.H ℓ) (i : Fin G.n) :
    A.ev (G.updateLabel i 0) = 0 := by
  have h := A.ev_update_smul G i (0 : k) 0
  simpa using h

/-- A lasagna algebra evaluation is additive over finite sums in any input slot. -/
theorem lasagnaAlgebra_ev_update_sum {ι : Type*} {ℓ : FramedLink}
    (G : BallFilling A.H ℓ) (i : Fin G.n) (s : Finset ι) (v : ι → A.H (G.link i)) :
    A.ev (G.updateLabel i (∑ a ∈ s, v a)) = ∑ a ∈ s, A.ev (G.updateLabel i (v a)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using lasagnaAlgebra_ev_update_zero (A := A) G i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, A.ev_update_add, ih]

/-- Replacing any input label by zero kills the skein class of a filling. -/
theorem skein_mk_updateLabel_zero (F : Filling A.H W₁ o₁ c₁) (i : Fin F.n) :
    Skein.mk (A := A) (F.updateLabel i 0) = 0 := by
  have h := Skein.mk_updateLabel_smul (A := A) F i (0 : k) 0
  simpa using h

/-- The skein class of a filling is additive over finite sums in any input slot. -/
theorem skein_mk_updateLabel_sum {ι : Type*}
    (F : Filling A.H W₁ o₁ c₁) (i : Fin F.n) (s : Finset ι) (v : ι → A.H (F.link i)) :
    Skein.mk (A := A) (F.updateLabel i (∑ a ∈ s, v a)) =
      ∑ a ∈ s, Skein.mk (A := A) (F.updateLabel i (v a)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using skein_mk_updateLabel_zero (A := A) F i
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Skein.mk_updateLabel_add, ih]

/-- The skein map induced by the identity diffeomorphism is the identity linear map. -/
theorem skein_map_refl
    (hφ : ∀ x, IsOrientationPreservingAt o₁ o₁ (Diffeomorph.refl (𝓡 4) W₁ ∞) x)
    (hc : c₁.IsMapOf (Diffeomorph.refl (𝓡 4) W₁ ∞).toEquiv c₁) :
    Skein.map (A := A) (Diffeomorph.refl (𝓡 4) W₁ ∞) hφ hc = LinearMap.id := by
  refine Skein.hom_ext fun F => ?_
  simp only [Skein.map_mk, LinearMap.id_apply, filling_map_refl]

/-- The skein map is strictly functorial with respect to composition of diffeomorphisms. -/
theorem skein_map_trans
    (φ₁ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ₁ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ₁ x)
    (hc₁ : c₂.IsMapOf φ₁.toEquiv c₁)
    (φ₂ : W₂ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₃) (hφ₂ : ∀ x, IsOrientationPreservingAt o₂ o₃ φ₂ x)
    (hc₂ : c₃.IsMapOf φ₂.toEquiv c₂) :
    (Skein.map (A := A) φ₂ hφ₂ hc₂).comp (Skein.map (A := A) φ₁ hφ₁ hc₁) =
      Skein.map (A := A) (φ₁.trans φ₂)
        (isOrientationPreservingAt_diffeo_trans hφ₁ hφ₂)
        (isMapOf_trans (φ₁ := φ₁.toHomeomorph) (φ₂ := φ₂.toHomeomorph) hc₁ hc₂) := by
  refine Skein.hom_ext fun F => ?_
  rw [LinearMap.comp_apply, Skein.map_mk, Skein.map_mk]
  exact (congrArg Skein.mk (filling_map_trans F φ₁ hφ₁ hc₁ φ₂ hφ₂ hc₂)).trans
    (Skein.map_mk (A := A) (φ₁.trans φ₂) _ _ F).symm

/-- Pushing the class of the empty filling forward along an orientation-preserving diffeomorphism
yields the class of the empty filling on the target manifold. -/
theorem skein_map_mk_empty
    (hc₁ : ∀ᶠ x in cocompact W₁, (0 : E2) = c₁.f x ∧ x ∉ c₁.carrier)
    (hc₂ : ∀ᶠ x in cocompact W₂, (0 : E2) = c₂.f x ∧ x ∉ c₂.carrier)
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hmap : c₂.IsMapOf φ.toEquiv c₁) :
    Skein.map (A := A) φ hφ hmap (Skein.mk (Filling.empty A.H o₁ c₁ hc₁)) =
      Skein.mk (Filling.empty A.H o₂ c₂ hc₂) := by
  rw [Skein.map_mk, filling_map_empty]

/-- The skein equivalence induced by the identity diffeomorphism is `LinearEquiv.refl`. -/
theorem skein_mapEquiv_refl
    (hφ : ∀ x, IsOrientationPreservingAt o₁ o₁ (Diffeomorph.refl (𝓡 4) W₁ ∞) x)
    (hc : c₁.IsMapOf (Diffeomorph.refl (𝓡 4) W₁ ∞).toEquiv c₁) :
    Skein.mapEquiv (A := A) (Diffeomorph.refl (𝓡 4) W₁ ∞) hφ hc =
      LinearEquiv.refl k (Skein A W₁ o₁ c₁) := by
  ext x
  exact LinearMap.congr_fun (skein_map_refl (A := A) hφ hc) x

/-- The skein equivalence respects composition of orientation-preserving diffeomorphisms. -/
theorem skein_mapEquiv_trans
    (φ₁ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ₁ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ₁ x)
    (hc₁ : c₂.IsMapOf φ₁.toEquiv c₁)
    (φ₂ : W₂ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₃) (hφ₂ : ∀ x, IsOrientationPreservingAt o₂ o₃ φ₂ x)
    (hc₂ : c₃.IsMapOf φ₂.toEquiv c₂) :
    (Skein.mapEquiv (A := A) φ₁ hφ₁ hc₁).trans (Skein.mapEquiv (A := A) φ₂ hφ₂ hc₂) =
      Skein.mapEquiv (A := A) (φ₁.trans φ₂)
        (isOrientationPreservingAt_diffeo_trans hφ₁ hφ₂)
        (isMapOf_trans (φ₁ := φ₁.toHomeomorph) (φ₂ := φ₂.toHomeomorph) hc₁ hc₂) := by
  ext x
  exact LinearMap.congr_fun (skein_map_trans (A := A) φ₁ hφ₁ hc₁ φ₂ hφ₂ hc₂) x

/-- The inverse of a skein diffeomorphism equivalence is the equivalence induced by `φ.symm`. -/
theorem skein_mapEquiv_symm
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc : c₂.IsMapOf φ.toEquiv c₁) :
    (Skein.mapEquiv (A := A) φ hφ hc).symm =
      Skein.mapEquiv (A := A) φ.symm
        (isOrientationPreservingAt_diffeo_symm hφ)
        (SurfaceData.IsMapOf.symm (φ := φ.toHomeomorph) hc) := by
  ext x
  rfl

/-- Naturality of `Skein.lift` with respect to diffeomorphism pushforward `Skein.map`. -/
theorem skein_lift_comp_map {M : Type} [AddCommGroup M] [Module k M]
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc : c₂.IsMapOf φ.toEquiv c₁)
    (ψ : Filling A.H W₂ o₂ c₂ → M)
    (h_iso : ∀ F F' (ε : ℤˣ), F.SignedIsotopy A.grade F' ε → ψ F = ((ε : ℤ) : k) • ψ F')
    (h_subst : ∀ (F : Filling A.H W₂ o₂ c₂) (i : Fin F.n) (G : BallFilling A.H (F.link i))
      (F' : Filling A.H W₂ o₂ c₂) (ε : ℤˣ), G.IsInUnitBall → F.SignedSubst A.grade i G F' ε →
      A.ev G = F.label i → ψ F = ((ε : ℤ) : k) • ψ F')
    (h_add : ∀ (F : Filling A.H W₂ o₂ c₂) (i : Fin F.n) (v w : A.H (F.link i)),
      ψ (F.updateLabel i (v + w)) = ψ (F.updateLabel i v) + ψ (F.updateLabel i w))
    (h_smul : ∀ (F : Filling A.H W₂ o₂ c₂) (i : Fin F.n) (a : k) (v : A.H (F.link i)),
      ψ (F.updateLabel i (a • v)) = a • ψ (F.updateLabel i v)) :
    (Skein.lift ψ h_iso h_subst h_add h_smul).comp (Skein.map (A := A) φ hφ hc) =
      Skein.lift (fun F => ψ (F.map φ hφ hc))
        (fun _ _ _ h => h_iso _ _ _ (h.map hφ hc))
        (fun _ _ _ _ _ hG h hv => h_subst _ _ _ _ _ hG (h.map hφ hc) hv)
        (fun F i v w => h_add (F.map φ hφ hc) i v w)
        (fun F i a v => h_smul (F.map φ hφ hc) i a v) := by
  refine Skein.hom_ext fun F => ?_
  rw [LinearMap.comp_apply, Skein.map_mk, Skein.lift_mk]
  exact (Skein.lift_mk (fun G => ψ (G.map φ hφ hc)) _ _ _ _ F).symm

/-- Diffeomorphism pushforward is equivariant with respect to signed isotopy relations. -/
theorem skein_map_signedIsotopy
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc : c₂.IsMapOf φ.toEquiv c₁)
    {F F' : Filling A.H W₁ o₁ c₁} {ε : ℤˣ} (h : F.SignedIsotopy A.grade F' ε) :
    Skein.map (A := A) φ hφ hc (Skein.mk F) =
      ((ε : ℤ) : k) • Skein.map (A := A) φ hφ hc (Skein.mk F') := by
  rw [Skein.map_mk, Skein.map_mk]
  exact Skein.mk_eq_of_signedIsotopy (h.map hφ hc)

/-- Diffeomorphism pushforward is equivariant with respect to signed ball substitution. -/
theorem skein_map_signedSubst
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc : c₂.IsMapOf φ.toEquiv c₁)
    {F : Filling A.H W₁ o₁ c₁} {i : Fin F.n} {G : BallFilling A.H (F.link i)}
    {F' : Filling A.H W₁ o₁ c₁} {ε : ℤˣ}
    (hG : G.IsInUnitBall) (h : F.SignedSubst A.grade i G F' ε) (hv : A.ev G = F.label i) :
    Skein.map (A := A) φ hφ hc (Skein.mk F) =
      ((ε : ℤ) : k) • Skein.map (A := A) φ hφ hc (Skein.mk F') := by
  rw [Skein.map_mk, Skein.map_mk]
  exact Skein.mk_eq_of_signedSubst hG (h.map hφ hc) hv

/-- A bundled orientation-preserving diffeomorphism between four-manifolds with compatible
boundary surface germs. -/
structure OrientedBoundaryDiffeo
    (W₁ : Type) [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    (o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)) (c₁ : SurfaceData W₁)
    (W₂ : Type) [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    (o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)) (c₂ : SurfaceData W₂) where
  /-- The underlying smooth diffeomorphism. -/
  diffeo : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂
  /-- Orientation preservation at every point. -/
  orient : ∀ x, IsOrientationPreservingAt o₁ o₂ diffeo x
  /-- Boundary-germ compatibility outside a compact set. -/
  boundary : c₂.IsMapOf diffeo.toEquiv c₁

namespace OrientedBoundaryDiffeo

/-- The identity oriented boundary diffeomorphism. -/
def refl (W : Type) [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W) :
    OrientedBoundaryDiffeo W o c W o c where
  diffeo := Diffeomorph.refl (𝓡 4) W ∞
  orient := isOrientationPreservingAt_diffeo_refl o
  boundary := isMapOf_refl c

/-- Composition of oriented boundary diffeomorphisms. -/
def trans (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂)
    (g : OrientedBoundaryDiffeo W₂ o₂ c₂ W₃ o₃ c₃) :
    OrientedBoundaryDiffeo W₁ o₁ c₁ W₃ o₃ c₃ where
  diffeo := f.diffeo.trans g.diffeo
  orient := isOrientationPreservingAt_diffeo_trans f.orient g.orient
  boundary := isMapOf_trans (φ₁ := f.diffeo.toHomeomorph) (φ₂ := g.diffeo.toHomeomorph)
    f.boundary g.boundary

/-- Inverse of an oriented boundary diffeomorphism. -/
def symm (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂) :
    OrientedBoundaryDiffeo W₂ o₂ c₂ W₁ o₁ c₁ where
  diffeo := f.diffeo.symm
  orient := isOrientationPreservingAt_diffeo_symm f.orient
  boundary := SurfaceData.IsMapOf.symm (φ := f.diffeo.toHomeomorph) f.boundary

/-- The induced linear equivalence on skein lasagna modules. -/
def toSkeinEquiv (A : LasagnaAlgebra k) (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂) :
    Skein A W₁ o₁ c₁ ≃ₗ[k] Skein A W₂ o₂ c₂ :=
  Skein.mapEquiv f.diffeo f.orient f.boundary

@[simp] theorem toSkeinEquiv_mk (A : LasagnaAlgebra k)
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂) (F : Filling A.H W₁ o₁ c₁) :
    f.toSkeinEquiv A (Skein.mk F) = Skein.mk (F.map f.diffeo f.orient f.boundary) :=
  Skein.mapEquiv_mk f.diffeo f.orient f.boundary F

theorem toSkeinEquiv_refl (A : LasagnaAlgebra k) :
    (refl W₁ o₁ c₁).toSkeinEquiv A = LinearEquiv.refl k (Skein A W₁ o₁ c₁) :=
  skein_mapEquiv_refl (A := A) _ _

theorem toSkeinEquiv_trans (A : LasagnaAlgebra k)
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂)
    (g : OrientedBoundaryDiffeo W₂ o₂ c₂ W₃ o₃ c₃) :
    (f.toSkeinEquiv A).trans (g.toSkeinEquiv A) = (f.trans g).toSkeinEquiv A :=
  skein_mapEquiv_trans (A := A) f.diffeo f.orient f.boundary g.diffeo g.orient g.boundary

theorem toSkeinEquiv_symm (A : LasagnaAlgebra k)
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂) :
    (f.toSkeinEquiv A).symm = f.symm.toSkeinEquiv A :=
  skein_mapEquiv_symm (A := A) f.diffeo f.orient f.boundary

end OrientedBoundaryDiffeo

end SkeinFunctorAndMultilinearity

section SignedInputKoszulAlgebra

variable {B : Type*} [Fintype B] (h : B → ℤ) {n : ℕ}

omit [Fintype B] in
/-- Comparing a position key with itself gives pairwise sign `1`. -/
theorem pairSignOfPositions_self (a : B → ℕ) (p : Sym2 B) :
    pairSignOfPositions h a a p = 1 :=
  p.ind fun x y => by
    simp only [pairSignOfPositions, Sym2.lift_mk]
    split_ifs with hc
    · exfalso
      rcases hc.2.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact lt_asymm h₁ h₂
    · rfl

/-- Comparing a position key with itself gives total Koszul sign `1`. -/
@[simp] theorem signOfPositions_self (a : B → ℕ) :
    signOfPositions h a a = 1 := by
  unfold signOfPositions
  exact Finset.prod_eq_one fun p _ => pairSignOfPositions_self h a p

omit [Fintype B] in
/-- The pairwise Koszul sign is symmetric in the two position keys. -/
theorem pairSignOfPositions_symm (a b : B → ℕ) (p : Sym2 B) :
    pairSignOfPositions h a b p = pairSignOfPositions h b a p :=
  p.ind fun x y => by
    simp only [pairSignOfPositions, Sym2.lift_mk]
    have hiff : (a x < a y ∧ b y < b x ∨ a y < a x ∧ b x < b y) ↔
        (b x < b y ∧ a y < a x ∨ b y < b x ∧ a x < a y) := by tauto
    simp only [hiff]

/-- The total Koszul sign is symmetric in the two position keys. -/
theorem signOfPositions_symm (a b : B → ℕ) :
    signOfPositions h a b = signOfPositions h b a := by
  unfold signOfPositions
  refine Finset.prod_congr rfl fun p _ => pairSignOfPositions_symm h a b p

/-- The Koszul sign between two enumerations is symmetric. -/
theorem sign_symm (a b : Fin n ≃ B) : sign h a b = sign h b a :=
  signOfPositions_symm h _ _

/-- Every Koszul sign squares to `1` in `ℤˣ`. -/
theorem sign_mul_self (a b : Fin n ≃ B) : sign h a b * sign h a b = 1 := by
  calc
    sign h a b * sign h a b = sign h b a * sign h a b := by rw [sign_symm h a b]
    _ = sign h a a := (sign_comp h a b a).symm
    _ = 1 := sign_self h a

/-- If every input ball has even homological degree, all position Koszul signs are `1`. -/
theorem signOfPositions_eq_one_of_even (heven : ∀ x, h x % 2 = 0) (a b : B → ℕ) :
    signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => p.ind fun x y => ?_
  simp [pairSignOfPositions, heven x]

/-- If every input ball has even homological degree, all enumeration Koszul signs are `1`. -/
theorem sign_eq_one_of_even (heven : ∀ x, h x % 2 = 0) (a b : Fin n ≃ B) :
    sign h a b = 1 :=
  signOfPositions_eq_one_of_even h heven _ _

/-- If two position keys preserve strict order on all pairs, their Koszul sign is `1`. -/
theorem signOfPositions_eq_one_of_order_agree (a b : B → ℕ)
    (hord : ∀ x y, a x < a y → ¬ b y < b x) :
    signOfPositions h a b = 1 := by
  unfold signOfPositions
  refine Finset.prod_eq_one fun p _ => p.ind fun x y => ?_
  simp only [pairSignOfPositions, Sym2.lift_mk]
  split_ifs with hc
  · exfalso
    rcases hc.2.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hord x y h₁ h₂
    · exact hord y x h₁ h₂
  · rfl

/-- Order-preserving reindexing `StrictMono e` has Koszul sign `1`, showing that
`Filling.SignedIsotopy.ordered` agrees with the homogeneous Koszul sign formula. -/
theorem signOfPositions_fin_strictMono {m : ℕ} (deg : Fin n → ℤ) (e : Fin n ≃ Fin m)
    (he : StrictMono e) :
    signOfPositions deg Fin.val (Fin.val ∘ e) = 1 :=
  signOfPositions_eq_one_of_order_agree deg Fin.val (Fin.val ∘ e) fun _ _ hxy hyx =>
    lt_asymm (he (Fin.lt_def.mpr hxy)) (Fin.lt_def.mp hyx)

/-- Graft-order substitution `StrictMono (graftPosition i ∘ e)` has Koszul sign `1`, showing that
`Filling.SignedSubst.ordered` agrees with the homogeneous Koszul sign formula. -/
theorem signOfPositions_graft_strictMono {m p : ℕ} (i : Fin n)
    (deg : {j : Fin n // j ≠ i} ⊕ Fin m → ℤ)
    (e : Fin p ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (he : StrictMono (Filling.graftPosition i ∘ e)) :
    signOfPositions deg (Filling.graftPosition i) (Fin.val ∘ e.symm) = 1 := by
  refine signOfPositions_eq_one_of_order_agree deg _ _ fun x y hxy hyx => ?_
  have hlt : e.symm y < e.symm x := Fin.lt_def.mpr hyx
  have hmono := he hlt
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  exact lt_asymm hxy hmono

variable (k : Type*) [CommRing k] (M : B → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- Upgrade `SignedInputs.transport` to a linear equivalence between ordered tensor products. -/
def transportEquiv (a b : Fin n ≃ B) :
    (⨂[k] j, M (a j)) ≃ₗ[k] ⨂[k] j, M (b j) :=
  LinearEquiv.ofLinearMap (transport h k M a b) (transport h k M b a)
    (LinearMap.ext fun v => (transport_comp h k M b a b v).trans (transport_self h k M b v))
    (LinearMap.ext fun v => (transport_comp h k M a b a v).trans (transport_self h k M a v))

@[simp] theorem transportEquiv_apply (a b : Fin n ≃ B) (v : ⨂[k] j, M (a j)) :
    transportEquiv h k M a b v = transport h k M a b v := rfl

@[simp] theorem transportEquiv_symm (a b : Fin n ≃ B) :
    (transportEquiv h k M a b).symm = transportEquiv h k M b a := rfl

@[simp] theorem transportEquiv_refl (a : Fin n ≃ B) :
    transportEquiv h k M a a = LinearEquiv.refl k _ := by
  ext v
  exact transport_self h k M a v

theorem transportEquiv_trans (a b c : Fin n ≃ B) :
    (transportEquiv h k M a b).trans (transportEquiv h k M b c) = transportEquiv h k M a c := by
  ext v
  exact transport_comp h k M a b c v

theorem transportEquiv_tprod (a b : Fin n ≃ B) (x : ∀ i, M i) :
    transportEquiv h k M a b (⨂ₜ[k] j, x (a j)) =
      ((sign h a b : ℤ) : k) • (⨂ₜ[k] j, x (b j)) :=
  transport_tprod h k M a b x

/-- Reading a decoration in order `a` and then re-reading it in order `b` equals `transportEquiv`
from `a` to `b`. -/
theorem atOrder_symm_trans_atOrder (a b : Fin (Fintype.card B) ≃ B) :
    (atOrder h k M a).symm.trans (atOrder h k M b) = transportEquiv h k M a b := by
  ext t
  rfl

/-- Postcomposing an order-independent linear evaluation on decorations with any linear map
preserves order independence. -/
theorem evaluation_independent_comp {N P : Type*} [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (f : N →ₗ[k] P)
    (op : ∀ a : Fin (Fintype.card B) ≃ B, (⨂[k] j, M (a j)) →ₗ[k] N)
    (natural : ∀ a b, op b ∘ₗ transport h k M a b = op a)
    (a b : Fin (Fintype.card B) ≃ B) :
    (f ∘ₗ op b) ∘ₗ (atOrder h k M b).toLinearMap =
      (f ∘ₗ op a) ∘ₗ (atOrder h k M a).toLinearMap := by
  refine evaluation_independent h k M (fun c => f ∘ₗ op c) (fun c d => ?_) a b
  rw [LinearMap.comp_assoc, natural c d]

end SignedInputKoszulAlgebra

/-- **Package 1: Diffeomorphism-Equivariant Skein Functor & Koszul Signed-Input Transport.**
Unifies `LasagnaAlgebra`, `Skein` quotient relations (`mk_eq_of_signedIsotopy`,
`mk_eq_of_isotopic`, `mk_eq_of_signedSubst`), diffeomorphism pushforward (`Filling.map`,
`IsFramedSurface.map`, `Skein.mapEquiv`), and ordered homogeneous tensor transport
(`SignedInputs.transport`, `transportEquiv`, `decorations`, `atOrder`). -/
structure SkeinFunctorTransportPackage (k : Type) [CommRing k] where
  /-- The underlying lasagna algebra. -/
  algebra : LasagnaAlgebra k
  /-- Functoriality on identity oriented boundary diffeomorphisms. -/
  mapEquiv_refl : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W),
    (OrientedBoundaryDiffeo.refl W o c).toSkeinEquiv algebra =
      LinearEquiv.refl k (Skein algebra W o c)
  /-- Functoriality on composite oriented boundary diffeomorphisms. -/
  mapEquiv_trans : ∀ {W₁ W₂ W₃ : Type}
    [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    [TopologicalSpace W₃] [ChartedSpace E4 W₃] [IsManifold (𝓡 4) ∞ W₃]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {o₃ : TauCeti.Manifold.Orientation (𝓡 4) W₃ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂} {c₃ : SurfaceData W₃}
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂)
    (g : OrientedBoundaryDiffeo W₂ o₂ c₂ W₃ o₃ c₃),
    (f.toSkeinEquiv algebra).trans (g.toSkeinEquiv algebra) =
      (f.trans g).toSkeinEquiv algebra
  /-- Equivariance under signed isotopy relations. -/
  signedIsotopy_equivariant : ∀ {W₁ W₂ : Type}
    [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂}
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂)
    {F F' : Filling algebra.H W₁ o₁ c₁} {ε : ℤˣ},
    F.SignedIsotopy algebra.grade F' ε →
    f.toSkeinEquiv algebra (Skein.mk F) =
      ((ε : ℤ) : k) • f.toSkeinEquiv algebra (Skein.mk F')
  /-- Equivariance under signed ball substitution relations. -/
  signedSubst_equivariant : ∀ {W₁ W₂ : Type}
    [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂}
    (f : OrientedBoundaryDiffeo W₁ o₁ c₁ W₂ o₂ c₂)
    {F : Filling algebra.H W₁ o₁ c₁} {i : Fin F.n} {G : BallFilling algebra.H (F.link i)}
    {F' : Filling algebra.H W₁ o₁ c₁} {ε : ℤˣ},
    G.IsInUnitBall → F.SignedSubst algebra.grade i G F' ε → algebra.ev G = F.label i →
    f.toSkeinEquiv algebra (Skein.mk F) =
      ((ε : ℤ) : k) • f.toSkeinEquiv algebra (Skein.mk F')
  /-- Koszul transport coherence across arbitrary homogeneous input enumerations. -/
  transport_coherence : ∀ {B : Type} [Fintype B] (deg : B → ℤ)
    (links : B → FramedLink) (a b c : Fin (Fintype.card B) ≃ B),
    (transportEquiv deg k (fun x => algebra.grade (links x) (deg x)) a b).trans
      (transportEquiv deg k (fun x => algebra.grade (links x) (deg x)) b c) =
      transportEquiv deg k (fun x => algebra.grade (links x) (deg x)) a c

/-- Every `LasagnaAlgebra k` canonically determines a `SkeinFunctorTransportPackage k`. -/
def SkeinFunctorTransportPackage.canonical {k : Type} [CommRing k]
    (A : LasagnaAlgebra k) : SkeinFunctorTransportPackage k where
  algebra := A
  mapEquiv_refl _ _ := OrientedBoundaryDiffeo.toSkeinEquiv_refl A
  mapEquiv_trans f g := OrientedBoundaryDiffeo.toSkeinEquiv_trans A f g
  signedIsotopy_equivariant f := fun h => skein_map_signedIsotopy f.diffeo f.orient f.boundary h
  signedSubst_equivariant f := fun hG h hv =>
    skein_map_signedSubst f.diffeo f.orient f.boundary hG h hv
  transport_coherence deg links a b c :=
    transportEquiv_trans deg k (fun x => A.grade (links x) (deg x)) a b c

end FunctorialityAndTransport

/-! ### Section 2: Four-Ball Radial Compression, Puncturing & S⁴ Rank-One Package -/

section BallCompressionPunctureSphere

section ScalingAndBallEquiv

/-- Scaling by `1` is the identity diffeomorphism of `ℝ⁴`. -/
theorem scaleDiffeo_one :
    scaleDiffeo 1 one_pos = Diffeomorph.refl (𝓡 4) E4 ∞ := by
  ext y
  simp [scaleDiffeo_apply]

/-- Positive radial scalings compose multiplicatively. -/
theorem scaleDiffeo_trans (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (scaleDiffeo s hs).trans (scaleDiffeo t ht) = scaleDiffeo (t * s) (mul_pos ht hs) := by
  ext y
  simp [scaleDiffeo_apply, mul_smul]

/-- The inverse of a positive radial scaling is scaling by its reciprocal. -/
theorem scaleDiffeo_symm (t : ℝ) (ht : 0 < t) :
    (scaleDiffeo t ht).symm = scaleDiffeo t⁻¹ (inv_pos.2 ht) := by
  ext y
  simp [scaleDiffeo_apply]

/-- Scaling a ball filling by `1` is the identity. -/
theorem filling_scale_one {H : FramedLink → Type} {ℓ : FramedLink}
    (G : BallFilling H ℓ) : G.scale 1 one_pos = G := by
  obtain ⟨n, chart, link, label, ⟨S, f⟩, _, _, _, _, _⟩ := G
  refine filling_ext rfl (heq_of_eq ?_) HEq.rfl HEq.rfl ?_
  · funext i y
    simp [Filling.scale, Filling.map, scaleDiffeo_apply]
  · simp only [Filling.scale, Filling.map, SurfaceData.map, SurfaceData.mk.injEq]
    exact ⟨by ext y; simp [scaleDiffeo_apply], by funext y; simp [scaleDiffeo_symm_apply]⟩

/-- Successive positive rescalings of a ball filling compose multiplicatively. -/
theorem filling_scale_scale {H : FramedLink → Type} {ℓ : FramedLink}
    (G : BallFilling H ℓ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (G.scale s hs).scale t ht = G.scale (t * s) (mul_pos ht hs) := by
  obtain ⟨n, chart, link, label, ⟨S, f⟩, _, _, _, _, _⟩ := G
  refine filling_ext rfl (heq_of_eq ?_) HEq.rfl HEq.rfl ?_
  · funext i y
    simp [Filling.scale, Filling.map, scaleDiffeo_apply, mul_smul]
  · simp only [Filling.scale, Filling.map, SurfaceData.map, SurfaceData.mk.injEq]
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by change (t * s) • z = t • (s • z); exact mul_smul t s z⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨s • z, ⟨z, hz, rfl⟩, by
          change t • (s • z) = (t * s) • z
          exact (mul_smul t s z).symm⟩
    · funext y
      change f (s⁻¹ • (t⁻¹ • y)) = f ((t * s)⁻¹ • y)
      rw [smul_smul, mul_inv_rev]

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k} {ℓ : FramedLink}

/-- The inverse of `Skein.ballEquiv` sends a link homology class `v` to the unit radial filling. -/
@[simp] theorem ballEquiv_symm_apply (v : A.H ℓ) :
    (Skein.ballEquiv A ℓ).symm v = Skein.mk (Filling.radial ℓ 1 one_pos v) := rfl

/-- `Skein.ballEquiv` evaluates every radial filling of any positive radius to its label. -/
theorem ballEquiv_radial (r : ℝ) (hr : 0 < r) (v : A.H ℓ) :
    Skein.ballEquiv A ℓ (Skein.mk (Filling.radial ℓ r hr v)) = v :=
  (Skein.ballEquiv_mk _).trans (A.ev_radial _ _ (Filling.radial_isRadial ℓ r hr v))

/-- Every positive radial scaling `t > 0` preserves the lasagna algebra evaluation `A.ev`,
generalizing `Skein.ev_scale` from small contractions to arbitrary positive factors. -/
theorem ev_scale_any (G : BallFilling A.H ℓ) (t : ℝ) (ht : 0 < t) :
    A.ev (G.scale t ht) = A.ev G := by
  obtain ⟨R₁, hR₁, hballs₁, hcone₁⟩ := G.exists_radius
  obtain ⟨R₂, hR₂, hballs₂, hcone₂⟩ := (G.scale t ht).exists_radius
  let s : ℝ := max R₁ (R₂ / t) + 1
  have hs₁ : R₁ < s := by
    have : R₁ ≤ max R₁ (R₂ / t) := le_max_left _ _
    linarith
  have hs₀ : 0 < s := hR₁.trans hs₁
  have hts₂ : R₂ < t * s := by
    have h1 : R₂ / t < s := by
      have : R₂ / t ≤ max R₁ (R₂ / t) := le_max_right _ _
      linarith
    exact (div_lt_iff₀' ht).mp h1
  have hts₀ : 0 < t * s := hR₂.trans hts₂
  have hG := Skein.ev_scale (A := A) G hR₁ hballs₁ hcone₁ hs₁
  have hGt := Skein.ev_scale (A := A) (G.scale t ht) hR₂ hballs₂ hcone₂ hts₂
  have hcomp : (G.scale t ht).scale (t * s)⁻¹ (inv_pos.2 hts₀) =
      G.scale s⁻¹ (inv_pos.2 hs₀) := by
    rw [filling_scale_scale]
    have hmul : (t * s)⁻¹ * t = s⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    congr 1
  rw [← hGt, hcomp, hG]

/-- Every positive radial scaling `t > 0` preserves the skein class of a ball filling. -/
theorem mk_scale_any (G : BallFilling A.H ℓ) (t : ℝ) (ht : 0 < t) :
    Skein.mk (A := A) (G.scale t ht) = Skein.mk G :=
  (Skein.ballEquiv A ℓ).injective <| by
    simp only [Skein.ballEquiv_mk]
    exact ev_scale_any G t ht

/-- On the four-ball `ℝ⁴` with conical boundary `ℓ`, the skein map induced by any positive radial
scaling `scaleDiffeo t ht` is the identity linear map. -/
theorem skein_map_scaleDiffeo_eq_id (t : ℝ) (ht : 0 < t) :
    Skein.map (A := A) (scaleDiffeo t ht)
      (isOrientationPreservingAt_scaleDiffeo t ht) (Filling.isMapOf_scale ℓ t ht) =
      LinearMap.id := by
  refine Skein.hom_ext fun G => ?_
  rw [Skein.map_mk, LinearMap.id_apply]
  exact mk_scale_any G t ht

end ScalingAndBallEquiv

section InteriorDiskPuncturing

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k} {L ℓ ℓ' : FramedLink}

/-- Puncturing a ball filling at an interior disk chart and labelling the new input ball by
`A.ev B` preserves the algebra evaluation `A.ev F`. -/
theorem diskChart_eval_puncture {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) :
    A.ev (C.puncture (A.ev B)) = A.ev F := by
  have h := congrArg (Skein.ballEquiv A L) (C.mk_puncture (A := A))
  simpa only [Skein.ballEquiv_mk] using h

/-- Updating the first slot of `C.puncture v` to `w` produces `C.puncture w`. -/
theorem diskChart_puncture_updateLabel {H : FramedLink → Type}
    {F : BallFilling H L} {B : BallFilling H ℓ} (C : Filling.DiskChart F B) (v w : H ℓ) :
    (C.puncture v).updateLabel (0 : Fin (F.n + 1)) w = C.puncture w := by
  refine filling_ext rfl HEq.rfl HEq.rfl (heq_of_eq ?_) rfl
  let f : ∀ i : Fin (F.n + 1), H ((C.puncture v).link i) := (C.puncture v).label
  funext i
  refine Fin.cases ?_ ?_ i
  · exact Function.update_self (0 : Fin (F.n + 1)) w f
  · intro j
    exact Function.update_of_ne (Fin.succ_ne_zero j) w f

/-- The skein class of `C.puncture` as a `k`-linear map in the punctured disk's label. -/
def diskChartPunctureMap {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) :
    A.H ℓ →ₗ[k] Skein A E4 stdOrientation L.toSurfaceData where
  toFun v := Skein.mk (C.puncture v)
  map_add' v w := by
    have e : ∀ u : A.H ℓ, Skein.mk (A := A) (C.puncture u) =
        Skein.mk ((C.puncture v).updateLabel (0 : Fin (F.n + 1)) u) :=
      fun u => by rw [diskChart_puncture_updateLabel]
    rw [e (v + w), e v, e w]
    exact Skein.mk_updateLabel_add (A := A) (C.puncture v) (0 : Fin (F.n + 1)) v w
  map_smul' a v := by
    have e : ∀ u : A.H ℓ, Skein.mk (A := A) (C.puncture u) =
        Skein.mk ((C.puncture v).updateLabel (0 : Fin (F.n + 1)) u) :=
      fun u => by rw [diskChart_puncture_updateLabel]
    rw [e (a • v), e v]
    exact Skein.mk_updateLabel_smul (A := A) (C.puncture v) (0 : Fin (F.n + 1)) a v

@[simp] theorem diskChartPunctureMap_apply {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) (v : A.H ℓ) :
    diskChartPunctureMap (A := A) C v = Skein.mk (C.puncture v) := rfl

theorem diskChartPunctureMap_eval_self {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) :
    diskChartPunctureMap (A := A) C (A.ev B) = Skein.mk F :=
  C.mk_puncture

/-- Puncturing at `C` with label `0` vanishes in the skein module. -/
theorem diskChart_mk_puncture_zero {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) :
    Skein.mk (A := A) (C.puncture 0) = 0 :=
  map_zero (diskChartPunctureMap (A := A) C)

/-- Puncturing at `C` and compressing to a radial filling recovers the radial filling labelled
by `A.ev F`. -/
theorem diskChart_mk_puncture_eq_radial {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    (C : Filling.DiskChart F B) (r : ℝ) (hr : 0 < r) :
    Skein.mk (A := A) (C.puncture (A.ev B)) = Skein.mk (Filling.radial L r hr (A.ev F)) := by
  refine (Skein.ballEquiv A L).injective ?_
  rw [Skein.ballEquiv_mk, diskChart_eval_puncture, ballEquiv_radial]

/-- Sequential excision of two disjoint interior disks (`DiskChart.after`) preserves the skein
class when both excised disks carry their own evaluations. -/
theorem diskChart_after_mk_puncture {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    {B' : BallFilling A.H ℓ'} (C : Filling.DiskChart F B) (K : Filling.DiskChart F B')
    (hsep : Disjoint (C.place '' closedBall 0 1) (K.place '' closedBall 0 1)) :
    Skein.mk (A := A) ((C.after K hsep (A.ev B')).puncture (A.ev B)) = Skein.mk F := by
  rw [(C.after K hsep (A.ev B')).mk_puncture, K.mk_puncture]

/-- Sequential excision of two disjoint interior disks preserves the lasagna algebra evaluation. -/
theorem diskChart_after_eval_puncture {F : BallFilling A.H L} {B : BallFilling A.H ℓ}
    {B' : BallFilling A.H ℓ'} (C : Filling.DiskChart F B) (K : Filling.DiskChart F B')
    (hsep : Disjoint (C.place '' closedBall 0 1) (K.place '' closedBall 0 1)) :
    A.ev ((C.after K hsep (A.ev B')).puncture (A.ev B)) = A.ev F := by
  have h := congrArg (Skein.ballEquiv A L) (diskChart_after_mk_puncture (A := A) C K hsep)
  simpa only [Skein.ballEquiv_mk] using h

/-- Sequential excision of two disjoint interior disks inside a unit-ball filling stays inside
the unit ball. -/
theorem diskChart_after_puncture_inside {H : FramedLink → Type}
    {F : BallFilling H L} {B : BallFilling H ℓ} {B' : BallFilling H ℓ'}
    (C : Filling.DiskChart F B) (K : Filling.DiskChart F B')
    (hsep : Disjoint (C.place '' closedBall 0 1) (K.place '' closedBall 0 1))
    (v : H ℓ) (v' : H ℓ') (hF : F.IsInUnitBall) :
    ((C.after K hsep v').puncture v).IsInUnitBall :=
  (C.after K hsep v').puncture_inside v (K.puncture_inside v' hF)

end InteriorDiskPuncturing

section BallCompressionAndSphereRank

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k}
  {W W' : Type}
  [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [TopologicalSpace W'] [ChartedSpace E4 W'] [IsManifold (𝓡 4) ∞ W']
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {o' : TauCeti.Manifold.Orientation (𝓡 4) W' (Fin 4)}
  {c : SurfaceData W} {c' : SurfaceData W'}

/-- Placing a label `w ∈ A.H ∅` into a single oriented ball chart `β` defines a `k`-linear map
`cappedMap : A.H ∅ →ₗ[k] Skein A W o c`. -/
def cappedMap (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) :
    A.H FramedLink.empty →ₗ[k] Skein A W o c where
  toFun w := Skein.mk (Filling.capped c hc hβ w)
  map_add' u v := by
    have e : ∀ w : A.H FramedLink.empty, Skein.mk (A := A) (Filling.capped c hc hβ w) =
        Skein.mk ((Filling.capped c hc hβ u).updateLabel (0 : Fin 1) w) :=
      fun w => by rw [Filling.capped_updateLabel]
    rw [e (u + v), e u, e v]
    exact Skein.mk_updateLabel_add (A := A) (Filling.capped c hc hβ u) (0 : Fin 1) u v
  map_smul' a u := by
    have e : ∀ w : A.H FramedLink.empty, Skein.mk (A := A) (Filling.capped c hc hβ w) =
        Skein.mk ((Filling.capped c hc hβ u).updateLabel (0 : Fin 1) w) :=
      fun w => by rw [Filling.capped_updateLabel]
    rw [e (a • u), e u]
    exact Skein.mk_updateLabel_smul (A := A) (Filling.capped c hc hβ u) (0 : Fin 1) a u

@[simp] theorem cappedMap_apply
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) (w : A.H FramedLink.empty) :
    cappedMap (A := A) hc hβ w = Skein.mk (Filling.capped c hc hβ w) := rfl

/-- Evaluating `cappedMap` on the empty-ball evaluation yields the empty filling class. -/
theorem cappedMap_emptyBall
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β : E4 → W} (hβ : IsBallChart o β) :
    cappedMap (A := A) hc hβ (A.ev (Filling.emptyBall A.H)) =
      Skein.mk (Filling.empty A.H o c hc) :=
  Skein.mk_eq_of_isSubst Filling.emptyBall_isInUnitBall
    (Filling.isSubst_capped_emptyBall hc hβ _) rfl

/-- Evaluating `cappedMap` on the algebra evaluation of a pulled-back filling inside `β` recovers
the skein class of the original filling `F`. -/
theorem cappedMap_eval_pullback
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    (F : Filling A.H W o c) {β : E4 → W} (hβ : IsBallChart o β) {ρ : ℝ} (hρ : ρ < 1)
    (hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) ρ)
    (γ : Fin F.n → E4 → E4) (hγ : ∀ i, IsBallChart stdOrientation (γ i))
    (hγρ : ∀ i, γ i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) ρ)
    (hγβ : ∀ i, ∀ᶠ y in 𝓝ˢ (closedBall (0 : E4) 1), F.chart i y = β (γ i y)) :
    cappedMap (A := A) hc hβ (A.ev (F.pullback hβ hρ hsurf γ hγ hγρ hγβ)) = Skein.mk F := by
  rw [cappedMap_apply]
  exact Skein.mk_eq_of_isSubst (F.pullback_isInUnitBall hβ hρ hsurf γ hγ hγρ hγβ)
    (F.isSubst_capped_pullback hβ hρ hsurf γ hγ hγρ hγβ hc _) rfl

/-- Whenever `A.H ∅` is spanned by `A.ev (Filling.emptyBall A.H)`, the linear map `cappedMap` is
independent of the choice of oriented ball chart `β`. -/
theorem cappedMap_eq_of_span_empty
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : k, v = a • A.ev (Filling.emptyBall A.H))
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β₁ β₂ : E4 → W} (hβ₁ : IsBallChart o β₁) (hβ₂ : IsBallChart o β₂) :
    cappedMap (A := A) hc hβ₁ = cappedMap (A := A) hc hβ₂ := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨a, rfl⟩ := hA w
  rw [map_smul, map_smul, cappedMap_emptyBall, cappedMap_emptyBall]

/-- Pushing `cappedMap` forward along an orientation-preserving diffeomorphism `φ` produces the
`cappedMap` of the composed ball chart `φ ∘ β`. -/
theorem skein_map_comp_cappedMap
    (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    (hc' : ∀ᶠ x in cocompact W', (0 : E2) = c'.f x ∧ x ∉ c'.carrier)
    {β : E4 → W} (hβ : IsBallChart o β)
    (φ : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ W') (hφ : ∀ x, IsOrientationPreservingAt o o' φ x)
    (hmap : c'.IsMapOf φ.toEquiv c) :
    (Skein.map (A := A) φ hφ hmap).comp (cappedMap (A := A) hc hβ) =
      cappedMap (A := A) hc' (hβ.comp_diffeomorph φ hφ) := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.comp_apply, cappedMap_apply, cappedMap_apply, Skein.map_mk]
  congr 1
  exact filling_ext rfl HEq.rfl HEq.rfl HEq.rfl (surfaceData_map_empty φ.toEquiv)

end BallCompressionAndSphereRank

section SphereBounds

variable {K : Type} [Field K] (A : LasagnaAlgebra K)

/-- Every lasagna filling of `S⁴` misses a point, embeds into a half-unit stereographic oriented
ball chart, and evaluates in the skein module to a scalar multiple of the empty filling. -/
theorem exists_ballChart_and_smul_sphere
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4)
    (F : Filling A.H S4 o c) :
    ∃ (p : S4) (β : E4 → S4) (a : K),
      p ∉ F.surface.carrier ∧
      (∀ i, p ∉ F.chart i '' closedBall (0 : E4) 1) ∧
      IsBallChart o β ∧
      F.surface.carrier ⊆ β '' ball (0 : E4) (1 / 2) ∧
      (∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ β '' ball (0 : E4) (1 / 2)) ∧
      Skein.mk F = a • Skein.mk (Filling.empty A.H o c (by simp)) := by
  obtain ⟨p, hp, hpB⟩ := F.exists_notMem
  have hKc : IsCompact (F.surface.carrier ∪ ⋃ i, F.chart i '' closedBall (0 : E4) 1) :=
    F.isFramedSurface.isClosed.isCompact.union (isCompact_iUnion fun i =>
      (isCompact_closedBall 0 1).image_of_continuousOn (F.isBallChart i).continuousOn)
  obtain ⟨β, hβ, hKβ⟩ := exists_isBallChart_sphere o hKc (p := p) (by
    rintro (h | h)
    · exact hp h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hpB i hi)
  have hsurf : F.surface.carrier ⊆ β '' ball (0 : E4) (1 / 2) := subset_union_left.trans hKβ
  have hballs : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ β '' ball (0 : E4) (1 / 2) :=
    fun i => ((subset_iUnion _ i).trans subset_union_right).trans hKβ
  obtain ⟨a, ha⟩ := Skein.exists_mk_eq_smul_mk_empty hA (by simp) F hβ
    (by norm_num : (1 / 2 : ℝ) < 1) hsurf hballs
  exact ⟨p, β, a, hp, hpB, hβ, hsurf, hballs, ha⟩

/-- The empty filling spans the entire skein lasagna module of `S⁴`. -/
theorem span_singleton_empty_sphere
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Submodule.span K {Skein.mk (A := A) (Filling.empty A.H o c (by simp))} = ⊤ := by
  rw [eq_top_iff, ← Skein.span_range_mk, Submodule.span_le]
  rintro _ ⟨F, rfl⟩
  obtain ⟨_, _, a, _, _, _, _, _, ha⟩ := exists_ballChart_and_smul_sphere A hA o c F
  rw [ha]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The finite dimension `Module.finrank` of the skein lasagna module of `S⁴` is at most `1`. -/
theorem finrank_sphere_le_one
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Module.finrank K (Skein A S4 o c) ≤ 1 := by
  have hr : Module.rank K (Skein A S4 o c) ≤ 1 := Skein.rank_sphere_le_one A hA o c
  have hto : Cardinal.toNat (Module.rank K (Skein A S4 o c)) ≤ Cardinal.toNat 1 :=
    Cardinal.toNat_le_toNat hr Cardinal.one_lt_aleph0
  simpa [Module.finrank] using hto

/-- The finite dimension `Module.finrank` of the skein lasagna module of `standardS4` is at
most `1`. -/
theorem finrank_standardS4_le_one
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (o : standardS4.Orientation) (c : SurfaceData standardS4) :
    Module.finrank K (Skein A standardS4 o c) ≤ 1 :=
  finrank_sphere_le_one A hA o c

/-- No two classes in the skein lasagna module of `S⁴` are linearly independent. -/
theorem not_linearIndependent_pair_sphere
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4)
    (v : Fin 2 → Skein A S4 o c) :
    ¬ LinearIndependent K v := by
  intro hv
  have h1 := hv.cardinal_le_rank
  have h2 := h1.trans (Skein.rank_sphere_le_one A hA o c)
  simp at h2

/-- Any closed smooth four-manifold diffeomorphic to `standardS4` has skein lasagna rank at
most `1`. -/
theorem rank_le_one_of_diffeo_standardS4
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (X : ClosedSmooth4) (o : X.Orientation) (c : SurfaceData X)
    (φ : X.Diffeo standardS4) :
    Module.rank K (Skein A X o c) ≤ 1 := by
  obtain ⟨o', ⟨e⟩⟩ := Skein.exists_mapEquiv_of_diffeomorph (A := A) φ o c
    (SurfaceData.empty standardS4)
  rw [e.rank_eq]
  exact Skein.rank_standardS4_le_one A hA o' _

/-- Any closed smooth four-manifold diffeomorphic to `standardS4` has skein lasagna `finrank`
at most `1`. -/
theorem finrank_le_one_of_diffeo_standardS4
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H))
    (X : ClosedSmooth4) (o : X.Orientation) (c : SurfaceData X)
    (φ : X.Diffeo standardS4) :
    Module.finrank K (Skein A X o c) ≤ 1 := by
  obtain ⟨o', ⟨e⟩⟩ := Skein.exists_mapEquiv_of_diffeomorph (A := A) φ o c
    (SurfaceData.empty standardS4)
  rw [e.finrank_eq]
  exact finrank_standardS4_le_one A hA o' _

end SphereBounds

/-- **Package 2: Four-Ball Radial Compression, Interior Disk Puncturing & S⁴ Rank-One.**
Combines `Ball` (`scaleDiffeo`, `Filling.radial`, `Skein.ballEquiv`), `Compress` (`Filling.capped`,
`isSubst_capped_emptyBall`, `pullbackSurface`, `cappedMap`), `Puncture` (`DiskChart.puncture`,
`mk_puncture`, sequential `DiskChart.after`), and `Sphere` (`rank_sphere_le_one`,
`rank_standardS4_le_one`, `finrank_standardS4_le_one`). -/
structure SphereCompressionPackage (K : Type) [Field K] where
  /-- The underlying lasagna algebra over `K`. -/
  algebra : LasagnaAlgebra K
  /-- Empty-link spanning hypothesis. -/
  span_empty : ∀ v : algebra.H FramedLink.empty,
    ∃ a : K, v = a • algebra.ev (Filling.emptyBall algebra.H)
  /-- Four-ball isomorphism `S₀(B⁴; ℓ) ≃ₗ[K] H ℓ`. -/
  ballEquiv : ∀ ℓ : FramedLink,
    Skein algebra E4 stdOrientation ℓ.toSurfaceData ≃ₗ[K] algebra.H ℓ
  /-- Every positive radial scaling acts trivially on the four-ball skein module. -/
  scale_trivial : ∀ (ℓ : FramedLink) (t : ℝ) (ht : 0 < t),
    Skein.map (A := algebra) (scaleDiffeo t ht)
      (isOrientationPreservingAt_scaleDiffeo t ht) (Filling.isMapOf_scale ℓ t ht) =
      LinearMap.id
  /-- Interior disk puncturing preserves both skein class and evaluation. -/
  puncture_preserves : ∀ {L ℓ : FramedLink} {F : BallFilling algebra.H L}
    {B : BallFilling algebra.H ℓ} (C : Filling.DiskChart F B),
    Skein.mk (A := algebra) (C.puncture (algebra.ev B)) = Skein.mk F ∧
      algebra.ev (C.puncture (algebra.ev B)) = algebra.ev F
  /-- Sequential puncturing of two disjoint interior disks preserves skein class. -/
  double_puncture_preserves : ∀ {L ℓ ℓ' : FramedLink} {F : BallFilling algebra.H L}
    {B : BallFilling algebra.H ℓ} {B' : BallFilling algebra.H ℓ'}
    (C : Filling.DiskChart F B) (D : Filling.DiskChart F B')
    (hsep : Disjoint (C.place '' closedBall 0 1) (D.place '' closedBall 0 1)),
    Skein.mk (A := algebra) ((C.after D hsep (algebra.ev B')).puncture (algebra.ev B)) =
      Skein.mk F
  /-- Chart-independence of `cappedMap` for fillings compressed into an embedded ball. -/
  cappedMap_chart_indep : ∀ {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier)
    {β₁ β₂ : E4 → W} (hβ₁ : IsBallChart o β₁) (hβ₂ : IsBallChart o β₂),
    cappedMap (A := algebra) hc hβ₁ = cappedMap (A := algebra) hc hβ₂
  /-- `S⁴` rank bound. -/
  rank_sphere_le_one : ∀ (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4))
    (c : SurfaceData S4), Module.rank K (Skein algebra S4 o c) ≤ 1
  /-- `standardS4` rank and `finrank` bounds. -/
  rank_standardS4_le_one : ∀ (o : standardS4.Orientation) (c : SurfaceData standardS4),
    Module.rank K (Skein algebra standardS4 o c) ≤ 1 ∧
      Module.finrank K (Skein algebra standardS4 o c) ≤ 1

/-- Construct `SphereCompressionPackage` from any lasagna algebra satisfying `span_empty`. -/
def SphereCompressionPackage.ofSpanEmpty {K : Type} [Field K] (A : LasagnaAlgebra K)
    (hA : ∀ v : A.H FramedLink.empty, ∃ a : K, v = a • A.ev (Filling.emptyBall A.H)) :
    SphereCompressionPackage K where
  algebra := A
  span_empty := hA
  ballEquiv ℓ := Skein.ballEquiv A ℓ
  scale_trivial _ t ht := skein_map_scaleDiffeo_eq_id t ht
  puncture_preserves C := ⟨C.mk_puncture, diskChart_eval_puncture C⟩
  double_puncture_preserves C D hsep := diskChart_after_mk_puncture C D hsep
  cappedMap_chart_indep hc := fun hβ₁ hβ₂ => cappedMap_eq_of_span_empty hA hc hβ₁ hβ₂
  rank_sphere_le_one o c := Skein.rank_sphere_le_one A hA o c
  rank_standardS4_le_one o c :=
    ⟨Skein.rank_standardS4_le_one A hA o c, finrank_standardS4_le_one A hA o c⟩

end BallCompressionPunctureSphere

/-! ### Section 3: Framed Torus Parallel-Pairs & Lasagna Theory Cap Package -/

section TorusCapAndLasagnaTheory

section TorusGeometry

/-- The normal-plane point set `torusPoints j` is monotone in the pair multiplicity `j`. -/
theorem torusPoints_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    torusPoints j₁ ⊆ torusPoints j₂ := by
  rintro z ⟨h1, m, hm1, hm2, h0⟩
  exact ⟨h1, m, hm1, hm2.trans (Nat.mul_le_mul_left 2 h), h0⟩

/-- Explicit description of `torusPoints j` as the image of `Finset.Icc 1 (2 * j)`. -/
theorem torusPoints_eq_image (j : ℕ) :
    torusPoints j = (fun m : ℕ => (!₂[(m : ℝ), 0] : E2)) '' (Finset.Icc 1 (2 * j) : Set ℕ) := by
  ext z
  simp only [torusPoints, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, m, hm1, hm2, h0⟩
    refine ⟨m, ⟨hm1, hm2⟩, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    exact ⟨by simp, m, hm1, hm2, by simp⟩

/-- The `j`-pair normal configuration consists of exactly `2 * j` distinct points. -/
theorem torusPoints_toFinset_card (j : ℕ) :
    (torusPoints_finite j).toFinset.card = 2 * j := by
  have hinj : Function.Injective (fun m : ℕ => (!₂[(m : ℝ), 0] : E2)) := by
    intro a b hab
    have h0 : (a : ℝ) = (b : ℝ) := by
      simpa using congrArg (fun z : E2 => z 0) hab
    exact_mod_cast h0
  have heq : (torusPoints_finite j).toFinset =
      (Finset.Icc 1 (2 * j)).image (fun m : ℕ => (!₂[(m : ℝ), 0] : E2)) := by
    ext z
    simp [torusPoints_eq_image]
  rw [heq, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  omega

/-- `torusPoints j` is nonempty if and only if `0 < j`. -/
theorem torusPoints_nonempty_iff (j : ℕ) : (torusPoints j).Nonempty ↔ 0 < j := by
  constructor
  · rintro ⟨z, -, m, hm1, hm2, -⟩
    omega
  · intro hj
    refine ⟨!₂[(1 : ℝ), 0], by simp, 1, le_rfl, by omega, by simp⟩

/-- Inside the open strip `1/2 < u < 2j + 1/2`, the zeros of `torusGerm` are precisely
`torusPoints j`. -/
theorem torusGerm_eq_zero_iff_mem_torusPoints {j : ℕ} {z : E2}
    (h1 : 1 / 2 < z 0) (h2 : z 0 < 2 * j + 1 / 2) :
    torusGerm z = 0 ↔ z ∈ torusPoints j :=
  ⟨mem_torusPoints_of_torusGerm_eq_zero h1 h2, torusGerm_eq_zero⟩

/-- `torusGerm` is a submersion at every point of `torusPoints j`. -/
theorem torusGerm_surjective_on_torusPoints {j : ℕ} {z : E2} (hz : z ∈ torusPoints j) :
    Function.Surjective (fderiv ℝ torusGerm z) := by
  obtain ⟨-, m, -, -, h0⟩ := hz
  refine surjective_fderiv_torusGerm ?_
  rw [h0, Real.cos_nat_mul_pi]
  exact pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)

/-- The `0`-pair torus surface has empty carrier. -/
theorem torusSurface_carrier_zero {W : Type} (ι : (Circle × Circle) × E2 → W) :
    (torusSurface ι 0).carrier = ∅ := by
  simp [torusSurface, torusPoints_zero]

/-- The carrier of `torusSurface ι j` is monotone in `j`. -/
theorem torusSurface_carrier_mono {W : Type} (ι : (Circle × Circle) × E2 → W)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    (torusSurface ι j₁).carrier ⊆ (torusSurface ι j₂).carrier :=
  Set.image_mono (Set.prod_mono Subset.rfl (torusPoints_mono h))

/-- Every parallel-pair torus surface lies inside the image of its defining chart. -/
theorem torusSurface_carrier_subset_range {W : Type} (ι : (Circle × Circle) × E2 → W) (j : ℕ) :
    (torusSurface ι j).carrier ⊆ Set.range ι :=
  Set.image_subset_range _ _

/-- The `j` parallel pairs constructed from a `TorusCap` lie inside the open half-radius normal
disk of the cap. -/
theorem torusPairs_carrier_subset_openHalfDisk {X : ClosedSmooth4} {H : FramedLink → Type}
    (o : X.Orientation) (c : SurfaceData X) (cap : TorusCap X) (j : ℕ) :
    (Filling.torusPairs H o c cap.injective cap.isLocalDiffeomorph j).surface.carrier ⊆
      cap.ι '' {p | ‖p.2‖ < 1 / 2} :=
  (torusSurface_carrier_subset_range _ j).trans (torusPairsChart_range_subset cap.ι)

/-- The `j` parallel pairs constructed from a `TorusCap` lie inside `cap.closedDisk`. -/
theorem torusPairs_carrier_subset_closedDisk {X : ClosedSmooth4} {H : FramedLink → Type}
    (o : X.Orientation) (c : SurfaceData X) (cap : TorusCap X) (j : ℕ) :
    (Filling.torusPairs H o c cap.injective cap.isLocalDiffeomorph j).surface.carrier ⊆
      cap.closedDisk :=
  (torusSurface_carrier_subset_range _ j).trans cap.pairsChart_range_subset_closedDisk

/-- Outside `cap.closedDisk`, the defining germ of `Filling.torusPairs` vanishes identically. -/
theorem torusPairs_f_eq_zero_of_notMem_closedDisk {X : ClosedSmooth4} {H : FramedLink → Type}
    (o : X.Orientation) (c : SurfaceData X) (cap : TorusCap X) (j : ℕ) {x : X}
    (hx : x ∉ cap.closedDisk) :
    (Filling.torusPairs H o c cap.injective cap.isLocalDiffeomorph j).surface.f x = 0 :=
  torusSurface_f_off fun hmem => hx (cap.pairsChart_range_subset_closedDisk hmem)

end TorusGeometry

section TorusCapTransport

/-- Push a framed `TorusCap` forward along a diffeomorphism of closed smooth four-manifolds. -/
def torusCapMap {X Y : ClosedSmooth4} (cap : TorusCap X) (φ : X.Diffeo Y) : TorusCap Y where
  ι := φ ∘ cap.ι
  injective := φ.injective.comp cap.injective
  isLocalDiffeomorph p := (cap.isLocalDiffeomorph p).comp (hg := φ.isLocalDiffeomorph (cap.ι p))

@[simp] theorem torusCapMap_apply {X Y : ClosedSmooth4} (cap : TorusCap X) (φ : X.Diffeo Y)
    (p : (Circle × Circle) × E2) :
    (torusCapMap cap φ).ι p = φ (cap.ι p) := rfl

/-- Pushing a torus cap forward along the identity diffeomorphism leaves it unchanged. -/
theorem torusCapMap_refl {X : ClosedSmooth4} (cap : TorusCap X) :
    torusCapMap cap (Diffeomorph.refl (𝓡 4) X ∞) = cap := by
  cases cap
  rfl

/-- Pushing a torus cap forward respects composition of diffeomorphisms. -/
theorem torusCapMap_trans {X Y Z : ClosedSmooth4} (cap : TorusCap X)
    (φ : X.Diffeo Y) (ψ : Y.Diffeo Z) :
    torusCapMap (torusCapMap cap φ) ψ = torusCapMap cap (φ.trans ψ) := rfl

/-- The closed normal disk of a pushed-forward torus cap is the image of the original closed
normal disk. -/
theorem torusCapMap_closedDisk {X Y : ClosedSmooth4} (cap : TorusCap X) (φ : X.Diffeo Y) :
    (torusCapMap cap φ).closedDisk = φ '' cap.closedDisk := by
  ext y
  simp [TorusCap.closedDisk, torusCapMap, Set.image_image]

/-- `pairsChart` commutes with diffeomorphism pushforward of torus caps. -/
theorem torusCapMap_pairsChart {X Y : ClosedSmooth4} (cap : TorusCap X) (φ : X.Diffeo Y) :
    (torusCapMap cap φ).pairsChart = torusCapMap cap.pairsChart φ := rfl

/-- Pushing `torusSurface ι j` forward along a bijection `e` gives `torusSurface (e ∘ ι) j`. -/
theorem torusSurface_map {W₁ W₂ : Type} {ι : (Circle × Circle) × E2 → W₁}
    (hι : Function.Injective ι) (e : W₁ ≃ W₂) (j : ℕ) :
    (torusSurface ι j).map e = torusSurface (e ∘ ι) j := by
  simp only [torusSurface, SurfaceData.map, SurfaceData.mk.injEq]
  refine ⟨by ext y; simp [Set.image_image], ?_⟩
  funext y
  have hmem : e.symm y ∈ Set.range ι ↔ y ∈ Set.range (e ∘ ι) := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, by simp [hp]⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, by simp⟩
  by_cases hy : y ∈ Set.range (e ∘ ι)
  · have hy' : e.symm y ∈ Set.range ι := hmem.mpr hy
    rw [Function.comp_apply, ite_eq_left hy', ite_eq_left hy]
    obtain ⟨p, rfl⟩ := hy
    have h1 : Function.invFun ι (e.symm (e (ι p))) = p := by
      rw [e.symm_apply_apply]
      exact Function.leftInverse_invFun hι p
    have h2 : Function.invFun (e ∘ ι) (e (ι p)) = p :=
      Function.leftInverse_invFun (e.injective.comp hι) p
    simp only [Function.comp_apply, h1, h2]
  · have hy' : e.symm y ∉ Set.range ι := fun h => hy (hmem.mp h)
    simp [hy, hy']

/-- Pushing `Filling.torusPairs` forward along an orientation-preserving diffeomorphism produces
the `Filling.torusPairs` of the pushed-forward torus cap. -/
theorem filling_torusPairs_map {H : FramedLink → Type} {X Y : ClosedSmooth4}
    {oX : X.Orientation} {oY : Y.Orientation}
    (cX : SurfaceData X) (cY : SurfaceData Y)
    (cap : TorusCap X) (j : ℕ) (φ : X.Diffeo Y)
    (hφ : ∀ x, IsOrientationPreservingAt oX oY φ x)
    (hc : cY.IsMapOf φ.toEquiv cX) :
    (Filling.torusPairs H oX cX cap.injective cap.isLocalDiffeomorph j).map φ hφ hc =
      Filling.torusPairs H oY cY (torusCapMap cap φ).injective
        (torusCapMap cap φ).isLocalDiffeomorph j := by
  refine filling_ext rfl (heq_of_eq (funext fun i => i.elim0)) HEq.rfl HEq.rfl ?_
  have hchart : torusPairsChart (torusCapMap cap φ).ι = φ ∘ torusPairsChart cap.ι := rfl
  change (torusSurface (torusPairsChart cap.ι) j).map φ.toEquiv =
    torusSurface (torusPairsChart (torusCapMap cap φ).ι) j
  rw [hchart]
  exact torusSurface_map (torusPairsChart_injective cap.injective) φ.toEquiv j

/-- The skein diffeomorphism equivalence carries `T.torusPairs X oX cap j` to
`T.torusPairs Y oY (torusCapMap cap φ) j`. -/
theorem skein_mapEquiv_torusPairs {K : Type} [Field K] (T : LasagnaTheory K)
    {X Y : ClosedSmooth4} {oX : X.Orientation} {oY : Y.Orientation}
    (cap : TorusCap X) (j : ℕ) (φ : X.Diffeo Y)
    (hφ : ∀ x, IsOrientationPreservingAt oX oY φ x) :
    Skein.mapEquivOfCompact (A := T.algebra) φ hφ (SurfaceData.empty X) (SurfaceData.empty Y)
        (T.torusPairs X oX cap j) =
      T.torusPairs Y oY (torusCapMap cap φ) j := by
  simp only [LasagnaTheory.torusPairs, LasagnaTheory.cls, Skein.mapEquivOfCompact,
    Skein.mapEquiv_mk]
  rw [filling_torusPairs_map]

end TorusCapTransport

section LasagnaTheoryCaps

variable {K : Type} [Field K] (T : LasagnaTheory K)

/-- Explicit `K`-linear equivalence identifying the empty-link homology of any `LasagnaTheory K`
with `K`, sending `1` to `T.algebra.ev (Filling.emptyBall T.algebra.H)`. -/
def emptyLinkEquiv : K ≃ₗ[K] T.algebra.H FramedLink.empty :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton K (T.algebra.H FramedLink.empty)
      (T.algebra.ev (Filling.emptyBall T.algebra.H)))
    ⟨smul_left_injective K T.empty_ne_zero, fun v =>
      let ⟨a, ha⟩ := T.span_empty v
      ⟨a, ha.symm⟩⟩

@[simp] theorem emptyLinkEquiv_apply (a : K) :
    emptyLinkEquiv T a = a • T.algebra.ev (Filling.emptyBall T.algebra.H) := rfl

theorem emptyLinkEquiv_one :
    emptyLinkEquiv T 1 = T.algebra.ev (Filling.emptyBall T.algebra.H) :=
  one_smul K _

/-- The empty-link homology has cardinal rank `1`. -/
theorem rank_empty_eq_one : Module.rank K (T.algebra.H FramedLink.empty) = 1 := by
  rw [← (emptyLinkEquiv T).rank_eq, Module.rank_self]

/-- On `standardS4`, every parallel torus-pair class `T.torusPairs standardS4 o cap j` is a
scalar multiple of `T.torusPairs standardS4 o cap 0`. -/
theorem torusPairs_sphere_proportional (o : standardS4.Orientation)
    (cap : TorusCap standardS4) (j : ℕ) :
    ∃ a : K, T.torusPairs standardS4 o cap j = a • T.torusPairs standardS4 o cap 0 := by
  obtain ⟨_, _, a, _, _, _, _, _, ha⟩ :=
    exists_ballChart_and_smul_sphere T.algebra T.span_empty o (SurfaceData.empty standardS4)
      (Filling.torusPairs T.algebra.H o (SurfaceData.empty standardS4) cap.injective
        cap.isLocalDiffeomorph j)
  refine ⟨a, ?_⟩
  rw [T.torusPairs_zero standardS4 o cap]
  exact ha

/-- On `standardS4`, no two multiplicities `j₁, j₂` produce linearly independent parallel
torus-pair classes. -/
theorem not_linearIndependent_torusPairs_sphere (o : standardS4.Orientation)
    (cap : TorusCap standardS4) (j₁ j₂ : ℕ) :
    ¬ LinearIndependent K ![T.torusPairs standardS4 o cap j₁,
      T.torusPairs standardS4 o cap j₂] :=
  not_linearIndependent_pair_sphere T.algebra T.span_empty o (SurfaceData.empty standardS4) _

/-- **G.3b specialization to torus parallel-pairs**: if a `TorusCap X` yields two linearly
independent parallel-pair classes in `T.S X o`, then `X` is not diffeomorphic to `standardS4`. -/
theorem isEmpty_diffeo_of_linearIndependent_torusPairs (X : ClosedSmooth4) (o : X.Orientation)
    (cap : TorusCap X) (j₁ j₂ : ℕ)
    (hli : LinearIndependent K ![T.torusPairs X o cap j₁, T.torusPairs X o cap j₂]) :
    IsEmpty (X.Diffeo standardS4) :=
  T.isEmpty_diffeo_of_linearIndependent X o _ hli

/-- If `Module.rank K (T.S X o) ≥ 2`, then `X` is not diffeomorphic to `standardS4`. -/
theorem isEmpty_diffeo_of_two_le_rank (X : ClosedSmooth4) (o : X.Orientation)
    (hr : 2 ≤ Module.rank K (T.S X o)) : IsEmpty (X.Diffeo standardS4) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨o', ⟨e⟩⟩ := T.invariance X standardS4 o φ
  have h1 : (2 : Cardinal) ≤ Module.rank K (T.S standardS4 o') := by
    rwa [← e.rank_eq]
  have h2 := h1.trans (T.sphere_rank o')
  norm_num at h2

/-- If `Module.finrank K (T.S X o) ≥ 2`, then `X` is not diffeomorphic to `standardS4`. -/
theorem isEmpty_diffeo_of_two_le_finrank (X : ClosedSmooth4) (o : X.Orientation)
    (hf : 2 ≤ Module.finrank K (T.S X o)) : IsEmpty (X.Diffeo standardS4) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨o', ⟨e⟩⟩ := T.invariance X standardS4 o φ
  have h1 : 2 ≤ Module.finrank K (T.S standardS4 o') := by
    rwa [← e.finrank_eq]
  have h2 := h1.trans (finrank_standardS4_le_one T.algebra T.span_empty o' _)
  omega

end LasagnaTheoryCaps

/-- **Package 3: Framed Torus Parallel-Pairs & Lasagna Theory Cap.**
Bridges `Torus` (`torusGerm`, `torusPoints`, `torusPairsChart`, `torusSurface`,
`Filling.torusPairs`) with `Module` (`TorusCap`, `LasagnaTheory`, `finrank_empty`,
`torusPairs`, `torusPairs_zero`, and G.3b diffeomorphism obstruction). -/
structure TorusCapLasagnaPackage (K : Type) [Field K] (T : LasagnaTheory K)
    (X : ClosedSmooth4) (o : X.Orientation) where
  /-- The framed embedded torus cap `T² × ℝ² → X`. -/
  cap : TorusCap X
  /-- Exact point count of the `j`-pair normal-plane configuration. -/
  normal_point_count : ∀ j : ℕ, (torusPoints_finite j).toFinset.card = 2 * j
  /-- Every parallel-pair surface lies inside `cap.closedDisk`. -/
  carrier_in_closedDisk : ∀ j : ℕ,
    (Filling.torusPairs T.algebra.H o (SurfaceData.empty X) cap.injective
      cap.isLocalDiffeomorph j).surface.carrier ⊆ cap.closedDisk
  /-- Zero pairs recover the empty filling class. -/
  zero_eq_empty : T.torusPairs X o cap 0 =
    T.cls (Filling.empty T.algebra.H o (SurfaceData.empty X) (by simp))
  /-- Diffeomorphism equivariance of the parallel-pair classes. -/
  diffeo_transport : ∀ {Y : ClosedSmooth4} {oY : Y.Orientation} (j : ℕ) (φ : X.Diffeo Y)
    (hφ : ∀ x, IsOrientationPreservingAt o oY φ x),
    Skein.mapEquivOfCompact (A := T.algebra) φ hφ (SurfaceData.empty X) (SurfaceData.empty Y)
      (T.torusPairs X o cap j) = T.torusPairs Y oY (torusCapMap cap φ) j
  /-- One-dimensionality of the empty-link homology of `T`. -/
  finrank_empty_eq_one : Module.finrank K (T.algebra.H FramedLink.empty) = 1
  /-- G.3b detection from two linearly independent parallel-pair classes. -/
  detects_exotic : ∀ j₁ j₂ : ℕ,
    LinearIndependent K ![T.torusPairs X o cap j₁, T.torusPairs X o cap j₂] →
      IsEmpty (X.Diffeo standardS4)

/-- Build `TorusCapLasagnaPackage` directly from any `LasagnaTheory K` and `TorusCap X`. -/
def TorusCapLasagnaPackage.mkOfCap {K : Type} [Field K] (T : LasagnaTheory K)
    {X : ClosedSmooth4} (o : X.Orientation) (cap : TorusCap X) :
    TorusCapLasagnaPackage K T X o where
  cap := cap
  normal_point_count := torusPoints_toFinset_card
  carrier_in_closedDisk j := torusPairs_carrier_subset_closedDisk o (SurfaceData.empty X) cap j
  zero_eq_empty := T.torusPairs_zero X o cap
  diffeo_transport j φ hφ := skein_mapEquiv_torusPairs T cap j φ hφ
  finrank_empty_eq_one := T.finrank_empty
  detects_exotic j₁ j₂ hli := isEmpty_diffeo_of_linearIndependent_torusPairs T X o cap j₁ j₂ hli

end TorusCapAndLasagnaTheory

/-! ### Section 4: Khovanov Nullary-Shell Vacuum & Scalar Algebra Evaluation Package -/

section KhovanovVacuumAndScalar

section KhovanovVacuumPackage

variable {K : Type} [Field K] {T : FunctorialGl2Theory K}

/-- Applying `KhovanovBallReading.evaluate` to a homogeneous pure tensor preserves total
homological degree. -/
theorem reading_evaluate_tprod_mem_grade {ℓ : FramedLink} {F : BallFilling (fun _ => Unit) ℓ}
    (r : KhovanovBallReading T F) (degree : Fin F.n → ℤ)
    (x : ∀ i, T.linkHomology (F.link i))
    (hx : ∀ i, x i ∈ T.linkGrade (F.link i) (degree i)) :
    r.evaluate (PiTensorProduct.tprod K x) ∈ T.linkGrade ℓ (∑ i, degree i) :=
  T.cobordismMap_mem_linkGrade r.shell (r.split_mem_grade degree x hx)

/-- Evaluating a nullary shell `KhovanovBallReading.ofNullaryShell` on the empty pure tensor
lands in homological degree zero (vacuum-grade compatibility). -/
theorem ofNullaryShell_evaluate_tprod_mem_grade_zero {ℓ : FramedLink}
    {F : BallFilling (fun _ => Unit) ℓ} (hn : F.n = 0)
    (S : SphericalCobordism FramedLink.empty ℓ)
    (norm : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (x : ∀ i : Fin F.n, T.linkHomology (F.link i)) :
    (KhovanovBallReading.ofNullaryShell T hn S norm).evaluate (PiTensorProduct.tprod K x) ∈
      T.linkGrade ℓ 0 := by
  let : IsEmpty (Fin F.n) := ⟨fun i => (Fin.cast hn i).elim0⟩
  have h := reading_evaluate_tprod_mem_grade (KhovanovBallReading.ofNullaryShell T hn S norm)
    (fun i => isEmptyElim i) x (fun i => isEmptyElim i)
  rwa [Finset.univ_eq_empty, Finset.sum_empty] at h

/-- For any `KhovanovBallReadings T`, the evaluation of the empty ball filling lies in
homological degree `0`. -/
theorem readings_eval_emptyBall_mem_grade_zero (R : KhovanovBallReadings T) :
    R.eval (Filling.emptyBall T.linkHomology) ∈ T.linkGrade FramedLink.empty 0 := by
  have h := R.eval_mem_grade (Filling.emptyBall T.linkHomology) (fun i => i.elim0)
    (fun i => i.elim0)
  change R.eval (Filling.emptyBall T.linkHomology) ∈
    T.linkGrade FramedLink.empty (∑ i : Fin 0, i.elim0) at h
  rwa [Fin.sum_univ_zero] at h

/-- If a `KhovanovBallReadings T` realizes a nullary filling `F` via `ofNullaryShell T hn S norm`,
then `R.eval F` equals the spherical cobordism map `T.cobordismMap S` applied to the reduced
vacuum class. -/
theorem readings_eval_of_nullaryShell_represents (R : KhovanovBallReadings T) {ℓ : FramedLink}
    (F : BallFilling T.linkHomology ℓ) (hn : F.n = 0)
    (S : SphericalCobordism FramedLink.empty ℓ)
    (norm : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (hrep : R.represents F.geometry (KhovanovBallReading.ofNullaryShell T hn S norm)) :
    R.eval F = T.cobordismMap S ((T.emptyLinkEquivVacuum norm).symm T.vacuumClass) := by
  unfold KhovanovBallReadings.eval
  rw [R.operation_eq_of_represents hrep]
  exact KhovanovBallReading.ofNullaryShell_evaluate_tprod T hn S norm F.label

/-- **Discharging `empty_eval` from a stationary normalized radial reading**: if `R` represents
the empty ball via `ofNullaryShell T rfl (SphericalCobordism.radial FramedLink.empty) norm` and a
normalized stationary movie presentation `m` is given, then `R.eval (Filling.emptyBall _)` equals
the reduced vacuum class, and lies in homological degree `0`. -/
theorem readings_eval_emptyBall_of_stationary_reading (R : KhovanovBallReadings T)
    (norm : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum)
    (hrep : R.represents (Filling.emptyBall T.linkHomology).geometry
      (KhovanovBallReading.ofNullaryShell T (F := (Filling.emptyBall T.linkHomology).geometry)
        rfl (SphericalCobordism.radial FramedLink.empty) norm))
    (m : T.spherical.Presentation FramedLink.empty FramedLink.empty 0)
    (hm : T.spherical.represents m (SphericalCobordism.radial FramedLink.empty))
    (h : Cx.Homotopic
      ((T.spherical.film m).rawMap T.signedMovies.eventMap ≫
        (T.spherical.targetNormalization FramedLink.empty 0).hom)
      (FoamCat.zeroShiftIdentity (T.spherical.diagram FramedLink.empty).diagram.complex)) :
    R.eval (Filling.emptyBall T.linkHomology) =
      (T.emptyLinkEquivVacuum norm).symm T.vacuumClass ∧
      R.eval (Filling.emptyBall T.linkHomology) ∈ T.linkGrade FramedLink.empty 0 := by
  refine ⟨?_, readings_eval_emptyBall_mem_grade_zero R⟩
  unfold KhovanovBallReadings.eval
  rw [R.operation_eq_of_represents hrep]
  exact KhovanovBallReading.vacuum_evaluate T norm m hm h

/-- In `khovanovLasagnaTheory R L`, the empty-link unit `T.emptyLinkUnit L.emptyDiagram` coincides
with `emptyLinkEquiv (khovanovLasagnaTheory R L)`. -/
theorem khovanov_emptyLinkUnit_eq_emptyLinkEquiv (R : KhovanovBallReadings T)
    (L : KhovanovLasagnaLaws R) :
    T.emptyLinkUnit L.emptyDiagram = emptyLinkEquiv (khovanovLasagnaTheory R L) := by
  ext a
  have h1 : T.emptyLinkUnit L.emptyDiagram a = a • T.emptyLinkUnit L.emptyDiagram 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h1, T.emptyLinkUnit_one, ← L.empty_eval]
  rfl

/-- Under `Skein.ballEquiv` for `khovanovLasagnaAlgebra R L`, a labelled one-input spherical
cobordism evaluates directly to `T.cobordismMap S v`. -/
theorem khovanov_ballEquiv_labelled_shell (R : KhovanovBallReadings T)
    (L : KhovanovLasagnaLaws R) {ℓ ℓ' : FramedLink}
    (S : SphericalCobordism ℓ ℓ') (v : T.linkHomology ℓ) :
    Skein.ballEquiv (khovanovLasagnaAlgebra R L) ℓ' (Skein.mk (S.labelled v)) =
      T.cobordismMap S v :=
  (Skein.ballEquiv_mk _).trans (L.shell S v)

/-- Certified Khovanov nullary-shell vacuum-grade and lasagna evaluation package. -/
structure KhovanovVacuumCertification (K : Type) [Field K] (T : FunctorialGl2Theory K) where
  /-- Split ball readings. -/
  readings : KhovanovBallReadings T
  /-- Lasagna laws for the readings. -/
  laws : KhovanovLasagnaLaws readings
  /-- The empty-ball evaluation has homological degree `0`. -/
  empty_mem_grade_zero :
    readings.eval (Filling.emptyBall T.linkHomology) ∈ T.linkGrade FramedLink.empty 0
  /-- The empty-link homology has `finrank = 1`. -/
  finrank_empty : Module.finrank K (T.linkHomology FramedLink.empty) = 1
  /-- Agreement of the empty-link unit equivalence with the vacuum evaluation line. -/
  emptyLinkUnit_eq :
    T.emptyLinkUnit laws.emptyDiagram = emptyLinkEquiv (khovanovLasagnaTheory readings laws)
  /-- On every one-input spherical cobordism, ball evaluation agrees with `T.cobordismMap`. -/
  shell_eval_eq : ∀ {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ'),
    S.eval (khovanovLasagnaAlgebra readings laws) = T.cobordismMap S
  /-- `S⁴` rank and `finrank` bounds for `khovanovLasagnaTheory`. -/
  sphere_rank_le_one : ∀ o : standardS4.Orientation,
    Module.rank K ((khovanovLasagnaTheory readings laws).S standardS4 o) ≤ 1 ∧
      Module.finrank K ((khovanovLasagnaTheory readings laws).S standardS4 o) ≤ 1

/-- Construct `KhovanovVacuumCertification` from any `KhovanovBallReadings` and
`KhovanovLasagnaLaws`. -/
def KhovanovVacuumCertification.ofLaws (R : KhovanovBallReadings T)
    (L : KhovanovLasagnaLaws R) : KhovanovVacuumCertification K T where
  readings := R
  laws := L
  empty_mem_grade_zero := readings_eval_emptyBall_mem_grade_zero R
  finrank_empty := (khovanovLasagnaTheory R L).finrank_empty
  emptyLinkUnit_eq := khovanov_emptyLinkUnit_eq_emptyLinkEquiv R L
  shell_eval_eq S := khovanovLasagnaAlgebra_shell R L S
  sphere_rank_le_one o :=
    ⟨(khovanovLasagnaTheory R L).sphere_rank o,
      finrank_standardS4_le_one (khovanovLasagnaAlgebra R L)
        (khovanovLasagnaTheory R L).span_empty o _⟩

end KhovanovVacuumPackage

section ScalarSpecialization

variable {k : Type} [CommRing k]

/-- Public product-substitution identity for the scalar lasagna algebra: replacing factor `i`
by a product of inner labels reproduces the outer product. -/
theorem scalar_subst_prod_eq {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} {F : Filling (fun _ => k) W o c} {i : Fin F.n}
    {G : BallFilling (fun _ => k) (F.link i)}
    (hv : ∏ j, G.label j = F.label i) :
    ∏ j, (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.label j) G.label) j =
      ∏ j, F.label j := by
  classical
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hv]
  rw [← Finset.prod_subtype (Finset.univ.erase i) (by simp) F.label,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- In the scalar lasagna algebra, every nullary ball filling (`n = 0`) evaluates to `1`. -/
theorem scalar_ev_nullary {ℓ : FramedLink}
    (G : BallFilling (LasagnaAlgebra.scalar k).H ℓ) (hn : G.n = 0) :
    (LasagnaAlgebra.scalar k).ev G = (1 : k) := by
  let : IsEmpty (Fin G.n) := ⟨fun i => (Fin.cast hn i).elim0⟩
  change ∏ i : Fin G.n, (G.label i : k) = 1
  exact Finset.prod_eq_one fun i _ => isEmptyElim i

/-- On degree-zero graded inputs (the scalar grading), `SignedInputs.sign` is identically `1`
and `SignedInputs.transport` reduces to the unsigned `PiTensorProduct.reindex`. -/
theorem scalar_signedInputs_transport_eq_reindex {B : Type*} [Fintype B] {n : ℕ}
    (M : B → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (a b : Fin n ≃ B) :
    SignedInputs.transport (fun _ : B => (0 : ℤ)) k M a b =
      (((PiTensorProduct.reindex k M a.symm).symm.trans
        (PiTensorProduct.reindex k M b.symm)).toLinearMap) := by
  have hsign : SignedInputs.sign (fun _ : B => (0 : ℤ)) a b = 1 :=
    sign_eq_one_of_even (fun _ : B => (0 : ℤ)) (fun _ => rfl) a b
  simp [SignedInputs.transport, hsign]

omit [CommRing k] in
/-- Equal input tags in the scalar lasagna algebra have equal scalar labels. -/
theorem scalar_label_eq_of_tag {W₁ W₂ : Type}
    [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)} {c₁ : SurfaceData W₁}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)} {c₂ : SurfaceData W₂}
    {F : Filling (fun _ => k) W₁ o₁ c₁} {F' : Filling (fun _ => k) W₂ o₂ c₂}
    {i : Fin F.n} {j : Fin F'.n} (h : F'.tag j = F.tag i) :
    F'.label j = F.label i :=
  congrArg (fun t : (Σ _ : FramedLink, k) => t.2) h

/-- The Koszul sign of any position permutation acts trivially on products of `scalarGrade`
elements. -/
theorem scalar_signed_prod_invariant {B : Type} [Fintype B]
    (deg : B → ℤ) (labels : B → k)
    (h : ∀ j, labels j ∈ LasagnaAlgebra.scalarGrade k (deg j)) (a b : B → ℕ) :
    ((signOfPositions deg a b : ℤ) : k) • (∏ j, labels j) = ∏ j, labels j := by
  by_cases hz : ∀ j, deg j = 0
  · have hs : signOfPositions deg a b = 1 :=
      signOfPositions_eq_one_of_even deg (fun j => by simp [hz j]) a b
    simp [hs]
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have hj0 : labels j = 0 := by simpa [LasagnaAlgebra.scalarGrade, hj] using h j
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, smul_zero]

/-- Signed isotopy invariance of the scalar label product on any oriented four-manifold. -/
theorem scalar_prod_iso {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F F' : Filling (fun _ => k) W o c) (ε : ℤˣ)
    (hiso : F.SignedIsotopy (LasagnaAlgebra.scalar k).grade F' ε) :
    (∏ i : Fin F.n, F.label i) = ((ε : ℤ) : k) • (∏ i : Fin F'.n, F'.label i) := by
  cases hiso with
  | ordered h _ =>
    simpa using Fintype.prod_equiv _ _ _ fun i => (scalar_label_eq_of_tag (h.2.1 i)).symm
  | homogeneous h deg hd =>
    have hprod : ∏ i, F.label i = ∏ i, F'.label i :=
      Fintype.prod_equiv _ _ _ fun i => (scalar_label_eq_of_tag (h.2.1 i)).symm
    rw [← hprod, scalar_signed_prod_invariant deg F.label hd]

/-- Signed ball substitution invariance of the scalar label product on any oriented
four-manifold. -/
theorem scalar_prod_subst {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling (fun _ => k) W o c) (i : Fin F.n)
    (G : BallFilling (fun _ => k) (F.link i)) (F' : Filling (fun _ => k) W o c) (ε : ℤˣ)
    (hsubst : F.SignedSubst (LasagnaAlgebra.scalar k).grade i G F' ε)
    (hv : ∏ j, G.label j = F.label i) :
    (∏ j : Fin F.n, F.label j) = ((ε : ℤ) : k) • (∏ j : Fin F'.n, F'.label j) := by
  have hprod_of : ∀ {e : Fin F'.n ≃ {j : Fin F.n // j ≠ i} ⊕ Fin G.n},
      F.IsSubstAlong i G F' e →
      ∏ j, F'.label j =
        ∏ j, (Sum.elim (fun j : {j : Fin F.n // j ≠ i} => F.label j) G.label) j := by
    intro e h
    refine Fintype.prod_equiv e _ _ fun j => ?_
    obtain ⟨x, rfl⟩ := e.symm.surjective j
    rcases x with x | x
    · simpa using scalar_label_eq_of_tag (h.1 x).1
    · simpa using scalar_label_eq_of_tag (h.2.1 x).1
  cases hsubst with
  | ordered hs =>
    obtain ⟨e, _, h⟩ := hs
    simpa [hprod_of h] using (scalar_subst_prod_eq hv).symm
  | homogeneous h outer inner ho hi =>
    rw [hprod_of h, scalar_signed_prod_invariant _ _ (Sum.rec (fun j => ho j.val) hi)]
    exact (scalar_subst_prod_eq hv).symm

/-- **Global scalar evaluation functional** `Skein (LasagnaAlgebra.scalar k) W o c →ₗ[k] k` on
an *arbitrary* oriented smooth four-manifold `(W, o)` with boundary condition `c`, sending the
class of a filling to the product of its input labels. -/
def scalarSkeinEval (W : Type) [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W) :
    Skein (LasagnaAlgebra.scalar k) W o c →ₗ[k] k :=
  Skein.lift (A := LasagnaAlgebra.scalar k) (fun F => ∏ i : Fin F.n, (F.label i : k))
    (fun F F' ε hiso => scalar_prod_iso F F' ε hiso)
    (fun F i G F' ε _ hsubst hv => scalar_prod_subst F i G F' ε hsubst hv)
    (fun (F : Filling (fun _ => k) W o c) i (v w : k) => by
      classical
      change ∏ j, Function.update F.label i (v + w) j =
        ∏ j, Function.update F.label i v j + ∏ j, Function.update F.label i w j
      simp only [Finset.prod_update_of_mem (Finset.mem_univ i)]
      ring)
    (fun (F : Filling (fun _ => k) W o c) i (a v : k) => by
      classical
      change ∏ j, Function.update F.label i (a • v) j =
        a • ∏ j, Function.update F.label i v j
      simp only [Finset.prod_update_of_mem (Finset.mem_univ i), smul_eq_mul]
      ring)

@[simp] theorem scalarSkeinEval_mk {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (F : Filling (LasagnaAlgebra.scalar k).H W o c) :
    scalarSkeinEval W o c (Skein.mk F) = ∏ i : Fin F.n, (F.label i : k) :=
  Skein.lift_mk _ _ _ _ _ F

/-- The global scalar evaluation sends the empty filling to `1`. -/
theorem scalarSkeinEval_empty {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W] {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
    {c : SurfaceData W} (hc : ∀ᶠ x in cocompact W, (0 : E2) = c.f x ∧ x ∉ c.carrier) :
    scalarSkeinEval W o c (Skein.mk (Filling.empty (LasagnaAlgebra.scalar k).H o c hc)) = 1 := by
  rw [scalarSkeinEval_mk]
  exact Fin.prod_univ_zero _

/-- The global scalar evaluation sends every parallel torus-pair filling to `1`. -/
theorem scalarSkeinEval_torusPairs {X : ClosedSmooth4} (o : X.Orientation) (c : SurfaceData X)
    (cap : TorusCap X) (j : ℕ) :
    scalarSkeinEval X o c
      (Skein.mk (Filling.torusPairs (LasagnaAlgebra.scalar k).H o c cap.injective
        cap.isLocalDiffeomorph j)) = 1 := by
  rw [scalarSkeinEval_mk]
  exact Fin.prod_univ_zero _

/-- The global scalar evaluation is invariant under orientation-preserving diffeomorphisms. -/
theorem scalarSkeinEval_comp_map {W₁ W₂ : Type}
    [TopologicalSpace W₁] [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)}
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)}
    {c₁ : SurfaceData W₁} {c₂ : SurfaceData W₂}
    (φ : W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) (hφ : ∀ x, IsOrientationPreservingAt o₁ o₂ φ x)
    (hc : c₂.IsMapOf φ.toEquiv c₁) :
    (scalarSkeinEval (k := k) W₂ o₂ c₂).comp
        (Skein.map (A := LasagnaAlgebra.scalar k) φ hφ hc) =
      scalarSkeinEval (k := k) W₁ o₁ c₁ := by
  refine Skein.hom_ext fun F => ?_
  simp only [LinearMap.comp_apply, Skein.map_mk, scalarSkeinEval_mk]
  rfl

/-- On the four-ball `ℝ⁴`, `scalarSkeinEval` agrees identically with `Skein.ballEval`. -/
theorem scalarSkeinEval_eq_ballEval (ℓ : FramedLink) :
    scalarSkeinEval (k := k) E4 stdOrientation ℓ.toSurfaceData =
      Skein.ballEval (LasagnaAlgebra.scalar k) ℓ := by
  refine Skein.hom_ext fun G => ?_
  exact (scalarSkeinEval_mk G).trans (Skein.ballEval_mk (A := LasagnaAlgebra.scalar k) G).symm

section ScalarSharpness

variable (K : Type) [Field K]

/-- On `S⁴`, the global scalar evaluation yields an explicit linear equivalence
`Skein (LasagnaAlgebra.scalar K) S4 o c ≃ₗ[K] K`, sending the empty filling to `1`. -/
def scalarSphereEquiv (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Skein (LasagnaAlgebra.scalar K) S4 o c ≃ₗ[K] K :=
  LinearEquiv.ofLinearMap
    (scalarSkeinEval (k := K) S4 o c)
    (LinearMap.toSpanSingleton K (Skein (LasagnaAlgebra.scalar K) S4 o c)
      (Skein.mk (Filling.empty (LasagnaAlgebra.scalar K).H o c (by simp))))
    (LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
        scalarSkeinEval_empty, smul_eq_mul, mul_one, LinearMap.id_apply])
    (Skein.hom_ext fun F => by
      obtain ⟨_, _, a, _, _, _, _, _, ha⟩ :=
        exists_ballChart_and_smul_sphere (LasagnaAlgebra.scalar K)
          (LasagnaTheory.scalar K).span_empty o c F
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
      rw [ha, map_smul, scalarSkeinEval_empty, smul_eq_mul, mul_one])

@[simp] theorem scalarSphereEquiv_apply
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4)
    (x : Skein (LasagnaAlgebra.scalar K) S4 o c) :
    scalarSphereEquiv K o c x = scalarSkeinEval (k := K) S4 o c x := rfl

@[simp] theorem scalarSphereEquiv_symm_one
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    (scalarSphereEquiv K o c).symm 1 =
      Skein.mk (Filling.empty (LasagnaAlgebra.scalar K).H o c (by simp)) := by
  simp [scalarSphereEquiv]

/-- **Sharpness of the `S⁴` rank-one bound**: for `LasagnaAlgebra.scalar K`, the skein lasagna
module of `S⁴` has exact cardinal rank `1`. -/
theorem scalar_sphere_rank_eq_one
    (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4) :
    Module.rank K (Skein (LasagnaAlgebra.scalar K) S4 o c) = 1 := by
  rw [(scalarSphereEquiv K o c).rank_eq, Module.rank_self]

/-- **Sharpness of the `S⁴` finrank bound**: for `LasagnaAlgebra.scalar K`, the skein lasagna
module of `standardS4` has exact finite dimension `1`. -/
theorem scalar_standardS4_finrank_eq_one (o : standardS4.Orientation) :
    Module.finrank K ((LasagnaTheory.scalar K).S standardS4 o) = 1 := by
  have e : ((LasagnaTheory.scalar K).S standardS4 o) ≃ₗ[K] K :=
    scalarSphereEquiv K o (SurfaceData.empty S4)
  exact e.finrank_eq.trans (Module.finrank_self K)

/-- **Package 4b: Scalar Lasagna Algebra Specialization & S⁴ Sharpness.** -/
structure ScalarSpecializationPackage (K : Type) [Field K] where
  /-- The scalar lasagna theory over `K`. -/
  theory : LasagnaTheory K
  /-- Agreement with `LasagnaTheory.scalar K`. -/
  theory_eq : theory = LasagnaTheory.scalar K
  /-- Evaluation of the empty ball equals `1`. -/
  ev_emptyBall :
    (LasagnaAlgebra.scalar K).ev (Filling.emptyBall (LasagnaAlgebra.scalar K).H) = (1 : K)
  /-- Global diffeomorphism-invariant scalar evaluation on arbitrary oriented four-manifolds. -/
  globalEval : ∀ (W : Type) [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W),
    Skein (LasagnaAlgebra.scalar K) W o c →ₗ[K] K
  /-- Explicit isomorphism `Skein (scalar K) S⁴ ≃ₗ[K] K`. -/
  sphereEquiv : ∀ (o : TauCeti.Manifold.Orientation (𝓡 4) S4 (Fin 4)) (c : SurfaceData S4),
    Skein (LasagnaAlgebra.scalar K) S4 o c ≃ₗ[K] K
  /-- Exact sharpness of the `S⁴` rank and `finrank` bounds. -/
  sphere_rank_exact : ∀ o : standardS4.Orientation,
    Module.rank K ((LasagnaTheory.scalar K).S standardS4 o) = 1 ∧
      Module.finrank K ((LasagnaTheory.scalar K).S standardS4 o) = 1

/-- Canonical `ScalarSpecializationPackage K` for any field `K`. -/
def ScalarSpecializationPackage.canonical (K : Type) [Field K] :
    ScalarSpecializationPackage K where
  theory := LasagnaTheory.scalar K
  theory_eq := rfl
  ev_emptyBall := LasagnaAlgebra.scalar_ev_emptyBall K
  globalEval W := fun o c => scalarSkeinEval (k := K) W o c
  sphereEquiv o c := scalarSphereEquiv K o c
  sphere_rank_exact o :=
    ⟨scalar_sphere_rank_eq_one K o (SurfaceData.empty S4),
      scalar_standardS4_finrank_eq_one K o⟩

end ScalarSharpness

end ScalarSpecialization

end KhovanovVacuumAndScalar

/-! ### Section 5: Master Unifying Assembly Package & Top-Level Theorems -/

section MasterAssembly

/-- **Master Unifying Assembly System (`SkeinLasagnaSphereSystem`):**
Combines all four packages for any `LasagnaTheory K`:
1. Diffeomorphism-equivariant skein functor & Koszul signed-input transport
   (`SkeinFunctorTransportPackage`),
2. Four-ball radial equivalence, arbitrary positive scaling invariance, interior disk puncturing,
   ball compression, and `S⁴` rank-one / finrank-one bounds (`SphereCompressionPackage`),
3. Framed torus parallel-pair cap interface with closed-disk support, diffeomorphism transport,
   and G.3b exotic-sphere detection (`TorusCapLasagnaPackage`),
4. One-dimensional empty-link vacuum line (`emptyLinkEquiv`, `finrank_empty = 1`). -/
structure SkeinLasagnaSphereSystem (K : Type) [Field K] where
  /-- The underlying lasagna theory. -/
  theory : LasagnaTheory K
  /-- Package 1: Diffeomorphism-equivariant skein functor and Koszul transport. -/
  functorPkg : SkeinFunctorTransportPackage K
  /-- Package 2: Four-ball radial compression, puncturing, and `S⁴` rank-one bounds. -/
  compressionPkg : SphereCompressionPackage K
  /-- Agreement of the underlying lasagna algebras across packages. -/
  algebra_eq_functor : functorPkg.algebra = theory.algebra
  algebra_eq_compression : compressionPkg.algebra = theory.algebra
  /-- Package 3: Framed torus parallel-pair cap package on every closed four-manifold and cap. -/
  torusCapPkg : ∀ (X : ClosedSmooth4) (o : X.Orientation),
    TorusCap X → TorusCapLasagnaPackage K theory X o
  /-- Empty-link line identification `K ≃ₗ[K] H ∅`. -/
  emptyLine : K ≃ₗ[K] theory.algebra.H FramedLink.empty
  /-- Exact `finrank = 1` of the empty-link homology. -/
  finrank_empty_eq_one : Module.finrank K (theory.algebra.H FramedLink.empty) = 1

/-- Construct the full `SkeinLasagnaSphereSystem` from any `LasagnaTheory K`. -/
def SkeinLasagnaSphereSystem.ofTheory {K : Type} [Field K] (T : LasagnaTheory K) :
    SkeinLasagnaSphereSystem K where
  theory := T
  functorPkg := SkeinFunctorTransportPackage.canonical T.algebra
  compressionPkg := SphereCompressionPackage.ofSpanEmpty T.algebra T.span_empty
  algebra_eq_functor := rfl
  algebra_eq_compression := rfl
  torusCapPkg _ o cap := TorusCapLasagnaPackage.mkOfCap T o cap
  emptyLine := emptyLinkEquiv T
  finrank_empty_eq_one := T.finrank_empty

/-- Instantiate `SkeinLasagnaSphereSystem` for Khovanov homology via `khovanovLasagnaTheory`. -/
def SkeinLasagnaSphereSystem.ofKhovanov {K : Type} [Field K] {T : FunctorialGl2Theory K}
    (R : KhovanovBallReadings T) (L : KhovanovLasagnaLaws R) :
    SkeinLasagnaSphereSystem K :=
  SkeinLasagnaSphereSystem.ofTheory (khovanovLasagnaTheory R L)

/-- Instantiate `SkeinLasagnaSphereSystem` for the scalar consistency theory
`LasagnaTheory.scalar K`. -/
def SkeinLasagnaSphereSystem.ofScalar (K : Type) [Field K] :
    SkeinLasagnaSphereSystem K :=
  SkeinLasagnaSphereSystem.ofTheory (LasagnaTheory.scalar K)

/-- **Top-Level Master Theorem 1 (`skein_lasagna_sphere_assembly`):**
For any `LasagnaTheory K`, unifies:
1. Functorial diffeomorphism invariance and Koszul signed-input transport,
2. Arbitrary positive radial scaling invariance and four-ball evaluation equivalence,
3. Interior disk puncturing and sequential two-disk excision invariance,
4. `S⁴` rank-one and finrank-one bounds and empty-span surjectivity,
5. Framed torus parallel-pair closed-disk support, diffeomorphism transport, `S⁴` proportionality,
   and G.3b exotic-sphere detection from linearly independent torus pairs or `rank ≥ 2`,
6. Exact `finrank = 1` of the empty-link homology. -/
theorem skein_lasagna_sphere_assembly {K : Type} [Field K] (T : LasagnaTheory K) :
    -- (1) Empty-link line is one-dimensional
    (Module.finrank K (T.algebra.H FramedLink.empty) = 1 ∧
      Module.rank K (T.algebra.H FramedLink.empty) = 1) ∧
    -- (2) Arbitrary positive radial scaling acts trivially on every four-ball skein module
    (∀ (ℓ : FramedLink) (t : ℝ) (ht : 0 < t),
      Skein.map (A := T.algebra) (scaleDiffeo t ht)
        (isOrientationPreservingAt_scaleDiffeo t ht) (Filling.isMapOf_scale ℓ t ht) =
        LinearMap.id) ∧
    -- (3) Interior disk puncturing preserves skein class and evaluation
    (∀ {L ℓ : FramedLink} {F : BallFilling T.algebra.H L} {B : BallFilling T.algebra.H ℓ}
      (C : Filling.DiskChart F B),
      Skein.mk (A := T.algebra) (C.puncture (T.algebra.ev B)) = Skein.mk F ∧
        T.algebra.ev (C.puncture (T.algebra.ev B)) = T.algebra.ev F) ∧
    -- (4) S⁴ skein module is spanned by the empty filling and has rank & finrank ≤ 1
    (∀ (o : standardS4.Orientation),
      Submodule.span K
        {Skein.mk (A := T.algebra) (Filling.empty T.algebra.H o (SurfaceData.empty standardS4)
          (by simp))} = ⊤ ∧
      Module.rank K (T.S standardS4 o) ≤ 1 ∧
      Module.finrank K (T.S standardS4 o) ≤ 1) ∧
    -- (5) Framed torus parallel pairs lie in cap.closedDisk, vanish at j = 0 to the empty class,
    --     are proportional on S⁴, and yield G.3b exotic-sphere detection
    (∀ (X : ClosedSmooth4) (o : X.Orientation) (cap : TorusCap X),
      (∀ j, (Filling.torusPairs T.algebra.H o (SurfaceData.empty X) cap.injective
          cap.isLocalDiffeomorph j).surface.carrier ⊆ cap.closedDisk) ∧
      T.torusPairs X o cap 0 =
        T.cls (Filling.empty T.algebra.H o (SurfaceData.empty X) (by simp)) ∧
      (∀ j₁ j₂,
        LinearIndependent K ![T.torusPairs X o cap j₁, T.torusPairs X o cap j₂] →
          IsEmpty (X.Diffeo standardS4))) ∧
    -- (6) Any manifold with skein rank ≥ 2 is not diffeomorphic to standardS4
    (∀ (X : ClosedSmooth4) (o : X.Orientation),
      2 ≤ Module.rank K (T.S X o) → IsEmpty (X.Diffeo standardS4)) := by
  refine ⟨⟨T.finrank_empty, rank_empty_eq_one T⟩,
    fun _ t ht => skein_map_scaleDiffeo_eq_id t ht,
    fun C => ⟨C.mk_puncture, diskChart_eval_puncture C⟩,
    fun o => ⟨span_singleton_empty_sphere T.algebra T.span_empty o (SurfaceData.empty standardS4),
      T.sphere_rank o,
      finrank_standardS4_le_one T.algebra T.span_empty o (SurfaceData.empty standardS4)⟩,
    fun X o cap =>
      ⟨fun j => torusPairs_carrier_subset_closedDisk o (SurfaceData.empty X) cap j,
        T.torusPairs_zero X o cap,
        fun j₁ j₂ hli => isEmpty_diffeo_of_linearIndependent_torusPairs T X o cap j₁ j₂ hli⟩,
    fun X o hr => isEmpty_diffeo_of_two_le_rank T X o hr⟩

/-- **Top-Level Master Theorem 2 (`khovanov_vacuum_and_scalar_sharpness_assembly`):**
Connects the Khovanov nullary-shell vacuum-grade certification with the scalar specialization:
- For any `FunctorialGl2Theory K` equipped with `KhovanovBallReadings` and `KhovanovLasagnaLaws`,
  the empty-ball evaluation lies in homological degree `0`, generates the 1-dimensional empty-link
  homology matching `T.emptyLinkUnit`, evaluates one-input spherical cobordisms to `T.cobordismMap`,
  and satisfies `rank ≤ 1` and `finrank ≤ 1` on `standardS4`.
- The upper bound `rank ≤ 1` on `standardS4` is sharp: `LasagnaTheory.scalar K` achieves exact
  `rank = 1` and `finrank = 1` via the global diffeomorphism-invariant functional
  `scalarSkeinEval`, with every parallel torus-pair filling evaluating to `1`. -/
theorem khovanov_vacuum_and_scalar_sharpness_assembly {K : Type} [Field K]
    (T : FunctorialGl2Theory K) (R : KhovanovBallReadings T) (L : KhovanovLasagnaLaws R) :
    -- Khovanov vacuum-grade certification & shell/sphere laws
    (R.eval (Filling.emptyBall T.linkHomology) ∈ T.linkGrade FramedLink.empty 0 ∧
      Module.finrank K (T.linkHomology FramedLink.empty) = 1 ∧
      T.emptyLinkUnit L.emptyDiagram = emptyLinkEquiv (khovanovLasagnaTheory R L) ∧
      (∀ {ℓ ℓ' : FramedLink} (S : SphericalCobordism ℓ ℓ') (v : T.linkHomology ℓ),
        Skein.ballEquiv (khovanovLasagnaAlgebra R L) ℓ' (Skein.mk (S.labelled v)) =
          T.cobordismMap S v) ∧
      (∀ o : standardS4.Orientation,
        Module.rank K ((khovanovLasagnaTheory R L).S standardS4 o) ≤ 1 ∧
          Module.finrank K ((khovanovLasagnaTheory R L).S standardS4 o) ≤ 1)) ∧
    -- Scalar specialization sharpness on S⁴ and global torus-pair evaluation
    ((∀ o : standardS4.Orientation,
        Module.rank K ((LasagnaTheory.scalar K).S standardS4 o) = 1 ∧
          Module.finrank K ((LasagnaTheory.scalar K).S standardS4 o) = 1) ∧
      (∀ (X : ClosedSmooth4) (o : X.Orientation) (cap : TorusCap X) (j : ℕ),
        scalarSkeinEval (k := K) X o (SurfaceData.empty X)
          (Skein.mk (Filling.torusPairs (LasagnaAlgebra.scalar K).H o (SurfaceData.empty X)
            cap.injective cap.isLocalDiffeomorph j)) = 1)) ∧
    Nonempty (KhovanovVacuumCertification K T) ∧
    Nonempty (ScalarSpecializationPackage K) := by
  refine ⟨⟨readings_eval_emptyBall_mem_grade_zero R,
    (khovanovLasagnaTheory R L).finrank_empty,
    khovanov_emptyLinkUnit_eq_emptyLinkEquiv R L,
    fun S v => khovanov_ballEquiv_labelled_shell R L S v,
    fun o => ⟨(khovanovLasagnaTheory R L).sphere_rank o,
      finrank_standardS4_le_one (khovanovLasagnaAlgebra R L)
        (khovanovLasagnaTheory R L).span_empty o _⟩⟩,
    ⟨fun o => ⟨scalar_sphere_rank_eq_one K o (SurfaceData.empty S4),
        scalar_standardS4_finrank_eq_one K o⟩,
      fun X o cap j => scalarSkeinEval_torusPairs o (SurfaceData.empty X) cap j⟩,
    ⟨KhovanovVacuumCertification.ofLaws R L⟩,
    ⟨ScalarSpecializationPackage.canonical K⟩⟩

end MasterAssembly

end ExoticS4.Lasagna.SkeinLasagnaSphereAssembly
