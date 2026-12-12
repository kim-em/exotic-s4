module

public import ExoticS4.Lib.HomotopySphere.PathDescent.Arrows
public import ExoticS4.Lib.HomotopySphere.PathDescent.Subdivision
public import ExoticS4.Lib.HomotopySphere.PathDescent.Transport
public import ExoticS4.Lib.HomotopySphere.PathDescent.Gauge
public import ExoticS4.Lib.HomotopySphere.PathDescent.Development
public import ExoticS4.Lib.HomotopySphere.PathDescent.Descent
public import ExoticS4.Lib.HomotopySphere.PathDescent.LocalSections
public import ExoticS4.Lib.HomotopySphere.PathDescent.Generation
public import ExoticS4.Lib.HomotopySphere.PathDescent.Subgroup
public import ExoticS4.Lib.HomotopySphere.PathDescent.Functoriality
public import ExoticS4.Lib.HomotopySphere.VanKampen.StarCover
public import ExoticS4.Lib.HomotopySphere.VanKampen.TransportGrid
public import ExoticS4.Lib.HomotopySphere.VanKampen.UniversalProperty
public import ExoticS4.Lib.HomotopySphere.VanKampen.Functoriality
public import ExoticS4.Lib.HomotopySphere.VanKampen.Winding

/-!
# Van Kampen and Path-Transport Descent Assembly

This module unifies the fifteen module-system leaves of `ExoticS4.Lib.HomotopySphere.PathDescent`
and `ExoticS4.Lib.HomotopySphere.VanKampen` into a cohesive algebraic-topology assembly:

1. **Transport Dictionary**: A canonical bijection `transportEquiv` between curve-subdivision
   transports (`OAI.AlgebraicTopology.PathDescent.Transport`) and fundamental-groupoid transports
   (`OAI.AlgebraicTopology.VanKampen.Transport`), intertwining evaluation, basepoint monodromy,
   pullback, gauge transformations, and open-cover descent.
2. **`SquareSubdivisionDescentPackage`**: Bundled existence, chart restriction, uniqueness,
   square-subdivision homotopy invariance, and functoriality (pullback, group pushforward,
   gauge action, and `TransportCover` equivalence) for unrestricted group-valued path-transport
   descent over arbitrary open covers.
3. **`GaugeParallelSectionGenerationPackage`**: Gauge equivalence as an equivalence relation
   controlling monodromy subgroups and homotopy invariance, open-cover subgroup detection and
   fundamental-group generation, and existence plus uniqueness of global parallel sections of
   `LocalTrivializations` over simply connected spaces.
4. **`StarCoverVanKampenPackage`**: Functorial Seifert–van Kampen universal property for
   multi-edge star covers as an explicit equivalence
   `(Loops X P.basepoint →* G) ≃ StarCoverRepresentation P G`, generation of the fundamental
   group by center loops, side loops, and stable letters via `PathDescent.eq_top_of_cover`,
   agreement of star-cover gluing with `SquareSubdivisionDescentPackage`, and transport of star
   covers along homeomorphisms.
5. **`CyclicWindingFundamentalGroupBridge`**: Canonical `PathDescent.Transport` realizations of
   the winding-number isomorphisms `π₁(S¹) ≃ ℤ`, `π₁(ℂ \ {0}) ≃ ℤ`, and `π₁(S¹ × S¹) ≃ ℤ × ℤ`,
   compatibility along `S¹ ↪ ℂ \ {0}` (inducing an isomorphism on `π₁`), product transports, and
   the universal property of `π₁(S¹)` via `circleGen`.
6. **Master Assembly Theorems**: Top-level unifying theorems connecting all four packages.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.VanKampenPathDescentAssembly

open Set Function MulOpposite
open scoped unitInterval

/-- Shorthand namespace alias for `OAI.AlgebraicTopology.PathDescent`. -/
abbrev PDTransport := OAI.AlgebraicTopology.PathDescent.Transport

/-- Shorthand namespace alias for `OAI.AlgebraicTopology.VanKampen.Transport`. -/
abbrev VKTransport := OAI.AlgebraicTopology.VanKampen.Transport

/-!
## Section 1: Transport Dictionary (`PathDescent` ↔ `VanKampen`)

Both `PathDescent` and `VanKampen` model traversal-order fundamental groups as
`(FundamentalGroup X x)ᵐᵒᵖ` and fundamental-groupoid morphisms as `Path.Homotopic.Quotient x y`.
We establish a strict equivalence between `PathDescent.Transport` (defined via curve subdivision
and parametric squares) and `VanKampen.Transport` (defined directly on path homotopy classes),
and verify that every structural operation commutes with this equivalence.
-/

section TransportDictionary

open OAI.AlgebraicTopology

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
variable {G H J : Type*} [Group G] [Group H] [Group J]

/-- Convert a curve-subdivision transport (`PathDescent.Transport`) into a fundamental-groupoid
transport (`VanKampen.Transport`). -/
def pdToVkTransport (T : PathDescent.Transport X G) : VanKampen.Transport X G where
  val p := T.eval p
  val_id x := T.eval_refl x
  val_trans p q := T.eval_trans p q

/-- Convert a fundamental-groupoid transport (`VanKampen.Transport`) into a curve-subdivision
transport (`PathDescent.Transport`). -/
def vkToPdTransport (S : VanKampen.Transport X G) : PathDescent.Transport X G :=
  PathDescent.Transport.ofEval (fun p ↦ S.val p) S.val_id (fun a b ↦ S.val_trans a b)

@[simp]
lemma pdToVkTransport_val (T : PathDescent.Transport X G) {x y : X}
    (p : PathDescent.PathClass x y) :
    (pdToVkTransport T).val p = T.eval p := rfl

@[simp]
lemma vkToPdTransport_eval (S : VanKampen.Transport X G) {x y : X}
    (p : PathDescent.PathClass x y) :
    (vkToPdTransport S).eval p = S.val p :=
  PathDescent.Transport.ofEval_eval _ _ _ p

@[simp]
lemma pdToVkTransport_path (T : PathDescent.Transport X G) {x y : X} (p : Path x y) :
    (pdToVkTransport T).path p = T.evalPath p := rfl

@[simp]
lemma vkToPdTransport_evalPath (S : VanKampen.Transport X G) {x y : X} (p : Path x y) :
    (vkToPdTransport S).evalPath p = S.path p := by
  rw [PathDescent.Transport.evalPath_eval, vkToPdTransport_eval]
  rfl

@[simp]
lemma vkToPdTransport_pdToVkTransport (T : PathDescent.Transport X G) :
    vkToPdTransport (pdToVkTransport T) = T := by
  apply PathDescent.Transport.ext_eval
  intro x y p
  exact vkToPdTransport_eval (pdToVkTransport T) p

@[simp]
lemma pdToVkTransport_vkToPdTransport (S : VanKampen.Transport X G) :
    pdToVkTransport (vkToPdTransport S) = S := by
  apply VanKampen.Transport.ext
  intro x y p
  exact vkToPdTransport_eval S p

/-- Canonical equivalence between curve-subdivision transports and groupoid transports. -/
def transportEquiv (X G : Type*) [TopologicalSpace X] [Group G] :
    PathDescent.Transport X G ≃ VanKampen.Transport X G where
  toFun := pdToVkTransport
  invFun := vkToPdTransport
  left_inv := vkToPdTransport_pdToVkTransport
  right_inv := pdToVkTransport_vkToPdTransport

@[simp]
lemma pdToVkTransport_loops (T : PathDescent.Transport X G) (x : X) :
    (pdToVkTransport T).loops x = T.rep x := by
  ext g
  rfl

@[simp]
lemma vkToPdTransport_rep (S : VanKampen.Transport X G) (x : X) :
    (vkToPdTransport S).rep x = S.loops x := by
  ext g
  exact vkToPdTransport_eval S (VanKampen.toPathClass g)

@[simp]
lemma pdToVkTransport_pull (T : PathDescent.Transport Y G) (f : C(X, Y)) :
    pdToVkTransport (T.pull f) = (pdToVkTransport T).pull f := by
  apply VanKampen.Transport.ext
  intro x y p
  exact T.pull_eval f p

@[simp]
lemma vkToPdTransport_pull (S : VanKampen.Transport Y G) (f : C(X, Y)) :
    vkToPdTransport (S.pull f) = (vkToPdTransport S).pull f := by
  apply PathDescent.Transport.ext_eval
  intro x y p
  rw [vkToPdTransport_eval, VanKampen.Transport.val_pull,
    PathDescent.Transport.pull_eval, vkToPdTransport_eval]

@[simp]
lemma pdToVkTransport_gaugeTransform (T : PathDescent.Transport X G) (v : X → G) :
    pdToVkTransport (T.gaugeTransform v) = (pdToVkTransport T).gauge v := by
  apply VanKampen.Transport.ext
  intro x y p
  exact (PathDescent.Transport.Gauge.gaugeTransform T v).eval p

@[simp]
lemma vkToPdTransport_gauge (S : VanKampen.Transport X G) (v : X → G) :
    vkToPdTransport (S.gauge v) = (vkToPdTransport S).gaugeTransform v := by
  apply (transportEquiv X G).injective
  change pdToVkTransport (vkToPdTransport (S.gauge v)) =
    pdToVkTransport ((vkToPdTransport S).gaugeTransform v)
  rw [pdToVkTransport_vkToPdTransport, pdToVkTransport_gaugeTransform,
    pdToVkTransport_vkToPdTransport]

/-- Pushforward of a `VanKampen.Transport` along a group homomorphism. -/
def vkMapGroup (S : VanKampen.Transport X G) (f : G →* H) : VanKampen.Transport X H where
  val p := f (S.val p)
  val_id x := by rw [S.val_id, map_one]
  val_trans p q := by rw [S.val_trans, map_mul]

@[simp]
lemma vkMapGroup_val (S : VanKampen.Transport X G) (f : G →* H) {x y : X}
    (p : VanKampen.Arrow x y) :
    (vkMapGroup S f).val p = f (S.val p) := rfl

@[simp]
lemma pdToVkTransport_mapGroup (T : PathDescent.Transport X G) (f : G →* H) :
    pdToVkTransport (T.mapGroup f) = vkMapGroup (pdToVkTransport T) f := by
  apply VanKampen.Transport.ext
  intro x y p
  exact T.mapGroup_eval f p

@[simp]
lemma vkToPdTransport_vkMapGroup (S : VanKampen.Transport X G) (f : G →* H) :
    vkToPdTransport (vkMapGroup S f) = (vkToPdTransport S).mapGroup f := by
  apply PathDescent.Transport.ext_eval
  intro x y p
  rw [vkToPdTransport_eval, vkMapGroup_val, PathDescent.Transport.mapGroup_eval,
    vkToPdTransport_eval]

lemma pdToVkTransport_coboundary (v : X → G) {x y : X} (p : VanKampen.Arrow x y) :
    (pdToVkTransport (PathDescent.Transport.coboundary v)).val p = (v x)⁻¹ * v y :=
  PathDescent.Transport.eval_coboundary v p

lemma pdToVkTransport_trivialTransport {x y : X} (p : VanKampen.Arrow x y) :
    (pdToVkTransport (PathDescent.Transport.trivialTransport X G)).val p = (1 : G) :=
  PathDescent.Transport.trivialTransport_eval x y p

/-- Identification of `PathDescent.mapLoops` with `VanKampen.mapLoops`. -/
lemma mapLoops_eq_vkMapLoops (f : C(X, Y)) (x : X) :
    PathDescent.mapLoops f x = VanKampen.mapLoops f x := by
  apply MonoidHom.ext
  intro g
  apply VanKampen.toPathClass_injective (f x)
  rw [VanKampen.toPathClass_mapLoops]
  exact PathDescent.map_apply_pathClass f g

/-- Identification of `PathDescent.mapBasedLoops` with `VanKampen.mapBasedLoops`. -/
lemma mapBasedLoops_eq_vkMapBasedLoops (f : C(X, Y)) {b : Y} (a : X)
    (p : PathDescent.PathClass b (f a)) :
    PathDescent.mapBasedLoops f a p = VanKampen.mapBasedLoops f p := by
  apply MonoidHom.ext
  intro g
  apply VanKampen.toPathClass_injective b
  rw [VanKampen.toPathClass_mapBasedLoops]
  exact (PathDescent.pathClass_basedLoop p p ((PathDescent.LoopGroup.pathClass g).map f)).trans
    (Path.Homotopic.Quotient.trans_assoc p ((PathDescent.LoopGroup.pathClass g).map f) p.symm)

/-- Identification of `PathDescent.pathClassEquiv` with `VanKampen.arrowIso`. -/
lemma pathClassEquiv_eq_arrowIso (f : X ≃ₜ Y) (x y : X) :
    PathDescent.pathClassEquiv f x y = VanKampen.arrowIso f x y := by
  ext p
  rfl

/-- `VanKampen.groupIso` is the underlying homomorphism `PathDescent.mapLoops (homeoMap f) x`. -/
lemma groupIso_toMonoidHom_eq_pdMapLoops (f : X ≃ₜ Y) (x : X) :
    (VanKampen.groupIso f x).toMonoidHom = PathDescent.mapLoops (PathDescent.homeoMap f) x := by
  rw [mapLoops_eq_vkMapLoops]
  rfl

/-- The groupoid transport constructed from a loop homomorphism via `VanKampen.Transport.ofLoops`
is gauge-equivalent to the pushed-forward based transport in `PathDescent`. -/
lemma vkOfLoops_gaugeEquivalent_basedTransport [PathConnectedSpace X] (x : X)
    (u : VanKampen.Loops X x →* G) :
    PathDescent.Transport.GaugeEquivalent
      (vkToPdTransport (VanKampen.Transport.ofLoops u))
      ((PathDescent.basedTransport (PathDescent.normalizedPathSystem x)).mapGroup u) := by
  refine ⟨fun y ↦ u (PathDescent.basedLoop
    (VanKampen.Transport.normalizedPathClass x y)
    (PathDescent.normalizedPathSystem x y)
    (Path.Homotopic.Quotient.refl y)), ?_⟩
  apply PathDescent.Transport.Gauge.of_eval
  intro y z p
  rw [vkToPdTransport_eval, PathDescent.Transport.mapGroup_eval,
    PathDescent.basedTransport_eval]
  change u (VanKampen.toLoop ((VanKampen.Transport.normalizedPathClass x y).trans
      (p.trans (VanKampen.Transport.normalizedPathClass x z).symm))) =
    u _ * u _ * (u _)⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply PathDescent.LoopGroup.ext
  change (VanKampen.Transport.normalizedPathClass x y).trans
      (p.trans (VanKampen.Transport.normalizedPathClass x z).symm) = _
  simp [PathDescent.LoopGroup.pathClass_mul, PathDescent.LoopGroup.pathClass_inv,
    PathDescent.pathClass_basedLoop, Path.Homotopic.Quotient.trans_assoc]

end TransportDictionary

/-!
## Section 2: `SquareSubdivisionDescentPackage`

Unifies `PathDescent.{Arrows, Subdivision, Transport, Development, Descent}` with
`VanKampen.TransportGrid` into a bundled descent package for unrestricted group-valued transports
over arbitrary open covers, with functorial pullback, group pushforward, gauge action, and
compatibility with `TransportCover.descent`.
-/

section SquareSubdivisionDescent

open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.PathDescent

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {G H : Type*} [Group G] [Group H]

/-- Bundled unrestricted path-transport descent package over an open cover, recording existence,
chart restriction, uniqueness, open-cover extensionality, curve subdivision, partial development,
and parametric-square commutativity. -/
structure SquareSubdivisionDescentPackage (X ι G : Type*) [TopologicalSpace X] [Group G] where
  /-- The underlying open-cover local transport data. -/
  data : LocalTransports X ι G
  /-- The globally glued path transport. -/
  glued : PathDescent.Transport X G
  /-- Restriction to each chart recovers the prescribed local transport. -/
  restrict_eq : ∀ i, glued.pull (data.incl i) = data.read i
  /-- Curves contained in a single chart are evaluated by that chart's local transport. -/
  read_inChart : ∀ {i : ι} {c : Curve X}, data.InChart i c → glued.read c = data.locallyRead i c
  /-- Uniqueness of any global transport restricting to the local transports. -/
  unique : ∀ T : PathDescent.Transport X G, (∀ i, T.pull (data.incl i) = data.read i) → T = glued
  /-- Two global transports agreeing on every chart of the cover are equal. -/
  ext_cover : ∀ T T' : PathDescent.Transport X G,
    (∀ i, T.pull (data.incl i) = T'.pull (data.incl i)) → T = T'
  /-- Every curve admits a finite monotone subdivision subordinate to the open cover. -/
  subdivision_exists : ∀ γ : Curve X, ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
    (∀ n, ∃ i, data.InChart i (part γ (t n) (t (n + 1))))
  /-- Every curve admits a full partial-transport development with terminal value `glued.read`. -/
  partial_development : ∀ γ : Curve X,
    ∃ v : I → G, data.IsPartialTransport γ v 1 ∧ v 1 = glued.read γ
  /-- Homotopy square commutativity of the glued transport on every parametric square. -/
  square_commutes : ∀ F : ParamSquare X,
    glued.read (row F 0) * glued.read (col F 1) = glued.read (col F 0) * glued.read (row F 1)

namespace SquareSubdivisionDescentPackage

/-- Construct the canonical `SquareSubdivisionDescentPackage` from any `LocalTransports` data. -/
def ofLocalTransports (D : LocalTransports X ι G) : SquareSubdivisionDescentPackage X ι G where
  data := D
  glued := D.glued
  restrict_eq := D.glued_patch
  read_inChart := D.glued_of_inChart
  unique := D.glued_unique
  ext_cover T T' h :=
    PathDescent.Transport.ext_of_cover T T' D.chart D.opens D.cover D.incl (fun _ _ ↦ rfl) h
  subdivision_exists := D.subdivide
  partial_development γ := ⟨D.solution γ, D.solution_spec γ, rfl⟩
  square_commutes := D.global_square

/-- Existence and uniqueness of a global path transport matching `D` on every chart. -/
theorem existsUnique_glued (P : SquareSubdivisionDescentPackage X ι G) :
    ∃! T : PathDescent.Transport X G, ∀ i, T.pull (P.data.incl i) = P.data.read i :=
  ⟨P.glued, P.restrict_eq, P.unique⟩

/-- Evaluation of the glued transport on any path class factoring through a chart `i`. -/
theorem glued_eval_chart (P : SquareSubdivisionDescentPackage X ι G) (i : ι)
    {x y : P.data.chart i} (a : PathClass x y) :
    P.glued.eval (a.map (P.data.incl i)) = (P.data.read i).eval a := by
  rw [← P.glued.pull_eval (P.data.incl i) a, P.restrict_eq i]

/-- Monodromy representation of the glued transport at a chart point restricts to the chart's
local monodromy representation. -/
theorem glued_rep_comp_chart (P : SquareSubdivisionDescentPackage X ι G) (i : ι)
    (x : P.data.chart i) :
    (P.glued.rep x.val).comp (PathDescent.mapLoops (P.data.incl i) x) =
      (P.data.read i).rep x := by
  change (P.glued.rep ((P.data.incl i) x)).comp (PathDescent.mapLoops (P.data.incl i) x) =
    (P.data.read i).rep x
  rw [← P.glued.rep_pull (P.data.incl i) x, P.restrict_eq i]

/-- Two global transports have identical monodromy everywhere whenever they agree on every chart. -/
theorem rep_eq_of_cover_pullback (P : SquareSubdivisionDescentPackage X ι G)
    {T T' : PathDescent.Transport X G}
    (h : ∀ i, T.pull (P.data.incl i) = T'.pull (P.data.incl i)) (x : X) :
    T.rep x = T'.rep x := by
  rw [P.ext_cover T T' h]

/-- Pull back local transport data along a continuous map `f : C(Y, X)`. -/
def pullbackData (D : LocalTransports X ι G) (f : C(Y, X)) : LocalTransports Y ι G where
  chart i := f ⁻¹' D.chart i
  opens i := (D.opens i).preimage f.continuous
  cover y := D.cover (f y)
  read i := (D.read i).pull ⟨fun y ↦ ⟨f y.val, y.property⟩, by fun_prop⟩
  agree i j γ δ h := by
    apply D.agree i j
      ⟨fun t ↦ ⟨f (γ t).val, (γ t).property⟩, by fun_prop⟩
      ⟨fun t ↦ ⟨f (δ t).val, (δ t).property⟩, by fun_prop⟩
    intro t
    exact congrArg f (h t)

/-- Pull back a `SquareSubdivisionDescentPackage` along a continuous map `f : C(Y, X)`. -/
def pullback (P : SquareSubdivisionDescentPackage X ι G) (f : C(Y, X)) :
    SquareSubdivisionDescentPackage Y ι G :=
  ofLocalTransports (pullbackData P.data f)

/-- Pulling back local data and gluing coincides with gluing first and pulling back. -/
theorem pullback_glued_eq (P : SquareSubdivisionDescentPackage X ι G) (f : C(Y, X)) :
    (P.pullback f).glued = P.glued.pull f := by
  symm
  apply (P.pullback f).unique
  intro i
  change (P.glued.pull (P.data.incl i)).pull
      ⟨fun y : (pullbackData P.data f).chart i ↦ ⟨f y.val, y.property⟩, by fun_prop⟩ =
    (P.data.read i).pull ⟨fun y ↦ ⟨f y.val, y.property⟩, by fun_prop⟩
  rw [P.restrict_eq i]

/-- Push forward local transport data along a group homomorphism `φ : G →* H`. -/
def mapGroupData (D : LocalTransports X ι G) (φ : G →* H) : LocalTransports X ι H where
  chart := D.chart
  opens := D.opens
  cover := D.cover
  read i := (D.read i).mapGroup φ
  agree i j γ δ h := congrArg φ (D.agree i j γ δ h)

/-- Push forward a `SquareSubdivisionDescentPackage` along a group homomorphism `φ : G →* H`. -/
def mapGroup (P : SquareSubdivisionDescentPackage X ι G) (φ : G →* H) :
    SquareSubdivisionDescentPackage X ι H :=
  ofLocalTransports (mapGroupData P.data φ)

/-- Pushing forward local data along `φ` commutes with gluing. -/
theorem mapGroup_glued_eq (P : SquareSubdivisionDescentPackage X ι G) (φ : G →* H) :
    (P.mapGroup φ).glued = P.glued.mapGroup φ := by
  symm
  apply (P.mapGroup φ).unique
  intro i
  change (P.glued.pull (P.data.incl i)).mapGroup φ = (P.data.read i).mapGroup φ
  rw [P.restrict_eq i]

/-- Apply a global gauge function `v : X → G` to local transport data chart-by-chart. -/
def gaugeData (D : LocalTransports X ι G) (v : X → G) : LocalTransports X ι G where
  chart := D.chart
  opens := D.opens
  cover := D.cover
  read i := (D.read i).gaugeTransform (v ∘ D.incl i)
  agree i j γ δ h := by
    change v (γ 0).val * (D.read i).read γ * (v (γ 1).val)⁻¹ =
      v (δ 0).val * (D.read j).read δ * (v (δ 1).val)⁻¹
    rw [h 0, h 1, D.agree i j γ δ h]

/-- Gauge-transform a `SquareSubdivisionDescentPackage` by `v : X → G`. -/
def gauge (P : SquareSubdivisionDescentPackage X ι G) (v : X → G) :
    SquareSubdivisionDescentPackage X ι G :=
  ofLocalTransports (gaugeData P.data v)

/-- Gauge-transforming local data commutes with gluing. -/
theorem gauge_glued_eq (P : SquareSubdivisionDescentPackage X ι G) (v : X → G) :
    (P.gauge v).glued = P.glued.gaugeTransform v := by
  symm
  apply (P.gauge v).unique
  intro i
  have hg : PathDescent.Transport.Gauge (v ∘ P.data.incl i)
      ((P.glued.gaugeTransform v).pull (P.data.incl i)) (P.data.read i) := by
    rw [← P.restrict_eq i]
    exact (PathDescent.Transport.Gauge.gaugeTransform P.glued v).pull (P.data.incl i)
  exact hg.eq_gaugeTransform

/-- Convert `LocalTransports` data into a `VanKampen.TransportCover` via `pdToVkTransport`. -/
lemma toTransportCover (D : LocalTransports X ι G) :
    VanKampen.TransportCover (fun i ↦ pdToVkTransport (D.read i)) where
  isOpen := D.opens
  cover := D.cover
  agrees i j _ _ _ _ p q h := D.agree i j p.toContinuousMap q.toContinuousMap h

/-- The glued transport produced by `PathDescent.Descent` coincides under `pdToVkTransport` with
the glued transport produced by `VanKampen.TransportGrid`. -/
theorem pdToVkTransport_glued_eq_gridGlued (P : SquareSubdivisionDescentPackage X ι G) :
    pdToVkTransport P.glued = (toTransportCover P.data).gluedTransport := by
  symm
  apply (toTransportCover P.data).unique_gluing
  intro i
  rw [← pdToVkTransport_pull]
  exact congrArg pdToVkTransport (P.restrict_eq i)

/-- Convert any `VanKampen.TransportCover` into `PathDescent.LocalTransports` data. -/
def localTransportsOfTransportCover {U : ι → Set X} {T : ∀ i, VanKampen.Transport (U i) G}
    (w : VanKampen.TransportCover T) : LocalTransports X ι G where
  chart := U
  opens := w.isOpen
  cover := w.cover
  read i := vkToPdTransport (T i)
  agree i j γ δ h := by
    change (T i).path (asPath γ) = (T j).path (asPath δ)
    exact w.agrees i j (asPath γ) (asPath δ) h

/-- Construct a `SquareSubdivisionDescentPackage` directly from a `VanKampen.TransportCover`. -/
def ofTransportCover {U : ι → Set X} {T : ∀ i, VanKampen.Transport (U i) G}
    (w : VanKampen.TransportCover T) : SquareSubdivisionDescentPackage X ι G :=
  ofLocalTransports (localTransportsOfTransportCover w)

/-- The glued transport of `ofTransportCover w` agrees with `w.gluedTransport` via
`vkToPdTransport`. -/
theorem ofTransportCover_glued_eq {U : ι → Set X} {T : ∀ i, VanKampen.Transport (U i) G}
    (w : VanKampen.TransportCover T) :
    (ofTransportCover w).glued = vkToPdTransport w.gluedTransport := by
  symm
  apply (ofTransportCover w).unique
  intro i
  rw [← vkToPdTransport_pull]
  exact congrArg vkToPdTransport (w.pull_gluedTransport i)

end SquareSubdivisionDescentPackage

end SquareSubdivisionDescent

/-!
## Section 3: `GaugeParallelSectionGenerationPackage`

Unifies `PathDescent.{Gauge, LocalSections, Generation, Subgroup, Functoriality}`:
- Gauge equivalence as an equivalence relation characterizing conjugate monodromy representations
  and trivial monodromy on path-connected spaces;
- Homotopy invariance of pulled-back transports up to gauge;
- Open-cover subgroup containment and fundamental-group generation;
- Existence and uniqueness of global parallel sections for `LocalTrivializations` over simply
  connected spaces.
-/

section GaugeParallelSectionGeneration

open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.PathDescent
open OAI.AlgebraicTopology.PathDescent.Transport
open scoped PathOrder

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {G H : Type*} [Group G] [Group H]

/-- `GaugeEquivalent` is an equivalence relation on `PathDescent.Transport X G`. -/
theorem gaugeEquivalent_equivalence (X G : Type*) [TopologicalSpace X] [Group G] :
    Equivalence (GaugeEquivalent (X := X) (G := G)) where
  refl := GaugeEquivalent.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- A gauge transformation conjugates the monodromy image subgroup at every basepoint. -/
theorem gauge_rep_range {v : X → G} {A T : PathDescent.Transport X G}
    (h : Gauge v A T) (x : X) :
    (A.rep x).range = (T.rep x).range.map (MulAut.conj (v x)).toMonoidHom := by
  ext g
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨T.rep x γ, ⟨γ, rfl⟩, (h.rep x γ).symm⟩
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, h.rep x γ⟩

/-- A normal subgroup is invariant under arbitrary gauge equivalence of monodromy. -/
theorem monodromyIn_of_gaugeEquivalent_normal {A T : PathDescent.Transport X G}
    (h : GaugeEquivalent A T) {x : X} {K : Subgroup G} [K.Normal] :
    A.MonodromyIn x K ↔ T.MonodromyIn x K := by
  have forward : ∀ {S R : PathDescent.Transport X G}, GaugeEquivalent S R →
      R.MonodromyIn x K → S.MonodromyIn x K := by
    intro S R ⟨v, hv⟩ hR
    rintro _ ⟨γ, rfl⟩
    rw [hv.rep x γ, MulAut.conj_apply]
    exact ‹K.Normal›.conj_mem _ (hR ⟨γ, rfl⟩) (v x)
  exact ⟨forward h.symm, forward h⟩

/-- On a path-connected space, two transports are gauge-equivalent if and only if their
monodromy representations at a basepoint are conjugate in `G`. -/
theorem gaugeEquivalent_iff_conjugate_rep [PathConnectedSpace X] (b : X)
    (A T : PathDescent.Transport X G) :
    GaugeEquivalent A T ↔
      ∃ g : G, ∀ p : LoopGroup X b, A.rep b p = MulAut.conj g (T.rep b p) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v b, hv.rep b⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, gauge_of_conjugate_rep b (normalizedPathSystem b) g hg⟩

/-- On a path-connected space, a transport has trivial monodromy if and only if it is
gauge-equivalent to the constant-identity transport. -/
theorem trivialMonodromy_iff_gaugeEquivalent_trivial [PathConnectedSpace X]
    (T : PathDescent.Transport X G) :
    T.TrivialMonodromy ↔ GaugeEquivalent T (trivialTransport X G) := by
  constructor
  · intro h
    obtain ⟨b⟩ := ‹PathConnectedSpace X›.nonempty
    exact h.exists_trivialTransport (normalizedPathSystem b)
  · intro h
    exact (TrivialMonodromy.of_takesValuesIn
      (trivialTransport_takesValuesIn_bot X G)).gaugeEquivalent h

/-- Homotopic continuous maps induce conjugate monodromy representations for any transport. -/
theorem homotopy_conjugates_rep (T : PathDescent.Transport Y G) {r s : C(X, Y)}
    (H : r.Homotopy s) (x : X) (γ : LoopGroup X x) :
    (T.pull r).rep x γ =
      MulAut.conj (T.read (homotopyPath H x)) ((T.pull s).rep x γ) :=
  (Gauge.homotopy T H).rep x γ

/-- Homotopic continuous maps preserve trivial monodromy of pulled-back transports. -/
theorem homotopic_trivialMonodromy_iff (T : PathDescent.Transport Y G) {r s : C(X, Y)}
    (h : r.Homotopic s) :
    (T.pull r).TrivialMonodromy ↔ (T.pull s).TrivialMonodromy :=
  ⟨fun hr ↦ hr.gaugeEquivalent (GaugeEquivalent.homotopic T h).symm,
    fun hs ↦ hs.gaugeEquivalent (GaugeEquivalent.homotopic T h)⟩

/-- Homeomorphisms induce multiplicative isomorphisms on `LoopGroup` via `mapLoops_homeo_bij`. -/
def homeoLoopGroupEquiv (f : X ≃ₜ Y) (x : X) : LoopGroup X x ≃* LoopGroup Y (f x) :=
  MulEquiv.ofBijective (PathDescent.mapLoops (homeoMap f) x) (mapLoops_homeo_bij f x)

@[simp]
lemma homeoLoopGroupEquiv_apply (f : X ≃ₜ Y) (x : X) (g : LoopGroup X x) :
    homeoLoopGroupEquiv f x g = PathDescent.mapLoops (homeoMap f) x g := rfl

lemma homeoLoopGroupEquiv_eq_vkGroupIso (f : X ≃ₜ Y) (x : X) :
    homeoLoopGroupEquiv f x = VanKampen.groupIso f x := by
  apply MulEquiv.ext
  intro g
  change PathDescent.mapLoops (homeoMap f) x g = VanKampen.mapLoops (homeoMap f) x g
  rw [mapLoops_eq_vkMapLoops]

/-- A transport takes values in a subgroup `K` if and only if its restriction to every chart of
an open cover takes values in `K`. -/
theorem takesValuesIn_iff_cover (T : PathDescent.Transport X G) (K : Subgroup G)
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    T.TakesValuesIn K ↔ ∀ i, (T.pull (subtypeMap (U i))).TakesValuesIn K := by
  constructor
  · intro h i
    exact h.pull (subtypeMap (U i))
  · intro h
    apply TakesValuesIn.of_eval
    intro x y p
    exact T.mem_of_cover K ho hcov (fun i γ ↦ h i γ) p

/-- If local transports on an open cover all take values in a subgroup `K`, then their glued
transport takes values in `K` and has monodromy in `K` at every point. -/
theorem glued_takesValuesIn_of_charts (P : SquareSubdivisionDescentPackage X ι G)
    (K : Subgroup G) (h : ∀ i, (P.data.read i).TakesValuesIn K) :
    P.glued.TakesValuesIn K ∧ ∀ x, P.glued.MonodromyIn x K := by
  have ht : P.glued.TakesValuesIn K := by
    rw [takesValuesIn_iff_cover P.glued K P.data.opens P.data.cover]
    intro i
    rw [show subtypeMap (P.data.chart i) = P.data.incl i from rfl, P.restrict_eq i]
    exact h i
  exact ⟨ht, fun x ↦ ht.monodromyIn x⟩

/-- If every chart restriction of a transport is trivial (`TakesValuesIn ⊥`), the global transport
is `trivialTransport` and has trivial monodromy. -/
theorem eq_trivialTransport_of_cover (T : PathDescent.Transport X G)
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i, (T.pull (subtypeMap (U i))).TakesValuesIn ⊥) :
    T = trivialTransport X G ∧ T.TrivialMonodromy := by
  have ht : T.TakesValuesIn ⊥ := (takesValuesIn_iff_cover T ⊥ ho hcov).mpr h
  exact ⟨ht.eq_trivialTransport, TrivialMonodromy.of_takesValuesIn ht⟩

/-- The subgroup of `LoopGroup X x` generated by all rebased chart paths over an open cover equals
the whole fundamental group `⊤`. -/
theorem closure_cover_basedLoops_eq_top {x : X} (P : PathSystem x)
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i) :
    Subgroup.closure
      { g : LoopGroup X x | ∃ (i : ι) (y z : U i) (a : PathClass y z),
        g = basedLoop (P y.val) (P z.val) (a.map (subtypeMap (U i))) } = ⊤ :=
  eq_top_of_cover P _ ho hcov (fun i y z a ↦ Subgroup.subset_closure ⟨i, y, z, a, rfl⟩)

/-- Two homomorphisms out of `LoopGroup X x` coincide if they agree on all rebased chart paths
of an open cover. -/
theorem hom_ext_of_cover_basedLoops {x : X} (P : PathSystem x)
    {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    {φ ψ : LoopGroup X x →* G}
    (h : ∀ (i : ι) (y z : U i) (a : PathClass y z),
      φ (basedLoop (P y.val) (P z.val) (a.map (subtypeMap (U i)))) =
      ψ (basedLoop (P y.val) (P z.val) (a.map (subtypeMap (U i))))) :
    φ = ψ := by
  have heq : MonoidHom.eqLocus φ ψ = ⊤ := eq_top_of_cover P _ ho hcov h
  ext g
  have hg : g ∈ MonoidHom.eqLocus φ ψ := by rw [heq]; trivial
  exact hg

section ParallelSections

universe u v w
variable {S : Type u} [TopologicalSpace S] {F : S → Type v} {U₀ : Type w} {O : ι → Set S}

/-- Predicate that a global section of a locally trivialized family is locally constant in the
given trivializations. -/
def IsLocallyConstantSection (D : LocalTrivializations F U₀ O) (s : ∀ x, F x) : Prop :=
  ∀ i, ∃ c : U₀, ∀ x : O i, s x.val = D.branch i x c

/-- Any transport on a simply connected space has trivial monodromy. -/
theorem simplyConnected_trivialMonodromy [SimplyConnectedSpace S]
    (T : PathDescent.Transport S G) : T.TrivialMonodromy := by
  rw [TrivialMonodromy.iff_pathClass]
  intro x p
  rw [Subsingleton.elim p (Path.Homotopic.Quotient.refl x), T.eval_refl]

/-- The glued permutation transport associated to a `LocalTrivializations` over a simply connected
space has trivial monodromy and is gauge-equivalent to the trivial transport. -/
theorem localTrivializations_glued_trivial [SimplyConnectedSpace S]
    (D : LocalTrivializations F U₀ O) :
    D.transportData.glued.TrivialMonodromy ∧
      GaugeEquivalent D.transportData.glued (trivialTransport S (Equiv.Perm U₀)) := by
  have htriv : D.transportData.glued.TrivialMonodromy :=
    simplyConnected_trivialMonodromy D.transportData.glued
  exact ⟨htriv, (trivialMonodromy_iff_gaugeEquivalent_trivial D.transportData.glued).mp htriv⟩

/-- Two locally constant sections of a `LocalTrivializations` that agree at one point agree along
every continuous curve starting at that point. -/
theorem locallyConstantSection_agree_along_curve (D : LocalTrivializations F U₀ O)
    {s₁ s₂ : ∀ x, F x} (hs₁ : IsLocallyConstantSection D s₁)
    (hs₂ : IsLocallyConstantSection D s₂) (γ : Curve S) (h0 : s₁ (γ 0) = s₂ (γ 0)) :
    ∀ t : I, s₁ (γ t) = s₂ (γ t) := by
  let A : Set I := { t : I | s₁ (γ t) = s₂ (γ t) }
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨i, hi⟩ := D.cover (γ t)
    obtain ⟨c₁, hc₁⟩ := hs₁ i
    obtain ⟨c₂, hc₂⟩ := hs₂ i
    have hc : c₁ = c₂ := (D.branch i ⟨γ t, hi⟩).injective
      ((hc₁ ⟨γ t, hi⟩).symm.trans (ht.trans (hc₂ ⟨γ t, hi⟩)))
    refine Filter.mem_of_superset (((D.isOpen i).preimage γ.continuous).mem_nhds hi) ?_
    intro u hu
    change s₁ (γ u) = s₂ (γ u)
    rw [hc₁ ⟨γ u, hu⟩, hc₂ ⟨γ u, hu⟩, hc]
  have hclosed : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨i, hi⟩ := D.cover (γ t)
    obtain ⟨c₁, hc₁⟩ := hs₁ i
    obtain ⟨c₂, hc₂⟩ := hs₂ i
    have hne : c₁ ≠ c₂ := by
      intro hceq
      apply ht
      change s₁ (γ t) = s₂ (γ t)
      rw [hc₁ ⟨γ t, hi⟩, hc₂ ⟨γ t, hi⟩, hceq]
    refine Filter.mem_of_superset (((D.isOpen i).preimage γ.continuous).mem_nhds hi) ?_
    intro u hu heq
    apply hne
    exact (D.branch i ⟨γ u, hu⟩).injective
      ((hc₁ ⟨γ u, hu⟩).symm.trans (heq.trans (hc₂ ⟨γ u, hu⟩)))
  have huniv : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  intro t
  have : t ∈ A := huniv.symm ▸ Set.mem_univ t
  exact this

/-- On a path-connected space, a locally constant section of a `LocalTrivializations` is uniquely
determined by its value at a single basepoint. -/
theorem locallyConstantSection_unique [PathConnectedSpace S] (D : LocalTrivializations F U₀ O)
    {s₁ s₂ : ∀ x, F x} (hs₁ : IsLocallyConstantSection D s₁)
    (hs₂ : IsLocallyConstantSection D s₂) (b : S) (hb : s₁ b = s₂ b) :
    s₁ = s₂ := by
  funext x
  let p : Path b x := PathConnectedSpace.somePath b x
  have h0 : s₁ (p.toContinuousMap 0) = s₂ (p.toContinuousMap 0) := by
    change s₁ (p 0) = s₂ (p 0)
    rw [p.source]
    exact hb
  have h1 := locallyConstantSection_agree_along_curve D hs₁ hs₂ p.toContinuousMap h0 1
  change s₁ (p 1) = s₂ (p 1) at h1
  rwa [p.target] at h1

/-- On a simply connected space, every fiber element extends to a **unique** global locally
constant section of `D : LocalTrivializations F U₀ O`. -/
theorem localTrivializations_existsUnique_section [SimplyConnectedSpace S]
    (D : LocalTrivializations F U₀ O) (b : S) (a : F b) :
    ∃! s : ∀ x, F x, s b = a ∧ IsLocallyConstantSection D s := by
  obtain ⟨s, hsb, hs⟩ := D.exists_section b a
  refine ⟨s, ⟨hsb, hs⟩, ?_⟩
  rintro s' ⟨hs'b, hs'⟩
  exact locallyConstantSection_unique D hs' hs b (hs'b.trans hsb.symm)

/-- Canonical bijection between the fiber `F b` and global locally constant sections over a
simply connected space. -/
def localTrivializationsSectionEquiv [SimplyConnectedSpace S]
    (D : LocalTrivializations F U₀ O) (b : S) :
    { s : ∀ x, F x // IsLocallyConstantSection D s } ≃ F b where
  toFun s := s.val b
  invFun a :=
    ⟨(localTrivializations_existsUnique_section D b a).choose,
      (localTrivializations_existsUnique_section D b a).choose_spec.1.2⟩
  left_inv s := by
    apply Subtype.ext
    exact locallyConstantSection_unique D
      (localTrivializations_existsUnique_section D b (s.val b)).choose_spec.1.2
      s.property b
      (localTrivializations_existsUnique_section D b (s.val b)).choose_spec.1.1
  right_inv a :=
    (localTrivializations_existsUnique_section D b a).choose_spec.1.1

end ParallelSections

/-- Bundled gauge-invariance, parallel-section, and open-cover generation package on a space `X`
with an open cover `O : ι → Set X`, a locally trivialized family `F`, and a target group `G`. -/
structure GaugeParallelSectionGenerationPackage (X ι : Type*) [TopologicalSpace X]
    (F : X → Type*) (U₀ : Type*) (G : Type*) [Group G] where
  /-- The open cover indexing local trivializations and loop generation. -/
  coverSet : ι → Set X
  /-- Local trivialization data over the open cover. -/
  trivializations : LocalTrivializations F U₀ coverSet
  /-- Proof that the ambient space is simply connected. -/
  simplyConnected : SimplyConnectedSpace X
  /-- The permutation-valued descent package attached to the local trivializations. -/
  permutationDescent : SquareSubdivisionDescentPackage X ι (Equiv.Perm U₀)
  /-- The glued permutation transport has trivial monodromy. -/
  permutation_trivial : permutationDescent.glued.TrivialMonodromy
  /-- Every `G`-valued transport on `X` is gauge-equivalent to the trivial transport. -/
  every_transport_gauge_trivial :
    ∀ T : PathDescent.Transport X G, GaugeEquivalent T (trivialTransport X G)
  /-- Every fiber element extends to a unique global locally constant section. -/
  existsUnique_section :
    ∀ (b : X) (a : F b), ∃! s : ∀ x, F x, s b = a ∧ IsLocallyConstantSection trivializations s
  /-- The rebased chart paths of the cover generate `LoopGroup X b` for every basepoint `b`. -/
  cover_generates_pi1 :
    ∀ (b : X) (P : PathSystem b),
      Subgroup.closure
        { g : LoopGroup X b | ∃ (i : ι) (y z : coverSet i) (a : PathClass y z),
          g = basedLoop (P y.val) (P z.val) (a.map (subtypeMap (coverSet i))) } = ⊤

/-- Construct `GaugeParallelSectionGenerationPackage` from any `LocalTrivializations` over a
simply connected space `X`. -/
def GaugeParallelSectionGenerationPackage.ofSimplyConnected {X ι : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {F : X → Type*} {U₀ : Type*} {O : ι → Set X}
    (D : LocalTrivializations F U₀ O) (G : Type*) [Group G] :
    GaugeParallelSectionGenerationPackage X ι F U₀ G where
  coverSet := O
  trivializations := D
  simplyConnected := inferInstance
  permutationDescent := SquareSubdivisionDescentPackage.ofLocalTransports D.transportData
  permutation_trivial := (localTrivializations_glued_trivial D).1
  every_transport_gauge_trivial T :=
    (trivialMonodromy_iff_gaugeEquivalent_trivial T).mp (simplyConnected_trivialMonodromy T)
  existsUnique_section := localTrivializations_existsUnique_section D
  cover_generates_pi1 _ P := closure_cover_basedLoops_eq_top P D.isOpen D.cover

end GaugeParallelSectionGeneration

/-!
## Section 4: `StarCoverVanKampenPackage`

Unifies `VanKampen.{StarCover, TransportGrid, UniversalProperty, Functoriality}` and links them
to `PathDescent`:
- Explicit equivalence `(Loops X P.basepoint →* G) ≃ StarCoverRepresentation P G`;
- Fundamental-group generation by `fromU`, `fromV i`, and `stableLetter i j` proved via
  `PathDescent.eq_top_of_cover`;
- Agreement of star-cover transport gluing with `SquareSubdivisionDescentPackage`;
- Pushforward of a `StarCover` along a homeomorphism `f : X ≃ₜ Y` and naturality of `groupIso`.
-/

section StarCoverVanKampen

open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.VanKampen
open MulAut (conj)

variable {X Y Z ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {G H : Type*} [Group G] [Group H]

/-- Compatible star-cover representation data into a group `G`, consisting of homomorphisms on
the center and each side together with images of the stable letters. -/
@[ext]
structure StarCoverRepresentation (P : StarCover ι κ X) (G : Type*) [Group G] where
  /-- Representation on the center group `π₁(U, center)`. -/
  onCenter : P.CenterGroup →* G
  /-- Representation on each side group `π₁(V i, sideBasepoint i)`. -/
  onSide : ∀ i, P.SideGroup i →* G
  /-- Images of the multi-edge stable letters. -/
  onLetter : ι → κ → G
  /-- Overlap compatibility and preferred-edge normalization. -/
  compatible : P.Compatible onCenter onSide onLetter

namespace StarCoverRepresentation

/-- Restrict a global homomorphism `F : Loops X P.basepoint →* G` to star-cover representation
data. -/
def ofGlobal (P : StarCover ι κ X) (F : Loops X P.basepoint →* G) :
    StarCoverRepresentation P G where
  onCenter := F.comp P.fromU
  onSide i := F.comp (P.fromV i)
  onLetter i j := F (P.stableLetter i j)
  compatible := by
    refine ⟨fun i ↦ ?_, fun i j p ↦ ?_⟩
    · dsimp only
      rw [P.stableLetter_preferred, map_one]
    · simp only [MonoidHom.comp_apply, MulAut.conj_apply]
      rw [P.compat i j p, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- Push forward star-cover representation data along a group homomorphism `φ : G →* H`. -/
def mapGroup {P : StarCover ι κ X} (R : StarCoverRepresentation P G) (φ : G →* H) :
    StarCoverRepresentation P H where
  onCenter := φ.comp R.onCenter
  onSide i := φ.comp (R.onSide i)
  onLetter i j := φ (R.onLetter i j)
  compatible := by
    refine ⟨fun i ↦ ?_, fun i j p ↦ ?_⟩
    · dsimp only
      rw [R.compatible.1 i, map_one]
    · simp only [MonoidHom.comp_apply, MulAut.conj_apply]
      rw [R.compatible.2 i j p, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- The unique global homomorphism `Loops X P.basepoint →* G` induced by compatible star-cover
representation data via Seifert–van Kampen (`StarCover.mapping`). -/
def lift {P : StarCover ι κ X} (R : StarCoverRepresentation P G) :
    Loops X P.basepoint →* G :=
  (P.mapping R.compatible).choose

@[simp]
lemma lift_comp_fromU {P : StarCover ι κ X} (R : StarCoverRepresentation P G) :
    R.lift.comp P.fromU = R.onCenter :=
  (P.mapping R.compatible).choose_spec.1.1

@[simp]
lemma lift_comp_fromV {P : StarCover ι κ X} (R : StarCoverRepresentation P G) (i : ι) :
    R.lift.comp (P.fromV i) = R.onSide i :=
  (P.mapping R.compatible).choose_spec.1.2.1 i

@[simp]
lemma lift_stableLetter {P : StarCover ι κ X} (R : StarCoverRepresentation P G) (i : ι) (j : κ) :
    R.lift (P.stableLetter i j) = R.onLetter i j :=
  (P.mapping R.compatible).choose_spec.1.2.2 i j

lemma ofGlobal_lift {P : StarCover ι κ X} (R : StarCoverRepresentation P G) :
    ofGlobal P R.lift = R := by
  ext
  · exact DFunLike.congr_fun R.lift_comp_fromU _
  · exact DFunLike.congr_fun (R.lift_comp_fromV _) _
  · exact R.lift_stableLetter _ _

lemma lift_ofGlobal (P : StarCover ι κ X) (F : Loops X P.basepoint →* G) :
    (ofGlobal P F).lift = F := by
  apply P.unique_lift
  · exact (ofGlobal P F).lift_comp_fromU
  · exact (ofGlobal P F).lift_comp_fromV
  · exact (ofGlobal P F).lift_stableLetter

/-- Naturality of the van Kampen lift under post-composition with a group homomorphism. -/
theorem mapGroup_lift {P : StarCover ι κ X} (R : StarCoverRepresentation P G) (φ : G →* H) :
    (R.mapGroup φ).lift = φ.comp R.lift := by
  apply P.unique_lift
  · rw [lift_comp_fromU, MonoidHom.comp_assoc, lift_comp_fromU]; rfl
  · intro i
    rw [lift_comp_fromV, MonoidHom.comp_assoc, lift_comp_fromV]; rfl
  · intro i j
    rw [lift_stableLetter, MonoidHom.comp_apply, lift_stableLetter]; rfl

end StarCoverRepresentation

/-- Seifert–van Kampen universal property for a multi-edge star cover, packaged as an explicit
bijection between global fundamental-group homomorphisms and compatible star-cover data. -/
def starCoverHomEquiv (P : StarCover ι κ X) (G : Type*) [Group G] :
    (Loops X P.basepoint →* G) ≃ StarCoverRepresentation P G where
  toFun := StarCoverRepresentation.ofGlobal P
  invFun := StarCoverRepresentation.lift
  left_inv := StarCoverRepresentation.lift_ofGlobal P
  right_inv := StarCoverRepresentation.ofGlobal_lift

/-- The canonical universal representation into `Loops X P.basepoint` itself. -/
def canonicalStarCoverRep (P : StarCover ι κ X) :
    StarCoverRepresentation P (Loops X P.basepoint) :=
  StarCoverRepresentation.ofGlobal P (MonoidHom.id _)

lemma canonicalStarCoverRep_lift (P : StarCover ι κ X) :
    (canonicalStarCoverRep P).lift = MonoidHom.id _ :=
  StarCoverRepresentation.lift_ofGlobal P (MonoidHom.id _)

/-- Helper: given compatible `PathDescent` transports on the center and sides of a star cover,
glue them via `SquareSubdivisionDescentPackage` and verify agreement with `StarCover.grid`. -/
def starCoverDescentPackage (P : StarCover ι κ X)
    (S : PathDescent.Transport P.U G) (T : ∀ i, PathDescent.Transport (P.V i) G)
    (h : P.AgreesOnOverlaps (pdToVkTransport S) (fun i ↦ pdToVkTransport (T i))) :
    SquareSubdivisionDescentPackage X (Option ι) G :=
  SquareSubdivisionDescentPackage.ofTransportCover (P.grid _ _ h)

/-- The glued `PathDescent.Transport` on a star cover restricts to `S` on `U` and `T i` on `V i`,
and is unique with this property. -/
theorem starCoverDescentPackage_spec (P : StarCover ι κ X)
    (S : PathDescent.Transport P.U G) (T : ∀ i, PathDescent.Transport (P.V i) G)
    (h : P.AgreesOnOverlaps (pdToVkTransport S) (fun i ↦ pdToVkTransport (T i))) :
    (starCoverDescentPackage P S T h).glued.pull (PathDescent.subtypeMap P.U) = S ∧
      (∀ i, (starCoverDescentPackage P S T h).glued.pull (PathDescent.subtypeMap (P.V i)) = T i) ∧
      (∀ R : PathDescent.Transport X G,
        R.pull (PathDescent.subtypeMap P.U) = S →
        (∀ i, R.pull (PathDescent.subtypeMap (P.V i)) = T i) →
        R = (starCoverDescentPackage P S T h).glued) := by
  let pkg := starCoverDescentPackage P S T h
  have hU : pkg.glued.pull (PathDescent.subtypeMap P.U) = S := by
    have hnone := pkg.restrict_eq none
    change pkg.glued.pull (PathDescent.subtypeMap P.U) =
      vkToPdTransport (pdToVkTransport S) at hnone
    rwa [vkToPdTransport_pdToVkTransport] at hnone
  have hV : ∀ i, pkg.glued.pull (PathDescent.subtypeMap (P.V i)) = T i := by
    intro i
    have hsome := pkg.restrict_eq (some i)
    change pkg.glued.pull (PathDescent.subtypeMap (P.V i)) =
      vkToPdTransport (pdToVkTransport (T i)) at hsome
    rwa [vkToPdTransport_pdToVkTransport] at hsome
  refine ⟨hU, hV, ?_⟩
  intro R hRU hRV
  apply pkg.unique
  rintro (_ | i)
  · change R.pull (PathDescent.subtypeMap P.U) = vkToPdTransport (pdToVkTransport S)
    rw [vkToPdTransport_pdToVkTransport]
    exact hRU
  · change R.pull (PathDescent.subtypeMap (P.V i)) = vkToPdTransport (pdToVkTransport (T i))
    rw [vkToPdTransport_pdToVkTransport]
    exact hRV i

/-- Two `PathDescent.Transport`s on the ambient space of a star cover are equal if their
pullbacks to `U` and every `V i` coincide. -/
theorem starCover_pdTransport_ext (P : StarCover ι κ X)
    (S T : PathDescent.Transport X G)
    (hU : S.pull (PathDescent.subtypeMap P.U) = T.pull (PathDescent.subtypeMap P.U))
    (hV : ∀ i, S.pull (PathDescent.subtypeMap (P.V i)) =
      T.pull (PathDescent.subtypeMap (P.V i))) :
    S = T := by
  apply (transportEquiv X G).injective
  apply P.transports_agree
  · change (pdToVkTransport S).pull (into P.U) = (pdToVkTransport T).pull (into P.U)
    rw [← pdToVkTransport_pull, ← pdToVkTransport_pull]
    exact congrArg pdToVkTransport hU
  · intro i
    change (pdToVkTransport S).pull (into (P.V i)) = (pdToVkTransport T).pull (into (P.V i))
    rw [← pdToVkTransport_pull, ← pdToVkTransport_pull]
    exact congrArg pdToVkTransport (hV i)

set_option backward.isDefEq.respectTransparency false in
/-- Every subgroup of `Loops X P.basepoint` containing the images of `fromU`, every `fromV i`,
and every `stableLetter i j` is the whole fundamental group `⊤` (bridging `VanKampen.StarCover`
and `PathDescent.eq_top_of_cover`). -/
theorem starCover_subgroup_eq_top (P : StarCover ι κ X)
    (K : Subgroup (Loops X P.basepoint))
    (hU : P.fromU.range ≤ K)
    (hV : ∀ i, (P.fromV i).range ≤ K)
    (hL : ∀ i j, P.stableLetter i j ∈ K) :
    K = ⊤ := by
  classical
  have : PathConnectedSpace P.U := P.connU
  have : ∀ i, PathConnectedSpace (P.V i) := P.connV
  have : ∀ i j, PathConnectedSpace (P.E i j) := P.connE
  let qU (w : P.U) : Arrow P.basepoint w.val :=
    (VanKampen.Transport.normalizedPathClass P.center w).map (into P.U)
  let qV (i : ι) (w : P.V i) : Arrow P.basepoint w.val :=
    (P.connectingPath i P.preferred).trans
      ((VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) w).map (into (P.V i)))
  let Q : PathDescent.PathSystem P.basepoint := fun x ↦
    if hx : x ∈ P.U then qU ⟨x, hx⟩
    else
      let hi := (P.cover x).resolve_left hx
      qV hi.choose ⟨x, hi.choose_spec⟩
  have hQ_U (w : P.U) : Q w.val = qU w := dite_eq_left w.property
  have hQ_V_diff (i : ι) (w : P.V i) :
      PathDescent.basedLoop (Q w.val) (qV i w) (Path.Homotopic.Quotient.refl w.val) ∈ K := by
    by_cases hw : w.val ∈ P.U
    · have hQw : Q w.val = qU ⟨w.val, hw⟩ := hQ_U ⟨w.val, hw⟩
      rw [hQw]
      obtain ⟨j, hj⟩ := P.common hw w.property
      let e : P.E i j := ⟨w.val, hj⟩
      let pe : Arrow (P.overlapBasepoint i j) e :=
        VanKampen.Transport.normalizedPathClass (P.overlapBasepoint i j) e
      let loopU : P.CenterGroup :=
        toLoop ((VanKampen.Transport.normalizedPathClass P.center ⟨w.val, hw⟩).trans
          ((pe.map (P.leftInclusion i j)).symm.trans (P.leftPath i j).symm))
      let loopV : P.SideGroup i :=
        toLoop ((P.rightPath i j).trans
          ((pe.map (P.rightInclusion i j)).trans
            (VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) w).symm))
      have heq : PathDescent.basedLoop (qU ⟨w.val, hw⟩) (qV i w)
          (Path.Homotopic.Quotient.refl w.val) =
          P.fromU loopU * P.stableLetter i j * P.fromV i loopV := by
        apply toPathClass_injective P.basepoint
        let u₀ := (VanKampen.Transport.normalizedPathClass P.center ⟨w.val, hw⟩).map (into P.U)
        let v₀ := (VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) w).map
          (into (P.V i))
        let l₀ := (P.leftPath i j).map (into P.U)
        let r₀ := (P.rightPath i j).map (into (P.V i))
        let p₀ := (pe.map (P.leftInclusion i j)).map (into P.U)
        let c₀ := P.connectingPath i P.preferred
        have hU_map : (toPathClass loopU).map (into P.U) = u₀.trans (p₀.symm.trans l₀.symm) := by
          simp only [loopU, toPathClass_toLoop, VanKampen.map_trans, VanKampen.map_rev]
          rfl
        have hV_map : (toPathClass loopV).map (into (P.V i)) =
            r₀.trans (p₀.trans v₀.symm) := by
          simp only [loopV, toPathClass_toLoop, VanKampen.map_trans, VanKampen.map_rev,
            P.bridge_map pe]
          rfl
        rw [toPathClass_mul, toPathClass_mul, StarCover.fromU, StarCover.fromV,
          StarCover.stableLetter, StarCover.connectingPath, toPathClass_toLoop]
        erw [toPathClass_mapBasedLoops, toPathClass_mapBasedLoops]
        rw [hU_map, hV_map]
        change (u₀.trans (Path.Homotopic.Quotient.refl w.val)).trans (c₀.trans v₀).symm = _
        simp only [c₀, l₀, r₀, VanKampen.rev_refl, Path.Homotopic.Quotient.refl_trans,
          VanKampen.rev_trans, Path.Homotopic.Quotient.trans_assoc, VanKampen.left_cancelled]
        erw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans,
          VanKampen.left_cancelled, VanKampen.left_cancelled]
      rw [heq]
      exact K.mul_mem (K.mul_mem (hU ⟨loopU, rfl⟩) (hL i j)) (hV i ⟨loopV, rfl⟩)
    · have hqV_eq : ∀ (i' : ι) (h' : w.val ∈ P.V i'), i' = i → qV i' ⟨w.val, h'⟩ = qV i w := by
        rintro i' h' rfl
        rfl
      have hchosen : Q w.val = qV i w := by
        dsimp only [Q]
        rw [dite_eq_right hw]
        exact hqV_eq _ _ (P.side_unique ((P.cover w.val).resolve_left hw).choose_spec w.property)
      rw [hchosen, PathDescent.basedLoop_refl]
      exact K.one_mem
  have hopen : ∀ c : Option ι, IsOpen (P.piece c) := fun c ↦ by
    cases c
    · exact P.openU
    · exact P.openV _
  have hcov : ∀ x : X, ∃ c : Option ι, x ∈ P.piece c := fun x ↦
    (P.cover x).elim (fun h ↦ ⟨none, h⟩) (fun ⟨i, hi⟩ ↦ ⟨some i, hi⟩)
  refine PathDescent.eq_top_of_cover Q K hopen hcov ?_
  rintro (_ | i) y z a
  · dsimp only [StarCover.piece] at y z a ⊢
    rw [hQ_U y, hQ_U z]
    let gU : P.CenterGroup :=
      toLoop ((VanKampen.Transport.normalizedPathClass P.center y).trans
        (a.trans (VanKampen.Transport.normalizedPathClass P.center z).symm))
    have heq : PathDescent.basedLoop (qU y) (qU z) (a.map (PathDescent.subtypeMap P.U)) =
        P.fromU gU := by
      apply toPathClass_injective P.basepoint
      have hgU_map : (toPathClass gU).map (into P.U) =
          (qU y).trans ((a.map (into P.U)).trans (qU z).symm) := by
        simp only [gU, toPathClass_toLoop, VanKampen.map_trans, VanKampen.map_rev]
        rfl
      rw [StarCover.fromU]
      erw [toPathClass_mapBasedLoops]
      rw [hgU_map]
      change ((qU y).trans (a.map (into P.U))).trans (qU z).symm = _
      simp only [VanKampen.rev_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_assoc]
      erw [Path.Homotopic.Quotient.trans_refl]
    rw [heq]
    exact hU ⟨gU, rfl⟩
  · dsimp only [StarCover.piece] at y z a ⊢
    rw [PathDescent.gaugeTransform_basedLoop (Q y.val) (qV i y) (Q z.val) (qV i z)]
    have hmid : PathDescent.basedLoop (qV i y) (qV i z)
        (a.map (PathDescent.subtypeMap (P.V i))) ∈ K := by
      let gV : P.SideGroup i :=
        toLoop ((VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) y).trans
          (a.trans (VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) z).symm))
      have heq : PathDescent.basedLoop (qV i y) (qV i z)
          (a.map (PathDescent.subtypeMap (P.V i))) = P.fromV i gV := by
        apply toPathClass_injective P.basepoint
        let vy := (VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) y).map
          (into (P.V i))
        let vz := (VanKampen.Transport.normalizedPathClass (P.sideBasepoint i) z).map
          (into (P.V i))
        let c₀ := P.connectingPath i P.preferred
        have hgV_map : (toPathClass gV).map (into (P.V i)) =
            vy.trans ((a.map (into (P.V i))).trans vz.symm) := by
          simp only [gV, toPathClass_toLoop, VanKampen.map_trans, VanKampen.map_rev]
          rfl
        rw [StarCover.fromV]
        erw [toPathClass_mapBasedLoops]
        rw [hgV_map]
        change ((c₀.trans vy).trans (a.map (into (P.V i)))).trans (c₀.trans vz).symm = _
        simp only [c₀, VanKampen.rev_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [heq]
      exact hV i ⟨gV, rfl⟩
    have hright : PathDescent.basedLoop (qV i z) (Q z.val)
        (Path.Homotopic.Quotient.refl z.val) ∈ K := by
      have hsym : PathDescent.basedLoop (qV i z) (Q z.val)
          (Path.Homotopic.Quotient.refl z.val) =
          (PathDescent.basedLoop (Q z.val) (qV i z)
            (Path.Homotopic.Quotient.refl z.val))⁻¹ := by
        rw [← PathDescent.basedLoop_symm]
        simp
      rw [hsym]
      exact K.inv_mem (hQ_V_diff i z)
    exact K.mul_mem (K.mul_mem (hQ_V_diff i y) hmid) hright

/-- The subgroup generated by `fromU`, all `fromV i`, and all `stableLetter i j` is `⊤`. -/
theorem starCover_generators_eq_top (P : StarCover ι κ X) :
    P.fromU.range ⊔ (⨆ i, (P.fromV i).range) ⊔
      Subgroup.closure { g | ∃ i j, g = P.stableLetter i j } = ⊤ :=
  starCover_subgroup_eq_top P _
    (le_trans le_sup_left le_sup_left)
    (fun i ↦ le_trans (le_iSup (fun j ↦ (P.fromV j).range) i) (le_trans le_sup_right le_sup_left))
    (fun i j ↦ Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, j, rfl⟩))

/-! ### Functoriality of `VanKampen.groupIso` and Star Covers Along Homeomorphisms -/

/-- `groupIso` sends the identity homeomorphism to the identity isomorphism. -/
theorem groupIso_refl (x : X) :
    groupIso (Homeomorph.refl X) x = MulEquiv.refl (Loops X x) := by
  apply MulEquiv.ext
  intro g
  apply toPathClass_injective x
  change toPathClass (VanKampen.mapLoops (continuousMapOfHomeomorph (Homeomorph.refl X)) x g) =
    toPathClass g
  rw [toPathClass_mapLoops]
  exact PathDescent.pathClass_map_id (toPathClass g)

/-- `groupIso` respects composition of homeomorphisms. -/
theorem groupIso_trans (f : X ≃ₜ Y) (g : Y ≃ₜ Z) (x : X) :
    groupIso (f.trans g) x = (groupIso f x).trans (groupIso g (f x)) := by
  apply MulEquiv.ext
  intro p
  apply toPathClass_injective (g (f x))
  change toPathClass (VanKampen.mapLoops (continuousMapOfHomeomorph (f.trans g)) x p) =
    toPathClass (VanKampen.mapLoops (continuousMapOfHomeomorph g) (f x)
      (VanKampen.mapLoops (continuousMapOfHomeomorph f) x p))
  rw [toPathClass_mapLoops, toPathClass_mapLoops, toPathClass_mapLoops,
    ← Path.Homotopic.Quotient.map_comp]
  rfl

/-- Applying `groupIso f` followed by `groupIso f.symm` acts as the identity (up to the basepoint
identity `f (f.symm y) = y`). -/
theorem groupIso_symm_comp_apply (f : X ≃ₜ Y) (y : Y) (p : Loops Y y) :
    toPathClass (groupIso f (f.symm y) (groupIso f.symm y p)) =
      (toPathClass p).cast (f.apply_symm_apply y) (f.apply_symm_apply y) := by
  have htr := DFunLike.congr_fun (groupIso_trans f.symm f y) p
  change groupIso (f.symm.trans f) y p = groupIso f (f.symm y) (groupIso f.symm y p) at htr
  rw [← htr]
  change toPathClass (VanKampen.mapLoops (continuousMapOfHomeomorph (f.symm.trans f)) y p) = _
  rw [toPathClass_mapLoops]
  exact (PathDescent.pathClass_map_eq (f := continuousMapOfHomeomorph (f.symm.trans f))
    (g := ContinuousMap.id Y) (fun z ↦ f.apply_symm_apply z) (toPathClass p)).trans (by simp)

/-- Continuous map between images of a subspace under a homeomorphism. -/
def homeoSubtypeMap (f : X ≃ₜ Y) (S : Set X) : C(S, f '' S) :=
  ⟨fun x ↦ ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩, by fun_prop⟩

/-- Homeomorphism between a subspace `S` and its image `f '' S` under `f : X ≃ₜ Y`. -/
def homeoImage (f : X ≃ₜ Y) (S : Set X) : S ≃ₜ (f '' S) where
  toFun x := ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨f.symm y.val, by
    rcases y.property with ⟨x, hx, hfx⟩
    simpa [← hfx] using hx⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Push forward a `StarCover` along a homeomorphism `f : X ≃ₜ Y`. -/
def transportStarCover (P : StarCover ι κ X) (f : X ≃ₜ Y) : StarCover ι κ Y where
  U := f '' P.U
  V i := f '' P.V i
  E i j := f '' P.E i j
  center := homeoImage f P.U P.center
  sideBasepoint i := homeoImage f (P.V i) (P.sideBasepoint i)
  overlapBasepoint i j := homeoImage f (P.E i j) (P.overlapBasepoint i j)
  overlap_subset_left i j := Set.image_mono (P.overlap_subset_left i j)
  overlap_subset_right i j := Set.image_mono (P.overlap_subset_right i j)
  common := by
    rintro y i ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    have hxeq : x₁ = x₂ := f.injective hfx.symm
    subst hxeq
    obtain ⟨j, hj⟩ := P.common hx₁ hx₂
    exact ⟨j, x₁, hj, rfl⟩
  cover y := by
    rcases P.cover (f.symm y) with hU | ⟨i, hV⟩
    · exact Or.inl ⟨f.symm y, hU, f.apply_symm_apply y⟩
    · exact Or.inr ⟨i, f.symm y, hV, f.apply_symm_apply y⟩
  disjoint_sides i j hij := Set.disjoint_image_of_injective f.injective (P.disjoint_sides hij)
  disjoint_overlaps i j k hjk :=
    Set.disjoint_image_of_injective f.injective (P.disjoint_overlaps i hjk)
  openU := f.isOpenMap P.U P.openU
  openV i := f.isOpenMap (P.V i) (P.openV i)
  openE i j := f.isOpenMap (P.E i j) (P.openE i j)
  connU := isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_iff_pathConnectedSpace.mpr P.connU).image f.continuous)
  connV i := isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_iff_pathConnectedSpace.mpr (P.connV i)).image f.continuous)
  connE i j := isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_iff_pathConnectedSpace.mpr (P.connE i j)).image f.continuous)
  preferred := P.preferred
  leftPath i j := (P.leftPath i j).map (homeoSubtypeMap f P.U)
  rightPath i j := (P.rightPath i j).map (homeoSubtypeMap f (P.V i))

set_option backward.isDefEq.respectTransparency false in
lemma transportStarCover_connectingPath (P : StarCover ι κ X) (f : X ≃ₜ Y) (i : ι) (j : κ) :
    (transportStarCover P f).connectingPath i j =
      (P.connectingPath i j).map (continuousMapOfHomeomorph f) := by
  unfold StarCover.connectingPath
  rw [VanKampen.map_trans, VanKampen.map_rev]
  change ((P.leftPath i j).map (homeoSubtypeMap f P.U)).map (into (f '' P.U)) ▷
      (((P.rightPath i j).map (homeoSubtypeMap f (P.V i))).map (into (f '' P.V i))).symm = _
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp,
    ← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `groupIso f` sends the center inclusion of `P` to the center inclusion of
`transportStarCover P f`. -/
theorem groupIso_fromU (P : StarCover ι κ X) (f : X ≃ₜ Y) (p : P.CenterGroup) :
    groupIso f P.basepoint (P.fromU p) =
      (transportStarCover P f).fromU (groupIso (homeoImage f P.U) P.center p) := by
  have h1 : (VanKampen.mapLoops (continuousMapOfHomeomorph f) P.basepoint).comp P.fromU =
      VanKampen.mapBasedLoops ((continuousMapOfHomeomorph f).comp (into P.U))
        (Path.Homotopic.Quotient.refl (f P.basepoint)) := by
    rw [StarCover.fromU, VanKampen.mapLoops_comp_based, VanKampen.map_refl]
    rfl
  have h2 : (transportStarCover P f).fromU.comp
      (VanKampen.mapLoops (continuousMapOfHomeomorph (homeoImage f P.U)) P.center) =
      VanKampen.mapBasedLoops ((into (f '' P.U)).comp
        (continuousMapOfHomeomorph (homeoImage f P.U)))
        (Path.Homotopic.Quotient.refl (f P.basepoint)) := by
    unfold StarCover.fromU
    exact VanKampen.based_comp_mapLoops
      (continuousMapOfHomeomorph (homeoImage f P.U)) (into (f '' P.U))
      (Path.Homotopic.Quotient.refl (f P.basepoint))
  have h3 : (VanKampen.mapLoops (continuousMapOfHomeomorph f) P.basepoint).comp P.fromU =
      (transportStarCover P f).fromU.comp
        (VanKampen.mapLoops (continuousMapOfHomeomorph (homeoImage f P.U)) P.center) := by
    rw [h1, h2]
    rfl
  exact DFunLike.congr_fun h3 p

set_option backward.isDefEq.respectTransparency false in
/-- `groupIso f` sends each side inclusion of `P` to the corresponding side inclusion of
`transportStarCover P f`. -/
theorem groupIso_fromV (P : StarCover ι κ X) (f : X ≃ₜ Y) (i : ι) (p : P.SideGroup i) :
    groupIso f P.basepoint (P.fromV i p) =
      (transportStarCover P f).fromV i
        (groupIso (homeoImage f (P.V i)) (P.sideBasepoint i) p) := by
  have h1 : (VanKampen.mapLoops (continuousMapOfHomeomorph f) P.basepoint).comp (P.fromV i) =
      VanKampen.mapBasedLoops ((continuousMapOfHomeomorph f).comp (into (P.V i)))
        ((P.connectingPath i P.preferred).map (continuousMapOfHomeomorph f)) :=
    VanKampen.mapLoops_comp_based _ _ _
  have h2 : ((transportStarCover P f).fromV i).comp
      (VanKampen.mapLoops (continuousMapOfHomeomorph (homeoImage f (P.V i)))
        (P.sideBasepoint i)) =
      VanKampen.mapBasedLoops ((into (f '' P.V i)).comp
        (continuousMapOfHomeomorph (homeoImage f (P.V i))))
        ((transportStarCover P f).connectingPath i (transportStarCover P f).preferred) := by
    unfold StarCover.fromV
    exact VanKampen.based_comp_mapLoops
      (continuousMapOfHomeomorph (homeoImage f (P.V i))) (into (f '' P.V i))
      ((transportStarCover P f).connectingPath i (transportStarCover P f).preferred)
  have h3 : (VanKampen.mapLoops (continuousMapOfHomeomorph f) P.basepoint).comp (P.fromV i) =
      ((transportStarCover P f).fromV i).comp
        (VanKampen.mapLoops (continuousMapOfHomeomorph (homeoImage f (P.V i)))
          (P.sideBasepoint i)) := by
    rw [h1, h2]
    exact VanKampen.mapBasedLoops_congr _ _ rfl _ _
      ((transportStarCover_connectingPath P f i P.preferred).trans
        (Path.Homotopic.Quotient.cast_rfl_rfl _).symm)
  exact DFunLike.congr_fun h3 p

/-- `groupIso f` sends every stable letter of `P` to the corresponding stable letter of
`transportStarCover P f`. -/
theorem groupIso_stableLetter (P : StarCover ι κ X) (f : X ≃ₜ Y) (i : ι) (j : κ) :
    groupIso f P.basepoint (P.stableLetter i j) =
      (transportStarCover P f).stableLetter i j := by
  apply toPathClass_injective (f P.basepoint)
  change toPathClass (VanKampen.mapLoops (continuousMapOfHomeomorph f) P.basepoint
      (P.stableLetter i j)) =
    toPathClass ((transportStarCover P f).stableLetter i j)
  simp only [toPathClass_mapLoops, StarCover.stableLetter, toPathClass_toLoop,
    transportStarCover_connectingPath, VanKampen.map_trans, VanKampen.map_rev]
  rfl

/-- Functorial equivalence between star-cover representations of `P` and `transportStarCover P f`
induced by a homeomorphism `f : X ≃ₜ Y`. -/
def starCoverRepHomeoEquiv (P : StarCover ι κ X) (f : X ≃ₜ Y) (G : Type*) [Group G] :
    StarCoverRepresentation (transportStarCover P f) G ≃ StarCoverRepresentation P G :=
  (starCoverHomEquiv (transportStarCover P f) G).symm.trans
    (({ toFun := fun F ↦ F.comp (groupIso f P.basepoint).toMonoidHom
        invFun := fun F ↦ F.comp (groupIso f P.basepoint).symm.toMonoidHom
        left_inv := fun F ↦ by ext g; simp
        right_inv := fun F ↦ by ext g; simp } :
        (Loops Y (f P.basepoint) →* G) ≃ (Loops X P.basepoint →* G)).trans
      (starCoverHomEquiv P G))

/-- Bundled Seifert–van Kampen package for a multi-edge star cover `P`, packaging path
connectedness, canonical maps, overlap compatibility, subgroup generation, and the universal
property equivalence. -/
structure StarCoverVanKampenPackage (ι κ X : Type*) [TopologicalSpace X] where
  /-- The underlying multi-edge star cover. -/
  cover : StarCover ι κ X
  /-- Path connectedness of the total space deduced from the star cover. -/
  pathConnected : PathConnectedSpace X
  /-- Canonical center-to-global homomorphism. -/
  fromCenter : cover.CenterGroup →* Loops X cover.basepoint
  /-- Canonical side-to-global homomorphisms. -/
  fromSide : ∀ i, cover.SideGroup i →* Loops X cover.basepoint
  /-- Canonical stable-letter loops for each side and edge. -/
  stableLetters : ι → κ → Loops X cover.basepoint
  /-- Preferred stable letters are trivial. -/
  preferred_one : ∀ i, stableLetters i cover.preferred = 1
  /-- Canonical overlap compatibility relation. -/
  canonical_compat : cover.Compatible fromCenter fromSide stableLetters
  /-- Center loops, side loops, and stable letters generate the entire fundamental group. -/
  generators_eq_top :
    fromCenter.range ⊔ (⨆ i, (fromSide i).range) ⊔
      Subgroup.closure { g | ∃ i j, g = stableLetters i j } = ⊤

/-- Construct the canonical `StarCoverVanKampenPackage` for any `StarCover`. -/
def StarCoverVanKampenPackage.ofStarCover (P : StarCover ι κ X) :
    StarCoverVanKampenPackage ι κ X where
  cover := P
  pathConnected := P.connected
  fromCenter := P.fromU
  fromSide := P.fromV
  stableLetters := P.stableLetter
  preferred_one := P.stableLetter_preferred
  canonical_compat := (canonicalStarCoverRep P).compatible
  generators_eq_top := starCover_generators_eq_top P

/-- Universe-polymorphic universal property method on `StarCoverVanKampenPackage`. -/
def StarCoverVanKampenPackage.homEquiv (pkg : StarCoverVanKampenPackage ι κ X)
    (G : Type*) [Group G] :
    (Loops X pkg.cover.basepoint →* G) ≃ StarCoverRepresentation pkg.cover G :=
  starCoverHomEquiv pkg.cover G

/-- Transport a `StarCoverVanKampenPackage` along a homeomorphism `f : X ≃ₜ Y`. -/
def StarCoverVanKampenPackage.mapHomeo (pkg : StarCoverVanKampenPackage ι κ X) (f : X ≃ₜ Y) :
    StarCoverVanKampenPackage ι κ Y :=
  ofStarCover (transportStarCover pkg.cover f)

end StarCoverVanKampen

/-!
## Section 5: `CyclicWindingFundamentalGroupBridge`

Unifies `VanKampen.Winding` with `PathDescent` transport evaluation:
- Canonical `PathDescent.Transport` realizations for cyclic quotient coverings, `S¹`, `ℂ \ {0}`,
  and the 2-torus `S¹ × S¹`;
- Compatibility of `circleIso` and `punctIso` along `S¹ ↪ ℂ \ {0}`, proving that this inclusion
  induces a fundamental-group isomorphism and gauge-equivalent winding transports;
- Product transports on `X × Y` intertwined with `VanKampen.pairIso` and `prodLoop`;
- Universal property of `π₁(S¹)` classifying homomorphisms by the image of `circleGen`.
-/

section CyclicWindingBridge

open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.PathDescent

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {G H : Type*} [Group G] [Group H]

/-- Build a `PathDescent.Transport` on a path-connected space whose monodromy representation at
the basepoint `x` is any prescribed homomorphism `u : LoopGroup X x →* G`. -/
def transportOfLoopHom [PathConnectedSpace X] (x : X) (u : LoopGroup X x →* G) :
    PathDescent.Transport X G :=
  (basedTransport (normalizedPathSystem x)).mapGroup u

@[simp]
theorem transportOfLoopHom_rep [PathConnectedSpace X] (x : X) (u : LoopGroup X x →* G) :
    (transportOfLoopHom x u).rep x = u := by
  unfold transportOfLoopHom
  rw [PathDescent.Transport.rep_mapGroup, PathDescent.Transport.rep_refl_eq_id, MonoidHom.comp_id]

theorem transportOfLoopHom_eval_loop [PathConnectedSpace X] (x : X) (u : LoopGroup X x →* G)
    (p : Path x x) :
    (transportOfLoopHom x u).evalPath p = u (toLoop (Path.Homotopic.Quotient.mk p)) := by
  have h := DFunLike.congr_fun (transportOfLoopHom_rep x u) (toLoop (Path.Homotopic.Quotient.mk p))
  exact h

/-- Canonical winding transport for an exponential-type cyclic covering map
`p : E → X` with deck group `ℤ · a` (`a ≠ 0`). -/
def cyclicCoverWindingTransport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (ha : a ≠ 0) {p : E → X} [PathConnectedSpace X]
    (hp : IsAddQuotientCoveringMap p (AddSubgroup.zmultiples a))
    {x : X} (e : p ⁻¹' {x}) : PathDescent.Transport X MultiplicativeInt :=
  transportOfLoopHom x (winding ha hp e).toMonoidHom

theorem cyclicCoverWindingTransport_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (ha : a ≠ 0) {p : E → X} [PathConnectedSpace X]
    (hp : IsAddQuotientCoveringMap p (AddSubgroup.zmultiples a))
    {x : X} (e : p ⁻¹' {x}) :
    (cyclicCoverWindingTransport ha hp e).rep x = (winding ha hp e).toMonoidHom :=
  transportOfLoopHom_rep x _

theorem cyclicCoverWindingTransport_eval_once {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (ha : a ≠ 0) {p : E → X} [PathConnectedSpace X]
    (hp : IsAddQuotientCoveringMap p (AddSubgroup.zmultiples a))
    (e : p a = p 0) {x : X} (q0 : p 0 = x) :
    (cyclicCoverWindingTransport ha hp ⟨0, q0⟩).evalPath (oncePath e q0 hp.continuous) =
      intGenerator := by
  rw [cyclicCoverWindingTransport, transportOfLoopHom_eval_loop]
  exact winding_once e q0

/-- `PuncturedPlane` is path-connected via the surjective continuous map `expPunctured : ℂ → ℂˣ`. -/
lemma pathConnectedSpace_puncturedPlane : PathConnectedSpace PuncturedPlane := by
  have hsurj : Function.Surjective expPunctured := by
    rintro ⟨z, hz⟩
    exact ⟨Complex.log z, Subtype.ext (Complex.exp_log hz)⟩
  have hpc : IsPathConnected (Set.range expPunctured) := by
    rw [← Set.image_univ]
    exact isPathConnected_univ.image punctCover.continuous
  rw [hsurj.range_eq] at hpc
  exact pathConnectedSpace_iff_univ.mpr hpc

/-- Canonical `PathDescent.Transport` on `Circle` realizing the winding isomorphism
`circleIso : π₁(S¹, 1) ≃* Multiplicative ℤ`. -/
def circleWindingTransport : PathDescent.Transport Circle MultiplicativeInt :=
  cyclicCoverWindingTransport positivePeriod.ne' Circle.isAddQuotientCoveringMap_exp
    ⟨0, Circle.exp_zero⟩

/-- Canonical `PathDescent.Transport` on `PuncturedPlane` realizing `punctIso`. -/
def punctWindingTransport : PathDescent.Transport PuncturedPlane MultiplicativeInt :=
  @cyclicCoverWindingTransport PuncturedPlane _ ℂ _ _ periodC nonzeroPeriodC expPunctured
    pathConnectedSpace_puncturedPlane punctCover unitPoint ⟨0, punctStart⟩

@[simp]
theorem circleWindingTransport_rep :
    circleWindingTransport.rep 1 = circleIso.toMonoidHom :=
  cyclicCoverWindingTransport_rep positivePeriod.ne' Circle.isAddQuotientCoveringMap_exp
    ⟨0, Circle.exp_zero⟩

theorem circleWindingTransport_eval_gen :
    circleWindingTransport.evalPath circleGen = intGenerator :=
  cyclicCoverWindingTransport_eval_once positivePeriod.ne' Circle.isAddQuotientCoveringMap_exp
    (Circle.exp_two_pi.trans Circle.exp_zero.symm) Circle.exp_zero

theorem circleWindingTransport_rep_bijective :
    Function.Bijective (circleWindingTransport.rep 1) := by
  rw [circleWindingTransport_rep]
  exact circleIso.bijective

@[simp]
theorem punctWindingTransport_rep :
    punctWindingTransport.rep unitPoint = punctIso.toMonoidHom :=
  @cyclicCoverWindingTransport_rep PuncturedPlane _ ℂ _ _ periodC nonzeroPeriodC expPunctured
    pathConnectedSpace_puncturedPlane punctCover unitPoint ⟨0, punctStart⟩

theorem punctWindingTransport_eval_gen :
    punctWindingTransport.evalPath punctGen = intGenerator :=
  @cyclicCoverWindingTransport_eval_once PuncturedPlane _ ℂ _ _ periodC nonzeroPeriodC expPunctured
    pathConnectedSpace_puncturedPlane punctCover punctEnd unitPoint punctStart

theorem punctWindingTransport_rep_bijective :
    Function.Bijective (punctWindingTransport.rep unitPoint) := by
  rw [punctWindingTransport_rep]
  exact punctIso.bijective

/-- Universal property of `π₁(S¹, 1)`: any homomorphism `φ : Loops Circle 1 →* G` is determined
by the image of the positive generator `circleGen`. -/
theorem circle_hom_apply_eq_zpow (φ : Loops Circle 1 →* G) (γ : Loops Circle 1) :
    φ γ = (φ (toLoop (Path.Homotopic.Quotient.mk circleGen))) ^ (circleIso γ).toAdd := by
  have hgen : γ = (toLoop (Path.Homotopic.Quotient.mk circleGen)) ^ (circleIso γ).toAdd := by
    apply circleIso.injective
    rw [map_zpow, circle_positive]
    exact anyPower (circleIso γ)
  conv_lhs => rw [hgen]
  rw [map_zpow]

/-- Two homomorphisms out of `Loops Circle 1` agree if and only if they agree on `circleGen`. -/
theorem circle_hom_ext {φ ψ : Loops Circle 1 →* G}
    (h : φ (toLoop (Path.Homotopic.Quotient.mk circleGen)) =
      ψ (toLoop (Path.Homotopic.Quotient.mk circleGen))) :
    φ = ψ := by
  ext γ
  rw [circle_hom_apply_eq_zpow φ γ, circle_hom_apply_eq_zpow ψ γ, h]

/-- Construct the unique homomorphism `Loops Circle 1 →* G` sending `circleGen` to `g : G`. -/
def circleHomOfElement (g : G) : Loops Circle 1 →* G where
  toFun γ := g ^ (circleIso γ).toAdd
  map_one' := by simp
  map_mul' α β := by
    rw [map_mul, toAdd_mul, zpow_add]

@[simp]
theorem circleHomOfElement_gen (g : G) :
    circleHomOfElement g (toLoop (Path.Homotopic.Quotient.mk circleGen)) = g := by
  change g ^ (circleIso (toLoop (Path.Homotopic.Quotient.mk circleGen))).toAdd = g
  rw [circle_positive]
  simp [intGenerator]

/-- Bijection between homomorphisms `π₁(S¹, 1) →* G` and elements of `G` via evaluation on
`circleGen`. -/
def circleHomEquiv (G : Type*) [Group G] : (Loops Circle 1 →* G) ≃ G where
  toFun φ := φ (toLoop (Path.Homotopic.Quotient.mk circleGen))
  invFun := circleHomOfElement
  left_inv _ := circle_hom_ext (circleHomOfElement_gen _)
  right_inv := circleHomOfElement_gen

/-- Continuous inclusion of the unit circle `S¹` into the punctured complex plane `ℂ \ {0}`. -/
def circleToPunct : C(Circle, PuncturedPlane) where
  toFun z := ⟨z.val, Circle.coe_ne_zero z⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

lemma circleToPunct_one : circleToPunct 1 = unitPoint := rfl

/-- The inclusion `S¹ ↪ ℂ \ {0}` maps the positive circle generator path to `punctGen`. -/
lemma circleGen_map_circleToPunct :
    circleGen.map circleToPunct.continuous = punctGen := by
  ext t
  change ((Circle.exp (Path.segment (0 : ℝ) period t) : Circle) : ℂ) =
    Complex.exp (Path.segment (0 : ℂ) periodC t)
  rw [Circle.coe_exp]
  congr 1
  simp only [Path.segment, Path.coe_mk_mk, AffineMap.lineMap_apply_module,
    smul_zero, smul_eq_mul, period, periodC]
  rw [Complex.real_smul]
  push_cast
  ring

/-- The inclusion `S¹ ↪ ℂ \ {0}` strictly intertwines `circleIso` and `punctIso`. -/
theorem punctIso_comp_mapLoops_circleToPunct :
    punctIso.toMonoidHom.comp (VanKampen.mapLoops circleToPunct 1) = circleIso.toMonoidHom := by
  apply circle_hom_ext
  change punctIso (VanKampen.mapLoops circleToPunct 1
      (toLoop (Path.Homotopic.Quotient.mk circleGen))) =
    circleIso (toLoop (Path.Homotopic.Quotient.mk circleGen))
  have hmap : VanKampen.mapLoops circleToPunct 1
      (toLoop (Path.Homotopic.Quotient.mk circleGen)) =
      toLoop (Path.Homotopic.Quotient.mk punctGen) := by
    apply toPathClass_injective unitPoint
    erw [toPathClass_mapLoops, toPathClass_toLoop, toPathClass_toLoop,
      ← Path.Homotopic.Quotient.mk_map]
    exact congrArg Path.Homotopic.Quotient.mk circleGen_map_circleToPunct
  rw [hmap, punct_positive, circle_positive]

/-- The inclusion `S¹ ↪ ℂ \ {0}` induces a group isomorphism `π₁(S¹, 1) ≃* π₁(ℂ \ {0}, 1)`. -/
def circleToPunctLoopEquiv : Loops Circle 1 ≃* Loops PuncturedPlane unitPoint :=
  circleIso.trans punctIso.symm

/-- `circleToPunctLoopEquiv` is realized geometrically by `VanKampen.mapLoops circleToPunct 1`. -/
theorem circleToPunctLoopEquiv_toMonoidHom :
    circleToPunctLoopEquiv.toMonoidHom = VanKampen.mapLoops circleToPunct 1 := by
  apply MonoidHom.ext
  intro γ
  apply punctIso.injective
  change punctIso (punctIso.symm (circleIso γ)) =
    punctIso (VanKampen.mapLoops circleToPunct 1 γ)
  rw [MulEquiv.apply_symm_apply]
  exact (DFunLike.congr_fun punctIso_comp_mapLoops_circleToPunct γ).symm

/-- Pulling `punctWindingTransport` back along `S¹ ↪ ℂ \ {0}` recovers `circleIso` at `1` and is
gauge-equivalent to `circleWindingTransport`. -/
theorem punctWindingTransport_pull_circleToPunct :
    (punctWindingTransport.pull circleToPunct).rep 1 = circleIso.toMonoidHom ∧
      PathDescent.Transport.GaugeEquivalent
        (punctWindingTransport.pull circleToPunct) circleWindingTransport := by
  have hrep : (punctWindingTransport.pull circleToPunct).rep 1 = circleIso.toMonoidHom := by
    rw [PathDescent.Transport.rep_pull, mapLoops_eq_vkMapLoops]
    exact (congrArg (fun f ↦ f.comp (VanKampen.mapLoops circleToPunct 1))
      punctWindingTransport_rep).trans punctIso_comp_mapLoops_circleToPunct
  refine ⟨hrep, ?_⟩
  rw [gaugeEquivalent_iff_conjugate_rep (1 : Circle)]
  refine ⟨1, fun γ ↦ ?_⟩
  rw [hrep, circleWindingTransport_rep, map_one, MulAut.one_apply]

/-! ### Product Transports and the 2-Torus Winding Isomorphism -/

/-- Cartesian product of two `PathDescent.Transport`s on `X` and `Y`. -/
def prodTransport (T₁ : PathDescent.Transport X G) (T₂ : PathDescent.Transport Y H) :
    PathDescent.Transport (X × Y) (G × H) where
  read c := (T₁.read (ContinuousMap.fst.comp c), T₂.read (ContinuousMap.snd.comp c))
  const p := Prod.ext (T₁.const p.1) (T₂.const p.2)
  split c t := Prod.ext (T₁.split (ContinuousMap.fst.comp c) t)
    (T₂.split (ContinuousMap.snd.comp c) t)
  square F := Prod.ext (T₁.square (ContinuousMap.fst.comp F))
    (T₂.square (ContinuousMap.snd.comp F))

@[simp]
theorem prodTransport_eval (T₁ : PathDescent.Transport X G) (T₂ : PathDescent.Transport Y H)
    {p q : X × Y} (a : PathClass p q) :
    (prodTransport T₁ T₂).eval a =
      (T₁.eval (a.map ContinuousMap.fst), T₂.eval (a.map ContinuousMap.snd)) := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

/-- Evaluation of `prodTransport` on a product loop `prodLoop x y p q` splits componentwise. -/
theorem prodTransport_rep_prodLoop (T₁ : PathDescent.Transport X G)
    (T₂ : PathDescent.Transport Y H) (x : X) (y : Y)
    (p : Loops X x) (q : Loops Y y) :
    (prodTransport T₁ T₂).rep (x, y) (prodLoop x y p q) = (T₁.rep x p, T₂.rep y q) := by
  change (prodTransport T₁ T₂).eval (toPathClass (prodLoop x y p q)) = _
  rw [prodTransport_eval]
  have h1 : (toPathClass (prodLoop x y p q)).map ContinuousMap.fst = toPathClass p :=
    Path.Homotopic.projLeft_prod (toPathClass p) (toPathClass q)
  have h2 : (toPathClass (prodLoop x y p q)).map ContinuousMap.snd = toPathClass q :=
    Path.Homotopic.projRight_prod (toPathClass p) (toPathClass q)
  rw [h1, h2]
  rfl

/-- The monodromy representation of `prodTransport T₁ T₂` factors through `VanKampen.pairIso`. -/
theorem prodTransport_rep_eq_pairIso (T₁ : PathDescent.Transport X G)
    (T₂ : PathDescent.Transport Y H) (x : X) (y : Y) :
    (prodTransport T₁ T₂).rep (x, y) =
      (MonoidHom.prodMap (T₁.rep x) (T₂.rep y)).comp (pairIso x y).toMonoidHom := by
  ext γ
  · have h := prodTransport_rep_prodLoop T₁ T₂ x y (pairMap x y γ).1 (pairMap x y γ).2
    rw [prodLoop_pair] at h
    exact congrArg Prod.fst h
  · have h := prodTransport_rep_prodLoop T₁ T₂ x y (pairMap x y γ).1 (pairMap x y γ).2
    rw [prodLoop_pair] at h
    exact congrArg Prod.snd h

/-- Gauge transformations on factor transports yield a product gauge transformation on `X × Y`. -/
theorem prodTransport_gauge {v₁ : X → G} {v₂ : Y → H}
    {A₁ T₁ : PathDescent.Transport X G} {A₂ T₂ : PathDescent.Transport Y H}
    (h₁ : PathDescent.Transport.Gauge v₁ A₁ T₁) (h₂ : PathDescent.Transport.Gauge v₂ A₂ T₂) :
    PathDescent.Transport.Gauge (fun p : X × Y ↦ (v₁ p.1, v₂ p.2))
      (prodTransport A₁ A₂) (prodTransport T₁ T₂) := by
  intro c
  exact Prod.ext (h₁ (ContinuousMap.fst.comp c)) (h₂ (ContinuousMap.snd.comp c))

/-- A product transport on nonempty spaces has trivial monodromy iff both factor transports do. -/
theorem prodTransport_trivialMonodromy_iff [Nonempty X] [Nonempty Y]
    (T₁ : PathDescent.Transport X G) (T₂ : PathDescent.Transport Y H) :
    (prodTransport T₁ T₂).TrivialMonodromy ↔ T₁.TrivialMonodromy ∧ T₂.TrivialMonodromy := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    constructor
    · intro x
      ext p
      have hp := DFunLike.congr_fun (h (x, y₀)) (prodLoop x y₀ p 1)
      rw [prodTransport_rep_prodLoop] at hp
      exact congrArg Prod.fst hp
    · intro y
      ext q
      have hq := DFunLike.congr_fun (h (x₀, y)) (prodLoop x₀ y 1 q)
      rw [prodTransport_rep_prodLoop] at hq
      exact congrArg Prod.snd hq
  · rintro ⟨h₁, h₂⟩ ⟨x, y⟩
    rw [prodTransport_rep_eq_pairIso, h₁ x, h₂ y]
    ext γ <;> rfl

/-- Canonical winding isomorphism `π₁(S¹ × S¹, (1, 1)) ≃* Multiplicative ℤ × Multiplicative ℤ`. -/
def torusIso :
    Loops (Circle × Circle) (1, 1) ≃* MultiplicativeInt × MultiplicativeInt :=
  (pairIso (1 : Circle) (1 : Circle)).trans (circleIso.prodCongr circleIso)

/-- Canonical `PathDescent.Transport` on the 2-torus realizing `torusIso`. -/
def torusWindingTransport :
    PathDescent.Transport (Circle × Circle) (MultiplicativeInt × MultiplicativeInt) :=
  prodTransport circleWindingTransport circleWindingTransport

@[simp]
theorem torusWindingTransport_rep :
    torusWindingTransport.rep (1, 1) = torusIso.toMonoidHom := by
  rw [torusWindingTransport, prodTransport_rep_eq_pairIso, circleWindingTransport_rep]
  rfl

theorem torusWindingTransport_eval_prodLoop (p q : Loops Circle 1) :
    torusWindingTransport.rep (1, 1) (prodLoop 1 1 p q) = (circleIso p, circleIso q) := by
  rw [torusWindingTransport, prodTransport_rep_prodLoop, circleWindingTransport_rep]
  rfl

theorem torusWindingTransport_gen_left :
    torusWindingTransport.rep (1, 1)
      (prodLoop 1 1 (toLoop (Path.Homotopic.Quotient.mk circleGen)) 1) = (intGenerator, 1) := by
  rw [torusWindingTransport_eval_prodLoop, circle_positive, map_one]

theorem torusWindingTransport_gen_right :
    torusWindingTransport.rep (1, 1)
      (prodLoop 1 1 1 (toLoop (Path.Homotopic.Quotient.mk circleGen))) = (1, intGenerator) := by
  rw [torusWindingTransport_eval_prodLoop, map_one, circle_positive]

/-- Bundled cyclic-winding bridge packaging `π₁(S¹) ≃ ℤ`, `π₁(ℂ \ {0}) ≃ ℤ`,
`π₁(S¹ × S¹) ≃ ℤ × ℤ`, their `PathDescent.Transport` realizations, and inclusion compatibility. -/
structure CyclicWindingFundamentalGroupBridge where
  /-- Winding isomorphism for the unit circle. -/
  circleWindingIso : Loops Circle 1 ≃* MultiplicativeInt
  /-- Winding isomorphism for the punctured complex plane. -/
  punctWindingIso : Loops PuncturedPlane unitPoint ≃* MultiplicativeInt
  /-- Winding isomorphism for the 2-torus. -/
  torusWindingIso : Loops (Circle × Circle) (1, 1) ≃* MultiplicativeInt × MultiplicativeInt
  /-- Loop isomorphism induced by the inclusion `S¹ ↪ ℂ \ {0}`. -/
  inclusionIso : Loops Circle 1 ≃* Loops PuncturedPlane unitPoint
  /-- `PathDescent.Transport` realizing `circleWindingIso`. -/
  circleTransport : PathDescent.Transport Circle MultiplicativeInt
  /-- `PathDescent.Transport` realizing `punctWindingIso`. -/
  punctTransport : PathDescent.Transport PuncturedPlane MultiplicativeInt
  /-- `PathDescent.Transport` realizing `torusWindingIso`. -/
  torusTransport :
    PathDescent.Transport (Circle × Circle) (MultiplicativeInt × MultiplicativeInt)
  /-- `circleTransport` induces `circleWindingIso` at `1`. -/
  circle_rep_eq : circleTransport.rep 1 = circleWindingIso.toMonoidHom
  /-- `punctTransport` induces `punctWindingIso` at `unitPoint`. -/
  punct_rep_eq : punctTransport.rep unitPoint = punctWindingIso.toMonoidHom
  /-- `torusTransport` induces `torusWindingIso` at `(1, 1)`. -/
  torus_rep_eq : torusTransport.rep (1, 1) = torusWindingIso.toMonoidHom
  /-- Positive generator evaluation on `S¹`. -/
  circle_gen_val : circleTransport.evalPath circleGen = intGenerator
  /-- Positive generator evaluation on `ℂ \ {0}`. -/
  punct_gen_val : punctTransport.evalPath punctGen = intGenerator
  /-- Inclusion compatibility between `circleWindingIso` and `punctWindingIso`. -/
  inclusion_compat : punctWindingIso.toMonoidHom.comp inclusionIso.toMonoidHom =
    circleWindingIso.toMonoidHom
  /-- Pulling `punctTransport` back along `S¹ ↪ ℂ \ {0}` is gauge-equivalent to
  `circleTransport`. -/
  pull_gaugeEquivalent :
    PathDescent.Transport.GaugeEquivalent (punctTransport.pull circleToPunct) circleTransport
  /-- Torus transport splits product loops componentwise. -/
  torus_prodLoop : ∀ p q : Loops Circle 1,
    torusTransport.rep (1, 1) (prodLoop 1 1 p q) = (circleWindingIso p, circleWindingIso q)

/-- The canonical instance of `CyclicWindingFundamentalGroupBridge`. -/
def canonicalCyclicWindingBridge : CyclicWindingFundamentalGroupBridge where
  circleWindingIso := circleIso
  punctWindingIso := punctIso
  torusWindingIso := torusIso
  inclusionIso := circleToPunctLoopEquiv
  circleTransport := circleWindingTransport
  punctTransport := punctWindingTransport
  torusTransport := torusWindingTransport
  circle_rep_eq := circleWindingTransport_rep
  punct_rep_eq := punctWindingTransport_rep
  torus_rep_eq := torusWindingTransport_rep
  circle_gen_val := circleWindingTransport_eval_gen
  punct_gen_val := punctWindingTransport_eval_gen
  inclusion_compat := by
    apply MonoidHom.ext
    intro γ
    change punctIso (punctIso.symm (circleIso γ)) = circleIso γ
    exact MulEquiv.apply_symm_apply punctIso (circleIso γ)
  pull_gaugeEquivalent := punctWindingTransport_pull_circleToPunct.2
  torus_prodLoop := torusWindingTransport_eval_prodLoop

end CyclicWindingBridge

/-!
## Section 6: Top-Level Unifying Master Theorems

These master theorems tie together the transport dictionary, square-subdivision descent,
gauge-parallel-section generation, star-cover van Kampen universal property, and cyclic winding
invariants into single entry points.
-/

section MasterAssembly

open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.PathDescent
open OAI.AlgebraicTopology.VanKampen

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {G H : Type*} [Group G] [Group H]

/-- **Master Theorem 1 (Descent, Grid Gluing, Monodromy & Functoriality)**:
Any open-cover `LocalTransports` data `D` glues uniquely to a global `PathDescent.Transport`
that (1) agrees with `VanKampen.TransportCover.gluedTransport` under `transportEquiv`,
(2) commutes with continuous pullback, group pushforward, and gauge transformations, and
(3) inherits subgroup containment `TakesValuesIn K` and `MonodromyIn x K` from its charts. -/
theorem master_descent_uniqueness_and_monodromy (D : LocalTransports X ι G)
    (f : C(Y, X)) (φ : G →* H) (v : X → G) (K : Subgroup G)
    (hK : ∀ i, (D.read i).TakesValuesIn K) :
    let P := SquareSubdivisionDescentPackage.ofLocalTransports D
    (∃! T : PathDescent.Transport X G, ∀ i, T.pull (D.incl i) = D.read i) ∧
    pdToVkTransport P.glued = (SquareSubdivisionDescentPackage.toTransportCover D).gluedTransport ∧
    (P.pullback f).glued = P.glued.pull f ∧
    (P.mapGroup φ).glued = P.glued.mapGroup φ ∧
    (P.gauge v).glued = P.glued.gaugeTransform v ∧
    (P.glued.TakesValuesIn K ∧ ∀ x, P.glued.MonodromyIn x K) := by
  intro P
  exact ⟨P.existsUnique_glued,
    P.pdToVkTransport_glued_eq_gridGlued,
    P.pullback_glued_eq f,
    P.mapGroup_glued_eq φ,
    P.gauge_glued_eq v,
    glued_takesValuesIn_of_charts P K hK⟩

/-- **Master Theorem 2 (Star-Cover Van Kampen, Generation & Homeomorphism Functoriality)**:
Every multi-edge star cover `P : StarCover ι κ X` induces:
1. Path connectedness of `X`;
2. The universal bijection `(Loops X P.basepoint →* G) ≃ StarCoverRepresentation P G` natural in
   group homomorphisms;
3. Generation of `Loops X P.basepoint` by center loops, side loops, and stable letters;
4. Full equivariance of center inclusions, side inclusions, and stable letters under any
   homeomorphism `f : X ≃ₜ Y`. -/
theorem master_starCover_descent_generation_and_functoriality (P : StarCover ι κ X)
    (f : X ≃ₜ Y) (R : StarCoverRepresentation P G) (φ : G →* H) :
    Nonempty (PathConnectedSpace X) ∧
    (starCoverHomEquiv P H).symm (R.mapGroup φ) = φ.comp ((starCoverHomEquiv P G).symm R) ∧
    P.fromU.range ⊔ (⨆ i, (P.fromV i).range) ⊔
      Subgroup.closure { g | ∃ i j, g = P.stableLetter i j } = ⊤ ∧
    (∀ p, groupIso f P.basepoint (P.fromU p) =
      (transportStarCover P f).fromU (groupIso (homeoImage f P.U) P.center p)) ∧
    (∀ i p, groupIso f P.basepoint (P.fromV i p) =
      (transportStarCover P f).fromV i
        (groupIso (homeoImage f (P.V i)) (P.sideBasepoint i) p)) ∧
    (∀ i j, groupIso f P.basepoint (P.stableLetter i j) =
      (transportStarCover P f).stableLetter i j) :=
  ⟨⟨P.connected⟩,
    R.mapGroup_lift φ,
    starCover_generators_eq_top P,
    groupIso_fromU P f,
    groupIso_fromV P f,
    groupIso_stableLetter P f⟩

/-- **Master Theorem 3 (Simply Connected Gauge Rigidity & Unique Parallel Sections)**:
Over a simply connected space `X`, every `G`-valued transport has trivial monodromy and is
gauge-equivalent to `trivialTransport X G`, every `LocalTrivializations` has a unique global
locally constant section through any fiber element (bijective with the fiber), and its cover
rebased paths generate `LoopGroup X b`. -/
theorem master_simplyConnected_gauge_parallel_sections [SimplyConnectedSpace X]
    {F : X → Type*} {U₀ : Type*} {O : ι → Set X}
    (D : LocalTrivializations F U₀ O) (T : PathDescent.Transport X G)
    (b : X) (a : F b) (P : PathSystem b) :
    T.TrivialMonodromy ∧
    PathDescent.Transport.GaugeEquivalent T (PathDescent.Transport.trivialTransport X G) ∧
    (∃! s : ∀ x, F x, s b = a ∧ IsLocallyConstantSection D s) ∧
    Subgroup.closure
      { g : LoopGroup X b | ∃ (i : ι) (y z : O i) (p : PathClass y z),
        g = basedLoop (P y.val) (P z.val) (p.map (subtypeMap (O i))) } = ⊤ := by
  let pkg := GaugeParallelSectionGenerationPackage.ofSimplyConnected D G
  exact ⟨simplyConnected_trivialMonodromy T,
    pkg.every_transport_gauge_trivial T,
    pkg.existsUnique_section b a,
    pkg.cover_generates_pi1 b P⟩

/-- **Master Theorem 4 (Cyclic Winding Transports, `S¹ ↪ ℂ \ {0}`, Torus & Universal Property)**:
The canonical winding bridge realizes `π₁(S¹) ≃ ℤ`, `π₁(ℂ \ {0}) ≃ ℤ`, and `π₁(S¹ × S¹) ≃ ℤ × ℤ`
as functorial `PathDescent.Transport` representations compatible along `S¹ ↪ ℂ \ {0}` (up to
gauge and as a fundamental-group isomorphism) and classifies every `φ : π₁(S¹, 1) →* G` by its
value on `circleGen`. -/
theorem master_cyclic_winding_transport_functoriality (φ : Loops Circle 1 →* G)
    (γ : Loops Circle 1) :
    let B := canonicalCyclicWindingBridge
    B.circleTransport.evalPath circleGen = intGenerator ∧
    B.punctTransport.evalPath punctGen = intGenerator ∧
    B.punctWindingIso.toMonoidHom.comp B.inclusionIso.toMonoidHom =
      B.circleWindingIso.toMonoidHom ∧
    PathDescent.Transport.GaugeEquivalent
      (B.punctTransport.pull circleToPunct) B.circleTransport ∧
    B.torusTransport.rep (1, 1)
      (prodLoop 1 1 (toLoop (Path.Homotopic.Quotient.mk circleGen)) 1) = (intGenerator, 1) ∧
    B.torusTransport.rep (1, 1)
      (prodLoop 1 1 1 (toLoop (Path.Homotopic.Quotient.mk circleGen))) = (1, intGenerator) ∧
    φ γ = (circleHomEquiv G φ) ^ (circleIso γ).toAdd := by
  intro B
  exact ⟨B.circle_gen_val,
    B.punct_gen_val,
    B.inclusion_compat,
    B.pull_gaugeEquivalent,
    torusWindingTransport_gen_left,
    torusWindingTransport_gen_right,
    circle_hom_apply_eq_zpow φ γ⟩

/-- Top-level master record combining a `StarCoverVanKampenPackage`, a
`GaugeParallelSectionGenerationPackage`, and the canonical `CyclicWindingFundamentalGroupBridge`. -/
structure VanKampenPathDescentMasterAssembly (X Y ι₁ ι₂ κ : Type*)
    [TopologicalSpace X] [TopologicalSpace Y]
    (F : Y → Type*) (U₀ : Type*) (G : Type*) [Group G] where
  /-- Star-cover Seifert–van Kampen package on `X`. -/
  starCover : StarCoverVanKampenPackage ι₁ κ X
  /-- Gauge, parallel-section, and generation package on a simply connected space `Y`. -/
  parallelSections : GaugeParallelSectionGenerationPackage Y ι₂ F U₀ G
  /-- Canonical cyclic winding fundamental-group bridge for `S¹`, `ℂ \ {0}`, and `S¹ × S¹`. -/
  winding : CyclicWindingFundamentalGroupBridge

/-- Construct the unified master assembly from any star cover on `X` and any local trivializations
over a simply connected space `Y`. -/
def VanKampenPathDescentMasterAssembly.mkCanonical {X Y ι₁ ι₂ κ : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {F : Y → Type*} {U₀ : Type*} {O : ι₂ → Set Y}
    (P : StarCover ι₁ κ X) (D : LocalTrivializations F U₀ O) (G : Type*) [Group G] :
    VanKampenPathDescentMasterAssembly X Y ι₁ ι₂ κ F U₀ G where
  starCover := StarCoverVanKampenPackage.ofStarCover P
  parallelSections := GaugeParallelSectionGenerationPackage.ofSimplyConnected D G
  winding := canonicalCyclicWindingBridge

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.VanKampenPathDescentAssembly
