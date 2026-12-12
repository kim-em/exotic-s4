/-
Unified Paper F §1–2 assembly of the framed-collar operad, whole-collar
attachment, Serre-fibration criteria, simplicial substitution resolutions,
cubical aperture actions, and exterior cone-filling evaluation.
-/
module

public import ExoticS4.Lib.Annular.CollarLifting
public import ExoticS4.Lib.Annular.ConeFillingEvaluation
public import ExoticS4.Lib.Annular.CutRadii
public import ExoticS4.Lib.Annular.EmptyInput
public import ExoticS4.Lib.Annular.ExteriorArityComparison
public import ExoticS4.Lib.Annular.ExteriorMergerCone
public import ExoticS4.Lib.Annular.FamilyCollarCorrection
public import ExoticS4.Lib.Annular.FramedConfigurationProjection
public import ExoticS4.Lib.Annular.FramedShellScreens
public import ExoticS4.Lib.Annular.FramedShellTransition
public import ExoticS4.Lib.Annular.MovingApertureAction
public import ExoticS4.Lib.Annular.NormalFrameCollar
public import ExoticS4.Lib.Annular.RelativeShellPresentation
public import ExoticS4.Lib.Annular.SubstitutionLevels
public import ExoticS4.Lib.Annular.SupportedInputMotion
public import ExoticS4.Lib.Annular.WholeCollarAttachment

/-!
# Framed-collar operad, Serre fibration, and cone-filling assembly (Paper F §1–2)

This module assembles the sixteen annular foundation modules of Paper F §1–2
(F l.313–398, 561–576, advancing construct node C3 at
`ExoticS4/Lib/Gluing/Theory.lean:601`) into four unified packages and a master
Paper F §1–2 interface:

1. **Nested framed-shell & whole-collar operad (`FramedShellOperadPackage`):**
   Unifies `FramedShellScreens`, `FramedShellTransition`, `FamilyCollarCorrection`,
   and `WholeCollarAttachment`. Proves strict associativity and unit laws for
   `FramedShellScreens.Port.join`, route retention under grafting
   (`cornerProject_retain`), scaling and affine transition laws for `zoom`
   (`zoom_id`, `zoom_smul`, `zoom_affine`, `zoom_portPlace`), direct overlap
   triviality of `zoom` on corrected collar charts (`zoom_overlap_eq`), and
   weak homotopy equivalence of whole-complement shell attachments.

2. **Serre-fibration & arity-comparison theorem (`FramedExteriorFibrationPackage`):**
   Unifies `FramedConfigurationProjection`, `ExteriorArityComparison`, `EmptyInput`,
   `SupportedInputMotion`, `CutRadii`, `NormalFrameCollar`, `CollarLifting`, and
   `RelativeShellPresentation`. Proves the arity-zero centre-jet weak equivalence
   (`isWeakHomotopyEquivalence_centerJetMap_zero`), the arity-zero profile Serre
   fibration (`serreFibration_inputs_zero`), automatic arity-zero collar comparison
   (`zeroArity_collarComparison`), weak homotopy equivalences for cut-radius
   clearance and normal-frame straightening, and packages both the parametrized/
   geometric Serre fibrations over Euclidean framed configurations and the sharp
   lifting and relative-presentation obstructions.

3. **Simplicial substitution levels & cubical aperture action (`ApertureChainResolution`):**
   Unifies `SubstitutionLevels`, `MovingApertureAction`, `MovingApertureFamilies`,
   and `ExteriorChartHomotopies`. Proves strict functoriality (`stringTransport_id`,
   `stringTransport_comp`) and 2-out-of-3 quasi-isomorphism transfer
   (`quasiIso_total_stringTransport_iff`) for shared-cut string resolutions,
   cocycle and functorial composition laws for `MovingCover.onChains`
   (`chartIso_refl`, `chartIso_trans`, `onChains_id`, `onChains_comp`), and
   transported Stokes equations for zero-cells, chart-retraction intervals, and
   negative-degree coherence fillers.

4. **Exterior merger cone & cone-filling evaluation (`ConeFillingBridge`):**
   Unifies `ExteriorMergerCone`, `ExteriorConeReduction`, and
   `ConeFillingEvaluation`. Proves that `Merger.retract` is a cohomology
   isomorphism (`merger_retract_quasiIso`), that `Merger.realize` splits
   `Merger.retract.embed` strictly (`merger_realize_comp_embed`) and is explicitly
   chain-homotopic to `joint ∘ project` (`merger_realize_homotopic_joint`,
   `merger_realize_mapH_eq`), that kernel cycles at the split vertex vanish in
   merger cohomology (`merger_collision_cls_eq_zero`), and combines the explicit
   cone-filling cycle construction with the `FoamCat` and reduced-matching
   identity-cone non-lifting theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.FramedCollarOperadAssembly

open CategoryTheory Filter Function Manifold Metric Opposite Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Simplicial Topology TauCeti.ManifoldWeakWhitney

/-!
## Section 1: Nested framed-shell & whole-collar operad (`FramedShellOperadPackage`)
-/

section FramedShellOperad

open ExoticS4.Annular
open ExoticS4.Annular.FramedShellScreens
open ExoticS4.Annular.FamilyCollarCorrection
open ExoticS4.Annular.WholeCollarAttachment

section PortOperad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity port in a screen: zero center, identity isometry frame, and
unit nominal radius (F l.315–324, 386–390). -/
def unitPort (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FramedShellScreens.Port E where
  center := 0
  frame := LinearIsometryEquiv.refl ℝ E
  radius := 1

/-- Placing a marked framed site in the identity port at unit scale leaves its
position and ordered normals unchanged (F l.386–390). -/
theorem portPlace_unit (z : E × E × E) : (unitPort E).place 1 z = z := by
  rcases z with ⟨x, n₁, n₂⟩
  simp [FramedShellScreens.Port.place, unitPort]

/-- Strict associativity of consecutive port sewing `Port.join` across three
nested screen levels, valid at arbitrary scales including zero faces
(F l.321–324, 386–398). -/
theorem portJoin_assoc (e f g : FramedShellScreens.Port E) (r s : ℝ) :
    (e.join f r).join g s = e.join (f.join g s) r := by
  rcases e with ⟨ce, fe, re⟩
  rcases f with ⟨cf, ff, rf⟩
  rcases g with ⟨cg, fg, rg⟩
  dsimp only [FramedShellScreens.Port.join]
  have hc : ce + (r * re) • fe cf + (s * (r * re * rf)) • (ff.trans fe) cg =
      ce + (r * re) • fe (cf + (s * rf) • ff cg) := by
    change ce + (r * re) • fe cf + (s * (r * re * rf)) • fe (ff cg) = _
    rw [map_add, map_smul, smul_add, smul_smul, add_assoc,
      show s * (r * re * rf) = r * re * (s * rf) by ring]
  have hf : fg.trans (ff.trans fe) = (fg.trans ff).trans fe :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hr : s * (r * re * rf) * rg = r * re * (s * rf * rg) := by ring
  rw [hc, hf, hr]

/-- Left unit law for port sewing at unit scale (F l.321–324). -/
theorem portJoin_unit_left (e : FramedShellScreens.Port E) :
    (unitPort E).join e 1 = e := by
  rcases e with ⟨ce, fe, re⟩
  dsimp only [FramedShellScreens.Port.join, unitPort]
  have hc : (0 : E) + (1 * 1 : ℝ) • LinearIsometryEquiv.refl ℝ E ce = ce := by simp
  have hf : fe.trans (LinearIsometryEquiv.refl ℝ E) = fe :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hr : (1 * 1 : ℝ) * re = re := by ring
  rw [hc, hf, hr]

/-- Right unit law for port sewing at unit scale (F l.321–324). -/
theorem portJoin_unit_right (e : FramedShellScreens.Port E) :
    e.join (unitPort E) 1 = e := by
  rcases e with ⟨ce, fe, re⟩
  dsimp only [FramedShellScreens.Port.join, unitPort]
  have hc : ce + (1 * re) • fe 0 = ce := by simp
  have hf : (LinearIsometryEquiv.refl ℝ E).trans fe = fe :=
    LinearIsometryEquiv.ext fun _ => rfl
  have hr : (1 * re) * 1 = re := by ring
  rw [hc, hf, hr]

/-- Grafting a forest into open slots leaves the projected framed coordinates of
every previously retained vertex strictly unchanged, including across zero
scales (F l.321–324, 427–430). -/
theorem cornerProject_retain {I V L M : Type*} {T : Tree I V L} {Site : V → Type*}
    (d : Corner T Site E) (U : L → Tree I V M) (hu : ∀ a, (U a).Fits d.port)
    {p v} (h : T.Route p (.inl v)) (w : Site v) :
    (d.graft U hu).project (h.retain U rfl) w = d.project h w :=
  rfl

/-- Spatial similarity induced by a screen port at relative scale `t`
(F l.386–390). -/
def portPos (e : FramedShellScreens.Port E) (t : ℝ) (x : E) : E :=
  (e.place t (x, 0, 0)).1

theorem portPos_eq (e : FramedShellScreens.Port E) (t : ℝ) (x : E) :
    portPos e t x = e.center + (t * e.radius) • e.frame x :=
  rfl

/-- Composition of two spatial port similarities agrees with the spatial
similarity of the joined port, at all scales including zero (F l.321–324). -/
theorem portPos_join (e f : FramedShellScreens.Port E) (s t : ℝ) (x : E) :
    portPos (e.join f s) t x = portPos e s (portPos f t x) := by
  simp [portPos, FramedShellScreens.Port.place, FramedShellScreens.Port.join,
    map_add, map_smul, smul_smul, add_assoc, mul_left_comm, mul_comm]

end PortOperad

section SmoothTransition

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The rescaled displacement of the identity chart is the identity vector at
every center and scale, including zero (F l.386–393). -/
theorem zoom_id [CompleteSpace E] (x : E) (s : ℝ) (v : E) :
    zoom (id : E → E) x s v = v := by
  simp [zoom, fderiv_id]

/-- Homogeneity of `zoom` under rescaling the screen displacement vector:
rescaling `v` by `r` scales the transition displacement by `r` and multiplies
the relative scale by `r` (F l.386–393). -/
theorem zoom_smul (f : E → F) (x : E) (s r : ℝ) (v : E) :
    zoom f x s (r • v) = r • zoom f x (s * r) v := by
  have hfn : (fun u : ℝ => fderiv ℝ f (x + (u * s) • (r • v)) (r • v)) =
      (fun u : ℝ => r • fderiv ℝ f (x + (u * (s * r)) • v) v) := by
    funext u
    rw [map_smul, smul_smul, mul_assoc]
  rw [zoom, hfn, intervalIntegral.integral_smul, zoom]

/-- The rescaled displacement of an affine similarity `w ↦ c + r • L w` is
constant in center and scale and equals `r • L v` (F l.386–390). -/
theorem zoom_affine [CompleteSpace F] (c : F) (r : ℝ) (L : E →L[ℝ] F) (x : E) (s : ℝ) (v : E) :
    zoom (fun w => c + r • L w) x s v = r • L v := by
  have hd (w : E) : fderiv ℝ (fun y => c + r • L y) w = r • L :=
    ((L.hasFDerivAt.const_smul r).const_add c).fderiv
  simp [zoom, hd]

/-- Precomposing a smooth ambient chart transition `f` with a screen port
similarity `portPos e t` rescales both the relative scale and the tangent
displacement by `t * e.radius` and rotates by `e.frame` (F l.319–324, 386–398). -/
theorem zoom_portPlace [CompleteSpace E] [CompleteSpace F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) (e : FramedShellScreens.Port E) (t : ℝ) (x : E) (s : ℝ) (v : E) :
    zoom (f ∘ portPos e t) x s v =
      (t * e.radius) • zoom f (portPos e t x) (s * (t * e.radius)) (e.frame v) := by
  have hlin : ContDiff ℝ ∞ (fun w : E => (e.frame : E →L[ℝ] E) w) :=
    (e.frame : E →L[ℝ] E).contDiff
  have hport : ContDiff ℝ ∞ (portPos e t) :=
    contDiff_const.add (contDiff_const.smul hlin)
  rw [zoom_comp hport hf]
  have haff : zoom (portPos e t) x s v = (t * e.radius) • e.frame v :=
    zoom_affine e.center (t * e.radius) (e.frame : E →L[ℝ] E) x s v
  rw [haff, zoom_smul]

/-- **Bridge between `FramedShellTransition` and `FamilyCollarCorrection`**
(F l.319–324, 388–393): on the open common ball `ball 0 (min r s)` where two
compact-family collar corrections `A` and `B` agree with the reference chart,
the rescaled screen transition `zoom (overlap A B p)` is strictly the identity
vector at every interior center and scale keeping the segment inside the ball. -/
theorem zoom_overlap_eq [CompleteSpace E] {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a b : P → OpenPartialHomeomorph E E} {U V : Set P} {r s : ℝ}
    (A : Correction (fun z => a z.1 z.2) U r) (B : Correction (fun z => b z.1 z.2) V s)
    (p : P) (hp : p ∈ U ∩ V) (ha : closedBall 0 (min r s) ⊆ (a p).source)
    {x v : E} {t : ℝ} (hx : x ∈ ball 0 (min r s)) (hx' : x + t • v ∈ ball 0 (min r s)) :
    zoom (overlap A B p) x t v = v := by
  have heqOn := overlap_eqOn A B p hp ha
  have hseg : ∀ u ∈ uIcc (0 : ℝ) 1, x + (u * t) • v ∈ ball 0 (min r s) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hcomb : x + (u * t) • v = (1 - u) • x + u • (x + t • v) := by
      rw [smul_add, sub_smul, one_smul, smul_smul]
      abel
    rw [hcomb]
    exact convex_ball (0 : E) (min r s) hx hx' (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      fderiv ℝ (overlap A B p) (x + (u * t) • v) v = v := by
    intro u hu
    have hmem : x + (u * t) • v ∈ ball 0 (min r s) := hseg u hu
    have hgerm : overlap A B p =ᶠ[𝓝 (x + (u * t) • v)] id :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem) (heqOn.mono ball_subset_closedBall)
    rw [hgerm.fderiv_eq, fderiv_id]
    rfl
  rw [zoom, intervalIntegral.integral_congr hderiv]
  simp

end SmoothTransition

section WholeCollarBridge

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "Y₃" => ℝ × S₂
local notation "JY₃" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

variable {V H Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z]
  {J : ModelWithCorners ℝ V H} [IsManifold J ∞ Z]
  {n : ℕ} (U : Fin n → Opens Z)
  (sep : Pairwise fun i j => Disjoint (U i : Set Z) (U j))
  (collar : ∀ i, Y₃ ≃ₘ⟮JY₃, J⟯ U i)
  {a c b d : Fin n → ℝ} (hd : ∀ i, d i ≤ a i) (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)
  {ι : Type*} (ports : ι → WholeCollarAttachment.Port U J)
  {L M : Type*} [TopologicalSpace L] {I : ModelWithCorners ℝ ℝ L}
  [TopologicalSpace M] [ChartedSpace L M] [IsManifold I ∞ M] (source : SourceCollars I M ι)
  (R K : Set Z) (inside : ∀ i, (U i : Set Z) ⊆ R) (clear : ∀ i, Disjoint (U i : Set Z) K)

/-- The whole-complement parametrized collar attachment is a weak homotopy
equivalence on framed exteriors (F l.388–398). -/
theorem isWeakHomotopyEquivalence_wholeCollarParametrized :
    (WholeCollarAttachment.parametrized U sep collar hd hac hcb ports source R K inside clear
      ).toContinuousMap.IsWeakHomotopyEquivalence :=
  (WholeCollarAttachment.parametrized U sep collar hd hac hcb ports source R K inside clear
    ).isWeakHomotopyEquivalence

/-- The whole-complement geometric collar attachment is a weak homotopy
equivalence on quotient geometric framed exteriors (F l.388–398). -/
theorem isWeakHomotopyEquivalence_wholeCollarGeometric :
    (WholeCollarAttachment.geometric U sep collar hd hac hcb ports source R K inside clear
      ).toContinuousMap.IsWeakHomotopyEquivalence :=
  (WholeCollarAttachment.geometric U sep collar hd hac hcb ports source R K inside clear
    ).isWeakHomotopyEquivalence

end WholeCollarBridge

/-- **Deliverable 1 — Nested framed-shell & whole-collar operad package**
(F l.313–324, 382–398, 427–438). Unifies:
- `FramedShellScreens` (operadic tree grafting, strict `Port.join` associativity,
  path evaluation, face overlap, and chamber/sibling separation),
- `FramedShellTransition` (smooth `zoom` cocycle and port-similarity transition),
- `FamilyCollarCorrection` (compact-family collar isotopy and polar overlap), and
- `WholeCollarAttachment` (whole-complement shell homeomorphisms on parametrized
  and geometric framed exteriors, preserving retained regions, banks, and tangents). -/
structure FramedShellOperadPackage
    {I V L : Type*} (T : Tree I V L) (Site : V → Type*)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Corner T Site E)
    {VV HH Z : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    [TopologicalSpace HH] [TopologicalSpace Z] [T2Space Z] [ChartedSpace HH Z]
    {J : ModelWithCorners ℝ VV HH} [IsManifold J ∞ Z]
    {n : ℕ} (U : Fin n → Opens Z)
    (collar : ∀ i, (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≃ₘ⟮ModelWithCorners.prod 𝓘(ℝ) (𝓡 2), J⟯ U i)
    (a d' : Fin n → ℝ)
    {ι : Type*} (ports : ι → WholeCollarAttachment.Port U J)
    {LL M : Type*} [TopologicalSpace LL] {IM : ModelWithCorners ℝ ℝ LL}
    [TopologicalSpace M] [ChartedSpace LL M] [IsManifold IM ∞ M]
    (source : SourceCollars IM M ι) (R K : Set Z) where
  /-- Associativity of screen port sewing across three nested levels. -/
  portJoinAssoc : ∀ (e f g : FramedShellScreens.Port E) (r s : ℝ),
    (e.join f r).join g s = e.join (f.join g s) r
  /-- Face restrictions on arbitrary collapse strata commute in families. -/
  faceOverlap : ∀ (J₁ J₂ : Set I) (t : I → ℝ) (p : List I) (z : E × E × E),
    read d.port (face J₁ (face J₂ t)) p z = read d.port (face J₂ (face J₁ t)) p z
  /-- Smooth transition cocycle for overlapping screen charts at every scale. -/
  zoomCocycle : ∀ {f g : E → E}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ (x : E) (s : ℝ) (v : E), zoom (g ∘ f) x s v = zoom g (f x) s (zoom f x s v)
  /-- Port-similarity compatibility with smooth `zoom` transitions. -/
  zoomPort : ∀ {f : E → E}, ContDiff ℝ ∞ f →
    ∀ (e : FramedShellScreens.Port E) (t : ℝ) (x : E) (s : ℝ) (v : E),
      zoom (f ∘ portPos e t) x s v =
        (t * e.radius) • zoom f (portPos e t x) (s * (t * e.radius)) (e.frame v)
  /-- Compact-family collar correction isotopy on any normalized chart transition. -/
  collarCorrectionIsotopy :
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      {f : P × E → E} {O : Set (P × E)} {Q : Set P} {R₀ : ℝ},
      IsOpen O → ContDiffOn ℝ ∞ f O → IsCompact Q →
      Q ×ˢ {(0 : E)} ⊆ O → (∀ p, (p, 0) ∈ O → f (p, 0) = 0) →
      (∀ p ∈ Q, HasFDerivAt (fun x => f (p, x)) (ContinuousLinearMap.id ℝ E) 0) →
      0 < R₀ →
      ∃ (W : Set (ℝ × P)) (r : ℝ), IsOpen W ∧ Icc 0 1 ×ˢ Q ⊆ W ∧ 0 < r ∧ 2 * r < R₀ ∧
        ∃ c : Correction (interpolate f) W r,
          (∀ p ∈ Q, ∀ x, c.changeChart (0, p) x = x) ∧
          (∀ p ∈ Q, EqOn (c.changeChart (1, p)) (fun x => f (p, x)) (closedBall 0 r)) ∧
          ∀ t ∈ Icc 0 1, ∀ p ∈ Q, ∀ x, f (p, x) = x → c.changeChart (t, p) x = x
  /-- Whole-complement ambient shell diffeomorphism. -/
  shellDiffeomorph : Z ≃ₘ⟮J, J⟯ Z
  /-- Whole-complement parametrized framed-exterior homeomorphism. -/
  parametrizedHomeo :
    FramedExterior source (markings U collar ports a)
      (retained U collar R a) (banks U collar K a) ≃ₜ
    FramedExterior source (markings U collar ports d')
      (retained U collar R d') (banks U collar K d')
  /-- Whole-complement geometric framed-exterior homeomorphism. -/
  geometricHomeo :
    GeometricFramedExterior source (markings U collar ports a)
      (retained U collar R a) (banks U collar K a) ≃ₜ
    GeometricFramedExterior source (markings U collar ports d')
      (retained U collar R d') (banks U collar K d')
  /-- Whole-complement attachment preserves the retained region across walls. -/
  preservesRetained : ∀ x : Z,
    shellDiffeomorph x ∈ retained U collar R d' ↔ x ∈ retained U collar R a
  /-- Whole-complement attachment preserves the fixed and input banks. -/
  preservesBanks : ∀ x : Z,
    shellDiffeomorph x ∈ banks U collar K d' ↔ x ∈ banks U collar K a

/-- Construct the unified `FramedShellOperadPackage` unconditionally from any
valid screen corner and disjoint doubled collar system (F l.313–324, 382–398). -/
def mkFramedShellOperadPackage
    {I V L : Type*} (T : Tree I V L) (Site : V → Type*)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Corner T Site E)
    {VV HH Z : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    [TopologicalSpace HH] [TopologicalSpace Z] [T2Space Z] [ChartedSpace HH Z]
    {J : ModelWithCorners ℝ VV HH} [IsManifold J ∞ Z]
    {n : ℕ} (U : Fin n → Opens Z)
    (sep : Pairwise fun i j => Disjoint (U i : Set Z) (U j))
    (collar : ∀ i, (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≃ₘ⟮ModelWithCorners.prod 𝓘(ℝ) (𝓡 2), J⟯ U i)
    {a c b d' : Fin n → ℝ} (hd : ∀ i, d' i ≤ a i) (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)
    {ι : Type*} (ports : ι → WholeCollarAttachment.Port U J)
    {LL M : Type*} [TopologicalSpace LL] {IM : ModelWithCorners ℝ ℝ LL}
    [TopologicalSpace M] [ChartedSpace LL M] [IsManifold IM ∞ M]
    (source : SourceCollars IM M ι) (R K : Set Z)
    (inside : ∀ i, (U i : Set Z) ⊆ R) (clear : ∀ i, Disjoint (U i : Set Z) K) :
    FramedShellOperadPackage T Site d U collar a d' ports source R K where
  portJoinAssoc := portJoin_assoc
  faceOverlap J₁ J₂ t p z :=
    congrFun (read_face_overlap (K := Unit) J₁ J₂ (fun _ => d.port) (fun _ => t) p (fun _ => z)) ()
  zoomCocycle hf hg := zoom_comp hf hg
  zoomPort hf := zoom_portPlace hf
  collarCorrectionIsotopy hO hf hQ hin hzero hjet hR :=
    exists_correctionIsotopy hO hf hQ hin hzero hjet hR
  shellDiffeomorph := WholeCollarAttachment.attachment U sep collar hd hac hcb
  parametrizedHomeo :=
    WholeCollarAttachment.parametrized U sep collar hd hac hcb ports source R K inside clear
  geometricHomeo :=
    WholeCollarAttachment.geometric U sep collar hd hac hcb ports source R K inside clear
  preservesRetained := WholeCollarAttachment.retained_iff U sep collar hd hac hcb R inside
  preservesBanks := WholeCollarAttachment.banks_iff U sep collar hd hac hcb K clear

end FramedShellOperad

/-!
## Section 2: Serre-fibration & arity-comparison theorem (`FramedExteriorFibrationPackage`)
-/

section FramedExteriorFibration

open ExoticS4.Annular
open ExoticS4.Annular.ExteriorProductProfile
open ExoticS4.Annular.MeridionalCut
open ExoticS4.Annular.NormalFrameCollar
open ExoticS4.Annular.RelativeShellPresentation
open ExoticS4.Annular.SimultaneousPolarMotion

section ArityZeroAndStraightening

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1

variable {K N : Type} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ V₃ K} [IsManifold J ∞ N]
  {U : InteriorInputRegion J N} {ι : Type}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}

/-- In arity zero, the centre-jet map is a weak homotopy equivalence because
`positiveInputJetZero` is a homeomorphism (F l.385–398). -/
theorem isWeakHomotopyEquivalence_centerJetMap_zero
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) :
    (ExteriorProductProfile.centerJetMap (n := 0) (U := U) (disc := disc)
      (ambient := ambient) (coordinates := coordinates) frame hframe
      ).IsWeakHomotopyEquivalence :=
  (positiveInputJetZero (U := U.chamber) (disc := disc) (ambient := ambient)
    (coordinates := coordinates) frame hframe).isWeakHomotopyEquivalence

/-- In arity zero, the profile projection `q₀.inputs` is unconditionally a
Serre fibration: every cube homotopy lifts by keeping the framed exterior fixed
(F l.391–398). -/
theorem serreFibration_inputs_zero
    (q₀ : ExteriorProductProfile 0 U ι)
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι) :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (q₀.inputs (disc := disc) (ambient := ambient) source)) := by
  apply TopCat.mem_serreFibrations_iff.mpr
  intro m f H _
  exact ⟨f.comp ⟨Prod.snd, continuous_snd⟩,
    funext fun _ => Subtype.ext (funext fun i => i.elim0), fun _ => rfl⟩

/-- **Arity-zero collar comparison theorem** (F l.385–398): bridges
`EmptyInput` and `ExteriorArityComparison`. Both the positive Serre-fibration
hypothesis and the centre-jet weak-equivalence hypothesis are discharged
automatically in arity zero. -/
theorem zeroArity_collarComparison
    (q₀ : ExteriorProductProfile 0 U ι)
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin)
    {Z : Type} [TopologicalSpace Z]
    (p : C(Z, LinearInputConfiguration 0 U.chamber coordinates ambient))
    (hinf : TopCat.serreFibrations (_root_.TopCat.ofHom p))
    (collar : ∀ b : PositiveInputConfiguration 0 U.chamber disc ambient,
      C(q₀.Fiber source b, (_root_.TopCat.ofHom p).fiber
        (ExteriorProductProfile.centerJetMap (n := 0) (U := U) (disc := disc)
          (ambient := ambient) (coordinates := coordinates) frame hframe b)))
    (hcollar : ∀ b, (collar b).IsWeakHomotopyEquivalence)
    (W : PositiveInputConfiguration 0 U.chamber disc ambient →
      Opens (PositiveInputConfiguration 0 U.chamber disc ambient))
    (memW : ∀ b, b ∈ W b)
    (extend : ∀ b, C((q₀.inputs (disc := disc) (ambient := ambient) source) ⁻¹'
      (W b : Set (PositiveInputConfiguration 0 U.chamber disc ambient)), Z))
    (restrict : ∀ b (a : (q₀.inputs (disc := disc) (ambient := ambient) source) ⁻¹'
      (W b : Set (PositiveInputConfiguration 0 U.chamber disc ambient))),
      extend b a = (collar a.val.val.1 ⟨a.val.val.2, a.val.property⟩).val) :
    ∃ F : C(q₀.Exterior (disc := disc) (ambient := ambient) source, Z),
      p.comp F = (ExteriorProductProfile.centerJetMap (n := 0) (U := U) (disc := disc)
        (ambient := ambient) (coordinates := coordinates) frame hframe).comp
        (q₀.inputs (disc := disc) (ambient := ambient) source) ∧
      F.IsWeakHomotopyEquivalence ∧
      ∀ b (a : (q₀.inputs (disc := disc) (ambient := ambient) source) ⁻¹'
        (W b : Set (PositiveInputConfiguration 0 U.chamber disc ambient))),
        F a.val = extend b a :=
  q₀.assemble_collarComparisons source frame hframe p
    (serreFibration_inputs_zero q₀ source) hinf
    (isWeakHomotopyEquivalence_centerJetMap_zero (U := U) (disc := disc)
      (ambient := ambient) (coordinates := coordinates) frame hframe)
    collar hcollar W memW extend restrict

/-- In arity zero, forgetting the empty positive configuration yields a weak
homotopy equivalence onto the fixed-complement fibre (F l.385–398). -/
theorem isWeakHomotopyEquivalence_zeroExteriorComparison
    (q₀ : ExteriorProductProfile 0 U ι)
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)
    (b₀ : PositiveInputConfiguration 0 U.chamber disc ambient) :
    (q₀.zeroExteriorComparison source b₀).toContinuousMap.IsWeakHomotopyEquivalence :=
  (q₀.zeroExteriorComparison source b₀).isWeakHomotopyEquivalence

/-- Forgetting a clear positive radius over a center-clear metrizable base is a
weak homotopy equivalence (F l.386–398). -/
theorem isWeakHomotopyEquivalence_forgetRadius
    {B K' Y : Type*} [PseudoMetricSpace B] [TopologicalSpace K'] [CompactSpace K']
    [TopologicalSpace Y] (read : C((B × ℝ) × K', Y)) (cut : Set Y) (hc : IsClosed cut)
    (hcenter : ∀ b z, read ((b, 0), z) ∉ cut) :
    (MeridionalCut.forgetRadiusEquiv read cut hc hcenter).toFun.IsWeakHomotopyEquivalence :=
  (MeridionalCut.forgetRadiusEquiv read cut hc hcenter).isWeakHomotopyEquivalence

/-- Including product-germ neat graphs into endpoint-marked neat graphs is a
weak homotopy equivalence in the weak Whitney topology (F l.319–324, 391–393). -/
theorem isWeakHomotopyEquivalence_productGerm_inclusion (S : Set (Fin 2 → ℝ)) :
    (NormalFrameCollar.inclusionEquiv (S := S)).toFun.IsWeakHomotopyEquivalence :=
  (NormalFrameCollar.inclusionEquiv (S := S)).isWeakHomotopyEquivalence

end ArityZeroAndStraightening

/-- **Deliverable 2 — Serre-fibration & arity-comparison package**
(F l.315–324, 380–398). Combines:
- parametrized and geometric Serre fibrations over the Euclidean framed
  configuration space with held physical levels (`FramedConfigurationProjection`),
- supported parametrized input-motion ambient extension (`SupportedInputMotion`),
- arity-zero homeomorphism, sections, and Serre fibration (`EmptyInput`),
- cut-radius clearance and normal-frame straightening weak equivalences
  (`CutRadii`, `NormalFrameCollar`),
- global collar-comparison assembly (`ExteriorArityComparison`), and
- sharp path-lifting and relative-presentation obstructions
  (`CollarLifting`, `RelativeShellPresentation`). -/
structure FramedExteriorFibrationPackage
    {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (Fin 3)}
    {ι : Type*} (source : SourceCollars I M ι)
    (ports : ι → SimultaneousPolarMotion.Port n U)
    (R K : Set (EuclideanSpace ℝ (Fin 3)))
    (height : EuclideanSpace ℝ (Fin 3) → ℝ) (levels : Set ℝ) where
  /-- Parametrized marked exteriors form a Serre fibration over Euclidean framed
  configurations with all held physical levels fixed. -/
  parametrizedSerre :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (SimultaneousPolarMotion.configProjection
        (coordinates := coordinates) (ambient := ambient)
        source ports R K height levels))
  /-- Geometric quotient marked exteriors form a Serre fibration over Euclidean
  framed configurations with all held physical levels fixed. -/
  geometricSerre :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom
      (SimultaneousPolarMotion.geometricConfigProjection
        (coordinates := coordinates) (ambient := ambient)
        source ports R K height levels))
  /-- Normal-frame product-germ straightening is a weak homotopy equivalence
  for every angular patch `S`. -/
  straighteningWeakEquiv : ∀ (S : Set (Fin 2 → ℝ)),
    (NormalFrameCollar.inclusionEquiv (S := S)).toFun.IsWeakHomotopyEquivalence
  /-- Forgetting a clear positive cut radius is a weak homotopy equivalence. -/
  cutRadiusWeakEquiv :
    ∀ {B K' Y : Type} [PseudoMetricSpace B] [TopologicalSpace K'] [CompactSpace K']
      [TopologicalSpace Y] (read : C((B × ℝ) × K', Y)) (cut : Set Y)
      (hc : IsClosed cut) (hcenter : ∀ b z, read ((b, 0), z) ∉ cut),
      (MeridionalCut.forgetRadiusEquiv read cut hc hcenter).toFun.IsWeakHomotopyEquivalence
  /-- Sharp lifting necessity: Serre path lifting forces continuous endpoint
  motion along every input path starting under a realized exterior. -/
  pathLiftingNecessity :
    ∀ {V K' N H' M' ι' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [TopologicalSpace K'] {J' : ModelWithCorners ℝ V K'}
      [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N]
      [TopologicalSpace H'] {I' : ModelWithCorners ℝ ℝ H'}
      [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
      {m : ℕ} {U' : Set N}
      {disc : TauCeti.Manifold.Orientation (𝓡∂ 3)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
      {amb : TauCeti.Manifold.Orientation J' N (Fin 3)}
      {src : SourceCollars I' M' ι'}
      {pts : PositiveInputConfiguration m U' disc amb → TargetCollars J' N ι'}
      {b : PositiveInputConfiguration m U' disc amb},
      TopCat.serreFibrations (TopCat.ofHom (positiveInputs src pts)) →
      ∀ (a : PositiveFramedExterior src pts)
        (γ : Path (positiveInputs src pts a) b) (i : ι'),
        Continuous (fun t => (pts (γ t)).ray i 0)
  /-- Sharp non-Serre counterexample: unrestricted target collars with the same
  rays fail path lifting. -/
  nonSerreSameRays :
    ∀ {V K' N H' M' ι' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [TopologicalSpace K'] {J' : ModelWithCorners ℝ V K'}
      [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N]
      [TopologicalSpace H'] {I' : ModelWithCorners ℝ ℝ H'}
      [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
      {m : ℕ} {U' : Set N}
      {disc : TauCeti.Manifold.Orientation (𝓡∂ 3)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (Fin 3)}
      {amb : TauCeti.Manifold.Orientation J' N (Fin 3)}
      {src : SourceCollars I' M' ι'}
      {pts : PositiveInputConfiguration m U' disc amb → TargetCollars J' N ι'}
      {b : PositiveInputConfiguration m U' disc amb}
      (a : PositiveFramedExterior src pts),
      ι' → Path (positiveInputs src pts a) b → b ≠ a.val.1 →
      ∃ q : PositiveInputConfiguration m U' disc amb → TargetCollars J' N ι',
        q a.val.1 = pts a.val.1 ∧ (∀ x, (q x).ray = (pts x).ray) ∧
        ¬ TopCat.serreFibrations (TopCat.ofHom (positiveInputs src q))
  /-- Relative shell-presentation obstruction: retaining an auxiliary nullary-
  filled ball over the 3-disk is obstructed by Brouwer's no-retraction theorem. -/
  relativePresentationObstruction :
    ¬ ∃ P : RelativeShellPresentation.Ball → RelativeShellPresentation.Ports,
      Continuous (fun p => (P p).input) ∧
      Continuous (fun p => (P p).auxiliary) ∧
      ∀ u, P (RelativeShellPresentation.boundaryPoint u) =
        RelativeShellPresentation.boundaryPorts u

/-- Construct the unified `FramedExteriorFibrationPackage` unconditionally from
an open input chamber contained in `R` and avoiding the bank `K` and held
physical levels (F l.315–324, 380–398). -/
theorem mkFramedExteriorFibrationPackage
    {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (Fin 3)}
    {ι : Type*} (source : SourceCollars I M ι)
    (ports : ι → SimultaneousPolarMotion.Port n U)
    (R K : Set (EuclideanSpace ℝ (Fin 3)))
    (height : EuclideanSpace ℝ (Fin 3) → ℝ) (levels : Set ℝ)
    (hU : IsOpen U) (inside : U ⊆ R) (clear : Disjoint U K)
    (avoid : Disjoint U (height ⁻¹' levels)) :
    FramedExteriorFibrationPackage (coordinates := coordinates) (ambient := ambient)
      source ports R K height levels where
  parametrizedSerre :=
    SimultaneousPolarMotion.serreFibration_configProjection
      (coordinates := coordinates) (ambient := ambient)
      source ports R K height levels hU inside clear avoid
  geometricSerre :=
    SimultaneousPolarMotion.serreFibration_geometricConfigProjection
      (coordinates := coordinates) (ambient := ambient)
      source ports R K height levels hU inside clear avoid
  straighteningWeakEquiv := isWeakHomotopyEquivalence_productGerm_inclusion
  cutRadiusWeakEquiv read cut hc hcenter :=
    isWeakHomotopyEquivalence_forgetRadius read cut hc hcenter
  pathLiftingNecessity hp a γ i := continuous_ray_zero_along_path_of_serre hp a γ i
  nonSerreSameRays a i γ hb := exists_nonSerre_same_rays a i γ hb
  relativePresentationObstruction := RelativeShellPresentation.no_relative_ports

/-- Supported parametrized extension of jointly smooth input motions on compact
parameters and compact input supports, restated at the Paper F §1–2 assembly
layer (F l.391–398). -/
theorem supportedParametrizedInputMotion
    {E F G H J K P M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [CompleteSpace G]
    [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace K]
    {IP : ModelWithCorners ℝ E H} {IM : ModelWithCorners ℝ F J} {IN : ModelWithCorners ℝ G K}
    [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
    [TopologicalSpace M] [ChartedSpace J M]
    [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [SigmaCompactSpace N]
    [IP.Boundaryless] [IM.Boundaryless] [IN.Boundaryless]
    [IsManifold IP ∞ P] [IsManifold IM ∞ M] [IsManifold IN ∞ N]
    {g : ℝ → P → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod (IP.prod IM)) IN ∞ fun z : ℝ × (P × M) =>
      g z.1 z.2.1 z.2.2)
    (hslice : ∀ t p, IsSmoothEmbedding IM IN ∞ (g t p))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G)
    {Q : Set P} {A : Set M} (hQ : IsCompact Q) (hA : IsCompact A)
    {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ t ≤ a, ∀ p ∈ Q, ∀ x ∈ A, g t p x = g a p x)
    (hb : ∀ t, b ≤ t → ∀ p ∈ Q, ∀ x ∈ A, g t p x = g b p x)
    {U : Set N} (hU : IsOpen U) (hclear : ∀ t, ∀ p ∈ Q, ∀ x ∈ A, g t p x ∈ U) :
    ∃ (Φ : P → ℝ → N ≃ₘ⟮IN, IN⟯ N) (L : Set N), IsCompact L ∧ L ⊆ U ∧
      (ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
        fun z : P × ℝ × N => Φ z.1 z.2.1 z.2.2) ∧
      (ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
        fun z : P × ℝ × N => (Φ z.1 z.2.1).symm z.2.2) ∧
      (Continuous fun z : P × ℝ => (Φ z.1 z.2).toContMDiffMap) ∧
      (Continuous fun z : P × ℝ => (Φ z.1 z.2).symm.toContMDiffMap) ∧
      (∀ p y, Φ p a y = y) ∧
      (∀ p t, ∀ y ∉ L, Φ p t y = y) ∧
      ∀ p ∈ Q, ∀ t, ∀ x ∈ A, Φ p t (g a p x) = g t p x :=
  exists_supportedParametrizedInputMotion hg hslice hdim hQ hA hab ha hb hU hclear

end FramedExteriorFibration

/-!
## Section 3: Simplicial substitution levels & cubical aperture action (`ApertureChainResolution`)
-/

section ApertureChainResolutionSection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicTopology
open ExoticS4.Annular.MeridionalCut
open ExoticS4.Annular.MeridionalCut.MovingCover
open ExoticS4.Annular.ExteriorChart

section SimplicialLevels

variable (k : Type) [CommRing k]

/-- Functorial identity law for shared-cut transport on simplicial string
resolutions (F l.339–352, 421–430). -/
theorem stringTransport_id (X : SimplicialObject TopCat.{0}) (U : ℝ → Opens (X _⦋0⦌)) :
    stringTransport k (𝟙 X) (fun _ => mapsTo_id _) = 𝟙 (stringResolution X U k) :=
  NatTrans.ext (funext fun n => cechTotalMap_id (stringOpen X U n) (ModuleCat.of k k))

/-- Functorial composition law for shared-cut transport along composable
morphisms of simplicial spaces of substitution strings (F l.354–368, 421–430). -/
theorem stringTransport_comp
    {X Y Z : SimplicialObject TopCat.{0}}
    {U : ℝ → Opens (X _⦋0⦌)} {V : ℝ → Opens (Y _⦋0⦌)} {W : ℝ → Opens (Z _⦋0⦌)}
    (f : X ⟶ Y) (hf : ∀ t, MapsTo (f.app (op ⦋0⦌)) (U t) (V t))
    (g : Y ⟶ Z) (hg : ∀ t, MapsTo (g.app (op ⦋0⦌)) (V t) (W t)) :
    stringTransport k f hf ≫ stringTransport k g hg =
      stringTransport k (f ≫ g) (fun t => (hg t).comp (hf t)) :=
  NatTrans.ext (funext fun n =>
    (cechTotalMap_comp (stringOpen X U n) (stringOpen Y V n) (f.app n)
      (mapsTo_stringOpen_of_naturality f hf n) (ModuleCat.of k k) (stringOpen Z W n) (g.app n)
      (mapsTo_stringOpen_of_naturality g hg n)).symm)

/-- **2-out-of-3 quasi-isomorphism transfer for simplicial string transport**
(F l.339–352, 405–430): when both `(X, U)` and `(Y, V)` are covered by shared
levels in every string degree, totalized `stringTransport` is a quasi-isomorphism
if and only if the induced totalized map on ordinary singular chains is a
quasi-isomorphism. -/
theorem quasiIso_total_stringTransport_iff
    {X Y : SimplicialObject TopCat.{0}}
    {U : ℝ → Opens (X _⦋0⦌)} {V : ℝ → Opens (Y _⦋0⦌)}
    (front : X ⟶ Y) (hf : ∀ t, MapsTo (front.app (op ⦋0⦌)) (U t) (V t))
    (hX : ∀ n (x : X.obj n), ∃ t, x ∈ stringOpen X U n t)
    (hY : ∀ n (y : Y.obj n), ∃ t, y ∈ stringOpen Y V n t) :
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (stringTransport k front hf))
      (ComplexShape.down ℕ)) ↔
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map
        (Functor.whiskerRight front
          ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k))))
      (ComplexShape.down ℕ)) := by
  have : QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (stringAugmentation X U k))
      (ComplexShape.down ℕ)) :=
    quasiIso_total_stringAugmentation X U k hX
  have : QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map (stringAugmentation Y V k))
      (ComplexShape.down ℕ)) :=
    quasiIso_total_stringAugmentation Y V k hY
  have hsq :
      HomologicalComplex₂.total.map
          ((alternatingFaceMapComplex _).map (stringTransport k front hf))
          (ComplexShape.down ℕ) ≫
        HomologicalComplex₂.total.map
          ((alternatingFaceMapComplex _).map (stringAugmentation Y V k))
          (ComplexShape.down ℕ) =
      HomologicalComplex₂.total.map
          ((alternatingFaceMapComplex _).map (stringAugmentation X U k))
          (ComplexShape.down ℕ) ≫
        HomologicalComplex₂.total.map
          ((alternatingFaceMapComplex _).map
            (Functor.whiskerRight front
              ((singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k))))
          (ComplexShape.down ℕ) := by
    rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      stringTransport_augmentation]
  rw [← quasiIso_iff_comp_right _ (HomologicalComplex₂.total.map
        ((alternatingFaceMapComplex _).map (stringAugmentation Y V k))
        (ComplexShape.down ℕ)),
      hsq,
      quasiIso_iff_comp_left (HomologicalComplex₂.total.map
        ((alternatingFaceMapComplex _).map (stringAugmentation X U k))
        (ComplexShape.down ℕ)) _]

end SimplicialLevels

section MovingCoverAction

variable {k P W : Type} [CommRing k] [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [TopologicalSpace W] [T2Space W] (T : ThomModel)
  (E E' E'' : MovingCover P W) {A B C : GComplex k}

/-- Self-recutting of a moving aperture family is the identity isomorphism of
simplicial sets (F l.354–368). -/
theorem chartIso_refl : (E.chartIso T E).hom = 𝟙 (patchFamilies T E.track) := by
  simp [MovingCover.chartIso]

/-- Cocycle composition law for simplicial moving-cover recutting across three
aperture covers (F l.354–368). -/
theorem chartIso_trans :
    (E.chartIso T E').hom ≫ (E'.chartIso T E'').hom = (E.chartIso T E'').hom := by
  simp [MovingCover.chartIso, Category.assoc]

/-- Identity law for `MovingCover.onChains`: applying the identity foam operator
with no change of moving cover is the identity on singular chains (F l.354–368). -/
theorem onChains_id :
    onChains (A := A) (B := A) T E E LinearMap.id =
      𝟙 ((coefficientFunctor (k := k) (patchFamilies T E.track)).obj
        (ModuleCat.of k A.V)) := by
  rw [onChains, chartIso_refl]
  change ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k A.V)).map
      (𝟙 (patchFamilies T E.track)) ≫
    (coefficientFunctor (k := k) (patchFamilies T E.track)).map (𝟙 (ModuleCat.of k A.V)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- Functorial composition law for `MovingCover.onChains`: simultaneously
recutting `E → E' → E''` and composing foam operators `u : A.V → B.V` and
`v : B.V → C.V` equals direct recutting `E → E''` with `v ∘ u` (F l.354–368). -/
theorem onChains_comp (u : A.V →ₗ[k] B.V) (v : B.V →ₗ[k] C.V) :
    onChains (A := A) (B := B) T E E' u ≫ onChains (A := B) (B := C) T E' E'' v =
      onChains (A := A) (B := C) T E E'' (v.comp u) := by
  let F := SSet.chainComplexFunctor (ModuleCat.{0} k)
  let p₁ := (E.chartIso T E').hom
  let p₂ := (E'.chartIso T E'').hom
  have hnat :
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom u) ≫
        SSet.chainComplexMap p₂ (ModuleCat.of k B.V) =
      SSet.chainComplexMap p₂ (ModuleCat.of k A.V) ≫
        (coefficientFunctor (k := k) (patchFamilies T E''.track)).map (ModuleCat.ofHom u) :=
    ((F.map (ModuleCat.ofHom u)).naturality p₂).symm
  dsimp only [onChains]
  rw [Category.assoc, ← Category.assoc ((coefficientFunctor _).map (ModuleCat.ofHom u)),
    hnat, ← Category.assoc, ← Category.assoc (SSet.chainComplexMap p₁ _)]
  have hcomp :
      SSet.chainComplexMap p₁ (ModuleCat.of k A.V) ≫
        SSet.chainComplexMap p₂ (ModuleCat.of k A.V) =
      SSet.chainComplexMap (p₁ ≫ p₂) (ModuleCat.of k A.V) :=
    (CategoryTheory.Functor.map_comp
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k A.V)) p₁ p₂).symm
  rw [hcomp, chartIso_trans, Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

/-- Zero-cell Stokes equation: a genuine dg chain map `f : GComplex.Hom A B`
commutes strictly with the foam differential on the full singular chain complex
of moving aperture families (F l.354–368). -/
theorem onChains_point_stokes (f : GComplex.Hom A B) :
    onChains (A := A) (B := B) T E E' f.f ≫
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom B.d) =
    (coefficientFunctor (k := k) (patchFamilies T E.track)).map (ModuleCat.ofHom A.d) ≫
      onChains (A := A) (B := B) T E E' f.f := by
  have h := onChains_stokes (T := T) (E := E) (E' := E') (Cell.point f)
  have hzero : ModuleCat.ofHom (0 : A.V →ₗ[k] B.V) = 0 := rfl
  simpa only [Cell.point, pow_zero, one_zsmul, onChains, hzero,
    CategoryTheory.Functor.map_zero, Limits.comp_zero, zero_add] using h

/-- **One-cell interval Stokes equation on singular chains of moving covers**
(F l.354–368, 578–586): inserting a chart deformation retract `r` between `f`
and `g` produces an explicit cubical chain homotopy on the entire singular chain
complex between direct composition `g ∘ f` and retracted composition
`(g ∘ r.embed) ∘ (r.project ∘ f)`. -/
theorem onChains_interval_stokes {D : GComplex k}
    (f : GComplex.Hom A B) (g : GComplex.Hom B C) (r : GComplex.DeformationRetract B D) :
    let h := ((Cell.point f).interval r).post g
    onChains (A := A) (B := C) T E E' h.op ≫
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom C.d) +
      (coefficientFunctor (k := k) (patchFamilies T E.track)).map (ModuleCat.ofHom A.d) ≫
        onChains (A := A) (B := C) T E E' h.op =
    onChains (A := A) (B := C) T E E' (g.comp f).f -
      onChains (A := A) (B := C) T E E' ((g.comp r.embed).comp (r.project.comp f)).f := by
  intro h
  have hst := onChains_stokes (T := T) (E := E) (E' := E') h
  have hbd : h.boundary = (g.comp f).f - ((g.comp r.embed).comp (r.project.comp f)).f := by
    ext x
    simp [h, Cell.post, Cell.interval, Cell.point, GComplex.Hom.comp]
  have honSub :
      onChains (A := A) (B := C) T E E' h.boundary =
      onChains (A := A) (B := C) T E E' (g.comp f).f -
        onChains (A := A) (B := C) T E E' ((g.comp r.embed).comp (r.project.comp f)).f := by
    rw [hbd]
    dsimp only [onChains]
    have hmap : ModuleCat.ofHom ((g.comp f).f - ((g.comp r.embed).comp (r.project.comp f)).f) =
        ModuleCat.ofHom (g.comp f).f -
          ModuleCat.ofHom ((g.comp r.embed).comp (r.project.comp f)).f := rfl
    rw [hmap, CategoryTheory.Functor.map_sub, Preadditive.comp_sub]
  rw [honSub, pow_one, neg_one_zsmul] at hst
  rw [hst]
  abel

/-- Promote a closed negative-degree coherence obstruction filler from
`ExteriorChart.fill_negative` to an explicit `(n + 1)`-cell (F l.1334–1340,
1372–1383). -/
def negativeFillerCell {A₀ B₀ : GComplex k}
    (a : GComplex.DeformationRetract A A₀) (b : GComplex.DeformationRetract B B₀)
    (v : A.V →ₗ[k] B.V) {n : ℕ} (pos : 0 < n)
    (src : ∀ h q : ℤ, h ≠ 0 → A₀.deg h q = ⊥)
    (dst : ∀ h q : ℤ, h ≠ 0 → B₀.deg h q = ⊥)
    (degree : ∀ {h q x}, x ∈ A.deg h q → v x ∈ B.deg (h - n) q)
    (closed : ∀ x, B.d (v x) = ((-1 : ℤ) ^ n) • v (A.d x)) :
    Cell A B (n + 1) where
  op := filler a b v n
  boundary := v
  degree := (fill_negative a b v pos src dst degree closed).1
  stokes x := by
    have hf := (fill_negative a b v pos src dst degree closed).2 x
    rw [pow_succ, mul_neg_one, neg_zsmul]
    exact eq_add_of_sub_eq (by simpa [sub_neg_eq_add] using hf)

/-- Every closed negative-degree coherence obstruction between reduced degree-0
models bounds via `onChains_stokes` on the full singular chain complex of
moving aperture families (F l.354–368, 1334–1340, 1372–1383). -/
theorem onChains_negativeFiller_stokes {A₀ B₀ : GComplex k}
    (a : GComplex.DeformationRetract A A₀) (b : GComplex.DeformationRetract B B₀)
    (v : A.V →ₗ[k] B.V) {n : ℕ} (pos : 0 < n)
    (src : ∀ h q : ℤ, h ≠ 0 → A₀.deg h q = ⊥)
    (dst : ∀ h q : ℤ, h ≠ 0 → B₀.deg h q = ⊥)
    (degree : ∀ {h q x}, x ∈ A.deg h q → v x ∈ B.deg (h - n) q)
    (closed : ∀ x, B.d (v x) = ((-1 : ℤ) ^ n) • v (A.d x)) :
    let K := filler a b v n
    onChains (A := A) (B := B) T E E' K ≫
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom B.d) =
    onChains (A := A) (B := B) T E E' v +
      ((-1 : ℤ) ^ (n + 1)) • ((coefficientFunctor (k := k) (patchFamilies T E.track)).map
        (ModuleCat.ofHom A.d) ≫ onChains (A := A) (B := B) T E E' K) :=
  onChains_stokes (T := T) (E := E) (E' := E')
    (negativeFillerCell a b v pos src dst degree closed)

end MovingCoverAction

/-- **Deliverable 3 — Simplicial substitution-level resolution and cubical
aperture action package** (F l.339–368, 399–430). Unifies:
- `SubstitutionLevels` (`stringResolution`, `stringAugmentation`,
  `quasiIso_total_stringAugmentation`, `quasiIso_total_chartStrings`,
  `no_cap_invariant_center_selector`), and
- `MovingApertureAction` (`onChains`, `onChains_id`, `onChains_comp`,
  `onChains_stokes`, `onChains_point_stokes`, `onChains_interval_stokes`). -/
structure ApertureChainResolution
    (k : Type) [CommRing k]
    (X : SimplicialObject TopCat.{0}) (U : ℝ → Opens (X _⦋0⦌))
    {P W : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace W] [T2Space W] (T : ThomModel)
    (E E' : MovingCover P W) where
  /-- Simplicial Čech–singular resolution of substitution strings. -/
  resolution : SimplicialObject (ChainComplex (ModuleCat k) ℕ)
  /-- Augmentation forgetting meridional cuts on every string degree. -/
  augmentation : resolution ⟶
    X ⋙ (singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
  /-- Totalized augmentation is a quasi-isomorphism whenever shared cuts cover
  every string degree. -/
  totalAugmentationQuasiIso :
    QuasiIso (HomologicalComplex₂.total.map
      ((alternatingFaceMapComplex _).map augmentation) (ComplexShape.down ℕ))
  /-- Smooth compact-strand chart string resolutions are quasi-isomorphic to
  ordinary singular chains inside any nonempty open collar interval. -/
  chartStringsQuasiIso :
    ∀ {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
      {ι ν : Type} [Finite ι] [Finite ν]
      {K : ι → Set ℝ} {height : ι → P₀ × ℝ → ℝ} {center : ν → P₀ → ℝ} {J : Set ℝ}
      (hK : ∀ i, IsCompact (K i)) (hh : ∀ i, ContDiff ℝ ∞ (height i))
      (hc : ∀ j, Continuous (center j))
      (read : X _⦋0⦌ ⟶ TopCat.of P₀), IsOpen J → J.Nonempty →
      QuasiIso (HomologicalComplex₂.total.map ((alternatingFaceMapComplex _).map
        (stringAugmentation X (restrictLevels (chartStageOpen X hK hh hc read) J) k))
        (ComplexShape.down ℕ))
  /-- Obstruction showing why simplicial shared-level covers are required: no
  single cap-invariant cut selector can avoid every input center. -/
  noCapInvariantSelector : ∀ J : Set ℝ,
    ¬ ∃ (emptyCut : J) (oneCut : J → J),
      (∀ c, oneCut c ≠ c) ∧ ∀ c, oneCut c = emptyCut
  /-- Transported cubical Stokes equation on singular chains of moving covers. -/
  cubicalStokes : ∀ {A B : GComplex k} {n : ℕ} (t : Cell A B n),
    onChains (A := A) (B := B) T E E' t.op ≫
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom B.d) =
    onChains (A := A) (B := B) T E E' t.boundary +
      ((-1 : ℤ) ^ n) • ((coefficientFunctor (k := k) (patchFamilies T E.track)).map
        (ModuleCat.ofHom A.d) ≫ onChains (A := A) (B := B) T E E' t.op)
  /-- Strict functorial composition of moving-cover chain operators across three
  aperture covers. -/
  chainComp : ∀ {A B C : GComplex k} (E'' : MovingCover P W)
    (u : A.V →ₗ[k] B.V) (v : B.V →ₗ[k] C.V),
    onChains (A := A) (B := B) T E E' u ≫ onChains (A := B) (B := C) T E' E'' v =
      onChains (A := A) (B := C) T E E'' (v.comp u)

/-- Construct the unified `ApertureChainResolution` unconditionally from any
shared-cut covered simplicial string space and pair of moving covers
(F l.339–368, 399–430). -/
def mkApertureChainResolution
    (k : Type) [CommRing k]
    (X : SimplicialObject TopCat.{0}) (U : ℝ → Opens (X _⦋0⦌))
    (hc : ∀ n (x : X.obj n), ∃ t, x ∈ stringOpen X U n t)
    {P W : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace W] [T2Space W] (T : ThomModel)
    (E E' : MovingCover P W) :
    ApertureChainResolution k X U T E E' where
  resolution := stringResolution X U k
  augmentation := stringAugmentation X U k
  totalAugmentationQuasiIso := quasiIso_total_stringAugmentation X U k hc
  chartStringsQuasiIso hK hh hct read hJ hne :=
    quasiIso_total_chartStrings X k hK hh hct read hJ hne
  noCapInvariantSelector := no_cap_invariant_center_selector
  cubicalStokes t := onChains_stokes (T := T) (E := E) (E' := E') t
  chainComp E'' u v := onChains_comp T E E' E'' u v

end ApertureChainResolutionSection

/-!
## Section 4: Exterior merger cone & cone-filling evaluation (`ConeFillingBridge`)
-/

section ConeFillingBridgeSection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ExoticS4.GComplex
open ExoticS4.Annular.ExteriorChart
open ExoticS4.Annular.ExteriorChart.Merger
open ExoticS4.Strict.Trace.ConeBlocks
open ExoticS4.Gl2

section MergerCone

variable {k : Type} [CommRing k] {A B F : GComplex k} (fold : GComplex.Hom A B)

/-- The merger flag deformation retract induces a cohomology isomorphism onto
the joint complex `B` without inverting `fold` (F l.354–368, 567–576). -/
theorem merger_retract_quasiIso : (Merger.retract fold).project.QuasiIso :=
  (Merger.retract fold).project_quasiIso

/-- Restricting a merger-flag realization `Merger.realize` along the joint
vertex embedding recovers `joint` strictly as a dg morphism (F l.354–368). -/
theorem merger_realize_comp_embed (split : GComplex.Hom A F) (joint : GComplex.Hom B F)
    (H : A.V →ₗ[k] F.V) (degree : ∀ {h q x}, x ∈ A.deg h q → H x ∈ F.deg (h - 1) q)
    (edge : ∀ x, F.d (H x) + H (A.d x) = split.f x - joint.f (fold.f x)) :
    (Merger.realize fold split joint H degree edge).comp (Merger.retract fold).embed = joint := by
  ext b
  change H 0 + (split.f 0 + joint.f b) = joint.f b
  simp

/-- **Explicit chain homotopy for merger realization** (F l.354–368, 567–576):
on every chain `z = (x, a, b)` of `Merger.flag fold`, the realization
`Merger.realize` differs from `joint ∘ (Merger.retract fold).project` by the
commutator of the homotopy `z ↦ H z.2.1`. -/
theorem merger_realize_homotopic_joint (split : GComplex.Hom A F) (joint : GComplex.Hom B F)
    (H : A.V →ₗ[k] F.V) (degree : ∀ {h q x}, x ∈ A.deg h q → H x ∈ F.deg (h - 1) q)
    (edge : ∀ x, F.d (H x) + H (A.d x) = split.f x - joint.f (fold.f x))
    (z : (Merger.flag fold).V) :
    (Merger.realize fold split joint H degree edge).f z -
      (joint.comp (Merger.retract fold).project).f z =
    F.d (H z.2.1) + H (((Merger.flag fold).d z).2.1) := by
  rcases z with ⟨x, a, b⟩
  change H x + (split.f a + joint.f b) - joint.f (fold.f a + b) =
    F.d (H a) + H (((Merger.flag fold).d (x, a, b)).2.1)
  rw [Merger.differential, map_add, map_add]
  have he : F.d (H a) + (H x + H (A.d a)) = H x + (F.d (H a) + H (A.d a)) := by abel
  rw [he, edge a]
  abel

/-- On cohomology, evaluating a merger flag via `Merger.realize` equals
projecting to the joint vertex and applying `joint.mapH` (F l.354–368). -/
theorem merger_realize_mapH_eq (split : GComplex.Hom A F) (joint : GComplex.Hom B F)
    (H : A.V →ₗ[k] F.V) (degree : ∀ {h q x}, x ∈ A.deg h q → H x ∈ F.deg (h - 1) q)
    (edge : ∀ x, F.d (H x) + H (A.d x) = split.f x - joint.f (fold.f x))
    (ξ : (Merger.flag fold).H) :
    (Merger.realize fold split joint H degree edge).mapH ξ =
      joint.mapH ((Merger.retract fold).project.mapH ξ) := by
  obtain ⟨z, hz, rfl⟩ := (Merger.flag fold).exists_cls ξ
  rw [(Merger.realize fold split joint H degree edge).mapH_cls,
    (Merger.retract fold).project.mapH_cls, joint.mapH_cls]
  apply F.cls_eq_of_sub_eq_d
    ((Merger.realize fold split joint H degree edge).map_closed hz)
    (joint.map_closed ((Merger.retract fold).project.map_closed hz))
    (H z.2.1)
  have hh := (merger_realize_homotopic_joint fold split joint H degree edge z).symm
  simpa only [hz, Prod.snd_zero, Prod.fst_zero, map_zero, add_zero, GComplex.Hom.comp,
    LinearMap.comp_apply] using hh

/-- A split-vertex cycle in the kernel of `fold` is exact in `Merger.flag fold`
and therefore represents the zero class in merger cohomology (F l.354–368,
498–505). -/
theorem merger_collision_cls_eq_zero (a : A.V) (ha : A.d a = 0) (hfold : fold.f a = 0) :
    (Merger.flag fold).cls ((0 : A.V), a, (0 : B.V))
      (by simp [ha]) = 0 := by
  rw [(Merger.flag fold).cls_eq_zero_iff_exists]
  refine ⟨(a, 0, 0), ?_⟩
  have hc := Merger.collision_edge fold a hfold
  simpa only [ha, show ((0 : A.V), (0 : A.V), (0 : B.V)) = 0 from rfl, add_zero] using hc

end MergerCone

section ConeEvaluation

variable {k : Type} [CommRing k] {C : DGCat k} {S Y K W : C.Obj}
  (B : Strict.Trace.ConeBlocks S Y K)

/-- Explicit cone-cycle witness constructor: given a closed source chain `u` and
a target primitive `v` for `B.arrow ∘ u`, the block chain `B.blockChain u (-v)`
is closed in `C.Hom W K` and projects strictly to `u` (F l.569–586). -/
theorem cone_blockChain_cycle_of_primitive
    {u : (C.Hom W S).V} (hu : (C.Hom W S).d u = 0)
    {v : (C.Hom W Y).V} (hv : (C.Hom W Y).d v = C.compL W S Y B.arrow u) :
    (C.Hom W K).d (B.blockChain u (-v)) = 0 ∧
      C.compL W K S B.projX (B.blockChain u (-v)) = u :=
  ⟨(B.d_blockChain u (-v)).trans (by
      simp only [hu, map_neg, hv, add_neg_cancel, Strict.Trace.ConeBlocks.blockChain,
        map_zero, add_zero]),
    B.project_blockChain u (-v)⟩

end ConeEvaluation

/-- **Deliverable 4 — Exterior merger cone & cone-filling bridge**
(F l.354–368, 561–586, 1196–1201; X l.1752–1760). Unifies:
- `ExteriorMergerCone` (`Merger.flag`, `Merger.retract`,
  `merger_retract_quasiIso`, `merger_realize_comp_embed`,
  `merger_realize_mapH_eq`, `Merger.finite_reductions`,
  `merger_collision_cls_eq_zero`), and
- `ConeFillingEvaluation` (`exists_cycle_over_iff`, `lifts_identity_iff`,
  `no_cycle_over_single_identity`, `placed_identity_vanishes`,
  `reduced_matching_no_cycle_over_identity`). -/
structure ConeFillingBridge
    {k : Type} [CommRing k] {A B : GComplex k} (fold : GComplex.Hom A B)
    {C : DGCat k} {S Y K : C.Obj} (blk : Strict.Trace.ConeBlocks S Y K) where
  /-- The merger flag deformation retract onto the joint complex `B`. -/
  mergerRetract : GComplex.DeformationRetract (Merger.flag fold) B
  /-- The merger projection induces a cohomology isomorphism onto `B`. -/
  mergerQuasiIso : mergerRetract.project.QuasiIso
  /-- Both source-flag and target-foam components vanish after one cut step. -/
  finiteReductions : ∀ (z : (Merger.flag fold).V) (b : B.V),
    let R := (cone mergerRetract.project).cutRemainder (projectionStep mergerRetract)
    R (z, 0) = 0 ∧ R (0, b) = 0
  /-- Split-vertex kernel cycles represent zero in merger cohomology. -/
  collisionExact : ∀ (a : A.V) (ha : A.d a = 0), fold.f a = 0 →
    (Merger.flag fold).cls ((0 : A.V), a, (0 : B.V))
      (by simp [ha]) = 0
  /-- General cone-filling criterion: a source cohomology class lifts to a
  closed cone chain iff the attaching arrow annihilates it in cohomology. -/
  cycleOverIff : ∀ {W : C.Obj} (ξ : (C.Hom W S).H),
    (∃ (z : (C.Hom W K).V) (hz : (C.Hom W K).d z = 0),
      (C.Hom W S).cls _ (blk.closed_project hz) = ξ) ↔
    (C.comp W S Y).mapH₂ ((C.Hom S Y).cls blk.arrow blk.d_arrow) ξ = 0
  /-- Identity-lifting criterion: the shifted-source identity lifts to a closed
  cone chain iff the attaching arrow is nullhomologous. -/
  liftsIdentityIff :
    (∃ (z : (C.Hom S K).V) (hz : (C.Hom S K).d z = 0),
      (C.Hom S S).cls _ (blk.closed_project hz) = (C.Hom S S).cls _ (C.id_closed S)) ↔
    (C.Hom S Y).cls blk.arrow blk.d_arrow = 0
  /-- No closed cone chain lifts the shifted identity of a single web in
  `FoamCat`. -/
  singleIdentityObstruction :
    ∀ {R U : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)] [Nontrivial R]
      {P : Pigments R} (Z : Tangle.FoamCat P k U) (n : ℤ),
      let K₀ := Tangle.Cx.single Z n
      let F₀ := (fun _ : Unit => K₀)
      let D₀ := Tangle.FoamCat.dgCatOn (Tangle.FoamCat.coneFamily F₀ (a := ()) (b := ()) (𝟙 K₀))
      let s₀ : Unit ⊕ Tangle.FoamCat.ConeExtension :=
        Sum.inr Tangle.FoamCat.ConeExtension.shiftedSource
      let B₀ := Tangle.FoamCat.coneBlocks F₀ (a := ()) (b := ()) (𝟙 K₀)
      ¬ ∃ (z : (D₀.Hom s₀ (.inr .cone)).V) (hz : (D₀.Hom s₀ (.inr .cone)).d z = 0),
        (D₀.Hom s₀ s₀).cls _ (B₀.closed_project hz) =
          (D₀.Hom s₀ s₀).cls (D₀.id s₀) (D₀.id_closed s₀)
  /-- In the undeformed reduced disk of any matching over a field `k₀` with
  transcendental `P.teeVal`, no closed cone chain lifts the shifted identity. -/
  reducedMatchingObstruction :
    ∀ {k₀ R : Type} [Field k₀] [CommRing R] [Algebra k₀ R] [Invertible (2 : R)]
      {P : Pigments R} {m : ℕ} (_hT : Transcendental k₀ P.teeVal)
      (r a : ExoticS4.Matching m),
      let arc := ExoticS4.Matching.toArc P k₀ r a
      let K₀ := Tangle.MatchingModel.matchingCx P arc
      let D₀ := Tangle.FoamCat.coneFamily (fun _ : Unit => K₀) (a := ()) (b := ()) (𝟙 K₀)
      let E₀ := Tangle.FoamCat.Reduced.dgCatOn D₀
      let s₀ : Unit ⊕ Tangle.FoamCat.ConeExtension :=
        Sum.inr Tangle.FoamCat.ConeExtension.shiftedSource
      let G₀ := Tangle.FoamCat.reduceFamily D₀
      let B₀ := Tangle.FoamCat.mapConeBlocks G₀
        (Tangle.FoamCat.coneBlocks (fun _ : Unit => K₀) (a := ()) (b := ()) (𝟙 K₀))
      ¬ ∃ (z : (E₀.Hom s₀ (.inr .cone)).V) (hz : (E₀.Hom _ _).d z = 0),
        (E₀.Hom _ _).cls _ (B₀.closed_project hz) = (E₀.Hom _ _).cls _ (E₀.id_closed s₀)

/-- Construct the unified `ConeFillingBridge` unconditionally for any merger
fold and any DG cone block system (F l.354–368, 561–586). -/
def mkConeFillingBridge
    {k : Type} [CommRing k] {A B : GComplex k} (fold : GComplex.Hom A B)
    {C : DGCat k} {S Y K : C.Obj} (blk : Strict.Trace.ConeBlocks S Y K) :
    ConeFillingBridge fold blk where
  mergerRetract := Merger.retract fold
  mergerQuasiIso := merger_retract_quasiIso fold
  finiteReductions := Merger.finite_reductions fold
  collisionExact := merger_collision_cls_eq_zero fold
  cycleOverIff ξ := blk.exists_cycle_over_iff ξ
  liftsIdentityIff := blk.lifts_identity_iff
  singleIdentityObstruction Z n :=
    ExoticS4.Annular.PlanarStack.no_cycle_over_single_identity Z n
  reducedMatchingObstruction hT r a :=
    ExoticS4.Gl2.Annular.reduced_matching_no_cycle_over_identity hT r a

end ConeFillingBridgeSection

/-!
## Section 5: Master Paper F §1–2 assembly (`FramedCollarOperadPaperFAssembly`)
-/

section MasterAssembly

open ExoticS4.Annular
open ExoticS4.Annular.FramedShellScreens
open ExoticS4.Annular.MeridionalCut
open ExoticS4.Annular.SimultaneousPolarMotion
open ExoticS4.Annular.WholeCollarAttachment

/-- **Master Paper F §1–2 assembly** (F l.313–398, 561–576;
`ExoticS4/Lib/Gluing/Theory.lean:601`): bundles all four geometric-homological
pillars of the framed-collar operad architecture into one record:
1. `shellOperad : FramedShellOperadPackage`
2. `fibration : FramedExteriorFibrationPackage`
3. `apertureResolution : ApertureChainResolution`
4. `coneFilling : ConeFillingBridge` -/
structure FramedCollarOperadPaperFAssembly
    {I V L : Type*} (T : Tree I V L) (Site : V → Type*)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Corner T Site E)
    {VV HH Z : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    [TopologicalSpace HH] [TopologicalSpace Z] [T2Space Z] [ChartedSpace HH Z]
    {J : ModelWithCorners ℝ VV HH} [IsManifold J ∞ Z]
    {n : ℕ} (U : Fin n → Opens Z)
    (collar : ∀ i, (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≃ₘ⟮ModelWithCorners.prod 𝓘(ℝ) (𝓡 2), J⟯ U i)
    (a d' : Fin n → ℝ)
    {ι : Type*} (ports : ι → WholeCollarAttachment.Port U J)
    {LL M : Type*} [TopologicalSpace LL] {IM : ModelWithCorners ℝ ℝ LL}
    [TopologicalSpace M] [ChartedSpace LL M] [IsManifold IM ∞ M]
    (source : SourceCollars IM M ι) (R K : Set Z)
    {H₂ : Type*} {M₂ : Type} [TopologicalSpace H₂] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {I₂ : ModelWithCorners ℝ ℝ H₂} [IsManifold I₂ ∞ M₂]
    {n₂ : ℕ} {U₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (Fin 3)}
    {ι₂ : Type*} (source₂ : SourceCollars I₂ M₂ ι₂)
    (ports₂ : ι₂ → SimultaneousPolarMotion.Port n₂ U₂)
    (R₂ K₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (height : EuclideanSpace ℝ (Fin 3) → ℝ) (levels : Set ℝ)
    (k : Type) [CommRing k]
    (X : SimplicialObject TopCat.{0}) (U₃ : ℝ → Opens (X _⦋0⦌))
    {P₃ W₃ : Type} [TopologicalSpace P₃] [CompactSpace P₃] [T2Space P₃]
    [TopologicalSpace W₃] [T2Space W₃] (TM : ThomModel)
    (E₃ E₃' : MovingCover P₃ W₃)
    {A₄ B₄ : GComplex k} (fold : GComplex.Hom A₄ B₄)
    {C₄ : DGCat k} {S₄ Y₄ K₄ : C₄.Obj}
    (blk : Strict.Trace.ConeBlocks S₄ Y₄ K₄) where
  /-- Pillar 1: Nested framed-shell & whole-collar operad package. -/
  shellOperad : FramedShellOperadPackage T Site d U collar a d' ports source R K
  /-- Pillar 2: Serre-fibration & arity-comparison package. -/
  fibration :
    FramedExteriorFibrationPackage (coordinates := coordinates) (ambient := ambient)
      source₂ ports₂ R₂ K₂ height levels
  /-- Pillar 3: Simplicial substitution-level resolution & cubical aperture action. -/
  apertureResolution : ApertureChainResolution k X U₃ TM E₃ E₃'
  /-- Pillar 4: Exterior merger cone & cone-filling evaluation bridge. -/
  coneFilling : ConeFillingBridge fold blk

/-- Unconditional existence of the master Paper F §1–2 framed-collar operad
assembly under the geometric separation, chamber, and shared-cut cover
hypotheses (F l.313–398, 561–576). -/
def mkFramedCollarOperadPaperFAssembly
    {I V L : Type*} (T : Tree I V L) (Site : V → Type*)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Corner T Site E)
    {VV HH Z : Type*} [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    [TopologicalSpace HH] [TopologicalSpace Z] [T2Space Z] [ChartedSpace HH Z]
    {J : ModelWithCorners ℝ VV HH} [IsManifold J ∞ Z]
    {n : ℕ} (U : Fin n → Opens Z)
    (sep : Pairwise fun i j => Disjoint (U i : Set Z) (U j))
    (collar : ∀ i, (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ≃ₘ⟮ModelWithCorners.prod 𝓘(ℝ) (𝓡 2), J⟯ U i)
    {a c b d' : Fin n → ℝ} (hd : ∀ i, d' i ≤ a i) (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)
    {ι : Type*} (ports : ι → WholeCollarAttachment.Port U J)
    {LL M : Type*} [TopologicalSpace LL] {IM : ModelWithCorners ℝ ℝ LL}
    [TopologicalSpace M] [ChartedSpace LL M] [IsManifold IM ∞ M]
    (source : SourceCollars IM M ι) (R K : Set Z)
    (inside : ∀ i, (U i : Set Z) ⊆ R) (clear : ∀ i, Disjoint (U i : Set Z) K)
    {H₂ : Type*} {M₂ : Type} [TopologicalSpace H₂] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {I₂ : ModelWithCorners ℝ ℝ H₂} [IsManifold I₂ ∞ M₂]
    {n₂ : ℕ} {U₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
    {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (Fin 3)}
    {ι₂ : Type*} (source₂ : SourceCollars I₂ M₂ ι₂)
    (ports₂ : ι₂ → SimultaneousPolarMotion.Port n₂ U₂)
    (R₂ K₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (height : EuclideanSpace ℝ (Fin 3) → ℝ) (levels : Set ℝ)
    (hU₂ : IsOpen U₂) (inside₂ : U₂ ⊆ R₂) (clear₂ : Disjoint U₂ K₂)
    (avoid₂ : Disjoint U₂ (height ⁻¹' levels))
    (k : Type) [CommRing k]
    (X : SimplicialObject TopCat.{0}) (U₃ : ℝ → Opens (X _⦋0⦌))
    (hc₃ : ∀ m (x : X.obj m), ∃ t, x ∈ stringOpen X U₃ m t)
    {P₃ W₃ : Type} [TopologicalSpace P₃] [CompactSpace P₃] [T2Space P₃]
    [TopologicalSpace W₃] [T2Space W₃] (TM : ThomModel)
    (E₃ E₃' : MovingCover P₃ W₃)
    {A₄ B₄ : GComplex k} (fold : GComplex.Hom A₄ B₄)
    {C₄ : DGCat k} {S₄ Y₄ K₄ : C₄.Obj}
    (blk : Strict.Trace.ConeBlocks S₄ Y₄ K₄) :
    FramedCollarOperadPaperFAssembly T Site d U collar a d' ports source R K
      (coordinates := coordinates) (ambient := ambient)
      source₂ ports₂ R₂ K₂ height levels k X U₃ TM E₃ E₃' fold blk where
  shellOperad :=
    mkFramedShellOperadPackage T Site d U sep collar hd hac hcb ports source R K inside clear
  fibration :=
    mkFramedExteriorFibrationPackage (coordinates := coordinates) (ambient := ambient)
      source₂ ports₂ R₂ K₂ height levels hU₂ inside₂ clear₂ avoid₂
  apertureResolution := mkApertureChainResolution k X U₃ hc₃ TM E₃ E₃'
  coneFilling := mkConeFillingBridge fold blk

end MasterAssembly

end ExoticS4.Paper.FramedCollarOperadAssembly
