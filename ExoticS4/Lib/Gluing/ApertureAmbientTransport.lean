module

public import ExoticS4.Lib.Gluing.MarkedApertureCollarCuts
public import ExoticS4.Lib.Gluing.MovingCollarCutLevels
public import ExoticS4.Lib.Lasagna.Map

/-!
# Ambient transport of marked aperture flags

A height-preserving diffeomorphism transports the lifted tangle, the
parametrizations of its input balls and their product germs together
(F 223–236, 313–324, 388–398, 843–854).
-/

@[expose] public noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Manifold NNReal Simplicial Topology unitInterval

namespace ExoticS4.Cut

variable {X : ClosedSmooth4} {cut : Cut X}

/-- A height-preserving ambient diffeomorphism restricts to the actual cut
face (F 223–236). -/
def faceHomeomorph (e : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X) (height : ∀ x, cut.f (e x) = cut.f x) :
    cut.Face ≃ₜ cut.Face :=
  e.toHomeomorph.subtype fun x ↦ show (cut.f x = 0) ↔ (cut.f (e x) = 0) by rw [height]

@[simp] theorem faceHomeomorph_val (e : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X)
    (height : ∀ x, cut.f (e x) = cut.f x) (x : cut.Face) :
    (faceHomeomorph e height x).val = e x.val :=
  rfl

@[simp] theorem faceHomeomorph_symm_val (e : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X)
    (height : ∀ x, cut.f (e x) = cut.f x) (x : cut.Face) :
    ((faceHomeomorph e height).symm x).val = e.symm x.val :=
  rfl

end ExoticS4.Cut

namespace ExoticS4.CutTangle

open TauCeti.Manifold.Orientation

variable {X : ClosedSmooth4} {cut : Cut X} {T : ThomModel} {o : X.Orientation}
  (e : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X) (height : ∀ x, cut.f (e x) = cut.f x)

include height in
private theorem transverse_map {S : SurfaceData X} {hole : Set X}
    (hS : IsFramedSurface S hole) (h : Movie.TransverseLevel S cut.f 0) :
    Movie.TransverseLevel (S.map e.toEquiv) cut.f 0 := by
  intro y hy hy₀
  let x := e.symm y
  have hx : x ∈ S.carrier := (S.mem_map_carrier e.toEquiv y).mp hy
  have hx₀ : cut.f x = 0 := (height x).symm.trans (by simpa [x] using hy₀)
  have he : MDifferentiableAt (𝓡 4) (𝓡 4) e.symm y :=
    e.symm.mdifferentiable (by simp) y
  have hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) S.f x :=
    (hS.smooth.self_of_nhdsSet x hx).mdifferentiableAt (by simp)
  have hh : cut.f ∘ e.symm = cut.f :=
    funext fun v ↦ (height (e.symm v)).symm.trans (congrArg cut.f (e.apply_symm_apply v))
  have hheight :=
    mfderiv_comp (f := (e.symm : X → X)) y ((cut.smooth.mdifferentiable (by simp)) x) he
  rw [hh] at hheight
  change Surjective (⇑((mfderiv (𝓡 4) 𝓘(ℝ, E2) (S.f ∘ e.symm) y).prod
    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut.f y)))
  rw [mfderiv_comp (f := (e.symm : X → X)) y hs he, hheight]
  exact (h x hx hx₀).comp (show Surjective (mfderiv (𝓡 4) (𝓡 4) e.symm y) by
    rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe _ (by simp)]
    exact (e.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective)

/-- Move the entire lifted tangle by a height-preserving ambient
diffeomorphism (F 223–236, 245–250). -/
def ambientTransport (t : CutTangle cut T) : CutTangle cut T where
  surface := t.surface.pullback (cut.faceHomeomorph e height).symm
  regular := by
    obtain ⟨S, hole, hS, hclear, htrans, hs⟩ := t.regular
    refine ⟨S.map e.toEquiv, e '' hole, hS.map e, ?_, transverse_map e height hS htrans, ?_⟩
    · refine disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ hy
      exact disjoint_left.mp hclear hx (show cut.f x = 0 from (height x).symm.trans hy)
    · rw [hs]
      exact congrArg (fun carrier ↦ SurfaceData.mk carrier (fun z : cut.Face ↦ S.f (e.symm z)))
        (Set.ext fun z ↦ (S.mem_map_carrier e.toEquiv z).symm)
  lift := t.lift.pullback (cut.faceHomeomorph e height).symm.toContinuousMap

variable (orient : ∀ x, IsOrientationPreservingAt o o e x)
  {t : CutTangle cut T}

/-- The transported aperture uses the same domain, strand directions and
full product germs (F 313–324, 388–398). -/
def Aperture.ambientTransport (a : Aperture o t) :
    Aperture o (t.ambientTransport e height) where
  chart := e ∘ a.chart
  oriented := a.oriented.comp_diffeomorph e orient
  height := fun _ hz ↦ (height _).trans (a.height _ hz)
  shell := fun s u ↦ cut.faceHomeomorph e height (a.shell s u)
  shell_eq := fun s u ↦ congrArg e (a.shell_eq s u)
  pairs := a.pairs
  ends := a.ends
  strands := by
    intro s u
    change (cut.faceHomeomorph e height).symm
      (cut.faceHomeomorph e height (a.shell s u)) ∈ t.surface.carrier ↔ _
    simpa only [Homeomorph.symm_apply_apply] using a.strands s u
  normal := by
    intro s u
    change t.surface.f ((cut.faceHomeomorph e height).symm
      (cut.faceHomeomorph e height (a.shell s u))) = t.surface.f ((cut.faceHomeomorph e height).symm
      (cut.faceHomeomorph e height (a.shell 0 u)))
    simpa only [Homeomorph.symm_apply_apply] using a.normal s u
  collapse := by
    intro s u
    let φ := cut.faceHomeomorph e height
    change t.lift.collapse (φ.symm (φ (a.shell s u))) =
      t.lift.collapse (φ.symm (φ (a.shell 0 u)))
    simpa only [Homeomorph.symm_apply_apply] using a.collapse s u
  path := by
    intro s u v
    let φ := cut.faceHomeomorph e height
    change t.lift.path (v, φ.symm (φ (a.shell s u))) =
      t.lift.path (v, φ.symm (φ (a.shell 0 u)))
    simpa only [Homeomorph.symm_apply_apply] using a.path s u v

theorem Aperture.closedInput_ambientTransport (a : Aperture o t) :
    (a.ambientTransport e height orient).closedInput = e '' a.closedInput :=
  (image_image e a.chart _).symm

theorem Aperture.openInput_ambientTransport (a : Aperture o t) :
    (a.ambientTransport e height orient).openInput = e '' a.openInput :=
  (image_image e a.chart _).symm

/-- The positive product collar moves in the face jointly with its wall,
direction and ambient parameter (F 313–338, 388–398). -/
theorem Aperture.continuous_ambientCollarSphere {P : Type} [TopologicalSpace P]
    (motion : P → X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X) (h : ∀ p x, cut.f (motion p x) = cut.f x)
    (ho : ∀ p x, IsOrientationPreservingAt o o (motion p) x)
    (hc : Continuous (fun z : P × X ↦ motion z.1 z.2)) (a : Aperture o t) :
    Continuous (fun z : P × (ℝ≥0 × Direction) ↦
      (a.ambientTransport (motion z.1) (h z.1) (ho z.1)).collarSphere z.2.1 z.2.2) := by
  have hs : Continuous fun z : ℝ≥0 × Direction ↦ (a.collarSphere z.1 z.2).val :=
    continuous_subtypeVal.comp (a.continuous_shell.comp
      ((continuous_collarWall.comp continuous_fst).prodMk continuous_snd))
  exact (hc.comp (continuous_fst.prodMk (hs.comp continuous_snd))).subtype_mk _

namespace Apertures

/-- Move an ordered list of disjoint marked input balls in the lifted face
(F 313–324, 388–398). -/
def ambientTransport (a : Apertures o t) : Apertures o (t.ambientTransport e height) where
  n := a.n
  ball := fun i ↦ (a.ball i).ambientTransport e height orient
  disjoint := by
    intro i j hij
    change Disjoint ((a.ball i).ambientTransport e height orient).closedInput
      ((a.ball j).ambientTransport e height orient).closedInput
    rw [Aperture.closedInput_ambientTransport, Aperture.closedInput_ambientTransport]
    exact (disjoint_image_iff e.injective).2 (a.disjoint hij)

/-- Strict clearance is equivalent before and after the motion
(F 326–338). -/
theorem proper_ambientTransport_iff (a b : Apertures o t) :
    (a.ambientTransport e height orient).Proper (b.ambientTransport e height orient) ↔
      a.Proper b := by
  simp only [Proper, ambientTransport, Aperture.closedInput_ambientTransport,
    Aperture.openInput_ambientTransport, image_subset_image_iff (f := (e : X → X)) e.injective]

/-- Substitution and the unchanged legs are preserved under the same ambient
motion. The nerve therefore transports the composite and unit faces of
every moved string (F 326–338, 843–854). -/
def ambientTransportFunctor :
    Apertures o t ⥤ Apertures o (t.ambientTransport e height) :=
  Monotone.functor (f := fun a ↦ a.ambientTransport e height orient) (by
    intro a b h i
    obtain ⟨j, hj⟩ := h (show Fin a.n from i)
    refine ⟨show Fin (b.ambientTransport e height orient).n from j, ?_⟩
    change (a.ball i).ambientTransport e height orient =
      (b.ball j).ambientTransport e height orient ∨ _
    exact hj.elim (fun he ↦ Or.inl (congrArg (Aperture.ambientTransport e height orient) he))
      (fun hs ↦ Or.inr (by
        change ((a.ball i).ambientTransport e height orient).closedInput ⊆
          ((b.ball j).ambientTransport e height orient).openInput
        rw [Aperture.closedInput_ambientTransport, Aperture.openInput_ambientTransport]
        exact image_mono hs)))

end Apertures

end ExoticS4.CutTangle

namespace ExoticS4.FaceExteriorSubstitution

open Opposite TauCeti TauCeti.Manifold.Orientation

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {T : ThomModel}
  {o : X.Orientation} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj) {t : CutTangle cut T}
  (e : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ X) (height : ∀ x, cut.f (e x) = cut.f x)
  (orient : ∀ x, IsOrientationPreservingAt o o e x)

/-- Open each vertex and substitution of the ambiently transported physical
flag, using the original marked opening of the moved tangle
(F 354–374, 843–854). -/
def openedAmbientTransport : nerve (CutTangle.Apertures o t) ⟶ S.diagram.decorated :=
  nerveMap (CutTangle.Apertures.ambientTransportFunctor (t := t) e height orient) ≫
    S.opened (t.ambientTransport e height)

private theorem openedAmbientTransport_vertex (a : CutTangle.Apertures o t) :
    (S.openedAmbientTransport e height orient ≫ Limits.pullback.fst _ _).app
      (op ⦋0⦌) (nerveEquiv.symm a) =
    (S.opened (t.ambientTransport e height) ≫ Limits.pullback.fst _ _).app
      (op ⦋0⦌) (nerveEquiv.symm (a.ambientTransport e height orient)) :=
  congrArg (fun x : (nerve (CutTangle.Apertures o (t.ambientTransport e height))) _⦋0⦌ ↦
    (S.opened (t.ambientTransport e height) ≫ Limits.pullback.fst _ _).app (op ⦋0⦌) x)
    (nerveMap_app_mk₀ _ _)

/-- The physical input parametrizations and the entire transported marking
agree at every vertex of a moved flag, including its intermediate objects
and vertices on unit faces (F 223–236, 354–374, 943–947). -/
theorem openedAmbientTransport_marking (a : CutTangle.Apertures o t) :
    let v := (S.openedAmbientTransport e height orient ≫ Limits.pullback.fst _ _).app
      (op ⦋0⦌) (nerveEquiv.symm a)
    (S.charts v).map CutTangle.InputChart.point =
      List.ofFn (fun i ↦ cut.faceHomeomorph e height ∘ (a.ball i).toInputChart.point) ∧
      ∀ p, (S.sheet v).f p = t.surface.f ((cut.faceHomeomorph e height).symm p.val) ∧
        (S.lift v).collapse p = t.lift.collapse ((cut.faceHomeomorph e height).symm p.val) ∧
        ∀ u, (S.lift v).path (u, p) =
          t.lift.path (u, (cut.faceHomeomorph e height).symm p.val) := by
  dsimp only
  rw [S.openedAmbientTransport_vertex e height orient]
  exact ⟨S.opened_charts _ _, S.opened_lift _ _⟩

/-- On the simultaneously transported radial edges the retained marking is
the original normal equation, collapse and full Thom path. This includes
the long edges and the zero-length collars (F 223–236, 326–338, 843–854). -/
theorem openedAmbientTransport_collarString {n : SimplexCategoryᵒᵖ}
    (a : CutTangle.Aperture o t) (w : ApertureCollar.strings.obj n) (u : CutTangle.Direction) :
    let v := (S.openedAmbientTransport e height orient ≫ Limits.pullback.fst _ _).app
      (op ⦋0⦌) (nerveEquiv.symm (CutTangle.Apertures.singleton a))
    ∃ p : CutTangle.retained (S.charts v),
      p.val = cut.faceHomeomorph e height (a.collarSphere 0 u) ∧
      ∀ (i j : Fin (n.unop.len + 1)) (r : ℝ≥0),
        (S.sheet v).f p = t.surface.f (ApertureCollar.edge a w i j u r) ∧
        (S.lift v).collapse p = t.lift.collapse (ApertureCollar.edge a w i j u r) ∧
        ∀ s, (S.lift v).path (s, p) = t.lift.path (s, ApertureCollar.edge a w i j u r) := by
  let moved := a.ambientTransport e height orient
  dsimp only
  rw [S.openedAmbientTransport_vertex e height orient]
  obtain ⟨p, hp, hm⟩ := S.opened_singleton_collar_string_marking moved w u
  refine ⟨p, hp, fun i j r ↦ ?_⟩
  have he : ApertureCollar.edge moved w i j u r =
      cut.faceHomeomorph e height (ApertureCollar.edge a w i j u r) := rfl
  obtain ⟨hf, hc, ht⟩ := hm i j r
  rw [he] at hf hc ht
  let φ := cut.faceHomeomorph e height
  let x := ApertureCollar.edge a w i j u r
  change _ = t.surface.f (φ.symm (φ x)) at hf
  change _ = t.lift.collapse (φ.symm (φ x)) at hc
  change ∀ s, _ = t.lift.path (s, φ.symm (φ x)) at ht
  rw [φ.symm_apply_apply] at hf hc ht
  exact ⟨hf, hc, ht⟩

/-- Apply the given marked cocone to the actual transported aperture flag.
Its middle face has the dg nerve sign: the two short arrows compose in
traversal order, and the long arrow is subtracted (F 843–854). -/
theorem openedAmbientTransport_comp
    (a : (nerve (CutTangle.Apertures o t)) _⦋2⦌) :
    let f : DGNerve.Simplex k (DGCat.InternalTranslate C) 2 :=
      (S.openedAmbientTransport e height orient ≫ S.cocone.read).app (op ⦋2⦌) a
    dgDifferential k (-1) (f.coh 0 2 {1} (-1) (by decide) (by decide) (by decide)) =
      dgCompZero k (f.coh 0 1 ∅ 0 (by decide) (Finset.empty_subset _) (by decide))
        (f.coh 1 2 ∅ 0 (by decide) (Finset.empty_subset _) (by decide)) -
      f.coh 0 2 ∅ 0 (by decide) (Finset.empty_subset _) (by decide) := by
  let f : DGNerve.Simplex k (DGCat.InternalTranslate C) 2 :=
    (S.openedAmbientTransport e height orient ≫ S.cocone.read).app (op ⦋2⦌) a
  change dgDifferential k (-1) (f.coh 0 2 {1} (-1) (by decide) (by decide) (by decide)) =
    dgCompZero k (f.coh 0 1 ∅ 0 (by decide) (Finset.empty_subset _) (by decide))
      (f.coh 1 2 ∅ 0 (by decide) (Finset.empty_subset _) (by decide)) -
      f.coh 0 2 ∅ 0 (by decide) (Finset.empty_subset _) (by decide)
  rw [f.dgDifferential_coh, DGNerve.boundary_two, dgCompZero_def]
  rfl

/-- A repeated transported aperture is evaluated by the cocone as an
identity, as required for a zero-length collar (F 326–338, 843–854). -/
theorem openedAmbientTransport_unit (a : (nerve (CutTangle.Apertures o t)) _⦋0⦌) :
    let g := S.openedAmbientTransport (t := t) e height orient ≫ S.cocone.read
    let f : DGNerve.Simplex k (DGCat.InternalTranslate C) 1 :=
      g.app (op ⦋1⦌) ((nerve (CutTangle.Apertures o t)).σ 0 a)
    HEq (f.coh 0 1 ∅ 0 (by decide) (Finset.empty_subset _) (by decide)) (dgId k (f.obj 0)) := by
  let g := S.openedAmbientTransport (t := t) e height orient ≫ S.cocone.read
  let f : DGNerve.Simplex k (DGCat.InternalTranslate C) 1 :=
    g.app (op ⦋1⦌) ((nerve (CutTangle.Apertures o t)).σ 0 a)
  change HEq (f.coh 0 1 ∅ 0 (by decide) (Finset.empty_subset _) (by decide)) (dgId k (f.obj 0))
  let v : DGNerve.Simplex k (DGCat.InternalTranslate C) 0 := g.app (op ⦋0⦌) a
  have hf : f = v.map (SimplexCategory.σ 0).toOrderHom := SSet.σ_naturality_apply g 0 a
  rw [hf]
  exact heq_of_eq (DGNerve.Simplex.coh_map_σ_zero v)

end ExoticS4.FaceExteriorSubstitution

namespace ExoticS4.Annular.WholeCollarAttachment

open Manifold Metric TauCeti
open scoped TauCeti.ManifoldWeakWhitney

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {P Q H Z V D L M : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Q] [IsManifold 𝓘(ℝ, D) ∞ Q]
  [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ModelWithCorners ℝ V H} [IsManifold J ∞ Z]
  [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace L M]
  {IM : ModelWithCorners ℝ ℝ L} [IsManifold IM ∞ M]
  {n : ℕ} (U : Fin n → TopologicalSpace.Opens Z)
  (sep : Pairwise fun i j ↦ Disjoint (U i : Set Z) (U j))
  (collar : ∀ i, (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), J⟯ U i)
  {a c b : Fin n → ℝ} (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)
  (wall : ∀ i, C(P, Icc 0 (a i)))

/-- Whole-complement shell attachment followed by a moving ambient
diffeomorphism is continuous in the weak Whitney topology on the core and
both normal-frame representatives. The wall lengths and the ambient motion
can vary independently, with faces obtained by precomposition in the same
parameters (F 388–398, 843–854). -/
theorem continuous_pushAmbientAttachment
    (e : Q → Z ≃ₘ⟮J, J⟯ Z) (q : C(P, Q))
    (smooth : ContMDiff (𝓘(ℝ, D).prod J) J ∞ (fun z : Q × Z ↦ e z.1 z.2)) :
    Continuous (fun z : P × FramedCurveMaps IM J M Z ↦
      pushFramedCurve (e (q z.1)) (pushFramedCurve
        (wallAttachment U sep collar hac hcb wall z.1) z.2)) :=
  (MovingPolarExterior.continuous_mapCurve
    (fun s ↦ (e s).toContMDiffMap) smooth).comp
      ((q.continuous.comp continuous_fst).prodMk
        (continuous_pushAttachment U sep collar hac hcb wall))

omit [FiniteDimensional ℝ V] [IsManifold J ∞ Z] [IsManifold IM ∞ M] in
/-- A held level meets exactly the same strand parameters with the same
derivatives when the height moves with the ambient diffeomorphism. The
levels are tested off all shell supports in the reference complement
(F 388–401, 831–842). -/
theorem isTransverseLevel_pushAmbientAttachment_iff
    (e : Z ≃ₘ⟮J, J⟯ Z) (p : P) (height : Z → ℝ) (core : C^∞⟮IM, M; J, Z⟯)
    {l : ℝ} (held : ∀ i, Disjoint (U i : Set Z) (height ⁻¹' {l})) :
    IsTransverseLevel IM ((height ∘ e.symm) ∘ e ∘
      wallAttachment U sep collar hac hcb wall p ∘ core) l ↔
      IsTransverseLevel IM (height ∘ core) l := by
  rw [show (height ∘ e.symm) ∘ e ∘ wallAttachment U sep collar hac hcb wall p ∘ core =
    height ∘ wallAttachment U sep collar hac hcb wall p ∘ core from
      funext fun x ↦ congrArg height (e.symm_apply_apply _)]
  exact isTransverseLevel_attachment_iff sep collar (fun i ↦ (wall i p).property.2)
    hac hcb height core held

end ExoticS4.Annular.WholeCollarAttachment
