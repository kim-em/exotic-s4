module

public import ExoticS4.Lib.Annular.SimultaneousPolarProjection
public import ExoticS4.Lib.Annular.SupportedAffineMotion
public import ExoticS4.Lib.Annular.FibrewiseQuotient

/-!
# Marked exteriors over the Euclidean framed configuration space

F 315–324, 381–398. A port on a fixed boundary face is marked in world
coordinates. A port at a genuine input is marked in its own framed polar
coordinates. Moving the other centre evaluations of a boundary ray is automatic
from incidence. Local affine motions compare the prescribed input rays
as germs, including the tangent maps of their normal representatives.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.SimultaneousPolarMotion

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Y" => ℝ × sphere (0 : E) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "Diff" => E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩

private theorem polar_comp (f g : Diff) (c : E) (y : Y) :
    polar g (f c) (polar f c y) = polar (f.trans g) c y :=
  let h := polarChange_comp (c := c) (r := y.1) (u := y.2.val)
    (f.differentiable (by simp) c) (g.differentiable (by simp) (f c)) (secant_ne f c y)
  Prod.ext (congrArg (fun z : E × ℝ × E ↦ z.2.1) h)
    (Subtype.ext (congrArg (fun z : E × ℝ × E ↦ z.2.2) h))

private theorem affine_secant (a b : E) (L : E →L[ℝ] E) (r : ℝ) (u : E) :
    radialSecant (fun x ↦ b + L (x - a)) a r u = L u := by
  by_cases h : r = 0
  · simpa [h, Function.comp_def] using DFunLike.congr_fun
      (((L.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)).const_add b).fderiv) u
  · simp [radialSecant, h, map_smul]

private theorem polar_affine {φ : Diff} (a b : E) (L : E ≃L[ℝ] E) {O : Set E}
    (hO : IsOpen O) (ha : a ∈ O) (loc : EqOn φ (fun x ↦ b + L (x - a)) O)
    (y : Y) (hy : a + y.1 • y.2.val ∈ O) :
    polar φ a y = polar L.toDiffeomorph 0 y := by
  have he := polarChange_congr (eventuallyEq_of_mem (hO.mem_nhds ha) loc) (loc hy)
  have hs : radialSecant (fun x ↦ b + L (x - a)) a y.1 y.2.val =
      radialSecant L.toDiffeomorph 0 y.1 y.2.val := by
    refine (affine_secant a b (L : E →L[ℝ] E) y.1 y.2.val).trans ?_
    simpa using (affine_secant 0 0 (L : E →L[ℝ] E) y.1 y.2.val).symm
  exact Prod.ext ((congrArg (fun z : E × ℝ × E ↦ z.2.1) he).trans (congrArg
    (fun v : E ↦ y.1 * ‖v‖) hs))
    (Subtype.ext ((congrArg (fun z : E × ℝ × E ↦ z.2.2) he).trans
      (congrArg (fun v : E ↦ ‖v‖⁻¹ • v) hs)))

/-- F 388–393. A motion equal to the relative affine change near an input
carries its entire marked polar germ. This equality on a neighbourhood also
determines the transport on both framing representatives. -/
theorem affine_polar_germ {φ : Diff} (a b : E) (A B : E ≃L[ℝ] E) {O : Set E}
    (hO : IsOpen O) (ha : a ∈ O)
    (loc : EqOn φ (fun x ↦ b + B (A.symm (x - a))) O) (y : Y) (hy : y.1 = 0) :
    (polar φ a ∘ polar A.toDiffeomorph 0) =ᶠ[𝓝 y] polar B.toDiffeomorph 0 := by
  let L := A.symm.trans B
  have atzero : a + A (y.1 • y.2.val) ∈ O := by simpa [hy] using ha
  have cont : Continuous (fun p : Y ↦ a + A (p.1 • p.2.val)) :=
    continuous_const.add (A.continuous.comp (continuous_fst.smul
      (continuous_subtypeVal.comp continuous_snd)))
  filter_upwards [cont.continuousAt (hO.mem_nhds atzero)] with p hp
  have hw := polar_world A.toDiffeomorph 0 p
  have off : a + (polar A.toDiffeomorph 0 p).1 • (polar A.toDiffeomorph 0 p).2.val ∈ O := by
    simpa only [mem_preimage,
      show (polar A.toDiffeomorph 0 p).1 • (polar A.toDiffeomorph 0 p).2.val =
      A (p.1 • p.2.val) from by simpa using hw] using hp
  have comp := polar_comp A.toDiffeomorph L.toDiffeomorph 0 p
  have eqn : A.toDiffeomorph.trans L.toDiffeomorph = B.toDiffeomorph :=
    Diffeomorph.ext fun x ↦ congrArg B (A.symm_apply_apply x)
  exact (polar_affine a b L hO ha loc _ off).trans (by simpa [eqn] using comp)

section Germs

variable {V H N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
  {A : ModelWithCorners ℝ V H} [IsManifold A ∞ N]

omit [IsManifold A ∞ N] in
private theorem tangent_eq_of_germ {f g : N ≃ₘ⟮A, A⟯ N} (v : TangentBundle A N)
    (hv : ⇑f =ᶠ[𝓝 v.proj] ⇑g) : tangentMap A A f v = tangentMap A A g v := by
  obtain ⟨O, hO, ho, hvO⟩ := mem_nhds_iff.mp hv
  have uniq := ho.uniqueMDiffOn (I := A) _ hvO
  exact ((tangentMapWithin_eq_tangentMap uniq (f.mdifferentiable (by simp) _)).symm.trans
    (tangentMapWithin_congr (fun _ hx ↦ hO hx) v hvO)).trans
      (tangentMapWithin_eq_tangentMap uniq (g.mdifferentiable (by simp) _))

end Germs

variable {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]

section OneEnd

variable {V H' N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  {T : ModelWithCorners ℝ V H'} [IsManifold T ∞ N]

/-- F 315–324. A single prescribed end, with equality of the two normal
classes on a common source germ. -/
def MatchesAt (s : C^∞⟮𝓡∂ 1, unitInterval; I, M⟯) (m : TargetCollars T N Unit)
    (f : FramedCurveMaps I T M N) : Prop :=
  ∃ h : ∀ j x, (f.2 j x).proj = f.1 x, ∀ᶠ t : unitInterval in 𝓝 0,
    ∃ he : m.ray () t = f.1 (s t), ∀ j,
      normalClass I f.1 (s t) (f.2 j (s t)) (h j _) =
      normalClass I f.1 (s t) (m.frame () j t) ((m.frame_base () j t).trans he)

omit [IsManifold I ∞ M] in
theorem MatchesAt.push {s : C^∞⟮𝓡∂ 1, unitInterval; I, M⟯} {m m' : TargetCollars T N Unit}
    {f : FramedCurveMaps I T M N} (hs : MatchesAt s m f) (φ : N ≃ₘ⟮T, T⟯ N)
    (hm : CarriesCollars φ m m') :
    MatchesAt s m' (MovingPolarExterior.mapCurve φ.toContMDiffMap f) := by
  obtain ⟨base, ends⟩ := hs
  refine ⟨fun j x ↦ congrArg φ (base j x), ?_⟩
  filter_upwards [ends, hm ()] with t ht hg
  obtain ⟨he, hn⟩ := ht
  refine ⟨hg.1.symm.trans (congrArg φ he), fun j ↦ ?_⟩
  have eqn := congrArg (curveNormalEquiv (I := I) φ f.1 (s t)) (hn j)
  rw [curveNormalEquiv_normalClass, curveNormalEquiv_normalClass] at eqn
  exact eqn.trans (normalClass_congr _ _ _ (hg.2 j) _ _)

end OneEnd

/-- A cut/output port is prescribed in the fixed physical coordinates. An
input port is prescribed in the *labelled frame* on its radius-zero cylinder. -/
inductive Port (n : ℕ) (U : Set E) where
  /-- A ray with a germ protected from motions in the open input chamber. -/
  | fixed (m : TargetCollars 𝓘(ℝ, E) E Unit) (clear : ∀ᶠ t in 𝓝 0, m.ray () t ∉ U)
  /-- The chosen direction and normal marking on one genuine input. -/
  | input (i : Fin n) (m : TargetCollars J Y Unit) (wall : (m.ray () 0).1 = 0)

variable {n : ℕ} {U : Set E}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E (Fin 3)}

open MovingPolarExterior (inputFrame)
local notation "Centers" => LinearInputConfiguration n U coordinates ambient

/-- Evaluate an input-frame marking in world polar coordinates. -/
def framedMark (A : E ≃L[ℝ] E) (m : TargetCollars J Y Unit) : TargetCollars J Y Unit :=
  moveRays (polarDiffeomorph A.toDiffeomorph 0) m

/-- Only the smooth three-dimensional chart around this marked port is needed
to prescribe its normal classes. All other evaluations satisfy incidence. -/
def Port.matches (q : Port n U) (b : Centers) (s : C^∞⟮𝓡∂ 1, unitInterval; I, M⟯)
    (f : Readings I M n) : Prop :=
  match q with
  | .fixed m _ => MatchesAt s m f.1
  | .input i m _ => MatchesAt s (framedMark (inputFrame i b) m) (f.2 i)

private theorem carries_input {φ : Diff} (a b : E) (A B : E ≃L[ℝ] E) {O : Set E}
    (hO : IsOpen O) (ha : a ∈ O) (loc : EqOn φ (fun x ↦ b + B (A.symm (x - a))) O)
    (m : TargetCollars J Y Unit) (wall : (m.ray () 0).1 = 0) :
    CarriesCollars (polarDiffeomorph φ a) (framedMark A m) (framedMark B m) := by
  let f := (polarDiffeomorph A.toDiffeomorph 0).trans (polarDiffeomorph φ a)
  let g := polarDiffeomorph B.toDiffeomorph 0
  have hg : ⇑f =ᶠ[𝓝 (m.ray () 0)] ⇑g := affine_polar_germ a b A B hO ha loc _ wall
  obtain ⟨V, hV, ho, h₀⟩ := _root_.mem_nhds_iff.mp hg
  rintro ⟨⟩
  filter_upwards [(m.ray ()).contMDiff.continuous.continuousAt (ho.mem_nhds h₀)] with t ht
  refine ⟨hV ht, fun j ↦ ?_⟩
  have hv : (m.frame () j t).proj ∈ V := (m.frame_base () j t) ▸ ht
  have he : ⇑f =ᶠ[𝓝 (m.frame () j t).proj] ⇑g := eventuallyEq_of_mem (ho.mem_nhds hv) hV
  exact ((tangentMap_comp_at (f := polarDiffeomorph A.toDiffeomorph 0)
    (g := polarDiffeomorph φ a) (m.frame () j t)
    ((polarDiffeomorph φ a).mdifferentiable (by simp) _)
    ((polarDiffeomorph A.toDiffeomorph 0).mdifferentiable (by simp) _)).symm).trans
      (tangent_eq_of_germ _ he)

/-- Position of the labelled input in physical coordinates. -/
abbrev pos (b : Centers) (i : Fin n) : E := (b.val i).proj

/-- The ray and both tangent markings are transported in the chart of the port. -/
def Port.carried (q : Port n U) (b z : Centers) (φ : Diff) : Prop :=
  match q with
  | .fixed m _ => CarriesCollars φ m m
  | .input i m _ => CarriesCollars (polarDiffeomorph φ (pos b i))
      (framedMark (inputFrame i b) m) (framedMark (inputFrame i z) m)

theorem Port.carried_of_affine (q : Port n U) {b z : Centers} {φ : Diff}
    {K : Set E} (hc : IsClosed K) (sub : K ⊆ U) (out : EqOn φ id Kᶜ)
    (loc : ∀ i, ∃ O : Set E, IsOpen O ∧ pos b i ∈ O ∧ EqOn φ
      (fun x ↦ pos z i + inputFrame i z ((inputFrame i b).symm (x - pos b i))) O) :
    q.carried b z φ := by
  cases q with
  | fixed m clear =>
    rintro ⟨⟩
    filter_upwards [clear] with t ht
    have he : ⇑φ =ᶠ[𝓝 (m.ray () t)] id :=
      eventuallyEq_of_mem (hc.isOpen_compl.mem_nhds (fun h ↦ ht (sub h))) out
    exact ⟨he.eq_of_nhds, fun j ↦ tangentMap_eq_of_fixed _ ((m.frame_base () j t) ▸ he)⟩
  | input i m wall =>
    obtain ⟨O, hO, ha, he⟩ := loc i
    exact carries_input _ _ _ _ hO ha he m wall

theorem Port.carried_symm (q : Port n U) {b z : Centers} {φ : Diff}
    (hc : ∀ i, φ (pos b i) = pos z i) (hw : q.carried b z φ) : q.carried z b φ.symm := by
  cases q with
  | fixed m _ => exact CarriesCollars.symm φ hw
  | input i m wall =>
    change CarriesCollars (polarDiffeomorph φ.symm (pos z i)) _ _
    rw [← hc i]
    exact CarriesCollars.symm (polarDiffeomorph φ (pos b i)) hw

omit [IsManifold I ∞ M] in
theorem Port.matches_push (q : Port n U) {b z : Centers} {φ : Diff}
    (hw : q.carried b z φ) {f : Readings I M n} {s : C^∞⟮𝓡∂ 1, unitInterval; I, M⟯}
    (hm : q.matches b s f) : q.matches z s (push (pos b) φ f) := by
  cases q with
  | fixed m _ => exact MatchesAt.push hm φ hw
  | input i m _ => exact MatchesAt.push hm (polarDiffeomorph φ (pos b i)) hw

variable {ι : Type*} (source : SourceCollars I M ι) (ports : ι → Port n U)
  (R K : Set E) (height : E → ℝ) (levels : Set ℝ)

/-- F 381–384. Check transversality at the prescribed *physical* levels
on the uncut strand by surjectivity of the derivative of its height. -/
def Crosses (f : C^∞⟮I, M; 𝓘(ℝ, E), E⟯) : Prop :=
  ∀ x, height (f x) ∈ levels → Surjective (mfderiv I 𝓘(ℝ) (height ∘ f) x)

omit [IsManifold I ∞ M] in
theorem Crosses.push {f : C^∞⟮I, M; 𝓘(ℝ, E), E⟯} (hf : Crosses height levels f) {φ : Diff}
    (fixed : ∀ y, height y ∈ levels → ⇑φ =ᶠ[𝓝 y] id) :
    Crosses height levels (φ.toContMDiffMap.comp f) := by
  intro x hx
  have he : φ (f x) = f x := φ.injective (fixed _ hx).eq_of_nhds
  have hx' : height (f x) ∈ levels := he ▸ hx
  have hg := (fixed _ hx').comp_tendsto (f.contMDiff.continuous.tendsto x)
  have eqh : (height ∘ (φ.toContMDiffMap.comp f)) =ᶠ[𝓝 x] height ∘ f :=
    hg.mono fun y hy ↦ congrArg height hy
  rw [eqh.mfderiv_eq]
  exact (tangentSpaceCast _ _ _).surjective.comp (hf x hx')

/-- F 315–324, 381–398. A framed strand in the simultaneous incidence
complement, prescribed on input and physical ports and transverse at all held
levels. Empty `levels` gives the uncut space. Cut-open boundary faces can be included in `K`. -/
structure Marked (b : Centers) (f : Readings I M n) : Prop extends Framed (pos b) f where
  retained : ∀ x, f.1.1 x ∈ R
  proper : ∀ x, f.1.1 x ∈ K ∪ range (pos b) ↔ I.IsBoundaryPoint x
  transverse : Crosses height levels f.1.1
  marks : ∀ j, (ports j).matches b (source.ray j) f

/-- A motion of the labelled positions, ports and chamber that is stationary
near all held physical levels (F 381–398). -/
structure Transports (b z : Centers) (φ : Diff) : Prop where
  centers : ∀ i, φ (pos b i) = pos z i
  ports : ∀ j, (ports j).carried b z φ
  retained : ∀ x, φ x ∈ R ↔ x ∈ R
  bank : ∀ x, φ x ∈ K ↔ x ∈ K
  stationary : ∀ x, height x ∈ levels → ⇑φ =ᶠ[𝓝 x] id

local notation "Move" => Transports ports R K height levels
local notation "Accept" => Marked source ports R K height levels

omit [IsManifold I ∞ M] in
theorem Marked.push {f : Readings I M n} {b z : Centers} {φ : Diff}
    (hf : Accept b f) (h : Move b z φ) : Accept z (push (pos b) φ f) where
  toFramed := (show φ ∘ pos b = pos z from funext h.centers) ▸ hf.toFramed.push _ φ
  retained x := (h.retained _).mpr (hf.retained x)
  proper x := (or_congr (h.bank _) (show φ (f.1.1 x) ∈ range (pos z) ↔
    f.1.1 x ∈ range (pos b) from ⟨fun ⟨i, hi⟩ ↦ ⟨i, φ.injective ((h.centers i).trans hi)⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, (h.centers i).symm.trans (congrArg φ hi)⟩⟩)).trans (hf.proper x)
  transverse := hf.transverse.push height levels h.stationary
  marks j := (ports j).matches_push (h.ports j) (hf.marks j)

theorem Transports.inverse {b z : Centers} {φ : Diff} (h : Move b z φ) : Move z b φ.symm where
  centers i := (φ.symm_apply_eq.mpr (h.centers i).symm)
  ports j := (ports j).carried_symm h.centers (h.ports j)
  retained x := by simpa using (h.retained (φ.symm x)).symm
  bank x := by simpa using (h.bank (φ.symm x)).symm
  stationary x hx := (h.stationary x hx).mono fun y hy ↦ φ.injective
    ((φ.apply_symm_apply y).trans hy.symm)

variable (hU : IsOpen U) (inside : U ⊆ R) (clear : Disjoint U K)
  (avoid : Disjoint U (height ⁻¹' levels))

include hU inside clear avoid in
private theorem local_motion (b : Centers) :
    ∃ (W : TopologicalSpace.Opens Centers) (e : SupportedAffineMotion.Changes n → Diff),
      b ∈ W ∧ ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E ↦ e z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : SupportedAffineMotion.Changes n × E ↦ (e z.1).symm z.2) ∧
      ∀ z ∈ W, Move b z (e (SupportedAffineMotion.change b z)) := by
  obtain ⟨W, e, C, O, hb, hC, sub, openO, fw, bw, out, loc⟩ :=
    SupportedAffineMotion.exists_configuration_motion hU b
  refine ⟨W, e, hb, fw, bw, fun z hz ↦ ?_⟩
  let φ := e (SupportedAffineMotion.change b z)
  have fixed : EqOn φ id Cᶜ := out _
  have invariant (S : Set E) (hs : Disjoint U S) (x : E) : φ x ∈ S ↔ x ∈ S :=
    ⟨fun h ↦ (show x = φ x from φ.injective
      (fixed (fun hc ↦ hs.symm.notMem_of_mem_left h (sub hc))).symm) ▸ h,
     fun h ↦ (fixed (fun hc ↦ hs.symm.notMem_of_mem_left h (sub hc))).symm ▸ h⟩
  exact { centers := fun i ↦ by simpa using loc z hz i _ (openO i).2
          ports := fun j ↦ (ports j).carried_of_affine hC.isClosed sub fixed
            (fun i ↦ ⟨O i, (openO i).1, (openO i).2, loc z hz i⟩)
          retained := fun x ↦ not_iff_not.mp
            (invariant Rᶜ (disjoint_compl_right_iff_subset.mpr inside) x)
          bank := invariant _ clear
          stationary := fun x hx ↦ eventuallyEq_of_mem (hC.isClosed.isOpen_compl.mem_nhds
            (fun hc ↦ avoid.notMem_of_mem_left (sub hc) hx)) fixed }

/-- Total space over the actual framed configuration space, with the subspace
topology from the configuration and all Whitney coordinate maps (F 385–398). -/
def ConfigExterior := {z : Centers × Readings I M n // Accept z.1 z.2}

local notation "X" => ConfigExterior (coordinates := coordinates) (ambient := ambient)
  source ports R K height levels
instance : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- Forget the chosen parametrized exterior and retain the genuine input tuple. -/
def configProjection : C(X, Centers) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtypeVal⟩

local notation "π" => configProjection source ports R K height levels
local notation "Fib" => fun b : Centers ↦ {f : Readings I M n // Accept b f}

include hU inside clear avoid in
private theorem exists_product (b : Centers) :
    ∃ W : TopologicalSpace.Opens Centers, b ∈ W ∧
      Nonempty (FibrewiseQuotient.Chart π
        (fun x y : X ↦ π x = π y ∧ Same x.val.2 y.val.2) W (Fib b)
        (fun f g ↦ Same f.val g.val)) := by
  obtain ⟨W, e, hb, fw, bw, carry⟩ := local_motion ports R K height levels hU inside clear avoid b
  let d := SupportedAffineMotion.change b
  let φ (w : W) := e (d w.val)
  have centers (w : W) : φ w ∘ pos b = pos w.val := funext (carry w.val w.property).centers
  let get (z : π ⁻¹' (W : Set Centers)) : W := ⟨π z.val, z.property⟩
  have cget : Continuous get := ((π).continuous.comp continuous_subtypeVal).subtype_mk _
  let take (z : π ⁻¹' (W : Set Centers)) : Fib b :=
    ⟨_, z.val.property.push source ports R K height levels
      ((carry _ (get z).property).inverse ports R K height levels)⟩
  let put (z : W × Fib b) : π ⁻¹' (W : Set Centers) := ⟨⟨(z.1.val, push (pos b) (φ z.1) z.2.val),
    z.2.property.push source ports R K height levels (carry _ z.1.property)⟩, z.1.property⟩
  have cf := continuous_push (I := I) (M := M) e (fun _ ↦ pos b) fw (fun _ ↦ contDiff_const)
  have cb := continuous_push (I := I) (M := M) (fun p ↦ (e p).symm)
    (fun p ↦ e p ∘ pos b) bw (fun i ↦ fw.comp (contDiff_id.prodMk (contDiff_const (c := pos b i))))
  have cd : Continuous d := SupportedAffineMotion.continuous_change b
  have read : Continuous (fun z : π ⁻¹' (W : Set Centers) ↦ (d (get z).val, z.val.val.2)) :=
    (cd.comp (continuous_subtypeVal.comp cget)).prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have write : Continuous (fun z : W × Fib b ↦ (d z.1.val, z.2.val)) :=
    (cd.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  let chart : (π ⁻¹' (W : Set Centers)) ≃ₜ W × Fib b := by
    refine {
     toFun := fun z ↦ (get z, take z)
     invFun := put
     left_inv := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
     right_inv := fun z ↦ Prod.ext rfl (Subtype.ext ?_)
     continuous_toFun := cget.prodMk (((cb.comp read).congr ?_).subtype_mk _)
     continuous_invFun := (((continuous_subtypeVal.comp continuous_fst).prodMk
       (cf.comp write)).subtype_mk _).subtype_mk _ }
    · change push (pos b) (φ (get z))
        (push (pos (get z).val) (φ (get z)).symm z.val.val.2) = _
      have invcs : (φ (get z)).symm ∘ pos (get z).val = pos b :=
        funext ((carry _ (get z).property).inverse ports R K height levels).centers
      simpa only [invcs, Diffeomorph.symm_symm] using
        push_inverse (pos (get z).val) (φ (get z)).symm z.val.val.2
    · change push (pos z.1.val) (φ z.1).symm (push (pos b) (φ z.1) z.2.val) = _
      simpa only [centers z.1] using push_inverse (pos b) (φ z.1) z.2.val
    · intro z
      exact congrArg (fun c ↦ push c (φ (get z)).symm z.val.val.2) (centers (get z))
  refine ⟨W, hb, ⟨⟨chart, fun _ ↦ rfl, ?_⟩⟩⟩
  rintro ⟨⟨⟨z, f⟩, hf⟩, hz⟩ ⟨⟨⟨z', g⟩, hg⟩, hz'⟩
  change (z = z' ∧ Same f g) ↔
    (⟨z, hz⟩ : W) = ⟨z', hz'⟩ ∧ Same (push (pos z) (φ ⟨z, hz⟩).symm f)
      (push (pos z') (φ ⟨z', hz'⟩).symm g)
  constructor
  · rintro ⟨rfl, hs⟩
    exact ⟨rfl, hs.push _ _⟩
  · rintro ⟨he, hs⟩
    obtain rfl := congrArg Subtype.val he
    let ψ := (φ ⟨z, hz⟩).symm
    have back := hs.push (ψ ∘ pos z) ψ.symm
    exact ⟨rfl, (push_inverse (pos z) ψ f) ▸ (push_inverse (pos z) ψ g) ▸ back⟩

include hU inside clear avoid in
/-- F 381–398. Over the entire Euclidean framed input configuration space, the
prescribed several-centre tangle projection is Serre. The strand can meet
different exceptional spheres and cross the fixed physical levels. -/
theorem serreFibration_configProjection :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (configProjection (coordinates := coordinates) (ambient := ambient)
        source ports R K height levels)) := by
  classical
  choose W hb charts using exists_product source ports R K height levels hU inside clear avoid
  exact FibrewiseQuotient.serreFibration_representatives π W hb Fib
    (fun b ↦ (charts b).some.chart) (fun b ↦ (charts b).some.base)

/-- F 319–324, 392–398. Quotient the whole marked space by a single
source reparametrization and equality of its normal classes in every chart. -/
def geometricConfigProjection := FibrewiseQuotient.projection π
  (fun x y : X ↦ π x = π y ∧ Same x.val.2 y.val.2) (fun _ _ h ↦ h.1)

include hU inside clear avoid in
/-- F 392–398. On the geometric quotient over the full Euclidean framed
configuration space, cube homotopies lift with all physical levels held fixed. -/
theorem serreFibration_geometricConfigProjection :
    TauCeti.TopCat.serreFibrations (_root_.TopCat.ofHom
      (geometricConfigProjection (coordinates := coordinates) (ambient := ambient)
        source ports R K height levels)) := by
  classical
  choose W hb charts using exists_product source ports R K height levels hU inside clear avoid
  exact FibrewiseQuotient.serreFibration_projection π _ _ W hb Fib
    (fun _ f g ↦ Same f.val g.val) (fun b ↦ (charts b).some)

end ExoticS4.Annular.SimultaneousPolarMotion
