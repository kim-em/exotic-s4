module

public import ExoticS4.Lib.Annular.InputJetTopology
public import ExoticS4.Lib.Annular.ProductGermTransport
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Comparing exteriors over the centre jet

The local comparison in F l.388–393 attaches a concentric shell to a
positive exterior. The attachment is defined in an input chart. The
construction below glues compatible chart maps, identifies their restriction
to each genuine positive fibre, and applies the comparison of Serre fibrations.
The hypotheses about the infinitesimal exterior and shell attachments are
explicit. In particular, independent choices of collar markings cannot
supply the overlap identity.
-/

@[expose] public noncomputable section

open Set Function Manifold CategoryTheory TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.ExteriorProductProfile

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : V₃) 1

variable {K N : Type} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ V₃ K} [IsManifold J ∞ N]
  {n : ℕ} {U : InteriorInputRegion J N} {ι : Type}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}
  (q : ExteriorProductProfile n U ι)
  {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] (source : SourceCollars I M ι)
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}

local notation "Balls" => PositiveInputConfiguration n U.chamber disc ambient
local notation "Centers" => LinearInputConfiguration n U.chamber coordinates ambient
local notation "Ext" => q.Exterior (disc := disc) (ambient := ambient) source
local notation "proj" => q.inputs (disc := disc) (ambient := ambient) source

/-- The categorical fibre of the projection is the actual framed complement
of the positive half-radius balls (F l.392–393), with its Whitney topology. -/
def inputsFiber (b : Balls) : (_root_.TopCat.ofHom proj).fiber b ≃ₜ q.Fiber source b := by
  let take (a : {a : Ext // a.val.1 = b}) : q.Fiber source b :=
    ⟨a.val.val.2, by simpa only [← a.property, inputImages] using a.val.property⟩
  let put (f : q.Fiber source b) : {a : Ext // a.val.1 = b} :=
    ⟨⟨(b, f.val), f.property⟩, rfl⟩
  have ht : Continuous take := by
    have h : Continuous (fun a : Ext => a.val.2) := continuous_snd.comp continuous_subtypeVal
    exact (h.comp continuous_subtypeVal).subtype_mk _
  have hp : Continuous put := by
    have h : Continuous (fun f : q.Fiber source b => (b, f.val)) :=
      continuous_const.prodMk continuous_subtypeVal
    exact (h.subtype_mk _).subtype_mk _
  exact ⟨⟨take, put, fun a => Subtype.ext (Subtype.ext (Prod.ext a.property.symm rfl)),
    fun _ => rfl⟩, ht, hp⟩

variable (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
  (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin)

/-- Bundle the already continuous centre jet on the allowed interior chamber. -/
def centerJetMap : C(Balls, Centers) :=
  ⟨positiveInputJet frame hframe, continuous_positiveInputJet frame hframe⟩

local notation "jet" => centerJetMap (n := n) (U := U) (ambient := ambient) frame hframe

/-- F l.385–398, for a fixed arity and with or without held levels. Glue
continuous shell attachments defined over a cover by input charts. Their
pointwise restriction is the specified compact-family fibre comparison.
The result constructs a global map over the genuine centre jet and proves
that it is a weak equivalence. -/
theorem assemble_collarComparisons {Z : Type} [TopologicalSpace Z] (p : C(Z, Centers))
    (hpos : TopCat.serreFibrations (_root_.TopCat.ofHom proj))
    (hinf : TopCat.serreFibrations (_root_.TopCat.ofHom p))
    (hjet : (jet).IsWeakHomotopyEquivalence)
    (collar : ∀ b : Balls, C(q.Fiber source b, (_root_.TopCat.ofHom p).fiber (jet b)))
    (hcollar : ∀ b, (collar b).IsWeakHomotopyEquivalence)
    (W : Balls → TopologicalSpace.Opens Balls) (memW : ∀ b, b ∈ W b)
    (extend : ∀ b, C(proj ⁻¹' (W b : Set Balls), Z))
    (restrict : ∀ b (a : proj ⁻¹' (W b : Set Balls)),
      extend b a = (collar a.val.val.1 ⟨a.val.val.2, a.val.property⟩).val) :
    ∃ F : C(Ext, Z), p.comp F = (jet).comp proj ∧ F.IsWeakHomotopyEquivalence ∧
      ∀ b (a : proj ⁻¹' (W b : Set Balls)), F a.val = extend b a := by
  let S (b : Balls) : Set Ext := proj ⁻¹' (W b : Set Balls)
  have cover (a : Ext) : ∃ b, S b ∈ 𝓝 a :=
    ⟨proj a, ((W (proj a)).isOpen.preimage (proj).continuous).mem_nhds (memW (proj a))⟩
  have agree (b c : Balls) (a : Ext) (hb : a ∈ S b) (hc : a ∈ S c) :
      extend b ⟨a,hb⟩ = extend c ⟨a,hc⟩ :=
    (restrict b ⟨a,hb⟩).trans (restrict c ⟨a,hc⟩).symm
  let F := ContinuousMap.liftCover S extend agree cover
  have eqn (a : Ext) : F a = (collar a.val.1 ⟨a.val.2, a.property⟩).val :=
    (ContinuousMap.liftCover_coe (hφ := agree) (hS := cover)
      (⟨a,memW (proj a)⟩ : S (proj a))).trans (restrict (proj a) _)
  have comm : p.comp F = (jet).comp proj := by
    apply ContinuousMap.ext
    intro a
    change p (F a) = jet (proj a)
    rw [eqn]
    exact (collar a.val.1 ⟨a.val.2, a.property⟩).property
  have sq : CommSq (_root_.TopCat.ofHom F) (_root_.TopCat.ofHom proj)
      (_root_.TopCat.ofHom p) (_root_.TopCat.ofHom jet) := ⟨congrArg _root_.TopCat.ofHom comm⟩
  refine ⟨F, comm, TopCat.isWeakHomotopyEquivalence_of_commSq hpos hinf sq hjet ?_,
    fun b a => ContinuousMap.liftCover_coe (S := S) (φ := extend)
      (hφ := agree) (hS := cover) (i := b) a⟩
  intro b
  let e := q.inputsFiber source b
  have he : (sq.fiberMap b).hom = (collar b).comp e.toContinuousMap := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    rw [sq.fiberMap_apply_coe]
    obtain ⟨⟨⟨c,f⟩,hf⟩,hc⟩ := a
    change c = b at hc
    subst c
    exact eqn ⟨(b,f),hf⟩
  exact (congrArg ContinuousMap.IsWeakHomotopyEquivalence he).mpr
    ((hcollar b).comp e.isWeakHomotopyEquivalence)

/-- F l.385–398 in arity zero. With no exceptional spheres, the original
and infinitesimal exteriors are both the framed tangle space in the fixed
ambient complement, with the prescribed boundary coordinate charts. -/
def zeroExteriorComparison (q₀ : ExteriorProductProfile 0 U ι)
    (b₀ : PositiveInputConfiguration 0 U.chamber disc ambient) :
    q₀.Exterior (disc := disc) (ambient := ambient) source ≃ₜ q₀.Fiber source b₀ := by
  let p := _root_.TopCat.ofHom (q₀.inputs (disc := disc) (ambient := ambient) source)
  let allFiber : q₀.Exterior source ≃ₜ p.fiber b₀ :=
    { toFun := fun a => ⟨a, Subtype.ext (funext fun i => i.elim0)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtypeVal }
  exact allFiber.trans (q₀.inputsFiber source b₀)

end ExoticS4.Annular.ExteriorProductProfile
