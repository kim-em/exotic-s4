module

public import ExoticS4.External.DiffTop
public import ExoticS4.Lib.Annular.EmptyInput
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Topology.Homotopy.HurewiczFibration.Numerable

/-!
# Interior input sections for framed exteriors

Supported isotopies are taken in the allowed open region, so fixed cuts and
protected collars outside it remain fixed. A continuous ambient action on the
prescribed exterior supplies the transport of its collar markings.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Annular

open Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {K N : Type} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) K}
  [IsManifold I ∞ N] [T2Space N] [SecondCountableTopology N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}

local notation "BallInputs" => PositiveInputConfiguration n (U : Set N) disc ambient
local notation "FrameInputs" => LinearInputConfiguration n (U : Set N) coordinates ambient

/-- F 385–398. The continuous base comparison for positive and infinitesimal
inputs in any allowed open interior region, including fixed-cut chambers. -/
theorem positiveInputJet_isWeakHomotopyEquivalence (hU : (U : Set N) ⊆ I.interior N)
    (frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin)
    (hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
      disc.orientationAt inputDiscOrigin) :
    (⟨positiveInputJet frame hframe, continuous_positiveInputJet frame hframe⟩ :
      C(BallInputs, FrameInputs)).IsWeakHomotopyEquivalence := by
  cases n with
  | zero =>
    exact (positiveInputJetZero (J := I) (ambient := ambient) (U := (U : Set N))
      frame hframe).isWeakHomotopyEquivalence
  | succ n =>
    exact External.DiffTop.isWeakHomotopyEquivalence_positiveInputJet
      (I := I) (ambient := ambient) (n := n) hU frame hframe
      (continuous_positiveInputJet frame hframe)

variable [CompactSpace N]

local notation "Fixer" => Diffeomorph.fixingSubgroup (I := I) (n := (∞ : ℕ∞ω)) (U : Set N)ᶜ

omit [T2Space N] [SecondCountableTopology N] in
private theorem exists_section_in_fixer {B : Type*} [TopologicalSpace B]
    {carries : (N ≃ₘ⟮I, I⟯ N) → B → B → Prop}
    (h : HasSupportedLocalInputMotions B U carries) (b : B) :
    ∃ (W : TopologicalSpace.Opens B), b ∈ W ∧
      ∃ s : C(W, Fixer), ∀ z : W, carries (s z).val b z := by
  obtain ⟨W, hb, L, Φ, -, hLU, hΦ, -, -, -, hfix, hcarry⟩ := h b
  let s : W → Fixer := fun z => ⟨Φ z 1, Diffeomorph.mem_fixingSubgroup_iff.mpr
    (fun y hy => hfix z 1 y (fun hyL => hy (hLU hyL)))⟩
  have hcont : Continuous s := (Diffeomorph.continuous_weakWhitney_iff.mpr
    (hΦ.comp (continuous_id.prodMk (continuous_const (y := (1 : unitInterval)))))).subtype_mk _
  exact ⟨W, hb, ⟨s, hcont⟩, hcarry⟩

/-- F 387–398. Local ambient transport of framed centres preserves the entire
input derivative. The defining equation can be used on exceptional spheres
before building a topology on the total space of moving blown-up exteriors. -/
theorem exists_framedCenterSection (hU : (U : Set N) ⊆ I.interior N) (b : FrameInputs) :
    ∃ (W : TopologicalSpace.Opens FrameInputs), b ∈ W ∧
      ∃ s : C(W, Fixer), ∀ (z : W) (i : Fin n),
        ∃ h : (s z).val (b.val i).proj = (z.val.val i).proj,
        ∀ v, (h ▸ mfderiv I I (s z).val (b.val i).proj ((b.val i).frameEquiv v)) =
          (z.val.val i).frameEquiv v := by
  have hsections : HasSupportedLinearSections n U coordinates ambient := by
    cases n with
    | zero => exact hasSupportedLinearSections_zero (J := I) (ambient := ambient) U
    | succ n => exact External.DiffTop.hasSupportedLinearSections_interior hU
  exact exists_section_in_fixer hsections b

section PositiveExterior

variable {H M ι : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ ℝ H} [IsManifold J ∞ M]
  (source : SourceCollars J M ι)
  (ports : PositiveInputConfiguration n (U : Set N) disc ambient → TargetCollars I N ι)

local notation "Exterior" =>
  PositiveFramedExterior (M := M) (N := N) (IM := J) (IN := I) source ports
local notation "projection" => positiveInputs (M := M) (N := N) (IM := J) (IN := I) source ports

variable [MulAction
    (Diffeomorph.fixingSubgroup (I := I) (n := (∞ : ℕ∞ω)) (U : Set N)ᶜ)
    (PositiveFramedExterior source ports)]
  [ContinuousSMul
    (Diffeomorph.fixingSubgroup (I := I) (n := (∞ : ℕ∞ω)) (U : Set N)ᶜ)
    (PositiveFramedExterior source ports)]

/-- F 391–398. A continuous ambient transport of the prescribed exterior that
postcomposes input embeddings gives a local product over the positive input
space. The fiber is the existing framed tangle space in the reference complement.
The product allows an empty reference fiber. -/
theorem exists_positiveExteriorLocalProduct (hU : (U : Set N) ⊆ I.interior N)
    (htransport : ∀ (g : Fixer) (a : Exterior) (i : Fin n) (x : D₃),
      (projection (g • a)).val i x = g.val ((projection a).val i x))
    (b : BallInputs) :
    ∃ (W : TopologicalSpace.Opens BallInputs), b ∈ W ∧
      ∃ e : {a : Exterior // projection a ∈ W} ≃ₜ
          W × FramedExterior source (ports b) b.complementRegion b.complementBank,
        ∀ a, (e a).1.val = projection a := by
  have hsections : HasSupportedBallSections n U disc ambient := by
    cases n with
    | zero => exact hasSupportedBallSections_zero (J := I) (ambient := ambient) U
    | succ n => exact External.DiffTop.hasSupportedBallSections_interior hU
  obtain ⟨W, hb, s, hs⟩ := exists_section_in_fixer hsections b
  have hforward (z : W) (a : Exterior) (ha : projection a = b) :
      projection (s z • a) = z.val := by
    exact Subtype.ext (funext fun i => ContMDiffMap.ext fun x =>
      (htransport (s z) a i x).trans (ha.symm ▸ hs z i x))
  have hback (z : W) (a : Exterior) (ha : projection a = z.val) :
      projection ((s z)⁻¹ • a) = b := by
    exact Subtype.ext (funext fun i => ContMDiffMap.ext fun x =>
      (htransport (s z)⁻¹ a i x).trans
        (ha.symm ▸ (hs z i x) ▸ (s z).val.symm_apply_apply (b.val i x)))
  let base : C({a : Exterior // projection a ∈ W}, W) :=
    ⟨fun a => ⟨projection a.val, a.property⟩,
      ((projection : C(Exterior, BallInputs)).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let toReference :
      C({a : Exterior // projection a ∈ W}, W × {a : Exterior // projection a = b}) :=
    ⟨fun a => (base a, ⟨(s (base a))⁻¹ • a.val, hback (base a) a.val rfl⟩),
      base.continuous.prodMk
        (((s.continuous.comp base.continuous).inv.smul continuous_subtypeVal).subtype_mk _)⟩
  let fromReference :
      C(W × {a : Exterior // projection a = b}, {a : Exterior // projection a ∈ W}) :=
    ⟨fun p => ⟨s p.1 • p.2.val, (hforward p.1 p.2.val p.2.property).symm ▸ p.1.property⟩,
      ((s.continuous.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩
  have hright (p : W × {a : Exterior // projection a = b}) :
      toReference (fromReference p) = p := by
    have hz : base (fromReference p) = p.1 :=
      Subtype.ext (hforward p.1 p.2.val p.2.property)
    exact Prod.ext hz (Subtype.ext
      ((congrArg (fun z : W => (s z)⁻¹ • (s p.1 • p.2.val)) hz).trans
        (inv_smul_smul (s p.1) p.2.val)))
  let e : {a : Exterior // projection a ∈ W} ≃ₜ W × {a : Exterior // projection a = b} :=
    { toFun := toReference
      invFun := fromReference
      left_inv := fun a => Subtype.ext (smul_inv_smul (s (base a)) a.val)
      right_inv := hright
      continuous_toFun := toReference.continuous
      continuous_invFun := fromReference.continuous }
  exact ⟨W, hb,
    e.trans ((Homeomorph.refl W).prodCongr (positiveExteriorFiber source ports b)), fun _ => rfl⟩

/-- F 391–398. The compatible positive exterior projection is a Serre fibration.
For a lifting problem, pull the local products back to the compact metrizable
parameter cylinder and apply local-to-global lifting there. -/
theorem serreFibration_positiveInputs_interior
    (hU : (U : Set N) ⊆ I.interior N)
    (htransport : ∀ (g : Fixer) (a : Exterior) (i : Fin n) (x : D₃),
      (projection (g • a)).val i x = g.val ((projection a).val i x)) :
    TopCat.serreFibrations (_root_.TopCat.ofHom projection) := by
  choose W hb e he using fun b =>
    exists_positiveExteriorLocalProduct source ports hU htransport b
  refine TopCat.mem_serreFibrations_iff_cube.mpr fun k f H hH => ?_
  let A := Fin k → unitInterval
  let Cylinder := unitInterval × A
  let Pullback := {q : Cylinder × Exterior // H q.1 = projection q.2}
  let p : Pullback → Cylinder := fun q => q.val.1
  let toExterior : C(Pullback, Exterior) :=
    ⟨fun q => q.val.2, continuous_snd.comp continuous_subtypeVal⟩
  let V (b : BallInputs) : Set Cylinder := H ⁻¹' (W b : Set BallInputs)
  have hp : IsHurewiczFibration.{0} p := by
    refine isHurewiczFibration_of_isOpenCover (U := V)
      (continuous_fst.comp continuous_subtypeVal)
      (fun b => (W b).isOpen.preimage H.continuous)
      (fun z => ⟨H z, hb (H z)⟩) ?_
    intro b
    have hlocal : IsHurewiczFibration.{0}
        ((W b : Set BallInputs).restrictPreimage (projection : Exterior → BallInputs)) := by
      have heq : (W b : Set BallInputs).restrictPreimage (projection : Exterior → BallInputs) =
          Prod.fst ∘ e b := funext fun a => Subtype.ext (he b a).symm
      exact heq.symm ▸ (isHurewiczFibration_fst _).comp_homeomorph (e b)
    refine isHurewiczFibration_iff.mpr
      ⟨((continuous_fst.comp continuous_subtypeVal).comp continuous_subtypeVal).subtype_mk _,
        fun X _ start h hstart => ?_⟩
    let start' : C(X, Exterior) := toExterior.comp ((ContinuousMap.subtypeVal _).comp start)
    let h' : C(unitInterval × X, BallInputs) := H.comp ((ContinuousMap.subtypeVal _).comp h)
    obtain ⟨g, hg, hg₀⟩ := (hlocal.hasHomotopyLiftingProperty X).exists_lift_of_mem
      start' h' (fun z => (h z).property) (fun x =>
        (congrArg (fun z : V b => H z.val) (hstart x)).trans (start x).val.property)
    exact ⟨⟨fun z => ⟨⟨((h z).val, g z), (congrFun hg z).symm⟩, (h z).property⟩,
        by fun_prop⟩, funext fun _ => rfl, fun x =>
      Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (hstart x)) (hg₀ x)))⟩
  let start : C(A, Pullback) := ⟨fun a => ⟨((0, a), f a), hH a⟩, by fun_prop⟩
  obtain ⟨g, hg, hg₀⟩ := hp.hasHomotopyLiftingProperty A start
    (ContinuousMap.id Cylinder) (fun _ => rfl)
  exact ⟨toExterior.comp g, funext fun z =>
      (g z).property.symm.trans (congrArg H (congrFun hg z)),
    fun a => congrArg toExterior (hg₀ a)⟩

end PositiveExterior

end ExoticS4.Annular
