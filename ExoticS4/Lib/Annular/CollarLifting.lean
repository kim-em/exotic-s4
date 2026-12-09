module

public import ExoticS4.Lib.Annular.FramedExterior
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

/-!
# Prescribed markings and lifting paths of input embeddings

F l.319–324 and l.391–398 transport the product germs as part of the input data.
In the general positive exterior space the function assigning target collars has
no regularity hypothesis. Path lifting forces every marked endpoint to move
continuously along paths starting under a framed exterior. In particular the two
tangent representatives of a realized endpoint frame must remain distinct.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

universe u

variable {V K N H M ι : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace K] {J : ModelWithCorners ℝ V K}
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [TopologicalSpace H] {I : ModelWithCorners ℝ ℝ H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "D₃" => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
variable {n : ℕ} {U : Set N} {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation J N (Fin 3)}

variable {source : SourceCollars I M ι}
  {ports : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι}

omit [IsManifold I ∞ M] in
/-- An endpoint of a matched product germ is the value of the exterior core on
the corresponding source endpoint (F l.317–324). -/
theorem positiveExterior_ray_zero (a : PositiveFramedExterior source ports) (i : ι) :
    (ports a.val.1).ray i 0 = a.val.2.1 (source.endpoint i) := by
  obtain ⟨_, hm⟩ := a.property.2.2.2
  simpa only [source.ray_zero] using ((hm i).self_of_nhds).choose

/-- Endpoint evaluation in the total exterior space is continuous even for an
arbitrary choice of target collars (F l.319–324). -/
theorem continuous_positiveExterior_ray_zero (i : ι) :
    Continuous (fun a : PositiveFramedExterior source ports => (ports a.val.1).ray i 0) := by
  simp only [positiveExterior_ray_zero]
  apply ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
    ((continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk continuous_const)

/-- F l.393–398. If the positive projection is a Serre fibration, the prescribed
endpoint of each collar varies continuously along every input path starting under
a given exterior, including in a fixed chamber. -/
theorem continuous_ray_zero_along_path_of_serre
    (hp : TopCat.serreFibrations (TopCat.ofHom (positiveInputs source ports)))
    (a : PositiveFramedExterior source ports) {b : PositiveInputConfiguration n U disc ambient}
    (γ : Path (positiveInputs source ports a) b) (i : ι) :
    Continuous (fun t => (ports (γ t)).ray i 0) := by
  obtain ⟨G, -, hG⟩ := TopCat.exists_path_lift_of_mem_serreFibrations hp γ
  exact ((continuous_positiveExterior_ray_zero (source := source) (ports := ports) i).comp
    G.continuous).congr fun t => congrArg (fun z => (ports z).ray i 0) (congrFun hG t)

omit [IsManifold I ∞ M] in
/-- F l.317–319. The two prescribed tangent representatives at every realized
endpoint are different, since their classes form a linearly independent frame. -/
theorem positiveExterior_frame_zero_ne (a : PositiveFramedExterior source ports) (i : ι) :
    (ports a.val.1).frame i 0 0 ≠ (ports a.val.1).frame i 1 0 := by
  intro he
  obtain ⟨h, hm⟩ := a.property.2.2.2
  obtain ⟨hy, hv⟩ := (hm i).self_of_nhds
  obtain ⟨h', hlin⟩ := a.property.1.2
  apply (by decide : (0 : Fin 2) ≠ 1)
  apply (hlin (source.ray i 0)).1.injective
  refine (hv 0).trans (Eq.trans ?_ (hv 1).symm)
  congr 1

/-- F l.393–398. From any populated marked input and any path to a distinct input,
one can choose target collars that agree at the starting input and preserve the
given rays everywhere, but for which the positive projection does not lift paths.
At the destination the two target tangent representatives have been made equal.
This tests the unrestricted assignment of target collars in the Lean model. -/
theorem exists_nonSerre_same_rays (a : PositiveFramedExterior source ports) (i : ι)
    {b : PositiveInputConfiguration n U disc ambient}
    (γ : Path (positiveInputs source ports a) b) (hb : b ≠ a.val.1) :
    ∃ q : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι,
      q a.val.1 = ports a.val.1 ∧ (∀ x, (q x).ray = (ports x).ray) ∧
        ¬ TopCat.serreFibrations (TopCat.ofHom (positiveInputs source q)) := by
  classical
  let bad (x : PositiveInputConfiguration n U disc ambient) : TargetCollars J N ι :=
    { ray := (ports x).ray
      frame := fun j _ => (ports x).frame j 0
      frame_base := fun j _ t => (ports x).frame_base j 0 t }
  let q (x : PositiveInputConfiguration n U disc ambient) :=
    if x = a.val.1 then ports x else bad x
  have hq : q a.val.1 = ports a.val.1 := by simp [q]
  refine ⟨q, hq, fun x => ?_, fun hp => ?_⟩
  · by_cases hx : x = a.val.1 <;> simp [q, hx, bad]
  · let a' : PositiveFramedExterior source q :=
      ⟨a.val, a.property.1, a.property.2.1, a.property.2.2.1, hq.symm ▸ a.property.2.2.2⟩
    obtain ⟨G, -, hG⟩ := TopCat.exists_path_lift_of_mem_serreFibrations (e := a') hp γ
    have hend : (G 1).val.1 = b := (congrFun hG 1).trans γ.target
    have hframe := positiveExterior_frame_zero_ne (G 1) i
    rw [hend, show q b = bad b by simp [q, hb]] at hframe
    exact hframe rfl

/-- F l.319–324 and l.393–398. Even if every profile is realized, switching its
marking at one configuration can prevent path lifting. Start with a realized
exterior and a second family realized over every input. If their endpoints differ
at the initial input and the second endpoint varies continuously along an input
path leaving that input arbitrarily near time zero, the switched projection is
surjective and fails to be a Serre fibration. -/
theorem exists_surjective_nonSerre_of_endpoint_switch [T2Space N]
    (a : PositiveFramedExterior source ports)
    (other : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι)
    (hsurj : Surjective (positiveInputs source other))
    {b : PositiveInputConfiguration n U disc ambient} (γ : Path (positiveInputs source ports a) b)
    (hvisits : ∃ᶠ t in 𝓝 (0 : unitInterval), γ t ≠ a.val.1) (i : ι)
    (hother : ContinuousAt (fun t => (other (γ t)).ray i 0) 0)
    (hne : (ports a.val.1).ray i 0 ≠ (other a.val.1).ray i 0) :
    ∃ q : PositiveInputConfiguration n U disc ambient → TargetCollars J N ι,
      q a.val.1 = ports a.val.1 ∧ (∀ x ≠ a.val.1, q x = other x) ∧
      Surjective (positiveInputs source q) ∧
        ¬ TopCat.serreFibrations (TopCat.ofHom (positiveInputs source q)) := by
  classical
  let q (x : PositiveInputConfiguration n U disc ambient) :=
    if x = a.val.1 then ports x else other x
  have hq : q a.val.1 = ports a.val.1 := by simp [q]
  have hrest (x) (hx : x ≠ a.val.1) : q x = other x := ite_eq_right hx
  let a' : PositiveFramedExterior source q :=
    ⟨a.val, a.property.1, a.property.2.1, a.property.2.2.1, hq.symm ▸ a.property.2.2.2⟩
  refine ⟨q, hq, hrest, ?_, fun hp => ?_⟩
  · intro x
    by_cases hx : x = a.val.1
    · exact ⟨a', hx.symm⟩
    obtain ⟨e, he⟩ := hsurj x
    have heq := hrest e.val.1 (fun hh => hx (he.symm.trans hh))
    exact ⟨⟨e.val, e.property.1, e.property.2.1, e.property.2.2.1,
      heq.symm ▸ e.property.2.2.2⟩, he⟩
  · have h := (continuous_ray_zero_along_path_of_serre hp a' γ i).continuousAt (x := 0)
    have h₀ : γ 0 = a.val.1 := γ.source
    have hsep : (q (γ 0)).ray i 0 ≠ (other (γ 0)).ray i 0 := by rwa [h₀, hq]
    have hev := (h.prodMk hother).preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hsep)
    obtain ⟨t, ht, hneq⟩ := (hvisits.and_eventually hev).exists
    exact hneq (congrArg (fun z : TargetCollars J N ι => z.ray i 0) (hrest _ ht))

end ExoticS4.Annular
