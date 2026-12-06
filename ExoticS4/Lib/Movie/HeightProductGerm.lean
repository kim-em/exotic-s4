/-
The full height-product germ at a retained cut collar (F l.589–598, 698–700).
-/
module

public import ExoticS4.Lib.Movie.FramedCutCollar
public import ExoticS4.Lib.Movie.Continuation

/-! # Protected height-product germs and their transverse vertical directions -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4}

/-- F l.589–598, 698–700 and T8: in one smooth ambient product chart near
the contact, the height is the last coordinate and both the carrier and the
ordered defining map are pulled back from the spatial slice. The framing
equation holds on the full ambient germ, including off the carrier. -/
def HasHeightProductGerm (height : X → ℝ) (carrier : Set X) (framing : X → E2)
    (x : X) : Prop :=
  ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace (Fin 3 → ℝ) B)
    (χ : B × ℝ → X) (z : B × ℝ),
    IsLocalDiffeomorphAt (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ χ z ∧ χ z = x ∧
    ∀ᶠ w in 𝓝 z, height (χ w) = w.2 ∧
      (χ w ∈ carrier ↔ χ (w.1, z.2) ∈ carrier) ∧
      framing (χ w) = framing (χ (w.1, z.2))

/-- F l.698–700: the vertical curve of the full product germ has coordinate
height as parameter, a constant framing and constant carrier membership. -/
theorem HasHeightProductGerm.exists_vertical_curve
    {height : X → ℝ} {carrier : Set X} {framing : X → E2} {x : X}
    (h : HasHeightProductGerm height carrier framing x) (hx : x ∈ carrier) :
    ∃ γ : ℝ → X, γ (height x) = x ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ (height x) ∧
      ∀ᶠ t in 𝓝 (height x), height (γ t) = t ∧ γ t ∈ carrier ∧ framing (γ t) = framing x := by
  exact
    let ⟨B, _, _, χ, z, hχ, hzx, hprod⟩ := h
    have hheight : height x = z.2 := hzx ▸ (hprod.self_of_nhds).1
    have hz : (z.1, height x) = z := Prod.ext rfl hheight
    have hpath : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun t => (z.1, t)) (height x) := contMDiffAt_const.prodMk contMDiffAt_id
    ⟨fun t => χ (z.1, t), (congrArg χ hz).trans hzx,
      (hz.symm ▸ hχ.contMDiffAt).comp (height x) hpath,
      ((show Tendsto (fun t : ℝ => (z.1, t)) (𝓝 (height x)) (𝓝 z) from
        hz ▸ hpath.continuousAt).eventually hprod).mono fun t ht =>
          ⟨ht.1, ht.2.1.mpr (hzx.symm ▸ hx), ht.2.2.trans (congrArg framing hzx)⟩⟩

private theorem mfderiv_section_apply_one
    {E N M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
    {I : ModelWithCorners ℝ E N} [TopologicalSpace M] [ChartedSpace N M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {γ : ℝ → M} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {g : ℝ → V}
    (he : f ∘ γ =ᶠ[𝓝 t] g) :
    (mfderiv I 𝓘(ℝ, V) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) : V) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) g t 1 := by
  exact congrArg (fun L : ℝ →L[ℝ] V => L 1)
    ((mfderiv_comp t hf hγ).symm.trans he.mfderiv_eq)

/-- F l.698–700: a framed product germ on a protected region supplies joint
transversality, using the actual submersion of the ordered framing. -/
theorem HasHeightProductGerm.joint_surjective
    {height : X → ℝ} {S : SurfaceData X} {hole : Set X} {x : X}
    (h : HasHeightProductGerm height S.carrier S.f x) (hx : x ∈ S.carrier)
    (hS : IsFramedSurface S hole) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height) :
    Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x)) := by
  exact
    let ⟨γ, hγx, hγ, hcurve⟩ := h.exists_vertical_curve hx
    let A : E4 →L[ℝ] E2 := mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x
    let B : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x
    let v : E4 := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) γ (height x) 1
    have hγd := hγ.mdifferentiableAt (by simp)
    have hf := (hS.smooth.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have hA : A v = 0 :=
      (congrArg (fun z => (mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f z v : E2)) hγx).symm.trans (by
        simpa only [mfderiv_const, zero_apply] using!
          mfderiv_section_apply_one (hγx.symm ▸ hf.mdifferentiableAt (by simp)) hγd
            (show S.f ∘ γ =ᶠ[𝓝 (height x)] fun _ => S.f x from hcurve.mono fun _ ht => ht.2.2))
    have hB : B v = (1 : ℝ) :=
      (congrArg (fun z => (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height z v : ℝ)) hγx).symm.trans (by
        simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using!
          mfderiv_section_apply_one ((hh (γ (height x))).mdifferentiableAt (by simp)) hγd
            (show height ∘ γ =ᶠ[𝓝 (height x)] id from hcurve.mono fun _ ht => ht.1))
    fun (y : E2 × ℝ) =>
      let ⟨w, hw⟩ := hS.submersion x hx y.1
      let u : E4 := w
      have hu : A u = y.1 := hw
      ⟨u + (y.2 - B u) • v, Prod.ext
        (show A (u + (y.2 - B u) • v) = y.1 by
          rw [map_add, map_smul, hA, smul_zero, add_zero, hu])
        (show B (u + (y.2 - B u) • v) = y.2 by
          rw [map_add, map_smul, hB, smul_eq_mul, mul_one, add_sub_cancel])⟩

/-- F l.698–700: a product collar exact on the carrier gives a regular height
in any smooth embedded parametrization of that carrier. -/
theorem HasHeightProductGerm.isRegularPoint_comp
    {E N M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
    {I : ModelWithCorners ℝ E N} [TopologicalSpace M] [ChartedSpace N M]
    {height : X → ℝ} {framing : X → E2} {ι : M → X} {x : M}
    (h : HasHeightProductGerm height (range ι) framing (ι x))
    (hι : Manifold.IsSmoothEmbedding I (𝓡 4) ∞ ι)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height) :
    IsRegularPoint I 𝓘(ℝ, ℝ) (height ∘ ι) x := by
  exact
    let ⟨γ, hγx, hγ, hcurve⟩ := h.exists_vertical_curve (mem_range_self x)
    let a := height (ι x)
    letI : Nonempty M := ⟨x⟩
    let δ := Function.invFun ι ∘ γ
    have hδx : δ a = x :=
      (congrArg (Function.invFun ι) hγx).trans
        (Function.leftInverse_invFun hι.isEmbedding.injective x)
    have hinv : ι ∘ δ =ᶠ[𝓝 a] γ := hcurve.mono fun _ ht => Function.invFun_eq ht.2.1
    have hδ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ δ a :=
      hι.contMDiffAt_iff_comp.2 (hγ.congr_of_eventuallyEq hinv)
    have hid : (height ∘ ι) ∘ δ =ᶠ[𝓝 a] id :=
      (hinv.and hcurve).mono fun t ht => (congrArg height ht.1).trans ht.2.1
    let v : E := mfderiv 𝓘(ℝ, ℝ) I δ a 1
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) (height ∘ ι) x
    have hunit : L v = 1 :=
      (congrArg (fun z => (mfderiv I 𝓘(ℝ, ℝ) (height ∘ ι) z v : ℝ)) hδx).symm.trans (by
        simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using!
          mfderiv_section_apply_one ((hh.comp hι.contMDiff (δ a)).mdifferentiableAt (by simp))
            (hδ.mdifferentiableAt (by simp)) hid)
    isRegularPoint_iff.mpr fun (r : ℝ) =>
      ⟨r • v, show L (r • v) = r by rw [map_smul, hunit, smul_eq_mul, mul_one]⟩

/-- F l.692–713: the ambient bicollar of a regular cut gives a full
height-product germ at every cut-sheet point away from the closed holes.
This uses the actual zero-set description of the sheet on the open collar. -/
theorem hasHeightProductGerm_of_framedCutCollar
    {S : SurfaceData X} {hole : Set X} (hS : IsFramedSurface S hole) {height : X → ℝ}
    {U : TopologicalSpace.Opens X}
    [ChartedSpace (Fin 3 → ℝ) {b : X // height b = 0}]
    (Φ : PartialDiffeomorph (𝓡 4) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, ℝ)) U
      ({b : X // height b = 0} × ℝ) ∞)
    (hbase : ∀ b : {b : X // height b = 0}, (Φ.symm (b, 0) : X) = b)
    (hheight : ∀ p ∈ Φ.target, height (Φ.symm p : X) = p.2)
    {W : Set U} (hW : IsOpen W)
    (hframe : EqOn (fun y : U => S.f (Φ y).1) (fun y : U => S.f y) W)
    {x : U} (hx : x ∈ Φ.source) (hxW : x ∈ W) (hxS : (x : X) ∈ S.carrier)
    (hxheight : height x = 0) (hxhole : (x : X) ∉ closure hole) :
    HasHeightProductGerm height S.carrier S.f x := by
  exact
    let B := {b : X // height b = 0}
    let z := Φ x
    let χ : B × ℝ → X := Subtype.val ∘ Φ.symm
    have hz := Φ.map_source hx
    have hχx : χ z = (x : X) := congrArg Subtype.val (Φ.left_inv hx)
    have hz₂ : z.2 = 0 := (hheight z hz).symm.trans ((congrArg height hχx).trans hxheight)
    have hloc := (Φ.symm.isLocalDiffeomorphAt _ _ ∞ (show z ∈ Φ.target from hz)).comp
      (hg := isLocalDiffeomorph_subtype_val (I := 𝓡 4) (n := ∞) (Φ.symm z))
    have hback : ∀ᶠ p in 𝓝 z, p ∈ Φ.target ∧ Φ.symm p ∈ W :=
      (show ∀ᶠ p in 𝓝 z, p ∈ Φ.target from Φ.open_target.mem_nhds hz).and
        (((Φ.symm.contMDiffOn z hz).contMDiffAt (Φ.open_target.mem_nhds hz)).continuousAt.eventually
          (hW.mem_nhds ((Φ.left_inv hx).symm ▸ hxW)))
    have hzero : ∀ᶠ y in 𝓝 (x : X), y ∈ S.carrier ↔ S.f y = 0 :=
      ((hS.zeros.filter_mono (nhds_le_nhdsSet hxS)).and
        (isClosed_closure.isOpen_compl.mem_nhds hxhole)).mono fun y hy =>
          ⟨hS.f_eq_zero y, fun hf => (hy.1 hf).resolve_right
            (fun hh => hy.2 (subset_closure hh))⟩
    have hanch (w : B × ℝ) : χ (w.1, z.2) = w.1 := by
      simpa only [χ, Function.comp_apply, hz₂] using hbase w.1
    have hχ0 : Tendsto χ (𝓝 z) (𝓝 (x : X)) := hχx ▸ hloc.contMDiffAt.continuousAt
    have hχbase : Tendsto (fun w : B × ℝ => (w.1 : X)) (𝓝 z) (𝓝 (x : X)) :=
      (show (z.1 : X) = (x : X) from (hanch z).symm.trans hχx) ▸
        (continuous_subtypeVal.comp continuous_fst).continuousAt
    ⟨B, inferInstance, inferInstance, χ, z, hloc, hχx,
      ((hback.and (hχ0.eventually hzero)).and (hχbase.eventually hzero)).mono fun w hw =>
        have hfr : S.f (χ w) = S.f (w.1 : X) :=
          (hframe hw.1.1.2).symm.trans
            (congrArg (fun p : B × ℝ => S.f p.1) (Φ.right_inv hw.1.1.1))
        ⟨hheight w hw.1.1.1, by rw [hanch, hw.1.2, hw.2, hfr],
          hfr.trans (congrArg S.f (hanch w)).symm⟩⟩

end ExoticS4.Movie
