module

public import ExoticS4.Lib.Movie.BallContracts
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam

/-!
# Splicing relative endpoint normalizations

F l.587–601. A relative normalization of each endpoint can be joined to the
original motion. The resulting ambient path is collared in time and transports
the full defining germ and each dependent label. Endpoint normalization itself
requires the regularity of the protected configuration.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}
  {F G L F' G' : Filling H X o c}
  {Φ Ψ : Diffeotopy (𝓡 4) ∞ X}
  {e : Fin F.n ≃ Fin G.n} {d : Fin G.n ≃ Fin L.n}

private theorem reverse_fixes {x : X} (h : ∀ t, Φ (t, x) = x) (t : unitInterval) :
    Φ.reverse (t, x) = x := by
  rw [Diffeotopy.reverse_apply, Φ.symm_apply_eq_self_iff.mpr (h 1), h]

private theorem concat_fixes {x : X} (hΦ : ∀ t, Φ (t, x) = x)
    (hΨ : ∀ t, Ψ (t, x) = x) (t : unitInterval) :
    Φ.concat Ψ le_rfl (t, x) = x := by
  rw [Diffeotopy.concat_apply, hΦ, hΨ]

/-- Reverse the actual ambient path and invert the input-ball correspondence,
including the full framing and ball-chart germs (F l.596–601). -/
theorem RealizesMotion.reverse (h : RealizesMotion F G Φ e) :
    RealizesMotion G F Φ.reverse e.symm := by
  obtain ⟨⟨K, hK, hfix⟩, htag, hchart, hcarrier, hgerm⟩ := h
  refine ⟨⟨K, hK, fun t x hx => reverse_fixes (fun s => hfix s x hx) t⟩,
    fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using (htag (e.symm i)).symm
  · refine (hchart (e.symm i)).mono fun y hy => ?_
    simpa only [Equiv.apply_symm_apply, Diffeotopy.final_reverse,
      Diffeomorph.symm_apply_apply] using congrArg Φ.final.symm hy.symm
  · rw [Diffeotopy.final_reverse, hcarrier, Set.image_image]
    simp only [Diffeomorph.symm_apply_apply, Set.image_id']
  · rw [Diffeotopy.final_reverse, hcarrier]
    exact (eventually_nhdsSet_image_symm Φ.final.toHomeomorph hgerm).mono fun x hx => by
      change G.surface.f (Φ.final (Φ.final.symm x)) = F.surface.f (Φ.final.symm x) at hx
      simpa only [Diffeomorph.apply_symm_apply] using hx.symm

/-- Run one realized filling motion after the other, using stationary ramps at
the endpoints and the join (F l.596–601). -/
theorem RealizesMotion.concat (hΦ : RealizesMotion F G Φ e) (hΨ : RealizesMotion G L Ψ d) :
    RealizesMotion F L (Φ.concat Ψ le_rfl) (e.trans d) := by
  obtain ⟨⟨K, hK, hfixΦ⟩, htagΦ, hchartΦ, hcarrierΦ, hgermΦ⟩ := hΦ
  obtain ⟨⟨J, hJ, hfixΨ⟩, htagΨ, hchartΨ, hcarrierΨ, hgermΨ⟩ := hΨ
  refine ⟨⟨K ∪ J, hK.union hJ, fun t x hx => concat_fixes
    (fun s => hfixΦ s x fun h => hx (Or.inl h)) (fun s => hfixΨ s x fun h => hx (Or.inr h)) t⟩,
    fun i => (htagΨ (e i)).trans (htagΦ i), fun i => ?_, ?_, ?_⟩
  · exact ((hchartΦ i).and (hchartΨ (e i))).mono fun y ⟨hyΦ, hyΨ⟩ => by
      simpa only [Equiv.trans_apply, Diffeotopy.final_concat, Diffeomorph.coe_trans,
        Function.comp_apply, hyΦ] using hyΨ
  · rw [Diffeotopy.final_concat, hcarrierΨ, hcarrierΦ, Set.image_image]
    rfl
  · rw [Diffeotopy.final_concat, eventually_nhdsSet_iff_forall]
    intro x hx
    have hx' : Φ.final x ∈ G.surface.carrier := hcarrierΦ.symm ▸ mem_image_of_mem _ hx
    have hnearΦ := eventually_nhdsSet_iff_forall.mp hgermΦ x hx
    have hnearΨ := Φ.final.continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp hgermΨ _ hx')
    exact (hnearΦ.and hnearΨ).mono fun _ ⟨h₁, h₂⟩ => h₂.trans h₁

variable {β : E4 → X} {collars : Set X}

/-- Reverse a prescribed ball-supported motion with the same protected set. -/
theorem RelativeBallIsotopic.symm (h : RelativeBallIsotopic β collars F G) :
    RelativeBallIsotopic β collars G F := by
  obtain ⟨Φ, e, hΦ, hball, hcollars⟩ := h
  exact ⟨Φ.reverse, e.symm, hΦ.reverse,
    fun t x hx => reverse_fixes (fun s => hball s x hx) t,
    fun t x hx => reverse_fixes (fun s => hcollars s x hx) t⟩

/-- Consecutive normalizations in the same reading chart compose with their
relative support, full defining germ and dependent labels (F l.587–601). -/
theorem RelativeBallIsotopic.trans (hFG : RelativeBallIsotopic β collars F G)
    (hGL : RelativeBallIsotopic β collars G L) : RelativeBallIsotopic β collars F L :=
  let ⟨Φ, e, hΦ, hΦball, hΦcollar⟩ := hFG
  let ⟨Ψ, d, hΨ, hΨball, hΨcollar⟩ := hGL
  ⟨Φ.concat Ψ le_rfl, e.trans d, hΦ.concat hΨ,
    fun t x hx => concat_fixes (fun s => hΦball s x hx) (fun s => hΨball s x hx) t,
    fun t x hx => concat_fixes (fun s => hΦcollar s x hx) (fun s => hΨcollar s x hx) t⟩

/-- Splice a normalization at each end of the original comparison. The given
normalizing motions and the original motion run in sequence. The joined
family is stationary near both ends for subsequent relative perturbation
(F l.587–601 and T4). -/
theorem RelativeBallIsotopic.splice_endpoints
    (hF : RelativeBallIsotopic β collars F F')
    (hFG : RelativeBallIsotopic β collars F G)
    (hG : RelativeBallIsotopic β collars G G') :
    ∃ (Ω : Diffeotopy (𝓡 4) ∞ X) (w : Fin F'.n ≃ Fin G'.n),
      RealizesMotion F' G' Ω w ∧ Ω.IsCollared ∧
      (∀ t, ∀ x ∉ β '' Metric.ball (0 : E4) 1, Ω (t, x) = x) ∧
      ∀ t, ∀ x ∈ collars, Ω (t, x) = x := by
  obtain ⟨α, a, hα, hαball, hαcollar⟩ := hF.symm
  obtain ⟨Φ, b, hΦ, hΦball, hΦcollar⟩ := hFG
  obtain ⟨Ψ', w, hΨ', hΨ'ball, hΨ'collar⟩ := hG
  exact ⟨(α.concat Φ le_rfl).concat Ψ' le_rfl, (a.trans b).trans w, (hα.concat hΦ).concat hΨ',
    Diffeotopy.isCollared_concat _ _ le_rfl,
    fun t x hx => concat_fixes (concat_fixes (fun u => hαball u x hx)
        (fun u => hΦball u x hx)) (fun u => hΨ'ball u x hx) t,
    fun t x hx => concat_fixes (concat_fixes (fun u => hαcollar u x hx)
        (fun u => hΦcollar u x hx)) (fun u => hΨ'collar u x hx) t⟩

end ExoticS4.Movie
