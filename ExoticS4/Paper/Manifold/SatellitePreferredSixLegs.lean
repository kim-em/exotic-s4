import ExoticS4.Paper.Manifold.SatelliteExchangedLegs
import ExoticS4.Paper.Manifold.SatellitePreferredPolarCollar

/-!
# Exact satellite cuff parameters on all six pants legs

At every winding and rounding time the two normalized planar charts meet the
three full disjoint collars at the prescribed signed unit levels. Their central
circles are the two original strand meridians and the original based four-edge
traversal, pointwise (X l.652–656, 864–883).
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding PantsShear

private abbrev Plane := ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ
private abbrev Collar (p : ℕ) (hp : Odd p) := OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp)
private abbrev side (i : Fin 2) := decide (i=1)

variable (p : ℕ) (hp : Odd p) (n : ℤ)

private theorem exchanged_target (s : I) (b : Bool) (e : Plane) (h₀ : e 0 = 1) (h₁ : e 1 = 0) :
    (normalizedChart p hp n s b e).target = PantsShear.pants := by
  rw [normalizedChart,OpenPartialHomeomorph.trans_target,roundedChart_target]
  change univ ∩ e.symm ⁻¹' PantsShear.pants = _
  rw [univ_inter]
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  change (e.symm (e x) ≠ 0 ∧ e.symm (e x) ≠ 1) ↔ e x ≠ 0 ∧ e x ≠ 1
  rw [e.symm_apply_apply]
  have h (x i j : ℂ) (hij : e i=j) : x ≠ i ↔ e x ≠ j :=
    ⟨fun hx he ↦ hx (e.injective (he.trans hij.symm)), fun hx he ↦ hx (he ▸ hij)⟩
  exact and_comm.trans (and_congr (h x 1 0 h₁) (h x 0 1 h₀))

private theorem outer_norm (t : I) : ‖legLoop 2 t‖ = 2 := by
  change ‖0+((2:ℝ):ℂ)*(Circle.expLoop.symm t:ℂ)‖=2
  rw [zero_add,norm_mul,Circle.norm_coe,mul_one]
  norm_num

private theorem ordinary_outer (s : I) (b : Bool) (e : Plane) (h : ∀ z, 2≤‖z‖ → e z=z) (t : I) :
    (normalizedChart p hp n s b e).symm (legLoop 2 t) =
      (roundedChart p hp n s b).symm (2*(((Circle.expLoop t)⁻¹:Circle):ℂ)) := by
  simp only [normalizedChart,OpenPartialHomeomorph.coe_trans_symm,Function.comp_apply]
  apply congrArg (roundedChart p hp n s b).symm
  change e.symm (legLoop 2 t) = _
  have hr : e.symm (legLoop 2 t) = legLoop 2 t := e.toHomeomorph.symm_apply_eq.mpr (h _ (outer_norm t).ge).symm
  rw [hr]
  change 0+((2:ℝ):ℂ)*(Circle.expLoop.symm t:ℂ) = _
  rw [StandardMarking.expLoop_reverse]
  simp

private theorem exists_leg_frame (flip : Bool) :
    ∃ (E : Bool → Plane) (S : I → Fin 2 → Collar p hp),
      (∀ s b, (normalizedChart p hp n s b (E b)).target = PantsShear.pants) ∧
      (∀ s i, (S s i).source = univ ∧ (S s i).target = selfBand p hp n (side i) ∧
        ∀ w, S s i (w,0) = threeCuffs p hp n s i.castSucc w) ∧
      (∀ s i (r : Fin 3), r ≠ 2 → ∀ t,
        (normalizedChart p hp n s (side i) (E (side i))).symm (legLoop r t) =
          S s i ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r)) ∧
      ∀ s i t, (normalizedChart p hp n s (side i) (E (side i))).symm (legLoop 2 t) =
        (roundedChart p hp n s (side i)).symm (2*((if flip then Circle.expLoop t else (Circle.expLoop t)⁻¹ : Circle):ℂ)) := by
  cases flip
  · obtain ⟨k,hk,E,hE,hleg⟩ := exists_exchangedSelfLegs p hp n
    refine ⟨E,fun _ i ↦ exchangedSelfCollar p hp n (side i) _ (hk _),?_,?_,hleg,?_⟩
    · exact fun s b ↦ exchanged_target p hp n s b _ (hE b).1 (hE b).2.1
    · intro s i
      refine ⟨exchangedSelfCollar_source ..,exchangedSelfCollar_target ..,?_⟩
      intro w
      rw [exchangedSelfCollar_zero]
      fin_cases i <;> rfl
    · exact fun s i t ↦ ordinary_outer p hp n s _ _ (hE (side i)).2.2 t
  · obtain ⟨k,hk,E,hE,hleg⟩ := exists_sixLegEquations p hp n
    refine ⟨E,fun s i ↦ markingCollars p hp n s k hk i.castSucc,?_,?_,?_,?_⟩
    · exact fun s b ↦ normalizedChart_target p hp n s _ _ (hE b).1 (hE b).2.1
    · intro s i
      refine ⟨markingCollars_source ..,?_,markingCollars_zero p hp n s k hk i.castSucc⟩
      rw [markingCollars_target]
      fin_cases i <;> exact realSelfCollar_target ..
    · intro s i r hr t
      have h := hleg s i r t
      have hi : i.castSucc ≠ 2 := Fin.castSucc_ne_last i
      rw [pantsLegCuff,ite_eq_right hr,polarCuffCollar,ite_eq_right hi] at h
      exact h
    · intro s i t
      have h := hleg s i 2 t
      fin_cases i
      · exact h.trans (basedPolarCollar_unit p hp n s false (Circle.expLoop t))
      · have hu := basedPolarCollar_unit p hp n s true (Circle.expLoop.symm t)
        rw [StandardMarking.expLoop_reverse,inv_inv] at hu
        change (normalizedChart p hp n s true (E true)).symm (legLoop 2 t) = basedPolarCollar p hp n s (Circle.expLoop.symm t,1) at h
        rw [StandardMarking.expLoop_reverse] at h
        exact h.trans hu

private def assemble (S : Fin 2 → Collar p hp) (C : Collar p hp) : Fin 3 → Collar p hp :=
  ![S 0,S 1,C]

private theorem assemble_self (S : Fin 2 → Collar p hp) (C : Collar p hp) (i : Fin 2) :
    assemble p hp S C i.castSucc = S i := by fin_cases i <;> rfl

private def cuffTargets (s : I) : Fin 3 → Set (boundaryFaces p hp) :=
  ![selfBand p hp n false,selfBand p hp n true,(polarCollar p hp n s).target]

private theorem cuffTargets_disjoint (s : I) : Pairwise fun i j ↦ Disjoint (cuffTargets p hp n s i) (cuffTargets p hp n s j) := by
  let k := fun _ : Bool ↦ (1:ℝ)
  have hk : ∀ b, 0<k b := fun _ ↦ zero_lt_one
  have h (i : Fin 3) : (polarCuffCollar p hp n s k hk i).target = cuffTargets p hp n s i := by
    fin_cases i
    · exact (markingCollars_target p hp n s k hk 0).trans (realSelfCollar_target p hp n false _ _)
    · exact (markingCollars_target p hp n s k hk 1).trans (realSelfCollar_target p hp n true _ _)
    · exact basedPolarCollar_target ..
  simpa only [h] using polarCuffCollar_disjoint p hp n s k hk

/-- All six indexed leg equations, with the original preferred central parametrizations
pointwise on the same three disjoint full collars. In particular the external zero
reads the based meridian-commutator with its original orientation. -/
theorem exists_preferredSixLegs :
    ∃ (E : Bool → (ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ))
      (C : I → Fin 3 → OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp)),
      (∀ s b, (normalizedChart p hp n s b (E b)).target = PantsShear.pants) ∧
      (∀ s r, (C s r).source = univ ∧ ∀ w, C s r (w,0) = threeCuffs p hp n s r w) ∧
      (∀ s t, C s 2 (TauCeti.unitToCircle t,0) = roundedPerimeter p hp n s t) ∧
      (∀ s, Pairwise fun i j ↦ Disjoint (C s i).target (C s j).target) ∧
      ∀ s i r t, (normalizedChart p hp n s (decide (i=1)) (E (decide (i=1)))).symm (legLoop r t) =
        C s (pantsLegCuff i r) ((if pantsLegReversed i r then Circle.expLoop.symm t else Circle.expLoop t),pantsLegHeight i r) := by
  obtain ⟨flip,X,hX,h₀,hunit⟩ := exists_preferredPolarCollar p hp n
  obtain ⟨E,S,hE,hS,hfinite,houter⟩ := exists_leg_frame p hp n flip
  refine ⟨E,fun s ↦ assemble p hp (S s) (X s),hE,?_,?_,?_,?_⟩
  · intro s r
    fin_cases r
    · exact ⟨(hS s 0).1,(hS s 0).2.2⟩
    · exact ⟨(hS s 1).1,(hS s 1).2.2⟩
    · exact ⟨(hX s).1,h₀ s⟩
  · intro s t
    change X s (TauCeti.unitToCircle t,0) = _
    rw [h₀]
    exact Subtype.ext (roundedCuff_unitToCircle p hp n s t)
  · intro s
    have h (r : Fin 3) : (assemble p hp (S s) (X s) r).target = cuffTargets p hp n s r := by
      fin_cases r
      · exact (hS s 0).2.1
      · exact (hS s 1).2.1
      · exact (hX s).2
    simpa only [h] using cuffTargets_disjoint p hp n s
  · intro s i r t
    by_cases hr : r=2
    · subst r
      rw [houter]
      fin_cases i
      · have h := (hunit s false (Circle.expLoop t)).symm
        cases flip <;> exact h
      · have h := hunit s true (Circle.expLoop.symm t)
        rw [StandardMarking.expLoop_reverse] at h
        change (roundedChart p hp n s true).symm _ = X s (Circle.expLoop.symm t,1)
        rw [StandardMarking.expLoop_reverse]
        cases flip <;> simpa using h.symm
    · dsimp only
      rw [pantsLegCuff,ite_eq_right hr,assemble_self]
      exact hfinite s i r hr t

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
