module

public import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Winding numbers of fields transverse to the boundaries of an annulus

A continuous annular parametrization gives a homotopy between the corresponding short chords at
its two ends. If a pair of boundary fields has positive inner product with these chords, the two
fields have equal winding. The intended application is to the complex partial of a separator on
the side annuli in the formalization of Paper X, §2.2, lines 652–656, and §2.4, lines 864–883.
-/

public section

open InnerProductSpace Set
open scoped InnerProductSpace unitInterval

namespace ExoticS4

/-- Straight-line interpolation of two loops whose pointwise inner product is positive. -/
private noncomputable def homotopyWith_of_inner_pos {f g : C(I, ℂ)}
    (hf : f 0 = f 1) (hg : g 0 = g 1) (h : ∀ t, 0 < ⟪f t, g t⟫_ℝ) :
    f.HomotopyWith g (fun L => L 0 = L 1 ∧ ∀ t, L t ≠ 0) where
  toFun st := (1 - (st.1 : ℝ)) • f st.2 + (st.1 : ℝ) • g st.2
  continuous_toFun := by fun_prop
  map_zero_left t := by simp
  map_one_left t := by simp
  prop' s := by
    change (1 - (s : ℝ)) • f 0 + (s : ℝ) • g 0 =
        (1 - (s : ℝ)) • f 1 + (s : ℝ) • g 1 ∧ _
    refine ⟨by rw [hf, hg], fun t ht => ?_⟩
    have hfne : f t ≠ 0 := by
      intro hzero
      simpa [hzero] using h t
    have hinner : 0 < ⟪f t, (1 - (s : ℝ)) • f t + (s : ℝ) • g t⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases s.property.1.eq_or_lt with hs | hs
      · simpa only [← hs, sub_zero, one_mul, zero_mul, add_zero] using real_inner_self_pos.mpr hfne
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr s.property.2) real_inner_self_nonneg) (mul_pos hs (h t))
    change (1 - (s : ℝ)) • f t + (s : ℝ) • g t = 0 at ht
    rw [ht, inner_zero_right] at hinner
    exact (lt_irrefl 0) hinner

/-- An annular family of oriented chords gives equal endpoint winding numbers. The annular
parameter is the first coordinate of `F`. For each fixed first coordinate, varying the second
coordinate gives a closed loop. For each fixed second coordinate, the map in the first coordinate
is injective. For a common positive increment `δ`, both endpoint fields have positive inner
product with the corresponding
oriented chord. This suffices to compare winding numbers even when the intermediate loops of `F`
are only continuous. -/
theorem windingNumber_eq_of_annular_chords {x₀ x₁ : ℂ} {p : Path x₀ x₀} {q : Path x₁ x₁}
    (F : C(I × I, ℂ)) (hF : ∀ s, F (s, 0) = F (s, 1))
    (hinj : ∀ t, Function.Injective fun s : I => F (s, t)) {δ : I} (hδ : 0 < (δ : ℝ))
    (hp : TauCeti.IsPiecewiseC1On p.extend 0 1) (hq : TauCeti.IsPiecewiseC1On q.extend 0 1)
    (hpchord : ∀ t, 0 < ⟪p t, F (δ, t) - F (0, t)⟫_ℝ)
    (hqchord : ∀ t, 0 < ⟪q t, F (1, t) - F (unitInterval.symm δ, t)⟫_ℝ) :
    TauCeti.Contour.windingNumber p.extend 0 1 0 =
      TauCeti.Contour.windingNumber q.extend 0 1 0 := by
  let c₀ : C(I, ℂ) := ⟨fun t => F (δ, t) - F (0, t), by fun_prop⟩
  let c₁ : C(I, ℂ) := ⟨fun t => F (1, t) - F (unitInterval.symm δ, t), by fun_prop⟩
  let H : c₀.HomotopyWith c₁ (fun L => L 0 = L 1 ∧ ∀ t, L t ≠ 0) :=
    { toFun := fun st => F (Icc.convexComb δ 1 st.1, st.2) -
        F (Icc.convexComb 0 (unitInterval.symm δ) st.1, st.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [c₀]
      map_one_left := fun t => by simp [c₁]
      prop' := fun s => by
        refine ⟨by change F (_, 0) - F (_, 0) = F (_, 1) - F (_, 1); rw [hF, hF], ?_⟩
        intro t ht
        have heq := congrArg Subtype.val (hinj t (sub_eq_zero.mp ht))
        change (1 - (s : ℝ)) * (δ : ℝ) + (s : ℝ) * 1 =
          (1 - (s : ℝ)) * 0 + (s : ℝ) * (1 - (δ : ℝ)) at heq
        linarith only [heq, hδ] }
  let H₀ := homotopyWith_of_inner_pos (f := p.toContinuousMap) (g := c₀)
    (p.source.trans p.target.symm) (by
      change F (δ, 0) - F (0, 0) = F (δ, 1) - F (0, 1)
      rw [hF, hF])
    hpchord
  let H₁ := homotopyWith_of_inner_pos (f := q.toContinuousMap) (g := c₁)
    (q.source.trans q.target.symm) (by
      change F (1, 0) - F (_, 0) = F (1, 1) - F (_, 1)
      rw [hF, hF])
    hqchord
  let G := (H₀.trans H).trans H₁.symm
  exact TauCeti.Contour.windingNumber_eq_of_homotopy G.toContinuousMap G.map_zero_left
    G.map_one_left (fun s => (G.prop s).1) (fun st => (G.prop st.1).2 st.2) hp hq

end ExoticS4
