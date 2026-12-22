module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# Red reconnection in a marked torus

F l.2912–2920 chooses a red pair and an embedded arc missing every other intersection.
The chart below thickens the whole arc to a smooth strip. Its product with the height
coordinate gives room for both parallel copies used in the reconnection.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry.RedReconnection

open Set Manifold Topology
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

/-- Real coordinates in the protected reconnection strip. -/
abbrev Plane := ℝ × ℝ
private abbrev Slit (u : Circle) := (⟨{u}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens Circle)

private def circleChart (u : Circle) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓡 1⟯ Slit u :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toContinuousLinearEquiv.toDiffeomorph.trans
    (TauCeti.stereographicDiffeomorph (n := 1) u).symm

private def torusChart (u v : Circle) :
    Plane ≃ₘ⟮𝓘(ℝ, Plane), (𝓡 1).prod (𝓡 1)⟯ Slit u × Slit v := by
  simpa +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using
    (circleChart u).prodCongrOfModels (circleChart v)

private def affine (a b : ℂ) (h : a ≠ b) : ℂ ≃ₘ[ℝ] ℂ where
  toFun z := a + (b - a) * z
  invFun z := (z - a) / (b - a)
  left_inv z := by field_simp [sub_ne_zero.mpr h.symm]; ring
  right_inv z := by field_simp [sub_ne_zero.mpr h.symm]; ring
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun z : ℂ => a + (b - a) * z)
    fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun z : ℂ => (z - a) / (b - a))
    simp only [div_eq_mul_inv]
    fun_prop

private def align (a b : Plane) (h : a ≠ b) : Plane ≃ₘ[ℝ] Plane :=
  let e := Complex.equivRealProdCLM.toDiffeomorph
  (e.symm.trans (affine (e.symm a) (e.symm b) (e.symm.injective.ne h))).trans e

private theorem align_left (a b : Plane) (h : a ≠ b) : align a b h (0, 0) = a := by
  change Complex.equivRealProdCLM (_ + (_ - _) * Complex.equivRealProdCLM.symm (0, 0)) = a
  have hz : Complex.equivRealProdCLM.symm (0, 0) = 0 := map_zero _
  simp [hz]

private theorem align_right (a b : Plane) (h : a ≠ b) : align a b h (1, 0) = b := by
  change Complex.equivRealProdCLM (_ + (_ - _) * Complex.equivRealProdCLM.symm (1, 0)) = b
  have ho : Complex.equivRealProdCLM.symm (1, 0) = 1 := by apply Complex.ext <;> rfl
  simp [ho]

private def bend (k : ℝ) : Plane ≃ₘ[ℝ] Plane where
  toFun p := (p.1, p.2 + k * (p.1 * (1 - p.1)))
  invFun p := (p.1, p.2 - k * (p.1 * (1 - p.1)))
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun p : Plane => (p.1, p.2 + k * (p.1 * (1 - p.1))))
    fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun p : Plane => (p.1, p.2 - k * (p.1 * (1 - p.1))))
    fun_prop

/-- A smooth open chart about the two marked ends, with the standard axis running
from the first to the second. The choice of poles and the direction of this axis
depend on the pair (F l.2912–2915). -/
theorem exists_axis {a b : Circle × Circle} (hab : a ≠ b) :
    ∃ f : Plane → Circle × Circle, IsOpenEmbedding f ∧
      IsLocalDiffeomorph 𝓘(ℝ, Plane) ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b := by
  obtain ⟨u, hu⟩ := (finite_singleton b.1 |>.insert a.1).exists_notMem
  obtain ⟨v, hv⟩ := (finite_singleton b.2 |>.insert a.2).exists_notMem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hu hv
  let a' : Slit u × Slit v := (⟨a.1, (Ne.symm hu.1)⟩, ⟨a.2, (Ne.symm hv.1)⟩)
  let b' : Slit u × Slit v := (⟨b.1, (Ne.symm hu.2)⟩, ⟨b.2, (Ne.symm hv.2)⟩)
  let incl : Slit u × Slit v → Circle × Circle := Prod.map Subtype.val Subtype.val
  have hincl : IsOpenEmbedding incl := (Slit u).isOpen.isOpenEmbedding_subtypeVal.prodMap
    (Slit v).isOpen.isOpenEmbedding_subtypeVal
  have hs : IsLocalDiffeomorph ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ incl :=
    TauCeti.isLocalDiffeomorph_subtype_val.prodMap TauCeti.isLocalDiffeomorph_subtype_val
  let e := torusChart u v
  have h : e.symm a' ≠ e.symm b' := e.symm.injective.ne (fun he => hab (congrArg incl he))
  let d := (align _ _ h).trans e
  refine ⟨incl ∘ d, hincl.comp d.toHomeomorph.isOpenEmbedding,
    fun x => (d.isLocalDiffeomorph x).comp (hg := hs _), ?_, ?_⟩
  · change incl (e (align _ _ h (0, 0))) = a
    rw [align_left, e.apply_symm_apply]; rfl
  · change incl (e (align _ _ h (1, 0))) = b
    rw [align_right, e.apply_symm_apply]; rfl

/-- Every finite spectator configuration admits a smooth red-reconnection strip.
Its protected open rectangle contains the closed centre arc, including both ends
(F l.2912–2920). -/
theorem exists_strip {a b : Circle × Circle} (hab : a ≠ b) {bad : Set (Circle × Circle)}
    (hbad : bad.Finite) (ha : a ∉ bad) (hb : b ∉ bad) :
    ∃ (f : Plane → Circle × Circle) (U V : Set ℝ),
      IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘(ℝ, Plane) ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      f (0, 0) = a ∧ f (1, 0) = b ∧ IsOpen U ∧ Icc 0 1 ⊆ U ∧
      IsOpen V ∧ 0 ∈ V ∧ MapsTo f (U ×ˢ V) badᶜ := by
  obtain ⟨g, hg, hs, h₀, h₁⟩ := exists_axis hab
  let slope (p : Plane) := p.2 / (p.1 * (1 - p.1))
  obtain ⟨k, hk⟩ := ((hbad.preimage hg.injective.injOn).image slope).exists_notMem
  let f := g ∘ bend k
  have f₀ : f (0, 0) = a := by
    change g (0, 0 + k * (0 * (1 - 0))) = _
    simpa using h₀
  have f₁ : f (1, 0) = b := by
    change g (1, 0 + k * (1 * (1 - 1))) = _
    simpa using h₁
  have haxis : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' badᶜ := by
    rintro ⟨t, r⟩ ⟨_, hr⟩
    obtain rfl : r = 0 := hr
    by_cases ht₀ : t = 0
    · subst t; exact fun hm => ha (f₀ ▸ hm)
    by_cases ht₁ : t = 1
    · subst t; exact fun hm => hb (f₁ ▸ hm)
    intro hm
    apply hk
    refine ⟨bend k (t, 0), hm, ?_⟩
    change (0 + k * (t * (1 - t))) / (t * (1 - t)) = k
    rw [zero_add, mul_div_cancel_right₀ _ (mul_ne_zero ht₀ (sub_ne_zero.mpr (Ne.symm ht₁)))]
  have hopen : IsOpenEmbedding f := hg.comp (bend k).toHomeomorph.isOpenEmbedding
  obtain ⟨U, V, hu, hv, hU, hV, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hbad.isClosed.isOpen_compl.preimage hopen.continuous) haxis
  exact ⟨f, U, V, hopen, fun x => ((bend k).isLocalDiffeomorph x).comp (hg := hs _),
    f₀, f₁, hu, hU, hv, hV (mem_singleton 0), huv⟩

end ExoticS4.SweepGeometry.RedReconnection

