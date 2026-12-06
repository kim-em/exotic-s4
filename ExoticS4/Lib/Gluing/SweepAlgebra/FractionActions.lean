module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Localization

/-!
# Fractions for the two commuting end actions

The source and target denominator actions take values in a common commutative
ring. Local nilpotence of their differences lets a single map compute fractions
by either action (F l.3155–3179).
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem pow_smul_eq_of_smul_eq_zero {a b : R} {x : M} (ha : a • x = 0) (n : ℕ) :
    b ^ n • x = (b - a) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' b, pow_succ' (b - a), mul_smul, mul_smul, sub_smul,
      smul_comm a ((b - a) ^ n) x, ha, smul_zero, sub_zero, ih]

private theorem pow_smul_eq_zero_of_smul_eq_zero {a b : R} {x : M} (ha : a • x = 0) {n : ℕ}
    (h : (a - b) ^ n • x = 0) : b ^ n • x = 0 := by
  rw [pow_smul_eq_of_smul_eq_zero ha, ← neg_sub a b, neg_pow, mul_smul, h, smul_zero]

private theorem nilpotent_smul_on_fractions {S : Submonoid R} (f : M →ₗ[R] N)
    [IsLocalizedModule S f] {a : R} (h : ∀ x : M, ∃ n : ℕ, a ^ n • x = 0) (y : N) :
    ∃ n : ℕ, a ^ n • y = 0 := by
  obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj S f y
  obtain ⟨n, hn⟩ := h x
  refine ⟨n, (Module.End.isUnit_iff _ |>.mp (IsLocalizedModule.map_units f s)).1 ?_⟩
  change (s : R) • (a ^ n • y) = (s : R) • (0 : N)
  rw [smul_comm (s : R) (a ^ n), ← Submonoid.smul_def, hs, ← map_smul, hn, map_zero, smul_zero]

/-- Ordinary target fractions also compute the source fractions, if the two denominator
actions commute in a common coefficient algebra and have locally nilpotent differences
on the original module (F l.3155–3179). Both images use the same denominator set `S`. -/
theorem isLocalizedModule_right_of_left {D : Type*} [Monoid D] (S : Submonoid D)
    (left right : D →* R) (f : M →ₗ[R] N) [IsLocalizedModule (S.map left) f]
    (h : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0) :
    IsLocalizedModule (S.map right) f := by
  have hN (d : D) (hd : d ∈ S) (y : N) : ∃ n : ℕ, (left d - right d) ^ n • y = 0 :=
    nilpotent_smul_on_fractions (S := S.map left) f (h d hd) y
  constructor
  · intro s
    obtain ⟨d, hd, hds⟩ := Submonoid.mem_map.mp s.property
    let act := algebraMap R (Module.End R N)
    have hu : IsUnit (act (left d)) :=
      IsLocalizedModule.map_units f
        (⟨left d, Submonoid.mem_map_of_mem left hd⟩ : S.map left)
    have hnil (y : N) : ∃ n : ℕ, (act (left d - right d) ^ n) y = 0 :=
      (hN d hd y).imp fun n hn => by
        simpa only [act, ← map_pow, Module.algebraMap_end_apply] using hn
    have hc : Commute (act (left d)) (act (left d - right d)) := (Commute.all _ _).map act
    simpa only [IsUnit.unit_spec, ← map_sub, sub_sub_cancel, hds] using
      isUnit_unit_sub hu.unit (act (left d - right d)) (hu.unit_spec.symm ▸ hc) hnil
  · intro y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (S.map left) f y
    obtain ⟨d, hd, hds⟩ := Submonoid.mem_map.mp s.property
    obtain ⟨n, hn⟩ := hN d hd y
    let q := (LinearMap.range f).mkQ
    have hq : left d • q y = 0 := by
      rw [← map_smul, hds, ← Submonoid.smul_def, hs]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr (LinearMap.mem_range_self f x)
    have hq' : q ((right d) ^ n • y) = 0 :=
      (map_smul q _ _).trans
        (pow_smul_eq_zero_of_smul_eq_zero hq (by rw [← map_smul, hn, map_zero]))
    obtain ⟨x', hx'⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mp hq'
    exact ⟨⟨x', ⟨(right d) ^ n, pow_mem (Submonoid.mem_map_of_mem right hd) n⟩⟩, hx'.symm⟩
  · intro x₁ x₂ he
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S.map left) (f := f) he
    obtain ⟨d, hd, hds⟩ := Submonoid.mem_map.mp s.property
    have hz : left d • (x₁ - x₂) = 0 := by
      rw [hds, smul_sub]
      exact sub_eq_zero.mpr hs
    obtain ⟨n, hn⟩ := h d hd (x₁ - x₂)
    exact ⟨⟨(right d) ^ n, pow_mem (Submonoid.mem_map_of_mem right hd) n⟩,
      sub_eq_zero.mp ((smul_sub _ _ _).symm.trans (pow_smul_eq_zero_of_smul_eq_zero hz hn))⟩

end ExoticS4.SweepAlgebra
