module

public import ExoticS4.Lib.Homological.Filtration

/-! # The upper-bound and truncation arguments for page tests -/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A : GComplex k}

/-- X l.6955–6958. A positive homological shift that is injective on all sufficiently
high homogeneous groups and locally nilpotent forces every one of those groups to vanish.
The same cutoff applies simultaneously at every lift when the input bounds are uniform. -/
theorem cohHLE_of_locallyNilpotent (s : Module.End k A.H) (upper shift : ℤ)
    (pos : 0 < shift)
    (degree : ∀ h q (x : A.H), x ∈ A.Hdeg h q → s x ∈ A.Hdeg (h + shift) (q - shift))
    (high : ∀ h q (x : A.H), upper < h → x ∈ A.Hdeg h q → s x = 0 → x = 0)
    (nilpotent : ∀ x, ∃ n : ℕ, (s ^ n) x = 0) : A.CohHLE upper := by
  have kills : ∀ n : ℕ, ∀ h q (x : A.H), upper < h → x ∈ A.Hdeg h q →
      (s ^ n) x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ hn
      simpa only [pow_zero, one_apply_eq_self] using hn
    | succ n ih =>
      intro h q x hh hx hn
      exact high h q x hh hx (ih (h + shift) (q - shift) (s x) (by omega) (degree h q x hx)
        (by simpa only [pow_succ, mul_apply_eq_comp] using hn))
  exact fun h q hh => eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).2
    (let ⟨n, hn⟩ := nilpotent x; kills n h q x hh hx hn)

private theorem hproj_eq_of_mem {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.HProj (h, q) ξ = ξ := by
  obtain ⟨⟨x, hx⟩, hdeg, rfl⟩ := hξ
  have hx' : A.d x = 0 := hx
  change A.HProj (h, q) (A.cls x hx') = A.cls x hx'
  rw [HProj_cls]
  exact A.cls_congr _ _ (A.proj_of_mem (h, q) hdeg)

variable {K : Type} [Field K] {B : GComplex K}

/-- Cohomological exhaustivity of a truncation tower detects nonzero cohomology in the
same bidegree at a finite stage (X l.6880–6884, l.7584–7585). -/
theorem Filtration.detect_bidegree (F : Filtration B) (h q : ℤ)
    (nonzero : B.Hdeg h q ≠ ⊥) : ∃ n, (F.stage n).Hdeg h q ≠ ⊥ := by
  by_contra! vanished
  apply nonzero
  refine eq_bot_iff.mpr fun ξ hξ => (Submodule.mem_bot K).2 ?_
  obtain ⟨n, η, rfl⟩ := F.exhaustive ξ
  have ha := (F.stage n).HProj_mem (h, q) η
  rw [vanished n, Submodule.mem_bot] at ha
  exact (hproj_eq_of_mem hξ).symm.trans
    (((F.incl n).mapH_HProj (h, q) η).symm.trans
      ((congrArg (F.incl n).mapH ha).trans (map_zero _)))

end ExoticS4.GComplex
