/-
Acyclic complexes and linear contractions over a field (X l.253-258).
-/
module

public import ExoticS4.Lib.Homological.Cohomology

/-!
# Acyclic complexes

The direct-sum bar model of X l.253-258 preserves objectwise quasi-isomorphisms over a
field. Its internal layers are contractible whenever the final factor is acyclic. This
file supplies the linear contraction, without any assertion of module-linearity.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k]

/-- A complex is acyclic: every total cohomology class vanishes (X l.253-258). -/
def Acyclic (A : GComplex k) : Prop := ∀ ξ : A.H, ξ = 0

/-- Vanishing of all classes says every cycle bounds. -/
theorem Acyclic.cycle_bounds {A : GComplex k} (hA : A.Acyclic)
    (x : A.V) (hx : A.d x = 0) : ∃ y, A.d y = x :=
  (cls_eq_zero_iff_exists A x hx).mp (hA _)

/-- If every cycle bounds, all total cohomology classes vanish. -/
theorem acyclic_of_cycles_bound {A : GComplex k}
    (hA : ∀ x, A.d x = 0 → ∃ y, A.d y = x) : A.Acyclic := fun ξ => by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (cls_eq_zero_iff_exists A x hx).mpr (hA x hx)

/-- Every class of an acyclic complex vanishes. -/
theorem Acyclic.eq_zero {A : GComplex k} (hA : A.Acyclic) (ξ : A.H) : ξ = 0 := hA ξ

/-- An acyclic complex has zero cohomology in every bidegree. -/
theorem Acyclic.Hdeg_eq_bot {A : GComplex k} (hA : A.Acyclic) (h q : ℤ) :
    A.Hdeg h q = ⊥ :=
  eq_bot_iff.mpr fun ξ _ => by simpa only [Submodule.mem_bot] using hA.eq_zero ξ

/-- The cone of a quasi-isomorphism is acyclic (X l.253-258, bar comparison input). -/
theorem Hom.acyclic_cone {A B : GComplex k} (φ : Hom A B) (hφ : φ.QuasiIso) :
    (cone φ).Acyclic := by
  apply acyclic_of_cycles_bound
  rintro ⟨a, b⟩ hab
  have hab' : -A.d a = 0 ∧ φ.f a + B.d b = 0 := by simpa [cone] using hab
  have ha : A.d a = 0 := neg_eq_zero.mp hab'.1
  have hcls : φ.mapH (A.cls a ha) = 0 := by
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨-b, by simpa only [map_neg] using (eq_neg_of_add_eq_zero_left hab'.2).symm⟩
  obtain ⟨u, hu⟩ := (cls_eq_zero_iff_exists A a ha).mp
    (hφ.1 (hcls.trans (map_zero _).symm))
  have hc : B.d (b + φ.f u) = 0 := by
    simpa only [map_add, ← φ.comm_apply, hu, add_comm] using hab'.2
  obtain ⟨ξ, hξ⟩ := hφ.2 (B.cls (b + φ.f u) hc)
  obtain ⟨v, hv, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls] at hξ
  simp only [cls, Submodule.Quotient.eq] at hξ
  obtain ⟨w, hw⟩ : ∃ w, B.d w = φ.f v - (b + φ.f u) := hξ
  refine ⟨(-u + v, -w), ?_⟩
  simp [cone, hu, hv, hw, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

section Field

variable {K : Type} [Field K]

/-- An acyclic complex of vector spaces admits a linear contraction. No module-naturality
or grading condition is asserted; bar-length elimination needs only this identity. -/
theorem Acyclic.exists_contraction {A : GComplex K} (hA : A.Acyclic) :
    ∃ h : A.V →ₗ[K] A.V, ∀ x, A.d (h x) + h (A.d x) = x := by
  let dZ : A.V →ₗ[K] A.cocycles := A.d.codRestrict A.cocycles (fun x => A.d_d x)
  have hsurj : Function.Surjective dZ := fun z =>
    (hA.cycle_bounds z z.property).imp fun y hy => Subtype.ext hy
  obtain ⟨r, hr⟩ := dZ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hdr (z : A.cocycles) : A.d (r z) = z := congrArg Subtype.val (LinearMap.congr_fun hr z)
  let p : A.V →ₗ[K] A.cocycles := (LinearMap.id - r ∘ₗ dZ).codRestrict A.cocycles
    (fun x => by
      change A.d (x - r (dZ x)) = 0
      simp only [map_sub, hdr]
      exact sub_self _)
  have hpd (x : A.V) : p (A.d x) = dZ x := Subtype.ext
    (show A.d x - r (dZ (A.d x)) = A.d x from by
      rw [show dZ (A.d x) = 0 from Subtype.ext (A.d_d x), map_zero, sub_zero])
  refine ⟨r ∘ₗ p, fun x => ?_⟩
  exact (congrArg₂ (· + ·) (hdr (p x)) (congrArg r (hpd x))).trans
    (sub_add_cancel x (r (dZ x)))

end Field

end ExoticS4.GComplex
