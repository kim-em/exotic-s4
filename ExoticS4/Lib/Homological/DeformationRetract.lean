/- A bigraded deformation retract and the primitive it induces (F l.1334–1345). -/
module

public import ExoticS4.Lib.Homological.Cohomology

/-! # Bigraded deformation retracts -/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A split chain homotopy equivalence with a retraction of bidegree `(0,0)`
and a contracting homotopy of bidegree `(-1,0)` (F l.1334–1345). -/
structure DeformationRetract (A B : GComplex k) where
  /-- Project to the smaller complex. -/
  project : Hom A B
  /-- Include the model as a subcomplex. -/
  embed : Hom B A
  /-- The linear homotopy from the identity to the composite. -/
  homotopy : A.V →ₗ[k] A.V
  /-- The homotopy lowers homological degree and preserves quantum degree. -/
  homotopy_deg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → homotopy x ∈ A.deg (h - 1) q
  /-- The composite on the model is the identity. -/
  project_include : ∀ x, project.f (embed.f x) = x
  /-- The commutator of the homotopy with the differential. -/
  contract : ∀ x, A.d (homotopy x) + homotopy (A.d x) = x - embed.f (project.f x)

namespace DeformationRetract

variable (r : DeformationRetract A B)

/-- The contraction fills every closed cochain whose projection vanishes (F l.1334–1340). -/
theorem primitive {x : A.V} (hx : A.d x = 0) (hp : r.project.f x = 0) :
    A.d (r.homotopy x) = x := by
  simpa only [hx, hp, map_zero, add_zero, sub_zero] using r.contract x

/-- A closed cochain is exact precisely when its projection is zero, if the model has
zero differential (F l.1334–1345). -/
theorem project_eq_zero_iff (hd : B.d = 0) {x : A.V} (hx : A.d x = 0) :
    r.project.f x = 0 ↔ ∃ y, A.d y = x := by
  constructor
  · exact fun hp => ⟨r.homotopy x, r.primitive hx hp⟩
  · rintro ⟨y, rfl⟩
    rw [r.project.comm_apply, hd, LinearMap.zero_apply]

/-- Every nonzero homological degree contracts when the model is supported in degree zero
(F l.1334–1340). -/
theorem primitive_of_ne_zero (hB : ∀ h q : ℤ, h ≠ 0 → B.deg h q = ⊥)
    {h q : ℤ} (hh : h ≠ 0) {x : A.V} (hx : x ∈ A.deg h q) (hd : A.d x = 0) :
    A.d (r.homotopy x) = x := by
  apply r.primitive hd
  have hp := r.project.deg_le h q hx
  change r.project.f x ∈ B.deg h q at hp
  rwa [hB h q hh, Submodule.mem_bot] at hp

include r in
/-- Cohomology off homological degree zero vanishes under the same hypothesis
(F l.1334–1340). -/
theorem cohomology_eq_bot (hB : ∀ h q : ℤ, h ≠ 0 → B.deg h q = ⊥)
    {h q : ℤ} (hh : h ≠ 0) : A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hd, hx, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  exact (Submodule.mem_bot k).2 ((A.cls_eq_zero_iff_exists x hd).2
    ⟨r.homotopy x, r.primitive_of_ne_zero hB hh hx hd⟩)

/-- Two homogeneous primitives of the same cocycle in a nonzero degree differ by
a further homogeneous coboundary (F l.1334–1340). -/
theorem primitive_difference (hB : ∀ h q : ℤ, h ≠ 0 → B.deg h q = ⊥)
    {h q : ℤ} (hh : h ≠ 0) {x y : A.V} (hx : x ∈ A.deg h q) (hy : y ∈ A.deg h q)
    (hd : A.d x = A.d y) :
    r.homotopy (x - y) ∈ A.deg (h - 1) q ∧ A.d (r.homotopy (x - y)) = x - y :=
  ⟨r.homotopy_deg (sub_mem hx hy), r.primitive_of_ne_zero hB hh (sub_mem hx hy) (by simp [hd])⟩

/-- The projection of a deformation retract induces an isomorphism on cohomology
(F l.1334–1345). -/
theorem project_quasiIso : r.project.QuasiIso := by
  have he (ξ : A.H) : r.embed.mapH (r.project.mapH ξ) = ξ := by
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    rw [r.project.mapH_cls, r.embed.mapH_cls]
    symm
    apply A.cls_eq_of_sub_eq_d hx _ (r.homotopy x)
    simpa only [hx, map_zero, add_zero] using r.contract x
  have hp (ξ : B.H) : r.project.mapH (r.embed.mapH ξ) = ξ := by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id B) r.project_include ξ).trans (Hom.mapH_id B ξ)
  exact ⟨Function.LeftInverse.injective he, Function.RightInverse.surjective hp⟩

/-- Quantum shifts preserve the retract and its contraction (F l.1337). -/
def qshift (j : ℤ) : DeformationRetract (A.qshift j) (B.qshift j) where
  project := ⟨r.project.f, r.project.comm, fun h q => r.project.deg_le h (q - j)⟩
  embed := ⟨r.embed.f, r.embed.comm, fun h q => r.embed.deg_le h (q - j)⟩
  homotopy := r.homotopy
  homotopy_deg := r.homotopy_deg
  project_include := r.project_include
  contract := r.contract

end DeformationRetract
end ExoticS4.GComplex
