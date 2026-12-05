/-
Acyclic complexes and linear contractions over a field (X l.253-258).
-/
module

public import ExoticS4.Lib.Homological.Cohomology

/-!
# Acyclic complexes

The direct-sum bar model of X l.253-258 preserves objectwise quasi-isomorphisms over a
field. Its internal layers are contractible whenever the final factor is acyclic. This
file supplies the linear contraction, without any assertion of module-linearity. A layer is
also contractible when its first factor is acyclic, by a contraction of that factor that
anticommutes with the parity operator (`Acyclic.exists_odd_contraction`).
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

/-- An acyclic complex has no cohomology below any diagonal degree. -/
theorem Acyclic.cohGE {A : GComplex k} (hA : A.Acyclic) (n : ℤ) : A.CohGE n :=
  fun _ _ => eq_bot_iff.mpr fun ξ _ => by simpa only [Submodule.mem_bot] using hA.eq_zero ξ

/-! ### Odd parts of linear maps

A contraction placed on the first factor of a tensor product must anticommute with the
parity operator. The odd part of any contraction is again a contraction, and it does. -/

open Classical in
/-- The projection to the part of even homological degree. -/
noncomputable def evenPart (A : GComplex k) : A.V →ₗ[k] A.V :=
  DirectSum.coeLinearMap (fun p : ℤ × ℤ => A.deg p.1 p.2) ∘ₗ
    DFinsupp.filterLinearMap k (fun p : ℤ × ℤ => A.deg p.1 p.2) (fun p => Even p.1) ∘ₗ
      A.decomp.symm.toLinearMap

theorem evenPart_of_mem (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    A.evenPart x = if Even h then x else 0 := by
  rw [evenPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    A.decomp_symm_of_mem (h, q) hx, DFinsupp.filterLinearMap_apply]
  change DirectSum.coeLinearMap _ (DFinsupp.filter _ (DFinsupp.single (h, q) ⟨x, hx⟩)) = _
  rw [DFinsupp.filter_single]
  split_ifs
  · exact DirectSum.coeLinearMap_of _ (h, q) ⟨x, hx⟩
  · exact map_zero _

theorem evenPart_evenPart (A : GComplex k) (x : A.V) :
    A.evenPart (A.evenPart x) = A.evenPart x := by
  suffices h : A.evenPart ∘ₗ A.evenPart = A.evenPart from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  rw [LinearMap.comp_apply, A.evenPart_of_mem hx]
  split_ifs with he
  · simp only [A.evenPart_of_mem hx, he, ite_true]
  · exact map_zero _

theorem d_evenPart (A : GComplex k) (x : A.V) :
    A.d (A.evenPart x) = A.d x - A.evenPart (A.d x) := by
  suffices h : A.d ∘ₗ A.evenPart = A.d - A.evenPart ∘ₗ A.d from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, A.evenPart_of_mem hx,
    A.evenPart_of_mem (A.d_deg h q x hx), Int.even_add_one]
  by_cases he : Even h <;> simp [he]

/-- The parity operator is `e - (1 - e)` for the projection `e` to even degrees. -/
theorem sgn_eq_evenPart (A : GComplex k) (x : A.V) :
    A.sgn x = A.evenPart x - (x - A.evenPart x) := by
  suffices h : A.sgn = A.evenPart - (LinearMap.id - A.evenPart) from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.sub_apply, LinearMap.id_apply, A.evenPart_of_mem hx, A.sgn_deg h q x hx]
  by_cases he : Even h
  · simp [he, Int.negOnePow_even h he]
  · simp [he, Int.negOnePow_odd h (Int.not_even_iff_odd.mp he)]

/-- The odd part `e g (1 - e) + (1 - e) g e` of a linear map `g`, for `e = evenPart`. -/
noncomputable def oddPart (A : GComplex k) (g : A.V →ₗ[k] A.V) : A.V →ₗ[k] A.V :=
  A.evenPart ∘ₗ g ∘ₗ (LinearMap.id - A.evenPart) +
    (LinearMap.id - A.evenPart) ∘ₗ g ∘ₗ A.evenPart

private theorem evenPart_mul (A : GComplex k) :
    A.evenPart * A.evenPart = A.evenPart :=
  LinearMap.ext A.evenPart_evenPart

private theorem oddPart_eq (A : GComplex k) (g : A.V →ₗ[k] A.V) :
    A.oddPart g = A.evenPart * g * (1 - A.evenPart) + (1 - A.evenPart) * g * A.evenPart :=
  rfl

/-- The odd part of a contraction is a contraction. -/
theorem oddPart_contraction (A : GComplex k) {g : A.V →ₗ[k] A.V}
    (hg : ∀ x, A.d (g x) + g (A.d x) = x) (x : A.V) :
    A.d (A.oddPart g x) + A.oddPart g (A.d x) = x := by
  set e := A.evenPart
  set D := A.d
  have hg' : D * g + g * D = 1 := LinearMap.ext hg
  have hDe : D * e = (1 - e) * D := by
    rw [sub_mul, one_mul]
    exact LinearMap.ext A.d_evenPart
  have heD : e * D = D * (1 - e) := by
    rw [mul_sub, mul_one, hDe, sub_mul, one_mul, sub_sub_cancel]
  have hee : e * e = e := A.evenPart_mul
  have key : D * A.oddPart g + A.oddPart g * D = 1 := by
    have t1 : (D * e) * (g * (1 - e)) = (1 - e) * (D * g) * (1 - e) := by
      rw [hDe]; noncomm_ring
    have t2 : (D * (1 - e)) * (g * e) = e * (D * g) * e := by
      rw [← heD]; noncomm_ring
    have t3 : (e * g) * ((1 - e) * D) = e * (g * D) * e := by
      rw [← hDe]; noncomm_ring
    have t4 : ((1 - e) * g) * (e * D) = (1 - e) * (g * D) * (1 - e) := by
      rw [heD]; noncomm_ring
    calc D * A.oddPart g + A.oddPart g * D
        = (D * e) * (g * (1 - e)) + (D * (1 - e)) * (g * e) + (e * g) * ((1 - e) * D) +
            ((1 - e) * g) * (e * D) := by
          rw [oddPart_eq]; noncomm_ring
      _ = (1 - e) * (D * g + g * D) * (1 - e) + e * (D * g + g * D) * e := by
          rw [t1, t2, t3, t4]; noncomm_ring
      _ = 1 - 2 • e + 2 • (e * e) := by
          rw [hg']; noncomm_ring
      _ = 1 := by
          rw [hee]; abel
  exact LinearMap.congr_fun key x

/-- The odd part of a linear map anticommutes with the parity operator. -/
theorem oddPart_sgn (A : GComplex k) (g : A.V →ₗ[k] A.V) (x : A.V) :
    A.oddPart g (A.sgn x) = -A.sgn (A.oddPart g x) := by
  set e := A.evenPart
  have hS : A.sgn = e - (1 - e) := LinearMap.ext A.sgn_eq_evenPart
  have hee : e * e = e := A.evenPart_mul
  have heo : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
  have hoe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
  have hoo : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, hoe, sub_zero]
  have key : A.oddPart g * A.sgn = -(A.sgn * A.oddPart g) := by
    rw [hS, oddPart_eq]
    calc (e * g * (1 - e) + (1 - e) * g * e) * (e - (1 - e))
        = e * g * ((1 - e) * e) - e * g * ((1 - e) * (1 - e)) + (1 - e) * g * (e * e) -
            (1 - e) * g * (e * (1 - e)) := by noncomm_ring
      _ = -((e * e) * g * (1 - e) + (e * (1 - e)) * g * e - ((1 - e) * e) * g * (1 - e) -
            ((1 - e) * (1 - e)) * g * e) := by
          rw [hoe, hoo, hee, heo]; noncomm_ring
      _ = -((e - (1 - e)) * (e * g * (1 - e) + (1 - e) * g * e)) := by noncomm_ring
  exact LinearMap.congr_fun key x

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

/-- An acyclic complex of vector spaces admits a linear contraction that anticommutes with
the parity operator: the odd part of any contraction. -/
theorem Acyclic.exists_odd_contraction {A : GComplex K} (hA : A.Acyclic) :
    ∃ h : A.V →ₗ[K] A.V, (∀ x, A.d (h x) + h (A.d x) = x) ∧ ∀ x, h (A.sgn x) = -A.sgn (h x) :=
  let ⟨h, hh⟩ := hA.exists_contraction
  ⟨A.oddPart h, A.oddPart_contraction hh, A.oddPart_sgn h⟩

end Field

end ExoticS4.GComplex
