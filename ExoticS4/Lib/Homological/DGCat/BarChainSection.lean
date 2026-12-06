/-
Preserving the length-zero section of a bar comparison (X l.8148–8153).
-/
module

public import ExoticS4.Lib.Homological.FieldFormality
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Homological.Subcomplex

/-!
# Correcting a graded section

A surjective quasi-isomorphism over a field has acyclic kernel. A graded
section can be corrected to a chain section by contracting its differential
defect in that kernel. Where the defect is zero, the corrected section
retains the original value.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [Field k] {A B : GComplex k}

private def kernelComplex (f : Hom A B) : Subcomplex A where
  carrier := f.f.ker
  d_mem x hx := by
    change f.f (A.d x) = 0
    change f.f x = 0 at hx
    rw [f.comm_apply, hx, map_zero]
  sgn_mem x hx := by
    change f.f (A.sgn x) = 0
    change f.f x = 0 at hx
    rw [f.sgn_apply, hx, map_zero]
  proj_mem p x hx := by
    change f.f (A.proj p x) = 0
    change f.f x = 0 at hx
    exact (LinearMap.congr_fun (f.proj_natural p) x).trans
      (by rw [LinearMap.comp_apply, hx, map_zero])

private theorem kernelComplex_acyclic (f : Hom A B) (hf : f.QuasiIso)
    (hs : Function.Surjective f.f) : (kernelComplex f).complex.Acyclic := by
  apply acyclic_of_cycles_bound
  rintro ⟨x, hx⟩ hc
  change f.f x = 0 at hx
  have hd : A.d x = 0 := congrArg Subtype.val hc
  have hxH : f.mapH (A.cls x hd) = 0 := by
    rw [f.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨0, (map_zero _).trans hx.symm⟩
  obtain ⟨y, hy⟩ := (cls_eq_zero_iff_exists A x hd).1 (hf.1 (hxH.trans (map_zero _).symm))
  have hyc : B.d (f.f y) = 0 := by rw [← f.comm_apply, hy, hx]
  obtain ⟨η, hη⟩ := hf.2 (B.cls (f.f y) hyc)
  obtain ⟨z, hz, rfl⟩ := exists_cls η
  rw [f.mapH_cls] at hη
  have he := hη.symm
  simp only [cls, Submodule.Quotient.eq] at he
  obtain ⟨w, hw⟩ : ∃ w, B.d w = f.f y - f.f z := he
  obtain ⟨u, hu⟩ := hs w
  have hv : f.f (y - z - A.d u) = 0 := by
    rw [map_sub, map_sub, f.comm_apply, hu, hw, sub_self]
  refine ⟨⟨y - z - A.d u, hv⟩, Subtype.ext ?_⟩
  change A.d (y - z - A.d u) = x
  rw [map_sub, map_sub, hy, hz, A.d_d, sub_zero, sub_zero]

private theorem homogeneous_contraction {K : GComplex k} (hK : K.Acyclic) :
    ∃ s : K.V →ₗ[k] K.V, (∀ x, K.d (s x) + s (K.d x) = x) ∧
      ∀ h q : ℤ, ∀ x ∈ K.deg h q, s x ∈ K.deg (h - 1) q := by
  obtain ⟨s, hs⟩ := hK.exists_contraction
  refine ⟨homogeneousPart s (-1) 0, ?_, ?_⟩
  · suffices h : K.d ∘ₗ homogeneousPart s (-1) 0 + homogeneousPart s (-1) 0 ∘ₗ K.d =
        LinearMap.id from LinearMap.congr_fun h
    refine K.hom_ext fun h q x hx => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [homogeneousPart_apply s (-1) 0 hx,
      homogeneousPart_apply s (-1) 0 (K.d_deg h q x hx), K.d_proj_shift]
    simp only [add_zero]
    rw [show h + -1 + 1 = h by omega, show h + 1 + -1 = h by omega, ← map_add, hs]
    exact K.proj_of_mem (h, q) hx
  · intro h q x hx
    simpa only [sub_eq_add_neg, add_zero] using homogeneousPart_mem s (-1) 0 hx

/-- Correct a graded section of a quasi-isomorphism to a chain section,
retaining the original values on which the differential already commutes
(X l.8148–8153). -/
theorem Hom.exists_chain_section_preserving (f : Hom A B) (hf : f.QuasiIso)
    (t : B.V →ₗ[k] A.V) (ht : ∀ x, f.f (t x) = x)
    (htdeg : ∀ h q : ℤ, ∀ x ∈ B.deg h q, t x ∈ A.deg h q) :
    ∃ s : Hom B A, (∀ x, f.f (s.f x) = x) ∧
      ∀ x, A.d (t x) = t (B.d x) → s.f x = t x := by
  let K := kernelComplex f
  have hK : K.complex.Acyclic := kernelComplex_acyclic f hf (fun x => ⟨t x, ht x⟩)
  obtain ⟨s, hs, hsdeg⟩ := homogeneous_contraction hK
  let e : B.V →ₗ[k] K.carrier :=
    (A.d ∘ₗ t - t ∘ₗ B.d).codRestrict K.carrier fun x => by
      change f.f (A.d (t x) - t (B.d x)) = 0
      rw [map_sub, f.comm_apply, ht, ht, sub_self]
  have he (x : B.V) : e (B.d x) = -K.complex.d (e x) := by
    apply Subtype.ext
    change A.d (t (B.d x)) - t (B.d (B.d x)) = -(A.d (A.d (t x) - t (B.d x)))
    rw [GComplex.d_d, map_zero, sub_zero, map_sub, GComplex.d_d, zero_sub, neg_neg]
  have hs' (x : K.carrier) : A.d (s x).val + (s (K.complex.d x)).val = x.val :=
    congrArg Subtype.val (hs x)
  let s' : Hom B A :=
    { f := t - K.carrier.subtype ∘ₗ s ∘ₗ e
      comm := by
        refine LinearMap.ext fun x => ?_
        change t (B.d x) - (s (e (B.d x))).val = A.d (t x - (s (e x)).val)
        erw [he, map_neg, map_sub]
        change t (B.d x) - -(s (K.complex.d (e x))).val =
          A.d (t x) - A.d (s (e x)).val
        rw [sub_neg_eq_add]
        have h := hs' (e x)
        change A.d (s (e x)).val + (s (K.complex.d (e x))).val =
          A.d (t x) - t (B.d x) at h
        rw [eq_sub_of_add_eq h]
        abel
      deg_le h q x hx := by
        change t x - (s (e x)).val ∈ A.deg h q
        refine sub_mem (htdeg h q x hx) ?_
        have hed : e x ∈ K.complex.deg (h + 1) q :=
          sub_mem (A.d_deg h q _ (htdeg h q x hx)) (htdeg _ _ _ (B.d_deg h q x hx))
        have hs := hsdeg (h + 1) q (e x) hed
        change (s (e x)).val ∈ A.deg (h + 1 - 1) q at hs
        simpa only [add_sub_cancel_right] using hs }
  refine ⟨s', ?_, ?_⟩
  · intro x
    have hx : f.f (s (e x)).val = 0 := (s (e x)).property
    change f.f (t x - (s (e x)).val) = x
    rw [map_sub, hx, sub_zero, ht]
  · intro x hx
    have hex : e x = 0 := Subtype.ext (sub_eq_zero.mpr hx)
    change t x - (s (e x)).val = t x
    erw [hex, map_zero s]
    exact sub_zero _

end ExoticS4.GComplex
