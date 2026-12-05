/-
Actual graded subcomplexes and exhaustive unions, for the direct-sum bars of X l.253–258.
-/
module

public import ExoticS4.Lib.Homological.Filtration

/-!
# Convergence of exhaustive increasing unions

The `Filtration` interface records cohomological exhaustivity and separation.
Here both properties are derived from an exhaustive increasing sequence of
actual graded subcomplexes. Every cycle and every bounding chain belongs to a
finite stage. No boundedness of the internal complexes is assumed.
-/

@[expose] public section

namespace ExoticS4.GComplex
variable {k : Type} [CommRing k] (A : GComplex k)

/-- An invariant graded submodule of a bigraded complex. -/
structure Subcomplex where
  /-- The underlying submodule. -/
  carrier : Submodule k A.V
  /-- Invariance under the parity operator. -/
  sgn_mem : ∀ x ∈ carrier, A.sgn x ∈ carrier
  /-- Invariance under the differential. -/
  d_mem : ∀ x ∈ carrier, A.d x ∈ carrier
  /-- Invariance under homogeneous projections. -/
  proj_mem : ∀ p x, x ∈ carrier → A.proj p x ∈ carrier

namespace Subcomplex
variable {A} (S : Subcomplex A)

/-- A graded subcomplex has its induced internal direct-sum grading. -/
theorem isInternal : DirectSum.IsInternal
    (fun p : ℤ × ℤ => (A.deg p.1 p.2).comap S.carrier.subtype) := by
  refine isInternal_of_proj _ (fun _ : ℤ × ℤ => A.V) id
    (fun p => A.proj p ∘ₗ S.carrier.subtype) ?_ ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨s, hs⟩ := A.exists_sum_proj x
    have hx : x = ∑ p ∈ s, (⟨A.proj p x, S.proj_mem p x x.property⟩ : S.carrier) :=
      Subtype.ext (by simpa only [Submodule.coe_sum] using hs)
    exact hx ▸ Submodule.sum_mem _ (fun p _ =>
      Submodule.mem_iSup_of_mem p (A.proj_mem p x))
  · exact fun i j h x hx => A.proj_of_mem_ne (Ne.symm h) hx
  · exact fun x hx => Subtype.ext (A.eq_zero_of_proj x hx)

/-- The induced bigraded complex on an invariant graded submodule. -/
noncomputable def complex : GComplex k where
  V := S.carrier
  deg h q := (A.deg h q).comap S.carrier.subtype
  d := A.d.restrict S.d_mem
  sgn := A.sgn.restrict S.sgn_mem
  isInternal := S.isInternal
  d_sq := LinearMap.ext fun x => Subtype.ext (A.d_d x)
  d_deg h q x hx := A.d_deg h q x hx
  sgn_deg h q x hx := Subtype.ext (A.sgn_deg h q x hx)

/-- Inclusion of a graded subcomplex. -/
def incl : Hom S.complex A where
  f := S.carrier.subtype
  comm := rfl
  deg_le _ _ _ hx := hx

/-- A containment induces a map of graded subcomplexes. -/
def mapTo (T : Subcomplex A) (h : S.carrier ≤ T.carrier) : Hom S.complex T.complex where
  f := S.carrier.inclusion h
  comm := rfl
  deg_le _ _ _ hx := hx

section Field
variable {K : Type} [Field K] {B : GComplex K}

/-- Iterated inclusions of an increasing family agree with its direct inclusion. -/
theorem transH_eq (T : ℕ → Subcomplex B) (hT : Monotone (fun n => (T n).carrier))
    (n : ℕ) : ∀ m,
    transH (fun i => (T i).complex)
      (fun i => (T i).mapTo (T (i + 1)) (hT (Nat.le_succ i))) n m =
      ((T n).mapTo (T (n + m)) (hT (Nat.le_add_right n m))).mapH := by
  intro m
  induction m with
  | zero => exact LinearMap.ext fun ξ =>
      ((Hom.mapH_congr (φ := (T n).mapTo (T n) (hT le_rfl))
        (ψ := Hom.id (T n).complex) (fun _ => rfl) ξ).trans (Hom.mapH_id _ ξ)).symm
  | succ m ih =>
    rw [transH, ih]
    exact LinearMap.ext fun ξ => (Hom.mapH_comp
      ((T (n + m)).mapTo (T (n + m + 1)) (hT (Nat.le_succ _)))
      ((T n).mapTo (T (n + m)) (hT (Nat.le_add_right _ _))) ξ).symm

/-- A stage class killed in the union is killed in a finite later stage. -/
theorem separatedH (T : ℕ → Subcomplex B) (hT : Monotone (fun n => (T n).carrier))
    (hcover : ∀ x : B.V, ∃ n, x ∈ (T n).carrier) (n : ℕ)
    (η : (T n).complex.H) (hη : (T n).incl.mapH η = 0) :
    ∃ m, transH (fun i => (T i).complex)
      (fun i => (T i).mapTo (T (i + 1)) (hT (Nat.le_succ i))) n m η = 0 := by
  obtain ⟨z, hz, rfl⟩ := exists_cls η
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hη
  obtain ⟨w, hw⟩ := hη
  obtain ⟨m, hm⟩ := hcover w
  refine ⟨m, ?_⟩
  rw [transH_eq, Hom.mapH_cls, cls_eq_zero_iff_exists]
  exact ⟨⟨w, hT (Nat.le_add_left m n) hm⟩, Subtype.ext hw⟩

/-- Every class in an exhaustive union of subcomplexes comes from a finite stage. -/
theorem exhaustiveH (T : ℕ → Subcomplex B)
    (hcover : ∀ x : B.V, ∃ n, x ∈ (T n).carrier) (ξ : B.H) :
    ∃ n η, (T n).incl.mapH η = ξ := by
  obtain ⟨z, hz, rfl⟩ := exists_cls ξ
  obtain ⟨n, hn⟩ := hcover z
  exact ⟨n, (T n).complex.cls ⟨z, hn⟩ (Subtype.ext hz), rfl⟩

/-- Exhaustive increasing unions of actual graded subcomplexes converge on
cohomology, with no boundedness hypothesis on the internal complexes. -/
noncomputable def filtration (T : ℕ → Subcomplex B)
    (hT : Monotone (fun n => (T n).carrier))
    (hcover : ∀ x : B.V, ∃ n, x ∈ (T n).carrier) : Filtration B where
  stage n := (T n).complex
  next n := (T n).mapTo (T (n + 1)) (hT (Nat.le_succ n))
  incl n := (T n).incl
  incl_next _ _ := rfl
  exhaustive := exhaustiveH T hcover
  separated := separatedH T hT hcover

end Field

end Subcomplex
end ExoticS4.GComplex
