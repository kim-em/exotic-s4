module

public import ExoticS4.Lib.ArcGroup.ArcPresentation
public import ExoticS4.Lib.Homological.DGCat.OrderGraded

/-!
# The graded coefficients at the two cable legs

In one color the ordered pair of legs has two independent squared trace series.
Joint denominators use their constant coefficients (X l.5850–5855, 6076–6081).
The first-jet localization in Section 10 takes place at the matched scalar target,
where the leg series are read on their matched polygons (X l.6042–6052, 6424–6428).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.CableLegs

open MvPolynomial
open scoped PowerSeries

variable {k : Type} [CommRing k]

/-- The two free leg series with the chosen joint ordinary tests
(X l.5850–5855, 6076–6081). -/
def presentation (tests : Set (MvPolynomial (Fin 2) k)) : ArcPresentation k (Fin 2) where
  equations := ∅
  ordinary := tests
  first := ∅

/-- The ring (J_{\mathrm{legs}}) of the two free leg series with joint ordinary denominators
(X l.5850–5855, 6076–6081). -/
abbrev Ring (tests : Set (MvPolynomial (Fin 2) k)) := (presentation tests).Ring

variable (tests : Set (MvPolynomial (Fin 2) k))

/-- The two-leg coefficient category for the cable and the outer scalar extension
(X l.5850–5855, 6424–6428). -/
abbrev category : DGCat k :=
  @DGCat.ofOrderGradedAlgebra k (Ring tests) _ _ _ (presentation tests).homogeneousPart
    (presentation tests).gradedAlgebra

/-- The order-`n` squared trace coefficient at the chosen leg
(X l.5850–5855, 6076–6081). -/
def coeff (i : Fin 2) (n : ℕ) : Ring tests := (presentation tests).read (X i) n

/-- An order-`n` leg coefficient has bidegree `(-2n, 2n)`
(X l.3876–3882, 6066–6081, 6424–6428). -/
theorem coeff_deg (i : Fin 2) (n : ℕ) :
    coeff tests i n ∈ ((category tests).Hom () ()).deg (-2 * n) (2 * n) := by
  rw [DGCat.ofOrderGradedAlgebra_deg]
  exact (presentation tests).read_mem_homogeneousPart (X i) n

/-- Each joint ordinary test and its actual inverse are in degree `(0,0)`
(X l.5850–5855, 6042–6049, 6076–6081). -/
theorem ordinary_denominator (f : tests) :
    let A := (category tests).Hom () ()
    let d := (presentation tests).read f 0
    d ∈ A.deg 0 0 ∧ ∃ e : Ring tests, e ∈ A.deg 0 0 ∧ d * e = 1 := by
  let P := presentation tests
  let f' : P.ordinary := f
  let e : MvPolynomial P.Variable k := X (.inr (.inl f'))
  let mk := Ideal.Quotient.mkₐ k (Ideal.span P.relations)
  change P.read f 0 ∈ ((category tests).Hom () ()).deg (-2 * 0) (2 * 0) ∧
    ∃ v : Ring tests, v ∈ ((category tests).Hom () ()).deg (-2 * 0) (2 * 0) ∧
      P.read f 0 * v = 1
  rw [DGCat.ofOrderGradedAlgebra_deg]
  refine ⟨P.read_mem_homogeneousPart f 0, mk e, ?_, ?_⟩
  · exact Submodule.mem_map.mpr ⟨e, isWeightedHomogeneous_X k P.weight (.inr (.inl f')), rfl⟩
  · apply sub_eq_zero.mp
    rw [ArcPresentation.read, ← map_mul, ← map_one mk, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr ⟨f', rfl⟩)))

/-- On any left cable module the first jet shifts `(h,q)` to `(h-2,q+2)`
(X l.5850–5855, 6066–6081). -/
theorem first_actL_deg (L : (category tests).LeftModule) (i : Fin 2) {h q : ℤ}
    {x : (L.obj ()).V} (hx : x ∈ (L.obj ()).deg h q) :
    L.actL () () (coeff tests i 1) x ∈ (L.obj ()).deg (h - 2) (q + 2) :=
  L.actL_mem () () (coeff_deg tests i 1) hx (by omega) (by omega)

/-- The right action at the outer derived tensor has the same shift
(X l.3876–3882, 6066–6081, 6424–6428). -/
theorem first_actR_deg (M : (category tests).RightModule) (i : Fin 2) {h q : ℤ}
    {x : (M.obj ()).V} (hx : x ∈ (M.obj ()).deg h q) :
    M.actR () () x (coeff tests i 1) ∈ (M.obj ()).deg (h - 2) (q + 2) :=
  M.actR_mem () () hx (coeff_deg tests i 1) (by omega) (by omega)

/-- The regular left cable module, pointed by the identity at the vacuum
(X l.5854–5855, 5975–5996). -/
abbrev regular : (category tests).LeftModule := (category tests).yoneda ()

variable {R : Type*} [CommRing R] [Algebra k R]

private theorem aeval_constant (a : Fin 2 → R⟦X⟧) (f : MvPolynomial (Fin 2) k) :
    PowerSeries.coeff 0 (aeval a f) = aeval (fun i => PowerSeries.constantCoeff (a i)) f := by
  let c : R⟦X⟧ →ₐ[k] R :=
    { PowerSeries.constantCoeff with
      commutes' := fun r => by
        simp [IsScalarTower.algebraMap_apply k R R⟦X⟧] }
  have eval : c.comp (aeval a) = aeval (fun i => PowerSeries.constantCoeff (a i)) := by
    ext i : 1
    simp [c]
  exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (DFunLike.congr_fun eval f)

/-- Any admissible ordinary assignment extends to the two free arcs
`t_i(u) = r_i + u`, with first coefficients equal to one (X l.5850–5855, 6076–6081). -/
def linearPoint (r : Fin 2 → R) (hr : ∀ f : tests, IsUnit (aeval r f.val)) :
    (presentation tests).Point R where
  val i := PowerSeries.C (r i) + PowerSeries.X
  satisfies := fun f => False.elim f.property
  ordinaryInv f := ↑((hr f).unit⁻¹)
  ordinary_inv f := by
    rw [aeval_constant]
    simp
  firstInv f := False.elim f.property
  first_inv f := False.elim f.property

/-- The regular module's unit is closed in `(0,0)`, and either first coefficient acts
on it by a nonzero element of `(-2,2)` whenever the ordinary tests admit a point
in a nontrivial algebra (X l.5850–5855, 5975–5996, 6076–6081). -/
theorem regular_first_on_unit [Nontrivial R]
    (r : Fin 2 → R) (hr : ∀ f : tests, IsUnit (aeval r f.val)) (i : Fin 2) :
    let A := category tests
    let L := regular tests
    let u := A.id ()
    let x := L.actL () () (coeff tests i 1) u
    (L.obj ()).d u = 0 ∧ u ∈ (L.obj ()).deg 0 0 ∧ x = coeff tests i 1 ∧
      x ∈ (L.obj ()).deg (-2) 2 ∧ x ≠ 0 := by
  let A := category tests
  let L := regular tests
  have hact : L.actL () () (coeff tests i 1) (A.id ()) = coeff tests i 1 := by
    change A.compL () () () (coeff tests i 1) (A.id ()) = coeff tests i 1
    exact A.compL_id () () _
  refine ⟨A.id_closed (), A.id_deg (), hact, ?_, ?_⟩
  · rw [hact]
    exact coeff_deg tests i 1
  · rw [hact]
    let e := (linearPoint tests r hr).eval (presentation tests)
    have he : e (coeff tests i 1) = 1 := by
      simp [e, coeff, linearPoint, PowerSeries.coeff_X]
    intro hz
    exact one_ne_zero (he.symm.trans (hz ▸ map_zero e))

/-- A concrete joint ordinary test, (t_{0,0} + t_{1,0} - 1), admits the point
`(1,1)` over `ℚ`; the arc through it gives a nonzero first action on the unit
(X l.5850–5855, 6076–6081). -/
theorem joint_regular_first (i : Fin 2) :
    let tests : Set (MvPolynomial (Fin 2) ℚ) := {X 0 + X 1 - 1}
    (regular tests).actL () () (coeff tests i 1) ((category tests).id ()) ≠ 0 := by
  dsimp
  refine (regular_first_on_unit _ (fun _ => (1 : ℚ)) ?_ i).2.2.2.2
  rintro ⟨f, hf⟩
  have h : f = (X 0 + X 1 - 1 : MvPolynomial (Fin 2) ℚ) := hf
  simp [h]

end ExoticS4.Handles.CableLegs
