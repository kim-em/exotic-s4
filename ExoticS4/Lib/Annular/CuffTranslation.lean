module

public import ExoticS4.Lib.Annular.OrientedCore
public import ExoticS4.Lib.Annular.PortPotential
public import ExoticS4.Lib.Annular.WirePoint

/-!
# Coefficient reduction of the signed cuff powers

The standard arc representation of the positive product-framed core is
evaluated at the shade parameter (X l.3883–3889, 5074–5092). Negative cores
use its dual. The two evaluations at 0 and η agree on reduction on all
signed powers (X l.7702–7705, 7739–7745).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open Matrix PowerSeries

variable {k : Type} [Field k]

/-- Evaluate an arc with dual-number coefficients at the infinitesimal
shade. Only the residue of the first coefficient contributes (X l.5089–5092). -/
def atInfinitesimal : (DualNumber k)⟦X⟧ →+* DualNumber k where
  toFun f := ⟨(constantCoeff f).fst, (constantCoeff f).snd + (coeff 1 f).fst⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · change (constantCoeff (f + g)).fst = (constantCoeff f).fst + (constantCoeff g).fst
      rw [map_add, TrivSqZeroExt.fst_add]
    · change (constantCoeff (f + g)).snd + (coeff 1 (f + g)).fst =
        ((constantCoeff f).snd + (coeff 1 f).fst) + ((constantCoeff g).snd + (coeff 1 g).fst)
      simp only [map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, add_add_add_comm]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change (constantCoeff (f * g)).fst = (constantCoeff f).fst * (constantCoeff g).fst
      rw [map_mul, TrivSqZeroExt.fst_mul]
    · change (constantCoeff (f * g)).snd + (coeff 1 (f * g)).fst =
        (constantCoeff f).fst * ((constantCoeff g).snd + (coeff 1 g).fst) +
        ((constantCoeff f).snd + (coeff 1 f).fst) * (constantCoeff g).fst
      simp only [map_mul, PowerSeries.coeff_one_mul, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.fst_add, DualNumber.snd_mul]
      ring

/-- Both point evaluations have the same marked coefficient reduction.
This uses the constant coefficient of the same arc (X l.5136–5140, 7739–7745). -/
theorem atInfinitesimal_reduce (f : (DualNumber k)⟦X⟧) :
    (atInfinitesimal f).fst = (constantCoeff f).fst := rfl

/-- The coefficient of the standard or dual core representation, in the
fixed basis and its dual, evaluated on the same arc (X l.3883–3889, 5089–5092). -/
def signedCoreCoeff {A R : Type} [CommRing A] [CommRing R] (read : A⟦X⟧ →+* R)
    (g : ArcGroup.constDetSubgroup A) (positive : Bool) (i j : Fin 2) : R :=
  if positive then read (g.val.val i j) else read ((g⁻¹).val.val j i)

/-- The transverse tensor power retains the sign of every factor and the
corresponding basis. Its matrix entry is the product of the signed entries
(X l.3863–3889, 7702–7705). -/
def signedPowerCoeff {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι]
    (read : A⟦X⟧ →+* R) (g : ArcGroup.constDetSubgroup A) (sign : ι → Bool)
    (i j : ι → Fin 2) : R :=
  ∏ a, signedCoreCoeff read g (sign a) (i a) (j a)

/-- Geometric appending of standard and dual factors on the classical
power basis concatenates their entries (X l.7702–7712). -/
theorem signedPowerCoeff_append {A R ι κ : Type} [CommRing A] [CommRing R]
    [Fintype ι] [Fintype κ] (read : A⟦X⟧ →+* R) (g : ArcGroup.constDetSubgroup A)
    (sign₁ : ι → Bool) (sign₂ : κ → Bool) (i₁ j₁ : ι → Fin 2) (i₂ j₂ : κ → Fin 2) :
    signedPowerCoeff read g (Sum.elim sign₁ sign₂) (Sum.elim i₁ i₂) (Sum.elim j₁ j₂) =
      signedPowerCoeff read g sign₁ i₁ j₁ * signedPowerCoeff read g sign₂ i₂ j₂ := by
  simp only [signedPowerCoeff, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- On the marked basis of any signed cuff power, the infinitesimal and
ordinary shades give the same matrix after reduction (X l.7739–7745). -/
theorem signedPowerCoeff_reduce {ι : Type} [Fintype ι]
    (g : ArcGroup.constDetSubgroup (DualNumber k)) (sign : ι → Bool)
    (i j : ι → Fin 2) :
    (signedPowerCoeff atInfinitesimal g sign i j).fst =
      (signedPowerCoeff constantCoeff g sign i j).fst := by
  change (wireResidue k).hom (signedPowerCoeff atInfinitesimal g sign i j) =
    (wireResidue k).hom (signedPowerCoeff constantCoeff g sign i j)
  simp only [signedPowerCoeff, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  cases sign a <;> rfl

private def testArc (k : Type) [Field k] : ArcGroup.constDetSubgroup (DualNumber k) :=
  wireRoot (i := 0) (j := 1) (by decide) 1 1

private theorem testArc_inv :
    (testArc k)⁻¹ = wireRoot (i := 0) (j := 1) (by decide) 1 (-1) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  apply Units.ext
  change Matrix.transvection (0 : Fin 2) 1 (PowerSeries.C (-1 : DualNumber k) * X ^ 1) *
    Matrix.transvection 0 1 (PowerSeries.C (1 : DualNumber k) * X ^ 1) = 1
  rw [Matrix.transvection_mul_transvection_same (i := (0 : Fin 2)) (j := 1) (by decide)]
  have h : C (-1 : DualNumber k) * X ^ 1 + C 1 * X ^ 1 = 0 := by
    rw [← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul]
  rw [h]
  simp [Matrix.transvection]

private theorem infinitesimal_X : atInfinitesimal (X : (DualNumber k)⟦X⟧) = DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · change (constantCoeff (X : (DualNumber k)⟦X⟧)).fst = 0
    simp
  · change (constantCoeff (X : (DualNumber k)⟦X⟧)).snd +
      (coeff 1 (X : (DualNumber k)⟦X⟧)).fst = 1
    simp

private theorem testArc_positive (i j : Fin 2) :
    signedCoreCoeff atInfinitesimal (testArc k) true i j =
      Matrix.transvection (0 : Fin 2) 1 (DualNumber.eps : DualNumber k) i j := by
  change atInfinitesimal (Matrix.transvection (0 : Fin 2) 1 (C 1 * X ^ 1) i j) = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, infinitesimal_X]

private theorem testArc_negative (i j : Fin 2) :
    signedCoreCoeff atInfinitesimal (testArc k) false i j =
      Matrix.transvection (0 : Fin 2) 1 (-DualNumber.eps : DualNumber k) j i := by
  rw [signedCoreCoeff, testArc_inv]
  change atInfinitesimal (Matrix.transvection (0 : Fin 2) 1 (C (-1) * X ^ 1) j i) = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, infinitesimal_X]

private theorem testArc_constant (positive : Bool) (i j : Fin 2) :
    signedCoreCoeff constantCoeff (testArc k) positive i j =
      (1 : Matrix (Fin 2) (Fin 2) (DualNumber k)) i j := by
  cases positive
  · rw [signedCoreCoeff, testArc_inv]
    change constantCoeff (Matrix.transvection (0 : Fin 2) 1 (C (-1) * X ^ 1) j i) = _
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]
  · change constantCoeff (Matrix.transvection (0 : Fin 2) 1 (C 1 * X ^ 1) i j) = _
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

private theorem testArc_diag (positive : Bool) :
    signedCoreCoeff atInfinitesimal (testArc k) positive 0 0 = 1 := by
  cases positive
  · rw [testArc_negative]
    simp [Matrix.transvection]
  · rw [testArc_positive]
    simp [Matrix.transvection]

/-- On a nonempty signed power, the elementary arc \(1+uE_{12}\) has an
off-diagonal infinitesimal entry and gives the identity at the ordinary
shade (X l.5089–5096, 7739–7745). -/
theorem signedPowerCoeff_ne_before_reduction {ι : Type} [Fintype ι]
    (a : ι) (sign : ι → Bool) :
    ∃ g : ArcGroup.constDetSubgroup (DualNumber k),
      (fun i j => signedPowerCoeff constantCoeff g sign i j) =
          (1 : Matrix (ι → Fin 2) (ι → Fin 2) (DualNumber k)) ∧
        ∃ i j : ι → Fin 2,
          signedPowerCoeff atInfinitesimal g sign i j ≠
            signedPowerCoeff constantCoeff g sign i j := by
  classical
  let i : ι → Fin 2 := fun b => if b = a ∧ sign a = false then 1 else 0
  let j : ι → Fin 2 := fun b => if b = a ∧ sign a = true then 1 else 0
  refine ⟨testArc k, ?_, i, j, ?_⟩
  · funext row col
    simp only [signedPowerCoeff, testArc_constant, Matrix.one_apply]
    by_cases h : row = col
    · subst col
      simp
    · obtain ⟨b, hb⟩ := not_forall.mp (fun same => h (funext same))
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)
  simp only [signedPowerCoeff]
  rw [Finset.prod_eq_single a, Finset.prod_eq_single a]
  · have heps : (DualNumber.eps : DualNumber k) ≠ 0 := fun h =>
      one_ne_zero (congrArg TrivSqZeroExt.snd h)
    cases hs : sign a
    · simp [i, j, hs, testArc_negative, testArc_constant, Matrix.transvection, heps]
    · simp [i, j, hs, testArc_positive, testArc_constant, Matrix.transvection, heps]
  · intro b _ hb
    simp [i, j, hb, testArc_constant]
  · simp
  · intro b _ hb
    simp [i, j, hb, testArc_diag]
  · simp

open CategoryTheory Gl2.Tangle in
/-- The actual meridional cut of an oriented power uses the same shade at
the two ends of each product interval. Each port's contributions cancel,
with the physical cut kept, for either of the two pure-shade inclusions
(F l.1599–1613, 1635–1637, X l.7702–7711, 7739–7745). -/
theorem core_portPotential {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Invertible (2 : R)] (P : Gl2.Pigments R) (word : List Bool) (shade : Fin word.length → A) :
    PlanarStack.portPotential ((core word).toFinWeb.toFoam P A) shade shade = 0 :=
  Finset.sum_eq_zero fun c _ => sub_self
    (shade c • FoamCat.boundaryDot (.inl c) ((core word).toFinWeb.toFoam P A))

end ExoticS4.Annular
