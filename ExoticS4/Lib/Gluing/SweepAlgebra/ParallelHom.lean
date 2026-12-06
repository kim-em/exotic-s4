module

public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelPassage

/-!
# Transport on the Hom of two mixed-colour parallel crossings

F l.1628–1661, 1734–1745, 2574–2576. The resolution cylinders give
conjugation on supported Hom matrices after the colour difference is
inverted. The Hom operator is the graded commutator with the actual
two saddle matrices. All maps below use the fixed upward chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory CategoryTheory.Limits
open scoped Web

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Pigments R}

local notation "K" => parallelFamily (P := P) (k := k)

private theorem smul_entry (r : k) (f : K ⟶ K) (i j : Bool) : (r • f) i j = r • f i j := rfl

private theorem diag_scalar (z : k) : parallelPassageDiag (P := P) z z = z • 𝟙 K := by
  apply Mat_.hom_ext; intro i j; cases i <;> cases j <;>
    simp [parallelPassageDiag, smul_entry]

/-- The cleared foam passage divided by the invertible colour difference
has the regular increasing passage as its actual inverse (F l.1741–1745). -/
def parallelPassageIso (z : kˣ) : K ≅ K where
  hom := (↑z⁻¹ : k) • parallelCleared (z : k)
  inv := parallelIncreasing (z : k)
  hom_inv_id := by
    rw [Linear.smul_comp, (parallel_passage_roundTrip (P := P) (z : k)).1,
      diag_scalar, smul_smul, Units.inv_mul, one_smul]
  inv_hom_id := by
    rw [Linear.comp_smul, (parallel_passage_roundTrip (P := P) (z : k)).2,
      diag_scalar, smul_smul, Units.inv_mul, one_smul]

@[reassoc]
private theorem hom_intertwines (z : kˣ) :
    (parallelPassageIso (P := P) z).hom ≫ parallelMatrix true (z : k) =
      parallelMatrix false (z : k) ≫ (parallelPassageIso z).hom :=
  (Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg ((↑z⁻¹ : k) • ·) (parallel_passage (P := P) (z : k)).1.symm).trans
      (Linear.comp_smul _ _ _ _ _ _).symm)

@[reassoc]
private theorem inv_intertwines (z : kˣ) :
    parallelMatrix true (z : k) ≫ (parallelPassageIso (P := P) z).inv =
      (parallelPassageIso z).inv ≫ parallelMatrix false (z : k) :=
  (parallel_passage (P := P) (z : k)).2

private def doubleEntry (i : Bool) : (K).X i ⟶ (K).X i :=
  forgetDegree.map (X := parallelResolution i) (Y := shiftObj (parallelResolution i) 2)
    (parallelDoubleSaddle i)

private theorem doubleEntry_natural (i j : Bool) (f : (K).X i ⟶ (K).X j) :
    doubleEntry i ≫ f = f ≫ doubleEntry j := by
  apply Subtype.ext
  change (parallelDoubleSaddle (P := P) (k := k) i).val ⬝ f.val =
    f.val ⬝ (parallelDoubleSaddle (P := P) (k := k) j).val
  rw [parallelDoubleSaddle_val, parallelDoubleSaddle_val]
  dsimp only
  erw [Matrix.add_mul, Matrix.mul_add]
  exact congrArg₂ (· + ·) (f.property.dotMat_bdOut P false) (f.property.dotMat_bdOut P true)

private def squareMatrix (z : k) : K ⟶ K := fun i j => match i, j with
  | false, false => (-z) • doubleEntry false
  | true, true => (-z) • doubleEntry true
  | _, _ => 0

private theorem parallel_square (s : Bool) (z : k) :
    parallelMatrix (P := P) s z ≫ parallelMatrix s z = squareMatrix z := by
  apply Mat_.hom_ext; intro i j
  rw [parallel_comp_apply]
  cases s <;> cases i <;> cases j <;>
    simp only [parallelMatrix, squareMatrix, comp_zero, zero_comp,
      add_zero, zero_add, Linear.smul_comp, Linear.comp_smul, smul_zero] <;> rfl

/-- The two squared crossing matrices act identically at the two ends
of every supported Hom matrix in the fixed port chart (F l.1628–1661). -/
theorem parallel_curvature_commutes (source target : Bool) (z : k) (f : K ⟶ K) :
    (parallelMatrix source z ≫ parallelMatrix source z) ≫ f =
      f ≫ (parallelMatrix target z ≫ parallelMatrix target z) := by
  rw [parallel_square, parallel_square]
  apply Mat_.hom_ext; intro i j
  rw [parallel_comp_apply, parallel_comp_apply]
  cases i <;> cases j <;> simp only [squareMatrix, comp_zero,
    zero_comp, add_zero, zero_add, Linear.smul_comp, Linear.comp_smul,
    doubleEntry_natural]

/-- Graded Hom differential in resolution coordinates, with sign
`ε = (-1)^h` on a homogeneous coefficient (F l.1628–1632). -/
def parallelHomD (source target : Bool) (z ε : k) (f : K ⟶ K) : K ⟶ K :=
  f ≫ parallelMatrix target z - ε • (parallelMatrix source z ≫ f)

/-- Equal port potentials cancel in the Hom differential, before inverting
the colour difference (F l.1628–1632, 1646–1661). -/
theorem parallelHomD_sq (source target : Bool) (z ε : k) (hε : ε * ε = 1) (f : K ⟶ K) :
    parallelHomD source target z (-ε) (parallelHomD source target z ε f) = 0 := by
  have hc := (Category.assoc (parallelMatrix source z) (parallelMatrix source z) f).symm.trans
    (parallel_curvature_commutes source target z f)
  simp only [parallelHomD, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp,
    Linear.comp_smul, Category.assoc, neg_smul, smul_sub, smul_smul, neg_mul, hε, one_smul, hc]
  abel

/-- The regular matrix going from one sign of crossing to the other.
Only the decreasing direction carries the clearing factor (F l.1741–1745). -/
def parallelExchange (s : Bool) (z : k) : K ⟶ K :=
  if s then parallelIncreasing z else parallelCleared z

@[reassoc]
private theorem passage_comm (s : Bool) (z : k) :
    parallelMatrix (P := P) s z ≫ parallelExchange s z =
      parallelExchange s z ≫ parallelMatrix (!s) z :=
  match s with
  | false => (parallel_passage (P := P) z).1
  | true => (parallel_passage (P := P) z).2

private theorem passage_roundTrip (s : Bool) (z : k) :
    parallelExchange (P := P) s z ≫ parallelExchange (!s) z = z • 𝟙 K :=
  match s with
  | false => (parallel_passage_roundTrip (P := P) z).1.trans (diag_scalar z)
  | true => (parallel_passage_roundTrip (P := P) z).2.trans (diag_scalar z)

/-- Exchange the mixed crossing at both ends of a coupon before inverting
the colour difference (F l.1741–1745, 2574–2576). -/
def exchangeParallelHom (source target : Bool) (z : k) (f : K ⟶ K) : K ⟶ K :=
  parallelExchange (!source) z ≫ f ≫ parallelExchange target z

/-- The cleared exchange takes Hom primitives to Hom primitives, for either
crossing order independently at the two banks (F l.1628–1632, 1741–1745). -/
theorem exchangeParallelHom_d (source target : Bool) (z ε : k) (f : K ⟶ K) :
    parallelHomD (!source) (!target) z ε (exchangeParallelHom source target z f) =
      exchangeParallelHom source target z (parallelHomD source target z ε f) := by
  simp only [parallelHomD, exchangeParallelHom, Category.assoc, Preadditive.sub_comp,
    Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, passage_comm,
    passage_comm_assoc, Bool.not_not]

/-- The two exchanges give one factor of the colour difference per bank
(F l.1741–1745). -/
theorem exchangeParallelHom_twice (source target : Bool) (z : k) (f : K ⟶ K) :
    exchangeParallelHom (!source) (!target) z (exchangeParallelHom source target z f) =
      (z * z) • f := by
  simp only [exchangeParallelHom, Bool.not_not, Category.assoc, passage_roundTrip,
    reassoc_of% passage_roundTrip, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    Category.id_comp, smul_smul]

/-- Conjugation exchanges the two mixed-colour charts while carrying the
full Hom differential, including the odd sign (F l.1734–1745, 2574–2576). -/
theorem parallel_conjugate_d (z : kˣ) (ε : k) (f : K ⟶ K) :
    let I := parallelPassageIso (P := P) z
    parallelHomD true true (z : k) ε (I.inv ≫ f ≫ I.hom) =
      I.inv ≫ parallelHomD false false (z : k) ε f ≫ I.hom := by
  simp only [parallelHomD, Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub,
    Linear.smul_comp, Linear.comp_smul, hom_intertwines, inv_intertwines_assoc]

end ExoticS4.Gl2.Tangle.FoamCat
