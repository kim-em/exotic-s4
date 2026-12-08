module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.NumberTheory.BinaryQuartic.Dehomogenize

/-!
# The generic double cover for the matching surface

We construct the function field of a nonsingular binary quartic double cover and the
degree-two divisor over infinity used in X 1246–1250 and 1257–1259.
-/

@[expose] public section

open Polynomial TauCeti
open TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace ExoticS4.Characters.QuarticFiber

variable {K : Type*} [Field K]

/-- The equation adjoining the square root of the dehomogenized quartic (X 1246–1250). -/
noncomputable def equation (f : BinaryQuartic K) : (RatFunc K)[X] :=
  X ^ 2 - C (algebraMap K[X] (RatFunc K) f.dehomogenize)

/-- The quartic cover's function field over the original coefficient field (X 1246–1250). -/
abbrev FunctionField (f : BinaryQuartic K) := AdjoinRoot (equation f)

private theorem natDegree_pos {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    0 < f.dehomogenize.natDegree :=
  lt_of_lt_of_le (by decide : 0 < 3) (BinaryQuartic.disc_ne_zero_iff.mp hf).1

/-- A nonsingular quartic gives an irreducible quadratic over the rational function field
(X 1246–1250). The same statement applies after any extension of the coefficients. -/
theorem irreducible_equation {f : BinaryQuartic K} (hf : f.disc ≠ 0) :
    Irreducible (equation f) := by
  unfold equation
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hs := (BinaryQuartic.disc_ne_zero_iff.mp hf).2.squarefree
  obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos _ (natDegree_pos hf)) hs.ne_zero
  have hord := congrArg (Place.adicOfIrreducible hp).ord hb
  simp only [Place.ord_pow, Place.ord_adicOfIrreducible_algebraMap_of_squarefree hp hs,
    ite_eq_left hpf] at hord
  omega

/-- The root of the generic quartic equation (X 1246–1250). -/
noncomputable def root (f : BinaryQuartic K) : FunctionField f := AdjoinRoot.root (equation f)

/-- The root satisfies the quartic double-cover equation (X 1246–1250). -/
theorem root_sq (f : BinaryQuartic K) :
    root f ^ 2 = algebraMap (RatFunc K) (FunctionField f)
      (algebraMap K[X] (RatFunc K) f.dehomogenize) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap K[X] (RatFunc K) f.dehomogenize)
  rw [← equation] at hroot
  simpa only [root, AdjoinRoot.algebraMap_eq] using hroot

private theorem monic_equation (f : BinaryQuartic K) : (equation f).Monic :=
  monic_X_pow_sub_C _ (by decide : 2 ≠ 0)

variable {f : BinaryQuartic K} [Fact (Irreducible (equation f))]

instance : FiniteDimensional (RatFunc K) (FunctionField f) :=
  (monic_equation f).finite_adjoinRoot

/-- The root generates the double-cover field (X 1246–1250). -/
theorem adjoin_root_eq_top : (RatFunc K)⟮root f⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top (equation f)

/-- A nonsingular quartic double cover has degree two over the coordinate line (X 1257). -/
theorem finrank_eq_two (hf : f.disc ≠ 0) : Module.finrank (RatFunc K) (FunctionField f) = 2 :=
  finrank_ratFunc_eq_two_of_sq_eq (BinaryQuartic.disc_ne_zero_iff.mp hf).2.squarefree
    (natDegree_pos hf) adjoin_root_eq_top (root_sq f)

instance : IsScalarTower K (RatFunc K) (FunctionField f) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The nonsingular quartic double cover has genus one (X 1246–1250). -/
theorem genus_eq_one [CharZero K] (hf : f.disc ≠ 0) : genus K (FunctionField f) = 1 := by
  rw [genus_eq_of_sq_eq (by norm_num : (2 : K) ≠ 0)
    (BinaryQuartic.disc_ne_zero_iff.mp hf).2.squarefree (natDegree_pos hf)
    adjoin_root_eq_top (root_sq f)]
  have hmin := (BinaryQuartic.disc_ne_zero_iff.mp hf).1
  have hmax := f.natDegree_dehomogenize_le
  omega

/-- The divisor over infinity is defined over the coefficient field and uses the full fibre,
with ramification multiplicities (X 1257–1259). -/
noncomputable def infinityDivisor (f : BinaryQuartic K) [Fact (Irreducible (equation f))] :
    Divisor K (FunctionField f) :=
  Divisor.conorm K (FunctionField f) (WeilDivisor.ofPoint (Place.infty K))

/-- The divisor over infinity is effective (X 1257–1259). -/
theorem infinityDivisor_nonneg : 0 ≤ infinityDivisor f :=
  Divisor.conorm_nonneg K (FunctionField f) (WeilDivisor.ofPoint_nonneg _)

/-- The divisor over infinity has degree two, including when infinity is a branch point
(X 1257–1259). -/
theorem degree_infinityDivisor [CharZero K] (hf : f.disc ≠ 0) :
    Divisor.degree (infinityDivisor f) = 2 := by
  rw [infinityDivisor, Divisor.degree_conorm_of_isSeparable_of_finrank_eq_one K
    (FunctionField f) (Module.finrank_self K)]
  simp [finrank_eq_two hf, Divisor.degree_ofPoint, Place.degree_infty]

end ExoticS4.Characters.QuarticFiber
