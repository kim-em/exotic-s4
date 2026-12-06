module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Unitriangular
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The ordinary projector images on one axis

Over a characteristic-zero field the symmetric-power projector splits on
tensor powers. Its determinant translates have scalar endomorphisms and
are pairwise orthogonal at fixed winding (X 1770–1775, 1786–1806,
3947–3953, 3962–3976). All actions here are ordinary representations.
-/

public noncomputable section

namespace ExoticS4.Annular.Ordinary

open TauCeti Matrix Representation MvPolynomial
open scoped TensorProduct

variable (k : Type) [Field k] [CharZero k]

/-- The ordinary pure label of highest weight `n` and determinant twist `t`,
in the binary-form realization. -/
abbrev label (n : ℕ) (t : ℤ) :=
  charTwist ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ t) (polynomialRep (Fin 2) k n)

/-- Quotient to symmetric tensors intertwines the defining action. -/
def toSym (n : ℕ) : IntertwiningMap (tensorPowerRep k 2 n) (symPowerRep k 2 n) where
  toLinearMap := SymmetricPower.mk k (Fin n) (Fin 2 → k)
  isIntertwining' g := by
    rw [Representation.symmetricPower_apply, Representation.tensorPower_apply]
    exact LinearMap.ext fun x => (SymmetricPower.map_mk (stdRep k 2 g) x).symm

private theorem sym_split (n : ℕ) (x : SymmetricPower k (Fin n) (Fin 2 → k)) :
    toSym k n (((n.factorial : k)⁻¹) • symPowerToTensorPower k 2 n x) = x := by
  have h := LinearMap.congr_fun (SymmetricPower.mk_comp_toTensorPower
    (R := k) (ι := Fin n) (M := Fin 2 → k)) x
  simpa [toSym, ← symPowerToTensorPower_toLinearMap, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, Nat.factorial_ne_zero] using
    congrArg (((n.factorial : k)⁻¹) • ·) h

variable {k} {G V W : Type} [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Two marked intertwiners splitting a label out of an ordinary power.
The composite on the power is the projector whose image is being identified. -/
structure Splitting (L : Representation k G V) (P : Representation k G W) where
  /-- Include the label into its ambient power. -/
  incl : L.IntertwiningMap P
  /-- Project the power onto the marked label. -/
  proj : P.IntertwiningMap L
  split : Function.LeftInverse proj incl

namespace Splitting

omit [CharZero k]

variable {L : Representation k G V} {P : Representation k G W} (s : Splitting L P)

/-- The power endomorphism obtained by projecting onto the label and including back. -/
def projector := s.incl.comp s.proj

@[simp] theorem projector_apply (x : W) : s.projector x = s.incl (s.proj x) := by rfl

theorem idempotent (x : W) : s.projector (s.projector x) = s.projector x :=
  congrArg s.incl (s.split (s.proj x))

/-- The marked inclusion identifies the label with the actual range representation. -/
def imageEquiv : L.Equiv s.projector.range.toRepresentation :=
  s.incl.equivOfRange s.split.injective
    (LinearMap.range_comp_of_range_eq_top s.incl.toLinearMap
      (LinearMap.range_eq_top.mpr s.split.surjective)).symm

/-- Twisting the split maps by a common determinant character keeps both
underlying linear maps. -/
def twist (χ : G →* kˣ) : Splitting (charTwist χ L) (charTwist χ P) where
  incl := IntertwiningMap.charTwistLinearEquiv χ s.incl
  proj := IntertwiningMap.charTwistLinearEquiv χ s.proj
  split := by simpa only [IntertwiningMap.coe_charTwistLinearEquiv] using s.split

end Splitting

variable (k)

/-- Project a tensor to a binary form and include it by normalized symmetrization.
The determinant twist is allowed to be negative. -/
def labelSplitting (n : ℕ) (t : ℤ) : Splitting (label k n t)
    (charTwist ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ t) (tensorPowerRep k 2 n)) :=
  let e := symPowerRepEquivPolynomialRep k 2 n
  let s : Splitting (polynomialRep (Fin 2) k n) (tensorPowerRep k 2 n) :=
    { incl := (((n.factorial : k)⁻¹) • symPowerToTensorPower k 2 n).comp e.symm.toIntertwiningMap
      proj := e.toIntertwiningMap.comp (toSym k n)
      split := fun x => (congrArg e (sym_split k n (e.symm x))).trans (e.apply_symm_apply x) }
  s.twist _

/-- The ordinary merge to the exterior square. Its composite after the split is
twice the identity before the digon normalization (X 1772–1774). -/
def toExterior : IntertwiningMap (tensorPowerRep k 2 2) (extPowerRep k 2 2) where
  toLinearMap := exteriorPower.fromTensorPower k (Fin 2 → k) 2
  isIntertwining' g := by
    rw [Representation.exteriorPower_apply, Representation.tensorPower_apply]
    exact (exteriorPower.map_comp_fromTensorPower 2 (stdRep k 2 g)).symm

private theorem exterior_split (x) :
    toExterior k ((2 : k)⁻¹ • extPowerToTensorPower k 2 2 x) = x := by
  have h := LinearMap.congr_fun
    (exteriorPower.fromTensorPower_comp_toTensorPower (R := k) (M := Fin 2 → k) 2) x
  simpa [toExterior, ← extPowerToTensorPower_toLinearMap, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, Nat.factorial] using congrArg ((2 : k)⁻¹ • ·) h

/-- The normalized red summand carries the determinant action, with its
specified inclusion and quotient (X 1804–1806). -/
def determinantSplitting : Splitting (detRep k 2) (tensorPowerRep k 2 2) :=
  let e := topExtPowerEquivDet k 2
  { incl := ((2 : k)⁻¹ • extPowerToTensorPower k 2 2).comp e.symm.toIntertwiningMap
    proj := e.toIntertwiningMap.comp (toExterior k)
    split := fun x => (congrArg e (exterior_split k (e.symm x))).trans (e.apply_symm_apply x) }

/-- On tensor coordinates the marked ordinary label projector averages permutations
of the factors. A determinant twist leaves this operator unchanged (X 3962–3975). -/
theorem label_projector (n : ℕ) (t : ℤ) (x) :
    (labelSplitting k n t).projector x = (n.factorial : k)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), PiTensorProduct.reindex k (fun _ : Fin n => Fin 2 → k) σ x := by
  let e := symPowerRepEquivPolynomialRep k 2 n
  simp only [labelSplitting, Splitting.projector_apply, Splitting.twist,
    IntertwiningMap.coe_charTwistLinearEquiv]
  change (n.factorial : k)⁻¹ • symPowerToTensorPower k 2 n (e.symm (e (toSym k n x))) = _
  rw [e.symm_apply_apply]
  apply congrArg ((n.factorial : k)⁻¹ • ·)
  change (symPowerToTensorPower k 2 n).toLinearMap (SymmetricPower.mk k (Fin n) (Fin 2 → k) x) = _
  rw [symPowerToTensorPower_toLinearMap, SymmetricPower.toTensorPower_mk]

/-- On two blue factors the red projector is the signed permutation average
(X 1804–1806). This equality fixes its normalization as well as its image. -/
theorem determinant_projector (x) :
    (determinantSplitting k).projector x = (2 : k)⁻¹ •
      (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
        (PiTensorProduct.reindex k (fun _ : Fin 2 => Fin 2 → k) σ).toLinearMap) x := by
  let e := topExtPowerEquivDet k 2
  change (2 : k)⁻¹ • extPowerToTensorPower k 2 2 (e.symm (e (toExterior k x))) = _
  rw [e.symm_apply_apply]
  apply congrArg ((2 : k)⁻¹ • ·)
  change (extPowerToTensorPower k 2 2).toLinearMap
    (exteriorPower.fromTensorPower k (Fin 2 → k) 2 x) = _
  rw [extPowerToTensorPower_toLinearMap]
  exact LinearMap.congr_fun (exteriorPower.toTensorPower_comp_fromTensorPower
      (R := k) (M := Fin 2 → k) 2) x

private theorem polynomial_simple (n : ℕ) : (polynomialRep (Fin 2) k n).IsIrreducible :=
  isIrreducible_polynomialRep_comp (MonoidHom.id _) (x := fun i => (i.val : k))
    (fun _ h => Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
    (Nat.cast_injective.comp Fin.val_injective)
    (fun i => ⟨transvectionUnit (i := 0) (j := 1) (by decide) (i : k), by simp⟩)
    (fun i => ⟨transvectionUnit (i := 1) (j := 0) (by decide) (i : k), by simp⟩)

/-- The image representation is irreducible over the given characteristic-zero
field, including when the field is not algebraically closed. -/
theorem label_simple (n : ℕ) (t : ℤ) : (label k n t).IsIrreducible :=
  (isIrreducible_charTwist_iff _ _).2 (polynomial_simple k n)

private theorem ordinary_scalars (n : ℕ) : Function.Surjective
    (algebraMap k ((polynomialRep (Fin 2) k n).IntertwiningMap (polynomialRep (Fin 2) k n))) :=
  algebraMap_intertwiningMap_polynomialRep_comp_surjective (MonoidHom.id _)
    (x := fun i => (i.val : k))
    (fun _ h => Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')
    (Nat.cast_injective.comp Fin.val_injective)
    (fun i => ⟨transvectionUnit (i := 0) (j := 1) (by decide) (i : k), by simp⟩)
    (fun i => ⟨transvectionUnit (i := 1) (j := 0) (by decide) (i : k), by simp⟩)

/-- A degree-zero ordinary endomorphism of the split label is a unique
scalar times its identity, with the identity corresponding to one. -/
theorem label_scalar (n : ℕ) (t : ℤ) (f : (label k n t).IntertwiningMap (label k n t)) :
    ∃! c : k, ∀ x, f x = c • x := by
  let u := (IntertwiningMap.charTwistLinearEquiv
    ((GeneralLinearGroup.det : GL (Fin 2) k →* kˣ) ^ t)).symm f
  obtain ⟨c, hc⟩ := ordinary_scalars k n u
  have eqn (x) : f x = c • x := by
    simpa [u] using
      (congrArg (fun g : (polynomialRep (Fin 2) k n).IntertwiningMap _ => g x) hc).symm
  let x : homogeneousSubmodule (Fin 2) k n := ⟨X 0 ^ n, isHomogeneous_X_pow _ _⟩
  have hx : x ≠ 0 := fun h => pow_ne_zero n (X_ne_zero (0 : Fin 2)) (congrArg Subtype.val h)
  exact ⟨c, eqn, fun d hd => smul_left_injective k hx ((hd x).symm.trans (eqn x))⟩

/-- At fixed winding, distinct labels have different dimensions. A nonzero
ordinary intertwiner would identify the two irreducibles (X 3949–3953). -/
theorem label_orthogonal {n m : ℕ} {s t : ℤ}
    (winding : (n : ℤ) + 2 * s = (m : ℤ) + 2 * t) (different : (n, s) ≠ (m, t))
    (f : (label k n s).IntertwiningMap (label k m t)) : f = 0 := by
  let := label_simple k n s
  let := label_simple k m t
  refine (IsIrreducible.bijective_or_eq_zero f).resolve_left (fun h => different ?_)
  have dims := (f.ofBijective h).toLinearEquiv.finrank_eq
  simp only [finrank_homogeneousSubmodule_fin_two] at dims
  exact Prod.ext (by omega) (by omega)

end ExoticS4.Annular.Ordinary
