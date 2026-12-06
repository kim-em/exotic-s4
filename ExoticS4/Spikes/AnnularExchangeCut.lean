import ExoticS4.Lib.Annular.CrossingCone
import ExoticS4.Paper.PlanarHom.MatchingForms
import ExoticS4.Spikes.AnnularSaddles
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Reading the four-foot exchange after bending

Use the circular order `x,y,z,w`, where `w,z` test the first and second
outputs. Read each arc by the determinant with its smaller endpoint first.
These choices specify both signs in the normalized disk of X 1796–1806.
The comparison with the cut of the transverse braid in X 1770–1775 must
use the same choices.
-/

noncomputable section

namespace ExoticS4.Spikes.AnnularExchangeCut

open Gl2 Gl2.Annular AnnularSaddles

variable {k : Type} [Field k]

/-- Alternating form on the two blue coordinates (X 1796–1801). -/
def bracket (x y : Fin 2 → k) : k := x 0 * y 1 - x 1 * y 0

private theorem adjacent_form (v : Fin 4 → Fin 2 → k) :
    adjacent.bracketIntertwiner k (PiTensorProduct.tprod k v) =
      bracket (v 0) (v 1) * bracket (v 2) (v 3) := by
  rw [Matching.bracketIntertwiner_tprod, show Finset.univ.filter (fun i => i < adjacent.σ i) =
    ({0, 2} : Finset (Fin 4)) by decide, Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

private theorem nested_form (v : Fin 4 → Fin 2 → k) :
    nested.bracketIntertwiner k (PiTensorProduct.tprod k v) =
      bracket (v 0) (v 3) * bracket (v 1) (v 2) := by
  rw [Matching.bracketIntertwiner_tprod, show Finset.univ.filter (fun i => i < nested.σ i) =
    ({0, 1} : Finset (Fin 4)) by decide, Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

variable {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R] {P : Pigments R}
  (hT : Transcendental k P.teeVal) (r : Matching 2)

/-- The two named identity classes in the normalized four-foot disk (X 1761–1769). -/
def diskClass (a : Matching 2) := matchingClasses hT r (Finsupp.single a 1)

/-- Pair an arbitrary disk class with four blue vectors in circular order (X 1796–1801). -/
def read (c : (normalizedComplex hT r).Hdeg 0 0) (v : Fin 4 → Fin 2 → k) : k :=
  cutIntertwiner hT r c (PiTensorProduct.tprod k v)

/-- Reading the two named classes on arbitrary input and output vectors. The output
arguments occur in reverse order around the disk (X 1770–1775, 1796–1806). -/
theorem read_smoothings (v : Fin 4 → Fin 2 → k) :
    read hT r (diskClass hT r nested) v = bracket (v 0) (v 3) * bracket (v 1) (v 2) ∧
    read hT r (diskClass hT r adjacent) v = bracket (v 0) (v 1) * bracket (v 2) (v 3) := by
  simpa only [read, diskClass, cutIntertwiner_single] using
    And.intro (nested_form v) (adjacent_form v)

/-- The disk class with the ordinary exchange reading in this bend (X 1770–1775).
Its coefficients use the increasing-foot orientations of the matching basis. -/
def exchangeClass := diskClass hT r nested + diskClass hT r adjacent

/-- The two resolution terms exchange the output slots. -/
theorem read_exchange (v : Fin 4 → Fin 2 → k) :
    read hT r (exchangeClass hT r) v = bracket (v 0) (v 2) * bracket (v 1) (v 3) := by
  simp only [exchangeClass, read, map_add, Representation.IntertwiningMap.coe_add, Pi.add_apply,
    diskClass, cutIntertwiner_single, nested_form, adjacent_form, bracket]
  ring

/-- Agreement on products of four vectors determines the original disk class. -/
theorem read_ext {a b : (normalizedComplex hT r).Hdeg 0 0}
    (h : ∀ v, read hT r a v = read hT r b v) : a = b :=
  cutIntertwiner_injective hT r (Representation.IntertwiningMap.toLinearMap_injective _ _
    (PiTensorProduct.ext (MultilinearMap.ext h)))

/-- The ordinary exchange determines a unique cut class (X 1770–1775, 3934–3938). -/
theorem eq_exchange_iff (a : (normalizedComplex hT r).Hdeg 0 0) :
    a = exchangeClass hT r ↔
      ∀ v, read hT r a v = bracket (v 0) (v 2) * bracket (v 1) (v 3) :=
  ⟨fun e => e ▸ read_exchange hT r, fun h =>
    read_ext hT r fun v => (h v).trans (read_exchange hT r v).symm⟩

private def blue (i : Fin 2) : Fin 2 → k := ![![1, 0], ![0, 1]] i

private def dualBlue (i : Fin 2) : Fin 2 → k := ![![0, 1], ![-1, 0]] i

private theorem dual_pair (i j : Fin 2) :
    bracket (blue i) (dualBlue j) = (if i = j then 1 else 0 : k) := by
  fin_cases i <;> fin_cases j <;> simp [blue, dualBlue, bracket]

/-- Matrix of the four-foot cut in the two-core tensor basis. The last two slots
carry the bracket-dual vectors for the outputs in reverse order (X 1796–1806). -/
def coreMatrix : (normalizedComplex hT r).Hdeg 0 0 →ₗ[k]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k where
  toFun a i j := read hT r a ![blue j.1, blue j.2, dualBlue i.2, dualBlue i.1]
  map_add' a b := Matrix.ext fun _ _ => DFunLike.congr_fun (map_add (cutIntertwiner hT r) a b) _
  map_smul' t a := Matrix.ext fun _ _ => DFunLike.congr_fun (map_smul (cutIntertwiner hT r) t a) _

/-- All sixteen entries agree with the ordinary flip (X 3934–3938). -/
theorem coreMatrix_exchange (i j : Fin 2 × Fin 2) :
    coreMatrix hT r (exchangeClass hT r) i j = if j = i.swap then 1 else 0 := by
  change read hT r _ ![blue j.1, blue j.2, dualBlue i.2, dualBlue i.1] = _
  by_cases h : j.1 = i.2 <;> simp [read_exchange, dual_pair, Prod.ext_iff, h]

/-- The exchange has trace `+2` over the coefficient field, from the two fixed
basis words (X 1770–1778, 4298–4302). -/
theorem trace_exchange : (coreMatrix hT r (exchangeClass hT r)).trace = 2 := by
  norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, coreMatrix_exchange]
  rw [show (Finset.univ.filter (fun x : Fin 2 × Fin 2 => x = x.swap)).card = 2 by decide]
  simp

private theorem straight_diagonal (i : Fin 2 × Fin 2) :
    coreMatrix hT r (diskClass hT r nested) i i = 1 := by
  change read hT r _ ![blue i.1, blue i.2, dualBlue i.2, dualBlue i.1] = 1
  simpa [dual_pair] using (read_smoothings hT r ![blue i.1, blue i.2, dualBlue i.2, dualBlue i.1]).1

/-- Subtracting the positive adjacent class gives trace six in this bend. The
digon sign is detectable before testing the braid on other powers (X 1770–1775). -/
theorem trace_unsigned_difference :
    (coreMatrix hT r (diskClass hT r nested - diskClass hT r adjacent)).trace = 6 := by
  have straight : (coreMatrix hT r (diskClass hT r nested)).trace = 4 := by
    norm_num [Matrix.trace, Matrix.diag, straight_diagonal]
  have total := trace_exchange hT r
  simp only [exchangeClass, map_add, Matrix.trace_add] at total
  rw [map_sub, Matrix.trace_sub]
  linear_combination 2 * straight - total

open Gl2.Tangle Gl2.Tangle.FoamCat.PositiveCrossing Strict

variable {B : Type} (X : FoamCat P k B) {u v : X.E} (h : u ≠ v)

local notation "D" => FoamCat.Reduced.dgCatOn (cutFamily X h)

/-- Once the oriented smoothing reads as the identity pairing, the positive
crossing reads as ordinary exchange precisely when the other smoothing reads as
the negative adjacent matching. This compares the actual foam cone differential
with the increasing-foot bend convention (X 1770–1775, 1796–1806). -/
theorem crossing_reads_exchange_iff
    (place : (Trace.complex (Bimodule.diagonal D)).H →ₗ[k] (normalizedComplex hT r).Hdeg 0 0)
    (straight : place (Trace.identityClass (C := D) (.inl 1)) = diskClass hT r nested) :
    place (Trace.identityClass (C := D) (.inl 2)) = exchangeClass hT r ↔
      place (Trace.identityClass (C := D) (.inl 0)) = -diskClass hT r adjacent := by
  rw [reduced_identityClass_crossing X h, map_sub, straight, exchangeClass, sub_eq_add_neg,
    add_right_inj, neg_eq_iff_eq_neg]

end ExoticS4.Spikes.AnnularExchangeCut
