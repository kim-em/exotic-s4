module

public import ExoticS4.Lib.Annular.IdentitySector
public import ExoticS4.Lib.Annular.MatchingFoamCut
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The zero-foot annular cut

At zero feet there is no circle on which to put a dot. We compute the support of
the matching Hochschild complex used for the tensor unit in X 3982–3996, 4342–4343
and 4923–4926.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Gl2.Annular

open Hochschild

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching 0)

private instance : IsEmpty (Matching.Evens 0) := ⟨fun i => Fin.elim0 i.val⟩

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem zeroFeet_degree (a b : Arc P k (Matching.Evens 0))
    (S : Finset (Quotient (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    Arc₀.degree a b S = 0 := by
  simp [Arc₀.degree, Arc₀.circles, Subsingleton.elim S ∅]

private theorem zeroFeet_arrow {a b : (matchingDisk hT r).Obj}
    (f : Arrow (matchingDisk hT r) a b) (hp : 0 < f.weight) : f.val = 0 :=
  let h : Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) f.weight = ⊥ :=
    Submodule.span_eq_bot.2 fun _ ⟨⟨S, he⟩, _⟩ =>
      (hp.ne' (Nat.cast_eq_zero.mp (he.symm.trans (zeroFeet_degree _ _ S)))).elim
  (Submodule.mem_bot k).1 (h ▸ f.homogeneous)

private theorem zeroFeet_zero_smul {a b : (matchingDisk hT r).Obj}
    (f : Arrow (matchingDisk hT r) a b) (hf : 0 < f.weight) : f.smul 0 = f :=
  Arrow.ext rfl ((zero_smul k f.val).trans (zeroFeet_arrow hT r f hf).symm)

private theorem zeroFeet_cons {a b c : (matchingDisk hT r).Obj}
    (g : Arrow (matchingDisk hT r) c a) (f : Arrow (matchingDisk hT r) a b)
    (hf : 0 < f.weight) (s : Path (matchingDisk hT r) b c) :
    tensor _ (cyclic _ g (.cons f hf s)) = 0 := by
  simpa only [zeroFeet_zero_smul hT r f hf, zero_smul, barSlot, Path.append] using
    (tensor_bar_smul (matchingDisk hT r) 0 g (.nil a) f hf s)

private theorem zeroFeet_nil {a : (matchingDisk hT r).Obj}
    (g : Arrow (matchingDisk hT r) a a) (hg : 0 < g.weight) :
    tensor _ (cyclic _ g (.nil a)) = 0 := by
  simpa only [zeroFeet_zero_smul hT r g hg, zero_smul] using
    (tensor_coeff_smul (matchingDisk hT r) 0 g (.nil a))

private theorem zeroFeet_word (w : Word (matchingDisk hT r)) (hw : w.degree ≠ (0, 0)) :
    tensor _ w = 0 :=
  match w with
  | ⟨_, _, g, .cons f hf s⟩ => zeroFeet_cons hT r g f hf s
  | ⟨a, _, g, .nil _⟩ => zeroFeet_nil hT r g (Nat.pos_of_ne_zero fun hg => hw (by
      simp [Word.degree, OpenWord.hdeg, Path.length, OpenWord.weight, Path.weight, hg]))

/-- At zero feet every off-origin chain group of the matching model vanishes
(X 3982–3996, 4342–4343). -/
theorem zeroFeet_chains {h q : ℤ} (hne : (h, q) ≠ (0, 0)) :
    Hochschild.degree (matchingDisk hT r) h q = ⊥ :=
  eq_bot_iff.mpr (degree_le fun w hw => (Submodule.mem_bot k).2
    (zeroFeet_word hT r w (hw ▸ hne)))

/-- This support holds on the relative quotient by degenerate words (X 3982–3984). -/
theorem zeroFeet_normalized {h q : ℤ} (hne : (h, q) ≠ (0, 0)) :
    (normalizedComplex hT r).deg h q = ⊥ :=
  (congrArg (Submodule.map _) (zeroFeet_chains hT r hne)).trans (Submodule.map_bot _)

/-- There is a unique possible pairing of zero feet (X 4342). -/
theorem zeroFeet_subsingleton : Subsingleton (Matching 0) where
  allEq
    | ⟨σ, _, _, _⟩, ⟨τ, _, _, _⟩ => by simp [show σ = τ from Equiv.ext (fun i => Fin.elim0 i)]

/-- Scalar multiples of the empty identity give the entire surviving chain group
(X 4342–4343, 4923–4924). -/
def zeroFeetUnitEquiv : k ≃ₗ[k] (complex hT r).deg 0 0 :=
  letI := zeroFeet_subsingleton
  (Finsupp.uniqueLinearEquiv k k r).symm.trans (identitySectorEquiv hT r)

/-- The generator of the scalar line maps to the named identity word (X 4924). -/
theorem zeroFeetUnitEquiv_one :
    (zeroFeetUnitEquiv hT r 1).val = tensor _ (identityWord (matchingDisk hT r) r) := by
  simpa [zeroFeetUnitEquiv, Finsupp.uniqueLinearEquiv] using
    identitySectorEquiv_single hT r r (1 : k)

/-- In the zero-foot test, the normalized foam cut sends the empty identity to the
scalar generator already computed in the arc cut (X 4342–4343, 4923–4924). -/
theorem foamCut_zeroFeetUnit :
    (normalizedFoamCutMap hT r).f
      ((Unreduced.relativeInsert (foamMatchingDisk (k := k) P r)).f
        (tensor _ (identityWord (foamMatchingDisk (k := k) P r) r))) =
      (normalizedInsert hT r).f (zeroFeetUnitEquiv hT r 1).val :=
  (normalizedFoamCutMap_identity hT r r).trans
    (congrArg (normalizedInsert hT r).f (zeroFeetUnitEquiv_one hT r).symm)

end ExoticS4.Gl2.Annular

namespace ExoticS4.Spikes.AnnularUnit

open PowerSeries

variable {A : Type*} [Ring A]

private theorem firstCoeff_mul (a b : PowerSeries A) (ha : coeff 0 a = 1) (hb : coeff 0 b = 1) :
    coeff 1 (a * b) = coeff 1 a + coeff 1 b := by
  simp [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} from rfl,
    ha, hb, add_comm]

private theorem secondCoeff_mul (a b : PowerSeries A) (ha : coeff 0 a = 1) (hb : coeff 0 b = 1) :
    coeff 2 (a * b) = coeff 2 b + coeff 1 a * coeff 1 b + coeff 2 a := by
  simp [coeff_mul, show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) =
    {(0, 2), (1, 1), (2, 0)} from rfl, ha, hb, add_assoc]

variable {k : Type*} [CommRing k]

/-- A regular two-cochain on based matrix arcs, using their first two coefficients.
It tests the lowest possible three-cochain weight in X 4898–4913, 4923–4926. -/
def jetPair (a b : PowerSeries (Matrix (Fin 2) (Fin 2) k)) : k :=
  ((coeff 2 a) * (coeff 1 b)).trace

/-- The normalized group coboundary kills the inflated trace volume form on the
first jet (X 4898–4913, 4923–4926). -/
theorem jetPair_coboundary (a b c : PowerSeries (Matrix (Fin 2) (Fin 2) k))
    (ha : coeff 0 a = 1) (hb : coeff 0 b = 1) (hc : coeff 0 c = 1) :
    jetPair b c - jetPair (a * b) c + jetPair a (b * c) - jetPair a b =
      -((coeff 1 a) * (coeff 1 b) * (coeff 1 c)).trace := by
  simp [jetPair, secondCoeff_mul a b ha hb, firstCoeff_mul b c hb hc,
    add_mul, mul_add, Matrix.trace_add]
  abel

end ExoticS4.Spikes.AnnularUnit

universe v

open CategoryTheory in
/-- At the level of ordinary morphisms, the restricted Yoneda comparison for a
realization sends the unit identity to the realized identity (X 4316–4332, 4923–4924). -/
theorem ExoticS4.Spikes.AnnularUnit.yonedaMap_identity
    {C B : Type*} [Category.{v} C] [Category.{v} B] (L : C ⥤ B) (U : C) :
    yonedaEquiv (yonedaMap L U) = 𝟙 (L.obj U) := L.map_id U
