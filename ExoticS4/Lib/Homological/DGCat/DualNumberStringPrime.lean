module

public import ExoticS4.Lib.Homological.DGCat.GroundBarBalancing
public import ExoticS4.Lib.Homological.DGCat.DualNumberDiagonal
public import ExoticS4.Lib.Homological.DGCat.BarStringSupport
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The support prime of the dual-number string (F l.3027–3033)

The string has one vertex and no arrows. Its cap characters read the two
exterior polynomial variables at zero and one, respectively. The vertex
character is the residue of the diagonal copy of the dual numbers.
-/

public section

set_option maxSynthPendingDepth 12

namespace ExoticS4.GroundBarBalancing

open TensorProduct
open scoped DualNumber

variable {k : Type} [Field k]

/-- Exterior symbol ring on each cap of the single-vertex example (F l.3027–3033). -/
abbrev CapSymbols (k : Type) [Field k] := Polynomial (DualNumber k)

/-- The tensor product of the independent exterior symbol rings (F l.3027–3033). -/
abbrev ExteriorSymbols (k : Type) [Field k] := CapSymbols k ⊗[k] CapSymbols k

/-- Adjoin the single diagonal vertex symbol ring (F l.3027–3033). -/
abbrev StringSymbols (k : Type) [Field k] := ExteriorSymbols k ⊗[k] DualNumber k

/-- Residue character at the vertex (F l.3027–3033). -/
def vertexChar : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k

/-- Evaluation of a cap symbol at its specified reading (F l.3027–3033). -/
def capChar (t : k) : CapSymbols k →ₐ[k] k where
  toRingHom := Polynomial.eval₂RingHom vertexChar.toRingHom t
  commutes' r := by
    change Polynomial.eval₂ vertexChar.toRingHom t
      (Polynomial.C (algebraMap k (DualNumber k) r)) = r
    rw [Polynomial.eval₂_C]
    exact vertexChar.commutes r

/-- Combine two commutative symbol-ring actions over the ground field. -/
noncomputable def join {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] T) (g : S →ₐ[k] T) :
    R ⊗[k] S →ₐ[k] T :=
  Algebra.TensorProduct.lift f g fun x y => Commute.all (f x) (g y)

/-- Character of the exterior action on the residue caps (F l.3027–3033). -/
noncomputable def exteriorChar : ExteriorSymbols k →ₐ[k] k := join (capChar 0) (capChar 1)

/-- Character on the single derived vertex term (F l.3027–3033). -/
noncomputable def stringChar : StringSymbols k →ₐ[k] k := join exteriorChar vertexChar

/-- The prime defined by evaluation in the residue field. -/
def charPrime {R : Type} [CommRing R] (χ : R →+* k) : PrimeSpectrum R :=
  ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩

private theorem charPrime_support {R V : Type} [CommRing R] [AddCommGroup V] [Module k V]
    (χ : R →+* k) {x : V} (hx : x ≠ 0) :
    letI := Module.compHom V χ
    charPrime χ ∈ Module.support R V := by
  let := Module.compHom V χ
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨x, fun r hr => ?_⟩
  have hz := (Submodule.mem_annihilator_span_singleton x r).mp hr
  change χ r • x = 0 at hz
  exact (smul_eq_zero.mp hz).resolve_right hx

/-- The degree-one bar class at the derived diagonal vertex (F l.3027–3033). -/
abbrev VertexH₁ (k : Type) [Field k] := DualNumber k ⧸ LinearMap.range (groundD₂ (k := k))

/-- The prime of the single vertex term survives on the degree-one bar class.
Under the character action its localization cannot kill `1[ε]1`
(F l.3029–3033). -/
theorem groundStringPrime_support :
    letI := Module.compHom (VertexH₁ k) (stringChar (k := k)).toRingHom
    charPrime (stringChar (k := k)).toRingHom ∈ Module.support (StringSymbols k) (VertexH₁ k) :=
  charPrime_support _ ground_eps_ne_zero

local notation "A" => DualNumber k
local notation "S" => ExteriorSymbols k
local notation "T" => StringSymbols k

/-- Include the left factor of the symbol-ring tensor product. -/
noncomputable def asTensorLeft {R U : Type} [CommRing R] [CommRing U]
    [Algebra k R] [Algebra k U] : R →ₐ[k] R ⊗[k] U :=
  Algebra.TensorProduct.includeLeft

/-- Include the right factor of the symbol-ring tensor product. -/
noncomputable def asTensorRight {R U : Type} [CommRing R] [CommRing U]
    [Algebra k R] [Algebra k U] : U →ₐ[k] R ⊗[k] U :=
  Algebra.TensorProduct.includeRight

/-- Map of the left cap's two incident symbol rings into the string ring
(F l.3031–3033). -/
noncomputable def leftIncident : CapSymbols k ⊗[k] A →ₐ[k] T :=
  join (asTensorLeft.comp (asTensorLeft : CapSymbols k →ₐ[k] S)) asTensorRight

/-- Map of the right cap's two incident symbol rings into the string ring
(F l.3031–3033). -/
noncomputable def rightIncident : A ⊗[k] CapSymbols k →ₐ[k] T :=
  join asTensorRight (asTensorLeft.comp (asTensorRight : CapSymbols k →ₐ[k] S))

/-- The string prime is maximal: the simultaneous evaluation onto the
ground field is surjective (F l.3029–3033). -/
theorem stringPrime_isMaximal :
    (charPrime (stringChar (k := k)).toRingHom).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _
    (fun x => ⟨algebraMap k T x, stringChar.commutes x⟩)

/-- The exterior contraction is exactly the exterior evaluation prime
(F l.3030–3031). -/
theorem stringPrime_comap_exterior :
    (charPrime (stringChar (k := k)).toRingHom).comap
      (asTensorLeft : S →ₐ[k] T).toRingHom = charPrime (exteriorChar (k := k)).toRingHom := by
  apply PrimeSpectrum.ext
  ext s
  change stringChar (s ⊗ₜ[k] (1 : A)) = 0 ↔ exteriorChar s = 0
  simp [stringChar, join]

/-- The string character restricts to the residue character on the left cap
(F l.3031–3033). -/
theorem leftIncident_eval :
    (stringChar (k := k)).comp leftIncident = join (capChar 0) vertexChar := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro l a
  simp [leftIncident, stringChar, exteriorChar, join, asTensorLeft, asTensorRight]

/-- The string character restricts to the residue character on the right cap
(F l.3031–3033). -/
theorem rightIncident_eval :
    (stringChar (k := k)).comp rightIncident = join vertexChar (capChar 1) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro a r
  simp [rightIncident, stringChar, exteriorChar, join, asTensorLeft, asTensorRight, mul_comm]

/-- The contraction to the left cap's incident ring supports its residue cap
(F l.3031–3033). -/
theorem stringPrime_comap_left_support :
    let χ := join (capChar (0 : k)) vertexChar
    letI := Module.compHom k χ.toRingHom
    (charPrime (stringChar (k := k)).toRingHom).comap (leftIncident (k := k)).toRingHom ∈
      Module.support (CapSymbols k ⊗[k] A) k := by
  let χ := join (capChar (0 : k)) vertexChar
  have h : (charPrime (stringChar (k := k)).toRingHom).comap (leftIncident (k := k)).toRingHom =
      charPrime χ.toRingHom := by
    apply PrimeSpectrum.ext
    exact congrArg (fun f : CapSymbols k ⊗[k] A →ₐ[k] k => RingHom.ker f.toRingHom)
      leftIncident_eval
  exact h ▸ charPrime_support χ.toRingHom (one_ne_zero (α := k))

/-- The contraction to the right cap's incident ring supports its residue cap
(F l.3031–3033). -/
theorem stringPrime_comap_right_support :
    let χ := join vertexChar (capChar (1 : k))
    letI := Module.compHom k χ.toRingHom
    (charPrime (stringChar (k := k)).toRingHom).comap (rightIncident (k := k)).toRingHom ∈
      Module.support (A ⊗[k] CapSymbols k) k := by
  let χ := join vertexChar (capChar (1 : k))
  have h : (charPrime (stringChar (k := k)).toRingHom).comap (rightIncident (k := k)).toRingHom =
      charPrime χ.toRingHom := by
    apply PrimeSpectrum.ext
    exact congrArg (fun f : A ⊗[k] CapSymbols k →ₐ[k] k => RingHom.ker f.toRingHom)
      rightIncident_eval
  exact h ▸ charPrime_support χ.toRingHom (one_ne_zero (α := k))

/-- The exterior rings act by their evaluations, and the vertex ring acts by
the left incident copy lifting the diagonal action (F l.3027–3029). -/
noncomputable def stringActionMap : T →ₐ[k] DualNumber A :=
  join ((Algebra.ofId k (DualNumber A)).comp exteriorChar)
    (TrivSqZeroExt.inlAlgHom k A A)

/-- The character obtained by first taking the derived diagonal action and
then evaluating on the residue caps (F l.3027–3033). -/
theorem stringActionMap_residue :
    (diagonalResidue (k := k)).comp stringActionMap = stringChar := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro s a
  simp [stringActionMap, stringChar, join, diagonalResidue, diagonalMultiplication, vertexChar,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- The prime supports the actual derived vertex term (F l.3027–3033).
The homology is a residue module with the exterior and vertex readings
specified by `stringChar`. -/
theorem stringPrime_support :
    letI := Module.compHom (DiagonalTor₁ k) (stringActionMap (k := k)).toRingHom
    charPrime (stringChar (k := k)).toRingHom ∈ Module.support T (DiagonalTor₁ k) := by
  let := Module.compHom (DiagonalTor₁ k) (stringActionMap (k := k)).toRingHom
  let e := (derivedDiagonalH₁ k).toLinearEquiv
  let u : diagonalCaps k := (1 : k)
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨e.symm u, fun r hr => ?_⟩
  have hz := (Submodule.mem_annihilator_span_singleton (e.symm u) r).mp hr
  change stringActionMap r • e.symm u = 0 at hz
  have h := congrArg e hz
  rw [map_smul, map_zero, LinearEquiv.apply_symm_apply] at h
  change diagonalResidue (stringActionMap r) * (1 : k) = 0 at h
  exact (congrArg (fun f : T →ₐ[k] k => f r) stringActionMap_residue).symm.trans
    ((mul_one _).symm.trans h)

/-- The degree-one ground-bar generator corresponds to one in the residue
module of the derived vertex term (F l.3027–3029). -/
noncomputable def groundToDiagonalTor (x : VertexH₁ k) : DiagonalTor₁ k :=
  (derivedDiagonalH₁ k).toLinearEquiv.symm (groundH₁Equiv x : k)

/-- The transported length-one class is the distinguished nonzero class in
the derived diagonal term (F l.3027–3033). -/
theorem groundToDiagonalTor_eps :
    (derivedDiagonalH₁ k).toLinearEquiv
      (groundToDiagonalTor ((LinearMap.range (groundD₂ (k := k))).mkQ ε)) = (1 : k) := by
  exact ((derivedDiagonalH₁ k).toLinearEquiv.apply_symm_apply _).trans (groundH₁Equiv_eps (k := k))

end ExoticS4.GroundBarBalancing
