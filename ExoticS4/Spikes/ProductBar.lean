import ExoticS4.Paper.Characters.AffineRigidity
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The product-bar sphere is not rigid on open subsets of the line

The product-bar sphere `X_prod` of X l.624–632 has `S¹ × Σ₁,₁ × I` in all three handle-bar
positions. Each bar group is free on its two self meridians `a`, `b`, and the external
meridian is the commutator `[a, b]`.

The main result is `not_externalRigid`: at polygon-matched representations of the three
product bars satisfying four open conditions, the conclusion of Proposition 3.2(2)
(X l.1161–1163) is false. The family is explicit. Keep bar `03` fixed and replace the first
generator `A_i` of bars `12` and `45` by the projective class of `A_i (n_i + ν_i B_i)`, where
`n₁, nτ, n₂, nσ` are the polynomials of `ProductBar.n₁` and following in a parameter `m`.
Multiplying `A` by an element of the commutant of `B` does not change `[A, B]`, so polygons
`1` and `3` keep their traces; polygon `0` does not involve the two generators; and
`trace_identity`, `det_identity` say the two new first generators have the same squared
trace, so polygon `2` stays matched while its trace moves (`variation_identity`). The family
is regular off the four roots of the common determinant and passes through the base point at
`m = (2Z₂ - Xy₂)/(2Z₁ - Xy₁)`.

The proof of Theorem 5.A in one colour consumes only `MatchedPinData.AffineRigid`
(`ExoticS4.no_unit_low_coefficient`), which this family does not contradict: it has four
punctures. See blueprint/spikes/X-product-bar.md.

Existence of matched representations satisfying `Nondegenerate` is not proved here; it was
checked by computer algebra at the generic point of the matched variety (same note).
-/

noncomputable section

namespace ExoticS4.Spikes.ProductBar

open Matrix Polynomial
open scoped commutatorElement

local notation "F₂" => FreeGroup (Fin 2)
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "M₂" => Matrix (Fin 2) (Fin 2)

/-! ## The bar groups -/

/-- The first free generator. -/
abbrev ga : F₂ := FreeGroup.of 0

/-- The second free generator. -/
abbrev gb : F₂ := FreeGroup.of 1

/-- The bar groups of the product-bar sphere. -/
def barGroups : BarGroups where
  H _ := F₂
  grp _ := inferInstance
  selfA _ := ga
  selfB _ := gb
  ext _ := ⁅ga, gb⁆
  long _ := ga * gb
  long_comm _ := Commute.refl _
  piece _ _ := F₂
  pieceGrp _ _ := inferInstance
  incl _ _ := MonoidHom.id _
  generated i := by
    exact eq_top_iff.mpr (le_trans
      (le_of_eq (MonoidHom.range_eq_top.mpr Function.surjective_id).symm)
      (le_iSup (fun _ : Fin 3 => (MonoidHom.id F₂).range) 0))
  self_mem _ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  meridian_mem _ _ := ⟨_, rfl⟩
  long_mem _ _ := ⟨_, rfl⟩
  gluingMeridian _ := ga * gb
  gluingMeridian_mem _ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  handle_surjective := Function.surjective_id
  normallyGenerated _ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2)]
    refine le_trans (Subgroup.closure_mono ?_) Subgroup.closure_le_normalClosure
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp

theorem ext_conj_long (i : Fin 3) :
    ⁅barGroups.selfA i, barGroups.long i⁆ =
      barGroups.selfA i * barGroups.ext i * (barGroups.selfA i)⁻¹ := by
  change ⁅ga, ga * gb⁆ = ga * ⁅ga, gb⁆ * ga⁻¹
  simp only [commutatorElement_def]
  group

/-! ## Central twists of homomorphisms of the free group -/

/-- Scalar matrices as units. -/
def scalarUnit (T : Type*) [CommRing T] : Tˣ →* (M₂ T)ˣ :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom

theorem scalarUnit_comm {T : Type*} [CommRing T] (u : Tˣ) (v : (M₂ T)ˣ) :
    scalarUnit T u * v = v * scalarUnit T u := by
  ext1
  exact (Matrix.scalar_commute (u : T) (fun r => Commute.all _ r) (v : M₂ T)).eq

theorem central_twist {T : Type*} [CommRing T] (c : F₂ →* Tˣ) (h h' : F₂ →* (M₂ T)ˣ)
    (hgen : ∀ i, h' (FreeGroup.of i) = scalarUnit T (c (FreeGroup.of i)) * h (FreeGroup.of i))
    (g : F₂) :
    h' g = scalarUnit T (c g) * h g := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => exact hgen i
  | inv_of i ih =>
    calc h' (FreeGroup.of i)⁻¹ = (h' (FreeGroup.of i))⁻¹ := map_inv ..
      _ = (h (FreeGroup.of i))⁻¹ * scalarUnit T (c (FreeGroup.of i))⁻¹ := by
        rw [ih, _root_.mul_inv_rev, map_inv]
      _ = scalarUnit T (c (FreeGroup.of i))⁻¹ * (h (FreeGroup.of i))⁻¹ :=
        (scalarUnit_comm _ _).symm
      _ = _ := by simp only [map_inv]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, hx, hy, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (h x), ← scalarUnit_comm, mul_assoc]

theorem trace_scalarUnit_mul {T : Type*} [CommRing T] (u : Tˣ) (v : (M₂ T)ˣ) :
    ((scalarUnit T u * v : (M₂ T)ˣ) : M₂ T).trace = u * (v : M₂ T).trace := by
  simp [scalarUnit, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply,
    mul_add]

/-- The homomorphism sending the first generator to `u` and the second to `1`. -/
def pw {T : Type*} [CommRing T] (u : Tˣ) : F₂ →* Tˣ := FreeGroup.lift ![u, 1]

theorem pw_of_zero {T : Type*} [CommRing T] (u : Tˣ) : pw u ga = u := by simp [pw, ga]

theorem pw_of_one {T : Type*} [CommRing T] (u : Tˣ) : pw u gb = 1 := by simp [pw, gb]

theorem pw_of {T : Type*} [CommRing T] (u : Tˣ) (i : Fin 2) :
    pw u (FreeGroup.of i) = ![u, 1] i := by simp [pw]

theorem pw_mul {T : Type*} [CommRing T] (u v : Tˣ) (g : F₂) : pw (u * v) g = pw u g * pw v g := by
  have : pw (u * v) = pw u * pw v := by
    ext i
    fin_cases i <;> simp [pw]
  rw [this, MonoidHom.mul_apply]

theorem pw_one {T : Type*} [CommRing T] (g : F₂) : pw (1 : Tˣ) g = 1 := by
  have : pw (1 : Tˣ) = 1 := by
    ext i
    fin_cases i <;> simp [pw]
  rw [this, MonoidHom.one_apply]

theorem pw_map {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (u : Tˣ) (g : F₂) :
    Units.map f.toMonoidHom (pw u g) = pw (Units.map f.toMonoidHom u) g := by
  have : (Units.map f.toMonoidHom).comp (pw u) = pw (Units.map f.toMonoidHom u) := by
    ext i
    fin_cases i <;> simp [pw]
  exact DFunLike.congr_fun this g

/-! ## The twist of a pair of matrices -/

theorem trace_mapMatrix {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (A : M₂ S) :
    (f.mapMatrix A).trace = f A.trace := by
  simp [Matrix.trace_fin_two]

theorem det_twist {S : Type*} [CommRing S] (B : M₂ S) (hB : B.det = 1) (n ν : S) :
    (n • (1 : M₂ S) + ν • B).det = n ^ 2 + n * ν * B.trace + ν ^ 2 := by
  rw [Matrix.det_fin_two] at hB ⊢
  simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul, mul_one, mul_zero, zero_add]
  linear_combination ν ^ 2 * hB

theorem trace_twist {S : Type*} [CommRing S] (A B : M₂ S) (n ν : S) :
    (A * (n • (1 : M₂ S) + ν • B)).trace = n * A.trace + ν * (A * B).trace := by
  simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]

/-- A pair of matrices of determinant one, with a twist `n + ν B` of the first by the
commutant of the second. The determinant `P` of the twist is a unit. -/
structure Twist (S : Type*) [CommRing S] where
  /-- The first matrix. -/
  A : M₂ S
  /-- The second matrix. -/
  B : M₂ S
  hA : A.det = 1
  hB : B.det = 1
  /-- The scalar part of the twist. -/
  n : S
  /-- The coefficient of `B` in the twist. -/
  ν : S
  /-- The determinant of the twist. -/
  P : Sˣ
  hP : (P : S) = n ^ 2 + n * ν * B.trace + ν ^ 2

namespace Twist

variable {S T : Type*} [CommRing S] [CommRing T] (W : Twist S)

/-- The twisted first matrix `A (n + ν B)`. -/
def M : M₂ S := W.A * (W.n • (1 : M₂ S) + W.ν • W.B)

theorem det_M : W.M.det = W.P := by
  rw [M, Matrix.det_mul, W.hA, one_mul, det_twist _ W.hB, W.hP]

theorem trace_M : W.M.trace = W.n * W.A.trace + W.ν * (W.A * W.B).trace := trace_twist ..

/-- The twisted first matrix as a unit. -/
def unitM : (M₂ S)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det W.M).mpr (W.det_M ▸ W.P.isUnit)).unit

@[simp] theorem coe_unitM : (W.unitM : M₂ S) = W.M := IsUnit.unit_spec _

/-- The first matrix as a unit. -/
def unitA : (M₂ S)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det W.A).mpr (W.hA ▸ isUnit_one)).unit

@[simp] theorem coe_unitA : (W.unitA : M₂ S) = W.A := IsUnit.unit_spec _

/-- The second matrix as a unit. -/
def unitB : (M₂ S)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det W.B).mpr (W.hB ▸ isUnit_one)).unit

@[simp] theorem coe_unitB : (W.unitB : M₂ S) = W.B := IsUnit.unit_spec _

/-- The twisted pair as a homomorphism to invertible matrices. -/
def Φ : F₂ →* (M₂ S)ˣ := FreeGroup.lift ![W.unitM, W.unitB]

/-- The untwisted pair. -/
def Φ₀ : F₂ →* (M₂ S)ˣ := FreeGroup.lift ![W.unitA, W.unitB]

/-- The squared trace of a word in the projective class of the twisted pair. -/
def R (g : F₂) : S := ((pw W.P⁻¹ g : Sˣ) : S) * ((W.Φ g : (M₂ S)ˣ) : M₂ S).trace ^ 2

/-- Base change of a twist. -/
def map (f : S →+* T) : Twist T where
  A := f.mapMatrix W.A
  B := f.mapMatrix W.B
  hA := by rw [← RingHom.map_det, W.hA, map_one]
  hB := by rw [← RingHom.map_det, W.hB, map_one]
  n := f W.n
  ν := f W.ν
  P := Units.map f.toMonoidHom W.P
  hP := by
    change f (W.P : S) = _
    rw [W.hP, trace_mapMatrix]
    simp

theorem map_M (f : S →+* T) : (W.map f).M = f.mapMatrix W.M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, map, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem map_Φ (f : S →+* T) (g : F₂) :
    (W.map f).Φ g = Units.map f.mapMatrix.toMonoidHom (W.Φ g) := by
  have : (W.map f).Φ = (Units.map f.mapMatrix.toMonoidHom).comp W.Φ := by
    ext i : 2
    fin_cases i
    · ext1
      simp [Φ, map_M]
    · ext1
      simp [Φ, map]
  exact DFunLike.congr_fun this g

theorem map_Φ₀ (f : S →+* T) (g : F₂) :
    (W.map f).Φ₀ g = Units.map f.mapMatrix.toMonoidHom (W.Φ₀ g) := by
  have : (W.map f).Φ₀ = (Units.map f.mapMatrix.toMonoidHom).comp W.Φ₀ := by
    ext i : 2
    fin_cases i <;> (ext1; simp [Φ₀, map])
  exact DFunLike.congr_fun this g

theorem map_R (f : S →+* T) (g : F₂) : (W.map f).R g = f (W.R g) := by
  rw [R, R, map_Φ, map_mul, map_pow]
  congr 1
  · change _ = (Units.map f.toMonoidHom (pw W.P⁻¹ g) : T)
    rw [pw_map]
    simp [map]
  · change (f.mapMatrix ((W.Φ g : (M₂ S)ˣ) : M₂ S)).trace ^ 2 = _
    rw [trace_mapMatrix]

/-- When the coefficient `ν` vanishes the twist is the scalar `n`, and the squared traces are
those of the untwisted pair. -/
theorem R_of_ν_eq_zero (hν : W.ν = 0) (g : F₂) :
    W.R g = ((W.Φ₀ g : (M₂ S)ˣ) : M₂ S).trace ^ 2 := by
  have hn : (W.P : S) = W.n ^ 2 := by rw [W.hP, hν]; ring
  have hunit : IsUnit W.n := by
    have : IsUnit (W.n ^ 2) := hn ▸ W.P.isUnit
    exact (isUnit_pow_iff two_ne_zero).mp this
  have hP : W.P = hunit.unit ^ 2 := Units.ext (by simp [hn])
  have key := central_twist (pw hunit.unit) W.Φ₀ W.Φ (by
    intro i
    fin_cases i
    · ext1
      simp [Φ, Φ₀, pw, scalarUnit, M, hν]
      exact Matrix.smul_eq_diagonal_mul _ _
    · ext1
      simp [Φ, Φ₀, pw, scalarUnit]) g
  have e : pw (hunit.unit ^ 2)⁻¹ g * (pw hunit.unit g * pw hunit.unit g) = 1 := by
    rw [← pw_mul, ← pw_mul, sq, inv_mul_cancel, pw_one]
  have e' := congrArg Units.val e
  push_cast at e'
  rw [R, key, trace_scalarUnit_mul, hP]
  linear_combination ((W.Φ₀ g : (M₂ S)ˣ) : M₂ S).trace ^ 2 * e'

/-! ### The twisted pair over a field containing a square root of `P` -/

section Field

variable {F : Type*} [Field F] (V : Twist F) (s : Fˣ) (hs : s ^ 2 = V.P)

/-- The first matrix in `SL₂`. -/
def slA : SL₂ F := ⟨V.A, V.hA⟩

/-- The second matrix in `SL₂`. -/
def slB : SL₂ F := ⟨V.B, V.hB⟩

include hs in
theorem det_comm : (((s⁻¹ : Fˣ) : F) • (V.n • (1 : M₂ F) + V.ν • V.B)).det = 1 := by
  rw [Matrix.det_smul, det_twist _ V.hB, ← V.hP, ← hs]
  simp

/-- The normalized twist `s⁻¹ (n + ν B)`, an element of `SL₂` commuting with `B`. -/
def comm : SL₂ F := ⟨((s⁻¹ : Fˣ) : F) • (V.n • (1 : M₂ F) + V.ν • V.B), V.det_comm s hs⟩

theorem comm_mul_slB : V.comm s hs * V.slB = V.slB * V.comm s hs := by
  apply Subtype.ext
  change (((s⁻¹ : Fˣ) : F) • (V.n • (1 : M₂ F) + V.ν • V.B)) * V.B =
    V.B * (((s⁻¹ : Fˣ) : F) • (V.n • (1 : M₂ F) + V.ν • V.B))
  simp [Matrix.add_mul, Matrix.mul_add]

/-- The twisted pair as a representation of the free group in `SL₂`. -/
def rep : F₂ →* SL₂ F := FreeGroup.lift ![V.slA * V.comm s hs, V.slB]

theorem rep_gb : V.rep s hs gb = V.slB := by simp [rep, gb]

theorem rep_commutator : V.rep s hs ⁅ga, gb⁆ = ⁅V.slA, V.slB⁆ := by
  have h : V.comm s hs * V.slB * (V.comm s hs)⁻¹ = V.slB := by
    rw [comm_mul_slB, mul_inv_cancel_right]
  have e : V.slA * V.comm s hs * V.slB * ((V.comm s hs)⁻¹ * V.slA⁻¹) * V.slB⁻¹ =
      V.slA * (V.comm s hs * V.slB * (V.comm s hs)⁻¹) * V.slA⁻¹ * V.slB⁻¹ := by group
  rw [map_commutatorElement, commutatorElement_def, commutatorElement_def]
  simp only [rep, ga, gb, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    _root_.mul_inv_rev]
  rw [e, h]

theorem rep_trace_sq (g : F₂) : (V.rep s hs g).val.trace ^ 2 = V.R g := by
  have h0 : Matrix.SpecialLinearGroup.toGL.comp (V.rep s hs) (FreeGroup.of 0) =
      scalarUnit F (pw s⁻¹ (FreeGroup.of 0)) * V.Φ (FreeGroup.of 0) := by
    have hr : V.rep s hs (FreeGroup.of 0) = V.slA * V.comm s hs := by simp [rep]
    rw [MonoidHom.comp_apply, hr]
    ext1
    change V.A * (((s⁻¹ : Fˣ) : F) • (V.n • (1 : M₂ F) + V.ν • V.B)) = _
    simp [Φ, pw, scalarUnit, M, ← Matrix.smul_eq_diagonal_mul]
    rw [← smul_add, Matrix.mul_smul]
  have h1 : Matrix.SpecialLinearGroup.toGL.comp (V.rep s hs) (FreeGroup.of 1) =
      scalarUnit F (pw s⁻¹ (FreeGroup.of 1)) * V.Φ (FreeGroup.of 1) := by
    have hr : V.rep s hs (FreeGroup.of 1) = V.slB := by simp [rep]
    rw [MonoidHom.comp_apply, hr]
    ext1
    change V.B = _
    simp [Φ, pw, scalarUnit]
  have key := central_twist (pw s⁻¹) V.Φ (Matrix.SpecialLinearGroup.toGL.comp (V.rep s hs))
    (Fin.forall_fin_two.mpr ⟨h0, h1⟩) g
  have hv : (V.rep s hs g).val =
      ((Matrix.SpecialLinearGroup.toGL.comp (V.rep s hs) g : (M₂ F)ˣ) : M₂ F) := rfl
  have e : pw s⁻¹ g * pw s⁻¹ g = pw V.P⁻¹ g := by
    rw [← pw_mul, ← hs, sq, _root_.mul_inv_rev]
  have e' := congrArg Units.val e
  push_cast at e'
  rw [hv, key, trace_scalarUnit_mul, R, ← e']
  ring

end Field

/-! ### Twists of a representation of the free group -/

/-- The twist of the pair of images of the free generators. -/
def ofRep {k : Type*} [CommRing k] (ρ : F₂ →* SL₂ k) (j : k →+* S) (n ν : S) (P : Sˣ)
    (hP : (P : S) = n ^ 2 + n * ν * j (ρ gb).val.trace + ν ^ 2) : Twist S where
  A := j.mapMatrix (ρ ga).val
  B := j.mapMatrix (ρ gb).val
  hA := by rw [← RingHom.map_det, (ρ ga).prop, map_one]
  hB := by rw [← RingHom.map_det, (ρ gb).prop, map_one]
  n := n
  ν := ν
  P := P
  hP := by rw [hP, trace_mapMatrix]

section OfRep

variable {k : Type*} [CommRing k] (ρ : F₂ →* SL₂ k) (j : k →+* S) (n ν : S) (P : Sˣ)
    (hP : (P : S) = n ^ 2 + n * ν * j (ρ gb).val.trace + ν ^ 2)

theorem ofRep_Φ₀ (g : F₂) :
    (ofRep ρ j n ν P hP).Φ₀ g =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map j (ρ g)) := by
  have : (ofRep ρ j n ν P hP).Φ₀ =
      Matrix.SpecialLinearGroup.toGL.comp ((Matrix.SpecialLinearGroup.map j).comp ρ) := by
    ext i : 2
    fin_cases i <;> (ext1; simp [Φ₀, ofRep, Matrix.SpecialLinearGroup.toGL, ga, gb])
  exact DFunLike.congr_fun this g

theorem ofRep_Φ₀_trace (g : F₂) :
    (((ofRep ρ j n ν P hP).Φ₀ g : (M₂ S)ˣ) : M₂ S).trace = j (ρ g).val.trace := by
  rw [ofRep_Φ₀]
  exact trace_mapMatrix j _

theorem ofRep_trace_M :
    (ofRep ρ j n ν P hP).M.trace = n * j (ρ ga).val.trace + ν * j (ρ (ga * gb)).val.trace := by
  have e : (ofRep ρ j n ν P hP).A * (ofRep ρ j n ν P hP).B = j.mapMatrix (ρ (ga * gb)).val := by
    rw [map_mul ρ, Matrix.SpecialLinearGroup.coe_mul, map_mul]
    rfl
  rw [trace_M, e, trace_mapMatrix]
  simp only [ofRep, trace_mapMatrix]

theorem ofRep_R_ga :
    (ofRep ρ j n ν P hP).R ga =
      ((P⁻¹ : Sˣ) : S) * (n * j (ρ ga).val.trace + ν * j (ρ (ga * gb)).val.trace) ^ 2 := by
  rw [R, pw_of_zero, ← ofRep_trace_M ρ j n ν P hP]
  simp only [Φ, ga, FreeGroup.lift_apply_of, Matrix.cons_val_zero, coe_unitM]
  rfl

end OfRep

section OfRepField

variable {k : Type*} [CommRing k] {F : Type*} [Field F] (ρ : F₂ →* SL₂ k) (j : k →+* F)
    (n ν : F) (P : Fˣ) (hP : (P : F) = n ^ 2 + n * ν * j (ρ gb).val.trace + ν ^ 2)
    (s : Fˣ) (hs : s ^ 2 = P)

theorem ofRep_slA : (ofRep ρ j n ν P hP).slA = Matrix.SpecialLinearGroup.map j (ρ ga) := rfl

theorem ofRep_slB : (ofRep ρ j n ν P hP).slB = Matrix.SpecialLinearGroup.map j (ρ gb) := rfl

theorem ofRep_rep_gb :
    (ofRep ρ j n ν P hP).rep s hs gb = Matrix.SpecialLinearGroup.map j (ρ gb) :=
  rep_gb ..

theorem ofRep_rep_commutator :
    (ofRep ρ j n ν P hP).rep s hs ⁅ga, gb⁆ = Matrix.SpecialLinearGroup.map j (ρ ⁅ga, gb⁆) := by
  exact (rep_commutator _ s hs).trans (by
    rw [ofRep_slA, ofRep_slB, map_commutatorElement, map_commutatorElement])

end OfRepField

end Twist

theorem trace_map_sl {k T : Type*} [CommRing k] [CommRing T] (f : k →+* T) (x : SL₂ k) :
    (Matrix.SpecialLinearGroup.map f x).val.trace = f x.val.trace :=
  trace_mapMatrix f _

/-! ## Rational functions regular away from the roots of a polynomial -/

section Away

variable {L : Type} [Field L] (D : L[X])

/-- The localization away from `D` inside the field of rational functions. -/
def toRatFunc (hD : D ≠ 0) : Localization.Away D →+* RatFunc L :=
  IsLocalization.Away.lift D (g := algebraMap L[X] (RatFunc L))
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hD))

/-- Evaluation at a point which is not a root of `D`. -/
def evalAway (a : L) (ha : D.eval a ≠ 0) : Localization.Away D →+* L :=
  IsLocalization.Away.lift D (g := Polynomial.evalRingHom a) (IsUnit.mk0 _ ha)

@[simp]
theorem toRatFunc_algebraMap (hD : D ≠ 0) (p : L[X]) :
    toRatFunc D hD (algebraMap L[X] (Localization.Away D) p) = algebraMap L[X] (RatFunc L) p :=
  IsLocalization.Away.lift_eq ..

@[simp]
theorem evalAway_algebraMap (a : L) (ha : D.eval a ≠ 0) (p : L[X]) :
    evalAway D a ha (algebraMap L[X] (Localization.Away D) p) = p.eval a :=
  IsLocalization.Away.lift_eq ..

theorem toRatFunc_regular (hD : D ≠ 0) (f : Localization.Away D) (a : L) (ha : D.eval a ≠ 0) :
    (toRatFunc D hD f).denom.eval a ≠ 0 := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers D) f
  have h' := congrArg (toRatFunc D hD) h
  simp only [map_mul, toRatFunc_algebraMap] at h'
  have hq : algebraMap L[X] (RatFunc L) (D ^ n) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (pow_ne_zero n hD)
  rw [← eq_div_iff hq] at h'
  intro hz
  have hdvd := RatFunc.denom_div_dvd p (D ^ n)
  rw [← h'] at hdvd
  have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz
  rw [Polynomial.eval_pow] at this
  exact pow_ne_zero n ha this

theorem eval_toRatFunc (hD : D ≠ 0) (f : Localization.Away D) (a : L) (ha : D.eval a ≠ 0) :
    (toRatFunc D hD f).eval (RingHom.id L) a = evalAway D a ha f := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers D) f
  have h1 := congrArg (toRatFunc D hD) h
  have h2 := congrArg (evalAway D a ha) h
  simp only [map_mul, toRatFunc_algebraMap, evalAway_algebraMap] at h1 h2
  have hden := toRatFunc_regular D hD f a ha
  have hd0 : algebraMap L[X] (RatFunc L) (toRatFunc D hD f).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  have e := (div_eq_iff hd0).mp (RatFunc.num_div_denom (toRatFunc D hD f))
  have hpoly : (toRatFunc D hD f).num * D ^ n = p * (toRatFunc D hD f).denom := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    rw [map_mul, map_mul, e, ← h1]
    ring
  have hne : (D ^ n).eval a ≠ 0 := by rw [Polynomial.eval_pow]; exact pow_ne_zero n ha
  have hev := congrArg (Polynomial.eval a) hpoly
  simp only [Polynomial.eval_mul] at hev
  rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_iff hden]
  apply mul_right_cancel₀ hne
  rw [hev, ← h2]
  ring

end Away

/-! ## The matching polynomials -/

section Polys

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The coefficient of the twist on bar `45`. -/
def nσ (m X y₁ y₂ Z₁ Z₂ : R) : R := X * (m * (2 * Z₁ - X * y₁) - (2 * Z₂ - X * y₂))

/-- The coefficient of the twist on bar `12`. -/
def nτ (m X y₁ y₂ Z₁ Z₂ : R) : R := m * nσ m X y₁ y₂ Z₁ Z₂

/-- The scalar part of the twist on bar `12`. It does not involve `y₁`; the argument is kept
so that the four polynomials have the same signature. -/
def n₁ (m X _y₁ y₂ Z₁ Z₂ : R) : R :=
  X ^ 2 * (m ^ 2 - 1) - (m * Z₁ - Z₂) ^ 2 - X * y₂ * (m * Z₁ - Z₂)

/-- The scalar part of the twist on bar `45`. -/
def n₂ (m X y₁ y₂ Z₁ Z₂ : R) : R :=
  n₁ m X y₁ y₂ Z₁ Z₂ + (m * Z₁ - Z₂) * (m * (2 * Z₁ - X * y₁) - (2 * Z₂ - X * y₂))

variable (m X y₁ y₂ Z₁ Z₂ : R)

/-- The two twisted generators have the same trace. -/
theorem trace_identity :
    n₁ m X y₁ y₂ Z₁ Z₂ * X + nτ m X y₁ y₂ Z₁ Z₂ * Z₁ =
      n₂ m X y₁ y₂ Z₁ Z₂ * X + nσ m X y₁ y₂ Z₁ Z₂ * Z₂ := by
  simp only [n₁, n₂, nσ, nτ]
  ring

/-- The two twists have the same determinant. -/
theorem det_identity :
    n₁ m X y₁ y₂ Z₁ Z₂ ^ 2 + n₁ m X y₁ y₂ Z₁ Z₂ * nτ m X y₁ y₂ Z₁ Z₂ * y₁ +
        nτ m X y₁ y₂ Z₁ Z₂ ^ 2 =
      n₂ m X y₁ y₂ Z₁ Z₂ ^ 2 + n₂ m X y₁ y₂ Z₁ Z₂ * nσ m X y₁ y₂ Z₁ Z₂ * y₂ +
        nσ m X y₁ y₂ Z₁ Z₂ ^ 2 := by
  simp only [n₁, n₂, nσ, nτ]
  ring

/-- The squared trace of the twisted generator minus its value at the base point. -/
theorem variation_identity :
    (n₁ m X y₁ y₂ Z₁ Z₂ * X + nτ m X y₁ y₂ Z₁ Z₂ * Z₁) ^ 2 -
        X ^ 2 * (n₁ m X y₁ y₂ Z₁ Z₂ ^ 2 + n₁ m X y₁ y₂ Z₁ Z₂ * nτ m X y₁ y₂ Z₁ Z₂ * y₁ +
          nτ m X y₁ y₂ Z₁ Z₂ ^ 2) =
      nτ m X y₁ y₂ Z₁ Z₂ * (n₁ m X y₁ y₂ Z₁ Z₂ * X * (2 * Z₁ - X * y₁) +
        nτ m X y₁ y₂ Z₁ Z₂ * (Z₁ ^ 2 - X ^ 2)) := by
  simp only [n₁, nτ]
  ring

theorem map_n₁ (f : R →+* R') :
    f (n₁ m X y₁ y₂ Z₁ Z₂) = n₁ (f m) (f X) (f y₁) (f y₂) (f Z₁) (f Z₂) := by
  simp [n₁]

theorem map_nσ (f : R →+* R') :
    f (nσ m X y₁ y₂ Z₁ Z₂) = nσ (f m) (f X) (f y₁) (f y₂) (f Z₁) (f Z₂) := by
  simp only [nσ, map_mul, map_sub, map_ofNat]

theorem map_nτ (f : R →+* R') :
    f (nτ m X y₁ y₂ Z₁ Z₂) = nτ (f m) (f X) (f y₁) (f y₂) (f Z₁) (f Z₂) := by
  simp [nτ, map_nσ]

end Polys

/-! ## Failure of rigidity -/

section Main

variable {k : Type} [Field k] [CharZero k]

/-- The open conditions on three representations under which the twist family is defined at
the base point and is not constant. -/
def Nondegenerate (ρ : Fin 3 → (F₂ →* SL₂ k)) : Prop :=
  let X := (ρ 1 ga).val.trace
  let y₁ := (ρ 1 gb).val.trace
  let y₂ := (ρ 2 gb).val.trace
  let Z₁ := (ρ 1 (ga * gb)).val.trace
  let Z₂ := (ρ 2 (ga * gb)).val.trace
  X ≠ 0 ∧ 2 * Z₁ - X * y₁ ≠ 0 ∧ n₁ 0 X y₁ y₂ Z₁ Z₂ ≠ 0 ∧
    n₁ ((2 * Z₂ - X * y₂) / (2 * Z₁ - X * y₁)) X y₁ y₂ Z₁ Z₂ ≠ 0

set_option maxHeartbeats 1600000 in
-- The construction of the family and the five hypotheses of rigidity are checked in one proof.
/-- **Proposition 3.2(2) fails on the product bars.** Through polygon-matched representations
of the three product bars satisfying `Nondegenerate` there is a nonconstant family of
external squared traces, regular off the roots of one quartic, which comes from matched
representations: twist the first generator of bars `12` and `45` by the commutant of the
second. Only the trace of polygon `2` moves. -/
theorem not_externalRigid (ρ : Fin 3 → (F₂ →* SL₂ k)) (t : Fin 4 → k)
    (hm : PolygonMatched barGroups (fun i g => (ρ i g).val.trace) t)
    (hnd : Nondegenerate ρ) : ¬ ExternalRigid barGroups ρ := by
  classical
  intro hrig
  obtain ⟨hX, hw, hN0, hNm⟩ := hnd
  have hp0 : (ρ 0 ga).val.trace = t 0 ∧ (ρ 2 gb).val.trace = t 0 ∧
      (ρ 0 ⁅ga, gb⁆).val.trace = t 0 := hm.p0
  have hp1 : (ρ 0 gb).val.trace = t 1 ∧ (ρ 1 ⁅ga, gb⁆).val.trace = t 1 := hm.p1
  have hp2 : (ρ 1 ga).val.trace = t 2 ∧ (ρ 2 ga).val.trace = t 2 := hm.p2
  have hp3 : (ρ 1 gb).val.trace = t 3 ∧ (ρ 2 ⁅ga, gb⁆).val.trace = t 3 := hm.p3
  generalize hXd : (ρ 1 ga).val.trace = X at hX hw hN0 hNm hp2
  generalize hy₁ : (ρ 1 gb).val.trace = y₁ at hw hN0 hNm hp3
  generalize hy₂ : (ρ 2 gb).val.trace = y₂ at hw hN0 hNm hp0
  generalize hZ₁ : (ρ 1 (ga * gb)).val.trace = Z₁ at hw hN0 hNm
  generalize hZ₂ : (ρ 2 (ga * gb)).val.trace = Z₂ at hw hN0 hNm
  have hX2 : (ρ 2 ga).val.trace = X := hp2.2.trans hp2.1.symm
  let L := AlgebraicClosure k
  let c : k →+* L[X] := Polynomial.C.comp (algebraMap k L)
  let N₁ : L[X] := n₁ Polynomial.X (c X) (c y₁) (c y₂) (c Z₁) (c Z₂)
  let N₂ : L[X] := n₂ Polynomial.X (c X) (c y₁) (c y₂) (c Z₁) (c Z₂)
  let Nσ : L[X] := nσ Polynomial.X (c X) (c y₁) (c y₂) (c Z₁) (c Z₂)
  let Nτ : L[X] := nτ Polynomial.X (c X) (c y₁) (c y₂) (c Z₁) (c Z₂)
  let D : L[X] := N₁ ^ 2 + N₁ * Nτ * c y₁ + Nτ ^ 2
  have hD₂ : D = N₂ ^ 2 + N₂ * Nσ * c y₂ + Nσ ^ 2 := det_identity ..
  -- evaluation at points of `k`
  let evk (a : k) : L[X] →+* L := Polynomial.evalRingHom (algebraMap k L a)
  have evc (a x : k) : evk a (c x) = algebraMap k L x := by simp [evk, c]
  have evX (a : k) : evk a Polynomial.X = algebraMap k L a := by simp [evk]
  have ev₁ (a : k) : evk a N₁ = algebraMap k L (n₁ a X y₁ y₂ Z₁ Z₂) := by
    rw [map_n₁, map_n₁, evX]; simp only [evc]
  have evτ (a : k) : evk a Nτ = algebraMap k L (nτ a X y₁ y₂ Z₁ Z₂) := by
    rw [map_nτ, map_nτ, evX]; simp only [evc]
  set m₀ : k := (2 * Z₂ - X * y₂) / (2 * Z₁ - X * y₁) with hm₀
  have hτ₀ : nτ m₀ X y₁ y₂ Z₁ Z₂ = 0 := by
    simp only [nτ, nσ, hm₀]
    field_simp
    ring
  let s₀ : L := algebraMap k L m₀
  have hDs : D.eval s₀ ≠ 0 := by
    change evk m₀ D ≠ 0
    simp only [D, map_add, map_mul, map_pow, ev₁, evτ, hτ₀, map_zero, mul_zero, zero_mul,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact pow_ne_zero 2 ((_root_.map_ne_zero _).mpr hNm)
  have hD : D ≠ 0 := fun h => hDs (by rw [h, Polynomial.eval_zero])
  -- the localization and the two twists
  let S := Localization.Away D
  let aS : L[X] →+* S := algebraMap L[X] S
  let jS : k →+* S := aS.comp c
  let PS : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) D).unit
  have hPS : (PS : S) = aS D := IsUnit.unit_spec _
  let W₁ : Twist S := Twist.ofRep (ρ 1) jS (aS N₁) (aS Nτ) PS (by
    rw [hPS, hy₁]; simp only [D, map_add, map_mul, map_pow]; rfl)
  let W₂ : Twist S := Twist.ofRep (ρ 2) jS (aS N₂) (aS Nσ) PS (by
    rw [hPS, hy₂]
    exact (congrArg aS hD₂).trans (by simp only [map_add, map_mul, map_pow]; rfl))
  have hR₁ : W₁.R ga = ((PS⁻¹ : Sˣ) : S) * aS (N₁ * c X + Nτ * c Z₁) ^ 2 := by
    rw [Twist.ofRep_R_ga, hXd, hZ₁]; simp only [map_add, map_mul]; rfl
  have hR₂ : W₂.R ga = ((PS⁻¹ : Sˣ) : S) * aS (N₂ * c X + Nσ * c Z₂) ^ 2 := by
    rw [Twist.ofRep_R_ga, hX2, hZ₂]; simp only [map_add, map_mul]; rfl
  have hR : W₂.R ga = W₁.R ga := by
    rw [hR₁, hR₂]
    congr 3
    exact (trace_identity ..).symm
  -- the algebraic closure of the rational functions
  let K := RatFunc L
  let Kc := AlgebraicClosure K
  let φ : S →+* K := toRatFunc D hD
  let ι : S →+* Kc := (algebraMap K Kc).comp φ
  let κ : k →+* Kc := ι.comp jS
  have hκ (x : k) : κ x = algebraMap K Kc (RatFunc.C (algebraMap k L x)) := by
    change algebraMap K Kc
      (toRatFunc D hD (algebraMap L[X] S (Polynomial.C (algebraMap k L x)))) = _
    rw [toRatFunc_algebraMap, RatFunc.algebraMap_C]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ι PS) (n := 2) (by norm_num)
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : IsUnit (ι PS) := PS.isUnit.map ι
    rw [← hz] at this
    simp at this
  let s : Kcˣ := Units.mk0 z hz0
  let V₁ : Twist Kc := W₁.map ι
  let V₂ : Twist Kc := W₂.map ι
  have hs₁ : s ^ 2 = V₁.P := Units.ext hz
  have hs₂ : s ^ 2 = V₂.P := Units.ext hz
  have hA₁ : V₁.slA = Matrix.SpecialLinearGroup.map κ (ρ 1 ga) := rfl
  have hB₁ : V₁.slB = Matrix.SpecialLinearGroup.map κ (ρ 1 gb) := rfl
  have hA₂ : V₂.slA = Matrix.SpecialLinearGroup.map κ (ρ 2 ga) := rfl
  have hB₂ : V₂.slB = Matrix.SpecialLinearGroup.map κ (ρ 2 gb) := rfl
  let ρ' : ∀ i, barGroups.H i →* SL₂ Kc := fun i =>
    (![(Matrix.SpecialLinearGroup.map κ).comp (ρ 0), V₁.rep s hs₁, V₂.rep s hs₂] :
      Fin 3 → (F₂ →* SL₂ Kc)) i
  let r' : Fin 3 → F₂ → K :=
    ![fun g => RatFunc.C (algebraMap k L ((ρ 0 g).val.trace ^ 2)),
      fun g => φ (W₁.R g), fun g => φ (W₂.R g)]
  let r : ∀ i, ExternalWord barGroups i → K := fun i w => r' i w.eval
  let t' : Fin 4 → Kc :=
    ![κ (t 0 ^ 2), κ (t 1 ^ 2), (V₁.rep s hs₁ ga).val.trace ^ 2, κ (t 3 ^ 2)]
  have hroot (a : L) (ha : a ∉ D.roots.toFinset) : D.eval a ≠ 0 := fun h =>
    ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr h))
  have h_s₀ : s₀ ∉ D.roots.toFinset := fun h =>
    hDs ((Polynomial.mem_roots hD).mp (Multiset.mem_toFinset.mp h))
  have trκ (i : Fin 3) (g : F₂) :
      (Matrix.SpecialLinearGroup.map κ (ρ i g)).val.trace ^ 2 = κ ((ρ i g).val.trace ^ 2) := by
    rw [trace_map_sl, map_pow]
  have h_alg' : ∀ (i : Fin 3) (g : F₂),
      algebraMap K Kc (r' i g) = (ρ' i g).val.trace ^ 2 := by
    intro i g
    fin_cases i
    · change algebraMap K Kc (RatFunc.C (algebraMap k L ((ρ 0 g).val.trace ^ 2))) =
        (Matrix.SpecialLinearGroup.map κ (ρ 0 g)).val.trace ^ 2
      rw [trκ, hκ]
    · change ι (W₁.R g) = (V₁.rep s hs₁ g).val.trace ^ 2
      rw [Twist.rep_trace_sq, Twist.map_R]
    · change ι (W₂.R g) = (V₂.rep s hs₂ g).val.trace ^ 2
      rw [Twist.rep_trace_sq, Twist.map_R]
  have h_reg' : ∀ (i : Fin 3) (g : F₂), ∀ a ∉ D.roots.toFinset,
      (r' i g).denom.eval a ≠ 0 := by
    intro i g a ha
    fin_cases i
    · change (RatFunc.C (algebraMap k L ((ρ 0 g).val.trace ^ 2))).denom.eval a ≠ 0
      rw [RatFunc.denom_C, Polynomial.eval_one]
      exact one_ne_zero
    · exact toRatFunc_regular D hD _ a (hroot a ha)
    · exact toRatFunc_regular D hD _ a (hroot a ha)
  let ev : S →+* L := evalAway D s₀ hDs
  have hevj (x : k) : ev (jS x) = algebraMap k L x := by
    change evalAway D s₀ hDs (algebraMap L[X] S (c x)) = _
    rw [evalAway_algebraMap]
    exact evc m₀ x
  have hν₁ : (W₁.map ev).ν = 0 := by
    change evalAway D s₀ hDs (algebraMap L[X] S Nτ) = 0
    rw [evalAway_algebraMap]
    change evk m₀ Nτ = 0
    rw [evτ, hτ₀, map_zero]
  have hν₂ : (W₂.map ev).ν = 0 := by
    change evalAway D s₀ hDs (algebraMap L[X] S Nσ) = 0
    rw [evalAway_algebraMap]
    change evk m₀ Nσ = 0
    have h0 : nσ m₀ X y₁ y₂ Z₁ Z₂ = 0 := by
      simp only [nσ, hm₀]
      field_simp
      ring
    rw [map_nσ, evX]
    simp only [evc]
    rw [← map_nσ, h0, map_zero]
  have h_pin' : ∀ (i : Fin 3) (g : F₂), (r' i g).eval (RingHom.id L) s₀ =
      algebraMap k L ((ρ i g).val.trace ^ 2) := by
    intro i g
    fin_cases i
    · change (RatFunc.C (algebraMap k L ((ρ 0 g).val.trace ^ 2))).eval (RingHom.id L) s₀ = _
      rw [RatFunc.eval_C]
      rfl
    · change (toRatFunc D hD (W₁.R g)).eval (RingHom.id L) s₀ =
        algebraMap k L ((ρ 1 g).val.trace ^ 2)
      rw [eval_toRatFunc D hD _ s₀ hDs]
      change ev (W₁.R g) = _
      rw [← Twist.map_R, Twist.R_of_ν_eq_zero _ hν₁, Twist.map_Φ₀]
      change (ev.mapMatrix ((W₁.Φ₀ g : (M₂ S)ˣ) : M₂ S)).trace ^ 2 = _
      rw [trace_mapMatrix, Twist.ofRep_Φ₀_trace, hevj, map_pow]
    · change (toRatFunc D hD (W₂.R g)).eval (RingHom.id L) s₀ =
        algebraMap k L ((ρ 2 g).val.trace ^ 2)
      rw [eval_toRatFunc D hD _ s₀ hDs]
      change ev (W₂.R g) = _
      rw [← Twist.map_R, Twist.R_of_ν_eq_zero _ hν₂, Twist.map_Φ₀]
      change (ev.mapMatrix ((W₂.Φ₀ g : (M₂ S)ˣ) : M₂ S)).trace ^ 2 = _
      rw [trace_mapMatrix, Twist.ofRep_Φ₀_trace, hevj, map_pow]
  have h_match : PolygonMatched barGroups (fun i g => (ρ' i g).val.trace ^ 2) t' := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change (Matrix.SpecialLinearGroup.map κ (ρ 0 ga)).val.trace ^ 2 = κ (t 0 ^ 2)
      rw [trκ, hp0.1]
    · change (V₂.rep s hs₂ gb).val.trace ^ 2 = κ (t 0 ^ 2)
      rw [Twist.rep_gb, hB₂, trκ, hy₂, hp0.2.1]
    · change (Matrix.SpecialLinearGroup.map κ (ρ 0 ⁅ga, gb⁆)).val.trace ^ 2 = κ (t 0 ^ 2)
      rw [trκ, hp0.2.2]
    · change (Matrix.SpecialLinearGroup.map κ (ρ 0 gb)).val.trace ^ 2 = κ (t 1 ^ 2)
      rw [trκ, hp1.1]
    · change (V₁.rep s hs₁ ⁅ga, gb⁆).val.trace ^ 2 = κ (t 1 ^ 2)
      rw [Twist.rep_commutator, hA₁, hB₁, ← map_commutatorElement, ← map_commutatorElement, trκ,
        hp1.2]
    · rfl
    · change (V₂.rep s hs₂ ga).val.trace ^ 2 = (V₁.rep s hs₁ ga).val.trace ^ 2
      rw [Twist.rep_trace_sq, Twist.rep_trace_sq, Twist.map_R, Twist.map_R, hR]
    · change (V₁.rep s hs₁ gb).val.trace ^ 2 = κ (t 3 ^ 2)
      rw [Twist.rep_gb, hB₁, trκ, hy₁, hp3.1]
    · change (V₂.rep s hs₂ ⁅ga, gb⁆).val.trace ^ 2 = κ (t 3 ^ 2)
      rw [Twist.rep_commutator, hA₂, hB₂, ← map_commutatorElement, ← map_commutatorElement, trκ,
        hp3.2]
  obtain ⟨a, ha⟩ := hrig L ρ' r t' D.roots.toFinset s₀ h_s₀ (fun i w => h_alg' i w.eval)
    (fun i w => h_reg' i w.eval) (fun i w => h_pin' i w.eval) h_match 1
    (.piece 0 ga)
  change φ (W₁.R ga) = RatFunc.C a at ha
  -- the squared trace is `T² / D`
  let T : L[X] := N₁ * c X + Nτ * c Z₁
  have hTD : φ (W₁.R ga) * algebraMap L[X] K D = algebraMap L[X] K (T ^ 2) := by
    rw [← toRatFunc_algebraMap D hD D, ← toRatFunc_algebraMap D hD (T ^ 2)]
    change φ (W₁.R ga) * φ (aS D) = φ (aS (T ^ 2))
    rw [← map_mul, hR₁, ← hPS, mul_comm, ← mul_assoc, Units.mul_inv, one_mul, map_pow, map_pow,
      map_pow]
  rw [ha, ← RatFunc.algebraMap_C, ← map_mul] at hTD
  have hpoly : Polynomial.C a * D = T ^ 2 := RatFunc.algebraMap_injective L hTD
  have evT : evk m₀ T = algebraMap k L (n₁ m₀ X y₁ y₂ Z₁ Z₂) * algebraMap k L X := by
    simp only [T, map_add, map_mul, ev₁, evτ, evc, hτ₀, map_zero, zero_mul, add_zero]
  have evD : evk m₀ D = algebraMap k L (n₁ m₀ X y₁ y₂ Z₁ Z₂) ^ 2 := by
    simp only [D, map_add, map_mul, map_pow, ev₁, evτ, hτ₀, map_zero, mul_zero, zero_mul,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have ha' : a = algebraMap k L X ^ 2 := by
    have h := congrArg (evk m₀) hpoly
    rw [map_mul, map_pow, evT, evD] at h
    have hne : algebraMap k L (n₁ m₀ X y₁ y₂ Z₁ Z₂) ^ 2 ≠ 0 :=
      pow_ne_zero 2 ((_root_.map_ne_zero _).mpr hNm)
    apply mul_right_cancel₀ hne
    rw [mul_pow] at h
    have ha0 : evk m₀ (Polynomial.C a) = a := by simp [evk]
    rw [ha0] at h
    rw [h]
    ring
  let G : L[X] := N₁ * c X * (2 * c Z₁ - c X * c y₁) + Nτ * (c Z₁ ^ 2 - c X ^ 2)
  have hG : Nτ * G = 0 := by
    have h := variation_identity (Polynomial.X : L[X]) (c X) (c y₁) (c y₂) (c Z₁) (c Z₂)
    change T ^ 2 - c X ^ 2 * D = Nτ * G at h
    rw [← h, ← hpoly, ha']
    simp [c]
  rcases mul_eq_zero.mp hG with h | h
  · have h1 := congrArg (evk 1) h
    have h2 := congrArg (evk (-1)) h
    rw [evτ, map_zero, map_eq_zero] at h1 h2
    simp only [nτ, nσ] at h1 h2
    have e1 : 2 * Z₁ - X * y₁ - (2 * Z₂ - X * y₂) = 0 := by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · exact absurd h one_ne_zero
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hX
        · linear_combination h
    have e2 : -(2 * Z₁ - X * y₁) - (2 * Z₂ - X * y₂) = 0 := by
      have := mul_eq_zero.mp h2
      rcases this with h | h
      · exact absurd h (by norm_num)
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hX
        · linear_combination h
    apply hw
    linear_combination (1 / 2 : k) * e1 - (1 / 2 : k) * e2
  · have h0 := congrArg (evk 0) h
    have e : evk 0 G = algebraMap k L (n₁ 0 X y₁ y₂ Z₁ Z₂ * X * (2 * Z₁ - X * y₁)) := by
      simp only [G, map_add, map_mul, map_sub, map_pow, ev₁, evτ, evc, nτ, zero_mul, map_zero,
        add_zero, map_ofNat]
    rw [e, map_zero, map_eq_zero] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hN0 h
      · exact hX h
    · exact hw h

/-- On the product bars a pin of the form required by `MatchedPinData` is never rigid in the
sense of Proposition 3.2(2), under the open conditions `Nondegenerate`. -/
theorem not_rigid (pin : MatchedPinData k barGroups) (hnd : Nondegenerate pin.ρ) :
    ¬ pin.Rigid :=
  not_externalRigid pin.ρ _ pin.matched hnd

end Main

end ExoticS4.Spikes.ProductBar
