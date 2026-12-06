module

public import ExoticS4.Lib.Gluing.SweepAlgebra.TracePoint
public import ExoticS4.Lib.Gluing.SweepAlgebra.TraceQuotient
public import TauCeti.RepresentationTheory.Character.TraceIdentities

/-!
# Vertex representations at a trace-algebra point

The vertex characters of X l.2130–2136 are specialized at a single point
of the common ordinary trace algebra. Each specialization has a semisimple
rank-two realization. The determinant-one relation puts its image in `SL₂`.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.RankTwoTrace

variable {Γ k : Type*} [Group Γ] [Field k] [CharZero k] [IsAlgClosed k]

local notation "Mat" => Matrix (Fin 2) (Fin 2) k
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

/-- The realization of an abstract rank-two trace may be chosen semisimple. -/
theorem exists_semisimple_rep (T : RankTwoTrace Γ k) :
    ∃ ρ : Γ →* Matˣ, (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g).val.trace = T.trace g := by
  obtain ⟨r, hr⟩ := T.exists_rep
  apply TauCeti.exists_gl_trace_eq_of_trace_identities
  intro p hp
  simpa only [hr] using hp r

/-- A determinant-one pseudocharacter gives a representation with values in `SL₂`. -/
theorem exists_specialLinearRep (T : RankTwoTrace Γ k) (hdet : ∀ g, T.twiceDet g = 2) :
    ∃ ρ : Γ →* SL₂,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Mat).trace = T.trace g := by
  obtain ⟨r, hs, hr⟩ := T.exists_semisimple_rep
  have det (g : Γ) : (r g).val.det = 1 := by
    have h := matrix_twiceDet (r g).val
    rw [← Units.val_mul, ← map_mul, hr, hr, ← twiceDet, hdet] at h
    linear_combination -h / 2
  let ρ : Γ →* SL₂ :=
    { toFun := fun g => ⟨(r g).val, det g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (congrArg Units.val (r.map_mul g h)) }
  have hρ : Matrix.SpecialLinearGroup.toGL.comp ρ = r := MonoidHom.ext (fun _ => Units.ext rfl)
  exact ⟨ρ, hρ.symm ▸ hs, hr⟩

/-- The same point `ψ` of the ordinary coefficient ring can be used on each
vertex. Hence words represented by the same element of that ring acquire
identical ordinary traces. -/
theorem exists_specialLinearRep_of_point {A : Type*} [CommRing A] (T : RankTwoTrace Γ A)
    (S : Subring A) (hS : ∀ g, T.trace g ∈ S) (ψ : S →+* k) (hdet : ∀ g, T.twiceDet g = 2) :
    ∃ ρ : Γ →* SL₂,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Mat).trace = ψ ⟨T.trace g, hS g⟩ := by
  let V := T.restrictValues S hS
  apply (V.map ψ).exists_specialLinearRep
  intro g
  have h : V.twiceDet g = 2 := Subtype.ext (hdet g)
  rw [map_twiceDet, h, map_ofNat]

/-- Apply a common ordinary trace-algebra point directly to the universal
matrices of a vertex group. The trace and determinant identities follow from
these matrices over the original coefficient ring. -/
theorem exists_specialLinearRep_of_matrix_point {A : Type*} [CommRing A]
    (σ : Γ →* Matrix.SpecialLinearGroup (Fin 2) A) (S : Subring A)
    (hS : ∀ g, (σ g).val.trace ∈ S) (ψ : S →+* k) :
    ∃ ρ : Γ →* SL₂,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Mat).trace = ψ ⟨(σ g).val.trace, hS g⟩ := by
  let T := matrixTrace (Matrix.SpecialLinearGroup.toGL.comp σ)
  apply T.exists_specialLinearRep_of_point S hS ψ
  intro g
  change (σ g).val.trace ^ 2 - (σ (g * g)).val.trace = 2
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, matrix_twiceDet, (σ g).det_coe, mul_one]

/-- In characteristic zero every point of the square algebra of a determinant-one
trace is realized by a semisimple representation over the algebraic closure. -/
theorem exists_specialLinearRep_of_squarePoint {R A K : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Field K] [CharZero K] (T : RankTwoTrace Γ A)
    (χ : squareAlgebra (R := R) T.trace →+* K) (hdet : ∀ g, T.twiceDet g = 2) :
    ∃ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g).val.trace ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (T.squareValue (R := R) g)) := by
  obtain ⟨U, hs, hd⟩ := T.exists_trace_specialization χ
  obtain ⟨ρ, hss, hρ⟩ := U.exists_specialLinearRep (fun g => hd g (hdet g))
  exact ⟨ρ, hss, fun g => (congrArg (· ^ 2) (hρ g)).trans (hs g)⟩

end ExoticS4.SweepAlgebra.RankTwoTrace
