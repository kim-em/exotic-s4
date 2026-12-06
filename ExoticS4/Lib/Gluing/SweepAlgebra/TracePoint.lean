module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import ExoticS4.Lib.Gluing.SweepAlgebra.Trace

/-!
# Specializing an ordinary trace above a squared-trace point

In the realization step of F l.3109–3112 and X l.2143–2160, the simultaneous
choice of ordinary traces must still satisfy the polarized rank-two identity.
The determinant-one relation must also survive at the field point.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.RankTwoTrace

variable {Γ R A B : Type*} [Group Γ] [CommRing R] [CommRing A] [CommRing B]

/-- Apply a coefficient homomorphism to a rank-two trace. -/
def map (T : RankTwoTrace Γ A) (f : A →+* B) : RankTwoTrace Γ B where
  trace g := f (T.trace g)
  one := by rw [T.one, map_ofNat]
  cyclic a b := congrArg f (T.cyclic a b)
  polarized a b c := by simpa using congrArg f (T.polarized a b c)

theorem map_twiceDet (T : RankTwoTrace Γ A) (f : A →+* B) (g : Γ) :
    (T.map f).twiceDet g = f (T.twiceDet g) := by
  change f (T.trace g) ^ 2 - f (T.trace (g * g)) = f (T.trace g ^ 2 - T.trace (g * g))
  rw [map_sub, map_pow]

/-- Regard the values of a vertex trace as elements of a common coefficient subring. -/
def restrictValues (T : RankTwoTrace Γ A) (S : Subring A) (h : ∀ g, T.trace g ∈ S) :
    RankTwoTrace Γ S where
  trace g := ⟨T.trace g, h g⟩
  one := Subtype.ext T.one
  cyclic a b := Subtype.ext (T.cyclic a b)
  polarized a b c := Subtype.ext (T.polarized a b c)

variable [Algebra R A]

/-- The value of a squared trace as a generator of the square algebra. -/
def squareValue (T : RankTwoTrace Γ A) (g : Γ) : squareAlgebra (R := R) T.trace :=
  ⟨T.trace g ^ 2, Algebra.subset_adjoin ⟨g, rfl⟩⟩

/-- Regard every trace value as a generator of the ordinary trace algebra. -/
def inTraceAlgebra (T : RankTwoTrace Γ A) :
    RankTwoTrace Γ (traceAlgebra (R := R) T.trace) :=
  T.restrictValues (traceAlgebra (R := R) T.trace).toSubring
    (fun g => Algebra.subset_adjoin ⟨g, rfl⟩)

/-- A squared-trace point lifts to a normalized cyclic trace satisfying the full
polarized identity on all group words. On every word whose original determinant
is one, its defining equation survives specialization, including in characteristic two. -/
theorem exists_trace_specialization {K : Type*} [Field K] (T : RankTwoTrace Γ A)
    (χ : squareAlgebra (R := R) T.trace →+* K) :
    ∃ U : RankTwoTrace Γ (AlgebraicClosure K),
      (∀ g, U.trace g ^ 2 = algebraMap K (AlgebraicClosure K) (χ (T.squareValue (R := R) g))) ∧
      ∀ g, T.twiceDet g = 2 → U.twiceDet g = 2 := by
  let V := T.inTraceAlgebra (R := R)
  obtain ⟨ψ, hψ, _⟩ := exists_trace_point T.trace χ
  refine ⟨V.map ψ, ?_, ?_⟩
  · intro g
    change ψ (V.trace g) ^ 2 = _
    rw [← map_pow]
    exact DFunLike.congr_fun hψ (T.squareValue (R := R) g)
  · intro g h
    have hV : V.twiceDet g = 2 := Subtype.ext h
    rw [map_twiceDet, hV, map_ofNat]

end ExoticS4.SweepAlgebra.RankTwoTrace
