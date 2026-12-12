module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Trace
public import ExoticS4.Lib.Gluing.SweepAlgebra.TracePoint
public import ExoticS4.Lib.Gluing.SweepAlgebra.TraceQuotient
public import ExoticS4.Lib.Gluing.SweepAlgebra.TraceRealization
public import ExoticS4.Lib.Gluing.SweepAlgebra.VertexRealization
public import ExoticS4.Lib.Gluing.SweepAlgebra.Character
public import ExoticS4.Lib.Gluing.SweepAlgebra.FiniteCharacter
public import ExoticS4.Lib.Gluing.SweepAlgebra.SquareRootDescent
public import ExoticS4.Lib.Gluing.SweepAlgebra.CyclicSweepTrace
public import ExoticS4.Lib.Gluing.SweepAlgebra.MixedDigon
public import ExoticS4.Lib.Gluing.SweepAlgebra.MixedProjector
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelCurvature
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelPassage
public import ExoticS4.Lib.Gluing.SweepAlgebra.SignedBend
public import ExoticS4.Lib.Gluing.SweepAlgebra.SheetTranslation

/-!
# Sweep trace, character realization, mixed digon, and sheet-translation assembly

Unifies all fifteen pure-library modules of `ExoticS4/Lib/Gluing/SweepAlgebra/` covering
Paper F §§4.1–4.4 and §§5.2–5.3 (and Paper X §§3, 8) into one cohesive pure-library interface:

1. **Section 1 — Sweep Trace, Trace Points, Quotients & Vertex Realizations:**
   Unifies `Trace`, `TracePoint`, `TraceQuotient`, `TraceRealization`, and `VertexRealization`.
   Establishes functoriality of `RankTwoTrace.map`, `comap`, and `restrictValues`; bundles
   `TraceRealizationPackage` connecting the group-algebra trace `linearTrace`, finite-dimensional
   `TraceQuotient`, Newton/anticommutator trace-quotient identities, semisimple `GL₂`/`SL₂`
   realization, and Brauer–Nesbitt uniqueness; and packages `VertexSpecializationSystem` for
   simultaneous vertex-group realizations over a common trace-algebra or square-algebra point.
2. **Section 2 — Sweep Character Algebra, Finite Character, Square-Root Descent & Cyclic Trace:**
   Unifies `Character`, `FiniteCharacter`, `SquareRootDescent`, and `CyclicSweepTrace`.
   Builds the integral subalgebra tower (`squareAlgebra ≤ deckZeroSubalgebra ≤ fullTraceAlgebra`),
   proves Artin–Tate finite generation of `deckZeroSubalgebra` and finite-generator extraction
   over Noetherian bases, connects one-color pin denominators with localized integral lifts, and
   constructs `CyclicSweepDescentPackage` lifting `CyclicSweepFamily` order-zero traces across
   `detRootCover`, free-group square-root normalization, deck-zero localization, and surjective
   puncture-filling descent.
3. **Section 3 — Mixed Digon, Mixed Projectors & Parallel Curvature/Passage Foams:**
   Unifies `MixedDigon`, `MixedProjector`, `ParallelCurvature`, and `ParallelPassage`.
   Packages `SphereNormalization`, `MixedDigonProjectorPackage` (complete orthogonal idempotents,
   biproduct/delooping, disjoint compression, planar `reglue`/`reindex`/`WebRecut` invariance,
   and two-digon reconnection with Frobenius merge units), `ParallelCurvedCrossingPackage`
   (including the square of `parallelMatrix` as the degree-forgotten `portPotential`, invertible
   unit-weight passage isomorphisms, and projected-summand intertwining), and
   `DiagramContextDigonPackage` with the additive red-homology lift homomorphism.
4. **Section 4 — Signed Bends & Square-Zero Sheet Translations:**
   Unifies `SignedBend` and `SheetTranslation` with `ParallelCurvature`, `MixedDigon`, and
   `Character`. Packages `SignedReflectionSewingPackage` (negative-transpose sewing of parallel
   crossings, disjoint Morse interchange beside digon projectors, grid cup/cap reread mates, and
   dual complex splittings) and `SquareZeroSheetReductionPackage` / `SplitSheetTranslationPackage`
   (biconditional unit lifting, pin-denominator pullback, unique central idempotent lifting,
   commuting two-digon reconnection lifting, and iterated split translation invariance).
5. **Section 5 — Master Sweep-Trace & Mixed-Digon Unifying Assembly:**
   Combines Sections 1–4 into `SweepTraceCharacterRealizationBundle` and
   `MixedDigonParallelBendSheetBundle`, culminating in three master theorems simultaneously
   bridging all fifteen `Gluing.SweepAlgebra` leaf modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SweepAlgebra.SweepTraceMixedDigonAssembly

open CategoryTheory CategoryTheory.Limits Matrix
open ExoticS4.SweepAlgebra
open ExoticS4.Gl2
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.FoamCat
open ExoticS4.Gl2.Tangle.MovieMove.Grid
open ExoticS4.Annular.PlanarStack
open scoped MonoidAlgebra Web

/-! ## Section 1: Sweep Trace, Trace Points, Quotients & Vertex Realizations -/

section TracePointsQuotientsRealization

section FunctorialTraceCalculus

variable {Γ Γ' A B C : Type*} [Group Γ] [Group Γ']
  [CommRing A] [CommRing B] [CommRing C]

/-- Mapping a rank-two trace along the identity ring homomorphism is the identity. -/
theorem rankTwoTrace_map_id (T : RankTwoTrace Γ A) : T.map (RingHom.id A) = T := by cases T; rfl

/-- Mapping a rank-two trace is functorial with respect to ring homomorphism composition. -/
theorem rankTwoTrace_map_comp (T : RankTwoTrace Γ A) (f : A →+* B) (g : B →+* C) :
    (T.map f).map g = T.map (g.comp f) := by cases T; rfl

/-- Pulling back a rank-two trace along a group homomorphism commutes with mapping coefficients. -/
theorem rankTwoTrace_comap_map (T : RankTwoTrace Γ A) (φ : Γ' →* Γ) (f : A →+* B) :
    (T.comap φ).map f = (T.map f).comap φ := by cases T; rfl

/-- Mapping a rank-two trace preserves paired traces `P_g = T(g) T(g⁻¹)`. -/
theorem rankTwoTrace_map_pairedTrace (T : RankTwoTrace Γ A) (f : A →+* B) (g : Γ) :
    (T.map f).pairedTrace g = f (T.pairedTrace g) :=
  (map_mul f (T.trace g) (T.trace g⁻¹)).symm

/-- When `2` is invertible in both `A` and `B`, mapping a rank-two trace commutes with `det`. -/
theorem rankTwoTrace_map_det [Invertible (2 : A)] [Invertible (2 : B)]
    (T : RankTwoTrace Γ A) (f : A →+* B) (g : Γ) :
    (T.map f).det g = f (T.det g) := by
  apply (isUnit_of_invertible (2 : B)).mul_left_cancel
  rw [(T.map f).two_mul_det, T.map_twiceDet, ← T.two_mul_det, map_mul, map_ofNat]

/-- Mapping a rank-two trace commutes with `detHom` whenever `2` is invertible in both rings. -/
theorem rankTwoTrace_map_detHom [Invertible (2 : A)] [Invertible (2 : B)]
    (T : RankTwoTrace Γ A) (f : A →+* B) :
    (T.map f).detHom = (Units.map f.toMonoidHom).comp T.detHom :=
  MonoidHom.ext fun g => Units.ext (rankTwoTrace_map_det T f g)

/-- Restricting trace values to a subring `S` and mapping along `S.subtype` recovers `T`. -/
theorem rankTwoTrace_restrictValues_subtype (T : RankTwoTrace Γ A) (S : Subring A)
    (hS : ∀ g, T.trace g ∈ S) : (T.restrictValues S hS).map S.subtype = T := by cases T; rfl

/-- Extensionality for `RankTwoTrace`: equality is determined by the trace function. -/
theorem rankTwoTrace_ext {T₁ T₂ : RankTwoTrace Γ A} (h : ∀ g, T₁.trace g = T₂.trace g) :
    T₁ = T₂ := by cases T₁; cases T₂; congr 1; exact funext h

/-- Mapping a rank-two trace commutes with twisting by a multiplicative character. -/
theorem rankTwoTrace_map_twist (T : RankTwoTrace Γ A) (α : Γ →* A) (f : A →+* B) :
    (T.twist α).map f = (T.map f).twist (f.toMonoidHom.comp α) :=
  rankTwoTrace_ext fun g => by simp [RankTwoTrace.map, RankTwoTrace.twist]

/-- Pushing forward a `GL₂(A)` representation along a ring homomorphism `f : A →+* B`. -/
def mapGLHom (f : A →+* B) : (Matrix (Fin 2) (Fin 2) A)ˣ →* (Matrix (Fin 2) (Fin 2) B)ˣ :=
  Units.map (RingHom.mapMatrix f).toMonoidHom

/-- The rank-two trace of a ring-homomorphism pushforward of a `GL₂` representation equals
the coefficient pushforward of its `matrixTrace`. -/
theorem matrixTrace_mapGLHom (ρ : Γ →* (Matrix (Fin 2) (Fin 2) A)ˣ) (f : A →+* B) :
    matrixTrace ((mapGLHom f).comp ρ) = (matrixTrace ρ).map f :=
  rankTwoTrace_ext fun g => by simp [matrixTrace, RankTwoTrace.map, mapGLHom, Matrix.trace_fin_two]

/-- For an `SL₂(A)` representation, `matrixTrace` automatically satisfies `twiceDet g = 2`. -/
theorem matrixTrace_specialLinear_twiceDet
    (σ : Γ →* Matrix.SpecialLinearGroup (Fin 2) A) (g : Γ) :
    (matrixTrace (Matrix.SpecialLinearGroup.toGL.comp σ)).twiceDet g = 2 := by
  change (σ g).val.trace ^ 2 - (σ (g * g)).val.trace = 2
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, matrix_twiceDet, (σ g).det_coe, mul_one]

/-- Pushing forward an `SL₂(A)` representation along a ring homomorphism preserves `matrixTrace`. -/
theorem matrixTrace_mapSL (σ : Γ →* Matrix.SpecialLinearGroup (Fin 2) A) (f : A →+* B) (g : Γ) :
    (Matrix.SpecialLinearGroup.map f (σ g)).val.trace = f ((σ g).val.trace) := by
  simp [Matrix.trace_fin_two]

end FunctorialTraceCalculus

section TraceRealizationBundle

variable {Γ k : Type*} [Group Γ] [Field k] [CharZero k] [IsAlgClosed k]

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) k
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k

/-- Bundled realization package for a rank-two trace `T : RankTwoTrace Γ k` over an algebraically
closed characteristic-zero field `k`, unifying `Trace`, `TraceRealization`, `TraceQuotient`, and
`VertexRealization` (F l.2609–2619, 3095–3112). -/
structure TraceRealizationPackage (Γ k : Type*) [Group Γ] [Field k] [CharZero k]
    [IsAlgClosed k] where
  /-- The underlying polarized rank-two trace. -/
  T : RankTwoTrace Γ k
  /-- Finite dimensionality of the nondegenerate trace quotient `k[Γ] ⧸ rad(τ)`. -/
  finiteQuotient : Module.Finite k T.TraceQuotient
  /-- Chosen semisimple `GL₂(k)` representation realizing `T`. -/
  rep : Γ →* (Matrix (Fin 2) (Fin 2) k)ˣ
  /-- Semisimplicity of `rep`. -/
  isSemisimple : (Representation.ofGL rep).IsSemisimpleRepresentation
  /-- Trace agreement on every group element. -/
  trace_eq : ∀ g, (rep g).val.trace = T.trace g

namespace TraceRealizationPackage

/-- Construct a `TraceRealizationPackage` canonically from any `RankTwoTrace Γ k`. -/
def ofRankTwoTrace (T : RankTwoTrace Γ k) : TraceRealizationPackage Γ k :=
  let hfin := T.finite_traceQuotient
  let hex := T.exists_semisimple_rep
  { T := T
    finiteQuotient := hfin
    rep := Classical.choose hex
    isSemisimple := (Classical.choose_spec hex).1
    trace_eq := (Classical.choose_spec hex).2 }

/-- The realized `matrixTrace` agrees with `P.T` on the nose. -/
theorem matrixTrace_eq (P : TraceRealizationPackage Γ k) :
    matrixTrace P.rep = P.T :=
  rankTwoTrace_ext fun g => P.trace_eq g

/-- The linear trace extension `P.T.linearTrace` agrees with `(matrixTrace P.rep).linearTrace`
on the entire group algebra `k[Γ]`. -/
theorem linearTrace_eq_matrixTrace (P : TraceRealizationPackage Γ k) (x : k[Γ]) :
    P.T.linearTrace x = (matrixTrace P.rep).linearTrace x := by
  rw [P.matrixTrace_eq]

/-- The determinant of `P.rep g` equals `(P.T.trace g ^ 2 - P.T.trace (g * g)) / 2`, matching
`RankTwoTrace.det` and `detFieldHom`. -/
theorem rep_det_eq (P : TraceRealizationPackage Γ k) (g : Γ) :
    (P.rep g).val.det = (P.T.detFieldHom g : k) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  rw [← matrixTrace_det P.rep g, P.matrixTrace_eq]
  rfl

/-- The paired trace of `P.T` satisfies `P.T.pairedTrace g * det (P.rep g) = (P.T.trace g) ^ 2`. -/
theorem pairedTrace_mul_rep_det (P : TraceRealizationPackage Γ k) (g : Γ) :
    P.T.pairedTrace g * (P.rep g).val.det = P.T.trace g ^ 2 := by
  let _ : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  rw [P.rep_det_eq]
  exact P.T.paired_mul_det g

/-- In the finite-dimensional trace quotient `P.T.TraceQuotient`, the quotient trace satisfies
the full third Newton identity `τ(x)^3 - 3 τ(x) τ(x^2) + 2 τ(x^3) = 0`. -/
theorem quotientTrace_newton_three (P : TraceRealizationPackage Γ k) (x : P.T.TraceQuotient) :
    let τ := P.T.linearTrace.quotientTrace P.T.linearTrace_cyclic
    τ x ^ 3 - 3 * τ x * τ (x ^ 2) + 2 * τ (x ^ 3) = 0 := by
  intro τ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
  simp only [τ, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, LinearMap.quotientTrace_mk]
  have h := P.T.linearTrace_polarized a a a
  simp only [pow_succ, pow_zero, one_mul] at h ⊢
  linear_combination h

/-- In `P.T.TraceQuotient`, every pair of traceless elements anticommutes to a scalar multiple
of `1`: `x * y + y * x = τ(x * y) • 1`. -/
theorem quotientTrace_traceless_anticommute (P : TraceRealizationPackage Γ k)
    {x y : P.T.TraceQuotient}
    (hx : P.T.linearTrace.quotientTrace P.T.linearTrace_cyclic x = 0)
    (hy : P.T.linearTrace.quotientTrace P.T.linearTrace_cyclic y = 0) :
    x * y + y * x = (P.T.linearTrace.quotientTrace P.T.linearTrace_cyclic (x * y)) • 1 := by
  let τ := P.T.linearTrace.quotientTrace P.T.linearTrace_cyclic
  have cyc := P.T.linearTrace.quotientTrace_mul_comm P.T.linearTrace_cyclic
  have nd := P.T.linearTrace.quotientTrace_nondegenerate P.T.linearTrace_cyclic
  apply sub_eq_zero.mp
  apply nd
  intro z
  change τ ((_ - _) * z) = 0
  rw [sub_mul, add_mul, smul_mul_assoc, one_mul, map_sub, map_add, map_smul, smul_eq_mul,
    mul_assoc y x z, cyc y (x * z)]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ y
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ z
  simp only [τ, ← map_mul, Ideal.Quotient.mkₐ_eq_mk, LinearMap.quotientTrace_mk] at hx hy ⊢
  have h := P.T.linearTrace_polarized a b c
  rw [hx, hy] at h
  linear_combination h

/-- **Brauer–Nesbitt uniqueness for `TraceRealizationPackage`:** any other semisimple `GL₂(k)`
representation realizing `P.T` is equivalent to `P.rep`. -/
theorem equiv_of_semisimple_trace_eq (P : TraceRealizationPackage Γ k)
    (ρ' : Γ →* (Matrix (Fin 2) (Fin 2) k)ˣ)
    (hss' : (Representation.ofGL ρ').IsSemisimpleRepresentation)
    (htr' : ∀ g, (ρ' g).val.trace = P.T.trace g) :
    Nonempty ((Representation.ofGL P.rep).Equiv (Representation.ofGL ρ')) := by
  have hss_eq :
      Nonempty ((Representation.ofGL P.rep).semisimplification.Equiv
        (Representation.ofGL ρ').semisimplification) := by
    rw [Representation.nonempty_equiv_semisimplification_iff_charpoly_eq]
    intro g
    apply Representation.charpoly_eq_of_character_pow_eq rfl
    intro j _ _
    rw [Representation.character_ofGL_apply, Representation.character_ofGL_apply,
      P.trace_eq (g ^ j), htr' (g ^ j)]
  obtain ⟨e_ss⟩ := hss_eq
  obtain ⟨e₁⟩ := (Representation.ofGL P.rep).nonempty_equiv_semisimplification_iff.mpr
    P.isSemisimple
  obtain ⟨e₂⟩ := (Representation.ofGL ρ').nonempty_equiv_semisimplification_iff.mpr hss'
  exact ⟨(e₁.symm.trans e_ss).trans e₂⟩

/-- When `P.T.twiceDet g = 2` for all `g`, `P.rep` lands inside `SL₂(k)`, giving a semisimple
`SL₂(k)` homomorphism whose `sl2Trace` equals `P.T` and whose adjoint character is `T.trace ^ 2`. -/
def toSL2 (P : TraceRealizationPackage Γ k) (hdet : ∀ g, P.T.twiceDet g = 2) :
    Γ →* Matrix.SpecialLinearGroup (Fin 2) k where
  toFun g := ⟨(P.rep g).val, by
    have h := P.rep_det_eq g
    rw [RankTwoTrace.detFieldHom_val, ← RankTwoTrace.twiceDet, hdet g] at h
    norm_num at h
    exact h⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (congrArg Units.val (P.rep.map_mul a b))

theorem toSL2_toGL (P : TraceRealizationPackage Γ k) (hdet : ∀ g, P.T.twiceDet g = 2) :
    Matrix.SpecialLinearGroup.toGL.comp (P.toSL2 hdet) = P.rep :=
  MonoidHom.ext fun _ => Units.ext rfl

theorem toSL2_properties (P : TraceRealizationPackage Γ k) (hdet : ∀ g, P.T.twiceDet g = 2) :
    (Representation.ofGL
      (Matrix.SpecialLinearGroup.toGL.comp (P.toSL2 hdet))).IsSemisimpleRepresentation ∧
    (∀ g, (P.toSL2 hdet g).val.trace = P.T.trace g) ∧
    (∀ g, (adRep (P.toSL2 hdet)).character g = P.T.trace g ^ 2) ∧
    (∀ g h, (P.toSL2 hdet (g * h * g⁻¹ * h⁻¹)).val.trace =
      P.T.trace g ^ 2 + P.T.trace h ^ 2 + P.T.trace (g * h) ^ 2 -
        P.T.trace g * P.T.trace h * P.T.trace (g * h) - 2) := by
  have h2 : ∀ x : k, 2 * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.mp hx).resolve_left (by norm_num)
  refine ⟨by rw [P.toSL2_toGL hdet]; exact P.isSemisimple,
    fun g => P.trace_eq g,
    fun g => by rw [adRep_character]; exact congrArg (· ^ 2) (P.trace_eq g),
    fun g h => ?_⟩
  rw [show (P.toSL2 hdet (g * h * g⁻¹ * h⁻¹)).val.trace = P.T.trace (g * h * g⁻¹ * h⁻¹) from
    P.trace_eq _]
  exact P.T.trace_commutator h2 hdet g h

end TraceRealizationPackage

end TraceRealizationBundle

section VertexSpecialization

variable {Γ R A K : Type*} [Group Γ] [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [CharZero K]

/-- Bundles a determinant-one rank-two trace `T : RankTwoTrace Γ A` over an `R`-algebra `A`
together with a field point `χ` of its squared-trace algebra `squareAlgebra (R := R) T.trace`
(F l.3095–3112, X l.2130–2160). -/
structure VertexSpecializationSystem (Γ R A K : Type*) [Group Γ] [CommRing R] [CommRing A]
    [Algebra R A] [Field K] [CharZero K] where
  /-- The universal rank-two trace on the vertex group `Γ`. -/
  T : RankTwoTrace Γ A
  /-- Determinant-one hypothesis `twiceDet g = 2` for all `g : Γ`. -/
  twiceDet_eq_two : ∀ g, T.twiceDet g = 2
  /-- Field point on the squared-trace subalgebra. -/
  point : squareAlgebra (R := R) T.trace →+* K

namespace VertexSpecializationSystem

/-- Simultaneous trace-point lifting (`TracePoint`), finite-dimensional trace quotient
(`TraceQuotient`), group-algebra realization (`TraceRealization`), pin-denominator preservation
(`Character`), and semisimple `SL₂(AlgebraicClosure K)` vertex representation (`VertexRealization`)
for a `VertexSpecializationSystem`. -/
theorem realize_over_algClosure (V : VertexSpecializationSystem Γ R A K) :
    ∃ (ψ : traceAlgebra (R := R) V.T.trace →+* AlgebraicClosure K)
      (P : TraceRealizationPackage Γ (AlgebraicClosure K)),
      ψ.comp (algebraMap (squareAlgebra (R := R) V.T.trace)
          (traceAlgebra (R := R) V.T.trace)) =
        (algebraMap K (AlgebraicClosure K)).comp V.point ∧
      (pinDenominators ψ).comap (algebraMap (squareAlgebra (R := R) V.T.trace)
          (traceAlgebra (R := R) V.T.trace)) = pinDenominators V.point ∧
      (∀ g, P.T.trace g = ψ ((V.T.inTraceAlgebra (R := R)).trace g)) ∧
      (∀ g, P.T.twiceDet g = 2) ∧
      ∃ ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
        (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
        (∀ g, (ρ g).val.trace = P.T.trace g) ∧
        (∀ g, (adRep ρ).character g =
          algebraMap K (AlgebraicClosure K) (V.point (V.T.squareValue (R := R) g))) := by
  obtain ⟨ψ, hcomp, hpin⟩ := exists_trace_point (R := R) V.T.trace V.point
  let U : RankTwoTrace Γ (AlgebraicClosure K) := (V.T.inTraceAlgebra (R := R)).map ψ
  have hdetU : ∀ g, U.twiceDet g = 2 := fun g => by
    have hV : (V.T.inTraceAlgebra (R := R)).twiceDet g = 2 := Subtype.ext (V.twiceDet_eq_two g)
    rw [RankTwoTrace.map_twiceDet, hV, map_ofNat]
  let P := TraceRealizationPackage.ofRankTwoTrace U
  let ρ := P.toSL2 hdetU
  obtain ⟨hss, htr, had, -⟩ := P.toSL2_properties hdetU
  refine ⟨ψ, P, hcomp, hpin, fun _ => rfl, hdetU, ρ, hss, htr, fun g => ?_⟩
  rw [had g]
  change ψ ((V.T.inTraceAlgebra (R := R)).trace g) ^ 2 = _
  rw [← map_pow]
  exact DFunLike.congr_fun hcomp (V.T.squareValue (R := R) g)

/-- **Common-point compatibility across a family of vertex groups (X l.2130–2136):**
given an indexed family of vertex groups `{Γ i}` with universal `SL₂(A)` homomorphisms `σ i`
whose traces lie in a common subring `S : Subring A`, a single point `ψ : S →+* k` over an
algebraically closed characteristic-zero field `k` produces semisimple `SL₂(k)` vertex
representations `{ρ i}` such that any boundary words `g : Γ i` and `h : Γ j` whose universal
traces agree in `A` acquire identical traces AND identical `SL₂(k)` characteristic polynomials! -/
theorem common_vertex_matrix_realizations {ι : Type*} {Γ_v : ι → Type*}
    [∀ i, Group (Γ_v i)] {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (σ : ∀ i, Γ_v i →* Matrix.SpecialLinearGroup (Fin 2) A)
    (S : Subring A) (hS : ∀ i (g : Γ_v i), (σ i g).val.trace ∈ S)
    (ψ : S →+* k) :
    ∃ ρ : ∀ i, Γ_v i →* Matrix.SpecialLinearGroup (Fin 2) k,
      (∀ i, (Representation.ofGL
        (Matrix.SpecialLinearGroup.toGL.comp (ρ i))).IsSemisimpleRepresentation) ∧
      (∀ i (g : Γ_v i), (ρ i g).val.trace = ψ ⟨(σ i g).val.trace, hS i g⟩) ∧
      (∀ i j (g : Γ_v i) (h : Γ_v j),
        (σ i g).val.trace = (σ j h).val.trace →
        (ρ i g).val.trace = (ρ j h).val.trace ∧
        (ρ i g).val.charpoly = (ρ j h).val.charpoly) := by
  have hex : ∀ i, ∃ r : Γ_v i →* Matrix.SpecialLinearGroup (Fin 2) k,
      (Representation.ofGL
        (Matrix.SpecialLinearGroup.toGL.comp r)).IsSemisimpleRepresentation ∧
      ∀ g : Γ_v i, (r g).val.trace = ψ ⟨(σ i g).val.trace, hS i g⟩ := fun i =>
    RankTwoTrace.exists_specialLinearRep_of_matrix_point (σ i) S (hS i) ψ
  choose ρ hss htr using hex
  refine ⟨ρ, hss, htr, fun i j g h hEq => ?_⟩
  have htr_eq : (ρ i g).val.trace = (ρ j h).val.trace := by
    rw [htr i g, htr j h]
    congr 1
    exact Subtype.ext hEq
  refine ⟨htr_eq, ?_⟩
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr_eq, (ρ i g).det_coe, (ρ j h).det_coe]

end VertexSpecializationSystem

end VertexSpecialization

end TracePointsQuotientsRealization

/-! ## Section 2: Sweep Character Algebra, Finite Character, Square-Root Descent & Cyclic Trace -/

section CharacterFiniteDescentCyclic

section IntegralTowerAndFiniteGeneration

variable {Γ M R A : Type*} [Group Γ] [CommGroup M] [CommRing R] [CommRing A] [Algebra R A]

/-- The `R`-scalar restriction of `traceAlgebra (R := R) T.trace` equals `fullTraceAlgebra T`. -/
theorem traceAlgebra_restrictScalars_eq_fullTraceAlgebra (T : RankTwoTrace Γ A) :
    (traceAlgebra (R := R) T.trace).restrictScalars R = fullTraceAlgebra (R := R) T := by
  have hs : squareAlgebra (R := R) T.trace ≤ Algebra.adjoin R (Set.range T.trace) :=
    squareAlgebra_le_fullTraceAlgebra T
  change (Algebra.adjoin (squareAlgebra (R := R) T.trace) (Set.range T.trace)).restrictScalars R =
    Algebra.adjoin R (Set.range T.trace)
  rw [Algebra.restrictScalars_adjoin, Algebra.adjoin_union, Algebra.adjoin_eq,
    sup_eq_right.mpr hs]

/-- **Artin–Tate finite generation for any intermediate trace subalgebra:**
over a Noetherian base `R`, if `fullTraceAlgebra T` is of finite type over `R`, then ANY
intermediate `R`-subalgebra `S` with `squareAlgebra (R := R) T.trace ≤ S ≤ fullTraceAlgebra T`
is also of finite type over `R`, and `fullTraceAlgebra T` is a finitely generated `S`-module! -/
theorem intermediate_traceSubalgebra_fg [IsNoetherianRing R] (T : RankTwoTrace Γ A)
    {S : Subalgebra R A}
    (hsq : squareAlgebra (R := R) T.trace ≤ S)
    (hle : S ≤ fullTraceAlgebra (R := R) T)
    (hfg : (fullTraceAlgebra (R := R) T).FG) :
    S.FG ∧
    (letI : Algebra S (fullTraceAlgebra (R := R) T) :=
       (Subalgebra.inclusion hle).toRingHom.toAlgebra
     Module.Finite S (fullTraceAlgebra (R := R) T)) := by
  let _ : Algebra S (fullTraceAlgebra (R := R) T) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hRT : (⊤ : Subalgebra R (fullTraceAlgebra (R := R) T)).FG :=
    (fullTraceAlgebra (R := R) T).fg_top.mpr hfg
  let _ : Algebra.FiniteType R (fullTraceAlgebra (R := R) T) := ⟨hRT⟩
  let _ : Algebra.FiniteType S (fullTraceAlgebra (R := R) T) :=
    .of_restrictScalars_finiteType R S (fullTraceAlgebra (R := R) T)
  have _ : Algebra.IsIntegral S (fullTraceAlgebra (R := R) T) :=
    isIntegral_fullTraceAlgebra_of_square_le T hsq hle
  have hfin : Module.Finite S (fullTraceAlgebra (R := R) T) := Algebra.IsIntegral.finite
  refine ⟨S.fg_top.mp (fg_of_fg_of_fg R S (fullTraceAlgebra (R := R) T) hRT hfin.fg_top ?_), hfin⟩
  exact fun x y h => Subtype.ext (congrArg (fun z : fullTraceAlgebra (R := R) T => (z : A)) h)

/-- **Finite-type character tower theorem (bridging `Character`, `FiniteCharacter`, and
`SquareRootDescent`):** over a Noetherian base `R`, if `fullTraceAlgebra T` is finitely generated
for a determinant-one trace `T` (with `2` regular in `A`), then:
1. `squareAlgebra T.trace`, `pairProductAlgebra T`, and `deckZeroSubalgebra T δ` are all `FG`,
2. `fullTraceAlgebra T` is integral and module-finite over `squareAlgebra`, `pairProductAlgebra`,
   and `deckZeroSubalgebra`,
3. there exist finite generator sets `s_full, s_sq : Finset Γ` generating `fullTraceAlgebra T`
   and `squareAlgebra T.trace` respectively. -/
theorem finite_character_tower_of_fg [IsNoetherianRing R] (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2)
    (hfg : (fullTraceAlgebra (R := R) T).FG) :
    (squareAlgebra (R := R) T.trace).FG ∧
    (pairProductAlgebra (R := R) T).FG ∧
    (deckZeroSubalgebra (R := R) T δ).FG ∧
    (∃ s : Finset Γ, Algebra.adjoin R (T.trace '' (s : Set Γ)) = fullTraceAlgebra (R := R) T) ∧
    (∃ s : Finset Γ,
      Algebra.adjoin R ((fun g => T.trace g ^ 2) '' (s : Set Γ)) =
        squareAlgebra (R := R) T.trace) := by
  have hsq_fg : (squareAlgebra (R := R) T.trace).FG := squareAlgebra_fg T.trace hfg
  have hpp_fg : (pairProductAlgebra (R := R) T).FG :=
    (intermediate_traceSubalgebra_fg T (squareAlgebra_le_pairProductAlgebra T)
      (pairProductAlgebra_le_fullTraceAlgebra T) hfg).1
  have hdz_fg : (deckZeroSubalgebra (R := R) T δ).FG :=
    (intermediate_traceSubalgebra_fg T (squareAlgebra_le_deckZeroSubalgebra T δ h2 hdet)
      (deckZeroSubalgebra_le_fullTraceAlgebra T δ) hfg).1
  exact ⟨hsq_fg, hpp_fg, hdz_fg, exists_finset_generators hfg, exists_finset_generators hsq_fg⟩

/-- **One-color pin denominators under field extensions and integral lifting**
(bridging `Character` and `SquareRootDescent`):
for any field extension `f : K →+* L` (char 0), the one-color neutral denominator set
`oneColorDenominators p` is invariant under `p ↦ f ∘ p`, contains every shift `X(w, 0) - C c`
with `(c : K) ≠ p w` and every difference `X(w, 0) - X(w', 0)` with `p w ≠ p w'`, and pulls back
faithfully under any integral lift of `oneColorPin p`. -/
theorem oneColorDenominators_fieldExtend_and_lift {W K L : Type*}
    [Field K] [CharZero K] [Field L] [CharZero L]
    (p : W → K) (f : K →+* L) :
    oneColorDenominators (f ∘ p) = oneColorDenominators p ∧
    (∀ (w : W) (c : ℚ), (c : K) ≠ p w →
      MvPolynomial.X (w, (0 : ℤ)) - MvPolynomial.C c ∈ oneColorDenominators (f ∘ p)) ∧
    (∀ {w w' : W}, p w ≠ p w' →
      MvPolynomial.X (w, (0 : ℤ)) - MvPolynomial.X (w', (0 : ℤ)) ∈
        oneColorDenominators (f ∘ p)) := by
  have hpin : (oneColorPin (f ∘ p)).toRingHom = f.comp (oneColorPin p).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [oneColorPin]
    · rintro ⟨w, n⟩
      by_cases hn : n = 0 <;> simp [oneColorPin, hn]
  have heq : oneColorDenominators (f ∘ p) = oneColorDenominators p := by
    ext g
    change g.IsWeightedHomogeneous Prod.snd 0 ∧
        g ∈ pinDenominators (oneColorPin (f ∘ p)).toRingHom ↔
      g.IsWeightedHomogeneous Prod.snd 0 ∧ g ∈ pinDenominators (oneColorPin p).toRingHom
    rw [hpin, pinDenominators_extend]
  refine ⟨heq, fun w c hc => ?_, fun hne => ?_⟩
  · rw [heq]; exact oneColorShift_mem p w c hc
  · rw [heq]; exact oneColorTraceSub_mem p hne

end IntegralTowerAndFiniteGeneration

section CyclicSweepAndDescent

variable {R E Γ M : Type*} [CommRing R] [Ring E] [Algebra R E] [Group Γ] [CommGroup M]

/-- **Unified finite-order pole-cleared coefficient recovery & base-change theorem**
(bridging `CyclicSweepTrace`, `Pole`, and `CollisionFiltration`):
for a `PoleSeries R m` cleared to exponent `N ≥ m` and reduced modulo `X^M` (`0 ≤ j + N < M`),
1. `clearedTrunc`, `clearedModQuot`, and `totalResidue (X) M` all recover the exact Laurent
   coefficient `F.coeff j` in the original ring `R`,
2. agreement of `totalResidue` moments below `M` forces equality in `CollisionQuotient (X^M)`
   and equality of all recovered Laurent coefficients of degree `< M - N`,
3. base change along any ring homomorphism `f : R →+* S` commutes with `clearedTrunc`,
   `totalResidue`, and recovered coefficients. -/
theorem poleSeries_unified_recovery_and_baseChange {S : Type*} [CommRing S] {m n : ℕ}
    (F : PoleSeries R m) (G : PoleSeries R n) (f : R →+* S)
    {N M : ℕ} (hm : m ≤ N) (hn : n ≤ N) {j : ℤ} (hlo : 0 ≤ j + N) (hhi : j + N < M) :
    let PF := PowerSeries.trunc M (PowerSeries.X ^ (N - m) * F.numerator)
    let PG := PowerSeries.trunc M (PowerSeries.X ^ (N - n) * G.numerator)
    totalResidue (Polynomial.X : Polynomial R) M
        (Polynomial.X ^ (M - 1 - (j + N).toNat) * PF) = F.coeff j ∧
    totalResidue (Polynomial.X : Polynomial S) M
        (Polynomial.X ^ (M - 1 - (j + N).toNat) * PF.map f) = f (F.coeff j) ∧
    ((∀ r < M, totalResidue (Polynomial.X : Polynomial R) M (Polynomial.X ^ r * PF) =
        totalResidue (Polynomial.X : Polynomial R) M (Polynomial.X ^ r * PG)) →
      F.clearedModQuot N hm M = G.clearedModQuot N hn M ∧ F.coeff j = G.coeff j) := by
  intro PF PG
  have hr : (j + (N : ℤ)).toNat < M := by omega
  have hPF : PF.coeff (j + (N : ℤ)).toNat = F.coeff j := by
    have hF := F.toRegularized.coeff_clearedTrunc_exact hm hlo
    rw [RegularizedSeries.clearedTrunc, PowerSeries.coeff_trunc,
      ite_eq_left (Nat.lt_succ_self _)] at hF
    rw [PowerSeries.coeff_trunc, ite_eq_left hr]
    exact hF
  have hres : totalResidue (Polynomial.X : Polynomial R) M
      (Polynomial.X ^ (M - 1 - (j + N).toNat) * PF) = F.coeff j :=
    (totalResidue_X_pow_recover PF hr).trans hPF
  have hres_map : totalResidue (Polynomial.X : Polynomial S) M
      (Polynomial.X ^ (M - 1 - (j + N).toNat) * PF.map f) = f (F.coeff j) := by
    have hmap := ExoticS4.totalResidue_map f (Polynomial.X : Polynomial R) Polynomial.monic_X M
      (Polynomial.X ^ (M - 1 - (j + N).toNat) * PF)
    rw [Polynomial.map_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hmap
    rw [hmap, hres]
  refine ⟨hres, hres_map, fun hmom => ?_⟩
  have hquot : F.clearedModQuot N hm M = G.clearedModQuot N hn M := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    apply eq_in_collisionQuotient_of_totalResidue_eq Polynomial.X Polynomial.monic_X M PF PG
    intro r hrM
    rw [Polynomial.natDegree_X, mul_one] at hrM
    exact hmom r hrM
  exact ⟨hquot, F.coeff_eq_of_clearedModQuot_eq G hm hn hquot hhi⟩

/-- **Square-root double-cover `SL₂` realization of an arbitrary `CyclicSweepFamily`**
(bridging `CyclicSweepTrace`, `SquareRootDescent`, and `VertexRealization`, WITHOUT assuming
`detChar = 1`!):
given any `F : CyclicSweepFamily R E Γ` and any algebraically closed char-0 point
`ψ : F.CoeffAlgebra →+* k`, pulling back the specialized rank-two trace `U = F.toRankTwoTrace.map ψ`
to its canonical double cover `U.detRootCover` and twisting by `U.detRootCoverChar` produces a
semisimple `SL₂(k)` representation `ρ : U.detRootCover →* SL₂(k)` whose squared trace at any lift
`x` of `g` equals `ψ` evaluated on the paired order-zero sweep coefficient `T_g(0) * T_{g⁻¹}(0)`! -/
theorem cyclicSweepFamily_detRootCover_SL2_realization
    {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (F : CyclicSweepFamily R E Γ)
    (ψ : @RingHom F.CoeffAlgebra k (F.coeffCommRing.toNonAssocSemiring) _) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    let U : RankTwoTrace Γ k := F.toRankTwoTrace.map ψ
    Function.Surjective U.detRootCoverProj ∧
    ∃ ρ : U.detRootCover →* Matrix.SpecialLinearGroup (Fin 2) k,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ x : U.detRootCover,
        (ρ x).val.trace = (U.detRootCoverChar x : k) *
          ψ (sweepCoeffVal R F.op (U.detRootCoverProj x) 0)) ∧
      (∀ x : U.detRootCover,
        (adRep ρ).character x =
          ψ (sweepCoeffVal R F.op (U.detRootCoverProj x) 0) *
            ψ (sweepCoeffVal R F.op (U.detRootCoverProj x)⁻¹ 0)) := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  let U : RankTwoTrace Γ k := F.toRankTwoTrace.map ψ
  obtain ⟨hdet', hsq'⟩ := U.comap_detRootCover_normalize
  let U' := (U.comap U.detRootCoverProj).twist ((Units.coeHom k).comp U.detRootCoverChar)
  obtain ⟨ρ, hss, hρ⟩ := U'.exists_specialLinearRep hdet'
  refine ⟨U.detRootCoverProj_surjective, ρ, hss, fun x => hρ x, fun x => ?_⟩
  rw [adRep_character, hρ x]
  exact hsq' x

/-- **Free-group square-root `SL₂` realization of a `CyclicSweepFamily`**
(bridging `CyclicSweepTrace`, `SquareRootDescent`, and `VertexRealization`):
on a free group `FreeGroup S`, an arbitrary `CyclicSweepFamily` (with arbitrary determinant
character) realizes directly over `FreeGroup S` (no double cover needed!) by a semisimple `SL₂(k)`
representation twisted from the specialized order-zero trace by a square-root character `α`, whose
adjoint character matches the paired order-zero sweep trace. -/
theorem cyclicSweepFamily_freeGroup_sqrt_SL2_realization
    {S_gen k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (F : CyclicSweepFamily R E (FreeGroup S_gen))
    (ψ : @RingHom F.CoeffAlgebra k (F.coeffCommRing.toNonAssocSemiring) _) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    ∃ (α : FreeGroup S_gen →* kˣ)
      (ρ : FreeGroup S_gen →* Matrix.SpecialLinearGroup (Fin 2) k),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = (α g : k) * ψ (sweepCoeffVal R F.op g 0)) ∧
      (∀ g, (adRep ρ).character g =
        ψ (sweepCoeffVal R F.op g 0) * ψ (sweepCoeffVal R F.op g⁻¹ 0)) := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  let U : RankTwoTrace (FreeGroup S_gen) k := F.toRankTwoTrace.map ψ
  obtain ⟨α, hdet', hsq'⟩ := U.exists_normalize_freeGroup
  let U' := U.twist ((Units.coeHom k).comp α)
  obtain ⟨ρ, hss, hρ⟩ := U'.exists_specialLinearRep hdet'
  refine ⟨α, ρ, hss, fun g => hρ g, fun g => ?_⟩
  rw [adRep_character, hρ g]
  exact hsq' g

/-- **Bundled cyclic sweep descent package (`CyclicSweepTrace` + `SquareRootDescent` +
`Character` + `FiniteCharacter` + `VertexRealization`):**
packages a determinant-one `CyclicSweepFamily R E Γ` (with `2` regular in `F.CoeffAlgebra`)
together with a deck-displacement homomorphism `δ : Γ →* M`. -/
structure CyclicSweepDescentPackage (R E Γ M : Type*) [CommRing R] [Ring E] [Algebra R E]
    [Group Γ] [CommGroup M] where
  /-- The commuting regularized sweep operator family. -/
  family : CyclicSweepFamily R E Γ
  /-- The deck-displacement homomorphism into a commutative group `M`. -/
  deck : Γ →* M
  /-- Determinant-one hypothesis on the order-zero skein trace. -/
  det_eq_one : ∀ g, family.detChar g = 1
  /-- Regularity of `2` in the commutative coefficient subalgebra. -/
  two_regular : ∀ x : family.CoeffAlgebra, 2 * x = 0 → x = 0

namespace CyclicSweepDescentPackage

/-- The canonical `R`-algebra structure on `D.family.CoeffAlgebra` equipped with its
separated-commutation `CommRing` instance. -/
@[instance_reducible]
def coeffCommRing (D : CyclicSweepDescentPackage R E Γ M) : CommRing D.family.CoeffAlgebra :=
  D.family.coeffCommRing

/-- The underlying `RankTwoTrace` on `D.family.CoeffAlgebra`. -/
def trace (D : CyclicSweepDescentPackage R E Γ M) :
    letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
    RankTwoTrace Γ D.family.CoeffAlgebra :=
  letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  D.family.toRankTwoTrace

/-- Determinant-one holds in doubled form `twiceDet g = 2` on `D.trace`. -/
theorem twiceDet_eq_two (D : CyclicSweepDescentPackage R E Γ M) (g : Γ) :
    letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
    D.trace.twiceDet g = 2 := by
  let _ : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  change D.family.toCyclicSkeinTrace.toRankTwoTrace.twiceDet g = 2
  rw [D.family.toCyclicSkeinTrace.toRankTwoTrace_twiceDet g]
  change 2 * D.family.detChar g = 2
  rw [D.det_eq_one g, mul_one]

/-- The order-zero trace is invariant under inversion `g ↦ g⁻¹` in `E`. -/
theorem coeff_zero_inv (D : CyclicSweepDescentPackage R E Γ M) (g : Γ) :
    (D.family.op g⁻¹).coeff 0 = (D.family.op g).coeff 0 := by
  let _ : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  have h := D.trace.trace_inv_of_twiceDet_eq_two D.two_regular D.twiceDet_eq_two g
  exact congrArg Subtype.val h

/-- Over a Noetherian base `R`, finite generation of `fullTraceAlgebra D.trace` forces finite
generation of `squareAlgebra`, `pairProductAlgebra`, and `deckZeroSubalgebra D.trace D.deck`. -/
theorem finite_generation_tower [IsNoetherianRing R]
    (D : CyclicSweepDescentPackage R E Γ M)
    (hfg :
      letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
      letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
      (fullTraceAlgebra (R := R) D.trace).FG) :
    letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
    letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
    (squareAlgebra (R := R) D.trace.trace).FG ∧
    (pairProductAlgebra (R := R) D.trace).FG ∧
    (deckZeroSubalgebra (R := R) D.trace D.deck).FG := by
  let _ : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  let _ : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
  obtain ⟨h1, h2, h3, -, -⟩ :=
    finite_character_tower_of_fg (R := R) D.trace D.deck D.two_regular D.twiceDet_eq_two hfg
  exact ⟨h1, h2, h3⟩

/-- **Localized deck-zero `SL₂` realization and sign-twist comparison for `CyclicSweepFamily`:**
for any algebraically closed char-0 point `χ` of `deckZeroSubalgebra (R := R) D.trace D.deck`
and any nonvanishing denominator `s` (`χ s ≠ 0`):
1. `χ` lifts compatibly with localization at `Submonoid.powers s` to a point `ψ` of
   `fullTraceAlgebra` preserving all pin denominators and inverting `s`,
2. `ψ` is realized by a semisimple `SL₂(k)` representation `ρ` whose adjoint (`PGL₂`) character,
   `ker D.deck` character, and commutator traces depend only on `χ`,
3. any other semisimple `SL₂(k)` realization `ρ'` with the same `PGL₂` and `ker D.deck` traces
   differs from `ρ` globally by a central sign twist `ε : Γ →* {±1}` and has equivalent
   semisimplification on `ker D.deck`. -/
theorem localized_deckZero_SL2_realization {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (D : CyclicSweepDescentPackage R E Γ M)
    (χ :
      letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
      letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
      deckZeroSubalgebra (R := R) D.trace D.deck →+* k)
    (s :
      letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
      letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
      deckZeroSubalgebra (R := R) D.trace D.deck)
    (hs : χ s ≠ 0) :
    letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
    letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
    let incl :=
      (Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) D.trace D.deck)).toRingHom
    let S := Submonoid.powers s
    let iS : Localization S →+* Localization (S.map incl) :=
      IsLocalization.map (Localization (S.map incl)) incl (Submonoid.le_comap_map S)
    let χS : Localization S →+* k :=
      IsLocalization.lift (M := S) (g := χ) (by
        rintro ⟨_, n, rfl⟩
        rw [isUnit_iff_ne_zero, map_pow]
        exact pow_ne_zero n hs)
    ∃ (ψ : fullTraceAlgebra (R := R) D.trace →+* k)
      (ψS : Localization (S.map incl) →+* k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp incl = χ ∧
      ψS.comp (algebraMap (fullTraceAlgebra (R := R) D.trace) _) = ψ ∧
      ψS.comp iS = χS ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      IsUnit (ψ (incl s)) ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace =
        ψ ⟨D.trace.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (adRep ρ).character g =
        χ ⟨D.trace.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra D.trace D.deck g⟩) ∧
      (∀ g : D.deck.ker, (ρ g.val).val.trace =
        χ ⟨D.trace.trace g.val, trace_mem_deckZeroSubalgebra_of_ker D.trace D.deck g.property⟩) ∧
      (∀ ρ' : Γ →* Matrix.SpecialLinearGroup (Fin 2) k,
        (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ')).IsSemisimpleRepresentation →
        (∀ g, (adRep ρ').character g =
          χ ⟨D.trace.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra D.trace D.deck g⟩) →
        (∀ g : D.deck.ker, (ρ' g.val).val.trace =
          χ ⟨D.trace.trace g.val,
            trace_mem_deckZeroSubalgebra_of_ker D.trace D.deck g.property⟩) →
        (∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
          Nonempty ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ')).Equiv
            (Representation.charTwist ε
              (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ))))) ∧
        Nonempty ((Representation.semisimplification
          ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ')).comp
            D.deck.ker.subtype)).Equiv
          (Representation.semisimplification
            ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).comp
              D.deck.ker.subtype)))) := by
  let _ : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  let _ : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
  intro incl S iS χS
  obtain ⟨ψ, ψS, ρ, hcomp, hψS, hcomm, hpin, hunit, hss, htrS, hadS⟩ :=
    exists_specialLinearRep_of_deckZero_localized (R := R) D.trace D.deck
      D.two_regular D.twiceDet_eq_two χ s hs
  have htr : ∀ g, (ρ g).val.trace = ψ ⟨D.trace.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ := fun g =>
    (htrS g).trans (DFunLike.congr_fun hψS ⟨D.trace.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩)
  have had : ∀ g, (adRep ρ).character g =
      χ ⟨D.trace.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra D.trace D.deck g⟩ := fun g =>
    (hadS g).trans (IsLocalization.lift_eq _ _)
  have hker : ∀ g : D.deck.ker, (ρ g.val).val.trace =
      χ ⟨D.trace.trace g.val, trace_mem_deckZeroSubalgebra_of_ker D.trace D.deck g.property⟩ :=
    fun g => (htr g.val).trans (DFunLike.congr_fun hcomp
      ⟨D.trace.trace g.val, trace_mem_deckZeroSubalgebra_of_ker D.trace D.deck g.property⟩)
  refine ⟨ψ, ψS, ρ, hcomp, hψS, hcomm, hpin, hunit, hss, htr, had, hker,
    fun ρ' hss' had' hker' => ?_⟩
  obtain ⟨-, htw, hkerEq⟩ :=
    deckZeroPoint_rep_comparison (R := R) D.trace D.deck χ hss hss' had had' hker hker'
  exact ⟨htw, hkerEq⟩

/-- **Puncture-filling descent and realization (`CyclicSweepFamily.descendRankTwoTrace` +
`VertexRealization` + `SquareRootDescent`):**
if a determinant-one `CyclicSweepFamily` is constant on fibers of a surjective group homomorphism
`proj : Γ →* W`, the descended rank-two trace `U` on `W` inherits `twiceDet = 2`, and every
algebraically closed char-0 point `χ` of `squareAlgebra (R := R) U.trace` lifts to a semisimple
`SL₂(k)` representation `ρ_W : W →* SL₂(k)` whose pullback `ρ_W ∘ proj` realizes the squared
order-zero sweep traces of `D.family` on `Γ`! -/
theorem descend_and_realize_of_fiber_constant {W k : Type*} [Group W]
    [Field k] [CharZero k] [IsAlgClosed k]
    (D : CyclicSweepDescentPackage R E Γ M)
    (proj : Γ →* W) (hsurj : Function.Surjective proj)
    (hinv : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ →
      (D.family.op g₁).coeff 0 = (D.family.op g₂).coeff 0)
    (χ :
      letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
      letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
      let U := CyclicSweepFamily.descendRankTwoTrace D.family.toCyclicSkeinTrace proj hsurj
        (fun g₁ g₂ h => Subtype.ext (hinv g₁ g₂ h))
      squareAlgebra (R := R) U.trace →+* k) :
    letI : CommRing D.family.CoeffAlgebra := D.coeffCommRing
    letI : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
    let U := CyclicSweepFamily.descendRankTwoTrace D.family.toCyclicSkeinTrace proj hsurj
      (fun g₁ g₂ h => Subtype.ext (hinv g₁ g₂ h))
    (∀ w, U.twiceDet w = 2) ∧
    ∃ (ψ : fullTraceAlgebra (R := R) U →+* k)
      (ρW : W →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp (Subalgebra.inclusion (squareAlgebra_le_fullTraceAlgebra U)).toRingHom = χ ∧
      (pinDenominators ψ).comap
        (Subalgebra.inclusion (squareAlgebra_le_fullTraceAlgebra U)).toRingHom =
        pinDenominators χ ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρW)).IsSemisimpleRepresentation ∧
      (∀ g, (ρW (proj g)).val.trace =
        ψ ⟨D.trace.trace g, by
          have h := CyclicSweepFamily.descendRankTwoTrace_apply
            D.family.toCyclicSkeinTrace proj hsurj
            (fun g₁ g₂ h => Subtype.ext (hinv g₁ g₂ h)) g
          change D.family.toCyclicSkeinTrace.trace g ∈ fullTraceAlgebra (R := R) U
          rw [← h]
          exact Algebra.subset_adjoin ⟨proj g, rfl⟩⟩) ∧
      (∀ g, (adRep (ρW.comp proj)).character g = χ (U.squareValue (R := R) (proj g))) := by
  let _ : CommRing D.family.CoeffAlgebra := D.coeffCommRing
  let _ : Algebra R D.family.CoeffAlgebra := Subalgebra.algebra _
  have hinv' : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ →
      D.family.toCyclicSkeinTrace.trace g₁ = D.family.toCyclicSkeinTrace.trace g₂ :=
    fun g₁ g₂ h => Subtype.ext (hinv g₁ g₂ h)
  let U := CyclicSweepFamily.descendRankTwoTrace D.family.toCyclicSkeinTrace proj hsurj hinv'
  have happly : ∀ g, U.trace (proj g) = D.trace.trace g :=
    CyclicSweepFamily.descendRankTwoTrace_apply D.family.toCyclicSkeinTrace proj hsurj hinv'
  have hdetU : ∀ w, U.twiceDet w = 2 := fun w => by
    obtain ⟨g, rfl⟩ := hsurj w
    change U.trace (proj g) ^ 2 - U.trace (proj g * proj g) = 2
    rw [← map_mul, happly g, happly (g * g)]
    exact D.twiceDet_eq_two g
  obtain ⟨ψ, ρW, hcomp, hpin, hss, htr, hsq⟩ :=
    exists_specialLinearRep_of_squareAlgebraPoint (R := R) U hdetU χ
  refine ⟨hdetU, ψ, ρW, hcomp, hpin, hss, fun g => ?_, fun g => ?_⟩
  · rw [htr (proj g)]
    congr 1
    exact Subtype.ext (happly g)
  · rw [adRep_character]
    exact hsq (proj g)

end CyclicSweepDescentPackage

end CyclicSweepAndDescent

end CharacterFiniteDescentCyclic

/-! ## Section 3: Mixed Digon, Mixed Projectors & Parallel Curvature/Passage Foams -/

section MixedDigonParallelFoams

section SphereAndDigonProjectors

/-- A normalized dotted-sphere triple `(cup, dot, cap)` satisfying `cup * dot * cap = 1`
(F l.2275–2281, 2319–2329). -/
structure SphereNormalization (k : Type*) [CommRing k] where
  /-- Scalar phase on the undotted cup. -/
  cup : k
  /-- Scalar phase on the dot. -/
  dot : k
  /-- Scalar phase on the undotted cap. -/
  cap : k
  /-- Normalized dotted-sphere pairing `cup * dot * cap = 1`. -/
  sphere : cup * dot * cap = 1

namespace SphereNormalization

variable {k : Type*} [CommRing k]

/-- The canonical unit sphere normalization `(1, 1, 1)`. -/
def canonical : SphereNormalization k := ⟨1, 1, 1, by norm_num⟩

/-- Transposing a sphere normalization swaps `cup` and `cap`, matching foam duality
`dualMap_digonProj` (F l.2371–2392). -/
def transpose (N : SphereNormalization k) : SphereNormalization k :=
  ⟨N.cap, N.dot, N.cup, by calc N.cap * N.dot * N.cup = N.cup * N.dot * N.cap := by ring
                               _ = 1 := N.sphere⟩

theorem transpose_transpose (N : SphereNormalization k) : N.transpose.transpose = N := by
  cases N; rfl

/-- Gauge-rescaling a sphere normalization by two units `u, v : kˣ` leaves the sphere pairing
normalized to `1`. -/
def scale (N : SphereNormalization k) (u v : kˣ) : SphereNormalization k :=
  ⟨(u : k) * N.cup, ((u⁻¹ : kˣ) : k) * (v : k) * N.dot, ((v⁻¹ : kˣ) : k) * N.cap, by
    have hu : (u : k) * ((u⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv : (v : k) * ((v⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (u : k) * N.cup * (((u⁻¹ : kˣ) : k) * (v : k) * N.dot) * (((v⁻¹ : kˣ) : k) * N.cap)
        = ((u : k) * ((u⁻¹ : kˣ) : k)) * ((v : k) * ((v⁻¹ : kˣ) : k)) *
            (N.cup * N.dot * N.cap) := by ring
      _ = 1 := by rw [hu, hv, N.sphere, one_mul, one_mul]⟩

end SphereNormalization

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- Bundled mixed-digon projector package on a foam object `X : FoamCat P k C` with a chosen
`SphereNormalization k`, unifying `MixedProjector` and `MixedDigon` (F l.2273–2335). -/
structure MixedDigonProjectorPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    {C : Type} (X : FoamCat P k C) where
  /-- The dotted-sphere normalization `(cup, dot, cap)`. -/
  norm : SphereNormalization k

namespace MixedDigonProjectorPackage

/-- Positive-shift inclusion `X.shiftBy 1 ⟶ X.circleObject`. -/
abbrev inclPos {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.shiftBy 1 ⟶ X.circleObject := digonInclPos X M.norm.cup

/-- Positive-shift projection `X.circleObject ⟶ X.shiftBy 1`. -/
abbrev projMapPos {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.circleObject ⟶ X.shiftBy 1 := digonProjMapPos X M.norm.dot M.norm.cap

/-- Negative-shift inclusion `X.shiftBy (-1) ⟶ X.circleObject`. -/
abbrev inclNeg {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.shiftBy (-1) ⟶ X.circleObject := digonInclNeg X M.norm.cup M.norm.dot

/-- Negative-shift projection `X.circleObject ⟶ X.shiftBy (-1)`. -/
abbrev projMapNeg {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.circleObject ⟶ X.shiftBy (-1) := digonProjMapNeg X M.norm.cap

/-- Positive-shift digon idempotent projector on `X.circleObject`. -/
abbrev pPos {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.circleObject ⟶ X.circleObject := digonProjPos X M.norm.cup M.norm.dot M.norm.cap

/-- Negative-shift digon idempotent projector on `X.circleObject`. -/
abbrev pNeg {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.circleObject ⟶ X.circleObject := digonProjNeg X M.norm.cup M.norm.dot M.norm.cap

/-- Sign involution `pPos - pNeg` on `X.circleObject`. -/
abbrev involution {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    X.circleObject ⟶ X.circleObject := digonSignInvolution X M.norm.cup M.norm.dot M.norm.cap

/-- Categorical binary bicone realizing `X.circleObject` as `X.shiftBy 1 ⊕ X.shiftBy (-1)`. -/
def bicone {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    BinaryBicone (X.shiftBy 1) (X.shiftBy (-1)) :=
  digonBicone X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere

/-- Bilimit witness for `M.bicone`. -/
def biconeIsBilimit {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    M.bicone.IsBilimit := digonBiconeIsBilimit X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere

/-- Delooping isomorphism `(Mat_.embedding _).obj X.circleObject ≅ X.circlePair`. -/
def deloopingIso {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    (Mat_.embedding (FoamCat P k C)).obj X.circleObject ≅ X.circlePair :=
  digonDeloopingIso X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere

/-- **Complete orthogonal idempotent and involution algebra** (bridging `MixedProjector` and
`MixedDigon`): `pPos` and `pNeg` agree with the canonical dotted-sphere projectors, are
orthogonal idempotents summing to `𝟙 X.circleObject`, and `involution` squares to `𝟙`. -/
theorem projector_algebra {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X) :
    M.pPos = X.circleDotCap ≫ X.circleCup ∧
    M.pNeg = X.circleCap ≫ X.circleDotCup ∧
    M.pPos ≫ M.pPos = M.pPos ∧
    M.pNeg ≫ M.pNeg = M.pNeg ∧
    M.pPos ≫ M.pNeg = 0 ∧
    M.pNeg ≫ M.pPos = 0 ∧
    M.pPos + M.pNeg = 𝟙 X.circleObject ∧
    M.involution ≫ M.involution = 𝟙 X.circleObject :=
  ⟨(circle_projectors_of_sphere X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere).1,
   (circle_projectors_of_sphere X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere).2,
   digonProjPos_idem X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere,
   digonProjNeg_idem X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere,
   digonProjPos_neg X M.norm.cup M.norm.dot M.norm.cap,
   digonProjNeg_pos X M.norm.cup M.norm.dot M.norm.cap,
   digonProjPos_add_neg X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere,
   digonSignInvolution_sq X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere⟩

/-- **Normalization and gauge-rescaling invariance:** both digon projectors and the sign
involution depend only on `X`, not on the choice of `SphereNormalization k`. -/
theorem indep_of_norm {X : FoamCat P k C} (M₁ M₂ : MixedDigonProjectorPackage P k X) :
    M₁.pPos = M₂.pPos ∧ M₁.pNeg = M₂.pNeg ∧ M₁.involution = M₂.involution := by
  obtain ⟨hp, hn⟩ := digonProj_indep X M₁.norm.cup M₁.norm.dot M₁.norm.cap
    M₂.norm.cup M₂.norm.dot M₂.norm.cap M₁.norm.sphere M₂.norm.sphere
  exact ⟨hp, hn, by simp only [involution, digonSignInvolution, hp, hn]⟩

/-- When `2` is invertible in `k`, both digon projectors are reconstructed from `M.involution`. -/
theorem reconstruct_of_invertible_two [Invertible (2 : k)] {X : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) :
    M.pPos = ⅟(2 : k) • (𝟙 X.circleObject + M.involution) ∧
    M.pNeg = ⅟(2 : k) • (𝟙 X.circleObject - M.involution) :=
  digonProj_of_involution X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere

/-- **Disjoint-foam compression and projector commutation** (bridging `MixedProjector` and
`MixedDigon`): any foam `f : A ⟶ B` in a disjoint disk commutes with both digon projectors
(on either tensor side) AND compresses cleanly to `f ⊗ 𝟙 (X.shiftBy (±1))` with its exact
original coefficient. -/
theorem disjoint_passage_compression_and_commutation {X : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) {A B : FoamCat P k D} (f : A ⟶ B) :
    (tensor.map (𝟙 A) M.inclPos ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 B) M.projMapPos = tensor.map f (𝟙 (X.shiftBy 1))) ∧
    (tensor.map (𝟙 A) M.inclNeg ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 B) M.projMapNeg = tensor.map f (𝟙 (X.shiftBy (-1)))) ∧
    (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 B) M.pPos =
        tensor.map (𝟙 A) M.pPos ≫ tensor.map f (𝟙 X.circleObject)) ∧
    (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 B) M.pNeg =
        tensor.map (𝟙 A) M.pNeg ≫ tensor.map f (𝟙 X.circleObject)) ∧
    (tensor.map (𝟙 X.circleObject) f ≫ tensor.map M.pPos (𝟙 B) =
        tensor.map M.pPos (𝟙 A) ≫ tensor.map (𝟙 X.circleObject) f) ∧
    (tensor.map (𝟙 X.circleObject) f ≫ tensor.map M.pNeg (𝟙 B) =
        tensor.map M.pNeg (𝟙 A) ≫ tensor.map (𝟙 X.circleObject) f) := by
  obtain ⟨h1, h2⟩ := passage_beside_projected_circle f X M.norm.cup M.norm.dot M.norm.cap
    M.norm.sphere
  obtain ⟨h3, h4⟩ := tensor_comm_digonProjRight f X M.norm.cup M.norm.dot M.norm.cap
  obtain ⟨h5, h6⟩ := tensor_comm_digonProjLeft f X M.norm.cup M.norm.dot M.norm.cap
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Planar invariance of digon projectors** under `reglue`, `reindex`, arbitrary finite arc
recuts `WebRecut`, and circle subdivision (F l.2280–2335). -/
theorem planar_invariance {X Y : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) (θ : Equiv.Perm C) (keep : D ↪ C)
    (r : WebRecut X Y) :
    (((reglue θ).map M.pPos).val = (digonProjPos ((reglue θ).obj X)
        M.norm.cup M.norm.dot M.norm.cap).val) ∧
    (((reglue θ).map M.pNeg).val = (digonProjNeg ((reglue θ).obj X)
        M.norm.cup M.norm.dot M.norm.cap).val) ∧
    ((reindex keep).map M.pPos =
        digonProjPos ((reindex keep).obj X) M.norm.cup M.norm.dot M.norm.cap) ∧
    ((reindex keep).map M.pNeg =
        digonProjNeg ((reindex keep).obj X) M.norm.cup M.norm.dot M.norm.cap) ∧
    (r.circleRecut.iso.hom ≫ digonProjPos Y M.norm.cup M.norm.dot M.norm.cap =
        M.pPos ≫ r.circleRecut.iso.hom) ∧
    (r.circleRecut.iso.hom ≫ digonProjNeg Y M.norm.cup M.norm.dot M.norm.cap =
        M.pNeg ≫ r.circleRecut.iso.hom) := by
  obtain ⟨hr1, hr2⟩ := reglue_digonProj_val θ X M.norm.cup M.norm.dot M.norm.cap
  obtain ⟨hi1, hi2⟩ := reindex_digonProj keep X M.norm.cup M.norm.dot M.norm.cap
  obtain ⟨hw1, hw2⟩ := r.comm_digonProj M.norm.cup M.norm.dot M.norm.cap
  exact ⟨hr1, hr2, hi1, hi2, hw1, hw2⟩

/-- **Subdivision of the digon circle itself** preserves idempotence, orthogonality, completeness,
and intertwining of both digon projectors conjugated by `X.circleObject.subdivisionIso none`
(F l.2280–2335). -/
theorem circle_subdivision_invariance {X : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) :
    let e := X.circleObject.subdivisionIso none
    let qPos := e.inv ≫ M.pPos ≫ e.hom
    let qNeg := e.inv ≫ M.pNeg ≫ e.hom
    qPos ≫ qPos = qPos ∧ qNeg ≫ qNeg = qNeg ∧ qPos ≫ qNeg = 0 ∧ qNeg ≫ qPos = 0 ∧
      qPos + qNeg = 𝟙 (X.circleObject.subdivide none) ∧
      e.hom ≫ qPos = M.pPos ≫ e.hom ∧ e.hom ≫ qNeg = M.pNeg ≫ e.hom :=
  subdivide_circle_digonProj X M.norm.cup M.norm.dot M.norm.cap M.norm.sphere

/-- **Two-digon commuting reconnection system** (bridging `MixedDigon.outer_inner_digonProj_comm`,
`digonSwapIso_reconnection`, `digonMerge_unit_left`/`right`, and the abstract
`commuting_digon_reconnection` theorem in `CategoryTheory.End X.circleObject.circleObject`):
on two adjacent bare circles `X.circleObject.circleObject`, the outer and inner digon projectors
generate four pairwise orthogonal idempotents summing to `𝟙` and two complementary parity
reconnection idempotents preserved by `digonSwapIso X`, while `digonMerge X` satisfies both
Frobenius unit identities! -/
theorem twoDigon_reconnection_system {X : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) :
    let pPos : End X.circleObject.circleObject :=
      End.of (digonProjPos X.circleObject M.norm.cup M.norm.dot M.norm.cap)
    let pNeg : End X.circleObject.circleObject :=
      End.of (digonProjNeg X.circleObject M.norm.cup M.norm.dot M.norm.cap)
    let qPos : End X.circleObject.circleObject :=
      End.of (innerDigonProjPos X M.norm.cup M.norm.dot M.norm.cap)
    let qNeg : End X.circleObject.circleObject :=
      End.of (innerDigonProjNeg X M.norm.cup M.norm.dot M.norm.cap)
    (IsIdempotentElem (pPos * qPos) ∧ IsIdempotentElem (pPos * qNeg) ∧
      IsIdempotentElem (pNeg * qPos) ∧ IsIdempotentElem (pNeg * qNeg) ∧
      pPos * qPos + pPos * qNeg + pNeg * qPos + pNeg * qNeg = 1 ∧
      IsIdempotentElem (pPos * qPos + pNeg * qNeg) ∧
      IsIdempotentElem (pPos * qNeg + pNeg * qPos) ∧
      (pPos * qPos + pNeg * qNeg) * (pPos * qNeg + pNeg * qPos) = 0 ∧
      (pPos * qNeg + pNeg * qPos) * (pPos * qPos + pNeg * qNeg) = 0 ∧
      (pPos * qPos + pNeg * qNeg) + (pPos * qNeg + pNeg * qPos) = 1) ∧
    ((digonSwapIso X).hom ≫ (pPos.asHom ≫ qPos.asHom + pNeg.asHom ≫ qNeg.asHom) =
      (pPos.asHom ≫ qPos.asHom + pNeg.asHom ≫ qNeg.asHom) ≫ (digonSwapIso X).hom) ∧
    ((digonSwapIso X).hom ≫ (pPos.asHom ≫ qNeg.asHom + pNeg.asHom ≫ qPos.asHom) =
      (pPos.asHom ≫ qNeg.asHom + pNeg.asHom ≫ qPos.asHom) ≫ (digonSwapIso X).hom) ∧
    (X.circleObject.circleCup ≫ digonMerge X = 𝟙 (X.circleObject.shiftBy 1)) ∧
    (X.circleObject.circleCup ≫ (digonSwapIso X).hom ≫ digonMerge X =
      𝟙 (X.circleObject.shiftBy 1)) := by
  intro pPos pNeg qPos qNeg
  have hpPos : IsIdempotentElem pPos := End.ext
    (digonProjPos_idem X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere)
  have hpNeg : IsIdempotentElem pNeg := End.ext
    (digonProjNeg_idem X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere)
  have hpOrth₁ : pPos * pNeg = 0 := End.ext
    (digonProjNeg_pos X.circleObject M.norm.cup M.norm.dot M.norm.cap)
  have hpOrth₂ : pNeg * pPos = 0 := End.ext
    (digonProjPos_neg X.circleObject M.norm.cup M.norm.dot M.norm.cap)
  have hpSum : pPos + pNeg = 1 := End.ext
    (digonProjPos_add_neg X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere)
  have hqPos : IsIdempotentElem qPos := by
    apply End.ext
    change qPos.asHom ≫ qPos.asHom = qPos.asHom
    simp only [qPos, innerDigonProjPos, Category.assoc]
    rw [← Category.assoc (digonSwapIso X).hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc (digonProjPos _ _ _ _),
      digonProjPos_idem X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere]
  have hqNeg : IsIdempotentElem qNeg := by
    apply End.ext
    change qNeg.asHom ≫ qNeg.asHom = qNeg.asHom
    simp only [qNeg, innerDigonProjNeg, Category.assoc]
    rw [← Category.assoc (digonSwapIso X).hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc (digonProjNeg _ _ _ _),
      digonProjNeg_idem X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere]
  have hqOrth₁ : qPos * qNeg = 0 := by
    apply End.ext
    change qNeg.asHom ≫ qPos.asHom = 0
    simp only [qPos, qNeg, innerDigonProjPos, innerDigonProjNeg, Category.assoc]
    rw [← Category.assoc (digonSwapIso X).hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc (digonProjNeg _ _ _ _),
      digonProjNeg_pos X.circleObject M.norm.cup M.norm.dot M.norm.cap, zero_comp, comp_zero]
  have hqOrth₂ : qNeg * qPos = 0 := by
    apply End.ext
    change qPos.asHom ≫ qNeg.asHom = 0
    simp only [qPos, qNeg, innerDigonProjPos, innerDigonProjNeg, Category.assoc]
    rw [← Category.assoc (digonSwapIso X).hom, Iso.hom_inv_id, Category.id_comp,
      ← Category.assoc (digonProjPos _ _ _ _),
      digonProjPos_neg X.circleObject M.norm.cup M.norm.dot M.norm.cap, zero_comp, comp_zero]
  have hqSum : qPos + qNeg = 1 := by
    apply End.ext
    change (digonSwapIso X).inv ≫ pPos.asHom ≫ (digonSwapIso X).hom +
      (digonSwapIso X).inv ≫ pNeg.asHom ≫ (digonSwapIso X).hom = 𝟙 X.circleObject.circleObject
    have hsumP : pPos.asHom + pNeg.asHom = 𝟙 X.circleObject.circleObject :=
      digonProjPos_add_neg X.circleObject M.norm.cup M.norm.dot M.norm.cap M.norm.sphere
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, hsumP, Category.id_comp, Iso.inv_hom_id]
  have hcomm : Commute pPos qPos := End.ext
    (outer_inner_digonProj_comm X M.norm.cup M.norm.dot M.norm.cap
      M.norm.cup M.norm.dot M.norm.cap M.norm.sphere M.norm.sphere).symm
  obtain ⟨-, -, hs1, hs2⟩ := digonSwapIso_reconnection X M.norm.cup M.norm.dot M.norm.cap
    M.norm.sphere
  exact ⟨commuting_digon_reconnection hpPos hpNeg hpOrth₁ hpOrth₂ hpSum
      hqPos hqNeg hqOrth₁ hqOrth₂ hqSum hcomm,
    hs1, hs2, digonMerge_unit_left X, digonMerge_unit_right X⟩

end MixedDigonProjectorPackage

end SphereAndDigonProjectors

section ParallelCurvatureAndPassage

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C : Type}

/-- **Curvature square of `parallelMatrix` equals the degree-forgotten `portPotential`**
(bridging `ParallelCurvature` and `ParallelPassage`, F l.1641–1661):
in `Mat_ (SupportedCat P k Bool)`, squaring either signed parallel crossing matrix
`parallelMatrix negative z` produces a diagonal matrix whose `(b, b)` entry is
`forgetDegree.map (portPotential (parallelResolution b) (fun _ => 0) (fun _ => z))`. -/
theorem parallelMatrix_sq_eq_portPotential (negative : Bool) (z : k) :
    (parallelMatrix (P := P) negative z ≫ parallelMatrix negative z) false false =
      forgetDegree.map
        (portPotential (parallelResolution (P := P) (k := k) false)
          (fun _ => (0 : k)) (fun _ => z)) ∧
    (parallelMatrix (P := P) negative z ≫ parallelMatrix negative z) true true =
      forgetDegree.map
        (portPotential (parallelResolution (P := P) (k := k) true)
          (fun _ => (0 : k)) (fun _ => z)) ∧
    (parallelMatrix (P := P) negative z ≫ parallelMatrix negative z) false true = 0 ∧
    (parallelMatrix (P := P) negative z ≫ parallelMatrix negative z) true false = 0 := by
  have hcurvF : ((-z) • parallelSaddleEntry (P := P) false) ≫ parallelSaddleEntry true =
      forgetDegree.map (portPotential (parallelResolution (P := P) (k := k) false)
        (fun _ => (0 : k)) (fun _ => z)) := by
    have h0 := parallelDoubleSaddle_curvature (P := P) false z (0 : k)
    rw [zero_sub] at h0
    rw [← h0, Functor.map_smul, Linear.smul_comp]; rfl
  have hcurvT : ((-z) • parallelSaddleEntry (P := P) true) ≫ parallelSaddleEntry false =
      forgetDegree.map (portPotential (parallelResolution (P := P) (k := k) true)
        (fun _ => (0 : k)) (fun _ => z)) := by
    have h0 := parallelDoubleSaddle_curvature (P := P) true z (0 : k)
    rw [zero_sub] at h0
    rw [← h0, Functor.map_smul, Linear.smul_comp]; rfl
  cases negative <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [parallel_comp_apply] <;>
    simp only [parallelMatrix, comp_zero, zero_comp, add_zero, zero_add]
  · exact hcurvF
  · rwa [Linear.comp_smul, ← Linear.smul_comp]
  · rwa [Linear.comp_smul, ← Linear.smul_comp]
  · exact hcurvT

/-- **Invertible passage isomorphism for unit weight difference `z : kˣ`:**
packages `parallelCleared (z : k)` and `parallelPassageDiag (↑z⁻¹ : k) (-1)` into a categorical
isomorphism `parallelFamily ≅ parallelFamily` in `Mat_ (SupportedCat P k Bool)` intertwining the
two crossing signs (F l.1734–1745). -/
def parallelUnitPassageIso (z : kˣ) :
    parallelFamily (P := P) (k := k) ≅ parallelFamily where
  hom := parallelCleared (z : k)
  inv := parallelPassageDiag ((z⁻¹ : kˣ) : k) (-1)
  hom_inv_id := by
    apply Mat_.hom_ext; intro i j; rw [parallel_comp_apply]
    cases i <;> cases j
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_add, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, smul_smul, Mat_.id_apply_self]
      rw [mul_comm ((z⁻¹ : kˣ) : k) (z : k), ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_smul]
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_comp, add_zero]
      exact (Mat_.id_apply_of_ne (parallelFamily (P := P) (k := k)) false true
        Bool.false_ne_true).symm
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_comp, add_zero]
      exact (Mat_.id_apply_of_ne (parallelFamily (P := P) (k := k)) true false
        Bool.false_ne_true.symm).symm
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, add_zero, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, smul_smul, mul_neg, neg_neg, mul_one,
        one_smul, Mat_.id_apply_self]
  inv_hom_id := by
    apply Mat_.hom_ext; intro i j; rw [parallel_comp_apply]
    cases i <;> cases j
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_add, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, smul_smul, Mat_.id_apply_self]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_comp, add_zero]
      exact (Mat_.id_apply_of_ne (parallelFamily (P := P) (k := k)) false true
        Bool.false_ne_true).symm
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, zero_comp, add_zero]
      exact (Mat_.id_apply_of_ne (parallelFamily (P := P) (k := k)) true false
        Bool.false_ne_true.symm).symm
    · simp only [parallelCleared, parallelPassageDiag, comp_zero, add_zero, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, smul_smul, mul_neg, neg_neg, mul_one,
        one_smul, Mat_.id_apply_self]

/-- Both directions of `parallelUnitPassageIso z` intertwine the positive and negative parallel
crossing matrices. -/
theorem parallelUnitPassageIso_intertwines (z : kˣ) :
    parallelMatrix (P := P) false (z : k) ≫ (parallelUnitPassageIso z).hom =
      (parallelUnitPassageIso z).hom ≫ parallelMatrix true (z : k) ∧
    parallelMatrix (P := P) true (z : k) ≫ (parallelUnitPassageIso z).inv =
      (parallelUnitPassageIso z).inv ≫ parallelMatrix false (z : k) := by
  have h1 : parallelMatrix (P := P) false (z : k) ≫ (parallelUnitPassageIso z).hom =
      (parallelUnitPassageIso z).hom ≫ parallelMatrix true (z : k) :=
    (parallel_passage (P := P) (z : k)).1
  refine ⟨h1, ?_⟩
  calc parallelMatrix (P := P) true (z : k) ≫ (parallelUnitPassageIso z).inv
      = (parallelUnitPassageIso z).inv ≫
          ((parallelUnitPassageIso z).hom ≫ parallelMatrix true (z : k)) ≫
          (parallelUnitPassageIso z).inv := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    _ = (parallelUnitPassageIso z).inv ≫
          (parallelMatrix false (z : k) ≫ (parallelUnitPassageIso z).hom) ≫
          (parallelUnitPassageIso z).inv := by rw [← h1]
    _ = (parallelUnitPassageIso z).inv ≫ parallelMatrix false (z : k) := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Bundled parallel curved crossing & passage package beside a mixed digon**
(unifying `ParallelCurvature`, `ParallelPassage`, `MixedProjector`, and `MixedDigon`):
holds for arbitrary weight parameters `wLeft wRight z : k` and an arbitrary sphere normalization. -/
structure ParallelCurvedCrossingPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    {C : Type} (X : FoamCat P k C) where
  /-- Crossing sign (`false` = positive, `true` = negative). -/
  negative : Bool
  /-- Left incoming shaded port weight. -/
  wLeft : k
  /-- Right outgoing shaded port weight. -/
  wRight : k
  /-- Passage weight difference `z`. -/
  z : k
  /-- Mixed-digon projector package on the disjoint disk `X`. -/
  digon : MixedDigonProjectorPackage P k X

namespace ParallelCurvedCrossingPackage

/-- **Unified parallel crossing + passage + digon compression theorem:**
simultaneously packages:
1. the homogeneous `portPotential` weighted-square identities for `parallelDifferential` and
   `parallelPerturbation` (`ParallelCurvature`),
2. the diagonal `portPotential` square of `parallelMatrix` and its entry identification
   (`ParallelCurvature` + `ParallelPassage`),
3. disjoint compression of `parallelDifferential` and `parallelPerturbation` onto both shifted
   digon summands (`MixedProjector` + `ParallelCurvature`),
4. commutation and projected-summand intertwining of `parallelMatrix`, `parallelCleared`,
   `parallelIncreasing`, plus their `z`-scaled round trip and `z = 0` complementary degeneration
   inside each projected summand (`ParallelPassage` + `MixedDigon`). -/
theorem curvature_passage_digon_compatibility {X : FoamCat P k C}
    (CP : ParallelCurvedCrossingPackage P k X) :
    let d := parallelDifferential (P := P) (k := k) CP.negative
    let α := parallelPerturbation (P := P) CP.negative CP.wLeft CP.wRight
    let F := SupportedCat.tensor (P := P) (k := k) (C₁ := Bool) (C₂ := C)
    let M : Mat_ (SupportedCat P k C) := (Mat_.embedding _).obj (forgetDegree.obj X.circleObject)
    let pPos : M ⟶ M := (Mat_.embedding _).map (forgetDegree.map CP.digon.pPos)
    let pNeg : M ⟶ M := (Mat_.embedding _).map (forgetDegree.map CP.digon.pNeg)
    -- (1) Homogeneous portPotential weighted square
    (d ≫ α = portPotential (parallelSource CP.negative) (fun _ => CP.wRight) (fun _ => CP.wLeft) ∧
      α ≫ shiftMap 2 d =
        portPotential (parallelTarget CP.negative) (fun _ => CP.wRight) (fun _ => CP.wLeft)) ∧
    -- (2) Disjoint digon compression of d and α onto both shifted summands
    (tensor.map (𝟙 (parallelSource CP.negative)) CP.digon.inclPos ≫
        tensor.map d (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (parallelTarget CP.negative)) CP.digon.projMapPos =
      tensor.map d (𝟙 (X.shiftBy 1))) ∧
    (tensor.map (𝟙 (parallelTarget CP.negative)) CP.digon.inclNeg ≫
        tensor.map α (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (shiftObj (parallelSource CP.negative) 2)) CP.digon.projMapNeg =
      tensor.map α (𝟙 (X.shiftBy (-1)))) ∧
    -- (3) Commutation of d and α with both digon projectors
    (tensor.map d (𝟙 X.circleObject) ≫ tensor.map (𝟙 (parallelTarget CP.negative)) CP.digon.pPos =
      tensor.map (𝟙 (parallelSource CP.negative)) CP.digon.pPos ≫
        tensor.map d (𝟙 X.circleObject)) ∧
    (tensor.map α (𝟙 X.circleObject) ≫
        tensor.map (𝟙 (shiftObj (parallelSource CP.negative) 2)) CP.digon.pNeg =
      tensor.map (𝟙 (parallelTarget CP.negative)) CP.digon.pNeg ≫
        tensor.map α (𝟙 X.circleObject)) ∧
    -- (4) Projected-summand passage intertwining, round trip, and coincidence degeneration
    (F.matMap (parallelMatrix (P := P) false CP.z) pPos ≫
        F.matMap (parallelCleared CP.z) pPos =
      F.matMap (parallelCleared CP.z) pPos ≫ F.matMap (parallelMatrix true CP.z) pPos) ∧
    (F.matMap (parallelMatrix (P := P) true CP.z) pNeg ≫
        F.matMap (parallelIncreasing CP.z) pNeg =
      F.matMap (parallelIncreasing CP.z) pNeg ≫ F.matMap (parallelMatrix false CP.z) pNeg) ∧
    (F.matMap (parallelCleared (P := P) CP.z) pPos ≫
        F.matMap (parallelIncreasing CP.z) pPos =
      F.matMap (parallelPassageDiag CP.z CP.z) pPos) ∧
    (F.matMap (parallelIncreasing (P := P) CP.z) pNeg ≫
        F.matMap (parallelCleared CP.z) pNeg =
      F.matMap (parallelPassageDiag CP.z CP.z) pNeg) ∧
    (parallelCleared (P := P) (0 : k) false false = 0 ∧
      parallelCleared (P := P) (0 : k) true true = (-1 : k) • 𝟙 _ ∧
      parallelIncreasing (P := P) (0 : k) false false = 𝟙 _ ∧
      parallelIncreasing (P := P) (0 : k) true true = 0) := by
  intro d α F M pPos pNeg
  have hsq := parallel_weightedSquare (P := P) CP.negative CP.wLeft CP.wRight
  have hd_comp := (CP.digon.disjoint_passage_compression_and_commutation d).1
  have hα_comp := (CP.digon.disjoint_passage_compression_and_commutation α).2.1
  obtain ⟨hcd1, -, -, hcd4⟩ := parallel_crossing_comm_digonProj CP.negative CP.wLeft CP.wRight X
    CP.digon.norm.cup CP.digon.norm.dot CP.digon.norm.cap
  obtain ⟨-, -, -, hpp1, hpp2⟩ := parallel_passage_comm_digonProj (P := P) CP.z X
    CP.digon.norm.cup CP.digon.norm.dot CP.digon.norm.cap CP.digon.norm.sphere
  obtain ⟨hrt1, hrt2⟩ := parallel_passage_roundTrip (P := P) CP.z
  have hpPos : pPos ≫ pPos = pPos := by
    simp only [pPos, ← Functor.map_comp,
      digonProjPos_idem X CP.digon.norm.cup CP.digon.norm.dot CP.digon.norm.cap
        CP.digon.norm.sphere]
  have hpNeg : pNeg ≫ pNeg = pNeg := by
    simp only [pNeg, ← Functor.map_comp,
      digonProjNeg_idem X CP.digon.norm.cup CP.digon.norm.dot CP.digon.norm.cap
        CP.digon.norm.sphere]
  refine ⟨hsq, hd_comp, hα_comp, hcd1, hcd4, hpp1, hpp2, ?_, ?_, parallel_passage_at_zero⟩
  · simp only [← Pairing.matMap_comp, hrt1, hpPos]
  · simp only [← Pairing.matMap_comp, hrt2, hpNeg]

end ParallelCurvedCrossingPackage

end ParallelCurvatureAndPassage

section DiagramContextAndRedLift

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D : Type}

/-- Bundled one-hole `DiagramContext` digon-cone splitting package (unifying `MixedDigon` and
`MixedProjector`, F l.2280–2335). -/
structure DiagramContextDigonPackage (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (C D : Type) where
  /-- Source one-hole diagram context. -/
  H₁ : DiagramContext P k C D
  /-- Target one-hole diagram context. -/
  H₂ : DiagramContext P k C D
  /-- Source inner disk object. -/
  X : FoamCat P k C
  /-- Target inner disk object. -/
  Y : FoamCat P k C
  /-- Chosen dotted-sphere normalization. -/
  norm : SphereNormalization k
  /-- Chain map between the two plugged bare-circle complexes. -/
  φ : (H₁.plug (.flat X.circleObject)).complex ⟶ (H₂.plug (.flat Y.circleObject)).complex
  /-- Commutation of `φ` with the placed positive digon projector. -/
  commPos :
    H₁.map (X := .flat X.circleObject) (Y := .flat X.circleObject)
        (Cx.singleMap (digonProjPos X norm.cup norm.dot norm.cap) 0) ≫ φ =
      φ ≫ H₂.map (X := .flat Y.circleObject) (Y := .flat Y.circleObject)
        (Cx.singleMap (digonProjPos Y norm.cup norm.dot norm.cap) 0)

namespace DiagramContextDigonPackage

/-- Source complex digon splitting. -/
def splittingSource (DC : DiagramContextDigonPackage P k C D) :
    Cx.Splitting
      (DC.H₁.plug (.flat DC.X.circleObject)).complex
      (DC.H₁.plug (.flat (DC.X.shiftBy 1))).complex
      (DC.H₁.plug (.flat (DC.X.shiftBy (-1)))).complex :=
  DC.H₁.digonSplitting DC.X DC.norm.cup DC.norm.dot DC.norm.cap DC.norm.sphere

/-- Target complex digon splitting. -/
def splittingTarget (DC : DiagramContextDigonPackage P k C D) :
    Cx.Splitting
      (DC.H₂.plug (.flat DC.Y.circleObject)).complex
      (DC.H₂.plug (.flat (DC.Y.shiftBy 1))).complex
      (DC.H₂.plug (.flat (DC.Y.shiftBy (-1)))).complex :=
  DC.H₂.digonSplitting DC.Y DC.norm.cup DC.norm.dot DC.norm.cap DC.norm.sphere

/-- Positive-shift summand of `DC.φ`. -/
def φPos (DC : DiagramContextDigonPackage P k C D) :=
  DC.splittingSource.mapPos DC.splittingTarget DC.φ

/-- Negative-shift summand of `DC.φ`. -/
def φNeg (DC : DiagramContextDigonPackage P k C D) :=
  DC.splittingSource.mapNeg DC.splittingTarget DC.φ

/-- Mapping-cone splitting isomorphism `Cx.cone DC.φ ≅ Cx.cone DC.φPos ⊕ Cx.cone DC.φNeg`. -/
def coneIso (DC : DiagramContextDigonPackage P k C D) :
    Cx.cone DC.φ ≅ Cx.directSum (Cx.cone DC.φPos) (Cx.cone DC.φNeg) :=
  DiagramContext.digonConeSplitIso DC.H₁ DC.H₂ DC.X DC.Y
    DC.norm.cup DC.norm.dot DC.norm.cap DC.norm.sphere DC.φ DC.commPos

/-- **Complete cone-triangle splitting and contractibility equivalence:**
1. `DC.φ` automatically commutes with BOTH placed digon projectors `pPos` and `pNeg`,
2. `DC.coneIso` intertwines all three morphisms of the mapping-cone exact triangle,
3. `Cx.cone DC.φ` is contractible iff both shifted summand cones `Cx.cone DC.φPos` and
   `Cx.cone DC.φNeg` are contractible,
4. the placed digon projectors are independent of `DC.norm`. -/
theorem cone_splitting_and_contractibility (DC : DiagramContextDigonPackage P k C D)
    (N' : SphereNormalization k) :
    (DC.splittingSource.pPos ≫ DC.φ = DC.φ ≫ DC.splittingTarget.pPos) ∧
    (DC.splittingSource.pNeg ≫ DC.φ = DC.φ ≫ DC.splittingTarget.pNeg) ∧
    (DC.splittingSource.iso.hom ≫ Cx.directSumMap DC.φPos DC.φNeg =
      DC.φ ≫ DC.splittingTarget.iso.hom) ∧
    (DC.splittingTarget.iso.hom ≫ Cx.directSumMap (Cx.coneInr DC.φPos) (Cx.coneInr DC.φNeg) =
      Cx.coneInr DC.φ ≫ DC.coneIso.hom) ∧
    (DC.coneIso.hom ≫ Cx.directSumMap (Cx.coneFst DC.φPos) (Cx.coneFst DC.φNeg) =
      Cx.coneFst DC.φ ≫ (DC.splittingSource.hShift 1).iso.hom) ∧
    (Cx.Contractible (Cx.cone DC.φ) ↔
      Cx.Contractible (Cx.cone DC.φPos) ∧ Cx.Contractible (Cx.cone DC.φNeg)) ∧
    ((DC.H₁.digonSplitting DC.X N'.cup N'.dot N'.cap N'.sphere).pPos = DC.splittingSource.pPos ∧
      (DC.H₁.digonSplitting DC.X N'.cup N'.dot N'.cap N'.sphere).pNeg =
        DC.splittingSource.pNeg) := by
  have hcommP : DC.splittingSource.pPos ≫ DC.φ = DC.φ ≫ DC.splittingTarget.pPos := by
    dsimp only [splittingSource, splittingTarget]
    rw [(DC.H₁.digonSplitting_projectors DC.X DC.norm.cup DC.norm.dot DC.norm.cap
          DC.norm.sphere).1,
      (DC.H₂.digonSplitting_projectors DC.Y DC.norm.cup DC.norm.dot DC.norm.cap
          DC.norm.sphere).1]
    exact DC.commPos
  have hcommN : DC.splittingSource.pNeg ≫ DC.φ = DC.φ ≫ DC.splittingTarget.pNeg :=
    Cx.Splitting.comm_pNeg_of_comm_pPos DC.splittingSource DC.splittingTarget DC.φ hcommP
  obtain ⟨ht0, ht1, ht2⟩ := Cx.coneSplitIso_triangle DC.splittingSource DC.splittingTarget DC.φ
    hcommP
  have hcon := Cx.cone_contractible_iff DC.splittingSource DC.splittingTarget DC.φ hcommP
  obtain ⟨hi1, hi2⟩ := digonProj_indep DC.X N'.cup N'.dot N'.cap
    DC.norm.cup DC.norm.dot DC.norm.cap N'.sphere DC.norm.sphere
  refine ⟨hcommP, hcommN, ht0, ht1, ht2, hcon, ?_, ?_⟩
  · dsimp only [splittingSource]
    rw [(DC.H₁.digonSplitting_projectors DC.X N'.cup N'.dot N'.cap N'.sphere).1,
      (DC.H₁.digonSplitting_projectors DC.X DC.norm.cup DC.norm.dot DC.norm.cap
          DC.norm.sphere).1,
      hi1]
  · dsimp only [splittingSource]
    rw [(DC.H₁.digonSplitting_projectors DC.X N'.cup N'.dot N'.cap N'.sphere).2,
      (DC.H₁.digonSplitting_projectors DC.X DC.norm.cup DC.norm.dot DC.norm.cap
          DC.norm.sphere).2,
      hi2]

end DiagramContextDigonPackage

/-- **Unique additive red-homology lift homomorphism** under `[Invertible (2 : k)]`
(extending `MixedDigon`'s `HomologyLiftTransfer` section, F l.2371–2392):
maps every blue homology class `b : H` to its unique red correction `r` with `b + (r + r) = 0`. -/
def redHomologyLift (k : Type*) [CommRing k] [Invertible (2 : k)]
    {H : Type*} [AddCommGroup H] [Module k H] : H →+ H where
  toFun b := Classical.choose (red_correction_existsUnique k b)
  map_zero' := by
    have h0 := (Classical.choose_spec (red_correction_existsUnique k (0 : H))).1
    exact ((Classical.choose_spec (red_correction_existsUnique k (0 : H))).2 0 (by simp)).symm
  map_add' b₁ b₂ := by
    have h1 := (Classical.choose_spec (red_correction_existsUnique k b₁)).1
    have h2 := (Classical.choose_spec (red_correction_existsUnique k b₂)).1
    have h12 := (Classical.choose_spec (red_correction_existsUnique k (b₁ + b₂))).1
    exact (red_reconnection_transfer k b₁ b₂ _ _ _ (0 : H) h1 h2 h12).1

/-- Defining balance equation `b + 2 r = 0` and uniqueness of `redHomologyLift`. -/
theorem redHomologyLift_spec (k : Type*) [CommRing k] [Invertible (2 : k)]
    {H : Type*} [AddCommGroup H] [Module k H] (b : H) :
    b + (redHomologyLift k b + redHomologyLift k b) = 0 :=
  (Classical.choose_spec (red_correction_existsUnique k b)).1

theorem redHomologyLift_unique (k : Type*) [CommRing k] [Invertible (2 : k)]
    {H : Type*} [AddCommGroup H] [Module k H] (b r : H) (hr : b + (r + r) = 0) :
    r = redHomologyLift k b :=
  (Classical.choose_spec (red_correction_existsUnique k b)).2 r hr

/-- Reorientation, full reversal, and reconnection-exchange laws for `redHomologyLift`. -/
theorem redHomologyLift_laws (k : Type*) [CommRing k] [Invertible (2 : k)]
    {H : Type*} [AddCommGroup H] [Module k H] (b c b₁ b₂ δ : H) :
    redHomologyLift k (b - (c + c)) = redHomologyLift k b + c ∧
    redHomologyLift k (-b) = -redHomologyLift k b ∧
    redHomologyLift k (b₁ + b₂) = redHomologyLift k b₁ + redHomologyLift k b₂ ∧
    redHomologyLift k (b₁ - (δ + δ)) + redHomologyLift k (b₂ + (δ + δ)) =
      redHomologyLift k (b₁ + b₂) := by
  have hreor : redHomologyLift k (b - (c + c)) = redHomologyLift k b + c :=
    red_reorientation_transfer k b c _ _ (redHomologyLift_spec k b)
      (redHomologyLift_spec k (b - (c + c)))
  have hneg : redHomologyLift k (-b) = -redHomologyLift k b :=
    red_full_reversal_transfer k b _ _ (redHomologyLift_spec k b)
      (redHomologyLift_spec k (-b))
  have hadd : redHomologyLift k (b₁ + b₂) = redHomologyLift k b₁ + redHomologyLift k b₂ :=
    map_add (redHomologyLift k) b₁ b₂
  refine ⟨hreor, hneg, hadd, ?_⟩
  have h1 := red_reconnection_transfer k b₁ b₂ (redHomologyLift k b₁) (redHomologyLift k b₂)
    (redHomologyLift k (b₁ + b₂)) δ (redHomologyLift_spec k b₁) (redHomologyLift_spec k b₂)
    (redHomologyLift_spec k (b₁ + b₂))
  have hl1 : redHomologyLift k (b₁ - (δ + δ)) = redHomologyLift k b₁ + δ :=
    (redHomologyLift_unique k (b₁ - (δ + δ)) (redHomologyLift k b₁ + δ) h1.2.1).symm
  have hl2 : redHomologyLift k (b₂ + (δ + δ)) = redHomologyLift k b₂ - δ :=
    (redHomologyLift_unique k (b₂ + (δ + δ)) (redHomologyLift k b₂ - δ) h1.2.2).symm
  rw [hl1, hl2, hadd]
  abel

end DiagramContextAndRedLift

end MixedDigonParallelFoams

/-! ## Section 4: Signed Bends & Square-Zero Sheet Translations -/

section SignedBendsAndSheetTranslations

section SignedReflectionSewing

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C D E : Type}

/-- **Sewing commutes with negative-transpose reflection of parallel crossings**
(bridging `SignedBend.sew_negativeTranspose` with `ParallelCurvature.parallel_reflectedEntries`
and `parallel_reflectedSquare`, F l.1633–1661):
for any permutation `θ : Perm Bool` and embedding `keep : D ↪ Bool`, planar sewing commutes with
the negative-transpose reflection of both `parallelDifferential` and `parallelPerturbation` and
preserves both reflected `portPotential` square-block identities. -/
theorem sew_parallel_reflected_square (θ : Equiv.Perm Bool) (keep : D ↪ Bool)
    (negative : Bool) (wLeft wRight : k) :
    let sew := reglue (P := P) (k := k) θ ⋙ reindex keep
    let d := parallelDifferential (P := P) (k := k) negative
    let α := parallelPerturbation (P := P) negative wLeft wRight
    let outW := fun _ : Bool => wRight
    let inW := fun _ : Bool => wLeft
    (sew.map (-dualMap α) = -dualMap (sew.map α)) ∧
    ((-dualMap (sew.map α)) ≫ sew.map (dualMap d) =
      -dualMap (sew.map (portPotential (parallelSource negative) outW inW))) ∧
    (sew.map (dualMap (shiftMap 2 d)) ≫ (-dualMap (sew.map α)) =
      -dualMap (sew.map (portPotential (parallelTarget negative) outW inW))) ∧
    ((dualMap d).val = (parallelDifferential (P := P) (k := k) (!negative)).val) ∧
    ((-dualMap α).val = (parallelPerturbation (P := P) (!negative) wRight wLeft).val) := by
  intro sew d α outW inW
  obtain ⟨hlo, hhi⟩ := parallel_reflectedSquare (P := P) negative wLeft wRight
  obtain ⟨he1, he2⟩ := parallel_reflectedEntries (P := P) negative wLeft wRight
  have hnegα := sew_negativeTranspose θ keep α
  have hnegLo := sew_negativeTranspose θ keep
    (portPotential (parallelSource (P := P) (k := k) negative) outW inW)
  have hnegHi := sew_negativeTranspose θ keep
    (portPotential (parallelTarget (P := P) (k := k) negative) outW inW)
  refine ⟨hnegα, ?_, ?_, he1, he2⟩
  · rw [← hnegα, ← Functor.map_comp, hlo, hnegLo]
  · rw [← hnegα, ← Functor.map_comp, hhi, hnegHi]

/-- **Planar sewing preserves disjoint Morse interchange beside every digon map and projector**
(bridging `SignedBend.sew_disjointMorse`, `MixedProjector`, and `MixedDigon`, F l.1775–1780,
2280–2335, 2659–2663):
for any foam `f : U ⟶ V` and any bare-circle digon `X` with `SphereNormalization k`, sewing
preserves planar interchange of `f` with `inclPos`, `projMapPos`, `inclNeg`, `projMapNeg`,
`pPos`, `pNeg`, AND preserves the compressed summand identities! -/
theorem sew_disjointMorse_digon_interchange (θ : Equiv.Perm (C ⊕ D)) (keep : E ↪ C ⊕ D)
    {U V : FoamCat P k C} (f : U ⟶ V) {X : FoamCat P k D}
    (M : MixedDigonProjectorPackage P k X) :
    let sew := reglue (P := P) (k := k) θ ⋙ reindex keep
    (sew.map (tensor.map f (𝟙 (X.shiftBy 1)) ≫ tensor.map (𝟙 V) M.inclPos) =
      sew.map (tensor.map (𝟙 U) M.inclPos ≫ tensor.map f (𝟙 X.circleObject))) ∧
    (sew.map (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 V) M.projMapPos) =
      sew.map (tensor.map (𝟙 U) M.projMapPos ≫ tensor.map f (𝟙 (X.shiftBy 1)))) ∧
    (sew.map (tensor.map f (𝟙 (X.shiftBy (-1))) ≫ tensor.map (𝟙 V) M.inclNeg) =
      sew.map (tensor.map (𝟙 U) M.inclNeg ≫ tensor.map f (𝟙 X.circleObject))) ∧
    (sew.map (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 V) M.projMapNeg) =
      sew.map (tensor.map (𝟙 U) M.projMapNeg ≫ tensor.map f (𝟙 (X.shiftBy (-1))))) ∧
    (sew.map (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 V) M.pPos) =
      sew.map (tensor.map (𝟙 U) M.pPos ≫ tensor.map f (𝟙 X.circleObject))) ∧
    (sew.map (tensor.map f (𝟙 X.circleObject) ≫ tensor.map (𝟙 V) M.pNeg) =
      sew.map (tensor.map (𝟙 U) M.pNeg ≫ tensor.map f (𝟙 X.circleObject))) ∧
    (sew.map (tensor.map (𝟙 U) M.inclPos ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 V) M.projMapPos) =
      sew.map (tensor.map f (𝟙 (X.shiftBy 1)))) ∧
    (sew.map (tensor.map (𝟙 U) M.inclNeg ≫ tensor.map f (𝟙 X.circleObject) ≫
        tensor.map (𝟙 V) M.projMapNeg) =
      sew.map (tensor.map f (𝟙 (X.shiftBy (-1))))) := by
  intro sew
  obtain ⟨hc1, hc2, -, -, -, -⟩ := M.disjoint_passage_compression_and_commutation f
  exact ⟨sew_disjointMorse θ keep f M.inclPos,
    sew_disjointMorse θ keep f M.projMapPos,
    sew_disjointMorse θ keep f M.inclNeg,
    sew_disjointMorse θ keep f M.projMapNeg,
    sew_disjointMorse θ keep f M.pPos,
    sew_disjointMorse θ keep f M.pNeg,
    congrArg sew.map hc1,
    congrArg sew.map hc2⟩

/-- **Completed-grid cup/cap reread mate conservation and negative-transpose sewing**
(bridging `SignedBend.Grid.dual_cup_reread` with `SignedBend.sew_negativeTranspose`,
F l.1248–1255, 2675–2685):
changing the reference red outline from `r` to `r'` (preserving interior and dark-mark count)
preserves the adjoint matrix `(dualMap (cup ...)).val = (cap ...).val`, and sewing commutes with
the negative-transpose of the signed cup! -/
theorem grid_dual_cup_reread_and_sew (θ : Equiv.Perm C) (keep : D ↪ C)
    (blue : List Outline) (r r' : Red) (other : List Red) (p : Point) (X : FoamCat P k C)
    (same : ∀ q, r.outline.inside q = r'.outline.inside q)
    (marks : dark (other.map Red.outline) r.sample = dark (other.map Red.outline) r'.sample) :
    let sew := reglue (P := P) (k := k) θ ⋙ reindex keep
    (dualMap (cup ⟨blue, r :: other⟩ p X)).val =
      (cap ⟨blue, r' :: other⟩ p (dualObj X)).val ∧
    sew.map (-dualMap (cup ⟨blue, r :: other⟩ p X)) =
      -dualMap (sew.map (cup ⟨blue, r :: other⟩ p X)) :=
  ⟨dual_cup_reread blue r r' other p X same marks,
   sew_negativeTranspose θ keep (cup ⟨blue, r :: other⟩ p X)⟩

/-- **Duality swaps digon projectors, negates the sign involution, and swaps `Cx.Splitting`
summands compatibly with planar sewing** (bridging `SignedBend` and `MixedDigon`, F l.2371–2392). -/
theorem dual_digon_and_splitting_compatibility (θ : Equiv.Perm C) (keep : D ↪ C)
    {X : FoamCat P k C} (M : MixedDigonProjectorPackage P k X)
    (f : X.circleObject ⟶ X.circleObject)
    (hcomm : f ≫ M.pPos = M.pPos ≫ f)
    {K KPos KNeg : Cx (FoamCat P k C)} (S : Cx.Splitting K KPos KNeg) :
    let sew := reglue (P := P) (k := k) θ ⋙ reindex keep
    (dualMap M.pPos = digonProjNeg (dualObj X) M.norm.cup M.norm.dot M.norm.cap) ∧
    (dualMap M.pNeg = digonProjPos (dualObj X) M.norm.cup M.norm.dot M.norm.cap) ∧
    (dualMap M.involution = -digonSignInvolution (dualObj X) M.norm.cup M.norm.dot M.norm.cap) ∧
    ((-dualMap (sew.map f)) ≫ sew.map (digonProjNeg (dualObj X) M.norm.cup M.norm.dot M.norm.cap) =
      sew.map (digonProjNeg (dualObj X) M.norm.cup M.norm.dot M.norm.cap) ≫
        (-dualMap (sew.map f))) ∧
    ((dualSplitting S).pPos = dualChain S.pNeg ∧ (dualSplitting S).pNeg = dualChain S.pPos) := by
  intro sew
  obtain ⟨hd1, hd2, hd3⟩ := dualMap_digonProj_of_sphere X M.norm.cup M.norm.dot M.norm.cap
    M.norm.sphere
  obtain ⟨-, hs2⟩ := sew_negativeTranspose_comm_digonProj θ keep X M.norm.cup M.norm.dot M.norm.cap
    M.norm.sphere f hcomm
  refine ⟨hd1, hd2, hd3, hs2, ?_, ?_⟩
  · dsimp only [Cx.Splitting.pPos, Cx.Splitting.pNeg, dualSplitting, dualChain, dualCx]
    rw [← Cx.dualHom_comp]
  · dsimp only [Cx.Splitting.pPos, Cx.Splitting.pNeg, dualSplitting, dualChain, dualCx]
    rw [← Cx.dualHom_comp]

end SignedReflectionSewing

section SquareZeroSheetReduction

/-- A surjective square-zero reduction `r : A →+* B` between possibly noncommutative rings
(X l.8012–8014, 8081–8087). -/
structure SquareZeroReduction (A B : Type*) [Ring A] [Ring B] where
  /-- The reduction ring homomorphism. -/
  toRingHom : A →+* B
  /-- Surjectivity onto the reduced ring. -/
  surjective : Function.Surjective toRingHom
  /-- Square-zero kernel condition: every element in `ker toRingHom` squares to `0`. -/
  ker_sq_zero : ∀ x, toRingHom x = 0 → x * x = 0

namespace SquareZeroReduction

variable {A₀ A B : Type*} [Ring A₀] [Ring A] [Ring B]

/-- **Exact biconditional unit lifting across a square-zero reduction** (sharpening
`SheetTranslation.isUnit_of_squareZero_reduction`, X l.8012–8014). -/
theorem isUnit_iff (R : SquareZeroReduction A B) (a : A) :
    IsUnit a ↔ IsUnit (R.toRingHom a) :=
  ⟨fun h => h.map R.toRingHom,
   fun h => isUnit_of_squareZero_reduction R.toRingHom R.surjective R.ker_sq_zero h⟩

/-- **Unique central idempotent lifting and complementary-projector preservation**
(extending `SheetTranslation.map_sheetProjector_of_reduction`, X l.7997–8001, 8081–8087):
if `F : A₀ →+* A` maps an idempotent `p` to an element agreeing modulo `R` with a central
idempotent `q ∈ A`, then `F p = q`, `F (1 - p) = 1 - q`, and `F (p - (1 - p)) = q - (1 - q)`. -/
theorem map_central_idempotent_pair (R : SquareZeroReduction A B) (F : A₀ →+* A)
    {p : A₀} {q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hcentral : ∀ x, Commute q x) (hred : R.toRingHom (F p) = R.toRingHom q) :
    F p = q ∧ F (1 - p) = 1 - q ∧ F (p - (1 - p)) = q - (1 - q) := by
  have hpq : F p = q :=
    map_sheetProjector_of_reduction R.toRingHom R.ker_sq_zero F hp hq hcentral hred
  refine ⟨hpq, ?_, ?_⟩
  · rw [map_sub, map_one, hpq]
  · rw [map_sub, map_sub, map_one, hpq]

/-- Two idempotents in `A` that agree modulo `R`, with the second central, are strictly equal. -/
theorem eq_of_central_idempotent_reduction (R : SquareZeroReduction A B)
    {q₁ q₂ : A} (h₁ : IsIdempotentElem q₁) (h₂ : IsIdempotentElem q₂)
    (hcentral : ∀ x, Commute q₂ x) (hred : R.toRingHom q₁ = R.toRingHom q₂) :
    q₁ = q₂ :=
  map_sheetProjector_of_reduction R.toRingHom R.ker_sq_zero (RingHom.id A) h₁ h₂ hcentral hred

/-- **Commuting two-digon reconnection lifting across a square-zero reduction**
(bridging `SheetTranslation.map_sheetProjector_of_reduction` with
`MixedDigon.commuting_digon_reconnection`, X l.8081–8087, F l.2371–2392):
if `F : A₀ →+* A` maps two commuting complete orthogonal idempotent pairs `(pPos, pNeg)` and
`(qPos, qNeg)` so that `F pPos` and `F qPos` agree modulo `R` with central idempotents `pPos'`
and `qPos'` of `A`, then `F` maps all four individual projectors, all four joint projectors,
AND both parity-reconnection projectors onto their target central lifts! -/
theorem map_commuting_digon_reconnection (R : SquareZeroReduction A B) (F : A₀ →+* A)
    {pPos pNeg qPos qNeg : A₀}
    (hpPos : IsIdempotentElem pPos) (hpNeg : IsIdempotentElem pNeg)
    (hpOrth₁ : pPos * pNeg = 0) (hpOrth₂ : pNeg * pPos = 0) (hpSum : pPos + pNeg = 1)
    (hqPos : IsIdempotentElem qPos) (hqNeg : IsIdempotentElem qNeg)
    (hqOrth₁ : qPos * qNeg = 0) (hqOrth₂ : qNeg * qPos = 0) (hqSum : qPos + qNeg = 1)
    (hcomm : Commute pPos qPos)
    {pPos' pNeg' qPos' qNeg' : A}
    (hpPos' : IsIdempotentElem pPos') (hpSum' : pPos' + pNeg' = 1) (hpCent : ∀ x, Commute pPos' x)
    (hqPos' : IsIdempotentElem qPos') (hqSum' : qPos' + qNeg' = 1) (hqCent : ∀ x, Commute qPos' x)
    (hredP : R.toRingHom (F pPos) = R.toRingHom pPos')
    (hredQ : R.toRingHom (F qPos) = R.toRingHom qPos') :
    let ePP := pPos * qPos; let ePN := pPos * qNeg
    let eNP := pNeg * qPos; let eNN := pNeg * qNeg
    let ePP' := pPos' * qPos'; let ePN' := pPos' * qNeg'
    let eNP' := pNeg' * qPos'; let eNN' := pNeg' * qNeg'
    (F pPos = pPos' ∧ F pNeg = pNeg' ∧ F qPos = qPos' ∧ F qNeg = qNeg') ∧
    (F ePP = ePP' ∧ F ePN = ePN' ∧ F eNP = eNP' ∧ F eNN = eNN') ∧
    (F (ePP + eNN) = ePP' + eNN' ∧ F (ePN + eNP) = ePN' + eNP') ∧
    (IsIdempotentElem (ePP' + eNN') ∧ IsIdempotentElem (ePN' + eNP') ∧
      (ePP' + eNN') * (ePN' + eNP') = 0 ∧ (ePN' + eNP') * (ePP' + eNN') = 0 ∧
      (ePP' + eNN') + (ePN' + eNP') = 1) := by
  intro ePP ePN eNP eNN ePP' ePN' eNP' eNN'
  have hFp : F pPos = pPos' :=
    map_sheetProjector_of_reduction R.toRingHom R.ker_sq_zero F hpPos hpPos' hpCent hredP
  have hFq : F qPos = qPos' :=
    map_sheetProjector_of_reduction R.toRingHom R.ker_sq_zero F hqPos hqPos' hqCent hredQ
  have hpNegEq : pNeg = 1 - pPos := eq_sub_of_add_eq' hpSum
  have hqNegEq : qNeg = 1 - qPos := eq_sub_of_add_eq' hqSum
  have hpNegEq' : pNeg' = 1 - pPos' := eq_sub_of_add_eq' hpSum'
  have hqNegEq' : qNeg' = 1 - qPos' := eq_sub_of_add_eq' hqSum'
  have hFpn : F pNeg = pNeg' := by rw [hpNegEq, hpNegEq', map_sub, map_one, hFp]
  have hFqn : F qNeg = qNeg' := by rw [hqNegEq, hqNegEq', map_sub, map_one, hFq]
  have hFPP : F ePP = ePP' := by simp only [ePP, ePP', map_mul, hFp, hFq]
  have hFPN : F ePN = ePN' := by simp only [ePN, ePN', map_mul, hFp, hFqn]
  have hFNP : F eNP = eNP' := by simp only [eNP, eNP', map_mul, hFpn, hFq]
  have hFNN : F eNN = eNN' := by simp only [eNN, eNN', map_mul, hFpn, hFqn]
  obtain ⟨-, -, -, -, -, iEven, iOdd, o1, o2, htot⟩ :=
    commuting_digon_reconnection hpPos hpNeg hpOrth₁ hpOrth₂ hpSum
      hqPos hqNeg hqOrth₁ hqOrth₂ hqSum hcomm
  have hFeven : F (ePP + eNN) = ePP' + eNN' := by rw [map_add, hFPP, hFNN]
  have hFodd : F (ePN + eNP) = ePN' + eNP' := by rw [map_add, hFPN, hFNP]
  refine ⟨⟨hFp, hFpn, hFq, hFqn⟩, ⟨hFPP, hFPN, hFNP, hFNN⟩, ⟨hFeven, hFodd⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hFeven]; exact iEven.map F
  · rw [← hFodd]; exact iOdd.map F
  · rw [← hFeven, ← hFodd, ← map_mul, o1, map_zero]
  · rw [← hFeven, ← hFodd, ← map_mul, o2, map_zero]
  · rw [← hFeven, ← hFodd, ← map_add, htot, map_one]

/-- **Pin-denominator compatibility with commutative square-zero reductions**
(bridging `SheetTranslation` and `Character.pinDenominators`):
for a square-zero reduction `R` between commutative rings and any field point `χ : B →+* K`,
1. `pinDenominators (χ.comp R.toRingHom) = (pinDenominators χ).comap R.toRingHom`,
2. any `a : A` whose reduction `R.toRingHom a` is a unit in `B` is already a unit in `A` and
   passes every pin test `χ.comp R.toRingHom`. -/
theorem pinDenominators_comp {A' B' K : Type*} [CommRing A'] [CommRing B'] [Field K]
    (R : SquareZeroReduction A' B') (χ : B' →+* K) :
    pinDenominators (χ.comp R.toRingHom) = (pinDenominators χ).comap R.toRingHom ∧
    ∀ a : A', IsUnit (R.toRingHom a) → IsUnit a ∧ a ∈ pinDenominators (χ.comp R.toRingHom) := by
  refine ⟨by ext a; rfl, fun a ha => ⟨(R.isUnit_iff a).mpr ha, ?_⟩⟩
  rw [mem_pinDenominators, RingHom.comp_apply]
  exact (ha.map χ).ne_zero

/-- The canonical split square-zero reduction `TrivSqZeroExt A A →+* A`. -/
def trivSqZeroExt (A : Type*) [Ring A] : SquareZeroReduction (TrivSqZeroExt A A) A where
  toRingHom := (TrivSqZeroExt.fstHom ℤ A A).toRingHom
  surjective a := ⟨TrivSqZeroExt.inl a, rfl⟩
  ker_sq_zero x hx := by
    change x.fst = 0 at hx
    apply TrivSqZeroExt.ext <;> simp [hx]

end SquareZeroReduction

/-- A split sheet translation on `TrivSqZeroExt A A` reducing to the identity on the base ring `A`
(X l.7737–7745, 8086–8087). -/
structure SplitSheetTranslation (A : Type*) [Ring A] where
  /-- The ring endomorphism of `TrivSqZeroExt A A`. -/
  toRingHom : TrivSqZeroExt A A →+* TrivSqZeroExt A A
  /-- Agreement with the identity after square-zero reduction. -/
  fst_eq : ∀ x, (toRingHom x).fst = x.fst

namespace SplitSheetTranslation

variable {A : Type*} [Ring A]

/-- The identity split sheet translation. -/
def id (A : Type*) [Ring A] : SplitSheetTranslation A := ⟨RingHom.id _, fun _ => rfl⟩

/-- Composition of split sheet translations reducing to the identity. -/
def comp (T₂ T₁ : SplitSheetTranslation A) : SplitSheetTranslation A :=
  ⟨T₂.toRingHom.comp T₁.toRingHom, fun x => (T₂.fst_eq (T₁.toRingHom x)).trans (T₁.fst_eq x)⟩

/-- `n`-fold iteration of a split sheet translation. -/
def iterate (T : SplitSheetTranslation A) : ℕ → SplitSheetTranslation A
  | 0 => id A
  | n + 1 => T.comp (T.iterate n)

/-- A split sheet translation reflects and preserves units identically with the base ring `A`. -/
theorem isUnit_iff (T : SplitSheetTranslation A) (x : TrivSqZeroExt A A) :
    IsUnit (T.toRingHom x) ↔ IsUnit x := by
  have h1 := (SquareZeroReduction.trivSqZeroExt A).isUnit_iff (T.toRingHom x)
  have h2 := (SquareZeroReduction.trivSqZeroExt A).isUnit_iff x
  change IsUnit (T.toRingHom x) ↔ IsUnit (T.toRingHom x).fst at h1
  change IsUnit x ↔ IsUnit x.fst at h2
  rw [h1, T.fst_eq x, ← h2]

/-- Every iterate `T.iterate n` fixes every constant central sheet projector `inl p`, its
complement `inl (1 - p)`, and its sign involution `inl (p - (1 - p))`. -/
theorem iterate_fixes_constant_sheet (T : SplitSheetTranslation A) (n : ℕ)
    {p : A} (hp : IsIdempotentElem p) (hc : ∀ x, Commute p x) :
    (T.iterate n).toRingHom (TrivSqZeroExt.inl p) = TrivSqZeroExt.inl p ∧
    (T.iterate n).toRingHom (TrivSqZeroExt.inl (1 - p)) = TrivSqZeroExt.inl (1 - p) ∧
    (T.iterate n).toRingHom (TrivSqZeroExt.inl (p - (1 - p))) =
      TrivSqZeroExt.inl (p - (1 - p)) := by
  have hfix := translation_fixes_constant_sheet (T.iterate n).toRingHom (T.iterate n).fst_eq hp hc
  have h1p : (TrivSqZeroExt.inl (1 - p) : TrivSqZeroExt A A) =
      (1 : TrivSqZeroExt A A) - TrivSqZeroExt.inl p := by
    apply TrivSqZeroExt.ext <;> simp
  have hinv : (TrivSqZeroExt.inl (p - (1 - p)) : TrivSqZeroExt A A) =
      TrivSqZeroExt.inl p - TrivSqZeroExt.inl (1 - p) := by
    apply TrivSqZeroExt.ext <;> simp
  refine ⟨hfix, ?_, ?_⟩
  · rw [h1p, map_sub, map_one, hfix]
  · rw [hinv, map_sub, hfix, h1p, map_sub, map_one, hfix]

/-- **Split translation invariance of commuting central digon and reconnection projectors**
(bridging `SheetTranslation` and `MixedDigon`):
for any two commuting central orthogonal idempotent pairs `(pPos, pNeg)` and `(qPos, qNeg)` in
`A`, every iterate `T.iterate n` fixes all four lifted projectors, all four joint projectors,
and both lifted parity-reconnection projectors in `TrivSqZeroExt A A`! -/
theorem iterate_fixes_commuting_digon_reconnection (T : SplitSheetTranslation A) (n : ℕ)
    {pPos pNeg qPos qNeg : A}
    (hpPos : IsIdempotentElem pPos) (hpSum : pPos + pNeg = 1) (hpCent : ∀ x, Commute pPos x)
    (hqPos : IsIdempotentElem qPos) (hqSum : qPos + qNeg = 1) (hqCent : ∀ x, Commute qPos x) :
    let lift := TrivSqZeroExt.inlHom A A
    let Tn := (T.iterate n).toRingHom
    Tn (lift pPos) = lift pPos ∧ Tn (lift pNeg) = lift pNeg ∧
    Tn (lift qPos) = lift qPos ∧ Tn (lift qNeg) = lift qNeg ∧
    Tn (lift (pPos * qPos + pNeg * qNeg)) = lift (pPos * qPos + pNeg * qNeg) ∧
    Tn (lift (pPos * qNeg + pNeg * qPos)) = lift (pPos * qNeg + pNeg * qPos) := by
  intro lift Tn
  have hpNegEq : pNeg = 1 - pPos := eq_sub_of_add_eq' hpSum
  have hqNegEq : qNeg = 1 - qPos := eq_sub_of_add_eq' hqSum
  obtain ⟨hp, hpn, -⟩ := T.iterate_fixes_constant_sheet n hpPos hpCent
  obtain ⟨hq, hqn, -⟩ := T.iterate_fixes_constant_sheet n hqPos hqCent
  have hp' : Tn (lift pPos) = lift pPos := hp
  have hpn' : Tn (lift pNeg) = lift pNeg := by rw [hpNegEq]; exact hpn
  have hq' : Tn (lift qPos) = lift qPos := hq
  have hqn' : Tn (lift qNeg) = lift qNeg := by rw [hqNegEq]; exact hqn
  refine ⟨hp', hpn', hq', hqn', ?_, ?_⟩
  · simp only [map_add, map_mul, hp', hpn', hq', hqn']
  · simp only [map_add, map_mul, hp', hpn', hq', hqn']

end SplitSheetTranslation

/-- **Digon-projector invariance under split sheet translations on the commutative projector
subring of `End X.circleObject`** (bridging `MixedProjector`, `MixedDigon`, and
`SheetTranslation`):
inside the commutative subring `Subring.closure {M.pPos}` of `CategoryTheory.End X.circleObject`,
both `M.pPos` and `M.pNeg` are central idempotents, so every split sheet translation reducing
to identity fixes the lifted positive projector, negative projector, and sign involution! -/
theorem digon_projector_subring_translation_invariance
    {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Pigments R} {C : Type} {X : FoamCat P k C}
    (M : MixedDigonProjectorPackage P k X) :
    let pPos : End X.circleObject := End.of M.pPos
    let pNeg : End X.circleObject := End.of M.pNeg
    let Z : Subring (End X.circleObject) := Subring.closure {pPos}
    have hpMem : pPos ∈ Z := Subring.subset_closure rfl
    have hnMem : pNeg ∈ Z := by
      have h : pNeg = 1 - pPos :=
        eq_sub_of_add_eq' (End.ext M.projector_algebra.2.2.2.2.2.2.1)
      rw [h]
      exact Z.sub_mem Z.one_mem hpMem
    ∀ (T : SplitSheetTranslation Z) (n : ℕ),
      (T.iterate n).toRingHom (TrivSqZeroExt.inl ⟨pPos, hpMem⟩) =
        TrivSqZeroExt.inl ⟨pPos, hpMem⟩ ∧
      (T.iterate n).toRingHom (TrivSqZeroExt.inl ⟨pNeg, hnMem⟩) =
        TrivSqZeroExt.inl ⟨pNeg, hnMem⟩ ∧
      (T.iterate n).toRingHom
          (TrivSqZeroExt.inl (⟨pPos, hpMem⟩ - ⟨pNeg, hnMem⟩)) =
        TrivSqZeroExt.inl (⟨pPos, hpMem⟩ - ⟨pNeg, hnMem⟩) := by
  intro pPos pNeg Z hpMem hnMem T n
  have hcommZ : ∀ x : Z, Commute (⟨pPos, hpMem⟩ : Z) x := by
    intro ⟨x, hx⟩
    apply Subtype.ext
    change pPos * x = x * pPos
    refine Subring.closure_induction (s := {pPos}) ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
    · simp
    · simp
    · intro a b _ _ ha hb
      rw [mul_add, add_mul, ha, hb]
    · intro a _ ha
      rw [mul_neg, neg_mul, ha]
    · intro a b _ _ ha hb
      rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  have hidem : IsIdempotentElem (⟨pPos, hpMem⟩ : Z) :=
    Subtype.ext (End.ext M.projector_algebra.2.2.1)
  have hnEq : (⟨pNeg, hnMem⟩ : Z) = 1 - ⟨pPos, hpMem⟩ :=
    Subtype.ext (eq_sub_of_add_eq' (End.ext M.projector_algebra.2.2.2.2.2.2.1))
  obtain ⟨h1, h2, h3⟩ := T.iterate_fixes_constant_sheet n hidem hcommZ
  rw [← hnEq] at h2 h3
  exact ⟨h1, h2, h3⟩

end SquareZeroSheetReduction

end SignedBendsAndSheetTranslations

/-! ## Section 5: Master Sweep-Trace & Mixed-Digon Unifying Assembly -/

section MasterAssembly

/-- **Master Bundle 1 (`SweepTraceCharacterRealizationBundle`):**
unifies all nine trace, character, finite-generation, square-root descent, and cyclic-sweep
leaves (`Trace`, `TracePoint`, `TraceQuotient`, `TraceRealization`, `VertexRealization`,
`Character`, `FiniteCharacter`, `SquareRootDescent`, `CyclicSweepTrace`) over a Noetherian
base `R` and an algebraically closed characteristic-zero field `k`. -/
structure SweepTraceCharacterRealizationBundle
    (R E Γ M k : Type*) [CommRing R] [IsNoetherianRing R] [Ring E] [Algebra R E]
    [Group Γ] [CommGroup M] [Field k] [CharZero k] [IsAlgClosed k] where
  /-- Determinant-one cyclic sweep descent package. -/
  descent : CyclicSweepDescentPackage R E Γ M
  /-- Finite-type hypothesis on the full order-zero trace algebra over `R`. -/
  fullTrace_fg :
    letI : CommRing descent.family.CoeffAlgebra := descent.coeffCommRing
    letI : Algebra R descent.family.CoeffAlgebra := Subalgebra.algebra _
    (fullTraceAlgebra (R := R) descent.trace).FG
  /-- Field point on the deck-displacement-zero subalgebra. -/
  deckPoint :
    letI : CommRing descent.family.CoeffAlgebra := descent.coeffCommRing
    letI : Algebra R descent.family.CoeffAlgebra := Subalgebra.algebra _
    deckZeroSubalgebra (R := R) descent.trace descent.deck →+* k
  /-- Nonvanishing denominator in `deckZeroSubalgebra` to localize at. -/
  denom :
    letI : CommRing descent.family.CoeffAlgebra := descent.coeffCommRing
    letI : Algebra R descent.family.CoeffAlgebra := Subalgebra.algebra _
    deckZeroSubalgebra (R := R) descent.trace descent.deck
  /-- Nonvanishing of `denom` at `deckPoint`. -/
  denom_ne_zero : deckPoint denom ≠ 0

/-- **Master Bundle 2 (`MixedDigonParallelBendSheetBundle`):**
unifies all six mixed-digon, projector, parallel-curvature, parallel-passage, signed-bend,
and square-zero sheet-translation leaves (`MixedDigon`, `MixedProjector`, `ParallelCurvature`,
`ParallelPassage`, `SignedBend`, `SheetTranslation`). -/
structure MixedDigonParallelBendSheetBundle
    {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    (P : Pigments R) (C D E_sew : Type) (A : Type*) [Ring A] where
  /-- One-hole diagram-context digon cone package. -/
  contextDigon : DiagramContextDigonPackage P k C D
  /-- Parallel curved crossing & passage package beside `contextDigon.X`. -/
  parallel : ParallelCurvedCrossingPackage P k contextDigon.X
  /-- Compatibility of sphere normalizations between `contextDigon` and `parallel`. -/
  norm_eq : parallel.digon.norm = contextDigon.norm
  /-- Sewing permutation on `Bool` for parallel reflection tests. -/
  θBool : Equiv.Perm Bool
  /-- Surviving ports embedding into `Bool`. -/
  keepBool : E_sew ↪ Bool
  /-- Completed-grid outlines for signed bend cup/cap reread conservation. -/
  blue : List Outline
  /-- First red outline. -/
  red₁ : Red
  /-- Second red outline with compatible interior and dark-mark count. -/
  red₂ : Red
  /-- Remaining red outlines. -/
  otherReds : List Red
  /-- Marked point on the completed grid. -/
  gridPoint : Point
  /-- Interior agreement of `red₁` and `red₂`. -/
  red_same_inside : ∀ q, red₁.outline.inside q = red₂.outline.inside q
  /-- Dark-mark agreement of `red₁` and `red₂`. -/
  red_same_marks :
    dark (otherReds.map Red.outline) red₁.sample =
      dark (otherReds.map Red.outline) red₂.sample
  /-- Split square-zero sheet translation on `TrivSqZeroExt A A`. -/
  sheetTrans : SplitSheetTranslation A

/-- **Master Theorem 1 (Sweep trace, finite character tower, square-root descent, and localized
cyclic `SL₂` realization — unifying all 9 algebraic trace/character/cyclic leaves):**
For any `B : SweepTraceCharacterRealizationBundle R E Γ M k`:
1. `(CyclicSweepTrace)` All recovered Laurent coefficients commute pairwise, satisfy conjugation
   and inversion invariance on paired sweeps, and are uniquely determined by finite-order
   polynomial truncations.
2. `(Character + FiniteCharacter + SquareRootDescent)` `squareAlgebra`, `pairProductAlgebra`,
   and `deckZeroSubalgebra` are all finitely generated over the Noetherian base `R`, with
   `fullTraceAlgebra` integral and module-finite over each of them.
3. `(Trace + TracePoint + TraceQuotient + TraceRealization + VertexRealization +
   SquareRootDescent)` `B.deckPoint` lifts compatibly with localization at `powers B.denom`
   to a point `ψ` of `fullTraceAlgebra` preserving all pin denominators and yielding a
   `TraceRealizationPackage` (finite-dimensional `TraceQuotient`, third Newton identity) and a
   semisimple `SL₂(k)` representation `ρ` whose `PGL₂` character, `ker deck` character, and
   commutator traces depend only on `B.deckPoint` — and any other such semisimple realization
   differs globally by a central sign twist `ε : Γ →* {±1}`. -/
theorem cyclic_sweep_trace_character_descent_master
    {R E Γ M k : Type*} [CommRing R] [IsNoetherianRing R] [Ring E] [Algebra R E]
    [Group Γ] [CommGroup M] [Field k] [CharZero k] [IsAlgClosed k]
    (B : SweepTraceCharacterRealizationBundle R E Γ M k) :
    letI : CommRing B.descent.family.CoeffAlgebra := B.descent.coeffCommRing
    letI : Algebra R B.descent.family.CoeffAlgebra := Subalgebra.algebra _
    let incl :=
      (Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) B.descent.trace B.descent.deck)).toRingHom
    let S := Submonoid.powers B.denom
    let iS : Localization S →+* Localization (S.map incl) :=
      IsLocalization.map (Localization (S.map incl)) incl (Submonoid.le_comap_map S)
    let χS : Localization S →+* k :=
      IsLocalization.lift (M := S) (g := B.deckPoint) (by
        rintro ⟨_, n, rfl⟩
        rw [isUnit_iff_ne_zero, map_pow]
        exact pow_ne_zero n B.denom_ne_zero)
    -- (1) Commutation, paired-sweep symmetries, and inversion invariance
    ((∀ g h i j, Commute ((B.descent.family.op g).coeff i) ((B.descent.family.op h).coeff j)) ∧
      (∀ g n, (pairedSweep B.descent.family.op g⁻¹).coeff n =
        (pairedSweep B.descent.family.op g).coeff n) ∧
      (∀ g h n, (pairedSweep B.descent.family.op (h * g * h⁻¹)).coeff n =
        (pairedSweep B.descent.family.op g).coeff n) ∧
      (∀ g, (B.descent.family.op g⁻¹).coeff 0 = (B.descent.family.op g).coeff 0)) ∧
    -- (2) Noetherian finite-type character tower
    ((squareAlgebra (R := R) B.descent.trace.trace).FG ∧
      (pairProductAlgebra (R := R) B.descent.trace).FG ∧
      (deckZeroSubalgebra (R := R) B.descent.trace B.descent.deck).FG) ∧
    -- (3) Localized integral lift, finite TraceQuotient package, and semisimple SL₂ realization
    ∃ (ψ : fullTraceAlgebra (R := R) B.descent.trace →+* k)
      (ψS : Localization (S.map incl) →+* k)
      (TRP : TraceRealizationPackage Γ k)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k),
      ψ.comp incl = B.deckPoint ∧
      ψS.comp (algebraMap (fullTraceAlgebra (R := R) B.descent.trace) _) = ψ ∧
      ψS.comp iS = χS ∧
      (pinDenominators ψ).comap incl = pinDenominators B.deckPoint ∧
      IsUnit (ψ (incl B.denom)) ∧
      (∀ g, TRP.T.trace g = ψ ⟨B.descent.trace.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = TRP.T.trace g) ∧
      (∀ g, (adRep ρ).character g =
        B.deckPoint ⟨B.descent.trace.pairedTrace g,
          pairedTrace_mem_deckZeroSubalgebra B.descent.trace B.descent.deck g⟩) ∧
      (∀ g : B.descent.deck.ker, (ρ g.val).val.trace =
        B.deckPoint ⟨B.descent.trace.trace g.val,
          trace_mem_deckZeroSubalgebra_of_ker B.descent.trace B.descent.deck g.property⟩) ∧
      (∀ ρ' : Γ →* Matrix.SpecialLinearGroup (Fin 2) k,
        (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ')).IsSemisimpleRepresentation →
        (∀ g, (adRep ρ').character g =
          B.deckPoint ⟨B.descent.trace.pairedTrace g,
            pairedTrace_mem_deckZeroSubalgebra B.descent.trace B.descent.deck g⟩) →
        (∀ g : B.descent.deck.ker, (ρ' g.val).val.trace =
          B.deckPoint ⟨B.descent.trace.trace g.val,
            trace_mem_deckZeroSubalgebra_of_ker B.descent.trace B.descent.deck g.property⟩) →
        ∃ ε : Γ →* kˣ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
          Nonempty ((Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ')).Equiv
            (Representation.charTwist ε
              (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ))))) := by
  let _ : CommRing B.descent.family.CoeffAlgebra := B.descent.coeffCommRing
  let _ : Algebra R B.descent.family.CoeffAlgebra := Subalgebra.algebra _
  intro incl S iS χS
  have hfg := B.descent.finite_generation_tower B.fullTrace_fg
  obtain ⟨ψ, ψS, ρ, hcomp, hψS, hcomm, hpin, hunit, hss, htr, had, hker, hcmp⟩ :=
    B.descent.localized_deckZero_SL2_realization B.deckPoint B.denom B.denom_ne_zero
  let U : RankTwoTrace Γ k :=
    (B.descent.trace.restrictValues (fullTraceAlgebra (R := R) B.descent.trace).toSubring
      (fun g => Algebra.subset_adjoin ⟨g, rfl⟩)).map ψ
  let TRP := TraceRealizationPackage.ofRankTwoTrace U
  refine ⟨⟨B.descent.family.coeff_commute, B.descent.family.paired_coeff_inv,
      B.descent.family.paired_coeff_conj, B.descent.coeff_zero_inv⟩,
    hfg, ψ, ψS, TRP, ρ, hcomp, hψS, hcomm, hpin, hunit, fun _ => rfl, hss, htr, had, hker,
    fun ρ' hss' had' hker' => (hcmp ρ' hss' had' hker').1⟩

/-- **Master Theorem 2 (Mixed digons, projectors, parallel curvature/passage, signed bends, and
square-zero sheet translations — unifying all 6 geometric-algebraic foam/sheet leaves):**
For any `G : MixedDigonParallelBendSheetBundle P C D E_sew A`, any commuting central idempotent
pairs `(pPos, pNeg)` and `(qPos, qNeg)` in `A`, and any iteration count `n : ℕ`:
1. `(MixedProjector + MixedDigon)` The digon projectors form a normalization-independent complete
   orthogonal idempotent decomposition with sign involution, two-digon reconnection, Frobenius
   merge units, and exact-triangle mapping-cone splitting preserving contractibility.
2. `(ParallelCurvature + ParallelPassage + MixedDigon)` The parallel crossing differentials,
   perturbations, and passages satisfy both the homogeneous `portPotential` square and the
   `SupportedCat` `parallelMatrix` square, compress cleanly onto both shifted digon summands,
   and preserve passage intertwining and round-trip identities in each projected summand.
3. `(SignedBend + ParallelCurvature + MixedDigon)` Planar sewing commutes with negative-transpose
   reflection of parallel crossings, preserves both reflected `portPotential` square blocks, and
   preserves completed-grid cup/cap reread mate matrices.
4. `(SheetTranslation + MixedDigon)` The split sheet translation preserves and reflects units and
   every iterate fixes all lifted constant central sheet projectors and commuting reconnection
   projectors in `TrivSqZeroExt A A`. -/
theorem mixed_digon_parallel_bend_sheet_master
    {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
    {P : Pigments R} {C D E_sew : Type} {A : Type*} [Ring A]
    (G : MixedDigonParallelBendSheetBundle P C D E_sew A)
    (N' : SphereNormalization k)
    {pPos pNeg qPos qNeg : A}
    (hpPos : IsIdempotentElem pPos) (hpSum : pPos + pNeg = 1) (hpCent : ∀ x, Commute pPos x)
    (hqPos : IsIdempotentElem qPos) (hqSum : qPos + qNeg = 1) (hqCent : ∀ x, Commute qPos x)
    (n : ℕ) :
    let sewB := reglue (P := P) (k := k) G.θBool ⋙ reindex G.keepBool
    let d := parallelDifferential (P := P) (k := k) G.parallel.negative
    let α := parallelPerturbation (P := P) G.parallel.negative G.parallel.wLeft G.parallel.wRight
    let lift := TrivSqZeroExt.inlHom A A
    let Tn := (G.sheetTrans.iterate n).toRingHom
    -- (1) Digon projector algebra, two-digon merge units, and exact-triangle cone splitting
    ((G.parallel.digon.pPos + G.parallel.digon.pNeg = 𝟙 G.contextDigon.X.circleObject ∧
        G.parallel.digon.involution ≫ G.parallel.digon.involution =
          𝟙 G.contextDigon.X.circleObject) ∧
      (G.contextDigon.X.circleObject.circleCup ≫ digonMerge G.contextDigon.X =
          𝟙 (G.contextDigon.X.circleObject.shiftBy 1)) ∧
      (Cx.Contractible (Cx.cone G.contextDigon.φ) ↔
        Cx.Contractible (Cx.cone G.contextDigon.φPos) ∧
        Cx.Contractible (Cx.cone G.contextDigon.φNeg)) ∧
      ((G.contextDigon.H₁.digonSplitting G.contextDigon.X N'.cup N'.dot N'.cap N'.sphere).pPos =
        G.contextDigon.splittingSource.pPos)) ∧
    -- (2) Parallel curvature, parallelMatrix square, and projected-summand passage intertwining
    ((d ≫ α = portPotential (parallelSource G.parallel.negative)
          (fun _ => G.parallel.wRight) (fun _ => G.parallel.wLeft)) ∧
      ((parallelMatrix (P := P) G.parallel.negative G.parallel.z ≫
          parallelMatrix G.parallel.negative G.parallel.z) false false =
        forgetDegree.map (portPotential (parallelResolution (P := P) (k := k) false)
          (fun _ => (0 : k)) (fun _ => G.parallel.z))) ∧
      (tensor.map (𝟙 (parallelSource G.parallel.negative)) G.parallel.digon.inclPos ≫
          tensor.map d (𝟙 G.contextDigon.X.circleObject) ≫
          tensor.map (𝟙 (parallelTarget G.parallel.negative)) G.parallel.digon.projMapPos =
        tensor.map d (𝟙 (G.contextDigon.X.shiftBy 1))) ∧
      (parallelCleared (P := P) (0 : k) false false = 0 ∧
        parallelIncreasing (P := P) (0 : k) false false = 𝟙 _)) ∧
    -- (3) Signed bend reflection sewing and completed-grid cup/cap reread mate conservation
    (((-dualMap (sewB.map α)) ≫ sewB.map (dualMap d) =
        -dualMap (sewB.map (portPotential (parallelSource G.parallel.negative)
          (fun _ => G.parallel.wRight) (fun _ => G.parallel.wLeft)))) ∧
      ((dualMap (cup ⟨G.blue, G.red₁ :: G.otherReds⟩ G.gridPoint G.contextDigon.X)).val =
        (cap ⟨G.blue, G.red₂ :: G.otherReds⟩ G.gridPoint (dualObj G.contextDigon.X)).val)) ∧
    -- (4) Square-zero unit reflection and iterated constant-sheet / reconnection invariance
    ((∀ x : TrivSqZeroExt A A, IsUnit (G.sheetTrans.toRingHom x) ↔ IsUnit x) ∧
      Tn (lift pPos) = lift pPos ∧ Tn (lift pNeg) = lift pNeg ∧
      Tn (lift (pPos * qPos + pNeg * qNeg)) = lift (pPos * qPos + pNeg * qNeg) ∧
      Tn (lift (pPos * qNeg + pNeg * qPos)) = lift (pPos * qNeg + pNeg * qPos)) := by
  intro sewB d α lift Tn
  have hpa := G.parallel.digon.projector_algebra
  have hcon := G.contextDigon.cone_splitting_and_contractibility N'
  have hcp := G.parallel.curvature_passage_digon_compatibility
  have hsq := parallelMatrix_sq_eq_portPotential (P := P) G.parallel.negative G.parallel.z
  have hsew := sew_parallel_reflected_square (P := P) G.θBool G.keepBool G.parallel.negative
    G.parallel.wLeft G.parallel.wRight
  have hreread := dual_cup_reread G.blue G.red₁ G.red₂ G.otherReds G.gridPoint G.contextDigon.X
    G.red_same_inside G.red_same_marks
  have htr := G.sheetTrans.iterate_fixes_commuting_digon_reconnection n
    hpPos hpSum hpCent hqPos hqSum hqCent
  exact ⟨⟨⟨hpa.2.2.2.2.2.2.1, hpa.2.2.2.2.2.2.2⟩,
      digonMerge_unit_left G.contextDigon.X,
      hcon.2.2.2.2.2.1, hcon.2.2.2.2.2.2.1⟩,
    ⟨hcp.1.1, hsq.1, hcp.2.1, ⟨hcp.2.2.2.2.2.2.2.2.2.1, hcp.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨hsew.2.1, hreread⟩,
    ⟨G.sheetTrans.isUnit_iff, htr.1, htr.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2⟩⟩

/-- **Master Theorem 3 (Grand 15-leaf Sweep-Trace, Character-Descent & Mixed-Digon Assembly):**
Simultaneously unifies all fifteen `Gluing.SweepAlgebra` leaf modules (`Trace`, `TracePoint`,
`TraceQuotient`, `TraceRealization`, `VertexRealization`, `Character`, `FiniteCharacter`,
`SquareRootDescent`, `CyclicSweepTrace`, `MixedDigon`, `MixedProjector`, `ParallelCurvature`,
`ParallelPassage`, `SignedBend`, `SheetTranslation`) from a `SweepTraceCharacterRealizationBundle`
`B`, a `MixedDigonParallelBendSheetBundle` `G`, and a one-color pin `p : W → k` over a field
extension `f : k →+* L`, together with the unique additive `redHomologyLift` homomorphism under
`[Invertible (2 : k_foam)]` (Paper F §§4.1–4.4, 5.2–5.3; Paper X §§3, 8). -/
theorem sweep_trace_mixed_digon_grand_assembly
    -- Algebraic sweep-trace / character-descent bundle (9 leaves)
    {R_tr E_tr Γ M k_tr W L_ext : Type*}
    [CommRing R_tr] [IsNoetherianRing R_tr] [Ring E_tr] [Algebra R_tr E_tr]
    [Group Γ] [CommGroup M] [Field k_tr] [CharZero k_tr] [IsAlgClosed k_tr]
    [Field L_ext] [CharZero L_ext]
    (B : SweepTraceCharacterRealizationBundle R_tr E_tr Γ M k_tr)
    (pin : W → k_tr) (extHom : k_tr →+* L_ext)
    -- Geometric-algebraic mixed-digon / parallel / bend / sheet bundle (6 leaves)
    {R_f k_f : Type} [CommRing R_f] [Invertible (2 : R_f)] [CommRing k_f] [Algebra k_f R_f]
    [Invertible (2 : k_f)] {P_f : Pigments R_f} {C D E_sew : Type}
    {A_sh H_hom : Type*} [Ring A_sh] [AddCommGroup H_hom] [Module k_f H_hom]
    (G : MixedDigonParallelBendSheetBundle P_f C D E_sew A_sh)
    (N' : SphereNormalization k_f)
    {pPos pNeg qPos qNeg : A_sh}
    (hpPos : IsIdempotentElem pPos) (hpSum : pPos + pNeg = 1) (hpCent : ∀ x, Commute pPos x)
    (hqPos : IsIdempotentElem qPos) (hqSum : qPos + qNeg = 1) (hqCent : ∀ x, Commute qPos x)
    (n : ℕ) :
    letI : CommRing B.descent.family.CoeffAlgebra := B.descent.coeffCommRing
    letI : Algebra R_tr B.descent.family.CoeffAlgebra := Subalgebra.algebra _
    -- (A) Noetherian finite-type character tower & one-color pin invariance
    ((squareAlgebra (R := R_tr) B.descent.trace.trace).FG ∧
      (deckZeroSubalgebra (R := R_tr) B.descent.trace B.descent.deck).FG ∧
      oneColorDenominators (extHom ∘ pin) = oneColorDenominators pin) ∧
    -- (B) Localized deck-zero lift, finite TraceQuotient, and semisimple SL₂ realization
    (∃ (ψ : fullTraceAlgebra (R := R_tr) B.descent.trace →+* k_tr)
      (TRP : TraceRealizationPackage Γ k_tr)
      (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) k_tr),
      ψ.comp (Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := R_tr)
          B.descent.trace B.descent.deck)).toRingHom =
        B.deckPoint ∧
      IsUnit (ψ ((Subalgebra.inclusion
        (deckZeroSubalgebra_le_fullTraceAlgebra (R := R_tr)
          B.descent.trace B.descent.deck)) B.denom)) ∧
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = TRP.T.trace g) ∧
      (∀ g, (adRep ρ).character g =
        B.deckPoint ⟨B.descent.trace.pairedTrace g,
          pairedTrace_mem_deckZeroSubalgebra B.descent.trace B.descent.deck g⟩)) ∧
    -- (C) Mixed digon projectors, cone splitting, parallel curvature/passage, and red lift
    ((G.parallel.digon.pPos + G.parallel.digon.pNeg = 𝟙 G.contextDigon.X.circleObject) ∧
      (Cx.Contractible (Cx.cone G.contextDigon.φ) ↔
        Cx.Contractible (Cx.cone G.contextDigon.φPos) ∧
        Cx.Contractible (Cx.cone G.contextDigon.φNeg)) ∧
      ((parallelMatrix (P := P_f) G.parallel.negative G.parallel.z ≫
          parallelMatrix G.parallel.negative G.parallel.z) false false =
        forgetDegree.map (portPotential (parallelResolution (P := P_f) (k := k_f) false)
          (fun _ => (0 : k_f)) (fun _ => G.parallel.z))) ∧
      (∀ b : H_hom, b + (redHomologyLift k_f b + redHomologyLift k_f b) = 0)) ∧
    -- (D) Signed bend reflection sewing, grid cup/cap reread, and square-zero sheet invariance
    (((dualMap (cup ⟨G.blue, G.red₁ :: G.otherReds⟩ G.gridPoint G.contextDigon.X)).val =
        (cap ⟨G.blue, G.red₂ :: G.otherReds⟩ G.gridPoint (dualObj G.contextDigon.X)).val) ∧
      (∀ x : TrivSqZeroExt A_sh A_sh, IsUnit (G.sheetTrans.toRingHom x) ↔ IsUnit x) ∧
      ((G.sheetTrans.iterate n).toRingHom (TrivSqZeroExt.inl (pPos * qPos + pNeg * qNeg)) =
        TrivSqZeroExt.inl (pPos * qPos + pNeg * qNeg))) := by
  let _ : CommRing B.descent.family.CoeffAlgebra := B.descent.coeffCommRing
  let _ : Algebra R_tr B.descent.family.CoeffAlgebra := Subalgebra.algebra _
  obtain ⟨-, ⟨hsq_fg, -, hdz_fg⟩, ψ, -, TRP, ρ, hcomp, -, -, -, hunit, -, hss, htr, had, -, -⟩ :=
    cyclic_sweep_trace_character_descent_master B
  have hpin := (oneColorDenominators_fieldExtend_and_lift pin extHom).1
  obtain ⟨⟨⟨hsum, -⟩, -, hcon, -⟩, ⟨-, hsqM, -, -⟩, ⟨-, hreread⟩, ⟨hunitT, -, -, hrec, -⟩⟩ :=
    mixed_digon_parallel_bend_sheet_master G N' hpPos hpSum hpCent hqPos hqSum hqCent n
  exact ⟨⟨hsq_fg, hdz_fg, hpin⟩,
    ⟨ψ, TRP, ρ, hcomp, hunit, hss, htr, had⟩,
    ⟨hsum, hcon, hsqM, fun b => redHomologyLift_spec k_f b⟩,
    ⟨hreread, hunitT, hrec⟩⟩

end MasterAssembly

end ExoticS4.SweepAlgebra.SweepTraceMixedDigonAssembly
