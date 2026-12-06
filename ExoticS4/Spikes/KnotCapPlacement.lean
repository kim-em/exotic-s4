module

public import ExoticS4.Spikes.KnotCapCocone
public import ExoticS4.Paper.Manifold.TransportLoops
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # Center continuation for the balanced bar-03 word

This constructs the one-color path part of the placement comparison in X l.3599–3605.
The projective system acts on the balanced word, and the strip homotopy compares its two
restrictions. The source here is a fundamental groupoid of placements supplied with a center
map. The cap comparison needs a further identification with the ordinary cylinder fillings.
-/

@[expose] public section

namespace ExoticS4.Sewing.KnotCapCocone

open CategoryTheory FundamentalGroupoid Matrix
open scoped FundamentalGroupoid Kronecker unitInterval

variable {k : Type} [Field k]

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) k
local notation "PGL₂" => Matrix.ProjGenLinGroup (Fin 2) k
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) k
local notation "Mat₄" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k

/-- The scalar weights cancel on the balanced pair (X l.3570–3572, 3625–3627). -/
@[simp] theorem linearPairedTransport_scalar (u : kˣ) :
    linearPairedTransport (GeneralLinearGroup.scalar (Fin 2) u) = (1 : Mat₄) := by
  change ((GeneralLinearGroup.scalar (Fin 2) u : GL₂) : Mat₂) ⊗ₖ
    ((((GeneralLinearGroup.scalar (Fin 2) u : GL₂)⁻¹ : GL₂) : Mat₂)ᵀ) = 1
  have h (v : k) : Matrix.scalar (Fin 2) v = v • (1 : Mat₂) := by
    simp only [smul_eq_diagonal_mul, mul_one, Matrix.scalar_apply]
  simp only [← map_inv, GeneralLinearGroup.coe_scalar, h, transpose_smul, transpose_one,
    smul_kronecker, kronecker_smul, smul_smul, Units.inv_mul,
    one_smul, one_kronecker_one]

/-- Arbitrary projective changes of frame act on the balanced pair (X l.3599–3605). -/
noncomputable def projectivePairedTransport : PGL₂ →* Mat₄ :=
  QuotientGroup.lift _ linearPairedTransport <| by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    rintro _ ⟨u, rfl⟩
    exact linearPairedTransport_scalar u

/-- Closing a projective continuation gives the two opposite trace readings for any lift
(X l.3552–3554, 3621–3627). -/
theorem trace_projectivePairedTransport (g : GL₂) :
    (projectivePairedTransport (ProjGenLinGroup.mk g)).trace =
      (g : Mat₂).trace * ((g⁻¹ : GL₂) : Mat₂).trace :=
  (trace_kronecker _ _).trans (congrArg ((g : Mat₂).trace * ·) (trace_transpose _))

/-- For a determinant-one lift this projective action agrees with the pinned matrix
calculation (X l.3552–3554, 3621–3627). -/
@[simp] theorem projectivePairedTransport_toPGL (g : SpecialLinearGroup (Fin 2) k) :
    projectivePairedTransport (ProjGenLinGroup.mk (SpecialLinearGroup.toGL g)) =
      pairedTransport g := rfl

section Paths

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {base : X}

open KnotBar

/-- Read a center path by taking the tail at its source, the path, and the return tail at its
target. The quotient uses endpoint-fixed path homotopy (X l.3599–3603). -/
noncomputable def basedCenterPath {x y : X} (tails : ∀ z : X, Path base z)
    (p : Path.Homotopic.Quotient x y) : PathGroup X base :=
  MulOpposite.op (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (tails x)).trans (p.trans (.mk (tails y).symm))))

/-- The tail cancels on a constant continuation (X l.3602–3603). -/
@[simp] theorem basedCenterPath_refl (tails : ∀ z : X, Path base z) (x : X) :
    basedCenterPath tails (.refl x) = 1 := by
  simp only [basedCenterPath, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    ← FundamentalGroup.one_def, MulOpposite.op_one]

/-- The shared center tail cancels for successive placements (X l.3602–3603). -/
@[simp] theorem basedCenterPath_trans (tails : ∀ z : X, Path base z) {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    basedCenterPath tails (p.trans q) = basedCenterPath tails p * basedCenterPath tails q := by
  simp only [basedCenterPath, ← MulOpposite.op_mul, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    quotient_symm_trans_cancel]

/-- A center loop is based using the prescribed tail (X l.3602–3603, 3621–3627). -/
theorem basedCenterPath_loop (tails : ∀ z : X, Path base z) {x : X} (p : Path x x) :
    basedCenterPath tails (.mk p) = pathClass (basedLoop (tails x) p) := by
  simp only [basedCenterPath, pathClass, basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- A loop contained in a trivializing disk has trivial continuation in the ambient groupoid,
with any basing tail (X l.3599–3603). -/
theorem basedCenterPath_disk {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    (disk : C(D, X)) (tails : ∀ z : X, Path base z) {x : D} (γ : Path x x) :
    basedCenterPath tails (.mk (γ.map disk.continuous)) = 1 := by
  rw [show Path.Homotopic.Quotient.mk (γ.map disk.continuous) = .refl (disk x) from
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic γ (.refl x)).map disk)]
  exact basedCenterPath_refl tails (disk x)

/-- Read the ambient path groupoid in the chosen projective frames. The opposite matrix
monoid records the paper's path order (X l.736, 3599–3605). -/
noncomputable def centerMonodromy (tails : ∀ z : X, Path base z)
    (ρ : PathGroup X base →* PGL₂) : FundamentalGroupoid X ⥤ SingleObj Mat₄ᵐᵒᵖ where
  obj _ := SingleObj.star _
  map p := MulOpposite.op (projectivePairedTransport (ρ (basedCenterPath tails p)))
  map_id x := by simp [FundamentalGroupoid.id_eq_path_refl, Path.Homotopic.Quotient.mk_refl,
    SingleObj.id_as_one]
  map_comp p q := by
    simp [FundamentalGroupoid.comp_eq, SingleObj.comp_as_mul, MulOpposite.op_mul]

/-- Continuation on the balanced word is transport along center paths (X l.3599–3605). -/
noncomputable def placementContinuation (center : C(P, X)) (tails : ∀ z : X, Path base z)
    (ρ : PathGroup X base →* PGL₂) : FundamentalGroupoid P ⥤ SingleObj Mat₄ᵐᵒᵖ :=
  FundamentalGroupoid.map center ⋙ centerMonodromy tails ρ

/-- A homotopy of centers compares the two placement continuations by actual path transport.
For a product strip this is the square from the strip, with its vertical center paths as the
components (X l.3421–3425, 3599–3605). -/
noncomputable def placementContinuationHomotopy {center₀ center₁ : C(P, X)}
    (H : center₀.Homotopy center₁) (tails : ∀ z : X, Path base z)
    (ρ : PathGroup X base →* PGL₂) :
    placementContinuation center₀ tails ρ ⟶ placementContinuation center₁ tails ρ :=
  Functor.whiskerRight (FundamentalGroupoidFunctor.homotopicMapsNatIso H)
    (centerMonodromy tails ρ)

/-- The component is the projective reading of the vertical center path itself
(X l.3599–3605). -/
@[simp] theorem placementContinuationHomotopy_app {center₀ center₁ : C(P, X)}
    (H : center₀.Homotopy center₁) (tails : ∀ z : X, Path base z)
    (ρ : PathGroup X base →* PGL₂) (x : P) :
    MulOpposite.unop (show Mat₄ᵐᵒᵖ from
      (placementContinuationHomotopy H tails ρ).app (FundamentalGroupoid.mk x)) =
      projectivePairedTransport (ρ (basedCenterPath tails (.mk (H.evalAt x)))) := rfl

/-- Basing the upper loop by the lower tail followed by the vertical track identifies the
lower and upper center loops before evaluation (X l.3421–3425, 3599–3605). -/
theorem centerLoop_acrossStrip {center₀ center₁ : C(P, X)}
    (H : center₀.Homotopy center₁) {x : P} (γ : Path x x) (τ : Path base (center₀ x)) :
    pathClass (basedLoop (τ.trans (H.evalAt x)) (γ.map center₁.continuous)) =
      pathClass (basedLoop τ (γ.map center₀.continuous)) := by
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H γ)
  simp only [pathClass, basedLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc] at h ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk (H.evalAt x)), ← h,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk (H.evalAt x)),
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {B : BarGroups} [CharZero k]

/-- Both ends of the supplied strip have the pinned meridian transport. The marking
identifies the lower center loop with the link-side peripheral element (X l.868–879,
1079–1090, 3421–3425, 3599–3605). -/
theorem pairedTransport_acrossStrip (pin : MatchedPin k B) {center₀ center₁ : C(P, X)}
    (H : center₀.Homotopy center₁) {x : P} (γ : Path x x) (τ : Path base (center₀ x))
    (mark : PathGroup X base →* B.H 0)
    (peripheral : mark (pathClass (basedLoop τ (γ.map center₀.continuous))) =
      B.selfA 0 * B.selfB 0) :
    let ρ := SpecialLinearGroup.toPGL.comp ((pin.ρ 0).comp mark)
    let lower := pathClass (basedLoop τ (γ.map center₀.continuous))
    let upper := pathClass (basedLoop (τ.trans (H.evalAt x)) (γ.map center₁.continuous))
    projectivePairedTransport (ρ lower) = pairedTransport (pin.ρ 0 (B.selfA 0 * B.selfB 0)) ∧
    projectivePairedTransport (ρ upper) = pairedTransport (pin.ρ 0 (B.selfA 0 * B.selfB 0)) := by
  simp only [MonoidHom.comp_apply, centerLoop_acrossStrip H, peripheral, and_self]
  rfl

end Paths

end ExoticS4.Sewing.KnotCapCocone
