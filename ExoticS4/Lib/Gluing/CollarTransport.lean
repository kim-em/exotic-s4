/-
Transport of full Thom paths through collared bands.
-/
module

public import ExoticS4.Lib.Gluing.CollaredCut
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Lift transport in the joining collar

An actual lifted band gives a path in the space of maps on the seam times the
Thom path interval. Concatenation reads the two affine substrips. Associating
successive transports and canceling a reflected path therefore take place
relative to the full boundary lifts.
-/

@[expose] public noncomputable section

namespace ExoticS4.Cut.Seam.ProductCollar

open Set
open scoped Topology unitInterval

variable {X : ClosedSmooth4} {cut : Cut X} {S : cut.Seam} {C : S.ProductCollar}

/-- Normalize collar depth to the unit interval (F l.827–855). -/
def depthParam (C : S.ProductCollar) : I ≃ₜ Icc (-C.width) C.width :=
  (iccHomeoI _ _ (lt_trans (neg_lt_zero.mpr C.width_pos) C.width_pos)).symm

/-- Zero in the normalized parameter gives the negative end (F l.254–262). -/
@[simp] theorem depthParam_zero (C : S.ProductCollar) :
    C.depthParam 0 = C.endDepth .neg := by
  exact Subtype.ext (by simp [depthParam, endDepth])

/-- One in the normalized parameter gives the positive end (F l.254–262). -/
@[simp] theorem depthParam_one (C : S.ProductCollar) :
    C.depthParam 1 = C.endDepth .pos := by
  exact Subtype.ext (by simp [depthParam, endDepth])

/-- Read the Thom lift in order of increasing collar depth (F l.951–965).
The values are entire nullhomotopies on the seam, including the path parameter. -/
def BandTangle.transport {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) :
    Path p.lift.path.toContinuousMap q.lift.path.toContinuousMap where
  toContinuousMap := (a.lift.path.toContinuousMap.comp
    ⟨fun z : I × (I × S.carrier) => (z.2.1, z.2.2, C.depthParam z.1),
      continuous_snd.fst.prodMk
        (continuous_snd.snd.prodMk (C.depthParam.continuous.comp continuous_fst))⟩).curry
  source' := ContinuousMap.ext fun z => by
    change a.lift.path (z.1, z.2, C.depthParam 0) = p.lift.path z
    rw [depthParam_zero]
    exact a.path_neg z.1 z.2
  target' := ContinuousMap.ext fun z => by
    change a.lift.path (z.1, z.2, C.depthParam 1) = q.lift.path z
    rw [depthParam_one]
    exact a.path_pos z.1 z.2

/-- Transport evaluates the original Thom path at the indicated depth (F l.948–965). -/
@[simp] theorem BandTangle.transport_apply {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (t s : I) (x : S.carrier) :
    a.transport t (s, x) = a.lift.path (s, x, C.depthParam t) := rfl

/-- The transported Thom trivialization starts at the same zero cocycle
at every depth (F l.943–965). -/
@[simp] theorem BandTangle.transport_zero {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (t : I) (x : S.carrier) :
    a.transport t (0, x) = T.zero := by simp

/-- The transported trivialization ends at the normal collapse at every depth
(F l.943–965). -/
@[simp] theorem BandTangle.transport_one {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (t : I) (x : S.carrier) :
    a.transport t (1, x) = T.sphere (a.lift.collapse (x, C.depthParam t)) := by simp

/-- The first rescaled half of the strip has parameter twice the global depth
(F l.827–855). -/
theorem halfDepth_neg (C : S.ProductCollar) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    C.halfDepth .neg (C.depthParam ⟨2 * t,
      (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩) = C.depthParam t := by
  exact Subtype.ext (by simp [halfDepth, endDepth, depthParam]; ring)

/-- The second rescaled half of the strip has parameter twice the global depth
minus one (F l.827–855). -/
theorem halfDepth_pos (C : S.ProductCollar) (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    C.halfDepth .pos (C.depthParam ⟨2 * t - 1,
      unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.property.2⟩⟩) = C.depthParam t := by
  exact Subtype.ext (by simp [halfDepth, endDepth, depthParam]; ring)

/-- Restricting one lift to the two ordered substrips gives the ordinary
concatenation of the two transports (F l.827–855, 951–965). -/
theorem Stacks.transport_eq {T : ThomModel} {p q r : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q r} {ab : C.BandTangle p r}
    (h : C.Stacks a b ab) : ab.transport = a.transport.trans b.transport := by
  ext t z
  rcases z with ⟨s, x⟩
  rw [Path.trans_apply]
  split_ifs with ht
  · let u : I := ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    simpa only [BandTangle.transport_apply, halfBand, ContinuousMap.coe_mk,
      C.halfDepth_neg t ht, u] using h.earlier.path_eq s (x, C.depthParam u)
  · let u : I := ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.mp ht).le, t.property.2⟩⟩
    simpa only [BandTangle.transport_apply, halfBand, ContinuousMap.coe_mk,
      C.halfDepth_pos t (not_le.mp ht).le, u] using h.later.path_eq s (x, C.depthParam u)

/-- The product band has constant transport of its prescribed lift (F l.374–376, 951–965). -/
theorem BandTangle.transport_of_product {T : ThomModel} {p : S.LiftedEndpoints T}
    {a : C.BandTangle p p} (h : a.IsProduct) :
    a.transport = Path.refl p.lift.path.toContinuousMap := by
  ext t z
  exact h.path_eq z.1 (z.2, C.depthParam t)

/-- Map the joining coordinate between two widths, keeping the seam point
(F l.827–855, 955–962). -/
def mapDepth (C D : S.ProductCollar) (f : C(I, I)) :
    C(S.carrier × Icc (-C.width) C.width, S.carrier × Icc (-D.width) D.width) where
  toFun z := (z.1, D.depthParam (f (C.depthParam.symm z.2)))
  continuous_toFun := continuous_fst.prodMk <| D.depthParam.continuous.comp <|
    f.continuous.comp (C.depthParam.symm.continuous.comp continuous_snd)

/-- Reparametrizing the joining coordinate gives the same full lift transport
up to homotopy relative to its two endpoints (F l.827–855, 955–962). -/
theorem BandTangle.transport_of_reparam {T : ThomModel} {p q : S.LiftedEndpoints T}
    {D : S.ProductCollar} (a : C.BandTangle p q) (b : D.BandTangle p q)
    (f : C(I, I)) (h₀ : f 0 = 0) (h₁ : f 1 = 1)
    (h : Reads (D.mapDepth C f) a.lift b.lift) : b.transport.Homotopic a.transport := by
  have heq : b.transport = a.transport.reparam f f.continuous h₀ h₁ := by
    ext t z
    rcases z with ⟨s, x⟩
    simpa only [BandTangle.transport_apply, Path.coe_reparam, Function.comp_apply,
      mapDepth, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
      using (h.path_eq s (x, D.depthParam t)).symm
  exact heq.symm ▸ ⟨(Path.Homotopy.reparam a.transport f f.continuous h₀ h₁).symm⟩

/-- Reversing the stacking coordinate retains the seam point (F l.1515–1545). -/
def reverseBand (C : S.ProductCollar) :
    C(S.carrier × Icc (-C.width) C.width, S.carrier × Icc (-C.width) C.width) :=
  C.mapDepth C ⟨σ, unitInterval.continuous_symm⟩

/-- The reflected lift reading reverses transport over the whole band
(F l.951–965, 1515–1545). -/
theorem BandTangle.transport_of_reversal {T : ThomModel} {p q : S.LiftedEndpoints T}
    (a : C.BandTangle p q) (b : C.BandTangle q p) (h : Reads C.reverseBand a.lift b.lift) :
    b.transport = a.transport.symm := by
  ext t z
  rcases z with ⟨s, x⟩
  simpa only [BandTangle.transport_apply, Path.symm_apply, Function.comp_apply,
    reverseBand, mapDepth, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
    using (h.path_eq s (x, C.depthParam t)).symm

/-- The full marked lift transports in the two associations of three adjacent
bands are homotopic relative to both endpoint lifts (F l.827–855, 951–965). -/
theorem Stacks.transport_assoc {T : ThomModel} {p q r s : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q r} {c : C.BandTangle r s}
    {ab : C.BandTangle p r} {bc : C.BandTangle q s} {left right : C.BandTangle p s}
    (h₁ : C.Stacks a b ab) (h₂ : C.Stacks b c bc)
    (hleft : C.Stacks ab c left) (hright : C.Stacks a bc right) :
    left.transport.Homotopic right.transport := by
  simpa only [hleft.transport_eq, hright.transport_eq, h₁.transport_eq, h₂.transport_eq]
    using Path.Homotopic.trans_assoc a.transport b.transport c.transport

/-- The lift in the bend followed by its reversed reading contracts to the
constant path relative to the endpoint lift (F l.955–962). -/
theorem Stacks.transport_cancel {T : ThomModel} {p q : S.LiftedEndpoints T}
    {a : C.BandTangle p q} {b : C.BandTangle q p} {ab : C.BandTangle p p}
    (hstack : C.Stacks a b ab) (hrev : Reads C.reverseBand a.lift b.lift) :
    ab.transport.Homotopic (Path.refl p.lift.path.toContinuousMap) := by
  simpa only [hstack.transport_eq, a.transport_of_reversal b hrev]
    using Path.Homotopic.trans_symm a.transport

end ExoticS4.Cut.Seam.ProductCollar
