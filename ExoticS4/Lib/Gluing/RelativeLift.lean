module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Topology.CompactOpen
public import ExoticS4.Lib.Homological.GComplex

/-!
# Boundary-fixed transport of Thom cocycles

A transport with fixed lateral boundary data is a path in the relative
cocycle space (F l.943–960, 964–977). Choosing reference lifts identifies
its relative path class with a loop class in that space. The label of
successive transports is the product of their labels in traversal order
(F l.978–987). Restriction along an inclusion of pairs, or any map of pairs,
respects labels and can be used at a collar refinement.

For a Thom target the identification of the loop group with relative integral
cohomology, and geometric descent of the corresponding Hom complexes, are
additional steps of F l.966–983.
-/

public noncomputable section

namespace ExoticS4.RelativeLift

open Set Topology
open scoped unitInterval

variable {M N K : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K]
  {B : Set M} {B' : Set N}

/-- Cocycles on the ambient piece with a prescribed restriction on its boundary. -/
@[expose] def Cocycle (b : C(B, K)) := {f : C(M, K) // ∀ x : B, f x = b x}

instance {b : C(B, K)} : TopologicalSpace (Cocycle b) :=
  inferInstanceAs (TopologicalSpace {f : C(M, K) // ∀ x : B, f x = b x})

variable {b : C(B, K)}

/-- At each time the transport induces the same prescribed boundary cocycle. -/
def relativeHomotopy {c d : Cocycle b} :=
  {F : c.val.Homotopy d.val // ∀ (t : I) (x : B), F (t, x.val) = b x}

/-- A relative homotopy on the piece is precisely a path of relative
cocycles, before passing to path components (F l.974–977). -/
def pathEquivHomotopy [LocallyCompactSpace M] (c d : Cocycle b) :
    Path c d ≃ relativeHomotopy (c := c) (d := d) where
  toFun p := ⟨{
    toContinuousMap := (⟨fun t => (p t).val,
      continuous_subtypeVal.comp p.continuous⟩ : C(I, C(M, K))).uncurry
    map_zero_left x := congrArg (fun f : Cocycle b => f.val x) p.source
    map_one_left x := congrArg (fun f : Cocycle b => f.val x) p.target
  }, fun t x => (p t).property x⟩
  invFun F := {
    toContinuousMap := ⟨fun t => ⟨F.val.toContinuousMap.curry t, F.property t⟩,
      F.val.toContinuousMap.curry.continuous.subtype_mk _⟩
    source' := Subtype.ext (ContinuousMap.ext F.val.map_zero_left)
    target' := Subtype.ext (ContinuousMap.ext F.val.map_one_left)
  }
  left_inv _ := Path.ext (funext fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl))
  right_inv _ := Subtype.ext (ContinuousMap.Homotopy.ext (fun _ => rfl))

/-- Homotopy classes of transport paths, with the lateral boundary fixed
also during a homotopy of paths (F l.959–962 and 974–977). -/
abbrev Transport (c d : Cocycle b) := Path.Homotopic.Quotient c d

/-- The loop classes acting on lift components at the reference cocycle. -/
abbrev Deck (o : Cocycle b) := Transport o o

/-- The chosen-source and chosen-target references read the label of a
transport as a loop at the original reference cocycle (F l.971–977). -/
def displacement {o x y : Cocycle b} (liftX : Transport o x) (liftY : Transport o y)
    (p : Transport x y) : Deck o :=
  (liftX.trans p).trans liftY.symm

/-- Every deck label selects a unique relative path component with the
prescribed endpoints and fixed reference lifts (F l.974–977). -/
def displacementEquiv {o x y : Cocycle b} (liftX : Transport o x) (liftY : Transport o y) :
    Transport x y ≃ Deck o where
  toFun := displacement liftX liftY
  invFun ξ := (liftX.symm.trans ξ).trans liftY
  left_inv p := by
    simp [displacement, ← Path.Homotopic.Quotient.trans_assoc liftX.symm liftX]
  right_inv ξ := by
    simp [displacement, ← Path.Homotopic.Quotient.trans_assoc liftX liftX.symm]

/-- The constant cylinder on the chosen lift carries the trivial deck label
(F l.974–983). -/
@[simp] theorem displacement_refl {o x : Cocycle b} (liftX : Transport o x) :
    displacement liftX liftX (Path.Homotopic.Quotient.refl x) =
      Path.Homotopic.Quotient.refl o := by
  simp [displacement]

/-- Composing prescribed transports multiplies their deck labels in
traversal order (F l.978–987). -/
theorem displacement_trans {o x y z : Cocycle b} (liftX : Transport o x)
    (liftY : Transport o y) (liftZ : Transport o z) (p : Transport x y) (q : Transport y z) :
    displacement liftX liftZ (p.trans q) =
      (displacement liftX liftY p).trans (displacement liftY liftZ q) := by
  simp [displacement, ← Path.Homotopic.Quotient.trans_assoc liftY.symm liftY]

private theorem reverse_trans {x y z : Cocycle b} (p : Transport x y) (q : Transport y z) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]

/-- Changing either chosen reference lift reindexes the same transport
classes by the corresponding ordered deck translations (F l.970–987). -/
theorem displacement_change_refs {o x y : Cocycle b} (liftX : Transport o x)
    (liftY : Transport o y) (p : Transport x y) (ξ η : Deck o) :
    displacement (ξ.trans liftX) (η.trans liftY) p =
      (ξ.trans (displacement liftX liftY p)).trans η.symm := by
  simp [displacement, reverse_trans]

/-- Opposite transports cancel the full reference-relative loop, including
its boundary data (F l.955–962 and 978–987). -/
theorem displacement_symm {o x y : Cocycle b} (liftX : Transport o x)
    (liftY : Transport o y) (p : Transport x y) :
    displacement liftY liftX p.symm = (displacement liftX liftY p).symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨liftX, rfl⟩ := Path.Homotopic.Quotient.mk_surjective liftX
  obtain ⟨liftY, rfl⟩ := Path.Homotopic.Quotient.mk_surjective liftY
  simp only [displacement, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm, Path.symm_symm]
  exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_assoc _ _ _)

/-- Reading the lift at the other end of a transport acts by path
concatenation. The inverse transport uses the reversed cylinder. -/
def transportLift {o x y : Cocycle b} (p : Transport x y) :
    Transport o x ≃ Transport o y where
  toFun liftX := liftX.trans p
  invFun liftY := liftY.trans p.symm
  left_inv liftX := by simp
  right_inv liftY := by simp

/-- First translating the lift and then transporting it gives the same
result as first transporting it and carrying the same deck label at the
new endpoint (F l.974–983). -/
theorem transportLift_translate {o x y : Cocycle b} (p : Transport x y)
    (ξ : Deck o) (liftX : Transport o x) :
    transportLift p (ξ.trans liftX) = ξ.trans (transportLift p liftX) :=
  Path.Homotopic.Quotient.trans_assoc ξ liftX p

/-- A transport has label `ξ` exactly when it carries the source
reference lift to the target reference translated by `ξ` (F l.971–977). -/
theorem transportLift_eq_translate_iff {o x y : Cocycle b} (p : Transport x y)
    (liftX : Transport o x) (liftY : Transport o y) (ξ : Deck o) :
    transportLift p liftX = ξ.trans liftY ↔ displacement liftX liftY p = ξ := by
  constructor
  · intro h
    simpa [transportLift, displacement] using
      congrArg (fun a : Transport o y => a.trans liftY.symm) h
  · intro h
    simpa [transportLift, displacement] using
      congrArg (fun a : Deck o => a.trans liftY) h

/-- Restrict the prescribed boundary cocycle along a continuous map of pairs
(F l.943–960). -/
def pullbackBoundary (b : C(B, K)) (e : C(N, M)) (he : MapsTo e B' B) : C(B', K) :=
  b.comp ⟨fun x => ⟨e x, he x.property⟩,
    (e.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- Pull back the actual relative cocycle by a face restriction or a
reparametrization of the collar (F l.955–960). -/
def pullback (e : C(N, M)) (he : MapsTo e B' B) : C(Cocycle b, Cocycle (pullbackBoundary b e he)) :=
  ⟨fun f => ⟨f.val.comp e, fun x => f.property ⟨e x, he x.property⟩⟩,
    ((ContinuousMap.continuous_precomp e).comp continuous_subtypeVal).subtype_mk _⟩

/-- Restriction carries each chosen transport path with its endpoints. -/
def pullbackTransport (e : C(N, M)) (he : MapsTo e B' B) {x y : Cocycle b}
    (p : Transport x y) : Transport (pullback e he x) (pullback e he y) :=
  p.map (pullback e he)

/-- The loop read after restricting a cylinder is the restriction of the
original loop with both reference lifts restricted (F l.955–960, 974–987). -/
theorem displacement_pullback (e : C(N, M)) (he : MapsTo e B' B) {o x y : Cocycle b}
    (liftX : Transport o x) (liftY : Transport o y) (p : Transport x y) :
    displacement (pullbackTransport e he liftX) (pullbackTransport e he liftY)
      (pullbackTransport e he p) = pullbackTransport e he (displacement liftX liftY p) := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨liftX, rfl⟩ := Path.Homotopic.Quotient.mk_surjective liftX
  obtain ⟨liftY, rfl⟩ := Path.Homotopic.Quotient.mk_surjective liftY
  simp only [displacement, pullbackTransport, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.map_symm]

section ChainComplex

variable {k : Type} [CommRing k] {o x y : Cocycle b} (liftX : Transport o x)
  (liftY : Transport o y) (C : Transport x y → GComplex k)

private def deckSumLinearEquiv :
    (GComplex.sum (Deck o) (C ∘ (displacementEquiv liftX liftY).symm)).V ≃ₗ[k]
      (GComplex.sum (Transport x y) C).V :=
  (DirectSum.lequivCongrLeft (M := fun p => (C p).V) k (displacementEquiv liftX liftY)).symm

private theorem deckSumLinearEquiv_incl (ξ : Deck o)
    (v : (C ((displacementEquiv liftX liftY).symm ξ)).V) :
    deckSumLinearEquiv liftX liftY C (GComplex.sumIncl _ ξ v) =
      GComplex.sumIncl C ((displacementEquiv liftX liftY).symm ξ) v := by
  classical
  exact DirectSum.lequivCongrLeft_symm_lof k (M := fun p => (C p).V)
    (h := displacementEquiv liftX liftY) (k := ξ) (x := v)

/-- Summing complexes of relative readings by deck label gives the same
chain complex, via a bidegree-preserving bijection. Each summand uses the
unique transport component with that label (F l.970–977, 981–983). -/
def deckSumToTransportSum :
    GComplex.Hom (GComplex.sum (Deck o) (C ∘ (displacementEquiv liftX liftY).symm))
      (GComplex.sum (Transport x y) C) where
  f := (deckSumLinearEquiv liftX liftY C).toLinearMap
  comm := by
    apply GComplex.sum_ext
    intro ξ v
    let A := C ∘ (displacementEquiv liftX liftY).symm
    change deckSumLinearEquiv liftX liftY C ((GComplex.sum (Deck o) A).d
        (GComplex.sumIncl A ξ v)) = (GComplex.sum (Transport x y) C).d
          (deckSumLinearEquiv liftX liftY C (GComplex.sumIncl A ξ v))
    rw [GComplex.sum_d_incl, deckSumLinearEquiv_incl, deckSumLinearEquiv_incl, GComplex.sum_d_incl]
    rfl
  deg_le := by
    intro h q
    apply GComplex.sum_deg_le
    intro ξ v hv
    change deckSumLinearEquiv liftX liftY C (GComplex.sumIncl _ ξ v) ∈
      (GComplex.sum (Transport x y) C).deg h q
    rw [deckSumLinearEquiv_incl]
    exact GComplex.sumIncl_mem C ((displacementEquiv liftX liftY).symm ξ) hv

/-- The sum comparison sends a chain in the labelled summand to the
same chain in the corresponding relative transport component. -/
theorem deckSumToTransportSum_incl (ξ : Deck o)
    (v : (C ((displacementEquiv liftX liftY).symm ξ)).V) :
    (deckSumToTransportSum liftX liftY C).f (GComplex.sumIncl _ ξ v) =
      GComplex.sumIncl C ((displacementEquiv liftX liftY).symm ξ) v :=
  deckSumLinearEquiv_incl liftX liftY C ξ v

/-- The comparison on the whole direct-sum complex is bijective. -/
theorem deckSumToTransportSum_bijective :
    Function.Bijective (deckSumToTransportSum liftX liftY C).f :=
  (deckSumLinearEquiv liftX liftY C).bijective

end ChainComplex

end ExoticS4.RelativeLift
