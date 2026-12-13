module

public import ExoticS4.Lib.Gl2.Blanchet.WebUniversalConstruction

/-!
# Expansion of universal web states in disk facets

The whole-boundary evaluation theorem gives a disk expansion in the
existing evaluation-radical quotient. Internal circular bindings are
contracted, and arbitrary facet genera and dots enter the coefficients.
The interval matching and ordered blue corners are retained. This is a
step towards the cup basis in BHPW Theorem 2.10 (l.594–595), not an
identification with embedded foams modulo local relations or the rounded
Hom comparison (2.19), l.616–620.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- A disk replacement has no internal circular bindings, one disk for
each cut-boundary circle and at most one dot on each blue disk.
The interval matching and ordered corners are unchanged
(BHPW l.594–595, 757–779). -/
def boundaryDisk (F : P.CompatiblePrefoam)
    (i : (WebCutBoundary.ofPrefoam F.val).external.BlueIndex) : P.CompatiblePrefoam :=
  ⟨(WebCutBoundary.ofPrefoam F.val).external.elementary i, F.property⟩

/-- Include independent disk coefficients into the free prefoam module.
This map uses the actual disk prefoams, without imposing a relation
(BHPW l.594–595, 728–747). -/
def boundaryDiskMap (F : P.CompatiblePrefoam) :
    (WebCutBoundary.ofPrefoam F.val).external.State R →ₗ[Coeff R] P.WebCombinations R :=
  Finsupp.lift _ _ _ fun i => Finsupp.single (P.boundaryDisk F i) 1

/-- The formal disk expansion contracts every old circular binding and
retains all genera and dots in the independent boundary coefficients
(BHPW (2.23), l.728–747, and l.775–779). -/
def boundaryDiskExpansion (F : P.CompatiblePrefoam) : P.WebCombinations R :=
  P.boundaryDiskMap R F (boundaryState R F.val)

/-- The closure of a formal disk expansion is the independent boundary
pairing against the original closing prefoam (BHPW l.728–747). -/
theorem webClosurePairing_boundaryDiskMap (F G : P.CompatiblePrefoam)
    (x : (WebCutBoundary.ofPrefoam F.val).external.State R) :
    P.webClosurePairing R (P.boundaryDiskMap R F x) (Finsupp.single G 1) =
      boundaryStatePairing R F.val G.val
        (fun v j => (F.property v j).symm.trans (G.property v j))
        x (boundaryState R G.val) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single i a =>
    simp only [boundaryDiskMap, Finsupp.lift_apply, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_zero, Finsupp.sum_single_index, webClosurePairing_single]
    rw [closedWebComposite_eval_boundaryStatePairing]
    simp only [boundaryDisk, boundaryState_elementary]
    simpa only [boundaryStatePairing, WebCutBoundary.ofPrefoam, WebCutBoundary.external,
      Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.flip_apply] using
      (map_smul ((boundaryStatePairing R F.val G.val
        (fun v j => (F.property v j).symm.trans (G.property v j))).flip
          (boundaryState R G.val)) a (Finsupp.single i 1)).symm

/-- Disk expansion preserves the actual closure against every original
closing prefoam, including its genera and internal bindings
(BHPW l.728–747, 775–779). -/
theorem webClosurePairing_boundaryDiskExpansion (F G : P.CompatiblePrefoam) :
    P.webClosurePairing R (P.boundaryDiskExpansion R F) (Finsupp.single G 1) =
      P.webClosurePairing R (Finsupp.single F 1) (Finsupp.single G 1) := by
  rw [boundaryDiskExpansion, webClosurePairing_boundaryDiskMap, webClosurePairing_single,
    one_mul, one_mul, closedWebComposite_eval_boundaryStatePairing]

/-- Expansion of the closing argument uses its own boundary incidence;
no symmetry of the reflected pairing is needed (BHPW l.621–627, 728–747). -/
theorem webClosurePairing_boundaryDiskMap_right (F G : P.CompatiblePrefoam)
    (y : (WebCutBoundary.ofPrefoam G.val).external.State R) :
    P.webClosurePairing R (Finsupp.single F 1) (P.boundaryDiskMap R G y) =
      boundaryStatePairing R F.val G.val
        (fun v j => (F.property v j).symm.trans (G.property v j))
        (boundaryState R F.val) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i a =>
    simp only [boundaryDiskMap, Finsupp.lift_apply, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_zero, Finsupp.sum_single_index, webClosurePairing_single, one_mul]
    rw [closedWebComposite_eval_boundaryStatePairing]
    simp only [boundaryDisk, boundaryState_elementary]
    simpa only [boundaryStatePairing, WebCutBoundary.ofPrefoam, WebCutBoundary.external,
      Finsupp.smul_single, smul_eq_mul, mul_one] using
      (map_smul ((boundaryStatePairing R F.val G.val
        (fun v j => (F.property v j).symm.trans (G.property v j)))
          (boundaryState R F.val)) a (Finsupp.single i 1)).symm

/-- The closing disk expansion preserves actual closure evaluation
without exchanging the pairing's arguments (BHPW l.621–627, 728–747). -/
theorem webClosurePairing_boundaryDiskExpansion_right (F G : P.CompatiblePrefoam) :
    P.webClosurePairing R (Finsupp.single F 1) (P.boundaryDiskExpansion R G) =
      P.webClosurePairing R (Finsupp.single F 1) (Finsupp.single G 1) := by
  rw [boundaryDiskExpansion, webClosurePairing_boundaryDiskMap_right, webClosurePairing_single,
    one_mul, one_mul, closedWebComposite_eval_boundaryStatePairing]

/-- The disk expansion represents the original state in the existing
universal quotient. This uses all actual closing tests, not a claim
that the evaluation radical is generated by embedded local relations
(BHPW l.594–595, 757–779). -/
theorem webState_boundaryDiskExpansion (F : P.CompatiblePrefoam) :
    (P.webRadical R).mkQ (P.boundaryDiskExpansion R F) = P.webState R F :=
  (P.webStateSpace_mk_eq_iff R _ _).mpr
    (fun G => P.webClosurePairing_boundaryDiskExpansion R F G)

/-- Linear disk expansion on all prefoam combinations. The coefficient
of each disk prefoam is determined by the independent Frobenius state
(BHPW l.728–747, 775–779). -/
def diskExpansion : P.WebCombinations R →ₗ[Coeff R] P.WebCombinations R :=
  Finsupp.lift _ _ _ (P.boundaryDiskExpansion R)

/-- The explicit expansion map recovers the preceding expansion on each
prefoam generator (BHPW l.728–747). -/
@[simp] theorem diskExpansion_single (F : P.CompatiblePrefoam) (a : Coeff R) :
    P.diskExpansion R (Finsupp.single F a) = a • P.boundaryDiskExpansion R F := by
  simp [diskExpansion, Finsupp.lift_apply]

/-- Disk expansion induces the identity on universal states
(BHPW l.594–595, 757–779). -/
theorem mkQ_comp_diskExpansion :
    (P.webRadical R).mkQ.comp (P.diskExpansion R) = (P.webRadical R).mkQ := by
  refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, diskExpansion_single, one_smul,
    webState] using P.webState_boundaryDiskExpansion R F

open Classical in
/-- Every universal state generator is explicitly a finite sum of disk
prefoam states. These are cut-facet disks with the original interval
matching; their linear independence is not asserted
(BHPW l.594–595, 728–747, 775–779). -/
theorem webState_eq_sum_boundaryDisks (F : P.CompatiblePrefoam) :
    P.webState R F =
      ∑ i : (WebCutBoundary.ofPrefoam F.val).external.BlueIndex,
        boundaryState R F.val i • P.webState R (P.boundaryDisk F i) := by
  classical
  rw [← P.webState_boundaryDiskExpansion R F]
  simp only [boundaryDiskExpansion, boundaryDiskMap, Finsupp.lift_apply]
  rw [(boundaryState R F.val).sum_fintype
    (fun i a => a • Finsupp.single (P.boundaryDisk F i) 1) (fun _ => zero_smul _ _)]
  simp only [map_sum, map_smul, webState]

/-- Disk expansion of the closing prefoam preserves the linear
functional on all original prefoam combinations (BHPW l.728–747). -/
theorem webClosurePairing_boundaryDiskExpansion_right_linear
    (x : P.WebCombinations R) (G : P.CompatiblePrefoam) :
    P.webClosurePairing R x (P.boundaryDiskExpansion R G) =
      P.webClosurePairing R x (Finsupp.single G 1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single F a =>
    rw [← Finsupp.smul_single_one F a, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, P.webClosurePairing_boundaryDiskExpansion_right R F G]

/-- Disk-facet closing prefoams alone detect zero in the universal
state space. All original filling genera and bindings are still allowed;
only the tests have been reduced (BHPW l.594–595, 757–779). -/
theorem webStateSpace_mk_eq_zero_iff_boundaryDisks (x : P.WebCombinations R) :
    (P.webRadical R).mkQ x = 0 ↔
      ∀ (G : P.CompatiblePrefoam)
        (i : (WebCutBoundary.ofPrefoam G.val).external.BlueIndex),
        P.webClosurePairing R x (Finsupp.single (P.boundaryDisk G i) 1) = 0 := by
  constructor
  · intro hx G i
    exact (P.webStateSpace_mk_eq_zero_iff R x).mp hx (P.boundaryDisk G i)
  · intro hx
    refine (P.webStateSpace_mk_eq_zero_iff R x).mpr fun G => ?_
    rw [← P.webClosurePairing_boundaryDiskExpansion_right_linear R x G,
      boundaryDiskExpansion, boundaryDiskMap, Finsupp.lift_apply]
    simp only [Finsupp.sum, map_sum, map_smul, hx, smul_zero, Finset.sum_const_zero]

/-- Equality in the universal quotient is detected by closures with
disk facets, no internal circular bindings and at most one dot on each
blue disk (BHPW l.594–595, 757–779). -/
theorem webStateSpace_mk_eq_iff_boundaryDisks (x y : P.WebCombinations R) :
    (P.webRadical R).mkQ x = (P.webRadical R).mkQ y ↔
      ∀ (G : P.CompatiblePrefoam)
        (i : (WebCutBoundary.ofPrefoam G.val).external.BlueIndex),
        P.webClosurePairing R x (Finsupp.single (P.boundaryDisk G i) 1) =
          P.webClosurePairing R y (Finsupp.single (P.boundaryDisk G i) 1) := by
  rw [← sub_eq_zero, ← map_sub, webStateSpace_mk_eq_zero_iff_boundaryDisks]
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]

open Classical in
/-- The states of disk-facet prefoams span the entire universal quotient.
This is a spanning result for cut-facet disks, not the independence of
the red-over-blue cups indexed by blue loops in Theorem 2.10
(BHPW l.594–595, 962–988). -/
theorem span_boundaryDisks :
    Submodule.span (Coeff R)
      (Set.range (fun z : (Σ F : P.CompatiblePrefoam,
        (WebCutBoundary.ofPrefoam F.val).external.BlueIndex) =>
          P.webState R (P.boundaryDisk z.1 z.2))) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := (P.webRadical R).mkQ_surjective y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | single F a =>
    rw [← Finsupp.smul_single_one F a, map_smul]
    apply Submodule.smul_mem
    change P.webState R F ∈ _
    rw [P.webState_eq_sum_boundaryDisks R F]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨F, i⟩, rfl⟩))

end ExoticS4.Gl2.Blanchet.WebPrefoam
