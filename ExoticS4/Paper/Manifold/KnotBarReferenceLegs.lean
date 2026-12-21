import ExoticS4.Paper.Manifold.KnotBarReferenceCuffs
import ExoticS4.Paper.Manifold.KnotBarModelCuffOrientation

/-! # Parallel circles at the C7 reference cuffs

For X 1489–1496 the two sides of each reference-edge annulus retain
the exact finite incidence and corrected angular convention. These are
actual circles at heights `±1/2` with explicit free homotopies to the
oriented core. They are not yet the images of complementary pants maps.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.Pants
open PlanarHandlebody

/-- The unique pants-leg occurrence attached to the selected reference
edge and side in the finite incidence (X 1490–1496). -/
def referenceLegOccurrence {n : ℕ} (r : Fin 3) (b : Bool) : Face n × Fin 3 :=
  (cuffSideEquiv n).symm (referenceEdge r, b)

/-- The original edge and corrected orientation are retained together
(X 1493–1496). This asserts no complementary-pants placement. -/
theorem referenceLegOccurrence_incidence {n : ℕ} (r : Fin 3) (b : Bool) :
    pants (referenceLegOccurrence (n := n) r b).1 (referenceLegOccurrence (n := n) r b).2 =
      referenceEdge r ∧
    cuffSide (referenceLegOccurrence (n := n) r b).1 (referenceLegOccurrence (n := n) r b).2 = b :=
  Prod.mk.inj ((cuffSideEquiv n).apply_symm_apply (referenceEdge r, b))

/-- The six incident legs have distinct occurrences (X 1490–1496). -/
theorem referenceLegOccurrence_injective (n : ℕ) :
    Injective (fun p : Fin 3 × Bool => referenceLegOccurrence (n := n) p.1 p.2) :=
  (cuffSideEquiv n).symm.injective.comp
    ((referenceEdge_injective n).prodMap (injective_id))

private def legAngle (b : Bool) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  if b then
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := contMDiff_inv _ _
      contMDiff_invFun := contMDiff_inv _ _ }
  else Diffeomorph.refl (𝓡 1) Circle ∞

private theorem legAngle_apply (b : Bool) (u : Circle) :
    legAngle b u = if b then u⁻¹ else u := by
  cases b <;> rfl

/-- The corrected core direction associated to each incident leg
(X 1493–1496). -/
def referenceLegCore {n : ℕ} (r : Fin 3) (b : Bool) : C(Circle, ModelBoundary n) :=
  (referenceCuff r).comp (legAngle b).toHomeomorph.toContinuousMap

/-- The parallel circle at transverse parameter `±1`, with the corrected
angular convention of its incident leg (X 1490–1496). -/
def referenceLegCircle {n : ℕ} (r : Fin 3) (b : Bool) : C(Circle, ModelBoundary n) :=
  ⟨fun u => referenceCuffCollar r (legAngle b u, if b then 1 else -1),
    (referenceCuffCollar_smooth r).continuous |>.comp
      ((legAngle b).continuous.prodMk continuous_const)⟩

/-- Exact ambient coordinates at both sides and every angle
(X 1493–1496). -/
theorem referenceLegCircle_val {n : ℕ} (r : Fin 3) (b : Bool) (u : Circle) :
    (referenceLegCircle (n := n) r b u).val.val =
      (wallPoint (vertexWallEquiv n (referenceNeighbor r)) (if b then u⁻¹ else u),
        if b then 1 / 2 else -1 / 2) := by
  exact Prod.ext (congrArg (wallPoint _) (legAngle_apply b u)) (wallHeightParam_sign b)

/-- Each complete parallel circle is smoothly parametrized (X 1489–1496). -/
theorem referenceLegCircle_smooth {n : ℕ} (r : Fin 3) (b : Bool) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (referenceLegCircle (n := n) r b) :=
  (referenceCuffCollar_smooth r).comp ((legAngle b).contMDiff.prodMk contMDiff_const)

/-- Each parallel circle is a closed embedding in the actual boundary
(X 1489–1496). -/
theorem referenceLegCircle_isClosedEmbedding {n : ℕ} (r : Fin 3) (b : Bool) :
    IsClosedEmbedding (referenceLegCircle (n := n) r b) := by
  exact (referenceLegCircle r b).continuous.isClosedEmbedding (fun _ _ h =>
    (legAngle b).injective (congrArg Prod.fst
      ((wallCollarMap_isOpenEmbedding (vertexWallEquiv n (referenceNeighbor r))).injective h)))

/-- Move each full angular circle from the corrected core to its side,
entirely in the actual boundary (X 1490–1496). -/
def referenceLegHomotopy {n : ℕ} (r : Fin 3) (b : Bool) :
    (referenceLegCore (n := n) r b).Homotopy (referenceLegCircle r b) where
  toFun p := referenceCuffCollar r (legAngle b p.2, (p.1 : ℝ) * (if b then 1 else -1))
  continuous_toFun := (referenceCuffCollar_smooth r).continuous |>.comp (by fun_prop)
  map_zero_left u := by simpa [referenceLegCore] using referenceCuffCollar_zero r (legAngle b u)
  map_one_left u := by simp [referenceLegCircle]

/-- The full ambient homotopy keeps the original angle and displays its
transverse motion at every time (X 1490–1496). -/
theorem referenceLegHomotopy_val {n : ℕ} (r : Fin 3) (b : Bool) (t : I) (u : Circle) :
    (referenceLegHomotopy (n := n) r b (t, u)).val.val =
      (wallPoint (vertexWallEquiv n (referenceNeighbor r)) (if b then u⁻¹ else u),
        2 / Real.pi * Real.arctan ((t : ℝ) * (if b then 1 else -1))) := by
  change (referenceCuffCollar r (legAngle b u, (t : ℝ) * (if b then 1 else -1))).val.val = _
  simpa only [legAngle_apply] using
    referenceCuffCollar_val (n := n) r (legAngle b u) ((t : ℝ) * (if b then 1 else -1))

/-- The free word of each incident leg has exactly the same inversion
convention as its actual annular parametrization (X 1493–1496).
No word comparison for the embedded core is used or asserted. -/
theorem legWord_referenceLegOccurrence {n : ℕ} (r : Fin 3) (b : Bool) :
    legWord (referenceLegOccurrence (n := n) r b).1
      (referenceLegOccurrence (n := n) r b).2 =
        if b then (cuffWord (referenceEdge r))⁻¹ else cuffWord (referenceEdge r) := by
  simp only [legWord, (referenceLegOccurrence_incidence r b).1,
    (referenceLegOccurrence_incidence r b).2]

/-- All six actual parallel circles are pairwise disjoint (X 1490–1496). -/
theorem referenceLegCircles_disjoint {n : ℕ} {r s : Fin 3} {b c : Bool}
    (h : (r, b) ≠ (s, c)) :
    Disjoint (range (referenceLegCircle (n := n) r b)) (range (referenceLegCircle s c)) := by
  apply disjoint_left.mpr
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  by_cases hrs : r = s
  · have he := congrArg (fun x : ModelBoundary n => x.val.val.2) hv
    rw [referenceLegCircle_val, referenceLegCircle_val] at he
    have hbc : b ≠ c := fun hbc => h (Prod.ext hrs hbc)
    cases b <;> cases c <;> norm_num at he <;> simp_all
  · exact wallPoint_ne
      ((vertexWallEquiv n).injective.ne ((referenceNeighbor_injective n).ne hrs))
      (legAngle b u) (legAngle c v)
      (congrArg (fun x : ModelBoundary n => x.val.val.1) hv.symm)

end ExoticS4.KnotBar.Pants
