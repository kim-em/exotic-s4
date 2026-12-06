/- The actual overlapping parallel MM9 clip (Bar–Natan Fig. 12, F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Cube
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9Ends
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement

/-! The placed insertion, common signed middle cylinder, and placed removal. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM9

open CategoryTheory
open ExoticS4.Movie.MM9Endpoints (Site)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The actual parallel R2 equivalence in each of the two closed spectator contexts. -/
def placedEquiv (site : Site) :
    Cx.HEquiv (site.expanded (P := P) (k := k)).complex (site.contracted.complex) :=
  site.exterior.mapHEquiv (X := ReidemeisterDiagram.parallelBigon)
    (Y := ReidemeisterDiagram.r2Strands) FoamCat.RII.Parallel.equiv

/-- The parallel expansion, signed change of presentation, and other contraction. -/
def movingEquiv :
    Cx.HEquiv (Site.left.contracted (P := P) (k := k)).complex Site.right.contracted.complex :=
  (placedEquiv Site.left).symm.trans
    ((Cx.HEquiv.ofIso overlapIso).trans (placedEquiv Site.right))

/-- The one-crossing cylinder with the two pairs of regular subdivisions. -/
def stationaryIso :
    (Site.left.contracted (P := P) (k := k)).complex ≅ Site.right.contracted.complex :=
  (endIso Site.left).symm ≪≫ endIso Site.right

private def survivingPair (v : Bool) (u : OverlapVertex) : Prop :=
  u.2 = v ∧ (u.1 = (true, false) ∨ u.1 = (false, true))

private theorem usedVertex_iff (v : Bool) (u : OverlapVertex) :
    survivingPair v u ∧ survivingPair v (overlapVertex u) ↔ u = usedVertex v := by
  rcases u with ⟨⟨(_ | _), (_ | _)⟩, (_ | _)⟩
  all_goals cases v <;> simp [survivingPair, overlapVertex, usedVertex]

private abbrev spectator : Cx (FoamCat P k Bool) :=
  FoamCat.swapArcs.negCrossing Bool.false_ne_true

private theorem placedInsert_f (site : Site) (v : Bool) (u : OverlapVertex) :
    (placedEquiv (P := P) (k := k) site).inv.f ((), v) u =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (Equiv.swap (.inl false) (.inr site.joinedSpectator))).map
          (FoamCat.tensor.map (FoamCat.RII.Parallel.inclusion.f () u.1)
            ((𝟙 (spectator (P := P) (k := k)).X) v u.2))) := rfl

private theorem placedRemove_f (site : Site) (u : OverlapVertex) (v : Bool) :
    (placedEquiv (P := P) (k := k) site).hom.f u ((), v) =
      (FoamCat.reindex site.retainedCut).map
        ((FoamCat.reglue (Equiv.swap (.inl false) (.inr site.joinedSpectator))).map
          (FoamCat.tensor.map (FoamCat.RII.Parallel.projection.f u.1 ())
            ((𝟙 (spectator (P := P) (k := k)).X) u.2 v))) := rfl

private theorem placedInsert_zero (site : Site) (v : Bool) (u : OverlapVertex)
    (h : ¬survivingPair v u) : (placedEquiv (P := P) (k := k) site).inv.f ((), v) u = 0 := by
  rw [placedInsert_f]
  by_cases hv : v = u.2
  · have hu : (FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () u.1 = 0 := by
      rcases u with ⟨⟨(_ | _), (_ | _)⟩, t⟩ <;> first | rfl | simp_all [survivingPair]
    rw [hu, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]
  · rw [Mat_.id_apply_of_ne (spectator (P := P) (k := k)).X v u.2 hv,
      Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem placedRemove_zero (site : Site) (u : OverlapVertex) (v : Bool)
    (h : ¬survivingPair v u) : (placedEquiv (P := P) (k := k) site).hom.f u ((), v) = 0 := by
  rw [placedRemove_f]
  by_cases hv : u.2 = v
  · have hu : (FoamCat.RII.Parallel.projection (P := P) (k := k)).f u.1 () = 0 := by
      rcases u with ⟨⟨(_ | _), (_ | _)⟩, t⟩ <;> first | rfl | simp_all [survivingPair]
    rw [hu, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]
  · rw [Mat_.id_apply_of_ne (spectator (P := P) (k := k)).X u.2 v hv,
      Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

/-- The actual composite through the two distinct parallel pairs reduces to
a single vertex path in each homological degree. -/
theorem moving_block (v : Bool) :
    (movingEquiv (P := P) (k := k)).hom.f ((), v) ((), v) =
      (placedEquiv (P := P) (k := k) Site.left).inv.f ((), v) (usedVertex v) ≫
        (overlapBlock (usedVertex v)).hom ≫
          (placedEquiv (P := P) (k := k) Site.right).hom.f
            (overlapVertex (usedVertex v)) ((), v) := by
  change ((placedEquiv (P := P) (k := k) Site.left).inv.f ≫
      (MatIndex.coordinateHom (M := (Site.left.expanded (P := P) (k := k)).complex.X)
        (N := (Site.right.expanded (P := P) (k := k)).complex.X)
        overlapVertex overlapBlock ≫
      (placedEquiv (P := P) (k := k) Site.right).hom.f)) ((), v) ((), v) = _
  rw [← Category.assoc, Mat_.comp_apply]
  erw [← overlapVertex.sum_comp]
  erw [Finset.sum_eq_single (usedVertex v)]
  · erw [MatIndex.comp_coordinateHom]
    simp only [Category.assoc]
  · intro u _ hu
    have hh : ¬(survivingPair v u ∧ survivingPair v (overlapVertex u)) :=
      fun hs => hu ((usedVertex_iff _ _).mp hs)
    erw [MatIndex.comp_coordinateHom]
    rcases not_and_or.mp hh with h | h
    · rw [placedInsert_zero _ _ _ h, Limits.zero_comp]
      exact Limits.zero_comp
    · rw [placedRemove_zero _ _ _ h, Limits.comp_zero]
  · simp

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem adm_transport {X Y : FoamCat P k Bool} (h : X = Y) (σ : Y.E → Bool) :
    X.web.Adm (σ ∘ cast (congrArg FoamCat.E h)) ↔ Y.web.Adm σ := by
  cases h
  rfl

private theorem closedTensor_entry (θ : Equiv.Perm (Bool ⊕ Bool)) (a : Bool ↪ Bool ⊕ Bool)
    {X X' L : FoamCat P k Bool} (f : X ⟶ X') (σ : X.E ⊕ L.E → Bool) (τ : X'.E ⊕ L.E → Bool)
    (hσ : ((X.web.tensor L.web).reglue θ |>.reindex a).Adm σ)
    (hL : L.web.Adm (σ ∘ Sum.inr)) :
    ((FoamCat.reindex a).map ((FoamCat.reglue θ).map
      (FoamCat.tensor.map f (𝟙 L)))).val σ τ =
        f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr) := by
  change (((X.web.tensor L.web).reglue θ |>.reindex a).proj ⬝
    Web.tmul f.val L.web.proj) σ τ = _
  simp [Web.proj, Matrix.diagonal_mul, Matrix.diagonal_apply, Web.tmul, Web.chi, hσ, hL]

private theorem spectator_adm (v : Bool) (σ : Bool → Bool) :
    ((spectator (P := P) (k := k)).X.X v).web.Adm
      (σ ∘ cast (congrArg FoamCat.E (uncutEnd_obj v))) := by
  exact (adm_transport (uncutEnd_obj v) σ).mpr (by simp [uncutEndSlot, Web.Adm, Web.smoothing])

private def localIn (v : Bool) (a : Bool → Bool) (b : Bool ⊕ Bool → Bool) : R :=
  if v then
    -(Web.chi ((Web.bigonResolution true false).Adm b ∧ FoamCat.RII.boundary b = a ∧
      a false = a true) * (P.r (a false) : R) * (((P.r (b (.inl false)))⁻¹ : Rˣ) : R))
  else Web.chi (b = FoamCat.RII.expandC a)

private def localOut (v : Bool) (b : Bool ⊕ Bool → Bool) (a : Bool → Bool) : R :=
  if v then
    Web.chi ((Web.bigonResolution true false).Adm b ∧ FoamCat.RII.boundary b = a ∧
      a false = a true) * (P.r (a false) : R) * (((P.r (b (.inl false)))⁻¹ : Rˣ) : R)
  else Web.chi (b = FoamCat.RII.expandC a)

private theorem localIn_false (a : Bool → Bool) (b : Bool ⊕ Bool → Bool) :
    ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (true, false)).val a b =
      localIn (P := P) false a b := by
  rw [show ((FoamCat.RII.Parallel.inclusion (P := P) (k := k)).f () (true, false)).val =
    (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).hom.val from rfl]
  rw [parallel_survivor_hom_val]
  exact FoamCat.RII.isoC_hom_apply a b

private theorem localOut_false (b : Bool ⊕ Bool → Bool) (a : Bool → Bool) :
    ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (true, false) ()).val b a =
      localOut (P := P) false b a := by
  rw [show ((FoamCat.RII.Parallel.projection (P := P) (k := k)).f (true, false) ()).val =
    (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).inv.val from rfl]
  rw [parallel_survivor_inv_val]
  exact FoamCat.RII.isoC_inv_apply b a

private theorem chosenIn_entry (site : Site) (v : Bool)
    (σ : Bool ⊕ Bool → Bool) (τ : OverlapArcs → Bool) (h : (endWeb site v).Adm σ) :
    ((placedEquiv (P := P) (k := k) site).inv.f ((), v) (usedVertex v)).val
      (σ ∘ cast (congrArg FoamCat.E (end_obj site v)))
      (τ ∘ cast (congrArg FoamCat.E (overlap_obj site (usedVertex v)))) =
      localIn (P := P) v (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr) := by
  have h₀ := (adm_transport (end_obj (P := P) (k := k) site v) σ).mpr h
  have h₁ := spectator_adm (P := P) (k := k) v (σ ∘ Sum.inr)
  cases v
  · erw [placedInsert_f, Mat_.id_apply_self, closedTensor_entry _ _ _ _ _ h₀ h₁, localIn_false]
    rfl
  · erw [placedInsert_f, Mat_.id_apply_self, closedTensor_entry _ _ _ _ _ h₀ h₁,
      parallel_circle_insert_entry]
    rfl

private theorem chosenOut_entry (site : Site) (v : Bool)
    (σ : OverlapArcs → Bool) (τ : Bool ⊕ Bool → Bool)
    (h : (overlapWeb site (usedVertex v)).Adm σ) :
    ((placedEquiv (P := P) (k := k) site).hom.f (usedVertex v) ((), v)).val
      (σ ∘ cast (congrArg FoamCat.E (overlap_obj site (usedVertex v))))
      (τ ∘ cast (congrArg FoamCat.E (end_obj site v))) =
      localOut (P := P) v (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        Web.chi (σ ∘ Sum.inr = τ ∘ Sum.inr) := by
  have h₀ := (adm_transport (overlap_obj (P := P) (k := k) site (usedVertex v)) σ).mpr h
  have h₁ := spectator_adm (P := P) (k := k) v (σ ∘ Sum.inr)
  cases v
  · erw [placedRemove_f, Mat_.id_apply_self, closedTensor_entry _ _ _ _ _ h₀ h₁, localOut_false]
    rfl
  · erw [placedRemove_f, Mat_.id_apply_self, closedTensor_entry _ _ _ _ _ h₀ h₁,
      parallel_circle_remove_entry]
    rfl

private def rightMiddleColour (v : Bool) (σ : Bool → Bool) (z : Bool) : OverlapArcs → Bool :=
  leftMiddleColour v σ z ∘ overlapLabels.symm

private theorem usedVertex_swap (v : Bool) : overlapVertex (usedVertex v) = usedVertex v := by
  cases v <;> rfl

private theorem rightMiddleColour_adm (v : Bool) (σ : Bool → Bool) (z : Bool) :
    (overlapWeb .right (usedVertex v)).Adm (rightMiddleColour v σ z) := by
  rw [← usedVertex_swap v, ← overlap_web, Web.relabel_adm]
  simpa [rightMiddleColour, Function.comp_def] using leftMiddleColour_adm v σ z

omit [Invertible (2 : R)] in
private theorem inState_zero (σ : Bool → Bool) (τ : OverlapArcs → Bool) :
    localIn (P := P) false (endColour .left false σ ∘ Sum.inl) (τ ∘ Sum.inl) *
      Web.chi (endColour .left false σ ∘ Sum.inr = τ ∘ Sum.inr) =
      Web.chi (τ = leftMiddleColour false σ (σ false)) := by
  unfold localIn
  simp only [Bool.false_eq_true, ite_false]
  rw [Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Sum.forall, Bool.forall_bool, (endColour_table σ).1, FoamCat.RII.expandC,
    leftMiddleColour, and_assoc, eq_comm]

omit [Invertible (2 : R)] in
private theorem outState_zero (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    localOut (P := P) false (rightMiddleColour false σ (σ false) ∘ Sum.inl) (τ ∘ Sum.inl) *
      Web.chi (rightMiddleColour false σ (σ false) ∘ Sum.inr = τ ∘ Sum.inr) =
      Web.chi (τ = endColour .right false σ) := by
  unfold localOut
  simp only [Bool.false_eq_true, ite_false]
  rw [Web.chi_mul_chi]
  apply Web.chi_congr
  simp [funext_iff, Sum.forall, Bool.forall_bool, (endColour_table σ).2.2.1,
    FoamCat.RII.expandC, rightMiddleColour, leftMiddleColour, overlapLabels, and_assoc, eq_comm]
  tauto

omit [Invertible (2 : R)] in
private theorem inState_one (σ : Bool → Bool) (τ : OverlapArcs → Bool) :
    localIn (P := P) true (endColour .left true σ ∘ Sum.inl) (τ ∘ Sum.inl) *
      Web.chi (endColour .left true σ ∘ Sum.inr = τ ∘ Sum.inr) =
      Web.chi (τ = leftMiddleColour true σ (τ (.inl (.inl false)))) *
        (-(P.r (σ false) : R) * (((P.r (τ (.inl (.inl false))))⁻¹ : Rˣ) : R)) := by
  have hh :
      (((Web.bigonResolution true false).Adm (τ ∘ Sum.inl) ∧
        FoamCat.RII.boundary (τ ∘ Sum.inl) = endColour .left true σ ∘ Sum.inl) ∧
        endColour .left true σ ∘ Sum.inr = τ ∘ Sum.inr) ↔
      τ = leftMiddleColour true σ (τ (.inl (.inl false))) := by
    simp [funext_iff, Sum.forall, Bool.forall_bool, Web.bigonResolution_adm, FoamCat.RII.boundary,
      (endColour_table σ).2.1, leftMiddleColour, and_assoc, eq_comm]
    tauto
  simp only [localIn, ite_true, (endColour_table σ).2.1, Function.comp_apply, Sum.elim_inl,
    and_true]
  simp only [← (endColour_table σ).2.1]
  rw [← Web.chi_congr hh]
  simp only [← Web.chi_mul_chi]
  ring

omit [Invertible (2 : R)] in
private theorem outState_one (σ : Bool → Bool) (z : Bool) (τ : Bool ⊕ Bool → Bool) :
    localOut (P := P) true (rightMiddleColour true σ z ∘ Sum.inl) (τ ∘ Sum.inl) *
      Web.chi (rightMiddleColour true σ z ∘ Sum.inr = τ ∘ Sum.inr) =
      Web.chi (z = σ true ∧ τ = endColour .right true σ) *
        ((P.r (σ true) : R) * (((P.r (σ false))⁻¹ : Rˣ) : R)) := by
  simp [localOut, Web.chi, funext_iff, Sum.forall, Bool.forall_bool,
    Web.bigonResolution_adm, FoamCat.RII.boundary, rightMiddleColour, leftMiddleColour,
    overlapLabels, (endColour_table σ).2.2.2]
  split_ifs <;> grind

private def leftInMatrix (v : Bool) : Matrix (Bool ⊕ Bool → Bool) (OverlapArcs → Bool) R :=
  fun σ τ => ((placedEquiv (P := P) (k := k) Site.left).inv.f ((), v) (usedVertex v)).val
    (σ ∘ cast (congrArg FoamCat.E (end_obj .left v)))
    (τ ∘ cast (congrArg FoamCat.E (overlap_obj .left (usedVertex v))))

private def rightOutMatrix (v : Bool) : Matrix (OverlapArcs → Bool) (Bool ⊕ Bool → Bool) R :=
  fun σ τ => ((placedEquiv (P := P) (k := k) Site.right).hom.f (usedVertex v) ((), v)).val
    (σ ∘ cast (congrArg FoamCat.E (overlap_obj .right (usedVertex v))))
    (τ ∘ cast (congrArg FoamCat.E (end_obj .right v)))

private def middleMatrix (v : Bool) : Matrix (OverlapArcs → Bool) (OverlapArcs → Bool) R :=
  fun σ τ => (parity (overlapOdd (usedVertex v)) : R) *
    Web.chi ((overlapWeb .left (usedVertex v)).Adm σ ∧ τ ∘ overlapLabels = σ)

private def compositeMatrix (v : Bool) : Matrix (Bool ⊕ Bool → Bool) (Bool ⊕ Bool → Bool) R :=
  leftInMatrix (P := P) (k := k) v ⬝
    (middleMatrix (R := R) v ⬝ rightOutMatrix (P := P) (k := k) v)

private theorem leftRow_zero (σ : Bool → Bool) (τ : OverlapArcs → Bool) :
    leftInMatrix (P := P) (k := k) false (endColour .left false σ) τ =
      Web.chi (τ = leftMiddleColour false σ (σ false)) :=
  (chosenIn_entry (P := P) (k := k) .left false _ _ (endColour_adm .left false σ)).trans
    (inState_zero σ τ)

private theorem leftRow_one (σ : Bool → Bool) (τ : OverlapArcs → Bool) :
    leftInMatrix (P := P) (k := k) true (endColour .left true σ) τ =
      Web.chi (τ = leftMiddleColour true σ (τ (.inl (.inl false)))) *
        (-(P.r (σ false) : R) * (((P.r (τ (.inl (.inl false))))⁻¹ : Rˣ) : R)) :=
  (chosenIn_entry (P := P) (k := k) .left true _ _ (endColour_adm .left true σ)).trans
    (inState_one σ τ)

private theorem rightRow_zero (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    rightOutMatrix (P := P) (k := k) false (rightMiddleColour false σ (σ false)) τ =
      Web.chi (τ = endColour .right false σ) :=
  (chosenOut_entry (P := P) (k := k) .right false _ _
    (rightMiddleColour_adm false σ (σ false))).trans (outState_zero σ τ)

private theorem rightRow_one (σ : Bool → Bool) (z : Bool) (τ : Bool ⊕ Bool → Bool) :
    rightOutMatrix (P := P) (k := k) true (rightMiddleColour true σ z) τ =
      Web.chi (z = σ true ∧ τ = endColour .right true σ) *
        ((P.r (σ true) : R) * (((P.r (σ false))⁻¹ : Rˣ) : R)) :=
  (chosenOut_entry (P := P) (k := k) .right true _ _
    (rightMiddleColour_adm true σ z)).trans (outState_one σ z τ)

private theorem middleOut_row (v : Bool) (σ : Bool → Bool) (z : Bool) (τ : Bool ⊕ Bool → Bool) :
    (middleMatrix (R := R) v ⬝ rightOutMatrix (P := P) (k := k) v) (leftMiddleColour v σ z) τ =
      (parity (overlapOdd (usedVertex v)) : R) *
        rightOutMatrix (P := P) (k := k) v (rightMiddleColour v σ z) τ := by
  have h (u : OverlapArcs → Bool) :
      u ∘ overlapLabels = leftMiddleColour v σ z ↔ u = rightMiddleColour v σ z := by
    constructor
    · intro eq
      funext b
      simp [rightMiddleColour, ← eq]
    · intro eq
      funext b
      simp [rightMiddleColour, eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single (rightMiddleColour v σ z)]
  · simp [middleMatrix, leftMiddleColour_adm, (h _).mpr rfl, Web.chi]
  · intro u _ hu
    have hne : u ∘ overlapLabels ≠ leftMiddleColour v σ z := fun eq => hu ((h u).mp eq)
    simp [middleMatrix, Web.chi, hne]
  · simp

private theorem compositeMatrix_zero (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    compositeMatrix (P := P) (k := k) false (endColour .left false σ) τ =
      Web.chi (τ = endColour .right false σ) := by
  unfold compositeMatrix
  rw [Matrix.mul_apply, Finset.sum_eq_single (leftMiddleColour false σ (σ false))]
  · rw [leftRow_zero, middleOut_row, rightRow_zero]
    simp [usedVertex, overlapOdd, parity, Web.chi]
  · intro u _ hu
    rw [leftRow_zero]
    simp [Web.chi, hu]
  · simp

private theorem compositeMatrix_one (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    compositeMatrix (P := P) (k := k) true (endColour .left true σ) τ =
      Web.chi (τ = endColour .right true σ) := by
  unfold compositeMatrix
  rw [Matrix.mul_apply, Finset.sum_eq_single (leftMiddleColour true σ (σ true))]
  · rw [leftRow_one, middleOut_row, rightRow_one]
    have h : leftMiddleColour true σ (σ true) (.inl (.inl false)) = σ true := rfl
    rw [h]
    by_cases hτ : τ = endColour .right true σ
    · simp [usedVertex, overlapOdd, parity, Web.chi, hτ]
      calc
        _ = ((P.r (σ false) : R) * (((P.r (σ false))⁻¹ : Rˣ) : R)) *
          ((P.r (σ true) : R) * (((P.r (σ true))⁻¹ : Rˣ) : R)) := by ring
        _ = 1 := by rw [Units.mul_inv, Units.mul_inv, one_mul]
    · simp [Web.chi, hτ]
  · intro u _ hu
    rw [leftRow_one]
    by_cases hm : u = leftMiddleColour true σ (u (.inl (.inl false)))
    · have hne : u (.inl (.inl false)) ≠ σ true := fun hz =>
        hu (hm.trans (congrArg (leftMiddleColour true σ) hz))
      have hz := middleOut_row (P := P) (k := k) true σ (u (.inl (.inl false))) τ
      rw [rightRow_one] at hz
      have hz₀ : (middleMatrix (R := R) true ⬝ rightOutMatrix (P := P) (k := k) true) u τ = 0 := by
        calc
          _ = (middleMatrix (R := R) true ⬝ rightOutMatrix (P := P) (k := k) true)
              (leftMiddleColour true σ (u (.inl (.inl false)))) τ := by
                exact congrArg (fun s => (middleMatrix (R := R) true ⬝
                  rightOutMatrix (P := P) (k := k) true) s τ) hm
          _ = 0 := by rw [hz]; simp [Web.chi, hne]
      rw [hz₀, mul_zero]
    · simp [Web.chi, hm]
  · simp

-- Converting the two placed blocks to color matrices unfolds the dependent cut coordinates.
set_option maxHeartbeats 2000000 in
private theorem moving_entry (v : Bool) (σ τ : Bool ⊕ Bool → Bool) :
    ((movingEquiv (P := P) (k := k)).hom.f ((), v) ((), v)).val
      (σ ∘ cast (congrArg FoamCat.E (end_obj .left v)))
      (τ ∘ cast (congrArg FoamCat.E (end_obj .right v))) =
      compositeMatrix (P := P) (k := k) v σ τ := by
  cases v
  · rw [moving_block, FoamCat.comp_val, FoamCat.comp_val]
    change (leftInMatrix (P := P) (k := k) false ⬝
      ((overlapBlock (P := P) (k := k) (usedVertex false)).hom.val ⬝
        rightOutMatrix (P := P) (k := k) false)) σ τ = _
    have hM : (overlapBlock (P := P) (k := k) (usedVertex false)).hom.val =
        middleMatrix (R := R) false :=
      funext fun s => funext fun t => overlapBlock_entry (P := P) (k := k) (usedVertex false) s t
    rw [hM]
    rfl
  · rw [moving_block, FoamCat.comp_val, FoamCat.comp_val]
    change (leftInMatrix (P := P) (k := k) true ⬝
      ((overlapBlock (P := P) (k := k) (usedVertex true)).hom.val ⬝
        rightOutMatrix (P := P) (k := k) true)) σ τ = _
    have hM : (overlapBlock (P := P) (k := k) (usedVertex true)).hom.val =
        middleMatrix (R := R) true :=
      funext fun s => funext fun t => overlapBlock_entry (P := P) (k := k) (usedVertex true) s t
    rw [hM]
    rfl

omit [Invertible (2 : R)] in
private theorem matrix_indicator_row {I J K : Type} [Fintype J]
    (A : Matrix I J R) (B : Matrix J K R) (i : I) (u : J) (t : K)
    (h : ∀ j, A i j = Web.chi (j = u)) :
    (A ⬝ B) i t = B u t := by
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · simp [h, Web.chi]
  · intro j _ hj
    simp [h, Web.chi, hj]
  · simp

private theorem endReading_mat (v : Bool) :
    (endBlock (P := P) (k := k) .left v).hom ≫
      (movingEquiv (P := P) (k := k)).hom.f ((), v) ((), v) =
      (endBlock (P := P) (k := k) .right v).hom := by
  cases v
  · apply FoamCat.hom_ext
    rw [FoamCat.comp_val]
    ext σ τ
    have h (b : Bool ⊕ Bool → Bool) :
        (endBlock (P := P) (k := k) .left false).hom.val σ b =
          Web.chi (b = endColour .left false σ) := endBlock_entry .left false σ b
    erw [matrix_indicator_row _ _ _ _ _ h, moving_entry false, compositeMatrix_zero]
    exact (endBlock_entry .right false σ τ).symm
  · apply FoamCat.hom_ext
    rw [FoamCat.comp_val]
    ext σ τ
    have h (b : Bool ⊕ Bool → Bool) :
        (endBlock (P := P) (k := k) .left true).hom.val σ b =
          Web.chi (b = endColour .left true σ) := endBlock_entry .left true σ b
    erw [matrix_indicator_row _ _ _ _ _ h, moving_entry true, compositeMatrix_one]
    exact (endBlock_entry .right true σ τ).symm

private theorem endIso_hom_at (site : Site) (v : Bool) :
    (endIso (P := P) (k := k) site).hom.f v ((), v) = (endBlock site v).hom := by
  change MatIndex.coordinateHom (M := (uncutEnd (P := P) (k := k)).X)
    (N := (site.contracted (P := P) (k := k)).complex.X)
    endVertex (endBlock site) v (endVertex v) = _
  rw [MatIndex.coordinateHom]
  erw [dite_eq_left rfl]
  simp

private theorem offEnd_zero {f : uncutEnd (P := P) (k := k) ⟶
    (Site.right.contracted (P := P) (k := k)).complex} (v w : Bool) (h : v ≠ w) :
    f.f v ((), w) = 0 := by
  by_contra hn
  have hd := f.deg v ((), w) hn
  cases v <;> cases w
  · exact h rfl
  · exact (show (1 : ℤ) ≠ 0 + 0 by decide) hd
  · exact (show (0 : ℤ) ≠ 1 + 0 by decide) hd
  · exact h rfl

private theorem moving_after_endIso :
    (endIso (P := P) (k := k) .left).hom ≫ (movingEquiv (P := P) (k := k)).hom =
      (endIso (P := P) (k := k) .right).hom := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (v : Bool) (((), w) : Unit × Bool) => ?_
  by_cases h : v = w
  · subst w
    rw [Cx.comp_f, endIso_hom_at]
    change (MatIndex.coordinateHom (M := (uncutEnd (P := P) (k := k)).X)
      (N := (Site.left.contracted (P := P) (k := k)).complex.X)
      endVertex (endBlock .left) ≫ (movingEquiv (P := P) (k := k)).hom.f) v ((), v) = _
    erw [MatIndex.coordinateHom_comp]
    exact endReading_mat v
  · exact (offEnd_zero (f := (endIso .left).hom ≫ movingEquiv.hom) v w h).trans
      (offEnd_zero (f := (endIso .right).hom) v w h).symm

/-- The full raw overlapping clip agrees with the stationary one-crossing
cylinder on both degrees, over the generated foam matrices. -/
theorem moving_eq_stationary :
    (movingEquiv (P := P) (k := k)).hom = (stationaryIso (P := P) (k := k)).hom := by
  apply (cancel_epi (endIso (P := P) (k := k) .left).hom).mp
  simpa [stationaryIso, ← Category.assoc] using (moving_after_endIso (P := P) (k := k))

/-- The reverse direction is the geometric order of the reference MM9
levels. Its clip agrees up to homotopy with the same closing cylinder. -/
theorem moving_reverse_comparison :
    Cx.Homotopic (movingEquiv (P := P) (k := k)).inv (stationaryIso (P := P) (k := k)).inv := by
  have h := ((movingEquiv (P := P) (k := k)).hom_inv).comp_right stationaryIso.inv
  rw [moving_eq_stationary, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id] at h
  exact h

end ExoticS4.Gl2.Tangle.MovieMove.MM9
