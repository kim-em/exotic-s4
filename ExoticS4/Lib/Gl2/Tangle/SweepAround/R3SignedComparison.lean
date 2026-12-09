/- The comparison of the two RIII sweep passages, MWW Proposition 3.13, lines 686–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3ChainEquations
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3TransportedDifferential
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3ChainEquations

/-!
# The equal-grade components of the two RIII sweep passages

An entry of a sweep map between two resolutions is the sum, over the summands of the delooped cubes
at these resolutions, of a projection, a matching entry and an inclusion. The projections and
inclusions do not depend on the crossing signs, so `matchingEntry_eq_phase_mul` gives the comparison
of the two passages before delooping, `sweepEqualGradeEntry_eq_phase_smul`.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open CategoryTheory SweepAround

set_option backward.isDefEq.respectTransparency false

section Coordinates

variable {A : Type*} [Category A] [Preadditive A]

private theorem expansionInv_comp (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) {N : Mat_ A} (f : K.X ⟶ N)
    (p : (Cx.expandedX K Y).ι) (j : N.ι) :
    (Cx.expansionInv K Y e ≫ f) p j = (e p.1).inv p.2 PUnit.unit ≫ f p.1 j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single p.1]
  · simp [Cx.expansionInv]
  · intro b _ hb
    simp only [Cx.expansionInv, dite_eq_right hb.symm, Limits.zero_comp]
  · simp

private theorem comp_expansionHom (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) {N : Mat_ A} (f : N ⟶ K.X)
    (p : (Cx.expandedX K Y).ι) (j : N.ι) :
    (f ≫ Cx.expansionHom K Y e) j p = f j p.1 ≫ (e p.1).hom PUnit.unit p.2 := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single p.1]
  · simp [Cx.expansionHom]
  · intro b _ hb
    simp only [Cx.expansionHom, dite_eq_right hb, Limits.comp_zero]
  · simp

private theorem comp_coordinateInv {M N Q : Mat_ A} (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    (f : Q ⟶ N) (j : Q.ι) (i : M.ι) :
    (f ≫ MatIndex.coordinateInv e c) j i = f j (e i) ≫ (c i).inv := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single (e i)]
  · simp [MatIndex.coordinateInv]
  · intro b _ hb
    simp only [MatIndex.coordinateInv, dite_eq_right hb.symm, Limits.comp_zero]
  · simp

private theorem reindex_comp (K : Cx A) (I : Type) [Fintype I] (e : I ≃ K.X.ι) {N : Mat_ A}
    (f : K.X ⟶ N) (i : I) (j : N.ι) :
    ((Cx.reindexIso K I e).hom.f ≫ f) i j = f (e i) j :=
  (MatIndex.coordinateHom_comp (M := (Cx.reindex K I e).X) e (fun _ => Iso.refl _) f i j).trans
    (Category.id_comp _)

private theorem comp_reindex (K : Cx A) (I : Type) [Fintype I] (e : I ≃ K.X.ι) {N : Mat_ A}
    (f : N ⟶ K.X) (j : N.ι) (i : I) :
    (f ≫ (Cx.reindexIso K I e).inv.f) j i = f j (e i) :=
  (comp_coordinateInv (M := (Cx.reindex K I e).X) e (fun _ => Iso.refl _) f j i).trans
    (Category.comp_id _)

end Coordinates

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private abbrev matchingObj (P : Pigments R) (k : Type) (w p q r : Bool) (i : ResolvedState) :
    FoamCat P k (Fin 3) :=
  ⟨Fin 3, matchingWeb w i.val.resolution,
    degree ((p, q), r) i.val.resolution + i.val.shift.degree⟩

private def cubeInclusion (w p q r : Bool) (i : ResolvedState)
    (a : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    matchingObj P k w p q r i ⟶ (signedWord (P := P) (k := k) w p q r).complex.X.X a :=
  (matchingCxIso (P := P) (k := k) w p q r).hom.f i a

private def cubeProjection (w p q r : Bool) (i : ResolvedState)
    (a : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X a ⟶ matchingObj P k w p q r i :=
  (matchingCxIso (P := P) (k := k) w p q r).inv.f a i

open Classical in
private theorem cubeInclusion_eq (w p q r : Bool) (i : ResolvedState)
    (a : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    cubeInclusion w p q r i a = if h : (stateIndex w p q r i).1 = a then
      ((stateMatchingIso w p q r i).hom ≫
        (signedDeloopVertexIso w p q r (stateIndex w p q r i).1).inv
          (stateIndex w p q r i).2 PUnit.unit) ≫
        eqToHom (congrArg (signedWord (P := P) (k := k) w p q r).complex.X.X h) else 0 := by
  let K := namedDelooped (P := P) (k := k) w p q r
  let Y := matchingFamily (P := P) (k := k) w p q r
  let e := matchingFamilyIso (P := P) (k := k) w p q r
  have h : cubeInclusion w p q r i a = (stateMatchingIso w p q r i).hom ≫
      (signedDeloopIso (P := P) (k := k) w p q r).inv.f (stateIndex w p q r i) a := by
    let d := (signedDeloopIso (P := P) (k := k) w p q r).inv.f
    let g := (Cx.reindexIso (signedDeloopedComplex w p q r) ResolvedState
      (stateIndexEquiv (P := P) (k := k) w p q r)).hom.f
    refine (reindex_comp (Cx.expand K Y e) ResolvedState (Equiv.sigmaPUnit ResolvedState).symm
      (Cx.expansionInv K Y e ≫ g ≫ d) i a).trans ?_
    refine (expansionInv_comp K Y e (g ≫ d) ⟨i, PUnit.unit⟩ a).trans ?_
    exact congrArg ((stateMatchingIso w p q r i).hom ≫ ·) (reindex_comp _ _ _ d i a)
  rw [h]
  change _ ≫ Cx.expansionInv _ _ _ _ _ = _
  unfold Cx.expansionInv
  split_ifs with h'
  · exact (Category.assoc _ _ _).symm
  · exact Limits.comp_zero

open Classical in
private theorem cubeProjection_eq (w p q r : Bool) (i : ResolvedState)
    (a : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    cubeProjection w p q r i a = if h : a = (stateIndex w p q r i).1 then
      eqToHom (congrArg (signedWord (P := P) (k := k) w p q r).complex.X.X h) ≫
        (signedDeloopVertexIso w p q r (stateIndex w p q r i).1).hom
          PUnit.unit (stateIndex w p q r i).2 ≫ (stateMatchingIso w p q r i).inv else 0 := by
  let K := namedDelooped (P := P) (k := k) w p q r
  let Y := matchingFamily (P := P) (k := k) w p q r
  let e := matchingFamilyIso (P := P) (k := k) w p q r
  have h : cubeProjection w p q r i a =
      (signedDeloopIso (P := P) (k := k) w p q r).hom.f a (stateIndex w p q r i) ≫
        (stateMatchingIso w p q r i).inv := by
    let d := (signedDeloopIso (P := P) (k := k) w p q r).hom.f
    let g := (Cx.reindexIso (signedDeloopedComplex w p q r) ResolvedState
      (stateIndexEquiv (P := P) (k := k) w p q r)).inv.f
    refine (comp_reindex (Cx.expand K Y e) ResolvedState (Equiv.sigmaPUnit ResolvedState).symm
      ((d ≫ g) ≫ Cx.expansionHom K Y e) a i).trans ?_
    refine (comp_expansionHom K Y e (d ≫ g) ⟨i, PUnit.unit⟩ a).trans ?_
    exact congrArg (· ≫ (stateMatchingIso w p q r i).inv) (comp_reindex _ _ _ d a i)
  rw [h]
  change Cx.expansionHom _ _ _ _ _ ≫ _ = _
  unfold Cx.expansionHom
  split_ifs with h'
  · exact Category.assoc _ _ _
  · exact Limits.zero_comp

private theorem comp_eqToHom_cast {X Y : FoamCat P k (Fin 3)} {W : Web (Fin 3) Arcs} {n : ℤ}
    (h : Y = ⟨Arcs, W, n⟩) (f : X ⟶ Y) (σ : X.E → Bool) (τ : Arcs → Bool) :
    f.val σ (τ ∘ Equiv.cast (congrArg FoamCat.E h)) = (f ≫ eqToHom h).val σ τ := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

private theorem eqToHom_comp_cast {X Y : FoamCat P k (Fin 3)} {W : Web (Fin 3) Arcs} {n : ℤ}
    (h : Y = ⟨Arcs, W, n⟩) (f : Y ⟶ X) (σ : X.E → Bool) (τ : Arcs → Bool) :
    f.val (τ ∘ Equiv.cast (congrArg FoamCat.E h)) σ = (eqToHom h.symm ≫ f).val τ σ := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The inclusion of a summand in the cube, which does not depend on the crossing signs. -/
private def inclusionValue (P : Pigments R) (w : Bool) (i : ResolvedState) (x : SweepResolution)
    (b : SweepResolution) (τ : Arcs → Bool) : R :=
  if i.val.resolution = x then
    ∑ t : Bool, inclusionFactor P i.val.shift t * Web.chi (τ = colour w x b t) else 0

/-- The projection of the cube to a summand, which does not depend on the crossing signs. -/
private def projectionValue (P : Pigments R) (w : Bool) (i : ResolvedState) (x : SweepResolution)
    (b : SweepResolution) (τ : Arcs → Bool) : R :=
  if i.val.resolution = x then
    ∑ t : Bool, projectionFactor P i.val.shift t * Web.chi (τ = colour w x b t) else 0

private theorem state_eq_iff (w p q r : Bool) (i : ResolvedState) (x : SweepResolution) :
    (stateIndex (P := P) (k := k) w p q r i).1 = sweepResolutionIndex w p q r x ↔
      i.val.resolution = x := by
  rw [stateIndex_first]
  exact (sweepResolutionIndex_bijective w p q r).injective.eq_iff

private theorem cube_obj (w p q r : Bool) (x : SweepResolution) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X (sweepResolutionIndex w p q r x) =
      ⟨Arcs, resolution w x.1.1 x.1.2 x.2, degree ((p, q), r) x⟩ := by
  rw [sweepResolutionIndex_obj, resolved_degree]

private theorem cubeInclusion_apply (w p q r : Bool) (i : ResolvedState) (x b : SweepResolution)
    (τ : Arcs → Bool) :
    (cubeInclusion (P := P) (k := k) w p q r i (sweepResolutionIndex w p q r x)).val (bit b)
      (τ ∘ Equiv.cast (congrArg FoamCat.E
        (sweepResolutionIndex_obj (P := P) (k := k) w p q r x))) =
        inclusionValue P w i x b τ := by
  refine (comp_eqToHom_cast (cube_obj w p q r x) _ _ _).trans ?_
  rw [cubeInclusion_eq, inclusionValue]
  by_cases h : i.val.resolution = x
  · subst h
    rw [dite_eq_left ((state_eq_iff (P := P) (k := k) w p q r i _).mpr rfl), ite_eq_left rfl,
      Category.assoc, eqToHom_trans, ← state_inclusion (k := k) w p q r i b τ]
  · rw [dite_eq_right (mt (state_eq_iff (P := P) (k := k) w p q r i x).mp h), ite_eq_right h,
      Limits.zero_comp]
    rfl

private theorem cubeProjection_apply (w p q r : Bool) (i : ResolvedState) (x b : SweepResolution)
    (τ : Arcs → Bool) :
    (cubeProjection (P := P) (k := k) w p q r i (sweepResolutionIndex w p q r x)).val
      (τ ∘ Equiv.cast (congrArg FoamCat.E
        (sweepResolutionIndex_obj (P := P) (k := k) w p q r x))) (bit b) =
        projectionValue P w i x b τ := by
  refine (eqToHom_comp_cast (cube_obj w p q r x) _ _ _).trans ?_
  rw [cubeProjection_eq, projectionValue]
  by_cases h : i.val.resolution = x
  · subst h
    rw [dite_eq_left ((state_eq_iff (P := P) (k := k) w p q r i _).mpr rfl).symm, ite_eq_left rfl,
      eqToHom_trans_assoc, ← state_projection (k := k) w p q r i b τ]
  · rw [dite_eq_right (fun h' => h
      ((state_eq_iff (P := P) (k := k) w p q r i x).mp h'.symm)), ite_eq_right h,
      Limits.comp_zero]
    rfl

private theorem bit_bijective : Function.Bijective bit := by
  constructor
  · rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
    exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)
  · intro σ
    refine ⟨((σ 0, σ 1), σ 2), funext fun c => ?_⟩
    fin_cases c <;> rfl

private theorem comp_diagonal_apply {X Y : FoamCat P k (Fin 3)} {s r : Bool} {i j : ResolvedState}
    (f : X ⟶ matchingObj P k false s s r i)
    (m : matchingObj P k false s s r i ⟶ matchingObj P k true r s s j)
    (g : matchingObj P k true r s s j ⟶ Y) (σ : X.E → Bool) (τ : Y.E → Bool) :
    (f ≫ m ≫ g).val σ τ = ∑ b : SweepResolution,
      f.val σ (bit b) * (m.val (bit b) (bit b) * g.val (bit b) τ) := by
  rw [comp_comp_apply]
  refine Eq.trans (Finset.sum_congr rfl fun ρ _ => Finset.sum_eq_single ρ (fun ρ' _ h => ?_)
    (by simp)) ((Equiv.ofBijective bit bit_bijective).sum_comp
      (fun ρ => f.val σ ρ * (m.val ρ ρ * g.val ρ τ))).symm
  rw [matching_diagonal m ρ ρ' h.symm, zero_mul, mul_zero]

/-- The entries before delooping are determined by the matching entries, through inclusions and
projections that do not depend on the crossing signs. -/
private theorem resolutionEntry_sum (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (x y : SweepResolution) (σ τ : Arcs → Bool) :
    sweepResolutionEntry s r F x y σ τ =
      ∑ i : ResolvedState, ∑ j : ResolvedState, ∑ b : SweepResolution,
        projectionValue P false i x b σ *
          ((matchingEntry s r F i j).val (bit b) (bit b) * inclusionValue P true j y b τ) := by
  let e := matchingCxIso (P := P) (k := k) false s s r
  let d := matchingCxIso (P := P) (k := k) true r s s
  let a := sweepResolutionIndex (P := P) (k := k) false s s r x
  let c := sweepResolutionIndex (P := P) (k := k) true r s s y
  have hF : F = e.inv ≫ matchingMap s r F ≫ d.hom := by
    simp [matchingMap, e, d]
  have h : F.f a c = ∑ i : ResolvedState, ∑ j : ResolvedState,
      cubeProjection false s s r i a ≫ mapEntry s r F i j ≫ cubeInclusion true r s s j c := by
    refine (congrArg (fun G : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex => G.f a c) hF).trans ?_
    refine (Mat_.comp_apply e.inv.f ((matchingMap s r F).f ≫ d.hom.f) a c).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (congrArg (cubeProjection false s s r i a ≫ ·)
      (Mat_.comp_apply (matchingMap s r F).f d.hom.f i c)).trans ?_
    exact Preadditive.comp_sum _ _ _
  unfold sweepResolutionEntry
  change (F.f a c).val _ _ = _
  rw [h, val_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_diagonal_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [matchingEntry_val, cubeProjection_apply, cubeInclusion_apply]

private theorem parallel_unique (i : ResolvedState)
    (h : i.val.resolution = parallel.resolution) : i = parallelState := by
  obtain ⟨⟨x, sh⟩, hi⟩ := i
  change x = parallel.resolution at h
  subst h
  cases sh
  · rfl
  · exact absurd (high_mem _ hi) (by decide)
  · exact absurd (low_mem _ hi) (by decide)

private theorem colour_injective (w : Bool) (x b c : SweepResolution) (t : Bool)
    (h : colour w x b t = colour w x c t) : b = c := by
  apply bit_bijective.injective
  funext i
  rw [← colour_cut w x b t i, ← colour_cut w x c t i, h]

/-- At the parallel resolution the matching entry is the entry before delooping. -/
private theorem parallel_entry (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (b : SweepResolution) :
    sweepResolutionEntry s r F parallel.resolution parallel.resolution
        (colour false parallel.resolution b false) (colour true parallel.resolution b false) =
      (matchingEntry s r F parallelState parallelState).val (bit b) (bit b) := by
  have hp (i : ResolvedState) (hi : i ≠ parallelState) (c : SweepResolution) (τ : Arcs → Bool) :
      projectionValue P false i parallel.resolution c τ = 0 ∧
        inclusionValue P true i parallel.resolution c τ = 0 :=
    ⟨ite_eq_right (mt (parallel_unique i) hi), ite_eq_right (mt (parallel_unique i) hi)⟩
  have hv (c : SweepResolution) :
      projectionValue P false parallelState parallel.resolution c
          (colour false parallel.resolution b false) = Web.chi (b = c) ∧
        inclusionValue P true parallelState parallel.resolution c
          (colour true parallel.resolution b false) = Web.chi (b = c) := by
    constructor
    · refine (ite_eq_left rfl).trans ?_
      simp only [Fintype.sum_bool, parallelState, parallel, projectionFactor, ite_true, zero_mul,
        Bool.false_eq_true, ite_false, one_mul, zero_add]
      exact Web.chi_congr ⟨colour_injective _ _ _ _ _, fun h => h ▸ rfl⟩
    · refine (ite_eq_left rfl).trans ?_
      simp only [Fintype.sum_bool, parallelState, parallel, inclusionFactor, ite_true, zero_mul,
        Bool.false_eq_true, ite_false, one_mul, zero_add]
      exact Web.chi_congr ⟨colour_injective _ _ _ _ _, fun h => h ▸ rfl⟩
  rw [resolutionEntry_sum, Finset.sum_eq_single parallelState, Finset.sum_eq_single parallelState,
    Finset.sum_eq_single b]
  · rw [(hv b).1, (hv b).2, Web.chi_pos rfl, one_mul, mul_one]
  · intro c _ hc
    rw [(hv c).1, Web.chi_neg hc.symm, zero_mul]
  · simp
  · intro j _ hj
    exact Finset.sum_eq_zero fun c _ => by rw [(hp j hj c _).2, mul_zero, mul_zero]
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => by
      rw [(hp i hi c _).1, zero_mul]
  · simp

/-- **MWW Proposition 3.13** (lines 686–694) in the smoothing coordinates of the signed cubes. Let
`F` and `G` be filtered chain maps for the two passages of the sweep RIII move that agree on the
parallel resolution (lines 612–621). Their components preserving the external degree agree up to
the sign of the first external turnbacks. -/
theorem sweepEqualGradeEntry_eq_phase_smul (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) :
    sweepEqualGradeEntry true r F x y =
      sweepExternalPhase (R := R) x y • sweepEqualGradeEntry false r G x y := by
  have hp : (matchingEntry true r F parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) =
      (matchingEntry false r G parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) :=
    (parallel_entry true r F _).symm.trans
      ((congrFun (congrFun hpar _) _).trans (parallel_entry false r G _))
  refine (sweepEqualGradeEntry_signed_comparison_iff true r F G).mpr (fun x y hxy => ?_) x y
  ext σ τ
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (resolutionEntry_sum true r F x y σ τ).trans
    (Eq.trans ?_ (congrArg _ (resolutionEntry_sum false r G x y σ τ)).symm)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => ?_
  by_cases hi : i.val.resolution = x
  · by_cases hj : j.val.resolution = y
    · subst hi hj
      rw [matchingEntry_eq_phase_mul r F G hF hG hp i j hxy b]
      ring
    · simp only [inclusionValue, ite_eq_right hj, mul_zero]
  · simp only [projectionValue, ite_eq_right hi, zero_mul, mul_zero]

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
