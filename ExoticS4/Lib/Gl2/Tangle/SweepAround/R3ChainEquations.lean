/- The chain equations of filtered sweep RIII maps, MWW Proposition 3.13, lines 686–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientCertificate
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3TransportedDifferential
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PivotFiltration
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientCertificate
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching
import all ExoticS4.Lib.Gl2.Tangle.SweepAround.R3TransportedDifferential

/-!
# Filtered sweep maps satisfy the normalized chain equations

Let `F` be a filtered chain map between the signed cubes of the two sides of the sweep RIII move.
Its entries between matching webs are multiples of the undotted generators, and vanish where the
degrees do not allow one. The entries of the differential are known from
`matchingDifferential_eq_coefficient`, so the equation `d F = F d` becomes `chainEquation = 0` once
the power of the quantum unit is cancelled. This is `exists_coefficients`. With the finite check
`coefficient_eq_phase_mul` it gives the comparison of the two passages in MWW Proposition 3.13,
`matchingEntry_eq_phase_mul`.
-/

public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open CategoryTheory SweepAround

set_option backward.isDefEq.respectTransparency false

section Finite

variable {R : Type} [CommRing R]

private theorem sum_variables (r : Bool) (f : Variable → R) :
    ∑ i, f (variableAt r i) = ((coefficientVariables r).map f).sum := by
  have h : ((coefficientVariables r).map f).sum =
      ∑ i, f ((coefficientVariables r).get i) := by
    rw [← List.sum_ofFn]
    congr 1
    exact (congrArg (List.map f) (List.ofFn_get _)).symm.trans List.map_ofFn
  rw [h]
  exact (finCongr (coefficientVariables_length r)).symm.sum_comp
    (fun i => f ((coefficientVariables r).get i))

private theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → R) :
    (l.map fun a => if p a then f a else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- The degree condition for an undotted generator between two summands. -/
private def generates (s r : Bool) (x y : State) : Bool :=
  decide (degree ((s, s), r) x.resolution = degree ((r, s), s) y.resolution) &&
    decide (external false ((s, s), r) x.resolution ≤ external true ((r, s), s) y.resolution) &&
    decide (y.shift.degree - x.shift.degree = 3 - ((cycles x y).length : ℤ))

deriving instance DecidableEq for Variable

private def checkSelect (r back : Bool) : Bool :=
  states.all fun x => states.all fun y =>
    (coefficientVariables r).filter (fun v => v.back == back && v.source == x && v.target == y) ==
      if generates (!back) r x y then [⟨back, x, y, none⟩] else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Compare the list of generators with the degree condition at all pairs of summands.
private theorem checkSelect_true (r back : Bool) : checkSelect r back = true := by
  cases r <;> cases back <;> decide +kernel

private theorem variables_states (r : Bool) :
    ∀ v ∈ coefficientVariables r, v.source ∈ states ∧ v.target ∈ states := by
  cases r <;> decide +kernel

private theorem differential_low_high (w : Bool) (signs : SweepResolution) (x y : State)
    (b : SweepResolution) (h : 1 + y.shift.degree - x.shift.degree < 0) :
    differential w signs x y b = 0 := by
  obtain ⟨x, sx⟩ := x
  obtain ⟨y, sy⟩ := y
  cases sx <;> cases sy <;> simp [CircleShift.degree] at h
  simp [differential, edgeCoefficient]

private theorem entry_mul (φ : Coeff →+* R) (back : Bool) (x y : State) (b : SweepResolution)
    (v : Variable) (c : R) : φ (entry back x y b v) * c =
      if v.back == back && v.source == x && v.target == y then φ (weight v b) * c else 0 := by
  unfold entry
  split_ifs
  · rfl
  · rw [map_zero, zero_mul]

private theorem coefficient_generator (φ : Coeff →+* R) (r : Bool) (a : Variable → R)
    (back : Bool) (i j : ResolvedState) (b : SweepResolution) :
    coefficient φ r (fun n => a (variableAt r n)) back i.val j.val b =
      if generates (!back) r i.val j.val then
        φ (weight ⟨back, i.val, j.val, none⟩ b) * a ⟨back, i.val, j.val, none⟩ else 0 := by
  have hc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (checkSelect_true r back)
    i.val i.property) j.val j.property)
  calc
    _ = ((coefficientVariables r).map fun v =>
        if v.back == back && v.source == i.val && v.target == j.val then
          φ (weight v b) * a v else 0).sum := by
      rw [← sum_variables r (fun v =>
        if v.back == back && v.source == i.val && v.target == j.val then
          φ (weight v b) * a v else 0), coefficient, read]
      exact Finset.sum_congr rfl fun n _ =>
        entry_mul φ back i.val j.val b (variableAt r n) (a (variableAt r n))
    _ = _ := by
      rw [sum_filter, hc]
      split_ifs <;> simp

/-- One matching generator in the two composites with the differentials. -/
private theorem chain_generator (r back : Bool) (i j : ResolvedState) (b : SweepResolution)
    (v : Variable) (hs : v.source ∈ states) (ht : v.target ∈ states) :
    chain r back i.val j.val b v =
      ∑ z : ResolvedState, differential false ((!back, !back), r) i.val z.val b *
          entry back z.val j.val b v -
        ∑ z : ResolvedState, entry back i.val z.val b v *
          differential true ((r, !back), !back) z.val j.val b := by
  have h₁ : ∑ z : ResolvedState, differential false ((!back, !back), r) i.val z.val b *
      entry back z.val j.val b v = differential false ((!back, !back), r) i.val v.source b *
        entry back v.source j.val b v := by
    refine Finset.sum_eq_single (⟨v.source, hs⟩ : ResolvedState) (fun z _ hz => ?_) (by simp)
    have : v.source ≠ z.val := fun h => hz (Subtype.ext h.symm)
    simp [entry, this]
  have h₂ : ∑ z : ResolvedState, entry back i.val z.val b v *
      differential true ((r, !back), !back) z.val j.val b = entry back i.val v.target b v *
        differential true ((r, !back), !back) v.target j.val b := by
    refine Finset.sum_eq_single (⟨v.target, ht⟩ : ResolvedState) (fun z _ hz => ?_) (by simp)
    have : v.target ≠ z.val := fun h => hz (Subtype.ext h.symm)
    simp [entry, this]
  rw [h₁, h₂]
  unfold chain entry
  by_cases hb : v.back = back
  · by_cases h₃ : v.source = i.val <;> by_cases h₄ : v.target = j.val <;>
      simp [hb, h₃, h₄] <;> grind
  · simp [hb]

/-- The chain equation is the difference of the two composites of the coefficient matrix with
the differentials. -/
theorem chainEquation_eq (φ : Coeff →+* R) (r : Bool) (v : Fin 20 → R) (back : Bool)
    (i j : ResolvedState) (b : SweepResolution) :
    chainEquation φ r v back i.val j.val b =
      ∑ z : ResolvedState, φ (differential false ((!back, !back), r) i.val z.val b) *
          coefficient φ r v back z.val j.val b -
        ∑ z : ResolvedState, coefficient φ r v back i.val z.val b *
          φ (differential true ((r, !back), !back) z.val j.val b) := by
  have hv (n : Fin 20) := variables_states r (variableAt r n) (List.get_mem _ _)
  simp only [chainEquation, coefficient, read, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ResolvedState)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [chain_generator r back i j b _ (hv n).1 (hv n).2, map_sub, map_sum, map_sum, sub_mul,
    Finset.sum_mul, Finset.sum_mul]
  simp only [map_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun z _ => by ring

end Finite

section Maps

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem expansionHom_filtered {A : Type*} [Category A] [Preadditive A] (K : Cx A)
    (Y : K.X.ι → Mat_ A) (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) (g : K.X.ι → ℤ) :
    Filtered g (fun p : (Cx.expandedX K Y).ι => g p.1) (Cx.expandIso K Y e).hom.f := by
  intro i p h
  by_cases hp : i = p.1
  · exact hp ▸ le_rfl
  · exact (h (by simp only [Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
      dite_eq_right hp])).elim

private theorem expansionInv_filtered {A : Type*} [Category A] [Preadditive A] (K : Cx A)
    (Y : K.X.ι → Mat_ A) (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) (g : K.X.ι → ℤ) :
    Filtered (fun p : (Cx.expandedX K Y).ι => g p.1) g (Cx.expandIso K Y e).inv.f := by
  intro p i h
  by_cases hp : p.1 = i
  · exact hp ▸ le_rfl
  · exact (h (by simp only [Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
      dite_eq_right hp])).elim

/-- The MWW external degree on the signed cube (lines 672–683). -/
private abbrev cubeGrade (P : Pigments R) (k : Type) [CommRing k] [Algebra k R]
    (w p q r : Bool) : (signedWord (P := P) (k := k) w p q r).complex.X.ι → ℤ :=
  sweepExternalDegree w p q r ∘ (signedIndex w p q r).symm

private theorem cubeGrade_state (w p q r : Bool) (i : ResolvedState) :
    cubeGrade P k w p q r (stateIndex w p q r i).1 =
      external w ((p, q), r) i.val.resolution := by
  rw [stateIndex_first]
  simp only [cubeGrade, sweepResolutionIndex, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

private theorem matchingCxIso_hom_filtered (w p q r : Bool) :
    Filtered (fun i : ResolvedState => external w ((p, q), r) i.val.resolution)
      (cubeGrade P k w p q r) (matchingCxIso (P := P) (k := k) w p q r).hom.f := by
  let K := namedDelooped (P := P) (k := k) w p q r
  let Y := matchingFamily (P := P) (k := k) w p q r
  let e := matchingFamilyIso (P := P) (k := k) w p q r
  let g := fun i : ResolvedState => external w ((p, q), r) i.val.resolution
  let g' := fun a : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι =>
    cubeGrade P k w p q r a.1
  have h₁ : Filtered g (fun a : (Cx.expandedX K Y).ι => g a.1)
      (Cx.reindexIso (Cx.expand K Y e) ResolvedState
        (Equiv.sigmaPUnit ResolvedState).symm).hom.f :=
    coordinateHom_filtered _ _ fun _ => le_rfl
  have h₂ := expansionInv_filtered K Y e g
  have h₃ : Filtered g g' (Cx.reindexIso (signedDeloopedComplex w p q r) ResolvedState
      (stateIndexEquiv w p q r)).hom.f :=
    coordinateHom_filtered _ _ fun i => (cubeGrade_state w p q r i).ge
  have h₄ : Filtered g' (cubeGrade P k w p q r) (signedDeloopIso w p q r).inv.f :=
    expansionInv_filtered _ _ _ _
  exact h₁.comp (h₂.comp (h₃.comp h₄))

private theorem matchingCxIso_inv_filtered (w p q r : Bool) :
    Filtered (cubeGrade P k w p q r)
      (fun i : ResolvedState => external w ((p, q), r) i.val.resolution)
      (matchingCxIso (P := P) (k := k) w p q r).inv.f := by
  let K := namedDelooped (P := P) (k := k) w p q r
  let Y := matchingFamily (P := P) (k := k) w p q r
  let e := matchingFamilyIso (P := P) (k := k) w p q r
  let g := fun i : ResolvedState => external w ((p, q), r) i.val.resolution
  let g' := fun a : (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι =>
    cubeGrade P k w p q r a.1
  have h₁ : Filtered (fun a : (Cx.expandedX K Y).ι => g a.1) g
      (Cx.reindexIso (Cx.expand K Y e) ResolvedState
        (Equiv.sigmaPUnit ResolvedState).symm).inv.f :=
    coordinateInv_filtered _ _ fun _ => le_rfl
  have h₂ := expansionHom_filtered K Y e g
  have h₃ : Filtered g' g (Cx.reindexIso (signedDeloopedComplex w p q r) ResolvedState
      (stateIndexEquiv w p q r)).inv.f :=
    coordinateInv_filtered _ _ fun i => (cubeGrade_state w p q r i).le
  have h₄ : Filtered (cubeGrade P k w p q r) g' (signedDeloopIso w p q r).hom.f :=
    expansionHom_filtered _ _ _ _
  exact ((h₄.comp h₃).comp h₂).comp h₁

/-- A filtered sweep map stays filtered in the matching presentation. -/
private theorem matchingMap_filtered (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (hF : Filtered (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm) F.f) :
    Filtered (fun i : ResolvedState => external false ((s, s), r) i.val.resolution)
      (fun j : ResolvedState => external true ((r, s), s) j.val.resolution)
      (matchingMap s r F).f :=
  (matchingCxIso_hom_filtered false s s r).comp (hF.comp (matchingCxIso_inv_filtered true r s s))

/-- A foam between two matchings is a diagonal matrix. -/
private theorem matching_diagonal {w v : Bool} {x y : SweepResolution} {n m : ℤ}
    (f : (⟨Fin 3, matchingWeb w x, n⟩ : FoamCat P k (Fin 3)) ⟶ ⟨Fin 3, matchingWeb v y, m⟩)
    (σ τ : Fin 3 → Bool) (h : σ ≠ τ) : f.val σ τ = 0 := by
  by_contra hn
  exact h (f.property.supported σ τ hn).2.2.1

private theorem matching_comp {w v u : Bool} {x y z : SweepResolution} {n m l : ℤ}
    (f : (⟨Fin 3, matchingWeb w x, n⟩ : FoamCat P k (Fin 3)) ⟶ ⟨Fin 3, matchingWeb v y, m⟩)
    (g : (⟨Fin 3, matchingWeb v y, m⟩ : FoamCat P k (Fin 3)) ⟶ ⟨Fin 3, matchingWeb u z, l⟩)
    (σ : Fin 3 → Bool) : (f ≫ g).val σ σ = f.val σ σ * g.val σ σ := by
  rw [FoamCat.comp_val, Matrix.mul_apply]
  refine Finset.sum_eq_single σ (fun τ _ h => ?_) (by simp)
  rw [matching_diagonal f σ τ h.symm, zero_mul]

private def mapEntry (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (i j : ResolvedState) :
    (⟨Fin 3, matchingWeb false i.val.resolution,
      degree ((s, s), r) i.val.resolution + i.val.shift.degree⟩ : FoamCat P k (Fin 3)) ⟶
    ⟨Fin 3, matchingWeb true j.val.resolution,
      degree ((r, s), s) j.val.resolution + j.val.shift.degree⟩ :=
  (matchingMap s r F).f i j

private theorem matchingEntry_val (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (i j : ResolvedState) (σ τ : Fin 3 → Bool) :
    (matchingEntry s r F i j).val σ τ = (mapEntry s r F i j).val σ τ := by
  have h : (matchingEntry s r F i j).val = (mapEntry s r F i j).val := by
    unfold matchingEntry
    exact (eqToHom_comp_val _ _).trans (comp_eqToHom_val _ _)
  exact congrFun (congrFun h σ) τ

private theorem val_sum {X Y : FoamCat P k (Fin 3)} {ι : Type} (t : Finset ι) (f : ι → (X ⟶ Y))
    (σ : X.E → Bool) (τ : Y.E → Bool) : (∑ z ∈ t, f z).val σ τ = ∑ z ∈ t, (f z).val σ τ := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The chain map equation in the matching presentation, at one boundary colouring. -/
private theorem mapEntry_comm (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (i j : ResolvedState) (σ : Fin 3 → Bool) :
    ∑ z : ResolvedState, (matchingDifferential (P := P) (k := k) false s s r i z).val σ σ *
        (mapEntry s r F z j).val σ σ =
      ∑ z : ResolvedState, (mapEntry s r F i z).val σ σ *
        (matchingDifferential (P := P) (k := k) true r s s z j).val σ σ := by
  have h : ∑ z : ResolvedState, matchingDifferential (P := P) (k := k) false s s r i z ≫
      mapEntry s r F z j = ∑ z : ResolvedState, mapEntry s r F i z ≫
        matchingDifferential (P := P) (k := k) true r s s z j :=
    congrFun (congrFun (matchingMap s r F).comm i) j
  have h' := congrArg (fun f => f.val σ σ) h
  simp only [val_sum, matching_comp] at h'
  exact h'

private theorem mapEntry_weight (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶ (signedWord true r s s).complex)
    (hF : Filtered (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm) F.f)
    (i j : ResolvedState) :
    ∃ a : k, ∀ b : SweepResolution, (mapEntry s r F i j).val (bit b) (bit b) =
      (if generates s r i.val j.val then
        pigmentHom P (weight ⟨!s, i.val, j.val, none⟩ b) * algebraMap k R a else 0) *
          (quantumUnit P : R) ^ (Int.toNat (j.val.shift.degree - i.val.shift.degree)) := by
  by_cases hz : mapEntry s r F i j = 0
  · refine ⟨0, fun b => ?_⟩
    rw [hz, map_zero, mul_zero, ite_self, zero_mul]
    rfl
  have hfil := matchingMap_filtered s r F hF i j hz
  have hd : degree ((s, s), r) i.val.resolution = degree ((r, s), s) j.val.resolution := by
    have h := (matchingMap s r F).deg i j hz
    have hi := stateIndex_deg (P := P) (k := k) false s s r i
    have hj := stateIndex_deg (P := P) (k := k) true r s s j
    exact hi.symm.trans ((add_zero _).symm.trans (h.symm.trans hj))
  obtain ⟨a, ha⟩ := matchingEntry_weight s r F i j hd hfil
  refine ⟨a, fun b => ?_⟩
  rw [← matchingEntry_val, ha b]
  by_cases hq : j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
  · have hg : generates s r i.val j.val = true := by
      simpa [generates, hd, hq] using hfil
    have hn : Int.toNat (j.val.shift.degree - i.val.shift.degree) =
        3 - (cycles i.val j.val).length := by omega
    rw [ite_eq_left hq, ite_eq_left hg, hn]
    ring
  · have hg : ¬ generates s r i.val j.val = true := by simp [generates, hq]
    rw [ite_eq_right hq, ite_eq_right hg, zero_mul]

/-- The matching entries of filtered chain maps for the two passages are a solution of the
normalized chain equations, in units of the common quantum unit (MWW lines 672–694). -/
theorem exists_coefficients (r : Bool)
    (F : ∀ back : Bool, (signedWord (P := P) (k := k) false (!back) (!back) r).complex ⟶
      (signedWord true r (!back) (!back)).complex)
    (hF : ∀ back, Filtered
      (sweepExternalDegree false (!back) (!back) r ∘ (signedIndex false (!back) (!back) r).symm)
      (sweepExternalDegree true r (!back) (!back) ∘ (signedIndex true r (!back) (!back)).symm)
      (F back).f) :
    ∃ v : Fin 20 → k,
      (∀ back (i j : ResolvedState) b, (matchingEntry (!back) r (F back) i j).val (bit b) (bit b) =
        coefficient (pigmentHom P) r (fun n => algebraMap k R (v n)) back i.val j.val b *
          (quantumUnit P : R) ^ (Int.toNat (j.val.shift.degree - i.val.shift.degree))) ∧
      ∀ back (i j : ResolvedState) b,
        chainEquation (pigmentHom P) r (fun n => algebraMap k R (v n)) back i.val j.val b = 0 := by
  classical
  choose a ha using fun back => mapEntry_weight (!back) r (F back) (hF back)
  let c (x : Variable) : k :=
    if h : x.source ∈ states ∧ x.target ∈ states then
      a x.back ⟨x.source, h.1⟩ ⟨x.target, h.2⟩ else 0
  have hc (back : Bool) (i j : ResolvedState) (b : SweepResolution) :
      (mapEntry (!back) r (F back) i j).val (bit b) (bit b) =
        coefficient (pigmentHom P) r (fun n => algebraMap k R (c (variableAt r n)))
            back i.val j.val b *
          (quantumUnit P : R) ^ (Int.toNat (j.val.shift.degree - i.val.shift.degree)) := by
    rw [ha, coefficient_generator (pigmentHom P) r (fun x => algebraMap k R (c x)),
      Bool.not_not]
    simp only [c, i.property, j.property, and_self, dite_true]
  refine ⟨fun n => c (variableAt r n), fun back i j b => (matchingEntry_val ..).trans (hc ..),
    fun back i j b => ?_⟩
  let u : R := quantumUnit P
  let N := Int.toNat (1 + j.val.shift.degree - i.val.shift.degree)
  let C := coefficient (pigmentHom P) r (fun n => algebraMap k R (c (variableAt r n))) back
  have hC (x y : ResolvedState) (h : y.val.shift.degree - x.val.shift.degree < 0) :
      C x.val y.val b = 0 := by
    refine (coefficient_generator (pigmentHom P) r (fun x => algebraMap k R (c x))
      back x y b).trans (ite_eq_right fun hg => ?_)
    have hq := (Bool.and_eq_true_iff.mp hg).2
    have hl : (cycles x.val y.val).length ≤ 3 := List.length_filter_le _ _
    have := of_decide_eq_true hq
    omega
  have hcomm := mapEntry_comm (!back) r (F back) i j (bit b)
  simp only [matchingDifferential_eq_coefficient, hc] at hcomm
  have hl (z : ResolvedState) :
      pigmentHom P (differential false ((!back, !back), r) i.val z.val b) *
          u ^ (Int.toNat (1 + z.val.shift.degree - i.val.shift.degree)) *
        (C z.val j.val b * u ^ (Int.toNat (j.val.shift.degree - z.val.shift.degree))) =
      pigmentHom P (differential false ((!back, !back), r) i.val z.val b) * C z.val j.val b *
        u ^ N := by
    by_cases h₁ : 1 + z.val.shift.degree - i.val.shift.degree < 0
    · rw [differential_low_high _ _ _ _ _ h₁, map_zero]
      ring
    by_cases h₂ : j.val.shift.degree - z.val.shift.degree < 0
    · rw [hC z j h₂]
      ring
    rw [show N = Int.toNat (1 + z.val.shift.degree - i.val.shift.degree) +
      Int.toNat (j.val.shift.degree - z.val.shift.degree) by omega, pow_add]
    ring
  have hr (z : ResolvedState) :
      C i.val z.val b * u ^ (Int.toNat (z.val.shift.degree - i.val.shift.degree)) *
        (pigmentHom P (differential true ((r, !back), !back) z.val j.val b) *
          u ^ (Int.toNat (1 + j.val.shift.degree - z.val.shift.degree))) =
      C i.val z.val b * pigmentHom P (differential true ((r, !back), !back) z.val j.val b) *
        u ^ N := by
    by_cases h₁ : 1 + j.val.shift.degree - z.val.shift.degree < 0
    · rw [differential_low_high _ _ _ _ _ h₁, map_zero]
      ring
    by_cases h₂ : z.val.shift.degree - i.val.shift.degree < 0
    · rw [hC i z h₂]
      ring
    rw [show N = Int.toNat (z.val.shift.degree - i.val.shift.degree) +
      Int.toNat (1 + j.val.shift.degree - z.val.shift.degree) by omega, pow_add]
    ring
  rw [Finset.sum_congr rfl fun z _ => hl z, Finset.sum_congr rfl fun z _ => hr z,
    ← Finset.sum_mul, ← Finset.sum_mul] at hcomm
  rw [chainEquation_eq]
  exact sub_eq_zero.mpr (((quantumUnit P).isUnit.pow N).mul_right_cancel hcomm)

/-- The summand at the parallel resolution. -/
def parallelState : ResolvedState := ⟨parallel, by decide⟩

/-- MWW Proposition 3.13 (lines 686–694) in the matching presentation. Filtered chain maps for
the two passages that agree on the parallel resolution agree in every component preserving the
external degree, up to the sign of the first external turnbacks. -/
theorem matchingEntry_eq_phase_mul (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : (matchingEntry true r F parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution) =
      (matchingEntry false r G parallelState parallelState).val
        (bit parallel.resolution) (bit parallel.resolution))
    (i j : ResolvedState) (hij : sweepEqualGradePair i.val.resolution j.val.resolution)
    (b : SweepResolution) :
    (matchingEntry true r F i j).val (bit b) (bit b) =
      sweepExternalPhase (R := R) i.val.resolution j.val.resolution *
        (matchingEntry false r G i j).val (bit b) (bit b) := by
  obtain ⟨v, hv, hc⟩ := exists_coefficients r
    (fun back => match back with | false => F | true => G)
    (fun back => match back with | false => hF | true => hG)
  let C := coefficient (pigmentHom P) r (fun n => algebraMap k R (v n))
  let u (i j : ResolvedState) : R :=
    (quantumUnit P : R) ^ (Int.toNat (j.val.shift.degree - i.val.shift.degree))
  have h₀ (i j : ResolvedState) (b : SweepResolution) :
      (matchingEntry true r F i j).val (bit b) (bit b) = C false i.val j.val b * u i j :=
    hv false i j b
  have h₁ (i j : ResolvedState) (b : SweepResolution) :
      (matchingEntry false r G i j).val (bit b) (bit b) = C true i.val j.val b * u i j :=
    hv true i j b
  have hpar' : C false parallel parallel parallel.resolution =
      C true parallel parallel parallel.resolution :=
    ((quantumUnit P).isUnit.pow _).mul_right_cancel
      ((h₀ parallelState parallelState _).symm.trans
        (hpar.trans (h₁ parallelState parallelState _)))
  have hb : b ∈ resolutions := by
    obtain ⟨⟨b₁, b₂⟩, b₃⟩ := b
    cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have h := coefficient_eq_phase_mul (pigmentHom P) r _ hpar'
    (fun back x y b hx hy _ => hc back ⟨x, hx⟩ ⟨y, hy⟩ b) i.val j.val b i.property j.property hb hij
  refine (h₀ i j b).trans (Eq.trans ?_ (congrArg _ (h₁ i j b)).symm)
  rw [← pigmentHom_phase, ← mul_assoc]
  exact congrArg (· * u i j) h

end Maps

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
