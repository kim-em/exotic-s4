/- Interpret MWW (3.3)–(3.4), lines 624–694, in the actual shaded coordinates. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientData
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeEdges
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeSupport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePivots

/-!
# Actual web coordinates for the coefficient calculation

The computed colour extensions use the same cuts and admissibility as the
resolved webs. At the circle vertex the extension is the one used by the
actual subdivision cylinder.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

/-- The boundary labels in the computation are exactly the outgoing cuts of
the actual resolution, with their inherited order. -/
theorem cut_eq_out (w : Bool) (x : SweepResolution) (c : Fin 3) :
    cut c = (resolution w x.1.1 x.1.2 x.2).out c :=
  (resolution_out w x.1.1 x.1.2 x.2 c).symm

theorem cutLabel_cut (c : Fin 3) : cutLabel (cut c) = some c := by
  decide +revert

/-- The extension in the coefficient computation restricts to the specified
boundary colouring, including on the circle resolution. -/
theorem colour_cut (w : Bool) (x b : SweepResolution) (t : Bool) (c : Fin 3) :
    colour w x b t (cut c) = bit b c := by
  simp [colour, traceCut, cutLabel_cut]

private theorem colour_next_eq (w : Bool) (x b : SweepResolution) (t : Bool) (p : Arcs)
    (hp : cutLabel p = none) : colour w x b t (next w x p) = colour w x b t p := by
  obtain ⟨⟨a, b₁⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := b
  decide +revert

/-- Every colouring in the finite check is an admissible state on the actual
nine-arc web. -/
theorem colour_adm (w : Bool) (x b : SweepResolution) (t : Bool) :
    (resolution w x.1.1 x.1.2 x.2).Adm (colour w x b t) := by
  intro p hp
  rw [resolution_next]
  apply colour_next_eq
  cases h : cutLabel p with
  | none => rfl
  | some c =>
    have hcut (p : Arcs) (c : Fin 3) : cutLabel p = some c → cut c = p := by
      decide +revert
    exact (hp ⟨c, (cut_eq_out w x c).symm.trans (hcut p c h)⟩).elim

/-- The two colourings used to sum a split-circle term are the colour
extensions of the actual subdivision cylinder of the `101` vertex. -/
theorem colour_circle (w : Bool) (b : SweepResolution) (t : Bool) :
    colour w circleResolution b t = circleExpand w (Web.extend t (bit b)) := by
  funext p
  obtain ⟨⟨a, b⟩, c⟩ := b
  decide +revert

private theorem cut_eq_of_label (p : Arcs) (c : Fin 3) :
    cutLabel p = some c → cut c = p := by
  decide +revert

private theorem traceCut_colour {nextArc : Arcs → Arcs} {σ : Arcs → Bool}
    (hσ : ∀ p, cutLabel p = none → σ (nextArc p) = σ p)
    (n : ℕ) (p : Arcs) (c : Fin 3) (h : traceCut nextArc n p = some c) :
    σ p = σ (cut c) := by
  induction n generalizing p with
  | zero => exact congrArg σ (cut_eq_of_label p c h).symm
  | succ n ih =>
    cases hp : cutLabel p with
    | none =>
      have hc : traceCut nextArc n (nextArc p) = some c := by
        simpa only [traceCut, hp, Option.orElse_none] using h
      exact (hσ p hp).symm.trans (ih _ hc)
    | some d =>
      have hc : cutLabel p = some c := by
        simpa only [traceCut, hp, Option.orElse_some] using h
      exact congrArg σ (cut_eq_of_label p c hc).symm

private theorem ordinary_traceCut (w : Bool) (x : SweepResolution) (p : Arcs)
    (hx : x ≠ circleResolution) : (traceCut (next w x) 8 p).isSome := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

/-- Read the three outgoing colours in the same order as the finite check. -/
def boundaryBits (σ : Arcs → Bool) : SweepResolution :=
  ((σ (cut 0), σ (cut 1)), σ (cut 2))

theorem bit_boundaryBits (σ : Arcs → Bool) (c : Fin 3) :
    bit (boundaryBits σ) c = σ (cut c) := by
  fin_cases c <;> rfl

/-- Every actual admissible state occurs in the finite colour extensions.
The distinguished arc is used only in the circle resolution. -/
theorem colour_of_adm (w : Bool) (x : SweepResolution) (σ : Arcs → Bool)
    (hσ : (resolution w x.1.1 x.1.2 x.2).Adm σ) :
    σ = colour w x (boundaryBits σ) (σ (.inl (.inl 2))) := by
  by_cases hx : x = circleResolution
  · subst x
    have he := (circle_adm_iff w σ).mp hσ
    rw [colour_circle]
    refine he.trans (congrArg (circleExpand w) ?_)
    funext c
    cases c with
    | none => rfl
    | some c => exact (bit_boundaryBits σ c).symm
  · funext p
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ordinary_traceCut w x p hx)
    have hs : ∀ u, cutLabel u = none → σ (next w x u) = σ u := by
      intro u hu
      simp only [next, ← resolution_next]
      apply hσ u
      rintro ⟨c, rfl⟩
      rw [← cut_eq_out, cutLabel_cut] at hu
      contradiction
    rw [traceCut_colour hs 8 p c hc]
    simp only [colour, hc, Option.map_some, Option.getD_some, bit_boundaryBits]

variable {R : Type*} [CommRing R]

/-- All entries of a supported matrix are determined by the finite boundary
colourings and the possible circle colours at the two resolutions. -/
theorem matrix_eq_of_colour_eq (x y : SweepResolution)
    {M N : Matrix (Arcs → Bool) (Arcs → Bool) R}
    (hM : Web.Supported (resolution false x.1.1 x.1.2 x.2)
      (resolution true y.1.1 y.1.2 y.2) M)
    (hN : Web.Supported (resolution false x.1.1 x.1.2 x.2)
      (resolution true y.1.1 y.1.2 y.2) N)
    (h : ∀ b t u, M (colour false x b t) (colour true y b u) =
      N (colour false x b t) (colour true y b u)) : M = N := by
  classical
  ext σ τ
  by_contra hn
  have hs := if h0 : M σ τ = 0 then hN σ τ (fun h1 => hn (h0.trans h1.symm))
    else hM σ τ h0
  have hb : boundaryBits σ = boundaryBits τ := by
    simpa only [boundaryBits, Web.bdOut, ← cut_eq_out] using
      congrArg (fun f : Fin 3 → Bool => ((f 0, f 1), f 2)) hs.2.2.1
  apply hn
  conv_lhs =>
    rw [colour_of_adm false x σ hs.1, colour_of_adm true y τ hs.2.1, ← hb]
  conv_rhs =>
    rw [colour_of_adm false x σ hs.1, colour_of_adm true y τ hs.2.1, ← hb]
  exact h _ _ _


/-- Interpret the Gaussian-integer coefficients in the pigment ring by sending
`i` to the ratio of the two actual pigment units. -/
def pigmentHom (P : Pigments R) : Coeff →+* R :=
  Zsqrtd.lift ⟨(P.r true : R) * (↑((P.r false)⁻¹) : R), by
    have h : (P.r false : R) * (↑((P.r false)⁻¹) : R) = 1 := Units.mul_inv _
    calc
      _ = (P.r true : R) ^ 2 * (↑((P.r false)⁻¹) : R) ^ 2 := by ring
      _ = -((P.r false : R) * (↑((P.r false)⁻¹) : R)) ^ 2 := by
        have hs : (P.r true : R) ^ 2 = -((P.r false : R) ^ 2) := by
          linear_combination P.sq_add_sq
        rw [hs, mul_pow, neg_mul]
      _ = _ := by simp [h]⟩

/-- The phase certified in the computation is the phase in the comparison of
actual resolution matrices. -/
theorem pigmentHom_phase (P : Pigments R) (x y : State) :
    pigmentHom P (phase x y) = sweepExternalPhase (R := R) x.resolution y.resolution := by
  simp [phase, sweepExternalPhase, SweepAround.riiSign]

/-- The elementary pigment in the computation is read in units of `r(false)`. -/
theorem pigmentHom_pigment_mul (P : Pigments R) (c : Bool) :
    pigmentHom P (pigment c) * (P.r false : R) = (P.r c : R) := by
  cases c
  · simp [pigment]
  · change (↑(0 : ℤ) + ↑(1 : ℤ) * ((P.r true : R) * (↑((P.r false)⁻¹) : R))) *
      (P.r false : R) = (P.r true : R)
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, mul_assoc, Units.inv_mul, mul_one]

/-- The finite saddle weight restores the pigment denominator and the Koszul
sign in the actual admissible colouring. -/
theorem pigmentHom_saddle (P : Pigments R) (w : Bool) (x b : SweepResolution)
    (j : Fin 3) (t : Bool) :
    let σ := colour w x b t
    pigmentHom P (saddle w x j b t) * (P.r false : R) =
      (-1 : R) ^ ((labels.filter fun l => l < j && bit x l).length) *
        (Web.chi (σ (localArc j (active w j)) = σ (localArc j 2)) *
          (P.r (σ (localArc j (active w j))) : R)) := by
  dsimp only [saddle]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [Web.chi_pos h, one_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
      pigmentHom_pigment_mul]
  · rename_i h
    simp only [beq_iff_eq] at h
    simp only [Web.chi_neg h, zero_mul, mul_zero, map_zero]

private theorem first_arc (w : Bool) : localArc 0 (active w 0) = topActiveArc w := by
  decide +revert

private theorem middle_arc (w : Bool) : localArc 1 (active w 1) = middleArc w := by
  decide +revert

private theorem last_arc (w : Bool) : localArc 2 (active w 2) = lastArc w := by
  decide +revert

private theorem first_sign (x : SweepResolution) :
    (labels.filter fun l => l < (0 : Fin 3) && bit x l).length = 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem middle_sign (x : SweepResolution) :
    (labels.filter fun l => l < (1 : Fin 3) && bit x l).length = x.1.1.toNat := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

private theorem last_sign (x : SweepResolution) :
    (labels.filter fun l => l < (2 : Fin 3) && bit x l).length =
      (x.1.1 != x.1.2).toNat + 2 * (x.1.1 && x.1.2).toNat := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

variable {P : Pigments R} {k : Type*} [CommRing k] [Algebra k R] [Invertible (2 : R)]

open CategoryTheory in
private theorem transported_supported {X Y : FoamCat P k (Fin 3)}
    {W V : Web (Fin 3) Arcs} {n m : ℤ}
    (hx : X = ⟨Arcs, W, n⟩) (hy : Y = ⟨Arcs, V, m⟩) (f : X ⟶ Y) :
    Web.Supported W V (fun σ τ => f.val
      (σ ∘ Equiv.cast (congrArg FoamCat.E hx))
      (τ ∘ Equiv.cast (congrArg FoamCat.E hy))) := by
  subst X
  subst Y
  exact f.property.supported

open CategoryTheory in
/-- The original sweep matrix, with its actual cube-index transports, is
supported on the two physical resolution webs. Its equality with another
supported matrix can therefore be checked on the finite colour extensions. -/
theorem sweepResolutionEntry_supported (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (x y : SweepResolution) :
    Web.Supported (resolution false x.1.1 x.1.2 x.2) (resolution true y.1.1 y.1.2 y.2)
      (sweepResolutionEntry s r F x y) :=
  transported_supported (sweepResolutionIndex_obj false s s r x)
    (sweepResolutionIndex_obj true r s s y) (F.f _ _)

/-- The signed saddle on an arbitrary colour assignment in the source web.
Its admissibility test keeps the full nine-arc matrix supported. -/
noncomputable def signedSaddleValue (P : Pigments R) (w : Bool) (x : SweepResolution) (j : Fin 3)
    (σ : Arcs → Bool) : R :=
  (-1 : R) ^ ((labels.filter fun l => l < j && bit x l).length) *
    (Web.chi ((resolution w x.1.1 x.1.2 x.2).Adm σ ∧
      σ (localArc j (active w j)) = σ (localArc j 2)) *
        (P.r (σ (localArc j (active w j))) : R))

omit [Invertible (2 : R)] in
/-- On the source colouring the saddle coefficient has the single
pigment factor restored by the Gaussian coefficient map. -/
theorem signedSaddleValue_colour (w : Bool) (x b : SweepResolution) (j : Fin 3) (t : Bool) :
    signedSaddleValue P w x j (colour w x b t) =
      pigmentHom P (saddle w x j b t) * (P.r false : R) := by
  simp only [signedSaddleValue, pigmentHom_saddle, colour_adm, true_and]

private theorem first_edge_labels (p q r b c : Bool) :
    labels.filter (isEdge ((p, q), r) (sweepResolutionBits p q r ((false, b), c))
      (sweepResolutionBits p q r ((true, b), c))) = [0] := by
  decide +revert

private theorem middle_edge_labels (p q r a c : Bool) :
    labels.filter (isEdge ((p, q), r) (sweepResolutionBits p q r ((a, false), c))
      (sweepResolutionBits p q r ((a, true), c))) = [1] := by
  decide +revert

private theorem last_edge_labels (p q r a b : Bool) :
    labels.filter (isEdge ((p, q), r) (sweepResolutionBits p q r ((a, b), false))
      (sweepResolutionBits p q r ((a, b), true))) = [2] := by
  decide +revert

private theorem no_edge_labels (p q r : Bool) (a b : SweepResolution) (h : ¬ SignedCubeStep a b) :
    labels.filter (isEdge ((p, q), r) (sweepResolutionBits p q r a)
      (sweepResolutionBits p q r b)) = [] := by
  obtain ⟨⟨a₁, a₂⟩, a₃⟩ := a
  obtain ⟨⟨b₁, b₂⟩, b₃⟩ := b
  decide +revert

private theorem smoothingIndex_false (positive : Bool) :
    smoothingIndex positive false = positive := by
  cases positive <;> rfl

omit [Invertible (2 : R)] in
private theorem turnback_sign (a : Bool) :
    (-1 : R) ^ a.toNat = (bif a then -1 else 1) := by
  cases a <;> simp

omit [Invertible (2 : R)] in
private theorem two_turnback_sign (a b : Bool) :
    (-1 : R) ^ ((a != b).toNat + 2 * (a && b).toNat) =
      (bif a != b then -1 else 1) := by
  cases a <;> cases b <;> simp

/-- Every actual signed cube entry is a diagonal matrix before delooping.
Selecting its physical slot gives the saddle formula used in the sweep
coefficient certificate (MWW lines 624–667). -/
theorem signedCubeMatrix_eq_saddles (w p q r : Bool) (a b : SweepResolution) :
    signedCubeMatrix (P := P) (k := k) w p q r a b =
      Matrix.diagonal (fun σ : Arcs → Bool =>
        ((labels.filter (isEdge ((p, q), r) (sweepResolutionBits p q r a)
          (sweepResolutionBits p q r b))).map fun j =>
            signedSaddleValue P w (sweepResolutionBits p q r a) j σ).sum) := by
  rcases a with ⟨⟨a₁, a₂⟩, a₃⟩
  rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
  by_cases h₁ : a₁ = false ∧ b₁ = true ∧ a₂ = b₂ ∧ a₃ = b₃
  · rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩
    rw [signedCube_first, first_edge_labels]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      signedSaddleValue, first_sign, pow_zero, one_mul, first_arc, sweepResolutionBits,
      smoothingIndex_false]
    rfl
  by_cases h₂ : a₁ = b₁ ∧ a₂ = false ∧ b₂ = true ∧ a₃ = b₃
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩
    rw [signedCube_middle, middle_edge_labels]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      signedSaddleValue, middle_sign, middle_arc, sweepResolutionBits, turnback_sign,
      smoothingIndex_false]
    generalize smoothingIndex p a₁ = x
    cases x <;> simp [Matrix.diagonal_neg, middleTwo, localArc]
  by_cases h₃ : a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = false ∧ b₃ = true
  · rcases h₃ with ⟨rfl, rfl, rfl, rfl⟩
    rw [signedCube_last, last_edge_labels]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      signedSaddleValue, last_sign, last_arc, sweepResolutionBits, two_turnback_sign,
      smoothingIndex_false]
    generalize (smoothingIndex p a₁ != smoothingIndex q a₂) = x
    cases x <;> simp [Matrix.diagonal_neg, localArc]
  · have h : ¬ SignedCubeStep ((a₁, a₂), a₃) ((b₁, b₂), b₃) := by
      simp [SignedCubeStep, h₁, h₂, h₃]
    rw [signedCube_zero_of_no_step w p q r _ _ h, no_edge_labels p q r _ _ h]
    exact Matrix.diagonal_zero.symm

private def toggle (x : SweepResolution) (j : Fin 3) : SweepResolution :=
  ((x.1.1 ^^ (j == 0), x.1.2 ^^ (j == 1)), x.2 ^^ (j == 2))

private theorem edge_target (signs x y : SweepResolution) (j : Fin 3)
    (h : isEdge signs x y j = true) : y = toggle x j := by
  obtain ⟨⟨p, q⟩, r⟩ := signs
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨u, v⟩, w⟩ := y
  decide +revert

private theorem edge_count (x : SweepResolution) (j : Fin 3) :
    (labels.filter fun l => l < j && bit x l).length =
      (labels.filter fun l => l < j && bit (toggle x j) l).length := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

set_option maxHeartbeats 1000000 in
-- Enumerate the changed crossing and the boundary and circle pigments.
private theorem colour_eq_toggle (w : Bool) (x b : SweepResolution) (j : Fin 3) (s t : Bool) :
    colour w x b s = colour w (toggle x j) b t ↔
      let σ := if toggle x j = circleResolution then colour w (toggle x j) b t
        else colour w x b s
      σ (localArc j (active w j)) = σ (localArc j 2) := by
  obtain ⟨⟨a, b₁⟩, c⟩ := x
  obtain ⟨⟨d, e⟩, f⟩ := b
  decide +revert

omit [Invertible (2 : R)] in
private theorem signedSaddleValue_target (w : Bool) (x : SweepResolution) (j : Fin 3)
    (σ : Arcs → Bool)
    (hx : (resolution w x.1.1 x.1.2 x.2).Adm σ)
    (hy : (resolution w (toggle x j).1.1 (toggle x j).1.2 (toggle x j).2).Adm σ) :
    signedSaddleValue P w x j σ = signedSaddleValue P w (toggle x j) j σ := by
  simp only [signedSaddleValue, hx, hy, true_and]
  rw [edge_count x j]

private theorem sweepResolutionBits_twice (p q r : Bool) (x : SweepResolution) :
    sweepResolutionBits p q r (sweepResolutionBits p q r x) = x := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  decide +revert

/-- Read the full raw differential on two prescribed extensions of a common
boundary colouring. If the target has a circle it supplies the circle pigment
to the saddle test. This includes the two different extensions of that target,
even when one does not extend the source (MWW lines 624–667). -/
theorem signedCubeMatrix_colour (w p q r : Bool) (x y b : SweepResolution) (s t : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r
        (sweepResolutionBits p q r x) (sweepResolutionBits p q r y)
        (colour w x b s) (colour w y b t) =
      (((labels.filter (isEdge ((p, q), r) x y)).map fun j =>
        if y = circleResolution then pigmentHom P (saddle w y j b t)
        else pigmentHom P (saddle w x j b s)).sum) * (P.r false : R) := by
  rw [signedCubeMatrix_eq_saddles, sweepResolutionBits_twice, sweepResolutionBits_twice,
    ← List.sum_map_mul_right]
  by_cases h : colour w x b s = colour w y b t
  · rw [← h, Matrix.diagonal_apply_eq]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    have he := edge_target ((p, q), r) x y j (List.mem_filter.mp hj).2
    by_cases hy : y = circleResolution
    · rw [ite_eq_left hy, ← signedSaddleValue_colour (P := P) w y b j t, ← h]
      exact he ▸ signedSaddleValue_target w x j _ (colour_adm w x b s)
        (he ▸ h ▸ colour_adm w y b t)
    · rw [ite_eq_right hy, signedSaddleValue_colour]
  · rw [Matrix.diagonal_apply_ne _ h]
    symm
    refine List.sum_eq_zero ?_
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have he := edge_target ((p, q), r) x y j (List.mem_filter.mp hj).2
    have hc := mt (he ▸ (colour_eq_toggle w x b j s t).mpr) h
    by_cases hy : y = circleResolution
    · rw [ite_eq_left hy, ← signedSaddleValue_colour (P := P) w y b j t]
      simp only [ite_eq_left hy] at hc
      simp only [signedSaddleValue, colour_adm, true_and, Web.chi_neg hc, zero_mul, mul_zero]
    · rw [ite_eq_right hy, ← signedSaddleValue_colour (P := P) w x b j s]
      simp only [ite_eq_right hy] at hc
      simp only [signedSaddleValue, colour_adm, true_and, Web.chi_neg hc, zero_mul, mul_zero]

/-- The finite first-crossing saddle agrees with the actual mixed signed
cube edge before circle splitting (MWW lines 624–667). -/
theorem first_mixedCube (w p q a b : Bool) (bd : SweepResolution) (t : Bool) :
    let x := ((p, smoothingIndex q a), smoothingIndex (!p) b)
    let σ := colour w x bd t
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((false, a), b) ((true, a), b) σ σ =
      pigmentHom P (saddle w x 0 bd t) * (P.r false : R) := by
  dsimp only
  rw [mixedCube_first, Matrix.diagonal_apply_eq, pigmentHom_saddle, first_sign, first_arc]
  rw [pow_zero, one_mul, show localArc 0 2 = .inl (.inl 2) from rfl]
  exact congrArg (· * _) (Web.chi_congr
    (and_iff_right (colour_adm w ((p, smoothingIndex q a), smoothingIndex (!p) b) bd t)))

/-- The finite middle-crossing saddle includes the actual mixed signed
cube's preceding-turnback sign (MWW lines 624–667). -/
theorem middle_mixedCube (w p q a b : Bool) (bd : SweepResolution) (t : Bool) :
    let x := ((smoothingIndex p a, q), smoothingIndex (!p) b)
    let σ := colour w x bd t
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, false), b) ((a, true), b) σ σ =
      pigmentHom P (saddle w x 1 bd t) * (P.r false : R) := by
  dsimp only
  rw [mixedCube_middle, pigmentHom_saddle, middle_sign, middle_arc]
  have h := colour_adm w ((smoothingIndex p a, q), smoothingIndex (!p) b) bd t
  generalize smoothingIndex p a = i at h ⊢
  cases i <;> simp [h, Matrix.diagonal_apply_eq, middleTwo, localArc]

/-- The finite last-crossing saddle includes the two preceding turnbacks
of the actual mixed signed cube (MWW lines 624–667). -/
theorem last_mixedCube (w p q a b : Bool) (bd : SweepResolution) (t : Bool) :
    let x := ((smoothingIndex p a, smoothingIndex q b), !p)
    let σ := colour w x bd t
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((a, b), false) ((a, b), true) σ σ =
      pigmentHom P (saddle w x 2 bd t) * (P.r false : R) := by
  dsimp only
  rw [mixedCube_last, pigmentHom_saddle, last_sign, last_arc]
  have h := colour_adm w ((smoothingIndex p a, smoothingIndex q b), !p) bd t
  generalize smoothingIndex p a = i at h ⊢
  generalize smoothingIndex q b = j at h ⊢
  cases i <;> cases j <;> simp [h, Matrix.diagonal_apply_eq, localArc]


end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
