module

public import ExoticS4.Spikes.AlternatingR3Stills
public import ExoticS4.Spikes.AlternatingR3Printed
public import ExoticS4.Lib.Gl2.Tangle.TableStates

/-!
# The coefficient of the alternating R3 in ETW (3-6)

ETW lines 1571–1584, 1595–1626. At each endpoint there is one canonical state in which all ends
have a given colour. It lies at the oriented resolution. The five placed maps and the four
reorderings carry these states to each other, so the coefficient of the composite is the product
of the five local entries.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Spikes.AlternatingCuts.Boxes

open Gl2.Tangle CategoryTheory FoamCat ReidemeisterDiagram MovieTool.R3Input

/-- The oriented resolution of an endpoint, in binary digits. -/
def orientedBits (e : Fin 5) (after : Bool) : ℕ :=
  if after then [21, 53, 54, 7, 3].getD e.val 0 else [5, 13, 51, 29, 13].getD e.val 0

/-- The colours of the canonical state in which all ends have the colour `s`. -/
def canonicalBits (s : Bool) (e : Fin 5) (after : Bool) : ℕ :=
  let M := if after then [341, 5465, 43739, 1365, 84].getD e.val 0
    else [84, 1366, 43739, 5462, 341].getD e.val 0
  if s then 2 ^ (endpointData e after).next.length - 1 - M else M

theorem oriented (e : Fin 5) (after : Bool) :
    (endpointData e after).Oriented (orientedBits e after) := by
  revert e after
  decide +kernel

theorem canonical (s : Bool) (e : Fin 5) (after : Bool) :
    (endpointData e after).Canonical (canonicalBits s e after) := by
  revert s e after
  decide +kernel

theorem state (s : Bool) (e : Fin 5) (after : Bool) :
    (endpointData e after).State (orientedBits e after) (canonicalBits s e after) := by
  revert s e after
  decide +kernel

/-- All ends of the canonical states have the given colour. -/
theorem ends (s : Bool) (e : Fin 5) (after : Bool) : ∀ c < 3,
    (endpointData e after).outColour (canonicalBits s e after) c = s ∧
      (endpointData e after).inColour (orientedBits e after) (canonicalBits s e after) c = s := by
  revert s e after
  decide +kernel

theorem inside_determines (s : Bool) (e : Fin 5) :
    (insideData e false).Determines (insideData e true) (orientedBits e false)
      (canonicalBits s e false) (orientedBits e true) (canonicalBits s e true) := by
  revert s e
  decide +kernel

theorem outside_eq (s : Bool) (e : Fin 5) :
    orientedBits e false >>> (insideData e false).fst.length =
        orientedBits e true >>> (insideData e true).fst.length ∧
      canonicalBits s e false >>> (insideData e false).next.length =
        canonicalBits s e true >>> (insideData e true).next.length := by
  revert s e
  decide +kernel

theorem first_agree (s : Bool) : (endpointData 0 true).Agree (endpointData 1 false) [2, 10] []
    [8, 9, 1, 11, 2, 3, 4, 5, 6, 7, 0, 13, 14, 15, 16, 17, 10, 12]
    (canonicalBits s 0 true) (canonicalBits s 1 false) := by
  revert s
  decide +kernel

theorem second_agree (s : Bool) : (endpointData 1 true).Agree (endpointData 2 false) [4, 6, 12] []
    [0, 2, 16, 15, 1, 5, 7, 10, 11, 12, 13, 14, 3, 8, 17, 18, 19, 20, 21, 22, 4, 9, 6]
    (canonicalBits s 1 true) (canonicalBits s 2 false) := by
  revert s
  decide +kernel

theorem third_agree (s : Bool) : (endpointData 2 true).Agree (endpointData 3 false) [] [4, 1, 8]
    [4, 10, 11, 20, 1, 5, 8, 21, 0, 2, 3, 6, 7, 22, 9, 12, 13, 14, 15, 16, 17, 18, 19]
    (canonicalBits s 2 true) (canonicalBits s 3 false) := by
  revert s
  decide +kernel

theorem fourth_agree (s : Bool) : (endpointData 3 true).Agree (endpointData 4 false) [] [5, 0]
    [0, 5, 4, 16, 17, 1, 6, 7, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]
    (canonicalBits s 3 true) (canonicalBits s 4 false) := by
  revert s
  decide +kernel

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- The oriented resolution of an endpoint. -/
def orientedVertex (e : Fin 5) (after : Bool) : (endpoint (P := P) (k := k) e after).complex.X.ι :=
  (endpointTable e after).resolution (orientedBits e after)

/-- The canonical state in which all ends have the colour `s`. -/
def canonicalState (s : Bool) (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).smoothing.E → Bool :=
  (endpointTable e after).colour (canonicalBits s e after)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem canonicalState_canonical (s : Bool) (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).Canonical (canonicalState s e after) :=
  ((endpointTable e after).canonical_iff _).mpr (canonical s e after)

theorem canonicalState_isState (s : Bool) (e : Fin 5) (after : Bool) :
    (endpoint (P := P) (k := k) e after).IsState (orientedVertex e after)
      (canonicalState s e after) :=
  ((endpointTable e after).isState_iff _ _).mpr (state s e after)

/-- All ends of the canonical state have the colour `s`. -/
theorem canonicalState_ends (s : Bool) (e : Fin 5) (after : Bool) (c : Fin 3) :
    ((endpoint (P := P) (k := k) e after).complex.X.X (orientedVertex e after)).web.bdOut
        (canonicalState s e after ∘ (endpoint e after).arcs _) c = s ∧
      ((endpoint (P := P) (k := k) e after).complex.X.X (orientedVertex e after)).web.bdIn
        (canonicalState s e after ∘ (endpoint e after).arcs _) c = s :=
  ⟨((endpointTable e after).bdOut_eq _ _ c).trans (ends s e after c.val c.isLt).1,
    ((endpointTable e after).bdIn_eq _ _ c).trans (ends s e after c.val c.isLt).2⟩

/-- The entry of the map inside a disk at the canonical states. -/
def localEntry (s : Bool) (e : Fin 5) : R :=
  Diagram.entry (forward (P := P) (k := k) e).f
    ((insideTable e false).resolution (orientedBits e false))
    ((insideTable e false).colour (canonicalBits s e false))
    ((insideTable e true).resolution (orientedBits e true))
    ((insideTable e true).colour (canonicalBits s e true))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem inside_ports (e : Fin 5) (c : Hole e) :
    (insideTable (P := P) (k := k) e false).port.code c =
      (insideTable (P := P) (k := k) e true).port.code c :=
  (inside_port e false c).trans (inside_port e true c).symm

/-- The placed maps carry the canonical states to each other. -/
theorem placed_carries (s : Bool) (e : Fin 5) :
    Diagram.Carries (placedForward (P := P) (k := k) e) (orientedVertex e false)
      (canonicalState s e false) (orientedVertex e true) (canonicalState s e true)
      (localEntry (P := P) (k := k) s e) := by
  have hi := (insideTable e false).carries (insideTable e true) (inside_ports e)
    (inside_determines s e) (forward (P := P) (k := k) e)
  have hv (a : Bool) : orientedVertex (P := P) (k := k) e a =
      ((insideTable e a).resolution (orientedBits e a), (outsideTable (spectators e)).resolution
        (orientedBits e a >>> (insideData e a).fst.length)) :=
    (insideTable e a).resolution_tensor (outsideTable (spectators e)) _
  have hc (a : Bool) : canonicalState (P := P) (k := k) s e a =
      Sum.elim ((insideTable e a).colour (canonicalBits s e a))
        ((outsideTable (spectators e)).colour
          (canonicalBits s e a >>> (insideData e a).next.length)) :=
    (insideTable e a).colour_tensor (outsideTable (spectators e)) _
  have hs := canonicalState_isState (P := P) (k := k) s e false
  rw [hv, hc] at hs
  rw [hv, hv, hc, hc, ← (outside_eq s e).1, ← (outside_eq s e).2]
  refine Diagram.Carries.close _ (Diagram.Carries.reglue _ (hi.tensor (outside (spectators e)) ?_))
    hs
  exact (Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp hs).1)).2

/-- The reorderings between the disks carry the canonical states to each other. -/
theorem still_carries (s : Bool) {e e' : Fin 5} {l r p q : List ℕ}
    (h : (endpointData e true).Reorders (endpointData e' false) l r p q)
    (ha : (endpointData e true).Agree (endpointData e' false) l r p (canonicalBits s e true)
      (canonicalBits s e' false)) :
    Diagram.Carries ((endpointTable (P := P) (k := k) e true).reordering (endpointTable e' false)
      (fun _ => rfl) h).iso.hom (orientedVertex e true) (canonicalState s e true)
      (orientedVertex e' false) (canonicalState s e' false) 1 :=
  (endpointTable e true).carries_reordering (endpointTable e' false) (fun _ => rfl) h
    (oriented e true) (oriented e' false) ha (canonicalState_isState s e true)

theorem alternating_hom : (alternatingEquiv (P := P) (k := k)).hom =
    placedForward 0 ≫ firstStill.iso.hom ≫ placedForward 1 ≫ secondStill.iso.hom ≫
      placedForward 2 ≫ thirdStill.iso.hom ≫ placedForward 3 ≫ fourthStill.iso.hom ≫
        placedForward 4 := rfl

/-- The composite carries the canonical states of its endpoints to each other. The coefficient is
the product of the entries inside the five disks. -/
theorem alternating_carries (s : Bool) :
    Diagram.Carries (alternatingEquiv (P := P) (k := k)).hom (orientedVertex 0 false)
      (canonicalState s 0 false) (orientedVertex 4 true) (canonicalState s 4 true)
      (localEntry (P := P) (k := k) s 0 * (1 * (localEntry (P := P) (k := k) s 1 *
        (1 * (localEntry (P := P) (k := k) s 2 * (1 * (localEntry (P := P) (k := k) s 3 *
          (1 * localEntry (P := P) (k := k) s 4)))))))) := by
  have c (e : Fin 5) (a : Bool) := canonicalState_canonical (P := P) (k := k) s e a
  have h₄ := (still_carries (P := P) (k := k) s fourth_reorders
    (fourth_agree s)).comp (c 3 true) (c 4 false) (placed_carries s 4)
  have h₃ := (placed_carries (P := P) (k := k) s 3).comp (c 3 false) (c 3 true) h₄
  have h₃' := (still_carries (P := P) (k := k) s third_reorders
    (third_agree s)).comp (c 2 true) (c 3 false) h₃
  have h₂ := (placed_carries (P := P) (k := k) s 2).comp (c 2 false) (c 2 true) h₃'
  have h₂' := (still_carries (P := P) (k := k) s second_reorders
    (second_agree s)).comp (c 1 true) (c 2 false) h₂
  have h₁ := (placed_carries (P := P) (k := k) s 1).comp (c 1 false) (c 1 true) h₂'
  have h₁' := (still_carries (P := P) (k := k) s first_reorders
    (first_agree s)).comp (c 0 true) (c 1 false) h₁
  rw [alternating_hom]
  exact (placed_carries (P := P) (k := k) s 0).comp (c 0 false) (c 0 true) h₁'

/-! ### The local entries -/

private theorem val_identify {C : Type} {X Y X' Y' : FoamCat P k C} (f : X ⟶ Y) (h : X' = X)
    (h' : Y = Y') (σ : X'.E → Bool) (τ : Y'.E → Bool) :
    (eqToHom h ≫ f ≫ eqToHom h').val σ τ =
      f.val (fun x => σ (cast (congrArg FoamCat.E h).symm x))
        (fun x => τ (cast (congrArg FoamCat.E h') x)) := by
  subst h
  subst h'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

/-- The numbers of the arcs of a bigon. -/
def bigonCode (x : Bool ⊕ Bool) : ℕ := Sum.elim Bool.toNat (fun y => 2 + Bool.toNat y) x

theorem bits_zero (s : Bool) : (∀ x : Bool, (canonicalBits s 0 false).testBit x.toNat = s) ∧
    (∀ x, (canonicalBits s 0 true).testBit (bigonCode x) =
      MovieTool.MM7Recut.nestedState s (!s) x) ∧
    (orientedBits 0 true).testBit 0 = true ∧ (orientedBits 0 true).testBit 1 = false := by
  revert s
  decide +kernel

/-- The entry at the first antiparallel bigon. -/
theorem localEntry_zero (s : Bool) : localEntry (P := P) (k := k) s 0 =
    ((AlternatingR3.siteEquiv (P := P) (k := k) false).inv.f () (true, false)).val
      (fun _ => s) (MovieTool.MM7Recut.nestedState s (!s)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bits_zero s
  have hv : (insideTable (P := P) (k := k) 0 true).resolution (orientedBits 0 true) =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact h₂
    · exact h₃)
  rw [localEntry, hv]
  refine congrArg₂ ((AlternatingR3.siteEquiv (P := P) (k := k) false).inv.f () (true, false)).val
    (funext fun x => h₀ x) (funext fun x => ?_)
  rcases x with x | x
  · exact h₁ (.inl x)
  · exact h₁ (.inr x)

theorem bits_one (s : Bool) : (∀ x : Bool, (canonicalBits s 1 false).testBit x.toNat = (x ^^ s)) ∧
    (∀ x, (canonicalBits s 1 true).testBit (bigonCode x) = RII.expandC (fun x => x ^^ s) x) ∧
    (orientedBits 1 true).testBit 0 = true ∧ (orientedBits 1 true).testBit 1 = false := by
  revert s
  decide +kernel

/-- The entry at the first parallel bigon. -/
theorem localEntry_one (s : Bool) : localEntry (P := P) (k := k) s 1 =
    movieCoefficient () (true, false) (fun x => x ^^ s) (RII.expandC fun x => x ^^ s)
      (RII.Parallel.inclusion (P := P) (k := k)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bits_one s
  have hv : (insideTable (P := P) (k := k) 1 true).resolution (orientedBits 1 true) =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact h₂
    · exact h₃)
  rw [localEntry, hv]
  rw [movieCoefficient, RII.Parallel.inclusion_eq_contraction]
  refine congrArg₂ ((RII.parallelEquiv (P := P) (k := k)).inv.f () (true, false)).val
    (funext fun x => h₀ x) (funext fun x => ?_)
  rcases x with x | x
  · exact h₁ (.inl x)
  · exact h₁ (.inr x)

theorem bits_three (s : Bool) :
    (∀ x, (canonicalBits s 3 false).testBit (bigonCode x) = RII.expandC (fun x => !x ^^ s) x) ∧
    (∀ x : Bool, (canonicalBits s 3 true).testBit x.toNat = (!x ^^ s)) ∧
    (orientedBits 3 false).testBit 0 = true ∧ (orientedBits 3 false).testBit 1 = false := by
  revert s
  decide +kernel

/-- The entry at the second parallel bigon. -/
theorem localEntry_three (s : Bool) : localEntry (P := P) (k := k) s 3 =
    movieCoefficient (true, false) () (RII.expandC fun x => !x ^^ s)
      (fun x => !x ^^ s) (RII.Parallel.projection (P := P) (k := k)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bits_three s
  have hv : (insideTable (P := P) (k := k) 3 false).resolution (orientedBits 3 false) =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact h₂
    · exact h₃)
  rw [localEntry, hv]
  rw [movieCoefficient, RII.Parallel.projection_eq_contraction]
  refine congrArg₂ ((RII.parallelEquiv (P := P) (k := k)).hom.f (true, false) ()).val
    (funext fun x => ?_) (funext fun x => h₁ x)
  rcases x with x | x
  · exact h₀ (.inl x)
  · exact h₀ (.inr x)

theorem bits_four (s : Bool) : (∀ x, (canonicalBits s 4 false).testBit (bigonCode x) =
      MovieTool.MM7Recut.nestedState s (!s) x) ∧
    (∀ x : Bool, (canonicalBits s 4 true).testBit x.toNat = s) ∧
    (orientedBits 4 false).testBit 0 = true ∧ (orientedBits 4 false).testBit 1 = false := by
  revert s
  decide +kernel

/-- The entry at the second antiparallel bigon. -/
theorem localEntry_four (s : Bool) : localEntry (P := P) (k := k) s 4 =
    ((AlternatingR3.siteEquiv (P := P) (k := k) true).hom.f (true, false) ()).val
      (MovieTool.MM7Recut.nestedState s (!s)) (fun _ => s) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bits_four s
  have hv : (insideTable (P := P) (k := k) 4 false).resolution (orientedBits 4 false) =
      (true, false) := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with c | c
    · exact h₂
    · exact h₃)
  rw [localEntry, hv]
  refine congrArg₂ ((AlternatingR3.siteEquiv (P := P) (k := k) true).hom.f (true, false) ()).val
    (funext fun x => ?_) (funext fun x => h₁ x)
  rcases x with x | x
  · exact h₀ (.inl x)
  · exact h₀ (.inr x)

/-- The colours of the three strands in the middle move. -/
def middleColours (s : Bool) (i : Fin 3) : Bool := (i != 2) ^^ s

/-- The numbers of the arcs of three stacked diagrams. -/
def stackCode (x : (Fin 3 ⊕ Fin 3) ⊕ Fin 3) : ℕ :=
  Sum.elim (Sum.elim Fin.val fun y => 3 + y.val) (fun y => 6 + y.val) x

theorem bits_two (s after : Bool) : (∀ x, (canonicalBits s 2 after).testBit (stackCode x) =
      orientedState (middleColours s) x) ∧
    (orientedBits 2 after).testBit 0 = !after ∧ (orientedBits 2 after).testBit 1 = true ∧
      (orientedBits 2 after).testBit 2 = after := by
  revert s after
  decide +kernel

private theorem middle_val (φ : (leftSigned (P := P) (k := k) true true false).complex ⟶
    (rightSigned true true false).complex) (σ : Fin 3 → Bool) :
    forwardCoefficient φ σ = (φ.f (leftOriented true true false)
      (rightOriented true true false)).val (orientedState σ) (orientedState σ) := by
  rw [forwardCoefficient, forwardEntry, val_identify]
  rfl

/-- The entry at the middle move. -/
theorem localEntry_two (s : Bool) : localEntry (P := P) (k := k) s 2 =
    AlternatingR3.printedEntry false
      (ReidemeisterThree.mixedPrimitive (P := P) (k := k) true true) (middleColours s) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := bits_two s false
  obtain ⟨g₀, g₁, g₂, g₃⟩ := bits_two s true
  have hv : (insideTable (P := P) (k := k) 2 false).resolution (orientedBits 2 false) =
      leftOriented true true false := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with (c | c) | c
    · exact h₁
    · exact h₂
    · exact h₃)
  have hw : (insideTable (P := P) (k := k) 2 true).resolution (orientedBits 2 true) =
      rightOriented true true false := (Equiv.symm_apply_eq _).mpr (funext fun c => by
    rcases c with (c | c) | c
    · exact g₁
    · exact g₂
    · exact g₃)
  refine Eq.trans ?_ (middle_val _ (middleColours s)).symm
  rw [localEntry, hv, hw]
  refine congrArg₂ ((ReidemeisterThree.mixedPrimitive (P := P) (k := k) true true).hom.f
    (leftOriented true true false) (rightOriented true true false)).val
    (funext fun x => ?_) (funext fun x => ?_)
  · rcases x with (x | x) | x
    · exact h₀ (.inl (.inl x))
    · exact h₀ (.inl (.inr x))
    · exact h₀ (.inr x)
  · rcases x with (x | x) | x
    · exact g₀ (.inl (.inl x))
    · exact g₀ (.inl (.inr x))
    · exact g₀ (.inr x)

/-- The alternating R3 move has coefficient −1 at the canonical states with all ends of one
colour. All other entries from these states into canonical states vanish
(ETW l.1571–1584, 1595–1626). -/
theorem alternatingEquiv_carries (s : Bool) :
    Diagram.Carries (alternatingEquiv (P := P) (k := k)).hom (orientedVertex 0 false)
      (canonicalState s 0 false) (orientedVertex 4 true) (canonicalState s 4 true) (-1) := by
  have hp := AlternatingR3.printed_primitive_value (P := P) (k := k) false s (fun x => x ^^ s)
    (fun x => !x ^^ s) (middleColours s)
  have hm (a b c d e : R) : a * (1 * (b * (1 * (c * (1 * (d * (1 * e))))))) =
      a * b * c * d * e := by ring
  have h := alternating_carries (P := P) (k := k) s
  rw [hm, localEntry_zero, localEntry_one, localEntry_two, localEntry_three,
    localEntry_four] at h
  exact hp ▸ h

/-- Every map homotopic to the composite has entry −1 at the canonical states. -/
theorem alternating_entry (s : Bool) {φ : (endpoint (P := P) (k := k) 0 false).complex ⟶
    (endpoint 4 true).complex} (h : Cx.Homotopic (alternatingEquiv (P := P) (k := k)).hom φ) :
    Diagram.entry φ.f (orientedVertex 0 false) (canonicalState s 0 false) (orientedVertex 4 true)
      (canonicalState s 4 true) = -1 :=
  ((alternatingEquiv_carries s).of_homotopic h (canonicalState_canonical s 0 false)).entry_eq
    (canonicalState_canonical s 4 true)

/-- The inverse has the same coefficient. -/
theorem alternating_inv_entry (s : Bool) :
    Diagram.entry (alternatingEquiv (P := P) (k := k)).inv.f (orientedVertex 4 true)
      (canonicalState s 4 true) (orientedVertex 0 false) (canonicalState s 0 false) = -1 := by
  have c (e : Fin 5) (a : Bool) := canonicalState_canonical (P := P) (k := k) s e a
  have h := (alternatingEquiv_carries (P := P) (k := k) s).entry_comp (c 0 false) (c 4 true)
    alternatingEquiv.inv (orientedVertex 0 false) (c 0 false)
  rw [Diagram.entry_eq_of_homotopic alternatingEquiv.hom_inv (c 0 false) (c 0 false), Cx.id_f,
    Diagram.Carries.entry_id (canonicalState_isState s 0 false), Web.chi_pos ⟨rfl, rfl⟩] at h
  linear_combination h

end ExoticS4.Spikes.AlternatingCuts.Boxes
