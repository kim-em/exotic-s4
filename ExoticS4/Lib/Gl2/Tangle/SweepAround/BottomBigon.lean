/- The bigons of the RII moves at the bottom of the sweep (MWW Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PartialTrace
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StrandCrossing
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.NestedSign
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister

/-!
# A bigon around a closed strand

Two crossings of opposite signs on the strands `c` and `c'`, with a diagram `W` beside the strand
`c` between them, bound a bigon once the strand `c` is closed. This is the situation at the bottom
of the sweep, where the moving strand meets the closing strands a second time and the RII moves
remove the pairs of crossings (MWW proof of Theorem 3.3, lines 709–739). Up to a change of cuts,
the closed diagram is the antiparallel bigon spliced into the strand `c'` of `W`, with parallel
strands above and below `W` (`bigonReordering`).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram Vertical ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C B : Type}

section Diagrams

variable [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (b : B)

/-- The closed strand. -/
def closedStrand : C := e.symm (.inr ())

/-- The strand next to the closed one. -/
def openStrand : C := e.symm (.inl b)

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
theorem closedStrand_ne : closedStrand e ≠ openStrand e b := fun h =>
  Sum.inr_ne_inl (e.symm.injective h)

/-- The sides of the cuts other than the closed one. -/
def openSides : B → Bool := s ∘ e.symm ∘ Sum.inl

/-- Two crossings of opposite signs, with a diagram beside the strand `c` between them, closed at
the strand `c`. -/
def aroundStack (p : Bool) (W : Diagram P k B) : Diagram P k B :=
  .close (closedCuts e) (stack s (stack s (strandCrossing (closedStrand_ne e b) p) (beside e W))
    (strandCrossing (closedStrand_ne e b) !p))

/-- A diagram with parallel strands above and below. -/
def padded (W : Diagram P k B) : Diagram P k B :=
  stack (openSides s e) (stack (openSides s e) strandsDiagram W) strandsDiagram

/-- How the ends of the bigon are joined to those of `W`: the bigon is spliced into the strand
`b`. The splice depends on whether the first crossing has the sign of the side of `b`. -/
def bigonGlue (g : Bool) : Perm (Bool ⊕ B) :=
  bif g then swap (.inl false) (.inl true) * swap (.inl false) (.inr b)
  else swap (.inl false) (.inr b) * swap (.inl false) (.inl true)

/-- The cuts kept after gluing: all cuts of `W` but `b`, which becomes a cut of the bigon. -/
def bigonCuts (g : Bool) : B ↪ Bool ⊕ B where
  toFun x := if x = b then .inl g else .inr x
  inj' x y h := by
    by_cases hx : x = b <;> by_cases hy : y = b <;> simp_all

/-- The bigon spliced into the strand `b` of a diagram. -/
def bigonContext (g : Bool) (W : Diagram P k B) : DiagramContext P k Bool B :=
  .close (bigonCuts b g) (.reglue (bigonGlue b g) (.left .hole W))

end Diagrams

section Sandwich

variable {F : Type} (s : C → Bool) (σ τ : Perm C) (M : Web C F)

/-- The web of strands joined by a permutation. -/
def permStrands (ρ : Perm C) : Web C C := ⟨ρ, .refl C⟩

/-- A web between two webs of strands. -/
abbrev sandwich : Web C ((C ⊕ F) ⊕ C) :=
  Vertical.web s (Vertical.web s (permStrands σ) M) (permStrands τ)

variable {s σ τ M}

/-- The successor in the upper strands, at a strand going up. -/
theorem sandwich_next_upper_top {x : C} (hx : s x = true) :
    (sandwich s σ τ M).next (.inl (.inl x)) = .inr (τ x) := by
  have h : (Vertical.web s (permStrands σ) M).out x = .inl x :=
    Vertical.web_out_top s _ _ hx
  rw [← h]
  exact Vertical.web_next_upper s _ _ x

/-- The successor in the upper strands, at a strand going down. -/
theorem sandwich_next_upper_bottom {x : C} (hx : s x = false) :
    (sandwich s σ τ M).next (.inl (.inl x)) = .inl (.inr (M.next (M.out x))) := by
  rw [Vertical.web_next_inl s _ _ _ ?_]
  · exact congrArg Sum.inl (Vertical.web_next_upper s (permStrands σ) M x)
  · rintro ⟨y, hy⟩
    by_cases hs : s y = true
    · rw [Vertical.web_out_top s _ _ hs] at hy
      obtain rfl : y = x := Sum.inl_injective hy
      simp_all
    · rw [Vertical.web_out_bottom s _ _ hs] at hy
      cases hy

/-- The successor at the end of a cut of the middle web, at a strand going down. -/
theorem sandwich_next_middle_bottom {x : C} (hx : s x = false) :
    (sandwich s σ τ M).next (.inl (.inr (M.out x))) = .inr (τ x) := by
  have h : (Vertical.web s (permStrands σ) M).out x = .inr (M.out x) :=
    Vertical.web_out_bottom s _ _ (by simp [hx])
  rw [← h]
  exact Vertical.web_next_upper s _ _ x

/-- The successor at the end of a cut of the middle web, at a strand going up. -/
theorem sandwich_next_middle_top {x : C} (hx : s x = true) :
    (sandwich s σ τ M).next (.inl (.inr (M.out x))) = .inl (.inl (σ x)) := by
  rw [Vertical.web_next_inl s _ _ _ ?_]
  · exact congrArg Sum.inl (Vertical.web_next_lower s (permStrands σ) M x)
  · rintro ⟨y, hy⟩
    by_cases hs : s y = true
    · rw [Vertical.web_out_top s _ _ hs] at hy
      cases hy
    · rw [Vertical.web_out_bottom s _ _ hs] at hy
      obtain rfl : y = x := M.out.injective (Sum.inr_injective hy)
      simp_all

/-- The successor inside the middle web. -/
theorem sandwich_next_middle {m : F} (hm : m ∉ Set.range M.out) :
    (sandwich s σ τ M).next (.inl (.inr m)) = .inl (.inr (M.next m)) := by
  rw [Vertical.web_next_inl s _ _ _ ?_]
  · exact congrArg Sum.inl (Vertical.web_next_inr s _ _ m hm)
  · rintro ⟨y, hy⟩
    by_cases hs : s y = true
    · rw [Vertical.web_out_top s _ _ hs] at hy
      cases hy
    · rw [Vertical.web_out_bottom s _ _ hs] at hy
      exact hm ⟨y, Sum.inr_injective hy⟩

/-- The successor in the lower strands, at a strand going up. -/
theorem sandwich_next_lower_top {x : C} (hx : s x = true) :
    (sandwich s σ τ M).next (.inr x) = .inl (.inr (M.next (M.out x))) := by
  refine (Vertical.web_next_lower s _ (permStrands τ) x).trans ?_
  rw [Vertical.web_out_top s _ _ hx]
  exact congrArg Sum.inl (Vertical.web_next_upper s (permStrands σ) M x)

/-- The successor in the lower strands, at a strand going down. -/
theorem sandwich_next_lower_bottom {x : C} (hx : s x = false) :
    (sandwich s σ τ M).next (.inr x) = .inl (.inl (σ x)) := by
  refine (Vertical.web_next_lower s _ (permStrands τ) x).trans ?_
  rw [Vertical.web_out_bottom s _ _ (by simp [hx])]
  exact congrArg Sum.inl (Vertical.web_next_lower s (permStrands σ) M x)

theorem sandwich_out_top {x : C} (hx : s x = true) : (sandwich s σ τ M).out x = .inl (.inl x) := by
  rw [Vertical.web_out_top s _ _ hx, Vertical.web_out_top s _ _ hx]
  rfl

theorem sandwich_out_bottom {x : C} (hx : s x = false) : (sandwich s σ τ M).out x = .inr x := by
  rw [Vertical.web_out_bottom s _ _ (by simp [hx])]
  rfl

end Sandwich

section Webs

variable [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable (e : C ≃ B ⊕ Unit) (b : B)

/-- The first smoothing of a crossing of the strands `c` and `c'`. -/
def crossingPerm (q : Bool) : Perm C := bif q then swap (closedStrand e) (openStrand e b) else 1

end Webs

section Subdivide

variable {E : Type} [DecidableEq E]

theorem subdivide_next_none (V : Web C E) (a : E) : (V.subdivide a).next none = some a :=
  show swap (some a) none none = some a from swap_apply_right _ _

theorem subdivide_next_some (V : Web C E) (a x : E) :
    (V.subdivide a).next (some x) = if V.next x = a then none else some (V.next x) := by
  change swap (some a) none (some (V.next x)) = _
  by_cases h : V.next x = a
  · rw [ite_eq_left h, h, swap_apply_left]
  · rw [ite_eq_right h, swap_apply_of_ne_of_ne (by simpa using h) (Option.some_ne_none _)]

theorem subdivide_out (V : Web C E) (a : E) (c : C) :
    (V.subdivide a).out c = some (V.out c) := rfl

end Subdivide

section Arcs

variable [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable {F : Type} [DecidableEq F] (s : C → Bool) (e : C ≃ B ⊕ Unit) (b : B) (o p : Bool)
  (V : Web B F)

/-- A web with a strand beside it. -/
abbrev webBeside : Web C (F ⊕ Unit) := (V.tensor (strandsWeb Unit)).reindex e.toEmbedding

/-- The arcs of the closed stack. -/
abbrev AroundArc (C F : Type) := (C ⊕ (F ⊕ Unit)) ⊕ C

/-- The arcs of the bigon spliced into the padded web. -/
abbrev BigonArc (B F : Type) := (Bool ⊕ Bool) ⊕ ((B ⊕ F) ⊕ B)

/-- The arc of the bigon at the crossing of the upper strands. -/
def upperArc (t : Bool) : Bool ⊕ Bool := bif p then .inl t else .inr t

/-- The arc of the bigon at the crossing of the lower strands. -/
def lowerArc (t : Bool) : Bool ⊕ Bool := bif p then .inr t else .inl t

/-- The arcs of the upper crossing. -/
def upperMap (x : C) : Option (BigonArc B F) :=
  match e x with
  | .inr () => bif o then none else some (.inl (upperArc p false))
  | .inl d => if d = b then (bif o then some (.inl (upperArc p true)) else
      some (.inr (.inl (.inl b)))) else some (.inr (.inl (.inl d)))

/-- The arcs of the lower crossing. -/
def lowerMap (x : C) : Option (BigonArc B F) :=
  match e x with
  | .inr () => bif o then some (.inl (lowerArc p false)) else none
  | .inl d => if d = b then (bif o then some (.inr (.inr b)) else
      some (.inl (lowerArc p true))) else some (.inr (.inr d))

/-- The arcs of the middle web. -/
def middleMap : F ⊕ Unit → Option (BigonArc B F)
  | .inl w => if w = V.out b then (bif o then some (.inr (.inl (.inl b))) else
      some (.inr (.inr b))) else some (.inr (.inl (.inr w)))
  | .inr () => some (.inl (bif o then upperArc p false else lowerArc p false))

/-- The arcs of the closed stack, with two more arcs, as arcs of the spliced bigon with one more
arc. -/
def aroundMap : Option (Option (AroundArc C F)) → Option (BigonArc B F)
  | none => bif o then some (.inl (lowerArc p true)) else some (.inr (.inl (.inr (V.out b))))
  | some none => bif o then some (.inr (.inl (.inr (V.out b)))) else
      some (.inl (upperArc p true))
  | some (some (.inl (.inl x))) => upperMap e b o p x
  | some (some (.inl (.inr m))) => middleMap b o p V m
  | some (some (.inr x)) => lowerMap e b o p x

/-- The first arc inserted into the closed stack. -/
def firstCut : AroundArc C F :=
  bif o then .inl (.inr (.inl (V.out b))) else .inl (.inl (openStrand e b))

/-- The second arc inserted into the closed stack. -/
def secondCut : Option (AroundArc C F) :=
  bif o then some (.inr (openStrand e b)) else some (.inl (.inr (.inl (V.out b))))

/-- The arc inserted into the spliced bigon. -/
def bigonCut : BigonArc B F := .inl (bif o then upperArc p false else lowerArc p false)

/-- The first smoothing of the closed stack, with its two new arcs. -/
abbrev aroundSmoothing : Web C (Option (Option (AroundArc C F))) :=
  ((sandwich s (crossingPerm e b p) (crossingPerm e b !p) (webBeside e V)).subdivide
    (firstCut e b o V)).subdivide (secondCut e b o V)

/-- The first smoothing of the antiparallel bigon. -/
def bigonTable : Web Bool (Bool ⊕ Bool) :=
  ⟨⟨fun | .inl false => .inr false | .inr false => .inl true | .inl true => .inl false
        | .inr true => .inr true,
    fun | .inr false => .inl false | .inl true => .inr false | .inl false => .inl true
        | .inr true => .inr true,
    by rintro ((_ | _) | (_ | _)) <;> rfl, by rintro ((_ | _) | (_ | _)) <;> rfl⟩,
   ⟨fun | false => .inl true | true => .inr true, by rintro (_ | _) (_ | _) h <;> cases h <;> rfl⟩⟩

@[simp] theorem bigonTable_next_inl_false : bigonTable.next (.inl false) = .inr false := rfl
@[simp] theorem bigonTable_next_inr_false : bigonTable.next (.inr false) = .inl true := rfl
@[simp] theorem bigonTable_next_inl_true : bigonTable.next (.inl true) = .inl false := rfl
@[simp] theorem bigonTable_next_inr_true : bigonTable.next (.inr true) = .inr true := rfl
@[simp] theorem bigonTable_out_false : bigonTable.out false = .inl true := rfl
@[simp] theorem bigonTable_out_true : bigonTable.out true = .inr true := rfl

/-- The first smoothing of the spliced bigon, with its new arc. -/
abbrev splicedSmoothing : Web (Bool ⊕ B) (Option (BigonArc B F)) :=
  ((bigonTable.tensor (sandwich (openSides s e) 1 1 V)).reglue (bigonGlue b (p ^^ o))).subdivide
    (bigonCut o p)

/-- The arc of the bigon `z` as an arc of the closed stack. -/
def bigonInv (z : Bool ⊕ Bool) : Option (Option (AroundArc C F)) :=
  let up := z.elim (fun _ => p) (fun _ => !p)
  let u := z.elim id id
  match up, u with
  | true, false => bif o then some (some (.inl (.inr (.inr ())))) else
      some (some (.inl (.inl (closedStrand e))))
  | true, true => bif o then some (some (.inl (.inl (openStrand e b)))) else some none
  | false, false => bif o then some (some (.inr (closedStrand e))) else
      some (some (.inl (.inr (.inr ()))))
  | false, true => bif o then none else some (some (.inr (openStrand e b)))

/-- The inverse of `aroundMap`. -/
def aroundInv : Option (BigonArc B F) → Option (Option (AroundArc C F))
  | none => bif o then some (some (.inl (.inl (closedStrand e)))) else
      some (some (.inr (closedStrand e)))
  | some (.inl z) => bigonInv e b o p z
  | some (.inr (.inl (.inl d))) =>
      if d = b then (bif o then some (some (.inl (.inr (.inl (V.out b)))))
        else some (some (.inl (.inl (openStrand e b)))))
      else some (some (.inl (.inl (openStrand e d))))
  | some (.inr (.inl (.inr w))) => if w = V.out b then (bif o then some none else none) else
      some (some (.inl (.inr (.inl w))))
  | some (.inr (.inr d)) => if d = b then (bif o then some (some (.inr (openStrand e b))) else
      some (some (.inl (.inr (.inl (V.out b)))))) else some (some (.inr (openStrand e d)))

end Arcs

section Lemmas

variable [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable {F : Type} [DecidableEq F] {s : C → Bool} {e : C ≃ B ⊕ Unit} {b : B} {g : Bool}
  {V : Web B F}

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem apply_closedStrand : e (closedStrand e) = .inr () := e.apply_symm_apply _

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem apply_openStrand (d : B) : e (openStrand e d) = .inl d := e.apply_symm_apply _

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
theorem openStrand_injective : Function.Injective (openStrand e) := fun _ _ h =>
  Sum.inl_injective (e.symm.injective h)

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem closedStrand_ne_openStrand (d : B) : closedStrand e ≠ openStrand e d :=
  closedStrand_ne e d

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem openStrand_ne_closedStrand (d : B) : openStrand e d ≠ closedStrand e :=
  (closedStrand_ne e d).symm

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem openStrand_inj {d d' : B} : openStrand e d = openStrand e d' ↔ d = d' :=
  openStrand_injective.eq_iff

omit [Fintype C] [Fintype B] [DecidableEq B] in
@[simp] theorem crossingPerm_closed (q : Bool) :
    crossingPerm e b q (closedStrand e) = bif q then openStrand e b else closedStrand e := by
  cases q <;> simp [crossingPerm]

omit [Fintype C] [Fintype B] [DecidableEq B] in
@[simp] theorem crossingPerm_open (q : Bool) :
    crossingPerm e b q (openStrand e b) = bif q then closedStrand e else openStrand e b := by
  cases q <;> simp [crossingPerm]

omit [Fintype C] [Fintype B] [DecidableEq B] in
@[simp] theorem crossingPerm_other (q : Bool) {d : B} (hd : d ≠ b) :
    crossingPerm e b q (openStrand e d) = openStrand e d := by
  cases q <;> simp [crossingPerm, swap_apply_of_ne_of_ne, hd]

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem webBeside_out_closed : (webBeside e V).out (closedStrand e) = .inr () := by
  change (V.tensor (strandsWeb Unit)).out (e (e.symm _)) = _
  rw [e.apply_symm_apply]
  rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem webBeside_out_open (d : B) :
    (webBeside e V).out (openStrand e d) = .inl (V.out d) := by
  change (V.tensor (strandsWeb Unit)).out (e (e.symm _)) = _
  rw [e.apply_symm_apply]
  rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem webBeside_next_inl (w : F) : (webBeside e V).next (.inl w) = .inl (V.next w) := rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem webBeside_next_inr : (webBeside e V).next (.inr ()) = .inr () := rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem webBeside_notMem {w : F} (hw : w ∉ Set.range V.out) :
    (.inl w : F ⊕ Unit) ∉ Set.range (webBeside e V).out := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  rcases y with d | ⟨⟩
  · exact hw ⟨d, Sum.inl_injective ((webBeside_out_open d).symm.trans hx)⟩
  · exact Sum.inr_ne_inl ((webBeside_out_closed (V := V)).symm.trans hx)

omit [Fintype B] in
@[simp] theorem bigonGlue_false_cut : bigonGlue b g (.inl false) =
    bif g then .inr b else .inl true := by
  cases g <;> simp [bigonGlue, swap_apply_of_ne_of_ne]

omit [Fintype B] in
@[simp] theorem bigonGlue_true_cut : bigonGlue b g (.inl true) =
    bif g then .inl false else .inr b := by
  cases g <;> simp [bigonGlue, swap_apply_of_ne_of_ne]

omit [Fintype B] in
@[simp] theorem bigonGlue_strand : bigonGlue b g (.inr b) =
    bif g then .inl true else .inl false := by
  cases g <;> simp [bigonGlue, swap_apply_of_ne_of_ne]

omit [Fintype B] in
@[simp] theorem bigonGlue_other {d : B} (hd : d ≠ b) : bigonGlue b g (.inr d) = .inr d := by
  cases g <;> simp [bigonGlue, swap_apply_of_ne_of_ne, hd]

section Spliced

variable {θ : Perm (Bool ⊕ B)} {t : B → Bool}

/-- The bigon beside a padded web, before gluing. -/
abbrev bigonBeside (V : Web B F) (t : B → Bool) : Web (Bool ⊕ B) ((Bool ⊕ Bool) ⊕ ((B ⊕ F) ⊕ B)) :=
  bigonTable.tensor (sandwich t 1 1 V)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem bigonBeside_out_false : (bigonBeside V t).out (.inl false) = .inl (.inl true) :=
  rfl

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem bigonBeside_out_true : (bigonBeside V t).out (.inl true) = .inl (.inr true) :=
  rfl

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem bigonBeside_out_top {d : B} (hd : t d = true) :
    (bigonBeside V t).out (.inr d) = .inr (.inl (.inl d)) :=
  congrArg Sum.inr (sandwich_out_top hd)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem bigonBeside_out_bottom {d : B} (hd : t d = false) :
    (bigonBeside V t).out (.inr d) = .inr (.inr d) :=
  congrArg Sum.inr (sandwich_out_bottom hd)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem bigonBeside_notMem {y} (h₁ : y ≠ .inl (.inl true)) (h₂ : y ≠ .inl (.inr true))
    (h₃ : ∀ d, t d = true → y ≠ .inr (.inl (.inl d))) (h₄ : ∀ d, t d = false → y ≠ .inr (.inr d)) :
    y ∉ Set.range (bigonBeside V t).out := by
  rintro ⟨(_ | _) | d, rfl⟩
  · exact h₁ rfl
  · exact h₂ rfl
  · cases hd : t d
    · exact h₄ d hd (bigonBeside_out_bottom hd)
    · exact h₃ d hd (bigonBeside_out_top hd)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
/-- The successor in the bigon, after the first arc. -/
@[simp] theorem spliced_next_inl_false :
    ((bigonBeside V t).reglue θ).next (.inl (.inl false)) = .inl (.inr false) := by
  rw [Web.reglue_next_of_notMem]
  · rfl
  · exact bigonBeside_notMem (by simp) (by simp) (by simp) (by simp)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem spliced_next_inr_false :
    ((bigonBeside V t).reglue θ).next (.inl (.inr false)) = .inl (.inl true) := by
  rw [Web.reglue_next_of_notMem]
  · rfl
  · exact bigonBeside_notMem (by simp) (by simp) (by simp) (by simp)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem spliced_next_inl_true : ((bigonBeside V t).reglue θ).next (.inl (.inl true)) =
    (bigonBeside V t).next ((bigonBeside V t).out (θ (.inl false))) :=
  Web.reglue_next_out _ _ (Sum.inl false)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
@[simp] theorem spliced_next_inr_true : ((bigonBeside V t).reglue θ).next (.inl (.inr true)) =
    (bigonBeside V t).next ((bigonBeside V t).out (θ (.inl true))) :=
  Web.reglue_next_out _ _ (Sum.inl true)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem spliced_next_upper_top {d : B} (hd : t d = true) :
    ((bigonBeside V t).reglue θ).next (.inr (.inl (.inl d))) =
      (bigonBeside V t).next ((bigonBeside V t).out (θ (.inr d))) := by
  rw [← bigonBeside_out_top hd]
  exact Web.reglue_next_out _ _ _

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem spliced_next_lower_bottom {d : B} (hd : t d = false) :
    ((bigonBeside V t).reglue θ).next (.inr (.inr d)) =
      (bigonBeside V t).next ((bigonBeside V t).out (θ (.inr d))) := by
  rw [← bigonBeside_out_bottom hd]
  exact Web.reglue_next_out _ _ _

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem spliced_next_upper_bottom {d : B} (hd : t d = false) :
    ((bigonBeside V t).reglue θ).next (.inr (.inl (.inl d))) =
      .inr (.inl (.inr (V.next (V.out d)))) := by
  rw [Web.reglue_next_of_notMem]
  · exact congrArg Sum.inr (sandwich_next_upper_bottom hd)
  · refine bigonBeside_notMem (by simp) (by simp) ?_ (by simp)
    rintro d' hd' h
    obtain rfl : d' = d := by simpa using h.symm
    simp_all

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem spliced_next_lower_top {d : B} (hd : t d = true) :
    ((bigonBeside V t).reglue θ).next (.inr (.inr d)) = .inr (.inl (.inr (V.next (V.out d)))) := by
  rw [Web.reglue_next_of_notMem]
  · exact congrArg Sum.inr (sandwich_next_lower_top hd)
  · refine bigonBeside_notMem (by simp) (by simp) (by simp) ?_
    rintro d' hd' h
    obtain rfl : d' = d := by simpa using h.symm
    simp_all

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem spliced_next_middle {w : F} :
    ((bigonBeside V t).reglue θ).next (.inr (.inl (.inr w))) =
      .inr ((sandwich t 1 1 V).next (.inl (.inr w))) := by
  rw [Web.reglue_next_of_notMem]
  · rfl
  · exact bigonBeside_notMem (by simp) (by simp) (by simp) (by simp)

end Spliced

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
theorem strand_cases (x : C) : x = closedStrand e ∨ ∃ d, x = openStrand e d := by
  obtain ⟨y, rfl⟩ := e.symm.surjective x
  rcases y with d | ⟨⟩
  · exact .inr ⟨d, rfl⟩
  · exact .inl rfl

section BesideMiddle

variable {σ τ : Perm C} {d : B}

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem besideMiddle_open_top (h : s (openStrand e d) = true) :
    (sandwich s σ τ (webBeside e V)).next (.inl (.inr (.inl (V.out d)))) =
      .inl (.inl (σ (openStrand e d))) := by
  rw [← webBeside_out_open (e := e) d]
  exact sandwich_next_middle_top h

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem besideMiddle_open_bottom (h : s (openStrand e d) = false) :
    (sandwich s σ τ (webBeside e V)).next (.inl (.inr (.inl (V.out d)))) =
      .inr (τ (openStrand e d)) := by
  rw [← webBeside_out_open (e := e) d]
  exact sandwich_next_middle_bottom h

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem besideMiddle_closed_top (h : s (closedStrand e) = true) :
    (sandwich s σ τ (webBeside e V)).next (.inl (.inr (.inr ()))) =
      .inl (.inl (σ (closedStrand e))) := by
  rw [← webBeside_out_closed (e := e) (V := V)]
  exact sandwich_next_middle_top h

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem besideMiddle_closed_bottom (h : s (closedStrand e) = false) :
    (sandwich s σ τ (webBeside e V)).next (.inl (.inr (.inr ()))) = .inr (τ (closedStrand e)) := by
  rw [← webBeside_out_closed (e := e) (V := V)]
  exact sandwich_next_middle_bottom h

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem besideMiddle_inner {w : F} (hw : ∀ d, ¬V.out d = w) :
    (sandwich s σ τ (webBeside e V)).next (.inl (.inr (.inl w))) = .inl (.inr (.inl (V.next w))) :=
  sandwich_next_middle (webBeside_notMem fun ⟨d, h⟩ => hw d h)

omit [Fintype B] [DecidableEq B] [DecidableEq F] in
theorem padded_inner {t : B → Bool} {w : F} (hw : ∀ d, ¬V.out d = w) :
    (sandwich t 1 1 V).next (.inl (.inr w)) = .inl (.inr (V.next w)) :=
  sandwich_next_middle fun ⟨d, h⟩ => hw d h

end BesideMiddle

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
@[simp] theorem openSides_apply (d : B) : openSides s e d = s (openStrand e d) := rfl

@[simp] theorem upperArc_ne_lowerArc (p t t' : Bool) : upperArc p t ≠ lowerArc p t' := by
  cases p <;> simp [upperArc, lowerArc]

@[simp] theorem lowerArc_ne_upperArc (p t t' : Bool) : lowerArc p t ≠ upperArc p t' := by
  cases p <;> simp [upperArc, lowerArc]

/-- The simplification set for the successors in the change of cuts. -/
local macro "bigon_simp" : tactic => `(tactic| simp_all [subdivide_next_none, subdivide_next_some,
  aroundMap, firstCut, secondCut, upperMap, lowerMap, middleMap, bigonCut, upperArc, lowerArc,
  sandwich_out_top, sandwich_out_bottom, spliced_next_lower_bottom, spliced_next_lower_top,
  spliced_next_upper_bottom, spliced_next_upper_top, spliced_next_middle, sandwich_next_middle_top,
  sandwich_next_middle_bottom, sandwich_next_upper_top, sandwich_next_upper_bottom,
  sandwich_next_lower_top, sandwich_next_lower_bottom, bigonBeside_out_top, bigonBeside_out_bottom,
  besideMiddle_open_top, besideMiddle_open_bottom,
  besideMiddle_closed_top, besideMiddle_closed_bottom, besideMiddle_inner, padded_inner]
  <;> (try split_ifs) <;> simp_all [subdivide_next_none, subdivide_next_some,
  aroundMap, firstCut, secondCut, upperMap, lowerMap, middleMap, bigonCut, upperArc, lowerArc,
  sandwich_out_top, sandwich_out_bottom, spliced_next_lower_bottom, spliced_next_lower_top,
  spliced_next_upper_bottom, spliced_next_upper_top, spliced_next_middle, sandwich_next_middle_top,
  sandwich_next_middle_bottom, sandwich_next_upper_top, sandwich_next_upper_bottom,
  sandwich_next_lower_top, sandwich_next_lower_bottom, bigonBeside_out_top, bigonBeside_out_bottom,
  besideMiddle_open_top, besideMiddle_open_bottom,
  besideMiddle_closed_top, besideMiddle_closed_bottom, besideMiddle_inner, padded_inner])

omit [Fintype C] [Fintype B] in
theorem aroundMap_next_none (o p : Bool) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e b) = o) :
    aroundMap e b o p V ((aroundSmoothing s e b o p V).next none) =
      (splicedSmoothing s e b o p V).next (aroundMap e b o p V none) := by
  cases o <;> cases p <;> bigon_simp

omit [Fintype C] [Fintype B] in
/-- The arcs of the closed stack and of the spliced bigon have the same successors. -/
theorem aroundMap_next (o p : Bool) (hc : s (closedStrand e) = !o)
    (hb : s (openStrand e b) = o) (x) :
    aroundMap e b o p V ((aroundSmoothing s e b o p V).next x) =
      (splicedSmoothing s e b o p V).next (aroundMap e b o p V x) := by
  rcases x with _ | _ | ((x | m) | x)
  · exact aroundMap_next_none o p hc hb
  · cases o <;> cases p <;> bigon_simp
  · rcases strand_cases (e := e) x with rfl | ⟨d, rfl⟩
    · cases o <;> cases p <;> bigon_simp
    · by_cases hd : d = b
      · subst hd; cases o <;> cases p <;> bigon_simp
      · cases hsd : s (openStrand e d) <;> cases o <;> cases p <;> bigon_simp
  · rcases m with w | ⟨⟨⟩⟩
    · by_cases hw : ∃ d, V.out d = w
      · obtain ⟨d, rfl⟩ := hw
        by_cases hd : d = b
        · subst hd; cases o <;> cases p <;> bigon_simp
        · cases hsd : s (openStrand e d) <;> cases o <;> cases p <;> bigon_simp
      · push Not at hw
        cases o <;> cases p <;> bigon_simp
    · cases o <;> cases p <;> bigon_simp
  · rcases strand_cases (e := e) x with rfl | ⟨d, rfl⟩
    · cases o <;> cases p <;> bigon_simp
    · by_cases hd : d = b
      · subst hd; cases o <;> cases p <;> bigon_simp
      · cases hsd : s (openStrand e d) <;> cases o <;> cases p <;> bigon_simp
omit [Fintype C] [DecidableEq C] [Fintype B] in
theorem aroundInv_aroundMap (o p : Bool) (x) : aroundInv e b o p V (aroundMap e b o p V x) = x := by
  rcases x with _ | _ | ((x | (w | ⟨⟨⟩⟩)) | x)
  · cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, lowerArc]
  · cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, upperArc]
  · rcases strand_cases (e := e) x with rfl | ⟨d, rfl⟩
    · cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, upperMap, upperArc]
    · by_cases hd : d = b
      · subst hd
        cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, upperMap, upperArc]
      · cases o <;> cases p <;> simp [aroundMap, aroundInv, upperMap, hd]
  · by_cases hw : w = V.out b
    · subst hw
      cases o <;> cases p <;> simp [aroundMap, aroundInv, middleMap]
    · cases o <;> cases p <;> simp [aroundMap, aroundInv, middleMap, hw]
  · cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, middleMap, upperArc, lowerArc]
  · rcases strand_cases (e := e) x with rfl | ⟨d, rfl⟩
    · cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, lowerMap, lowerArc]
    · by_cases hd : d = b
      · subst hd
        cases o <;> cases p <;> simp [aroundMap, aroundInv, bigonInv, lowerMap, lowerArc]
      · cases o <;> cases p <;> simp [aroundMap, aroundInv, lowerMap, hd]

omit [Fintype C] [Fintype B] in
/-- The arcs at the cuts correspond. -/
theorem aroundMap_out (o p : Bool) (hc : s (closedStrand e) = !o) (hb : s (openStrand e b) = o)
    (d : B) :
    aroundMap e b o p V ((aroundSmoothing s e b o p V).out (openStrand e d)) =
      (splicedSmoothing s e b o p V).out (bigonCuts b (p ^^ o) d) := by
  simp only [subdivide_out, Web.reglue_out]
  by_cases hd : d = b
  · subst hd
    cases o <;> cases p <;> simp_all [aroundMap, upperMap, lowerMap, bigonCuts, upperArc, lowerArc,
      sandwich_out_top, sandwich_out_bottom]
  · cases hsd : s (openStrand e d) <;> cases o <;> cases p <;>
      simp_all [aroundMap, upperMap, lowerMap, bigonCuts, sandwich_out_top,
        sandwich_out_bottom]

omit [Fintype C] [Fintype B] in
theorem aroundMap_tail_middle (o p : Bool) (w : F) :
    aroundMap e b o p V (Web.recutTail (secondCut e b o V)
      (Web.recutTail (firstCut e b o V) (.inl (.inr (.inl w))))) =
      Web.recutTail (bigonCut o p) (.inr (.inl (.inr w))) := by
  by_cases hw : w = V.out b
  · subst hw
    cases o <;> cases p <;> simp [Web.recutTail, swap_apply_def, aroundMap, firstCut,
      secondCut, bigonCut]
  · cases o <;> cases p <;> simp [Web.recutTail, swap_apply_def, aroundMap, middleMap, firstCut,
      secondCut, bigonCut, hw]

omit [Fintype C] [Fintype B] in
theorem aroundMap_tail_upper (o p : Bool) (t : Bool) :
    aroundMap e b o p V (Web.recutTail (secondCut e b o V)
      (Web.recutTail (firstCut e b o V)
        (.inl (.inl (bif t then openStrand e b else closedStrand e))))) =
      Web.recutTail (bigonCut o p) (.inl (upperArc p t)) := by
  cases t <;> cases o <;> cases p <;> simp [Web.recutTail, swap_apply_def, aroundMap, upperMap,
    firstCut, secondCut, bigonCut, upperArc, lowerArc]

omit [Fintype C] [Fintype B] in
theorem aroundMap_tail_lower (o p : Bool) (t : Bool) :
    aroundMap e b o p V (Web.recutTail (secondCut e b o V)
      (Web.recutTail (firstCut e b o V) (.inr (bif t then openStrand e b else closedStrand e)))) =
      Web.recutTail (bigonCut o p) (.inl (lowerArc p t)) := by
  cases t <;> cases o <;> cases p <;> simp [Web.recutTail, swap_apply_def, aroundMap, lowerMap,
    firstCut, secondCut, bigonCut, upperArc, lowerArc]

variable [Fintype F]

omit [DecidableEq C] in
theorem aroundMap_bijective (o p : Bool) : Function.Bijective (aroundMap e b o p V) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective (aroundInv_aroundMap o p), ?_⟩
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit,
    Fintype.card_congr e]
  omega

/-- The arcs of the closed stack, with two more arcs, as arcs of the spliced bigon with one more
arc. -/
def aroundEquiv (o p : Bool) : Option (Option (AroundArc C F)) ≃ Option (BigonArc B F) :=
  .ofBijective _ (aroundMap_bijective (e := e) (b := b) (V := V) o p)

end Lemmas

section Reordering

variable [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

variable (s : C → Bool) (e : C ≃ B ⊕ Unit) (b : B) (o : Bool) (W : Diagram P k B)

private theorem viaEmbedding_eq_viaFintypeEmbedding {C E : Type} [Fintype C] [DecidableEq E]
    (θ : Perm C) (f : C ↪ E) : θ.viaEmbedding f = θ.viaFintypeEmbedding f := by
  refine Equiv.ext fun x => ?_
  by_cases h : x ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    rw [θ.viaEmbedding_apply, θ.viaFintypeEmbedding_apply_image]
  · rw [θ.viaEmbedding_apply_of_notMem f x h, θ.viaFintypeEmbedding_apply_notMem_range f h]

/-- The first smoothing of the antiparallel bigon. -/
theorem antiparallelBigon_web :
    (antiparallelBigon (P := P) (k := k)).smoothing.web = bigonTable := by
  refine Web.ext (Equiv.ext ?_) (Function.Embedding.ext ?_)
  · simp only [antiparallelBigon, Diagram.compose, Diagram.smoothing, FoamCat.tensorObj,
      Web.tensor, Web.reglue, Web.reindex, viaEmbedding_eq_viaFintypeEmbedding]
    rintro ((_ | _) | (_ | _)) <;> rfl
  · rintro (_ | _) <;> rfl

/-- The crossings of the two strand crossings and of `W`, and of the bigon and `W`. -/
def aroundCrossings (q : Bool) (X : Type) :
    (Unit ⊕ (X ⊕ Empty)) ⊕ Unit ≃ (Unit ⊕ Unit) ⊕ ((Empty ⊕ X) ⊕ Empty) where
  toFun
    | .inl (.inl ()) => .inl (bif q then .inl () else .inr ())
    | .inr () => .inl (bif q then .inr () else .inl ())
    | .inl (.inr (.inl c)) => .inr (.inl (.inr c))
  invFun
    | .inl (.inl ()) => bif q then .inl (.inl ()) else .inr ()
    | .inl (.inr ()) => bif q then .inr () else .inl (.inl ())
    | .inr (.inl (.inr c)) => .inl (.inr (.inl c))
  left_inv := by rintro ((⟨⟩ | (_ | x)) | ⟨⟩) <;> (try exact x.elim) <;> cases q <;> rfl
  right_inv := by
    rintro ((⟨⟩ | ⟨⟩) | ((x | _) | y)) <;> (try exact x.elim) <;> (try exact y.elim) <;>
      cases q <;> rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

set_option hygiene false in
/-- The change of cuts for a given sign of the upper crossing. -/
local macro "bigon_reordering" q:term : term => `(
  { left := ((FoamCat.Refinement.refl (aroundStack s e b $q W).smoothing).insert
      (firstCut e b o W.smoothing.web)).insert (secondCut e b o W.smoothing.web)
    right := (FoamCat.Refinement.refl
      ((bigonContext b ($q ^^ o) (padded s e W)).plug antiparallelBigon).smoothing).insert
        (bigonCut o $q)
    arc := aroundEquiv (e := e) (b := b) (V := W.smoothing.web) o $q
    smoothing := (relabel_eq_iff _).mpr ⟨fun x => by
        have h := aroundMap_next (s := s) (e := e) (b := b) (V := W.smoothing.web) o $q hc hb x
        simp only [splicedSmoothing, ← antiparallelBigon_web (P := P) (k := k)] at h
        exact h.symm,
      fun d => by
        have h := aroundMap_out (s := s) (e := e) (b := b) (V := W.smoothing.web) o $q hc hb d
        simp only [splicedSmoothing, ← antiparallelBigon_web (P := P) (k := k)] at h
        exact h.symm,
      show (aroundStack s e b $q W).smoothing.shift =
          ((bigonContext b ($q ^^ o) (padded s e W)).plug antiparallelBigon).smoothing.shift by
        change _ + _ + _ = _ + _
        simp only [aroundStack, padded, antiparallelBigon, Diagram.smoothing, Diagram.compose,
          Vertical.stack, strandCrossing, FoamCat.tensorObj, FoamCat.shiftBy, beside,
          strandsDiagram, permWeb, Vertical.strands, FoamCat.twoArcs, Bool.not_true,
          Bool.not_false, bigonContext, DiagramContext.plug]
        ring⟩
    crossing := aroundCrossings $q _
    pair := by
      rintro ((⟨⟩ | (c | x)) | ⟨⟩)
      · exact congrArg₂ (fun x y => s(x, y)) (aroundMap_tail_upper o $q false).symm
          (aroundMap_tail_upper o $q true).symm
      · exact congrArg₂ (fun x y => s(x, y)) (aroundMap_tail_middle o $q _).symm
          (aroundMap_tail_middle o $q _).symm
      · exact x.elim
      · exact congrArg₂ (fun x y => s(x, y)) (aroundMap_tail_lower o $q false).symm
          (aroundMap_tail_lower o $q true).symm
    base := by
      rintro ((⟨⟩ | (c | x)) | ⟨⟩)
      · rfl
      · rfl
      · exact x.elim
      · rfl })

/-- Up to a change of cuts, the two crossings around the closed strand are the antiparallel bigon
spliced into the strand `b` of `W`, padded by parallel strands. -/
def bigonReordering : (p : Bool) → s (closedStrand e) = !o → s (openStrand e b) = o →
    (aroundStack s e b p W).Reordering
      ((bigonContext b (p ^^ o) (padded s e W)).plug antiparallelBigon)
  | true, hc, hb => bigon_reordering true
  | false, hc, hb => bigon_reordering false

end Reordering

end ExoticS4.Gl2.Tangle.SweepAround
