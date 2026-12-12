/- The R3 disks of MM10 as stacks of four-strand crossings (ETW Lemma 4.16, l.2137–2142). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Exchange
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalTurn

/-!
# Three-strand words inside four strands

A three-strand word beside a fourth strand is a stack of four-strand crossings. When the box is
turned by 180 degrees, its layers appear in the opposite order.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory MovieTool Equiv

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

namespace FoamCat
variable {C : Type}

/-- Surgery is symmetric in its two arcs. -/
theorem surgery_comm (X : FoamCat P k C) (a b : X.E) : X.surgery a b = X.surgery b a := by
  simp only [surgery, Web.surgery, swap_comm a b]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem comp_eqToHom_val {E : Type} [Fintype E] [DecidableEq E] {X : FoamCat P k C}
    {W V : Web C E} {n : ℤ} (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩) (hW : W = V)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) : (f ≫ eqToHom h).val = f.val := by
  subst hW
  rw [eqToHom_refl, Category.comp_id]

/-- The saddle is symmetric in its two arcs. -/
theorem saddle_comm (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    X.saddle h ≫ eqToHom (X.surgery_comm a b) = X.saddle h.symm := by
  refine FoamCat.hom_ext ((comp_eqToHom_val (X.surgery_comm a b)
    (by simp only [Web.surgery, swap_comm a b]) (X.saddle h)).trans ?_)
  refine congrArg Matrix.diagonal (funext fun σ => ?_)
  by_cases hs : σ a = σ b
  · rw [hs]
  · rw [Web.chi_neg fun h => hs h.2, Web.chi_neg fun h => hs h.2.symm, zero_mul, zero_mul]

/-- Exchanging the two arcs of a crossing. -/
def saddleSwap (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) (n : ℤ) :
    CubeRecut (Cx.twoTerm (X.saddle h) n) (Cx.twoTerm (X.saddle h.symm) n) where
  vertex := Equiv.refl _
  term i := match i with
    | false => .identity X
    | true => .identify (X.surgery_comm a b)
  degree _ := rfl
  edge i j := by
    cases i <;> cases j
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact (X.saddle_comm h).trans (Category.id_comp _).symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm

end FoamCat

namespace Movie.MM10
open ExoticS4.Movie.ExceptionalQuadruple ReferenceWord ReidemeisterThree

/-- The outgoing ends of the first two local strands lie at the top. -/
def localTop (c : Fin 3) : Bool := decide (c ≠ 2)

/-- The ends at the top of a box, which may be turned. -/
def boxTop (turn : Bool) (c : Fin 3) : Bool := if turn then !localTop c else localTop c

/-- The cuts of the box and the fourth strand. -/
def diskCuts (turn : Bool) : Fin 4 ≃ Fin 3 ⊕ Unit :=
  Equiv.ofBijective (diskBoundary turn) (by cases turn <;> decide)

/-- The four-strand convention restricts to the box and to the fourth strand. -/
theorem even_disk (turn : Bool) :
    (Sum.elim (boxTop turn) (fun _ : Unit => turn) ∘ diskCuts turn) = even := by
  cases turn <;> funext c <;> fin_cases c <;> rfl

theorem local_stack (D E : Diagram P k (Fin 3)) :
    ReidemeisterThree.stack D E = Vertical.stack localTop D E := by
  unfold ReidemeisterThree.stack Vertical.stack
  congr 1
  ext c
  fin_cases c <;> rfl

theorem placed_stack_even (D E : Diagram P k (Fin 4)) :
    Placed.stack D E = Vertical.stack even D E := by
  unfold Placed.stack Vertical.stack
  congr 1
  ext c
  fin_cases c <;> rfl

/-- A three-strand diagram beside the fourth strand. -/
def place (turn : Bool) (D : Diagram P k (Fin 3)) : Diagram P k (Fin 4) :=
  .close (diskCuts turn).toEmbedding (D.tensor (.flat (Vertical.strands (C := Unit))))

/-- The four-strand site of a local crossing. -/
def diskSite (turn isFirst : Bool) : Fin 3 :=
  if isFirst then (if turn then 2 else 0) else 1

/-- The three-strand web of a smoothing. -/
def localWeb (σ : Perm (Fin 3)) : FoamCat P k (Fin 3) := ⟨Fin 3, ⟨σ, Function.Embedding.refl _⟩, 0⟩

/-- A local smoothing beside the fourth strand. -/
def diskBeside (turn : Bool) (ρ : Perm (Fin 4)) (σ : Perm (Fin 3)) (n : ℤ)
    (h : ∀ x, diskCuts turn (ρ ((diskCuts turn).symm x)) = sumCongr σ 1 x) : FoamCat.Beside
      ((Placed.smoothing (P := P) (k := k) ρ).shiftBy n) ((localWeb σ).shiftBy n)
      (Vertical.strands (C := Unit)) (diskCuts turn) where
  arcs := diskCuts turn
  web := by
    refine Web.ext (Equiv.ext h) (Function.Embedding.ext fun c => ?_)
    change diskCuts turn c = (Function.Embedding.refl (Fin 3)).sumMap (Function.Embedding.refl Unit)
      (diskCuts turn c)
    rcases diskCuts turn c with x | x <;> rfl
  shift := (add_zero _).symm

/-- Parallel strands restrict to the box and to the fourth strand. -/
theorem one_compatible (turn : Bool) (x : Fin 3 ⊕ Unit) :
    diskCuts turn ((1 : Perm (Fin 4)) ((diskCuts turn).symm x)) = sumCongr (1 : Perm (Fin 3)) 1 x :=
  ((diskCuts turn).apply_symm_apply x).trans (by rcases x with x | x <;> rfl)

/-- Exchanging two strands of the box fixes the fourth strand. -/
theorem swap_compatible (turn : Bool) {l r : Fin 4} {a b : Fin 3}
    (hl : diskCuts turn l = .inl a) (hr : diskCuts turn r = .inl b) (x : Fin 3 ⊕ Unit) :
    diskCuts turn (swap l r ((diskCuts turn).symm x)) = sumCongr (swap a b) 1 x := by
  rw [← (diskCuts turn).injective.swap_apply, (diskCuts turn).apply_symm_apply, hl, hr]
  exact congrFun (congrArg DFunLike.coe (Perm.sumCongr_swap_refl a b).symm) x

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A negative local crossing beside the fourth strand. -/
def negativeLayer (turn : Bool) {l r : Fin 4} {a b : Fin 3} (hlr : l ≠ r) (hab : a ≠ b)
    (hl : diskCuts turn l = .inl a) (hr : diskCuts turn r = .inl b) :
    (Diagram.negative (Placed.smoothing (P := P) (k := k) 1) l r hlr).complex ≅
      (place turn (.negative (localWeb 1) a b hab)).complex :=
  ((diskBeside turn 1 1 0 (one_compatible turn)).crossingLeft (a := l) (b := r) (c := a) (d := b)
    hl hr hlr hab 0).iso

/-- A positive local crossing beside the fourth strand. -/
def positiveLayer (turn : Bool) {l r : Fin 4} {a b : Fin 3} (hlr : l ≠ r) (hab : a ≠ b)
    (hl : diskCuts turn l = .inl a) (hr : diskCuts turn r = .inl b) :
    (Diagram.positive (Placed.smoothing (P := P) (k := k) (swap l r)) l r hlr).complex ≅
      (place turn (.positive (localWeb (swap a b)) a b hab)).complex :=
  ((diskBeside turn (swap l r) (swap a b) (-1) (swap_compatible turn hl hr)).crossingLeft
    (a := l) (b := r) (c := a) (d := b) hl hr hlr hab (-1)).iso

/-- A negative crossing does not depend on the order of its arcs. -/
def negativeSwap {l r : Fin 4} (h : l ≠ r) :
    (Diagram.negative (Placed.smoothing (P := P) (k := k) 1) l r h).complex ≅
      (Diagram.negative (Placed.smoothing 1) r l h.symm).complex :=
  (FoamCat.saddleSwap (Placed.smoothing (P := P) (k := k) 1) (a := l) (b := r) h 0).iso

/-- A positive crossing does not depend on the order of its arcs. -/
def positiveSwap {l r : Fin 4} (h : l ≠ r) :
    (Diagram.positive (Placed.smoothing (P := P) (k := k) (swap l r)) l r h).complex ≅
      (Diagram.positive (Placed.smoothing (swap r l)) r l h.symm).complex :=
  (FoamCat.saddleSwap ((Placed.smoothing (P := P) (k := k) (swap l r)).shiftBy (-1)) (a := l)
    (b := r) h (-1)).iso ≪≫ eqToIso (by rw [swap_comm l r]; rfl)

/-- The local crossing on the first or the second pair of strands. -/
def localCrossing (isFirst positive : Bool) : Diagram P k (Fin 3) :=
  if isFirst then first positive else second positive

/-- Each local crossing beside the fourth strand is a four-strand crossing. -/
def layer (turn isFirst positive : Bool) :
    (Placed.crossing (P := P) (k := k) (diskSite turn isFirst) positive).complex ≅
      (place turn (localCrossing isFirst positive)).complex :=
  have h₀₁ : (0 : Fin 4) ≠ 1 := by decide +revert
  have h₁₂ : (1 : Fin 4) ≠ 2 := by decide +revert
  have h₂₃ : (2 : Fin 4) ≠ 3 := by decide +revert
  have g₀₂ : (0 : Fin 3) ≠ 2 := by decide +revert
  have g₁₂ : (1 : Fin 3) ≠ 2 := by decide +revert
  match turn, isFirst, positive with
  | false, true, false => negativeLayer false h₀₁ g₀₂ rfl rfl
  | false, true, true => positiveLayer false h₀₁ g₀₂ rfl rfl
  | false, false, false => negativeSwap h₁₂ ≪≫ negativeLayer false h₁₂.symm g₁₂ rfl rfl
  | false, false, true => positiveSwap h₁₂ ≪≫ positiveLayer false h₁₂.symm g₁₂ rfl rfl
  | true, true, false => negativeSwap h₂₃ ≪≫ negativeLayer true h₂₃.symm g₀₂ rfl rfl
  | true, true, true => positiveSwap h₂₃ ≪≫ positiveLayer true h₂₃.symm g₀₂ rfl rfl
  | true, false, false => negativeLayer true h₁₂ g₁₂ rfl rfl
  | true, false, true => positiveLayer true h₁₂ g₁₂ rfl rfl

/-- Placing a diagram beside the fourth strand preserves isomorphisms. -/
def placeIso (turn : Bool) {D E : Diagram P k (Fin 3)} (e : D.complex ≅ E.complex) :
    (place turn D).complex ≅ (place turn E).complex :=
  (Cx.map (FoamCat.reindex (diskCuts turn).toEmbedding)).mapIso
    (Vertical.tensorIso e (Iso.refl (Diagram.flat Vertical.strands).complex))

/-- Placing a vertical composite, for the convention of the box. -/
def placeComposite (turn : Bool) (D E : Diagram P k (Fin 3)) :
    (place turn (Vertical.stack (boxTop turn) D E)).complex ≅
      (Placed.stack (place turn D) (place turn E)).complex :=
  let wire : Diagram P k Unit := .flat Vertical.strands
  let t : Unit → Bool := fun _ => turn
  (Cx.map (FoamCat.reindex (diskCuts turn).toEmbedding)).mapIso
      (Vertical.tensorIso (Iso.refl (Vertical.stack (boxTop turn) D E).complex)
          (Vertical.unitAbove t wire).iso ≪≫
        (Vertical.interchange (boxTop turn) t D wire E wire).symm) ≪≫
    (Vertical.reindexRecut (Sum.elim (boxTop turn) t) (diskCuts turn) (D.tensor wire)
      (E.tensor wire)).iso.symm ≪≫
    eqToIso (congrArg Diagram.complex ((congrArg (fun s => Vertical.stack s (place turn D)
      (place turn E)) (even_disk turn)).trans (placed_stack_even _ _).symm))

/-- An upright box keeps the order of its layers. -/
def placeUpright (D E : Diagram P k (Fin 3)) :
    (place false (ReidemeisterThree.stack D E)).complex ≅
      (Placed.stack (place false D) (place false E)).complex :=
  placeIso false (eqToIso (congrArg Diagram.complex (local_stack D E))) ≪≫
    placeComposite false D E

/-- A turned box reverses the order of its layers. -/
def placeTurned (D E : Diagram P k (Fin 3)) :
    (place true (ReidemeisterThree.stack D E)).complex ≅
      (Placed.stack (place true E) (place true D)).complex :=
  placeIso true (eqToIso (congrArg Diagram.complex (local_stack D E)) ≪≫
    Vertical.turn localTop D E) ≪≫ placeComposite true E D

end Movie.MM10
end ExoticS4.Gl2.Tangle
