/- A crossing of two strands among any number of parallel strands. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.CrossingBeside
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Disk
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.DistantMatch

/-!
# A crossing of two strands

The external and internal crossings of the sweep are crossings of two strands among parallel ones.
Such a crossing is a crossing of fewer strands beside the remaining ones, up to a change of cuts.
The change of cuts has the same entries in the front and back diagrams and keeps the resolution.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C B S : Type} [Fintype C]
  [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]

/-- A web without circles, given by the ends which its arcs connect. -/
def permWeb (ρ : Perm C) : FoamCat P k C := ⟨C, ⟨ρ, .refl _⟩, 0⟩

/-- The crossing of the strands `a` and `b`, positive for `true` and negative for `false`. -/
def strandCrossing {a b : C} (h : a ≠ b) : Bool → Diagram P k C
  | true => .positive (permWeb (swap a b)) a b h
  | false => .negative (permWeb 1) a b h

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The resolutions of a positive and of a negative crossing, in the opposite order. -/
def strandChange {a b : C} (h : a ≠ b) :
    (strandCrossing (P := P) (k := k) h true).Match (strandCrossing h false) where
  index := Equiv.boolNot
  web
    | false => ⟨Equiv.refl C, fun x => (mul_one (swap a b) ▸ rfl :
        swap a b x = (swap a b * 1) x), fun _ => rfl⟩
    | true => ⟨Equiv.refl C, fun x => swap_apply_self a b x, fun _ => rfl⟩

/-- Whether a crossing is resolved by the turnback. -/
def turnback {a b : C} (h : a ≠ b) : (p : Bool) →
    (strandCrossing (P := P) (k := k) h p).complex.X.ι → Bool
  | true => Bool.not
  | false => id

theorem strandChange_sameParity {a b : C} (h : a ≠ b) :
    (strandChange (P := P) (k := k) h).SameParity := fun i => by cases i <;> rfl

/-- A web without circles beside parallel strands. -/
def permBeside (e : C ≃ B ⊕ S) (ρ : Perm C) (σ : Perm B) (n : ℤ)
    (h : ∀ x, e (ρ (e.symm x)) = sumCongr σ 1 x) : FoamCat.Beside
      ((permWeb (P := P) (k := k) ρ).shiftBy n) ((permWeb σ).shiftBy n) (strands (C := S)) e where
  arcs := e
  web := by
    refine Web.ext (Equiv.ext h) (Function.Embedding.ext fun c => ?_)
    change e c = (Function.Embedding.refl B).sumMap (Function.Embedding.refl S) (e c)
    rcases e c with x | x <;> rfl
  shift := (add_zero _).symm

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
theorem one_beside (e : C ≃ B ⊕ S) (x : B ⊕ S) :
    e ((1 : Perm C) (e.symm x)) = sumCongr (1 : Perm B) 1 x :=
  (e.apply_symm_apply x).trans (by rcases x with x | x <;> rfl)

omit [Fintype C] [Fintype B] [Fintype S] [DecidableEq S] in
theorem swap_beside (e : C ≃ B ⊕ S) {a b : C} {c d : B} (ha : e a = .inl c)
    (hb : e b = .inl d) (x : B ⊕ S) : e (swap a b (e.symm x)) = sumCongr (swap c d) 1 x := by
  classical
  rw [← e.injective.swap_apply, e.apply_symm_apply, ha, hb]
  exact congrFun (congrArg DFunLike.coe (Perm.sumCongr_swap_refl c d).symm) x

section Beside
variable (e : C ≃ B ⊕ S) {a b : C} {c d : B} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c)
  (hb : e b = .inl d)

/-- A crossing of two strands is a crossing beside the remaining strands. -/
def crossingBeside : (p : Bool) → CubeRecut (strandCrossing (P := P) (k := k) h p).complex
    (beside e (strandCrossing h' p)).complex
  | true => (permBeside e (swap a b) (swap c d) (-1) (swap_beside e ha hb)).crossingLeft
      (a := a) (b := b) (c := c) (d := d) ha hb h h' (-1)
  | false => (permBeside e 1 1 0 (one_beside e)).crossingLeft
      (a := a) (b := b) (c := c) (d := d) ha hb h h' 0

/-- The change of cuts keeps the resolution. -/
theorem crossingBeside_preserves (p : Bool) :
    Preserves (M := (strandCrossing (P := P) (k := k) h p).complex.X)
      (N := (beside e (strandCrossing (P := P) (k := k) h' p)).complex.X) (turnback h p)
      (fun i => turnback h' p i.1) (crossingBeside e h h' ha hb p).matrix := by
  cases p <;> exact preserves_recut _ fun _ => rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
private theorem recut_isPullback {X : FoamCat P k C} {Y : FoamCat P k B} {Z : FoamCat P k S}
    (u : FoamCat.Beside X Y Z e) : FoamCat.IsPullback u.recut.iso.hom u.arcs.symm := fun σ τ =>
  (u.recut_val σ τ).trans (Web.chi_congr (and_congr_right fun _ =>
    (u.arcs.eq_comp_symm τ σ).symm))

/-- The change of cuts has the same entries for the positive and the negative crossing. -/
theorem crossingBeside_sameEntries :
    SameEntries (strandChange (P := P) (k := k) h) (besideMatch e (strandChange h'))
      (crossingBeside e h h' ha hb true).matrix (crossingBeside e h h' ha hb false).matrix := by
  refine Diagram.Match.pullback_recut _ _ (crossingBeside e h h' ha hb true)
    (crossingBeside e h h' ha hb false) (fun i => by cases i <;> rfl)
    (fun i => match i with | false => e.symm | true => e.symm)
    (fun i => match i with | false => e.symm | true => e.symm) (fun i => ?_) (fun i => ?_) ?_
  · cases i
    · exact recut_isPullback e (permBeside e (swap a b) (swap c d) (-1) (swap_beside e ha hb))
    · exact recut_isPullback e ((permBeside e (swap a b) (swap c d) (-1)
        (swap_beside e ha hb)).surgeryLeft (a := a) (b := b) (c := c) (d := d) ha hb)
  · have u := (crossingBeside (P := P) (k := k) e h h' ha hb false).matrix_vertex
      ((strandChange h).index i)
    cases i
    · exact u ▸ recut_isPullback e ((permBeside e 1 1 0 (one_beside e)).surgeryLeft
        (a := a) (b := b) (c := c) (d := d) ha hb)
    · exact u ▸ recut_isPullback e (permBeside e 1 1 0 (one_beside e))
  · intro i x
    cases i <;> rcases x with x | x <;> rfl

end Beside

section Order
variable {a b : C} (h : a ≠ b)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Surgery does not depend on the order of the two strands. -/
theorem order_surgery {ρ ρ' : Perm C} (u : ρ = ρ') (n : ℤ) :
    FoamCat.surgery ((permWeb (P := P) (k := k) ρ).shiftBy n) a b =
      FoamCat.surgery ((permWeb ρ').shiftBy n) b a := by
  subst u
  exact FoamCat.surgery_comm ((permWeb ρ).shiftBy n) a b

/-- The two resolutions of a crossing, with its strands in the other order. -/
def orderRecut {ρ ρ' : Perm C} (u : ρ = ρ') (n : ℤ) : CubeRecut
    (Cx.twoTerm (((permWeb (P := P) (k := k) ρ).shiftBy n).saddle (a := a) (a' := b) h) n)
    (Cx.twoTerm (((permWeb (P := P) (k := k) ρ').shiftBy n).saddle (a := b) (a' := a) h.symm) n)
    where
  vertex := Equiv.refl _
  term
    | false => .identify (by rw [u] : (permWeb (P := P) (k := k) ρ).shiftBy n =
        (permWeb ρ').shiftBy n)
    | true => .identify (order_surgery u n)
  degree _ := rfl
  edge i j := by
    subst u
    cases i <;> cases j
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact (FoamCat.saddle_comm ((permWeb ρ).shiftBy n) (a := a) (b := b) h).trans
        (Category.id_comp _).symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm
    · exact Limits.zero_comp.trans Limits.comp_zero.symm

omit [Fintype C] [DecidableEq C] in
private theorem identify_isPullback {E : Type} [Fintype E] [DecidableEq E] {W V : Web C E}
    {n m : ℤ} (u : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, m⟩) :
    FoamCat.IsPullback (FoamCat.WebRecut.identify u).iso.hom (id : E → E) := by
  cases u
  exact FoamCat.isPullback_id _

/-- A crossing does not depend on the order of its strands. -/
def crossingOrder : (p : Bool) → CubeRecut (strandCrossing (P := P) (k := k) h p).complex
    (strandCrossing h.symm p).complex
  | true => orderRecut h (swap_comm a b) (-1)
  | false => orderRecut h rfl 0

/-- Changing the order of the strands keeps the resolution. -/
theorem crossingOrder_preserves (p : Bool) :
    Preserves (turnback (P := P) (k := k) h p) (turnback h.symm p) (crossingOrder h p).matrix := by
  cases p <;> exact preserves_recut _ fun _ => rfl

/-- Changing the order of the strands has the same entries for both signs. -/
theorem crossingOrder_sameEntries :
    SameEntries (strandChange (P := P) (k := k) h) (strandChange h.symm)
      (crossingOrder h true).matrix (crossingOrder h false).matrix := by
  refine Diagram.Match.pullback_recut _ _ (crossingOrder h true) (crossingOrder h false)
    (fun i => by cases i <;> rfl) (fun i => match i with | false => id | true => id)
    (fun i => match i with | false => id | true => id) (fun i => ?_) (fun i => ?_) ?_
  · cases i <;> exact identify_isPullback _
  · have u := (crossingOrder (P := P) (k := k) h false).matrix_vertex ((strandChange h).index i)
    cases i <;> exact u ▸ identify_isPullback _
  · intro i x
    cases i <;> rfl

end Order

end ExoticS4.Gl2.Tangle.SweepAround
