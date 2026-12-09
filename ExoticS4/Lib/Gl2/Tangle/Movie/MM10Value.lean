/- The coefficient of MM10 (ETW Lemma 4.16, l.2137–2142; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Matches
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Unit
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM10Through

/-!
# The two sides of MM10 agree

Alternating colours at the top of a four-strand word select its oriented resolution and one state.
The coefficient of a map at this state is multiplicative and invariant under homotopy. It is one
for every R3 step and every exchange, so the unit relating the two sides of MM10 is one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM10
open CategoryTheory MovieTool Equiv ExoticS4.Movie.ExceptionalQuadruple ReferenceWord R3Input
open FoamCat
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {D E F : Diagram P k (Fin 4)}

/-- The selected resolution and state do not depend on the test. -/
theorem ThroughTest.entry_congr (u u' : ThroughTest D) (v v' : ThroughTest E)
    (f : D.complex.X ⟶ E.complex.X) : u.entry v f = u'.entry v' f := by
  obtain ⟨i, c, o, r⟩ := u
  obtain ⟨i', c', o', r'⟩ := u'
  obtain ⟨j, d, p, q⟩ := v
  obtain ⟨j', d', p', q'⟩ := v'
  obtain ⟨rfl, h, -⟩ := o' i _ r.1 r.2
  obtain ⟨rfl, h', -⟩ := p' j _ q.1 q.2
  change (f _ _).val (c _) (d _) = (f _ _).val (c' _) (d' _)
  rw [h, h']

/-- A map which sends states to states at the selected resolutions has coefficient one. -/
theorem ThroughTest.entry_eq_one [Nontrivial R] (u : ThroughTest D) (v : ThroughTest E)
    (f : D.complex.X ⟶ E.complex.X) (h : MapsStates (f u.index v.index)) : u.entry v f = 1 := by
  obtain ⟨τ, hτ⟩ := h _ u.realized.1
  have h₁ := (hτ τ).trans (Web.chi_pos rfl)
  obtain ⟨-, rfl⟩ := supported_at u v f _ τ (h₁.trans_ne one_ne_zero)
  exact h₁

/-- The alternating colours select the resolutions `i` and `j`, and the map has coefficient one
there. -/
def Normalized (f : D.complex ⟶ E.complex) (i : D.complex.X.ι) (j : E.complex.X.ι) : Prop :=
  ∃ (u : ThroughTest D) (v : ThroughTest E), u.index = i ∧ v.index = j ∧ u.entry v f.f = 1

private theorem cutColors_eq {X Y : FoamCat P k (Fin 4)} (f : X ⟶ Y) {σ : X.E → Bool}
    {τ : Y.E → Bool} (h : f.val σ τ ≠ 0) (top : Bool) :
    cutColors top X.web σ = cutColors top Y.web τ := by
  obtain ⟨-, -, hout, hin⟩ := f.property.supported _ _ h
  funext c
  unfold cutColors
  split <;> first | exact congrFun hout c | exact congrFun hin c

private theorem exists_factor (e : D.complex ≅ E.complex) [Nontrivial R] (j : E.complex.X.ι)
    (σ : (E.complex.X.X j).E → Bool) (ha : (E.complex.X.X j).web.Adm σ) :
    ∃ i τ, (e.inv.f j i).val σ τ ≠ 0 ∧ (e.hom.f i j).val τ σ ≠ 0 := by
  classical
  by_contra! h
  let coeff : ((E.complex.X.X j) ⟶ (E.complex.X.X j)) →+ R :=
    { toFun φ := φ.val σ σ
      map_zero' := rfl
      map_add' _ _ := rfl }
  have h₁ : coeff ((e.inv.f ≫ e.hom.f) j j) = 1 := by
    have h₀ : e.inv.f ≫ e.hom.f = 𝟙 E.complex.X := congrArg Cx.Hom.f e.inv_hom_id
    rw [h₀, Mat_.id_apply_self]
    exact (Web.proj_apply_self (E.complex.X.X j).web σ).trans (Web.chi_pos ha)
  refine one_ne_zero (h₁.symm.trans ?_)
  rw [Mat_.comp_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change ((e.inv.f j i).val ⬝ (e.hom.f i j).val) σ σ = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases h₂ : (e.inv.f j i).val σ τ = 0
  · rw [h₂, zero_mul]
  · rw [h i τ h₂, mul_zero]

namespace Normalized

theorem comp {f : D.complex ⟶ E.complex} {g : E.complex ⟶ F.complex} {i : D.complex.X.ι}
    {j j' : E.complex.X.ι} {l : F.complex.X.ι} (hf : Normalized f i j) (hg : Normalized g j' l) :
    Normalized (f ≫ g) i l := by
  obtain ⟨u, v, hu, -, h⟩ := hf
  obtain ⟨v', w, -, hw, h'⟩ := hg
  refine ⟨u, w, hu, hw, (u.entry_comp v w f.f g.f).trans ?_⟩
  rw [h, v.entry_congr v' w w, h', one_mul]

theorem trans {e : Cx.HEquiv D.complex E.complex} {f : Cx.HEquiv E.complex F.complex}
    {i : D.complex.X.ι} {j : E.complex.X.ι} {l : F.complex.X.ι} (he : Normalized e.hom i j)
    (hf : Normalized f.hom j l) : Normalized (e.trans f).hom i l := he.comp hf

theorem symm {e : Cx.HEquiv D.complex E.complex} {i : D.complex.X.ι} {j : E.complex.X.ι}
    (h : Normalized e.hom i j) : Normalized e.symm.hom j i := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  have h' := (u.entry_equiv v e).1
  rw [h, one_mul] at h'
  exact ⟨v, u, hv, hu, h'⟩

variable [Nontrivial R]

/-- An isomorphism matching the selected resolution carries the test with it. -/
theorem of_matches (u : ThroughTest D) {e : D.complex ≅ E.complex} {j : E.complex.X.ι}
    (h : Matches e u.index j) : Normalized e.hom u.index j := by
  obtain ⟨τ, hτ⟩ := h.1.2 _ u.realized.1
  have h₁ : (e.hom.f u.index j).val (u.color u.index) τ ≠ 0 :=
    ((hτ τ).trans (Web.chi_pos rfl)).trans_ne one_ne_zero
  have key (j' : E.complex.X.ι) (σ : (E.complex.X.X j').E → Bool)
      (ha : (E.complex.X.X j').web.Adm σ)
      (ht : cutColors true (E.complex.X.X j').web σ = alternating) :
      ∃ hj : j = j', σ = hj ▸ τ := by
    obtain ⟨i, ρ, h₂, h₃⟩ := exists_factor e j' σ ha
    obtain ⟨rfl, hρ, -⟩ := u.only i ρ ((e.inv.f j' i).property.supported _ _ h₂).2.1
      ((cutColors_eq _ h₂ true).symm.trans ht)
    subst hρ
    have hj : j = j' := by
      by_contra hn
      refine h₃ ?_
      rw [h.1.1 j' (Ne.symm hn)]
      rfl
    subst hj
    refine ⟨rfl, ?_⟩
    by_contra hn
    exact h₃ ((hτ σ).trans (Web.chi_neg hn))
  have ha := ((e.hom.f u.index j).property.supported _ _ h₁).2.1
  have ht := (cutColors_eq _ h₁ true).symm.trans u.realized.2
  have hb := (cutColors_eq _ h₁ false).symm.trans
    (u.only _ _ u.realized.1 u.realized.2).2.2
  classical
  let v : ThroughTest E :=
    { index := j
      color j' := if hj : j = j' then hj ▸ τ else fun _ => false
      only := by
        intro j' σ ha ht
        obtain ⟨rfl, hσ⟩ := key j' σ ha ht
        exact ⟨rfl, hσ.trans (dite_eq_left rfl).symm, hσ ▸ hb⟩
      realized := by
        rw [dite_eq_left rfl]
        exact ⟨ha, ht⟩ }
  exact ⟨u, v, rfl, rfl, u.entry_eq_one v e.hom.f h.1.2⟩

omit [Nontrivial R] in
private theorem stack_aux {D' E' : Diagram P k (Fin 4)} {g : Fin 4 ↪ Fin 4 ⊕ Fin 4}
    (hg : g = Placed.stackingBoundary) {e : Cx.HEquiv D.complex D'.complex}
    {f : Cx.HEquiv E.complex E'.complex} {i : D.complex.X.ι} {i' : D'.complex.X.ι}
    {j : E.complex.X.ι} {j' : E'.complex.X.ι} (he : Normalized e.hom i i')
    (hf : Normalized f.hom j j') :
    Normalized (D := .close g (.reglue (sumComm _ _) (D.tensor E)))
      (E := .close g (.reglue (sumComm _ _) (D'.tensor E')))
      (composeHEquiv (sumComm (Fin 4) (Fin 4)) g e f).hom (i, j) (i', j') := by
  subst hg
  obtain ⟨u, u', rfl, rfl, h⟩ := he
  obtain ⟨v, v', rfl, rfl, h'⟩ := hf
  refine ⟨u.stack v, u'.stack v', rfl, rfl, ?_⟩
  have ha := (u.stack v).realized.1
  change ((stackWeb (D.complex.X.X u.index).web (E.complex.X.X v.index).web).proj ⬝
    Web.tmul (e.hom.f u.index u'.index).val (f.hom.f v.index v'.index).val) _ _ = 1
  rw [Web.proj, Matrix.diagonal_mul]
  refine (congrArg (· * _) (Web.chi_pos ha)).trans ((one_mul _).trans ?_)
  exact (congrArg₂ (· * ·) h h').trans (one_mul 1)

omit [Nontrivial R] in
/-- Coefficients one multiply under vertical composition. -/
theorem stack {D' E' : Diagram P k (Fin 4)} {e : Cx.HEquiv D.complex D'.complex}
    {f : Cx.HEquiv E.complex E'.complex} {i : D.complex.X.ι} {i' : D'.complex.X.ι}
    {j : E.complex.X.ι} {j' : E'.complex.X.ι} (he : Normalized e.hom i i')
    (hf : Normalized f.hom j j') : Normalized (stackHEquiv e f).hom (i, j) (i', j') :=
  stack_aux (by ext c; fin_cases c <;> rfl) he hf

end Normalized

/-- Parallel strands carry the alternating colours from the top to the bottom. -/
def strandsTest : ThroughTest (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Fin 4))) where
  index := ()
  color _ := alternating
  only := by
    intro i σ _ ht
    have h : σ = alternating := by
      rw [← ht]
      funext c
      unfold cutColors
      split <;> rfl
    subst h
    refine ⟨rfl, rfl, ?_⟩
    funext c
    unfold cutColors
    split <;> rfl
  realized := by
    refine ⟨fun _ h => (h ⟨_, rfl⟩).elim, ?_⟩
    funext c
    unfold cutColors
    split <;> rfl

/-- The identity of a word has coefficient one at the oriented resolution. -/
theorem normalized_word : (w : List Signed) →
    Normalized (Cx.HEquiv.refl (word (P := P) (k := k) w).complex).hom (wordIndex w) (wordIndex w)
  | [] => ⟨strandsTest, strandsTest, rfl, rfl, strandsTest.entry_id⟩
  | x :: w => by
    obtain ⟨u, -, hu, -, -⟩ := Normalized.stack (e := .refl _) (f := .refl _)
      ⟨crossingTest x.1 x.2, crossingTest x.1 x.2, rfl, rfl, (crossingTest x.1 x.2).entry_id⟩
      (normalized_word w)
    exact ⟨u, u, hu, hu, u.entry_id⟩

variable [Nontrivial R]

/-- An isomorphism from a word matching its oriented resolution has coefficient one. -/
theorem normalized_iso {w : List Signed} {e : (word (P := P) (k := k) w).complex ≅ D.complex}
    {j : D.complex.X.ι} (h : Matches e (wordIndex w) j) :
    Normalized (Cx.HEquiv.ofIso e).hom (wordIndex w) j := by
  obtain ⟨u, -, hu, -⟩ := normalized_word (P := P) (k := k) w
  rw [← hu] at h ⊢
  exact .of_matches u h

omit [Nontrivial R] in
/-- Equal words are identified with coefficient one. -/
theorem normalized_congr {a b : List Signed} (h : a = b) :
    Normalized (Cx.HEquiv.ofIso (wordCongr (P := P) (k := k) h)).hom (wordIndex a)
      (wordIndex b) := by
  subst h
  exact normalized_word a

omit [Nontrivial R] in
theorem normalized_congr_symm {a b : List Signed} (h : a = b) :
    Normalized (Cx.HEquiv.ofIso (wordCongr (P := P) (k := k) h).symm).hom (wordIndex b)
      (wordIndex a) := by
  subst h
  exact normalized_word a

theorem matches_split (u c v : List Signed) :
    Matches (wordAppend (P := P) (k := k) u (c ++ v) ≪≫
      stackIso even (Iso.refl _) (wordAppend c v)) (wordIndex (u ++ (c ++ v)))
      (wordIndex u, (wordIndex c, wordIndex v)) :=
  (matches_wordAppend u (c ++ v)).trans
    (matches_stackIso even (Matches.refl _ (wordIndex u)) (matches_wordAppend c v))

/-- Extending a map to a longer word does not change its coefficient. -/
theorem normalized_insert (u v : List Signed) {a b : List Signed}
    {e : Cx.HEquiv (word (P := P) (k := k) a).complex (word b).complex}
    (h : Normalized e.hom (wordIndex a) (wordIndex b)) :
    Normalized (insertHEquiv u v e).hom (wordIndex (u ++ (a ++ v)))
      (wordIndex (u ++ (b ++ v))) :=
  (normalized_iso (matches_split u a v)).trans
    (((normalized_word u).stack (h.stack (normalized_word v))).trans
      (normalized_iso (matches_split u b v)).symm)

/-- An exchange of distant crossings has coefficient one. -/
theorem normalized_exchange (u v : List Signed) (p q : Bool) {a b : List Signed}
    (ha : a = u ++ ([(0, p), (2, q)] ++ v)) (hb : b = u ++ ([(2, q), (0, p)] ++ v)) :
    Normalized (exchangeStep (P := P) (k := k) u v p q ha hb).hom (wordIndex a) (wordIndex b) :=
  (normalized_congr ha).trans ((normalized_insert u v
    (normalized_iso (matches_exchangeWord p q))).trans (normalized_congr_symm hb))

omit [Nontrivial R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The states of three parallel strands are constant along each strand. -/
theorem eq_orientedState {σ : ReidemeisterThree.Arcs → Bool}
    (h : (orientedObject (P := P) (k := k)).web.Adm σ) : σ = orientedState (σ ∘ .inl ∘ .inl) := by
  have key (x : ReidemeisterThree.Arcs)
      (hx : ∀ c, (if c = 2 then .inr c else .inl (.inl c)) ≠ x) :
      σ (ReidemeisterThree.successor true false false false x) = σ x := by
    rw [← ReidemeisterThree.resolution_next]
    refine h x ?_
    rintro ⟨c, hc⟩
    exact hx c ((ReidemeisterThree.resolution_out true false false false c).symm.trans hc)
  have h₀ := key (.inl (.inr 0)) (by decide)
  have h₁ := key (.inl (.inr 1)) (by decide)
  have h₂ := key (.inl (.inl 2)) (by decide)
  have h₃ := key (.inr 0) (by decide)
  have h₄ := key (.inr 1) (by decide)
  have h₅ := key (.inl (.inr 2)) (by decide)
  funext x
  rcases x with (x | x) | x
  · rfl
  · fin_cases x
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂
  · fin_cases x
    · exact h₃.symm.trans h₀.symm
    · exact h₄.symm.trans h₁.symm
    · exact h₅.trans h₂

omit [Nontrivial R] [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem orientedState_out (a : Fin 3 → Bool) :
    (orientedObject (P := P) (k := k)).web.bdOut (orientedState a) = a := by
  funext c
  refine (congrArg (orientedState a)
    (ReidemeisterThree.resolution_out true false false false c)).trans ?_
  split <;> rfl

/-- A map of R3 words with oriented coefficients one sends states to states. -/
theorem mapsStates_oriented {p q r : Bool} (φ : (leftSigned (P := P) (k := k) p q r).complex ⟶
    (rightSigned p q r).complex) (h : ∀ σ, forwardCoefficient φ σ = 1) :
    MapsStates (φ.f (leftOriented p q r) (rightOriented p q r)) := by
  have key : MapsStates (forwardEntry φ) := by
    intro σ hσ
    refine ⟨σ, fun υ => ?_⟩
    by_cases hυ : υ = σ
    · subst hυ
      rw [Web.chi_pos rfl, eq_orientedState hσ]
      exact h _
    · rw [Web.chi_neg hυ]
      by_contra hn
      obtain ⟨-, ha, hout, -⟩ := (forwardEntry φ).property.supported _ _ hn
      rw [eq_orientedState hσ, eq_orientedState ha, orientedState_out, orientedState_out] at hout
      exact hυ ((eq_orientedState ha).trans ((congrArg orientedState hout.symm).trans
        (eq_orientedState hσ).symm))
  have e : φ.f (leftOriented p q r) (rightOriented p q r) =
      eqToHom (left_oriented_obj p q r) ≫ forwardEntry φ ≫
        eqToHom (right_oriented_obj p q r).symm := by
    simp [forwardEntry]
  rw [e]
  exact (mapsStates_eqToHom _).comp (key.comp (mapsStates_eqToHom _))

omit [Nontrivial R] in
theorem primitive_coefficient (i : Fin 4) (σ : Fin 3 → Bool) :
    forwardCoefficient (primitive (P := P) (k := k) i).hom σ = 1 := by
  fin_cases i
  · exact (ReidemeisterThree.mixedPrimitive_normalization true true).1 σ
  · refine (congrArg (fun f => f.val (orientedState σ) (orientedState σ))
      (ReidemeisterThree.negative_forwardEntry_id (P := P) (k := k))).trans
        (oriented_identity_coefficient σ)
  · exact (ReidemeisterThree.mixedPrimitive_normalization true false).1 σ
  · exact (ReidemeisterThree.mixedPrimitive_normalization true false).1 σ

/-- A map of boxes which sends states to states has coefficient one between words. -/
theorem normalized_place (turn : Bool) {A B : Diagram P k (Fin 3)} {i : A.complex.X.ι}
    {j : B.complex.X.ι} {v w : List Signed} {a : (word v).complex ≅ (place turn A).complex}
    {b : (word w).complex ≅ (place turn B).complex} (ha : Matches a (wordIndex v) (i, ()))
    (hb : Matches b (wordIndex w) (j, ())) (e : Cx.HEquiv A.complex B.complex)
    (he : MapsStates (e.hom.f i j)) :
    Normalized ((Cx.HEquiv.ofIso a).trans ((placeHEquiv turn e).trans (.ofIso b.symm))).hom
      (wordIndex v) (wordIndex w) := by
  have hl := normalized_iso ha
  have hr := normalized_iso hb
  refine hl.trans (Normalized.trans ?_ hr.symm)
  obtain ⟨-, u, -, hu, -⟩ := hl
  obtain ⟨-, u', -, hu', -⟩ := hr
  refine ⟨u, u', hu, hu', u.entry_eq_one u' _ ?_⟩
  rw [hu, hu']
  have h := (Sends.id (Diagram.flat (Vertical.strands (P := P) (k := k) (C := Unit))).complex.X
    (flatIndex _)).2
  exact (he.tensor h).reindex (diskCuts turn).toEmbedding

/-- Every placed R3 equivalence has coefficient one. -/
theorem normalized_box (turn : Bool) (i : Fin 4) :
    Normalized (boxStep (P := P) (k := k) turn i).hom (wordIndex (placedWord turn true (signs i)))
      (wordIndex (placedWord turn false (signs i))) :=
  normalized_place turn (matches_leftBox turn (signs i).1 (signs i).2.1 (signs i).2.2)
    (matches_rightBox turn (signs i).1 (signs i).2.1 (signs i).2.2) (primitive i)
    (mapsStates_oriented _ (primitive_coefficient i))

theorem normalized_event (turn left : Bool) (i : Fin 4) :
    Normalized (boxEvent (P := P) (k := k) turn left i).hom
      (wordIndex (placedWord turn left (signs i)))
      (wordIndex (placedWord turn (!left) (signs i))) :=
  match left with
  | true => normalized_box turn i
  | false => (normalized_box turn i).symm

theorem normalized_r3Step (side : Bool) (step : Fin 4) :
    Normalized (r3Step (P := P) (k := k) side step).hom (wordIndex (letters (before side step)))
      (wordIndex (letters (after side step))) :=
  (normalized_congr (before_letters side step)).trans
    ((normalized_insert _ _ (normalized_event _ _ _)).trans
      (normalized_congr_symm (after_letters side step)))

/-- The oriented resolution of a still. -/
abbrev stillIndex (side : Bool) (j : Fin 5) : (stillWord (P := P) (k := k) side j).complex.X.ι :=
  wordIndex (letters (still side j))

theorem normalized_beforeStep (side : Bool) (step : Fin 4) :
    Normalized (beforeStep (P := P) (k := k) side step).hom (stillIndex side step.castSucc)
      (wordIndex (letters (before side step))) :=
  match side, step with
  | true, 0 => normalized_exchange _ _ _ _ _ _
  | true, 1 => normalized_word _
  | true, 2 => normalized_word _
  | true, 3 => normalized_word _
  | false, 0 => normalized_word _
  | false, 1 => normalized_word _
  | false, 2 => normalized_exchange _ _ _ _ _ _
  | false, 3 => normalized_word _

theorem normalized_afterStep (side : Bool) (step : Fin 4) :
    Normalized (afterStep (P := P) (k := k) side step).hom
      (wordIndex (letters (after side step))) (stillIndex side step.succ) :=
  match side, step with
  | true, 0 => normalized_word _
  | true, 1 => (normalized_exchange _ _ _ _ _ _).symm
  | true, 2 => normalized_word _
  | true, 3 => normalized_word _
  | false, 0 => normalized_word _
  | false, 1 => normalized_word _
  | false, 2 => normalized_word _
  | false, 3 => (normalized_exchange _ _ _ _ _ _).symm

theorem normalized_band (side : Bool) (step : Fin 4) :
    Normalized (band (P := P) (k := k) side step).hom (stillIndex side step.castSucc)
      (stillIndex side step.succ) :=
  (normalized_beforeStep side step).trans
    ((normalized_r3Step side step).trans (normalized_afterStep side step))

theorem normalized_bands (side : Bool) :
    Normalized (bands (P := P) (k := k) side).hom (stillIndex side 0) (stillIndex side 4) :=
  (normalized_band side 0).trans ((normalized_band side 1).trans
    ((normalized_band side 2).trans (normalized_band side 3)))

theorem normalized_negativeSide :
    Normalized (negativeSide (P := P) (k := k)).hom (stillIndex true 0) (stillIndex true 4) :=
  (normalized_exchange _ _ _ _ _ _).trans
    ((normalized_bands false).trans (normalized_exchange _ _ _ _ _ _))

omit [Nontrivial R] in
/-- The two sides of MM10 are homotopic, with coefficient one (ETW Lemma 4.16, l.2137–2142). -/
theorem comparison (hinj : Function.Injective (algebraMap k R)) :
    Cx.Homotopic (positiveSide (P := P) (k := k)).hom negativeSide.hom := by
  obtain ⟨c, hc, -⟩ := positive_homotopic_negative (P := P) hinj
  have h1 : (c : k) = 1 := by
    refine hinj ?_
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    obtain ⟨u, v, -, -, h⟩ := normalized_bands (P := P) (k := k) true
    obtain ⟨u', v', -, -, h'⟩ := normalized_negativeSide (P := P) (k := k)
    have e := u.entry_homotopic v hc
    have e' : u.entry v (Cx.smulMap (c : k) (negativeSide (P := P) (k := k)).hom).f =
        (c : k) • u.entry v (negativeSide (P := P) (k := k)).hom.f := rfl
    rw [e', u.entry_congr u' v v' (negativeSide (P := P) (k := k)).hom.f, h', Algebra.smul_def,
      mul_one] at e
    rw [map_one, ← e]
    exact h
  rw [h1] at hc
  exact hc.trans (.of_eq (Cx.hom_ext (funext fun i => funext fun j => one_smul k _)))

end ExoticS4.Gl2.Tangle.Movie.MM10
