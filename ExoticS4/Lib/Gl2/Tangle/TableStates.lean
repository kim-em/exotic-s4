/- States of tables (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CanonicalPaths
public import ExoticS4.Lib.Gl2.Tangle.DiagramTable

/-!
# States of tables

The binary digits of a number colour the arcs of a table, or choose the smoothings at its
crossings. Conditions on states then become decidable conditions on numbers.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open Equiv CategoryTheory

namespace TableData
variable (d e : TableData)

/-- The arc which replaces `y` after the surgeries of the resolution `A`. -/
def turn (A y : ℕ) : ℕ :=
  (List.range d.fst.length).foldr (fun c z => if A.testBit c then
    if z = d.fst.getD c 0 then d.snd.getD c 0 else if z = d.snd.getD c 0 then d.fst.getD c 0
    else z else z) y

/-- The colours `M` are constant along the arcs of the resolution `A`. -/
def State (A M : ℕ) : Prop := ∀ x < d.next.length, x ∉ d.out →
  M.testBit (d.turn A (d.next.getD x 0)) = M.testBit x

/-- The two arcs at every crossing have different colours. -/
def Canonical (M : ℕ) : Prop := ∀ c < d.fst.length,
  M.testBit (d.fst.getD c 0) ≠ M.testBit (d.snd.getD c 0)

/-- The colour of an outgoing end. -/
def outColour (M c : ℕ) : Bool := M.testBit (d.out.getD c 0)

/-- The colour of an incoming end. -/
def inColour (A M c : ℕ) : Bool := M.testBit (d.turn A (d.next.getD (d.out.getD c 0) 0))

/-- The outgoing ends have the same colours. -/
def SameOut (M N : ℕ) : Prop := ∀ c < d.out.length, d.outColour M c = e.outColour N c

/-- The incoming ends have the same colours. -/
def SameIn (A M B N : ℕ) : Prop := ∀ c < d.out.length, d.inColour A M c = e.inColour B N c

instance (A M : ℕ) : Decidable (d.State A M) := by unfold State; infer_instance
instance (M : ℕ) : Decidable (d.Canonical M) := by unfold Canonical; infer_instance
instance (M N : ℕ) : Decidable (d.SameOut e M N) := by unfold SameOut; infer_instance
instance (A M B N : ℕ) : Decidable (d.SameIn e A M B N) := by unfold SameIn; infer_instance

/-- The state `(B, N)` is the only canonical state of `e` with the ends of `(A, M)`. -/
def Determines (A M B N : ℕ) : Prop := ∀ N' < 2 ^ e.next.length, e.Canonical N' →
  d.SameOut e M N' → ∀ B' < 2 ^ e.fst.length, e.State B' N' → d.SameIn e A M B' N' →
    N' = N % 2 ^ e.next.length ∧ B' = B % 2 ^ e.fst.length

/-- All crossings have degree zero in the resolution `A`. -/
def Oriented (A : ℕ) : Prop := ∀ c < d.fst.length, d.base.getD c 0 + (A.testBit c).toInt = 0

/-- The colours of a subdivision at the listed arcs. -/
def fineColours (l : List ℕ) (M : ℕ) : List Bool :=
  (List.range d.next.length).map M.testBit ++ l.map M.testBit

/-- The colours agree on a common subdivision. -/
def Agree (l r p : List ℕ) (M N : ℕ) : Prop := ∀ x < d.next.length + l.length,
  (d.fineColours l M).getD x false = (e.fineColours r N).getD (p.getD x 0) false

instance (A M B N : ℕ) : Decidable (d.Determines e A M B N) :=
  have (N' : ℕ) : Decidable (∀ B' < 2 ^ e.fst.length, e.State B' N' → d.SameIn e A M B' N' →
      N' = N % 2 ^ e.next.length ∧ B' = B % 2 ^ e.fst.length) :=
    @Nat.decidableBallLT _ (fun B' _ => e.State B' N' → d.SameIn e A M B' N' →
      N' = N % 2 ^ e.next.length ∧ B' = B % 2 ^ e.fst.length) fun _ _ => inferInstance
  @Nat.decidableBallLT _ (fun N' _ => e.Canonical N' → d.SameOut e M N' →
    ∀ B' < 2 ^ e.fst.length, e.State B' N' → d.SameIn e A M B' N' →
      N' = N % 2 ^ e.next.length ∧ B' = B % 2 ^ e.fst.length) fun _ _ => inferInstance
instance (A : ℕ) : Decidable (d.Oriented A) := by unfold Oriented; infer_instance
instance (l r p : List ℕ) (M N : ℕ) : Decidable (d.Agree e l r p M N) := by
  unfold Agree; infer_instance

end TableData

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C' : Type}

theorem Numbering.exists_testBit {A : Type} {n : ℕ} (a : Numbering A n) (σ : A → Bool) :
    ∃ M < 2 ^ n, ∀ x, M.testBit (a.code x) = σ x := by
  choose f hf using fun i : Fin n => a.surjective i i.isLt
  refine ⟨Nat.ofBits (σ ∘ f), Nat.ofBits_lt_two_pow _, fun x => ?_⟩
  rw [Nat.testBit_ofBits_lt _ _ (a.lt x)]
  exact congrArg σ (a.injective (hf _))

namespace Diagram

variable [CommRing k] [Algebra k R] [Invertible (2 : R)] {D E : Diagram P k C}

/-- The surgeries of a resolution. -/
def turn (D : Diagram P k C) (i : D.complex.X.ι) : Perm D.smoothing.E :=
  ((D.sites i).map fun p => swap p.1 p.2).prod

theorem arcs_next (i : D.complex.X.ι) (x : (D.complex.X.X i).E) :
    D.arcs i ((D.complex.X.X i).web.next x) = D.turn i (D.smoothing.web.next (D.arcs i x)) :=
  ((relabel_eq_iff (X := D.complex.X.X i) (Y := D.smoothing.surgeries (D.sites i))
    (D.arcs i)).mp (D.relabel_arcs i)).1 x |>.symm

theorem arcs_out (i : D.complex.X.ι) (c : C) :
    D.arcs i ((D.complex.X.X i).web.out c) = D.smoothing.web.out c :=
  ((relabel_eq_iff (X := D.complex.X.X i) (Y := D.smoothing.surgeries (D.sites i))
    (D.arcs i)).mp (D.relabel_arcs i)).2.1 c |>.symm

theorem isState_iff (i : D.complex.X.ι) (σ : D.smoothing.E → Bool) : D.IsState i σ ↔
    ∀ x, x ∉ Set.range D.smoothing.web.out →
      σ (D.turn i (D.smoothing.web.next x)) = σ x := by
  constructor
  · intro g x hx
    obtain ⟨x, rfl⟩ := (D.arcs i).surjective x
    rw [← arcs_next]
    refine g x ?_
    rintro ⟨c, rfl⟩
    exact hx ⟨c, (arcs_out i c).symm⟩
  · intro g x hx
    refine (congrArg σ (arcs_next i x)).trans (g (D.arcs i x) ?_)
    rintro ⟨c, hc⟩
    exact hx ⟨c, (D.arcs i).injective ((arcs_out i c).trans hc)⟩

namespace Table

variable {d e : TableData} (T : D.Table d) (U : E.Table e)

/-- The colouring of the arcs by the digits of a number. -/
def colour (M : ℕ) (x : D.smoothing.E) : Bool := M.testBit (T.arc.code x)

/-- The resolution given by the digits of a number. -/
def resolution (A : ℕ) : D.complex.X.ι := D.bits.symm fun c => A.testBit (T.crossing.code c)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem exists_colour (σ : D.smoothing.E → Bool) : ∃ M < 2 ^ d.next.length, T.colour M = σ := by
  obtain ⟨M, h, hM⟩ := T.arc.exists_testBit σ
  exact ⟨M, h, funext hM⟩

theorem exists_resolution (i : D.complex.X.ι) : ∃ A < 2 ^ d.fst.length, T.resolution A = i := by
  obtain ⟨A, h, hA⟩ := T.crossing.exists_testBit (D.bits i)
  exact ⟨A, h, (Equiv.symm_apply_eq _).mpr (funext hA)⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem colour_mod (M : ℕ) : T.colour (M % 2 ^ d.next.length) = T.colour M :=
  funext fun x => by simp [colour, Nat.testBit_mod_two_pow, T.arc.lt x]

theorem resolution_mod (A : ℕ) : T.resolution (A % 2 ^ d.fst.length) = T.resolution A :=
  congrArg D.bits.symm (funext fun c => by simp [Nat.testBit_mod_two_pow, T.crossing.lt c])

theorem code_turn (A : ℕ) (y : D.smoothing.E) :
    T.arc.code (D.turn (T.resolution A) y) = d.turn A (T.arc.code y) := by
  classical
  choose f hf using fun i : Fin d.fst.length => T.crossing.surjective i i.isLt
  have hinj : Function.Injective f := fun i j h => Fin.ext (by rw [← hf, ← hf, h])
  let g (c : D.Crossing) : Perm D.smoothing.E := swap (D.pair c).1 (D.pair c).2
  have hp : D.turn (T.resolution A) = ((((List.finRange d.fst.length).map f).filter
      (D.bits (T.resolution A))).map g).prod := by
    rw [turn, sites_eq, List.map_map]
    refine List.Perm.prod_eq' (List.Perm.map _ (List.Perm.filter _
      ((List.perm_ext_iff_of_nodup D.nodup_crossingList
        ((List.nodup_finRange _).map hinj)).mpr fun c => ?_)))
      (List.pairwise_map.mpr (List.pairwise_of_forall fun c c' => D.swap_commute c c'))
    refine iff_of_true (D.mem_crossingList c) (List.mem_map.mpr
      ⟨⟨_, T.crossing.lt c⟩, List.mem_finRange _, T.crossing.injective (hf _)⟩)
  have hl (l : List (Fin d.fst.length)) :
      T.arc.code ((((l.map f).filter (D.bits (T.resolution A))).map g).prod y) =
        (l.map Fin.val).foldr (fun c z => if A.testBit c then
          if z = d.fst.getD c 0 then d.snd.getD c 0 else
            if z = d.snd.getD c 0 then d.fst.getD c 0 else z else z) (T.arc.code y) := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hb : D.bits (T.resolution A) (f c) = A.testBit c := by
        rw [resolution, Equiv.apply_symm_apply, hf]
      rw [List.map_cons, List.map_cons, List.foldr_cons, ← ih, List.filter_cons, hb]
      cases A.testBit c
      · rfl
      · simp only [ite_true, List.map_cons, List.prod_cons, Perm.mul_apply]
        have h₁ := T.fst_eq (f c)
        have h₂ := T.snd_eq (f c)
        rw [hf] at h₁ h₂
        rw [← h₁, ← h₂]
        simp only [g, swap_apply_def, T.arc.injective.eq_iff]
        split_ifs <;> rfl
  rw [hp, hl, List.map_coe_finRange_eq_range]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem mem_out (x : D.smoothing.E) :
    T.arc.code x ∈ d.out ↔ x ∈ Set.range D.smoothing.web.out := by
  constructor
  · intro h
    obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
    obtain ⟨c, hc⟩ := T.port.surjective i hi
    refine ⟨c, T.arc.injective ?_⟩
    rw [T.out_eq, hc, List.getD_eq_getElem _ _ hi, hx]
  · rintro ⟨c, rfl⟩
    rw [T.out_eq, List.getD_eq_getElem _ _ (T.port.lt c)]
    exact List.getElem_mem _

theorem isState_iff (A M : ℕ) : D.IsState (T.resolution A) (T.colour M) ↔ d.State A M := by
  rw [Diagram.isState_iff]
  have h (x : D.smoothing.E) : T.colour M (D.turn (T.resolution A) (D.smoothing.web.next x)) =
      M.testBit (d.turn A (d.next.getD (T.arc.code x) 0)) := by
    rw [colour, T.code_turn, T.next_eq]
  constructor
  · intro g n hn hx
    obtain ⟨x, rfl⟩ := T.arc.surjective n hn
    exact (h x).symm.trans (g x fun hx' => hx ((T.mem_out x).mpr hx'))
  · intro g x hx
    exact (h x).trans (g _ (T.arc.lt x) fun hx' => hx ((T.mem_out x).mp hx'))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem canonical_iff (M : ℕ) : D.Canonical (T.colour M) ↔ d.Canonical M := by
  constructor
  · intro g n hn
    obtain ⟨c, rfl⟩ := T.crossing.surjective n hn
    rw [← T.fst_eq, ← T.snd_eq]
    exact g c
  · intro g c
    have := g _ (T.crossing.lt c)
    rwa [← T.fst_eq, ← T.snd_eq] at this

theorem bdOut_eq (A M : ℕ) (c : C) : (D.complex.X.X (T.resolution A)).web.bdOut
    (T.colour M ∘ D.arcs _) c = d.outColour M (T.port.code c) := by
  change T.colour M (D.arcs _ _) = _
  rw [arcs_out, colour, T.out_eq]
  rfl

theorem bdIn_eq (A M : ℕ) (c : C) : (D.complex.X.X (T.resolution A)).web.bdIn
    (T.colour M ∘ D.arcs _) c = d.inColour A M (T.port.code c) := by
  change T.colour M (D.arcs _ _) = _
  rw [arcs_next, arcs_out, colour, T.code_turn, T.next_eq, T.out_eq]
  rfl

/-- A map carries a state to the only canonical state with the same ends. -/
theorem carries (hport : ∀ c, T.port.code c = U.port.code c) {A M B N : ℕ}
    (h : d.Determines e A M B N) (φ : D.complex ⟶ E.complex) :
    Carries φ (T.resolution A) (T.colour M) (U.resolution B) (U.colour N)
      (entry φ.f (T.resolution A) (T.colour M) (U.resolution B) (U.colour N)) := by
  intro j τ hτ
  by_cases hj : j = U.resolution B ∧ τ = U.colour N
  · rw [Web.chi_pos hj, one_mul, hj.1, hj.2]
  rw [Web.chi_neg hj, zero_mul]
  by_contra hn
  obtain ⟨N', hN, rfl⟩ := U.exists_colour τ
  obtain ⟨B', hB, rfl⟩ := U.exists_resolution j
  obtain ⟨-, hs, ho, hi⟩ := (φ.f _ _).property.supported _ _ hn
  have key := h N' hN ((U.canonical_iff N').mp hτ) (fun n hn => by
      obtain ⟨c, rfl⟩ := T.port.surjective n hn
      have := congrFun ho c
      rwa [T.bdOut_eq, U.bdOut_eq, ← hport] at this)
    B' hB ((U.isState_iff B' N').mp hs) fun n hn => by
      obtain ⟨c, rfl⟩ := T.port.surjective n hn
      have := congrFun hi c
      rwa [T.bdIn_eq, U.bdIn_eq, ← hport] at this
  exact hj ⟨by rw [key.2, U.resolution_mod], by rw [key.1, U.colour_mod]⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
theorem colour_tensor {E : Diagram P k C'} (U : E.Table e) (M : ℕ) : (T.tensor U).colour M =
    Sum.elim (T.colour M) (U.colour (M >>> d.next.length)) := by
  funext x
  rcases x with x | x
  · rfl
  · exact (Nat.testBit_shiftRight M).symm

theorem resolution_tensor {E : Diagram P k C'} (U : E.Table e) (A : ℕ) :
    (T.tensor U).resolution A =
      (T.resolution A, U.resolution (A >>> d.fst.length)) := by
  refine (Equiv.symm_apply_eq _).mpr (funext fun c => ?_)
  rcases c with c | c
  · change _ = D.bits (T.resolution A) c
    rw [resolution, Equiv.apply_symm_apply]
    rfl
  · change _ = E.bits (U.resolution (A >>> d.fst.length)) c
    rw [resolution, Equiv.apply_symm_apply]
    exact (Nat.testBit_shiftRight A).symm

theorem degrees_resolution {A : ℕ} (h : d.Oriented A) (c : D.Crossing) :
    D.degrees (T.resolution A) c = 0 := by
  rw [degrees, resolution, Equiv.apply_symm_apply, T.base_eq]
  exact h _ (T.crossing.lt c)

end Table
end Diagram

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The colours of a subdivision after inserting arcs. -/
theorem FoamCat.Refinement.Table.insertAll_colours {X : FoamCat P k C} {n m : ℕ}
    {a : Numbering X.E n} {b : Numbering C m} (M : ℕ) : (l : List ℕ) → (hl : ∀ i ∈ l, i < n) →
    {r : X.Refinement} → {f : TableData.Fine} → (S : r.Table a b f) → (F : List Bool) →
    F.length = f.next.length →
    (∀ x, F.getD (S.arc.code x) false = M.testBit (a.code (r.source x))) →
    ∀ x, (F ++ l.map M.testBit).getD ((S.insertAll l hl).2.arc.code x) false =
      M.testBit (a.code ((S.insertAll l hl).1.source x))
  | [], _, _, _, _, F, _, h => fun x => by
    rw [List.map_nil, List.append_nil]
    exact h x
  | i :: l, hl, r, f, S, F, hF, h => by
    have hi := a.surjective i (hl i List.mem_cons_self)
    have key {g : TableData.Fine} (hg : f.insert (a.code hi.choose) = g) :
        (F ++ [M.testBit i]).length = g.next.length ∧
        ∀ x, (F ++ [M.testBit i]).getD (((S.insert hi.choose).ofEq hg).arc.code x) false =
          M.testBit (a.code ((r.insert (r.tail hi.choose)).source x)) := by
      subst hg
      refine ⟨by simp [TableData.Fine.insert, hF], fun x => ?_⟩
      cases x with
      | none =>
        have h₁ : (F ++ [M.testBit i]).getD (F.length + 0) false = M.testBit i :=
          Numbering.getD_right _ _ _ _
        refine (congrArg (fun n => (F ++ [M.testBit i]).getD n false) hF.symm).trans (h₁.trans ?_)
        change _ = M.testBit (a.code (r.source (r.tail hi.choose)))
        rw [r.source_tail, hi.choose_spec]
      | some x =>
        exact (Numbering.getD_left false ((S.arc.lt x).trans_eq hF.symm)).trans (h x)
    have hk := key (congrArg f.insert hi.choose_spec)
    intro x
    have := insertAll_colours M l (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      ((S.insert hi.choose).ofEq (congrArg f.insert hi.choose_spec)) (F ++ [M.testBit i])
      hk.1 hk.2 x
    rw [List.append_assoc] at this
    exact this

namespace Diagram.Table

variable {D E : Diagram P k C} {d e : TableData} (T : D.Table d) (U : E.Table e)

theorem fine_colours (M : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i < d.next.length)
    (x : (T.fine.insertAll l hl).1.obj.E) :
    (d.fineColours l M).getD ((T.fine.insertAll l hl).2.arc.code x) false =
      T.colour M ((T.fine.insertAll l hl).1.source x) := by
  refine FoamCat.Refinement.Table.insertAll_colours M l hl T.fine
    ((List.range d.next.length).map M.testBit) (by simp [TableData.fine]) (fun x => ?_) x
  have h : T.arc.code x < (List.range d.next.length).length := by simpa using T.arc.lt x
  refine (Numbering.getD_map M.testBit 0 false h).trans (congrArg M.testBit ?_)
  exact (List.getD_eq_getElem _ _ h).trans (List.getElem_range h)

theorem insertAll_length (f : TableData.Fine) (l : List ℕ) :
    (f.insertAll l).next.length = f.next.length + l.length := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    refine (ih (f.insert a)).trans ?_
    simp [TableData.Fine.insert]
    omega

/-- A reordering carries states with the same colours, with coefficient one. -/
theorem carries_reordering (hport : ∀ c, T.port.code c = U.port.code c) {l r p q : List ℕ}
    (h : d.Reorders e l r p q) {A M B N : ℕ} (hA : d.Oriented A) (hB : e.Oriented B)
    (hM : d.Agree e l r p M N) (hs : D.IsState (T.resolution A) (T.colour M)) :
    Carries (T.reordering U hport h).iso.hom (T.resolution A) (T.colour M)
      (U.resolution B) (U.colour N) 1 := by
  have hv : (T.reordering U hport h).vertex (T.resolution A) = U.resolution B := by
    refine E.bits.injective (funext fun c => ?_)
    obtain ⟨c, rfl⟩ := (T.reordering U hport h).crossing.surjective c
    have h₁ := ((T.reordering U hport h).degrees_vertex (T.resolution A) c).trans
      ((T.degrees_resolution hA c).trans
        (U.degrees_resolution hB ((T.reordering U hport h).crossing c)).symm)
    have h₂ := add_left_cancel h₁
    revert h₂
    cases E.bits ((T.reordering U hport h).vertex (T.resolution A)) _ <;>
      cases E.bits (U.resolution B) _ <;> simp
  rw [← hv]
  refine Carries.reordering _ (T.degrees_resolution hA) hs (funext fun z => ?_)
  obtain ⟨x, rfl⟩ := (T.reordering U hport h).arc.surjective z
  refine (congrArg (fun y => T.colour M ((T.reordering U hport h).left.source y))
    (Equiv.symm_apply_apply _ x)).trans ?_
  refine (T.fine_colours M l h.1 x).symm.trans (Eq.trans ?_ (U.fine_colours N r h.2.1 _))
  refine (hM _ (((T.fine.insertAll l h.1).2.arc.lt x).trans_eq (insertAll_length _ l))).trans ?_
  exact congrArg (fun n => (e.fineColours r N).getD n false)
    ((T.fine.insertAll l h.1).2.arc.code_equiv (U.fine.insertAll r h.2.1).2.arc h.2.2.1 x).symm

end Diagram.Table
end ExoticS4.Gl2.Tangle
