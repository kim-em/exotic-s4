module

public import ExoticS4.Paper.NeutralSewing.SlotCharge
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Tactic.Abel

/-!
# The charge group of a sewn interface

The two incidence coordinates of a torus slot remain distinct even when both
are assigned to the same piece. We use physical offset units and even charges
represented in coordinates on half the charge lattice. X l.2692–2710, 2763–2792.

In the slot presentation, `forgetMatches` is surjective and its kernel equals the range of
`matchInclusion`. Under `detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0`,
`matchLatticeEquivKer` identifies `Match → EvenCharge` additively with this kernel. This models
the statement in X l.2786–2790 that the kernel of `B_YM → B_Y` is the sum of the match lattices.
The identification with the paper's `B_YM` built from `C₀(Y)` remains open (PI-058).
The factor `2|det x y|` occurs in the offset image computed by `OffsetFunctional.det_image_eq`
(X l.2749–2754). The group equivalence uses no such normalization.
-/

@[expose] public section

namespace ExoticS4.NeutralSewing

/-- The sign is part of each offset functional's marking. Bank `false` adds
its offset and bank `true` subtracts its offset in the slot relation
(X l.2701–2707 and l.2770–2774). -/
structure Interface (Slot Piece : Type) where
  /-- The piece incident to each oriented bank. -/
  piece : Slot × Bool → Piece
  /-- Half the physical offset gained by absorbing the physical even charge `2v`,
  using the marked reflection or dual at this bank. -/
  offset : Slot → Bool → EvenCharge →+ ℤ

namespace Interface

variable {Slot Piece Match : Type} (I : Interface Slot Piece)

/-- The subgroup \(C_0\) of integral offsets with common parity on each piece
(X l.2697–2699). -/
def offsets : AddSubgroup (Slot × Bool → ℤ) where
  carrier := {n | ∀ l l', I.piece l = I.piece l' → (n l : ZMod 2) = (n l' : ZMod 2)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb l l' hp
    simpa only [Pi.add_apply, Int.cast_add] using congrArg₂ (· + ·) (ha l l' hp) (hb l l' hp)
  neg_mem' := by
    intro a ha l l' hp
    simpa only [Pi.neg_apply, Int.cast_neg] using congrArg Neg.neg (ha l l' hp)

/-- Signed even contribution at one bank of a slot (X l.2705–2707). -/
def relationCoordinate (v : Slot → EvenCharge) (l : Slot × Bool) : ℤ :=
  let offset := 2 * I.offset l.1 l.2 (v l.1)
  if l.2 then -offset else offset

/-- Every relation is even in every physical offset, regardless of piece parity.
The two incidence contributions of a given charge have opposite relation signs
(X l.2703–2709). -/
def incidenceRelation : (Slot → EvenCharge) →+ I.offsets where
  toFun v := ⟨I.relationCoordinate v, by
    intro l l' _
    simp [relationCoordinate, show (2 : ZMod 2) = 0 from by decide]⟩
  map_zero' := by
    ext l
    simp [relationCoordinate]
  map_add' v w := by
    ext l
    rcases l with ⟨s, side⟩
    cases side <;> simp [relationCoordinate, mul_add, add_comm]

/-- The two match coordinates adjacent to each slot, in common polygon frames
(X l.2763–2774). -/
structure MatchMarks (Slot Match : Type) where
  /-- The match reached on the preceding side in the marked polygon traversal. -/
  previous : Slot → Match
  /-- The match reached on the following side in the marked polygon traversal. -/
  next : Slot → Match

/-- For a finite interface the range of the incidence relations is \(C_1\).
This quotient is \(B_Y\) on exterior slots or \(B_\Sigma\) on page cuffs
(X l.2705–2710). -/
abbrev IncidenceCharge := I.offsets ⧸ I.incidenceRelation.range

/-- The neutral incidence class has even offset at every bank,
including the two banks of a self-gluing (X l.2726–2733). -/
theorem even_of_incidence_neutral {n : I.offsets}
    (neutral : (QuotientAddGroup.mk' I.incidenceRelation.range) n = 0)
    (l : Slot × Bool) : Even (n.val l) := by
  obtain ⟨v, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).mp neutral
  rcases l with ⟨s, side⟩
  cases side <;> simp [incidenceRelation, relationCoordinate]

variable [Fintype Slot] (M : MatchMarks Slot Match)

/-- Add the match contributions of the slot relations before taking the
quotient (X l.2770–2774). -/
noncomputable def matchRelation : (Slot → EvenCharge) →+ (Match → EvenCharge) := by
  classical
  exact
    { toFun := fun v m => ∑ s,
        ((if M.previous s = m then v s else 0) - (if M.next s = m then v s else 0))
      map_zero' := by
        funext m
        simp
      map_add' := by
        intro v w
        funext m
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> abel }

/-- The incidence and match coordinates change together in a slot relation
(X l.2770–2774). -/
noncomputable def jointRelation : (Slot → EvenCharge) →+ (I.offsets × (Match → EvenCharge)) :=
  I.incidenceRelation.prod (matchRelation M)

/-- The paper's \(B_{YM}\) (X l.2763–2789). -/
noncomputable abbrev MatchCharge := (I.offsets × (Match → EvenCharge)) ⧸ (I.jointRelation M).range

/-- The recorded change when a single slot entry is absorbed on a chosen bank.
The even incidence increment and the match increment use the same marked frame
(X l.2887–2892). -/
noncomputable def absorb (s : Slot) (side : Bool) (v : EvenCharge) :
    I.offsets × (Match → EvenCharge) := by
  classical
  exact (⟨fun l => if l = (s, side) then 2 * I.offset s side v else 0, by
    intro l l' _
    dsimp only
    split_ifs <;> simp [show (2 : ZMod 2) = 0 from by decide]⟩,
    fun m => if (if side then M.next s else M.previous s) = m then v else 0)

open Classical in
/-- The difference of the two absorptions is the defining joint relation at
this slot, including when the two matches have the same index (X l.2770–2774). -/
theorem absorb_sub (s : Slot) (v : EvenCharge) :
    I.absorb M s false v - I.absorb M s true v = I.jointRelation M (Pi.single s v) := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext l
    rcases l with ⟨t, b⟩
    cases b <;> by_cases h : t = s <;>
      simp [absorb, jointRelation, incidenceRelation, relationCoordinate, h]
  · funext m
    change (if M.previous s = m then v else 0) - (if M.next s = m then v else 0) =
      ∑ t, ((if M.previous t = m then Pi.single s v t else 0) -
        (if M.next t = m then Pi.single s v t else 0))
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ h
      simp [h]
    · simp

/-- An end face can absorb a slot letter at either bank in the total exterior
quotient. The other incidence and match labels are retained (X l.2895–2905). -/
theorem absorb_same_charge (n : I.offsets × (Match → EvenCharge)) (s : Slot) (v : EvenCharge) :
    (QuotientAddGroup.mk' (I.jointRelation M).range) (n + I.absorb M s false v) =
      (QuotientAddGroup.mk' (I.jointRelation M).range) (n + I.absorb M s true v) := by
  classical
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨Pi.single s v, by rw [add_sub_add_left_eq_sub, I.absorb_sub M]⟩

/-- Forget the match entries after taking the quotient (X l.2786–2787). -/
noncomputable def forgetMatches : I.MatchCharge M →+ I.IncidenceCharge :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' I.incidenceRelation.range).comp
    (AddMonoidHom.fst _ _)) (by
      rintro _ ⟨v, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨v, rfl⟩)

/-- Include the pure match entries in the charge quotient (X l.2786–2789). -/
noncomputable def matchInclusion : (Match → EvenCharge) →+ I.MatchCharge M :=
  (QuotientAddGroup.mk' (I.jointRelation M).range).comp
    ((0 : (Match → EvenCharge) →+ I.offsets).prod (AddMonoidHom.id _))

omit [Fintype Slot] in
/-- If a slot's two marked axes are independent in its torus lattice, no
nonzero slot tuple has vanishing incidence part (X l.2786–2789). -/
theorem incidenceRelation_eq_zero
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0)
    {v : Slot → EvenCharge} (hv : I.incidenceRelation v = 0) : v = 0 := by
  funext s
  have read (side : Bool) : I.relationCoordinate v (s, side) = 0 :=
    congrArg (fun n : I.offsets => n.val (s, side)) hv
  apply detect s
  · have h : 2 * I.offset s false (v s) = 0 := read false
    omega
  · have h : -(2 * I.offset s true (v s)) = 0 := read true
    omega

/-- The complete match lattice embeds in the quotient for independent slot
axes. In particular a pure match label is neutral exactly at zero
(X l.2786–2789, 3046–3051). -/
theorem matchInclusion_injective
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0) :
    Function.Injective (I.matchInclusion M) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [eq_bot_iff]
  intro b hb
  change (QuotientAddGroup.mk' (I.jointRelation M).range) (0, b) = 0 at hb
  obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff _).mp hb
  have h := I.incidenceRelation_eq_zero detect (congrArg Prod.fst hv)
  exact (AddSubgroup.mem_bot).mpr (by simpa [h] using (congrArg Prod.snd hv).symm)

/-- After the incidence offsets are zero, the neutral total exterior charge is
precisely the vacuum match label (X l.3046–3051). -/
theorem matchInclusion_eq_zero_iff
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0)
    (b : Match → EvenCharge) : I.matchInclusion M b = 0 ↔ b = 0 :=
  ⟨fun h => I.matchInclusion_injective M detect (h.trans (map_zero _).symm),
    fun h => h.symm ▸ map_zero _⟩

/-- The quotient surjects onto the ordinary interface charge (X l.2786–2787). -/
theorem forgetMatches_surjective : Function.Surjective (I.forgetMatches M) := by
  intro x
  obtain ⟨n, rfl⟩ := QuotientAddGroup.mk'_surjective I.incidenceRelation.range x
  exact ⟨QuotientAddGroup.mk' (I.jointRelation M).range (n, 0), rfl⟩

/-- The kernel of forgetting the match variables consists exactly of their
classes. This equality also holds before checking independence of axes
(X l.2786–2789). -/
theorem range_matchInclusion :
    (I.matchInclusion M).range = (I.forgetMatches M).ker := by
  ext x
  obtain ⟨⟨n, b⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (I.jointRelation M).range x
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact map_zero (QuotientAddGroup.mk' I.incidenceRelation.range)
  · intro hx
    have hz : (QuotientAddGroup.mk' I.incidenceRelation.range) n = 0 := hx
    obtain ⟨v, rfl⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    refine ⟨b - matchRelation M v, ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨-v, by simp [jointRelation, Prod.sub_def, sub_sub_cancel_left]⟩

/-- The match lattice embeds in the kernel of `forgetMatches`, i.e. the pure match
classes exhaust ker(B_YM → B_Y) (X l.2786–2790). The two axes must be independent. -/
noncomputable def matchLatticeEquivKer
    (detect : ∀ s v, I.offset s false v = 0 → I.offset s true v = 0 → v = 0) :
    (Match → EvenCharge) ≃+ (I.forgetMatches M).ker := by
  refine AddEquiv.trans
    (AddMonoidHom.ofInjective (f := I.matchInclusion M)
      (I.matchInclusion_injective M detect)) ?_
  exact AddEquiv.addSubgroupCongr (I.range_matchInclusion M)

/-! ## Finite generation (X l.2692–2794)

For a finite interface the lattices involved here are finitely generated abelian groups:
the ambient lattice `Slot × Bool → ℤ` is a finite product of `ℤ` (a Noetherian ring), so
every `ℤ`-submodule — hence every additive subgroup — is finitely generated; quotients of
finitely generated groups are finitely generated. This is the finiteness input behind the
structure theorems applied to `B_Y`, `B_YM` and `Γ` (X l.2790–2796). -/

variable {Slot Piece Match : Type} [Finite Slot] [Finite Match]

/-- `ι → ℤ` is a Noetherian `ℤ`-module for finite `ι` (ℤ is a PID, hence Noetherian). -/
theorem isNoetherian_intPi {ι : Type*} [Finite ι] : IsNoetherian ℤ (ι → ℤ) := by
  classical
  exact isNoetherian_pi

/-- Any subgroup of a finite `ℤ`-module `ι → ℤ` is a Noetherian module and hence
finitely generated as an additive group. -/
theorem addSubgroup_intPi_fg {ι : Type*} [Finite ι] (T : AddSubgroup (ι → ℤ)) : T.FG :=
  (Submodule.fg_iff_addSubgroup_fg T.toIntSubmodule).mp
    ((isNoetherian_intPi).noetherian _)

/-- The image `C₁` of the incidence relation is a finitely generated subgroup of the incidence
lattice: it is a subgroup of `C₀`, which is a Noetherian `ℤ`-module. -/
theorem incidenceRelation_range_fg (I : Interface Slot Piece) :
    I.incidenceRelation.range.FG := by
  classical
  have hNoeth : IsNoetherian ℤ ↥I.offsets :=
    isNoetherian_submodule' I.offsets.toIntSubmodule
  exact (Submodule.fg_iff_addSubgroup_fg I.incidenceRelation.range.toIntSubmodule).mp
    (IsNoetherian.noetherian _)

/-- `EvenCharge` is finitely generated as an additive group. -/
theorem evenCharge_fg : IsAddFG EvenCharge := by
  unfold EvenCharge
  infer_instance

/-- For a finite match set, `Match → EvenCharge` is finitely generated. -/
theorem matchIndex_fg : IsAddFG (Match → EvenCharge) := by
  have : IsAddFG EvenCharge := evenCharge_fg
  infer_instance

/-- The incidence lattice `C_0` is a finitely generated additive group (X l.2692–2699). -/
theorem offsets_fg (I : Interface Slot Piece) : IsAddFG I.offsets := by
  classical
  have h : IsNoetherian ℤ (Slot × Bool → ℤ) := isNoetherian_intPi
  have hT : I.offsets.FG :=
    (Submodule.fg_iff_addSubgroup_fg I.offsets.toIntSubmodule).mp (h.noetherian _)
  exact hT


/-- The quotient of a finitely generated additive group by any subgroup is finitely generated. -/
theorem quotient_fg {A : Type*} [AddCommGroup A] [IsAddFG A] (T : AddSubgroup A) :
    IsAddFG (A ⧸ T) :=
  IsAddFG.of_surjective (QuotientAddGroup.mk' T) (QuotientAddGroup.mk'_surjective T)

/-- The incidence charge group `B_Y` (or `B_Σ` for page cuffs) of a finite interface is finitely
generated (X l.2703–2710). -/
theorem incidenceCharge_fg (I : Interface Slot Piece) :
    IsAddFG I.IncidenceCharge := by
  have := offsets_fg I
  exact quotient_fg I.incidenceRelation.range

/-- The match charge group `B_YM` of a finite interface is finitely generated (X l.2763–2789). -/
theorem matchCharge_fg (I : Interface Slot Piece) (M : MatchMarks Slot Match) [Fintype Slot] :
    IsAddFG (I.MatchCharge M) := by
  have h1 : IsAddFG I.offsets := offsets_fg I
  have h2 : IsAddFG (Match → EvenCharge) := matchIndex_fg (Match := Match)
  have h3 : IsAddFG (I.offsets × (Match → EvenCharge)) := inferInstance
  exact quotient_fg (I.jointRelation M).range

end Interface

/-- The one-color charge group of X l.2790. Take the disjoint union of
the page cuff sets for the page interface. The exterior interface retains
the two neighboring match variables at every slot. -/
noncomputable abbrev SewingCharge {Cuff Pants Slot Seam Match : Type} [Fintype Slot]
    (pages : Interface Cuff Pants) (exterior : Interface Slot Seam)
    (marks : Interface.MatchMarks Slot Match) :=
  pages.IncidenceCharge × exterior.MatchCharge marks

/-- For finite pages, a finite cuff set and a finite exterior slot set, the one-color charge
group `Γ` (X l.2790) is finitely generated: it is a finite product of the finitely generated
`B_Σ` and `B_YM` above. -/
theorem sewingCharge_fg {Cuff Pants Slot Seam Match : Type} [Finite Cuff]
    [Finite Slot] [Finite Match] [Fintype Slot]
    (pages : Interface Cuff Pants) (exterior : Interface Slot Seam)
    (marks : Interface.MatchMarks Slot Match) :
    IsAddFG (SewingCharge pages exterior marks) := by
  classical
  have h1 : IsAddFG pages.IncidenceCharge :=
    Interface.incidenceCharge_fg (Piece := Pants) pages
  have h2 : IsAddFG (exterior.MatchCharge marks) :=
    Interface.matchCharge_fg (Slot := Slot) (Piece := Seam) (Match := Match) exterior marks
  exact inferInstance

end ExoticS4.NeutralSewing
