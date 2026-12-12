module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Closing strings through the split meridian circle

On the returning U08 torus the cut meridian is a bare circle with two
shifted vacuum states. Allow matrix arrows between arbitrary homogeneous
summands. The ordinary (unnormalized) Hochschild chains have a basis
of cyclic tensors of matrix units. Splitting the coefficient through a
fixed vacuum state contracts the complex onto the ordinary matrix trace.
Quantum shifts telescope across this splitting. See F 254–266, 569–576,
1211–1212. All states here have homological degree zero.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridianMatrixTrace

variable {I : Type} [DecidableEq I]

/-- The basis element Eᵢⱼ, taking state j to state i (F 1211–1212). -/
abbrev Entry (I : Type) := I × I

/-- The distinguished cyclic coefficient followed by its bar letters
(F 254–266). -/
abbrev Word (I : Type) := Entry I × List (Entry I)

/-- Multiplication of two matrix units, with zero represented by none. -/
def mul (a b : Entry I) : Option (Entry I) :=
  if a.2 = b.1 then some (a.1, b.2) else none

/-- All internal bar-letter mergers, in order. -/
def inside : List (Entry I) → List (Option (List (Entry I)))
  | [] | [_] => []
  | a :: b :: rest =>
    (mul a b).map (· :: rest) :: (inside (b :: rest)).map (Option.map (a :: ·))

/-- Adjacent matrix products followed by the last-to-first face.
A missing face denotes the zero product (F 427–438, 569–576). -/
def faces : Word I → List (Option (Word I))
  | (_, []) => []
  | (a, b :: rest) =>
    (mul a b).map (·, rest) ::
      (inside (b :: rest)).map (Option.map (a, ·)) ++
        [(mul ((b :: rest).getLast (by simp)) a).map (·, (b :: rest).dropLast)]

/-- Split the distinguished coefficient Eᵢⱼ as Eᵢₛ Eₛⱼ. The other
letters and all their positions are retained (F 569–576, 1211–1212). -/
def split (s : I) (w : Word I) : Word I :=
  ((w.1.1,s), (s,w.1.2) :: w.2)

/-- At positive length the first face recovers the input, and the
remaining faces split the corresponding original faces. This includes
cyclic multiplication across the distinguished position (F 569–576). -/
theorem split_faces (s : I) (a b : Entry I) (rest : List (Entry I)) :
    faces (split s (a,b :: rest)) =
      some (a,b :: rest) :: (faces (a,b :: rest)).map (Option.map (split s)) := by
  obtain ⟨ai, aj⟩ := a
  simp only [split, faces, inside, mul,
    List.map_cons, List.map_append, List.map_map, List.getLast_cons_cons,
    List.dropLast_cons_cons, List.map_nil, List.cons_append]
  split_ifs <;> simp_all [Function.comp_def, Option.map_map, split]

/-- At length zero the cyclic face retains exactly the ordinary trace
in the reference corner (F 569–576, 1211–1212). -/
theorem split_empty (s : I) (a : Entry I) :
    faces (split s (a,[])) =
      [some (a,[]), if a.1 = a.2 then some ((s,s),[]) else none] := by
  obtain ⟨ai, aj⟩ := a
  by_cases e : ai = aj <;> simp [split, faces, inside, mul, e, eq_comm]

variable (k : Type) [CommRing k]

/-- Free coefficients on the matrix-unit tensors at all lengths
(F 254–266, 427–438). -/
abbrev Chains (I k : Type) [CommRing k] := Word I →₀ k

/-- Alternating sum of the nonzero matrix-unit faces. -/
def alternating : List (Option (Word I)) → Chains I k
  | [] => 0
  | x :: xs => x.elim 0 (fun w => Finsupp.single w 1) - alternating xs

/-- The alternating Hochschild boundary in the matrix-unit basis (F 427–438). -/
def boundary : Chains I k →ₗ[k] Chains I k :=
  Finsupp.linearCombination k (fun w => alternating k (faces w))

/-- The linear extension of the coefficient splitting (F 569–576). -/
def homotopy (s : I) : Chains I k →ₗ[k] Chains I k :=
  Finsupp.lmapDomain k k (split s)

omit [DecidableEq I] in
@[simp] theorem homotopy_single (s : I) (w : Word I) (c : k) :
    homotopy k s (Finsupp.single w c) = Finsupp.single (split s w) c :=
  Finsupp.mapDomain_single

@[simp] theorem boundary_single (w : Word I) :
    boundary k (Finsupp.single w 1) = alternating k (faces w) := by
  simp [boundary]

omit [DecidableEq I] in
private theorem alternating_split (s : I) (l : List (Option (Word I))) :
    alternating k (l.map (Option.map (split s))) = homotopy k s (alternating k l) := by
  induction l with
  | nil => exact (map_zero _).symm
  | cons x l ih =>
    cases x <;> simp [alternating, ih]

/-- The contraction at positive length includes every cyclic string of
matrix arrows, of any quantum degree (F 427–438, 569–576). -/
theorem contract_nonempty (s : I) (a b : Entry I) (rest : List (Entry I)) :
    let x : Chains I k := Finsupp.single (a,b :: rest) 1
    boundary k (homotopy k s x) + homotopy k s (boundary k x) = x := by
  simp [split_faces, alternating_split, alternating]

/-- At length zero the surviving map is the usual matrix trace
(F 569–576, 1211–1212). -/
theorem contract_empty (s : I) (a : Entry I) :
    let x : Chains I k := Finsupp.single (a,[]) 1
    boundary k (homotopy k s x) + homotopy k s (boundary k x) =
      x - if a.1 = a.2 then Finsupp.single ((s,s),[]) 1 else 0 := by
  dsimp only
  rw [homotopy_single, boundary_single, split_empty, boundary_single]
  by_cases e : a.1 = a.2 <;> simp [alternating, faces, e]

/-- The quantum degree of a closed matrix word with all shifts retained
(F 1211–1212). -/
def quantum (weight : I → ℤ) (w : Word I) : ℤ :=
  let degree (a : Entry I) := weight a.1 - weight a.2
  degree w.1 + (w.2.map degree).sum

omit [DecidableEq I] in
theorem split_quantum (weight : I → ℤ) (s : I) (w : Word I) :
    quantum weight (split s w) = quantum weight w := by
  simp [quantum, split]; omega

/-- A single chain homotopy contracts the whole nonzero quantum slice,
including every linear combination of words (F 254–266, 1211–1212). -/
theorem contract_quantum (weight : I → ℤ) (s : I) (x : Chains I k) {q : ℤ}
    (nonzero : q ≠ 0) (degree : ∀ w ∈ x.support, quantum weight w = q) :
    boundary k (homotopy k s x) + homotopy k s (boundary k x) = x := by
  classical
  let T := (boundary k).comp (homotopy k s) + (homotopy k s).comp (boundary k)
  have term (w : Word I) (hw : w ∈ x.support) :
      T (Finsupp.single w 1) = Finsupp.single w 1 := by
    obtain ⟨a, _ | ⟨b,t⟩⟩ := w
    · have off : a.1 ≠ a.2 := fun e => nonzero ((degree _ hw).symm.trans (by simp [quantum, e]))
      exact (contract_empty k s a).trans (by simp [off])
    · exact contract_nonempty k s a b t
  have expand : ∑ w ∈ x.support, x w • Finsupp.single w 1 = x := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      (show ∑ w ∈ x.support, Finsupp.single w (x w) = x from Finsupp.sum_single x)
  change T x = x
  calc
    T x = T (∑ w ∈ x.support, x w • Finsupp.single w 1) := congrArg T expand.symm
    _ = ∑ w ∈ x.support, x w • Finsupp.single w 1 := by
      simp only [map_sum, map_smul]; exact Finset.sum_congr rfl fun w hw => congrArg _ (term w hw)
    _ = x := expand

/-- Dot multiplication in the bare circle basis (vacuum and dotted vacuum,
of quantum shifts -1 and +1) is the off-diagonal matrix unit (F 1211–1223). -/
abbrev dot : Entry Bool := (true, false)

/-- The two occupied longitude slots represent X[X]. At the next degree
both products with the identity survive and the internal dot square vanishes.
These are the actual two normalized longitude generators (F 427–438, 1211–1223). -/
theorem longitude_faces :
    let oneSlot : Chains Bool k := Finsupp.single (dot,[dot]) 1
    let twoSlots : Chains Bool k :=
      Finsupp.single ((false,false),[dot,dot]) 1 + Finsupp.single ((true,true),[dot,dot]) 1
    boundary k oneSlot = 0 ∧ boundary k twoSlots = oneSlot + oneSlot := by
  dsimp only
  simp [faces, inside, mul, dot, alternating]

end ExoticS4.Annular.MeridianMatrixTrace
