import ExoticS4.Paper.Manifold.KnotBarPantsHamiltonian

/-! # Two noninterleaving edge families for the C7 hole order

For X 1489–1496, a Hamiltonian order separates the triangulation edges
into two families whose endpoints do not alternate. This is the finite
incidence needed for upper and lower planar arcs; it does not yet give
arcs in the punctured region or their smooth lifts to the caps.
-/

namespace ExoticS4.KnotBar.Pants

set_option maxRecDepth 16384

/-- Two unordered pairs have strictly alternating endpoints in a linear
order (X 1489–1496). Shared endpoints do not alternate. -/
def Interleaves {α : Type*} [LinearOrder α] (a b c d : α) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

deriving instance Decidable for Interleaves

/-- One of the two half-plane families for every original edge
(X 1489–1496). Edges along the Hamiltonian cycle may use either family. -/
def Seed.edgePage (e : Fin 78) : Bool :=
  e.val ∈ ([3,9,10,11,16,17,19,21,22,29,35,36,40,42,43,48,49,50,55,57,58,63,65,66,68] : List ℕ)

/-- The full seed edge set has no alternating endpoints within either
chosen family (X 1489–1496). -/
theorem Seed.edgePage_noninterleaving : ∀ e f : Fin 78, Seed.edgePage e = Seed.edgePage f →
    ¬ Interleaves (Seed.hamiltonianPosition (Seed.edge e).1).val
      (Seed.hamiltonianPosition (Seed.edge e).2).val
      (Seed.hamiltonianPosition (Seed.edge f).1).val
      (Seed.hamiltonianPosition (Seed.edge f).2).val := by
  decide +kernel

/-- Edges on the upper side do not leave the refinement triangle through
an intervening Hamiltonian position (X 1500–1504). -/
theorem Seed.edgePage_patch : ∀ e : Fin 78, Seed.edgePage e = true →
    (11 < (Seed.hamiltonianPosition (Seed.edge e).1).val ∧
        (Seed.hamiltonianPosition (Seed.edge e).1).val < 14 →
      11 ≤ (Seed.hamiltonianPosition (Seed.edge e).2).val ∧
        (Seed.hamiltonianPosition (Seed.edge e).2).val < 14) ∧
    (11 < (Seed.hamiltonianPosition (Seed.edge e).2).val ∧
        (Seed.hamiltonianPosition (Seed.edge e).2).val < 14 →
      11 ≤ (Seed.hamiltonianPosition (Seed.edge e).1).val ∧
        (Seed.hamiltonianPosition (Seed.edge e).1).val < 14) := by
  decide +kernel

/-- A strictly increasing map preserves and reflects alternating endpoints
(X 1489–1504). -/
theorem interleaves_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) (a b c d : α) :
    Interleaves (f a) (f b) (f c) (f d) ↔ Interleaves a b c d := by
  simp only [Interleaves, ← hf.monotone.map_min, ← hf.monotone.map_max, hf.lt_iff_lt]

/-- Every refined edge receives its original family or the explicit
family of its subdivision edge (X 1500–1504). -/
def edgePage {n : ℕ} : Edge n → Bool
  | .inl e => Seed.edgePage e
  | .inr (_, t) => t == 1

/-- Refining the triangle preserves the noninterleaving property of all
pairs of old edges (X 1500–1504). -/
theorem old_edges_noninterleaving {n : ℕ} (e f : Fin 78)
    (h : Seed.edgePage e = Seed.edgePage f) :
    ¬ Interleaves (hamiltonianRank (n := n) (edge (.inl e)).1)
      (hamiltonianRank (n := n) (edge (.inl e)).2)
      (hamiltonianRank (n := n) (edge (.inl f)).1)
      (hamiltonianRank (n := n) (edge (.inl f)).2) := by
  exact ((interleaves_strictMono (insertPositions n)
    (fun _ _ hab => (insertPositions_lt_iff n _ _).mpr hab) _ _ _ _).not).mpr
      (Seed.edgePage_noninterleaving e f h)

/-- Old and new edges in the same half-plane family never alternate
(X 1500–1504). -/
theorem old_new_edges_noninterleaving {n : ℕ} (e : Fin 78) (j : Fin n) (t : Fin 3)
    (h : edgePage (.inl e : Edge n) = edgePage (.inr (j, t))) :
    ¬ Interleaves (hamiltonianRank (n := n) (edge (.inl e)).1)
      (hamiltonianRank (n := n) (edge (.inl e)).2)
      (hamiltonianRank (edge (.inr (j, t))).1)
      (hamiltonianRank (edge (.inr (j, t))).2) := by
  fin_cases t
  case «0» =>
    change ¬ Interleaves
      (insertPositions n (Seed.hamiltonianPosition (Seed.edge e).1).val)
      (insertPositions n (Seed.hamiltonianPosition (Seed.edge e).2).val)
      13 (14 + (n - 1 - j.val))
    unfold insertPositions Interleaves
    split_ifs <;> omega
  case «1» =>
    have hp := Seed.edgePage_patch e (show Seed.edgePage e = true from h)
    change ¬ Interleaves
      (insertPositions n (Seed.hamiltonianPosition (Seed.edge e).1).val)
      (insertPositions n (Seed.hamiltonianPosition (Seed.edge e).2).val)
      11 (14 + (n - 1 - j.val))
    unfold insertPositions Interleaves
    split_ifs <;> omega
  case «2» =>
    change ¬ Interleaves (hamiltonianRank (n := n) (.inl (Seed.edge e).1))
      (hamiltonianRank (n := n) (.inl (Seed.edge e).2))
      (hamiltonianRank (tip j.castSucc)) (hamiltonianRank (.inr j))
    rw [hamiltonianRank_tip]
    unfold Interleaves
    omega

/-- The subdivision fans and successive-tip edges do not alternate
within either family (X 1500–1504). -/
theorem new_edges_noninterleaving {n : ℕ} (j k : Fin n) (t u : Fin 3)
    (h : edgePage (.inr (j, t)) = edgePage (.inr (k, u))) :
    ¬ Interleaves (hamiltonianRank (edge (.inr (j, t))).1)
      (hamiltonianRank (edge (.inr (j, t))).2)
      (hamiltonianRank (edge (.inr (k, u))).1)
      (hamiltonianRank (edge (.inr (k, u))).2) := by
  fin_cases t <;> fin_cases u
  all_goals simp_all only [edgePage, Fin.zero_eta, Fin.isValue, Fin.reduceBEq, edge,
    Matrix.cons_val_zero, Fin.mk_one, BEq.rfl, Bool.false_eq_true, Fin.reduceFinMk,
    Matrix.cons_val, hamiltonianRank_tip, Bool.true_eq_false, Matrix.cons_val_one]
  all_goals unfold Interleaves
  all_goals omega

/-- Symmetry of alternating endpoints under exchanging the two edges
(X 1489–1496). -/
theorem interleaves_comm {α : Type*} [LinearOrder α] (a b c d : α) :
    Interleaves a b c d ↔ Interleaves c d a b := or_comm

/-- Every pair of edges in either chosen family has nonalternating
endpoints, at every genus used for stabilization (X 1489–1504). -/
theorem edgePage_noninterleaving {n : ℕ} (e f : Edge n) (h : edgePage e = edgePage f) :
    ¬ Interleaves (hamiltonianRank (edge e).1) (hamiltonianRank (edge e).2)
      (hamiltonianRank (edge f).1) (hamiltonianRank (edge f).2) := by
  cases e <;> cases f
  case inl.inl e f => exact old_edges_noninterleaving e f h
  case inl.inr e f => exact old_new_edges_noninterleaving e f.1 f.2 h
  case inr.inl e f =>
    exact fun hc => old_new_edges_noninterleaving f e.1 e.2 h.symm
      ((interleaves_comm _ _ _ _).mp hc)
  case inr.inr e f => exact new_edges_noninterleaving e.1 f.1 e.2 f.2 h

end ExoticS4.KnotBar.Pants
