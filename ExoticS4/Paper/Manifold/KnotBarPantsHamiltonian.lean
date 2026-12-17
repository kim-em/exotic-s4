import ExoticS4.Paper.Manifold.KnotBarPantsIndexing

/-! # A Hamiltonian order for the C7 triangulation

For the direct pants construction at X 1489–1496, order the holes by an
explicit Hamiltonian cycle in the triangulation, keeping vertex zero as
the outer wall. The stellar subdivisions at X 1500–1504 insert the new
vertices in reverse order between seed vertices 20 and 18. No geometric
arc or smooth pants is inferred from this finite ordering.
-/

namespace ExoticS4.KnotBar.Pants

set_option maxRecDepth 16384

/-- Position of each original vertex in the chosen cycle (X 1489–1504). -/
def Seed.hamiltonianPosition : Fin 28 → Fin 28 :=
  ![0,27,1,5,26,6,25,7,21,24,19,23,9,18,10,17,11,16,14,3,13,2,4,20,22,8,12,15]

/-- The seed positions are a permutation, with no repeated vertex
(X 1489–1504). -/
theorem Seed.hamiltonianPosition_bijective : Function.Bijective Seed.hamiltonianPosition := by
  decide +kernel

/-- Every consecutive seed position, including the last and first, is an
actual edge of the triangulation (X 1489–1504). -/
theorem Seed.hamiltonianPosition_adjacent : ∀ a b : Fin 28,
    (Seed.hamiltonianPosition b).val = ((Seed.hamiltonianPosition a).val + 1) % 28 →
      Seed.Adjacent a b := by
  decide +kernel

/-- Increasing insertion of a block of `n` positions immediately after
position 13 (X 1500–1504). -/
def insertPositions (n k : ℕ) : ℕ := if k < 14 then k else k + n

/-- Position of every refined vertex, with the new vertices in reverse
order between 20 and 18 (X 1489–1504). -/
def hamiltonianRank {n : ℕ} : Vertex n → ℕ
  | .inl v => insertPositions n (Seed.hamiltonianPosition v).val
  | .inr j => 14 + (n - 1 - j.val)

/-- Every position fits the exact number of vertices (X 1489–1504). -/
theorem hamiltonianRank_lt {n : ℕ} (v : Vertex n) : hamiltonianRank v < genus n + 1 := by
  cases v
  all_goals simp only [hamiltonianRank, insertPositions, genus]
  all_goals first | split_ifs <;> omega | omega

/-- Inserting a block preserves and reflects the order of old positions
(X 1500–1504). -/
theorem insertPositions_lt_iff (n a b : ℕ) :
    insertPositions n a < insertPositions n b ↔ a < b := by
  unfold insertPositions
  split_ifs <;> omega

/-- The refined positions do not identify distinct vertices (X 1489–1504). -/
theorem hamiltonianRank_injective (n : ℕ) : Function.Injective (hamiltonianRank (n := n)) := by
  intro v w h
  cases v <;> cases w
  case inl.inl v w =>
    apply congrArg Sum.inl
    apply Seed.hamiltonianPosition_bijective.injective
    apply Fin.ext
    have hs := insertPositions_lt_iff n (Seed.hamiltonianPosition v).val
      (Seed.hamiltonianPosition w).val
    have ht := insertPositions_lt_iff n (Seed.hamiltonianPosition w).val
      (Seed.hamiltonianPosition v).val
    change insertPositions n _ = insertPositions n _ at h
    omega
  case inl.inr v j =>
    simp only [hamiltonianRank, insertPositions] at h
    split_ifs at h <;> omega
  case inr.inl j v =>
    simp only [hamiltonianRank, insertPositions] at h
    split_ifs at h <;> omega
  case inr.inr i j =>
    apply congrArg Sum.inr
    apply Fin.ext
    simp only [hamiltonianRank] at h
    omega

/-- Finite positions in the fixed-hole ordering (X 1489–1504). -/
def hamiltonianPosition {n : ℕ} (v : Vertex n) : Fin (genus n + 1) :=
  ⟨hamiltonianRank v, hamiltonianRank_lt v⟩

/-- The ordering is a bijection onto every hole and the outer wall
(X 1489–1504). -/
theorem hamiltonianPosition_bijective (n : ℕ) :
    Function.Bijective (hamiltonianPosition (n := n)) := by
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => hamiltonianRank_injective n (congrArg Fin.val h),
      by simpa only [Fintype.card_fin] using (cell_counts n).1⟩

/-- The chosen hole order, retaining all original C7 vertex labels
(X 1489–1504). -/
noncomputable def hamiltonianEquiv (n : ℕ) : Vertex n ≃ Fin (genus n + 1) :=
  Equiv.ofBijective _ (hamiltonianPosition_bijective n)

/-- The outer wall retains the reference vertex (X 1493–1495). -/
@[simp] theorem hamiltonianEquiv_zero (n : ℕ) : hamiltonianEquiv n (.inl 0) = 0 := rfl

/-- Old positions retain exactly their original strict order after refinement
(X 1500–1504). -/
theorem hamiltonianRank_old_lt_iff {n : ℕ} (a b : Fin 28) :
    hamiltonianRank (n := n) (.inl a) < hamiltonianRank (n := n) (.inl b) ↔
      Seed.hamiltonianPosition a < Seed.hamiltonianPosition b :=
  insertPositions_lt_iff n _ _

/-- Every new vertex lies strictly between seed vertices 20 and 18 in the
chosen order (X 1500–1504). -/
theorem hamiltonianRank_new_between {n : ℕ} (j : Fin n) :
    hamiltonianRank (.inl 20 : Vertex n) < hamiltonianRank (.inr j) ∧
      hamiltonianRank (.inr j) < hamiltonianRank (n := n) (.inl 18) := by
  change 13 < 14 + (n - 1 - j.val) ∧ 14 + (n - 1 - j.val) < 14 + n
  omega

/-- The edge from a new vertex to the previous subdivision tip joins
consecutive positions in reverse insertion order (X 1500–1504). -/
theorem hamiltonianRank_tip {n : ℕ} (j : Fin n) :
    hamiltonianRank (tip j.castSucc) = hamiltonianRank (.inr j) + 1 := by
  by_cases hj : j.val = 0
  all_goals simp [tip, hj, hamiltonianRank, insertPositions, Seed.hamiltonianPosition]
  all_goals omega

end ExoticS4.KnotBar.Pants
