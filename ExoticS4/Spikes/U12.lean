module

public import ExoticS4.Paper.PageEstimate.Interfaces

/-! # The surviving hoop row and its support interface -/

@[expose] public section

namespace ExoticS4.Spikes.U12

open PageCalculation

/-- The former interface, retained for the count-erasure regression in X l.7153–7155. -/
structure LegacyPageTestModel {k : Type} [Field k] {R : DGCat k} {Label : Type}
    (test : Label → R.LeftModule) where
  /-- Free intersection counts, independent of the fixed tests. -/
  nodeInt : Label → ℕ × ℕ
  /-- The old interface's freely assigned lift types. -/
  Lift : Label → Type
  /-- The old interface's freely assigned tested complexes. -/
  value : R.RightModule → ℕ → (l : Label) → Lift l → GComplex k
  detect : ∀ T, T.CohGE 0 → ∀ l h q,
    (DGCat.barTensor T (test l)).Hdeg h q ≠ ⊥ →
    ∃ n a, (value T n l a).Hdeg h q ≠ ⊥
  /-- The graded support conditions using the free counts. -/
  geometry : ∀ T, T.CohGE 0 → ∀ n,
    IntersectionSupport nodeInt (fun l h q => ∃ a, (value T n l a).Hdeg h q ≠ ⊥)

/-- Every replacement count was admitted with exactly the same tested complexes,
lifts and detection map. This includes constant zero on any genuine nonempty pass
as in X l.7190–7197. -/
def replaceNodeIntersections {k : Type} [Field k] {R : DGCat k} {Label : Type}
    {test : Label → R.LeftModule} (P : LegacyPageTestModel test) (counts : Label → ℕ × ℕ) :
    LegacyPageTestModel test where
  nodeInt := counts
  Lift := P.Lift
  value := P.value
  detect := P.detect
  geometry T hT n :=
    { P.geometry T hT n with
      small := fun l _ _ h q hs hneg =>
        (not_lt_of_ge ((P.geometry T hT n).nonnegative l h q hs) hneg).elim
      large := fun l _ _ =>
        ⟨l, fun h q hs hneg _ =>
          (not_lt_of_ge ((P.geometry T hT n).nonnegative l h q hs) hneg).elim⟩ }

/-- In the repaired interface, no choice of support model can erase the B-node intersection
of a fixed placed label (X l.7153–7155). -/
theorem nonempty_B_node_ne_zero {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
    {G : PageTestGeometry R pt} (l : G.Label) (h : (l.presentation.feet 0).Nonempty) :
    (G.nodeInt l).1 ≠ 0 :=
  Nat.ne_of_gt ((l.presentation.width_pos_iff 0).mpr h)

/-- Zeroing a nonempty B-node's count succeeds in the old interface, even if the
old model uses the repaired model's very same complexes at every lift (X l.7153–7155). -/
theorem legacy_accepts_false_zero {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
    {G : PageTestGeometry R pt} (P : PageTestModel G) (l : G.Label)
    (h : (l.presentation.feet 0).Nonempty) :
    ∃ old : LegacyPageTestModel G.test,
      old.nodeInt l = (0, 0) ∧ (G.nodeInt l).1 ≠ 0 ∧
      ∃ liftEq : old.Lift = fun l' => l'.Relift,
        ∀ T n l' (a : l'.Relift), old.value T n l'
          (cast (congrFun liftEq.symm l') a) = DGCat.barTensor (P.truncate T n) (G.test a.val) := by
  let original : LegacyPageTestModel G.test :=
    { nodeInt := G.nodeInt
      Lift := fun l => l.Relift
      value := fun T n _ a => DGCat.barTensor (P.truncate T n) (G.test a.val)
      detect := fun T hT l h q hn =>
        let ⟨n, ha⟩ := P.detect T hT l h q hn
        ⟨n, ⟨l, rfl, rfl⟩, ha⟩
      geometry := P.geometry }
  exact ⟨replaceNodeIntersections original (fun _ => (0, 0)), rfl,
    nonempty_B_node_ne_zero l h, rfl, fun _ _ _ _ => rfl⟩

/-- The split blue class is `a + b`. The single component uses the second arc backwards,
so its blue class is `a - b` and the red correction changes from `r` to `r + b`.
This preserves the weighted class, including with all orientations reversed, since the
classes can be negated. X l.7377–7387, l.7409–7418, F l.2371–2392. -/
theorem singleSmoothing_weightedClass {A : Type*} [AddCommGroup A] (a b r : A) :
    (a - b) + 2 • (r + b) = (a + b) + 2 • r := by abel

/-- The doubled local centered degrees cancel before the upper-cap smoothing.
The terms are the outer cone shift, the capped inverse H curl, the inverse I switch,
the lower I twist and the negative hoop twist. The first H switch and I through
shifts cancel each other. See X l.7236–7239, l.7274–7279, l.7296–7312 and
l.7321–7339, and F l.2252–2259. -/
theorem hoop_centered_shift :
    (-2, 4) + (1, -3) + (1, -1) + (1, -3) + (-1, 3) = ((0, 0) : ℤ × ℤ) := by decide

end ExoticS4.Spikes.U12
