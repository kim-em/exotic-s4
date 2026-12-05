/-
Transported fiber loops at the node of paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.BundleLoops
public import ExoticS4.Paper.Manifold.PathGroup

/-!
# Transport of the inner commutator

Paper X l.740–745 identifies the regular fiber `x₇` with the base loop at an inner fiber
point, transported along an Artin tail. The loop `y` uses the same tail. The commutator is
therefore independent of that tail. `loopCAt_comm` supplies the square before transport.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {x z : X}

/-- Change the basepoint of a loop along a specified tail, in path order. -/
noncomputable def basedLoop (τ : Path x z) (a : Path z z) : Path x x :=
  (τ.trans a).trans τ.symm

/-- Cancellation of the return along a tail followed by its outgoing path. -/
theorem quotient_symm_trans_cancel (τ : Path x z)
    {w : X} (v : Path.Homotopic.Quotient z w) :
    (Path.Homotopic.Quotient.mk τ).symm.trans
      ((Path.Homotopic.Quotient.mk τ).trans v) = v := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Change of basepoint respects concatenation up to homotopy. -/
theorem basedLoop_trans (τ : Path x z) (a b : Path z z) :
    ((basedLoop τ a).trans (basedLoop τ b)).Homotopic (basedLoop τ (a.trans b)) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [basedLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, quotient_symm_trans_cancel]

/-- A common basing tail preserves a commuting pair of loops. -/
theorem basedLoop_comm (τ : Path x z) {a b : Path z z}
    (h : (a.trans b).Homotopic (b.trans a)) :
    ((basedLoop τ a).trans (basedLoop τ b)).Homotopic
      ((basedLoop τ b).trans (basedLoop τ a)) := by
  exact (basedLoop_trans τ a b).trans
    (((Path.Homotopic.refl τ).hcomp h).hcomp (Path.Homotopic.refl τ.symm) |>.trans
      (basedLoop_trans τ b a).symm)

/-- The regular fiber at the node, based by a tail into the rotating disc (X l.740–743). -/
noncomputable def nodeLoop {f : ℂ} (τ : Path fiberBase f)
    (hτ : ∀ s, τ s ∉ punctures) (hf : f ∉ punctures) (h : fullTwist 1 f = f) :
    Path bundleBase bundleBase :=
  basedLoop (fibA τ hτ wUL_mem) (loopCAt hf h)

/-- The node fiber commutes with every inner loop, after transport along the same tail.
This proves the inner commutator of (2.5) for any such marking (X l.740–744). -/
theorem nodeLoop_comm {f : ℂ} (τ : Path fiberBase f) (hτ : ∀ s, τ s ∉ punctures)
    (hf : f ∉ punctures) (h : fullTwist 1 f = f) (γ : Path f f)
    (hγ : ∀ s, γ s ∉ punctures)
    (hinner : ∀ s, Complex.normSq (γ s - 2) ≤ (3 / 2 : ℝ) ^ 2) :
    ((nodeLoop τ hτ hf h).trans
      (basedLoop (fibA τ hτ wUL_mem) (fibA γ hγ wUL_mem))).Homotopic
    ((basedLoop (fibA τ hτ wUL_mem) (fibA γ hγ wUL_mem)).trans
      (nodeLoop τ hτ hf h)) := by
  exact basedLoop_comm (fibA τ hτ wUL_mem)
    (loopCAt_comm γ hγ (fun s ↦ fullTwist_of_inner 1 (.inl rfl) (hinner s))).symm

/-- Before identifying the enclosing loop with `q y`, the node identity says that the
regular fiber is `x₅` followed by the twisted tail and its return (X l.740–743). -/
theorem nodeLoop_homotopic {f : ℂ} (τ : Path fiberBase f) (hτ : ∀ s, τ s ∉ punctures)
    (hf : f ∉ punctures) (h : fullTwist 1 f = f) :
    (nodeLoop τ hτ hf h).Homotopic
      (loopC.trans ((fibA (mapPath (continuous_fullTwist 1) (fullTwist_fiberBase 1) h τ)
        (fun s ↦ fullTwist_notMem (.inl rfl) (hτ s)) wUL_mem).trans
        (fibA τ hτ wUL_mem).symm)) := by
  exact ((loopCAt_conj τ hτ fiberBase_notMem hf (fullTwist_fiberBase 1) h).hcomp
    (Path.Homotopic.refl (fibA τ hτ wUL_mem).symm)).trans
      (Path.Homotopic.trans_assoc _ _ _)

/-- Concatenation preserves containment in any set. -/
theorem path_trans_mem {S : Set X} {a b c : X} (u : Path a b) (v : Path b c)
    (hu : ∀ t, u t ∈ S) (hv : ∀ t, v t ∈ S) (t : I) : u.trans v t ∈ S :=
  (Set.union_subset (Set.range_subset_iff.2 hu) (Set.range_subset_iff.2 hv))
    (by simpa only [Path.trans_range] using (Set.mem_range_self (f := u.trans v) t))

/-- A based loop stays in any set containing its tail and its inner loop. -/
theorem basedLoop_mem {S : Set X} (τ : Path x z) (a : Path z z)
    (hτ : ∀ t, τ t ∈ S) (ha : ∀ t, a t ∈ S) (t : I) : basedLoop τ a t ∈ S :=
  path_trans_mem _ _ (path_trans_mem τ a hτ ha) (fun s ↦ hτ (unitInterval.symm s)) t

end ExoticS4.KnotBar
