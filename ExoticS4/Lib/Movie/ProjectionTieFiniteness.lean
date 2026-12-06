module

public import ExoticS4.Lib.Movie.BranchCollisionLimits
public import ExoticS4.Lib.Movie.DistantProjectionSites
public import ExoticS4.Lib.Movie.FlagQuadrupleCuts
public import ExoticS4.Lib.Movie.FlagDiagonalFiniteness
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Collision faces for simultaneous projection and height ties

F l.599–601. The tests remain on the actual compact continued source. A
regular projected sheet rules out an internal collapse. A shared transverse
pair rules out disjoint sites approaching a common crossing at tied heights.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {k : ℕ}

omit [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] in
/-- At an immersive projected sheet, two distinct sources approaching the same
point cannot keep a common projection at the same outer time (F l.599–601). -/
theorem FlagFamily.eventually_eq_on_immersed_sheet (A : FlagFamily M)
    {s : ℝ} {x : Fin k → M} {i j : Fin k} (eq : x i = x j) (regular : ¬A.IsBranch s (x i)) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x),
      A.projection z.1 (z.2 i) = A.projection z.1 (z.2 j) → z.2 i = z.2 j :=
  have smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, FlagSourcePlane))
      𝓘(ℝ, FlagProjectionSpace) ∞ (fun q : ℝ × M => A.projection q.1 q.2) (s, x i) :=
    contDiff_fst.contMDiff.contMDiffAt.comp (s, x i) A.smooth.contMDiffAt
  let ⟨U, hu, inj⟩ := (contMDiffAt_fst.prodMk smooth).exists_mem_nhds_injOn (by simp)
    ((smooth.mdifferentiableAt (by simp)).injective_mfderiv_fst_prod_iff.mpr (not_not.mp regular))
  have near (l : Fin k) (hl : x i = x l) : ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x),
      (z.1, z.2 l) ∈ U :=
    (continuous_fst.prodMk ((continuous_apply l).comp continuous_snd)).continuousAt.eventually
      (show U ∈ 𝓝 (s, x l) from hl ▸ hu)
  ((near i rfl).and (near j eq)).mono fun _ ⟨hi, hj⟩ h =>
    congrArg Prod.snd (inj hi hj (Prod.ext rfl h))

namespace ProjectionAnchors

/-- The equations compare full projections of two slots whenever the
slots use the same anchor in all three coordinates (F l.599–601). -/
theorem projected_eq_of_same_anchors (g : ProjectionAnchors k) {v : Fin k → FlagProjectionSpace}
    (hit : projectionRows g v = 0) {i j : Fin k} (same : ∀ c, g c i = g c j) : v i = v j :=
  let h := (g.rows_eq_zero_iff v).mp hit
  have eq (c) := (h c i).trans ((congrArg (flagCoordinate c ∘ v) (same c)).trans (h c j).symm)
  Prod.ext (eq 0) (Prod.ext (eq 1) (eq 2))

/-- Two geometric ways a repeated tuple excludes all nearby distinct-source
zeros. A collapsing sheet must be immersive, or a pair shared by two tied
sites must be transverse in its still (F l.599–601). -/
def ClearedFace (g : ProjectionAnchors k) (A : FlagFamily M) (s : ℝ) (x : Fin k → M) : Prop :=
  (∃ i j, i ≠ j ∧ x i = x j ∧ ¬A.IsBranch s (x i) ∧ ∀ c, g c i = g c j) ∨
  ∃ l r : Fin 2 → Fin k, l ≠ r ∧ x ∘ l = x ∘ r ∧ A.IsTransverseStillPair s (x ∘ l) ∧
    (∀ c, g c (l 1) = g c (l 0)) ∧ (∀ c, g c (r 1) = g c (r 0)) ∧
    g 2 (l 0) = g 2 (r 0)

/-- The cleared faces exclude actual ties in a neighbourhood of the limiting
tuple. No branches or preselected lists of events are tracked (F l.599–601). -/
theorem ClearedFace.eventually_excluded {g : ProjectionAnchors k} {A : FlagFamily M}
    {s : ℝ} {x : Fin k → M} (face : g.ClearedFace A s x) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x), Injective z.2 →
      projectionRows g (fun i => A.projection z.1 (z.2 i)) ≠ 0 :=
  face.elim
    (fun ⟨_, _, different, eq, reg, same⟩ =>
      (A.eventually_eq_on_immersed_sheet eq reg).mono fun _ hz inj hit =>
        different (inj (hz (g.projected_eq_of_same_anchors hit same))))
    (fun ⟨l, r, different, share, reg, left, right, height⟩ =>
      (A.eventually_eq_shared_still_pair s x l r share reg).mono fun z hz inj hit =>
        let h := (g.rows_eq_zero_iff _).mp hit
        have ht := (h 2 (l 0)).trans
          ((congrArg (fun i => flagCoordinate 2 (A.projection z.1 (z.2 i))) height).trans
            (h 2 (r 0)).symm)
        different (funext fun i => inj (congrFun (hz (g.projected_eq_of_same_anchors hit left)
          (g.projected_eq_of_same_anchors hit right) ht) i)))

/-- Three slots in the same projection block limit to a single height-regular
Whitney branch in the continued source (F l.587–601). -/
def WhitneyTripleFace (g : ProjectionAnchors k) (A : FlagFamily M) (s : ℝ) (x : Fin k → M) :
    Prop :=
  ∃ (i : Fin 3 ↪ Fin k) (p : M), (∀ j, x (i j) = p) ∧
    A.IsBranch s p ∧ ¬A.IsHeightCritical s p ∧ A.IsTransverseHeightBranch s p ∧
    ∀ j c, g c (i j) = g c (i 0)

/-- F l.599–601. The raw Whitney rank excludes nearby zeros of the partition
even with additional sheets at separate projected sites. -/
theorem WhitneyTripleFace.eventually_excluded {g : ProjectionAnchors k} {A : FlagFamily M}
    {s : ℝ} {x : Fin k → M} (face : g.WhitneyTripleFace A s x) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x), Injective z.2 →
      projectionRows g (fun i => A.projection z.1 (z.2 i)) ≠ 0 :=
  let ⟨i, _, coincident, hb, hh, hr, anchors⟩ := face
  (A.eventually_exclude_branch_triple i coincident hb hh hr).mono fun _ h inj hit =>
    h inj (fun j => g.projected_eq_of_same_anchors hit (anchors j))

/-- A repeated triple in a common projected block at a critical branch or
at a branch with invertible reduced flag, including MM1/2 (F l.599–601). -/
def ResolvedBranchFace (g : ProjectionAnchors k) (A : FlagFamily M) (s : ℝ) (x : Fin k → M) :
    Prop :=
  ∃ (i : Fin 3 ↪ Fin k) (p : M), (∀ j, x (i j) = p) ∧ (∀ j c, g c (i j) = g c (i 0)) ∧
    ((A.IsBranch s p ∧ A.IsHeightCritical s p ∧ A.MorseBranchRegular s p) ∨
      ∃ b : FlagBranchChart A s p, b.reduced.jacobian 0 ≠ 0)

/-- Neither of these limiting configurations can be approached by distinct
solutions of the same coordinate partition (F l.587–601). -/
theorem ResolvedBranchFace.eventually_excluded {g : ProjectionAnchors k} {A : FlagFamily M}
    {s : ℝ} {x : Fin k → M} (face : g.ResolvedBranchFace A s x) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 (s, x), Injective z.2 →
      projectionRows g (fun i => A.projection z.1 (z.2 i)) ≠ 0 :=
  let ⟨i, _, coincident, anchors, kind⟩ := face
  let near := kind.elim
    (fun ⟨hb,hc,hr⟩ => A.eventually_exclude_morseBranch_triple i coincident hb hc hr)
    (fun ⟨b,rank⟩ => b.eventually_exclude_triple rank i coincident)
  near.mono fun _ hz inj hit => hz inj fun j => g.projected_eq_of_same_anchors hit (anchors j)

/-- F l.599–601. A square set of coordinate equations has finitely many
ordered occurrences on a compact region if every repeated zero there has
an immersed, shared-pair, Whitney-triple or resolved branch exclusion and each distinct zero has active
non-anchor slots. The hypotheses only inspect central configurations. -/
theorem finite_occurrences_with_resolved_faces (g : ProjectionAnchors k) {A : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ} (regular : RegularProjectionTies A.projection A.core active d)
    (hk : 0 < k) (budget : k ≤ d + 1) (hg : ∀ j i, g j (g j i) = g j i)
    (dim : 1 + 2 * k = Fintype.card g.Row) {K : Set (ℝ × (Fin k → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (movable : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      Injective z.2 → ∀ c i, g c i ≠ i → active z.1 (z.2 i))
    (faces : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      ¬Injective z.2 → (g.ClearedFace A z.1 z.2 ∨ g.WhitneyTripleFace A z.1 z.2) ∨
        g.ResolvedBranchFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧ projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0}.Finite := by
  classical
  let eqn (z : ℝ × (Fin k → M)) := projectionRows g (fun i => A.projection z.1 (z.2 i))
  have cont : Continuous eqn := (projectionRows g).continuous.comp (continuous_pi fun i =>
    A.smooth.continuous.fst.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have isolated (z) (hz : z ∈ K) : ∀ᶠ w in 𝓝 z, Injective w.2 → eqn w = 0 → w = z :=
    if hit : eqn z = 0 then
      if inj : Injective z.2 then
        ((regular k hk budget g hg z.1 z.2 inj (core z hz) (movable z hz hit inj) hit).2
          (dim.trans (Module.finrank_fintype_fun_eq_card ℝ).symm)).1.mono fun _ h _ => h
      else
        let excluded := (faces z hz hit inj).elim
          (Or.elim · ClearedFace.eventually_excluded WhitneyTripleFace.eventually_excluded)
          ResolvedBranchFace.eventually_excluded
        excluded.mono fun _ h hw hzero => (h hw hzero).elim
    else (cont.continuousAt.eventually_ne hit).mono fun _ he _ hzero => (he hzero).elim
  exact finite_of_locally_finite_on_compact compact (fun _ h => h.1) fun z hz =>
    ⟨_, isolated z hz, (finite_singleton z).subset fun _ ⟨⟨_, inj, hit⟩, hu⟩ => hu inj hit⟩

/-- F l.599–601. A square set of coordinate equations has finitely many
ordered occurrences on a compact region if every repeated zero there has
an immersed, shared-pair or Whitney-triple exclusion and each distinct zero has active
non-anchor slots. The hypotheses only inspect central configurations. -/
theorem finite_occurrences_with_branch_faces (g : ProjectionAnchors k) {A : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ} (regular : RegularProjectionTies A.projection A.core active d)
    (hk : 0 < k) (budget : k ≤ d + 1) (hg : ∀ j i, g j (g j i) = g j i)
    (dim : 1 + 2 * k = Fintype.card g.Row) {K : Set (ℝ × (Fin k → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (movable : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      Injective z.2 → ∀ c i, g c i ≠ i → active z.1 (z.2 i))
    (faces : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      ¬Injective z.2 → g.ClearedFace A z.1 z.2 ∨ g.WhitneyTripleFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧ projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0}.Finite :=
  g.finite_occurrences_with_resolved_faces regular hk budget hg dim compact core movable
    (fun z hz hit inj => Or.inl (faces z hz hit inj))

/-- F l.599–601. A square set of coordinate equations has finitely many
ordered occurrences on a compact region if every repeated zero there has
one of the two geometric exclusions and each distinct zero has active
non-anchor slots. The hypotheses only inspect central configurations. -/
theorem finite_occurrences (g : ProjectionAnchors k) {A : FlagFamily M}
    {active : ℝ → M → Prop} {d : ℕ} (regular : RegularProjectionTies A.projection A.core active d)
    (hk : 0 < k) (budget : k ≤ d + 1) (hg : ∀ j i, g j (g j i) = g j i)
    (dim : 1 + 2 * k = Fintype.card g.Row) {K : Set (ℝ × (Fin k → M))} (compact : IsCompact K)
    (core : ∀ z ∈ K, ∀ i, z.2 i ∈ A.core)
    (movable : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      Injective z.2 → ∀ c i, g c i ≠ i → active z.1 (z.2 i))
    (faces : ∀ z ∈ K, projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0 →
      ¬Injective z.2 → g.ClearedFace A z.1 z.2) :
    {z ∈ K | Injective z.2 ∧ projectionRows g (fun i => A.projection z.1 (z.2 i)) = 0}.Finite :=
  g.finite_occurrences_with_branch_faces regular hk budget hg dim compact core movable
    (fun z hz hit inj => Or.inl (faces z hz hit inj))

end ProjectionAnchors
end ExoticS4.Movie
