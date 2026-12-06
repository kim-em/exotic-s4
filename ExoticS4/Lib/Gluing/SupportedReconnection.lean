module

public import ExoticS4.Lib.Gluing.RedReconnection
public import ExoticS4.Lib.Gluing.SweepGeometry

/-!
# A red strip at a transverse cut and the exterior of a band replacement

F l.2912–2923 and 2954–2976. Protect all primary colours at the chosen level,
then compare presentations which agree off the interior of the chosen band.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry

open Set Topology
open scoped Manifold ContDiff Topology

variable {M : Type} [TopologicalSpace M] {T : ThomModel} {G : SweepGeometry M T}

namespace LiftedPresentation

/-- Choose the red strip in the actual coordinates of a transverse middle level.
All primary feet and the specified finite set of other red feet are protected,
except for the two ends being joined (F l.2912–2918). -/
theorem exists_red_strip (p : G.LiftedPresentation) {t : Fin G.numCuts} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (h : p.Transverse t s)
    {a b : Circle × Circle} (hab : a ≠ b) {red : Set (Circle × Circle)} (hr : red.Finite) :
    ∃ (f : RedReconnection.Plane → Circle × Circle) (U V : Set ℝ),
      IsOpenEmbedding f ∧ IsLocalDiffeomorph 𝓘(ℝ, RedReconnection.Plane)
        ((𝓡 1).prod (𝓡 1)) ∞ f ∧ f (0, 0) = a ∧ f (1, 0) = b ∧
      IsOpen U ∧ Icc 0 1 ⊆ U ∧ IsOpen V ∧ 0 ∈ V ∧
      MapsTo f (U ×ˢ V) ((red ∪ ⋃ i, p.feet t s i) \ {a, b})ᶜ := by
  have hf (i) : (p.feet t s i).Finite := by
    let := (h i).1
    let := Finite.of_equiv _ (p.feetEquivConfiguration t hs i).symm
    exact Set.toFinite _
  exact RedReconnection.exists_strip hab ((hr.union (finite_iUnion hf)).sdiff)
    (by simp) (by simp)

end LiftedPresentation

/-- The open-height interior in which the red changes are made. -/
def bandInterior (G : SweepGeometry M T) (t : Fin G.numCuts) : Set M :=
  G.collar t '' (univ ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))

private theorem slice_disjoint_bandInterior {t : Fin G.numCuts} {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hout : s ∉ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    Disjoint (G.slice t s) (G.bandInterior t) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨x, u⟩, ⟨_, rfl : u = s⟩, rfl⟩ ⟨⟨y, v⟩, ⟨_, hv⟩, he⟩
  have h := (G.collar t).injOn (x₁ := (y, v)) (x₂ := (x, u))
    (by rw [G.collar_source]; exact ⟨mem_univ _, by constructor <;> linarith [hv.1, hv.2]⟩)
    (by rw [G.collar_source]; exact ⟨mem_univ _, hs⟩) he
  have heq : v = u := congrArg Prod.snd h
  exact hout (heq ▸ hv)

private theorem other_slice_disjoint {t t' : Fin G.numCuts} (hne : t' ≠ t) :
    Disjoint (G.slice t' 0) (G.bandInterior t) := by
  apply (G.collar_disjoint hne).mono
  · rintro _ ⟨⟨x, s⟩, ⟨_, rfl : s = 0⟩, rfl⟩
    apply (G.collar t').map_source
    rw [G.collar_source]
    exact ⟨mem_univ _, by norm_num⟩
  · rintro _ ⟨⟨x, s⟩, ⟨_, hs⟩, rfl⟩
    apply (G.collar t).map_source
    rw [G.collar_source]
    exact ⟨mem_univ _, by constructor <;> linarith [hs.1, hs.2]⟩

namespace LiftedPresentation

/-- The unchanged exterior includes the full lift path and the actual normal map,
as required by the two prescribed outer faces in F l.2954–2961. -/
structure AgreeOutside (q p : G.LiftedPresentation) (A : Set M) : Prop where
  wire : ∀ i x, x ∉ A → (x ∈ q.wire i ↔ x ∈ p.wire i)
  frame : EqOn q.surface.f p.surface.f Aᶜ
  collapse : EqOn q.lift.collapse p.lift.collapse Aᶜ
  path : ∀ x, x ∉ A → ∀ u, q.lift.path (u, x) = p.lift.path (u, x)
  colorCollapse : ∀ i, EqOn (q.colorLift i).collapse (p.colorLift i).collapse Aᶜ
  colorPath : ∀ i x, x ∉ A → ∀ u, (q.colorLift i).path (u, x) = (p.colorLift i).path (u, x)

private theorem AgreeOutside.configuration_eq {q p : G.LiftedPresentation} {A S : Set M}
    (h : q.AgreeOutside p A) (hs : Disjoint S A) :
    q.configuration S = p.configuration S := by
  funext i
  ext x
  by_cases hx : x ∈ S
  · simp only [configuration, mem_inter_iff, hx, and_true]
    exact h.wire i x (disjoint_left.mp hs hx)
  · simp [configuration, hx]

/-- An exterior agreement supplies the whole-link and colour lift clauses of the face
comparison at every untouched slice (F l.2954–2961). -/
theorem AgreeOutside.sameFace {q p : G.LiftedPresentation} {A : Set M} {t : Fin G.numCuts}
    {s : ℝ} (h : q.AgreeOutside p A) (hs : Disjoint (G.slice t s) A) :
    q.SameFace p t s := by
  have outside (x : Circle × Circle) : G.collar t (x, s) ∉ A :=
    disjoint_left.mp hs (show G.collar t (x, s) ∈ G.slice t s from
      ⟨(x, s), ⟨mem_univ _, rfl⟩, rfl⟩)
  refine ⟨h.configuration_eq hs, fun x => h.collapse (disjoint_left.mp hs x.property),
    fun x => h.path x (disjoint_left.mp hs x.property),
    fun i x => h.colorCollapse i (disjoint_left.mp hs x.property),
    fun i x => h.colorPath i x (disjoint_left.mp hs x.property), fun _ _ _ => ?_⟩
  exact Filter.Eventually.of_forall fun y => congrArg G.normalCoordinates (h.frame (outside y))

end LiftedPresentation

/-- A supported replacement with a transverse smaller middle level is a generator
of the geometric lower-width class on the #543 interface. The common middle lift
is the restriction of the replacement's prescribed path. Exterior agreement
supplies both outer faces and every disjoint-cut bound (F l.2954–2976). -/
theorem AdaptedPresentation.lowerFactorization_of_supported
    (p q : G.AdaptedPresentation) (t : Fin G.numCuts) (i : Fin G.numColors) {s : ℝ}
    (he : q.toLiftedPresentation.AgreeOutside p.toLiftedPresentation (G.bandInterior t))
    (hm : q.toLiftedPresentation.FactorizationAt t s)
    (hi : q.toLiftedPresentation.widthAt t s i < p.width t i)
    (hj : ∀ j, j ≠ i → q.toLiftedPresentation.widthAt t s j ≤ p.width t j) :
    p.LowerFactorization q t i := by
  refine ⟨he.sameFace (slice_disjoint_bandInterior (by norm_num) (by simp)),
    he.sameFace (slice_disjoint_bandInterior (by norm_num) (by simp)), s, hm, hi, hj, ?_⟩
  intro t' j hne
  have h := congrFun (he.configuration_eq (other_slice_disjoint hne)) j
  exact le_of_eq (congrArg (fun S : Set M => Nat.card S) h)

end ExoticS4.SweepGeometry
