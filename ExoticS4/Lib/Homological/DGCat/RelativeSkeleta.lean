module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarConvergence
public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.GComplexInverse

/-!
# Relative skeleta as fibers of the counit tower

After testing the normalized induction counit tower with a right module, take
the fiber of the map to each successive remainder. These are stages of the
specified relative bar. The comparison is made for the actual coefficient
maps (X l.6424–6449, 8148–8152).
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [Field k] {A B C : GComplex k}

/-- The chain fiber of a map, with the original source entry in its original
bidegree (X l.6424–6449). -/
abbrev fiber (f : Hom A B) : GComplex k := (cone f).unshift

/-- Differential on the chain fiber, in the order source then desuspended target. -/
theorem fiber_d_apply (f : Hom A B) (a : A.V) (b : B.V) :
    (fiber f).d (a, b) = (A.d a, -(f.f a + B.d b)) := by
  change -(cone f).d (a, b) = _
  rw [cone_d_apply, Prod.neg_mk, neg_neg]

/-- The fiber maps to the complex being filtered (X l.6447–6449). -/
def fiberProj (f : Hom A B) : Hom (fiber f) A where
  f := LinearMap.fst k A.V B.V
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    change ((fiber f).d (a, b)).1 = A.d a
    rw [fiber_d_apply]
  deg_le h q x hx := by
    have ha := ((mem_cone_deg f).mp hx).1
    change x.1 ∈ A.deg h q
    simpa only [sub_add_cancel] using ha

/-- A map between remainders induces a map between the fibers over the same source. -/
def fiberMap (f : Hom A B) (g : Hom A C) (v : Hom B C)
    (w : ∀ a, v.f (f.f a) = g.f a) : Hom (fiber f) (fiber g) where
  f := (LinearMap.fst k A.V B.V).prod (v.f.comp (LinearMap.snd k A.V B.V))
  comm := LinearMap.ext fun ⟨a, b⟩ => by
    change (((fiber f).d (a, b)).1, v.f ((fiber f).d (a, b)).2) = (fiber g).d (a, v.f b)
    rw [fiber_d_apply, fiber_d_apply, map_neg, map_add, w, v.comm_apply]
  deg_le _ _ _ hx :=
    (mem_cone_deg g).mpr ⟨((mem_cone_deg f).mp hx).1, v.map_mem_deg ((mem_cone_deg f).mp hx).2⟩

/-- The map between fibers is the identity on the first entry. -/
theorem fiberMap_apply (f : Hom A B) (g : Hom A C) (v : Hom B C) (w) (a : A.V) (b : B.V) :
    (fiberMap f g v w).f (a, b) = (a, v.f b) := rfl

/-- Mapping between fibers preserves the projection to the common source. -/
theorem fiberProj_fiberMap (f : Hom A B) (g : Hom A C) (v : Hom B C) (w)
    (x : (fiber f).V) : (fiberProj g).f ((fiberMap f g v w).f x) = (fiberProj f).f x :=
  Prod.casesOn x (fun _ _ => rfl)

/-- Every class killed by the map to a remainder lifts to its fiber. -/
theorem exists_fiberProj_eq (f : Hom A B) (ξ : A.H) (hz : f.mapH ξ = 0) :
    ∃ η, (fiberProj f).mapH η = ξ := by
  obtain ⟨a, ha, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hz
  obtain ⟨b, hb⟩ := hz
  have hc : (fiber f).d (a, -b) = 0 := by
    simp only [fiber_d_apply, ha, map_neg, hb, add_neg_cancel, neg_zero]
    rfl
  exact ⟨(fiber f).cls (a, -b) hc, (fiberProj f).mapH_cls (a, -b) hc⟩

/-- A closed remainder entry gives a closed element of the fiber over zero. -/
theorem fiber_closed_zero (f : Hom A B) (b : B.V) (hb : B.d b = 0) :
    (fiber f).d (0, b) = 0 := by
  rw [fiber_d_apply, map_zero, map_zero, hb, add_zero, neg_zero]
  rfl

/-- A map between fibers applies the tested remainder map to a class over zero. -/
theorem fiberMap_mapH_cls_zero (f : Hom A B) (g : Hom A C) (v : Hom B C) (w)
    (b : B.V) (hb : B.d b = 0) :
    (fiberMap f g v w).mapH ((fiber f).cls (0, b) (fiber_closed_zero f b hb)) =
      (fiber g).cls (0, v.f b) (fiber_closed_zero g _ (v.map_closed hb)) :=
  (fiberMap f g v w).mapH_cls (0, b) (fiber_closed_zero f b hb)

/-- A boundary in the remainder dies as a class in the fiber. -/
theorem fiber_cls_zero (f : Hom A B) {b : B.V} (hb : B.d b = 0)
    (hz : B.cls b hb = 0) : (fiber f).cls (0, b) (fiber_closed_zero f b hb) = 0 := by
  obtain ⟨u, hu⟩ := (B.cls_eq_zero_iff_exists b hb).mp hz
  refine ((fiber f).cls_eq_zero_iff_exists _ _).mpr ⟨(0, -u), ?_⟩
  rw [fiber_d_apply, map_zero, map_zero, map_neg, zero_add, neg_neg, hu]

/-- A class in the kernel of the fiber projection has a representative supported
only in the desuspended remainder. -/
theorem exists_fiber_cls_of_proj_zero (f : Hom A B) (ξ : (fiber f).H)
    (hz : (fiberProj f).mapH ξ = 0) :
    ∃ b : B.V, ∃ hb : B.d b = 0, ξ = (fiber f).cls (0, b) (fiber_closed_zero f b hb) := by
  obtain ⟨⟨a, b⟩, h, rfl⟩ := exists_cls ξ
  have hz' := ((fiberProj f).mapH_cls (a, b) h).symm.trans hz
  obtain ⟨u, hu⟩ := (A.cls_eq_zero_iff_exists a _).mp hz'
  have hsum := neg_eq_zero.mp (congrArg Prod.snd ((fiber_d_apply f a b).symm.trans h))
  have hb : B.d (b + f.f u) = 0 := by
    rw [map_add, ← f.comm_apply, hu, add_comm]
    exact hsum
  refine ⟨_, hb, cls_eq_of_sub_eq_d _ h (fiber_closed_zero f _ hb) (u, 0) ?_⟩
  rw [fiber_d_apply, hu, map_zero, add_zero]
  change (a, -f.f u) = ((a, b) : A.V × B.V) - (0, b + f.f u)
  refine Prod.ext (sub_zero a).symm ?_
  change -f.f u = b - (b + f.f u)
  abel

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C D : DGCat k}
variable (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)

/-- The tested remainder after `n` relative counits (X l.6424–6449). -/
abbrev DGFunctor.relativeTestedRemainder (n : ℕ) := barTensor M (F.relativeRemainder L n)

/-- The composite from the full bar to the `n`th tested remainder. -/
def DGFunctor.relativeToTestedRemainder : (n : ℕ) →
    GComplex.Hom (barTensor M L) (F.relativeTestedRemainder M L n)
  | 0 => GComplex.Hom.id (barTensor M L)
  | n + 1 => GComplex.Hom.comp (barMap M (F.relativeRemainderStep L n))
    (relativeToTestedRemainder n)

/-- The `n`th stage of the tested relative counit tower is the fiber of the
map to the next tested remainder (X l.6424–6449). -/
def DGFunctor.relativeSkeleton (n : ℕ) : GComplex k :=
  fiber (F.relativeToTestedRemainder M L (n + 1))

/-- The inclusion into the given outer bar, with no change of its endpoint actions. -/
def DGFunctor.relativeSkeletonIncl (n : ℕ) :
    GComplex.Hom (F.relativeSkeleton M L n) (barTensor M L) :=
  fiberProj (F.relativeToTestedRemainder M L (n + 1))

/-- Consecutive relative skeleta are compared using the actual next counit. -/
def DGFunctor.relativeSkeletonNext (n : ℕ) :
    GComplex.Hom (F.relativeSkeleton M L n) (F.relativeSkeleton M L (n + 1)) :=
  fiberMap (F.relativeToTestedRemainder M L (n + 1)) (F.relativeToTestedRemainder M L (n + 2))
    (barMap M (F.relativeRemainderStep L (n + 1))) (fun _ => rfl)

/-- The maps to the full bar commute with adjacent skeleton maps. -/
theorem DGFunctor.relativeSkeletonIncl_next (n : ℕ) (x : (F.relativeSkeleton M L n).V) :
    (F.relativeSkeletonIncl M L (n + 1)).f ((F.relativeSkeletonNext M L n).f x) =
      (F.relativeSkeletonIncl M L n).f x :=
  fiberProj_fiberMap (F.relativeToTestedRemainder M L (n + 1))
    (F.relativeToTestedRemainder M L (n + 2)) (barMap M (F.relativeRemainderStep L (n + 1)))
    (fun _ => rfl) x

private theorem DGFunctor.relativeToTestedRemainder_length (hsurj : Function.Surjective F.obj)
    (ξ : (barTensor M L).H) : ∀ n m,
    ξ ∈ barLengthH M L (n + m) →
    (F.relativeToTestedRemainder M L n).mapH ξ ∈ barLengthH M (F.relativeRemainder L n) m := by
  intro n
  induction n with
  | zero =>
    intro m h
    change (Hom.id (barTensor M L)).mapH ξ ∈ barLengthH M L m
    rw [Hom.mapH_id]
    simpa only [Nat.zero_add] using h
  | succ n ih =>
    intro m h
    have hh := ih (m + 1) (by simpa only [Nat.succ_add, Nat.add_succ] using h)
    simpa only [relativeToTestedRemainder, Hom.mapH_comp, barLengthBelowH_succ] using
      F.relativeRemainderStep_lowers hsurj M L n (m + 1) hh

/-- Every class of the bar comes from some relative counit stage (X l.6447–6449). -/
theorem DGFunctor.relativeSkeleton_exhaustive (hsurj : Function.Surjective F.obj)
    (ξ : (barTensor M L).H) :
    ∃ n η, (F.relativeSkeletonIncl M L n).mapH η = ξ := by
  obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
  have hx := F.relativeToTestedRemainder_length M L hsurj ξ n 0 (Nat.add_zero n ▸ hn)
  have hz := F.relativeRemainderStep_lowers hsurj M L n 0 hx
  exact ⟨n, exists_fiberProj_eq _ ξ (by
    simpa only [relativeToTestedRemainder, Hom.mapH_comp, barLengthBelowH_zero,
      Submodule.mem_bot] using hz)⟩

private theorem DGFunctor.relativeSkeleton_lower (hsurj : Function.Surjective F.obj) (n : ℕ)
    (b : (F.relativeTestedRemainder M L (n + 1)).V)
    (hb : (F.relativeTestedRemainder M L (n + 1)).d b = 0) :
    ∀ m s, (F.relativeTestedRemainder M L (n + 1)).cls b hb ∈
        barLengthH M (F.relativeRemainder L (n + 1)) (m + s) →
      ∃ b' : (F.relativeTestedRemainder M L (n + m + 1)).V, ∃ hb',
        transH (F.relativeSkeleton M L) (F.relativeSkeletonNext M L) n m
          ((F.relativeSkeleton M L n).cls (0, b) (fiber_closed_zero _ b hb)) =
          (F.relativeSkeleton M L (n + m)).cls (0, b') (fiber_closed_zero _ b' hb') ∧
        (F.relativeTestedRemainder M L (n + m + 1)).cls b' hb' ∈
          barLengthH M (F.relativeRemainder L (n + m + 1)) s := by
  intro m
  induction m with
  | zero =>
    intro s h
    exact ⟨b, hb, rfl, by simpa only [Nat.zero_add] using h⟩
  | succ m ih =>
    intro s h
    obtain ⟨b', hb', htrans, hlength⟩ := ih (s + 1)
      (by simpa only [Nat.succ_add, Nat.add_succ] using h)
    let v := barMap M (F.relativeRemainderStep L (n + m + 1))
    refine ⟨v.f b', v.map_closed hb', ?_, ?_⟩
    · simp only [transH, LinearMap.comp_apply, htrans]
      exact fiberMap_mapH_cls_zero _ _ v (fun _ => rfl) b' hb'
    · have hl := F.relativeRemainderStep_lowers hsurj M L (n + m + 1) (s + 1) hlength
      rw [barLengthBelowH_succ, Hom.mapH_cls] at hl
      exact hl

/-- A class vanishing in the full bar vanishes at a later relative stage (X l.6447–6449). -/
theorem DGFunctor.relativeSkeleton_separated (hsurj : Function.Surjective F.obj) (n : ℕ)
    (ξ : (F.relativeSkeleton M L n).H) (hz : (F.relativeSkeletonIncl M L n).mapH ξ = 0) :
    ∃ m, transH (F.relativeSkeleton M L) (F.relativeSkeletonNext M L) n m ξ = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_fiber_cls_of_proj_zero _ ξ hz
  obtain ⟨m, hm⟩ := barLengthH_exhaustive M (F.relativeRemainder L (n + 1))
    ((F.relativeTestedRemainder M L (n + 1)).cls b hb)
  obtain ⟨b', hb', htrans, hlength⟩ := F.relativeSkeleton_lower M L hsurj n b hb m 0
    (Nat.add_zero m ▸ hm)
  let v := barMap M (F.relativeRemainderStep L (n + m + 1))
  have hl := F.relativeRemainderStep_lowers hsurj M L (n + m + 1) 0 hlength
  have hv : (F.relativeTestedRemainder M L (n + m + 2)).cls (v.f b') (v.map_closed hb') = 0 := by
    simpa only [barLengthBelowH_zero, Submodule.mem_bot, Hom.mapH_cls] using hl
  refine ⟨m + 1, ?_⟩
  change (F.relativeSkeletonNext M L (n + m)).mapH
    (transH (F.relativeSkeleton M L) (F.relativeSkeletonNext M L) n m
      ((F.relativeSkeleton M L n).cls (0, b) (fiber_closed_zero _ b hb))) = 0
  rw [htrans]
  exact (fiberMap_mapH_cls_zero _ _ v (fun _ => rfl) b' hb').trans
    (fiber_cls_zero _ (v.map_closed hb') hv)

/-- The actual relative counit skeleta are an exhaustive, separated filtration.
The convergence uses finite ordinary bar support at every tail (X l.6424–6449). -/
def DGFunctor.relativeSkeletonFiltration (hsurj : Function.Surjective F.obj) :
    GComplex.Filtration (barTensor M L) where
  stage := F.relativeSkeleton M L
  next := F.relativeSkeletonNext M L
  incl := F.relativeSkeletonIncl M L
  incl_next := F.relativeSkeletonIncl_next M L
  exhaustive := F.relativeSkeleton_exhaustive M L hsurj
  separated := F.relativeSkeleton_separated M L hsurj

end ExoticS4.DGCat
