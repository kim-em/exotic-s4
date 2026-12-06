module

public import ExoticS4.Lib.Lasagna.Ball
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Removing a marked disk from the interior of a filling

A collared chart identifies the specified inner filling with a portion of
the framed surface. Removing its open ball produces the exterior used for
substitution in F 1294–1302. The charts and labels of the other inputs survive.
-/

@[expose] public noncomputable section

namespace ExoticS4.Filling

open Set Metric Filter
open scoped Topology Manifold ContDiff

variable {H : FramedLink → Type} {L ℓ : FramedLink}
  (F : BallFilling H L) (B : BallFilling H ℓ)

/-- A marked interior disk, identified throughout its closed ball with the
specified nullary filling. The outer collar records the link on both sides
of the sphere (F 1294–1302). -/
structure DiskChart where
  /-- The ambient ball coordinates of the marked inner filling (F 1294–1302). -/
  place : E4 ≃ₜ E4
  oriented : IsBallChart stdOrientation place
  interior : place '' closedBall 0 1 ⊆ ball (0 : E4) 1
  separate : ∀ i, Disjoint (place '' closedBall 0 1) (F.chart i '' closedBall 0 1)
  nullary : B.n = 0
  inside : B.IsInUnitBall
  support : ∀ y ∈ closedBall 0 1, place y ∈ F.surface.carrier ↔ y ∈ B.surface.carrier
  normal : ∀ᶠ y in 𝓝ˢ (B.surface.carrier ∩ closedBall 0 1), F.surface.f (place y) = B.surface.f y
  collar : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1),
    F.surface.f (place y) = ℓ.f y ∧ (1 ≤ ‖y‖ → (place y ∈ F.surface.carrier ↔ y ∈ ℓ.cone))

variable {F B} (C : DiskChart F B)

/-- The open ball removed by the marked substitution (F 1299–1302). -/
abbrev DiskChart.hole := C.place '' ball (0 : E4) 1

/-- The exterior carrier with the original normal map (F 1299–1302). -/
def DiskChart.outside : SurfaceData E4 := ⟨F.surface.carrier \ C.hole, F.surface.f⟩

theorem DiskChart.framed :
    IsFramedSurface C.outside (C.hole ∪ ⋃ i, F.chart i '' ball (0 : E4) 1) where
  isClosed := F.isFramedSurface.isClosed.sdiff (C.place.isOpenMap _ isOpen_ball)
  disjoint := Set.disjoint_left.mpr fun _ hx h => h.elim hx.2
    (Set.disjoint_left.mp F.isFramedSurface.disjoint hx.1)
  f_eq_zero _ hx := F.isFramedSurface.f_eq_zero _ hx.1
  smooth := F.isFramedSurface.smooth.filter_mono (nhdsSet_mono sdiff_subset)
  zeros := (F.isFramedSurface.zeros.filter_mono (nhdsSet_mono sdiff_subset)).mono fun x h hz =>
    (h hz).elim (fun hx => (em (x ∈ C.hole)).elim (fun h => .inr (.inl h))
      (fun h => .inl ⟨hx, h⟩)) (fun hx => .inr (.inr hx))
  submersion _ hx := F.isFramedSurface.submersion _ hx.1

theorem DiskChart.away (i : Fin F.n) :
    ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), F.chart i y ∉ C.hole := by
  obtain ⟨U, _, hU, _, hl⟩ := F.isBallChart i
  exact eventually_nhdsSet_iff_forall.mpr fun y hy =>
    let hy' := sphere_subset_closedBall hy
    let hclosed := C.place.isClosedMap _ (isClosed_closedBall (x := (0 : E4)) (ε := 1))
    let hmiss := Set.disjoint_left.mp (C.separate i).symm (mem_image_of_mem _ hy')
    (((hl y (hU hy')).1.contMDiffAt.continuousAt).eventually
      (hclosed.isOpen_compl.mem_nhds hmiss)).mono fun _ h =>
        fun hm => h (image_mono ball_subset_closedBall hm)

/-- Excise the marked open ball and put its ordinary label in the first
slot. All previous holes and their order are retained (F 1299–1302). -/
def DiskChart.puncture (v : H ℓ) : BallFilling H L where
  n := F.n + 1
  chart := Fin.cases (motive := fun _ => E4 → E4) (⇑C.place) F.chart
  link := Fin.cases ℓ F.link
  label := Fin.cases v F.label
  surface := C.outside
  isBallChart := Fin.cases C.oriented F.isBallChart
  disjoint := pairwise_fin_succ_iff.mpr ⟨fun i => (C.separate i).symm, C.separate, F.disjoint⟩
  isFramedSurface := by rw [iUnion_fin_add_one_eq_iUnion_succ]; exact C.framed
  collar := Fin.cases (C.collar.mono fun y h => ⟨h.1, fun hy =>
    (and_iff_left (fun hm => (not_lt.mpr hy)
      (mem_ball_zero_iff.mp ((C.place.injective.mem_set_image).mp hm)))).trans (h.2 hy)⟩)
    (fun i => ((F.collar i).and (C.away i)).mono fun _ h =>
      ⟨h.1.1, fun hy => (and_iff_left h.2).trans (h.1.2 hy)⟩)
  end_eq := (F.end_eq.and (((isCompact_closedBall (0 : E4) 1).image
    C.place.continuous).compl_mem_cocompact)).mono fun _ h =>
      ⟨h.1.1, (and_iff_left (fun hm => h.2 (image_mono ball_subset_closedBall hm))).trans h.1.2⟩

/-- The punctured exterior still fits inside the standard ball with its
original outer boundary collar (F 1294–1302). -/
theorem DiskChart.puncture_inside (v : H ℓ) (hF : F.IsInUnitBall) :
    (C.puncture v).IsInUnitBall := by
  obtain ⟨r, hr, hcollar⟩ := hF.2
  obtain ⟨s, hs, hsmall⟩ := exists_lt_subset_ball
    (C.place.isClosedMap _ isClosed_closedBall) C.interior
  refine ⟨Fin.cases C.interior hF.1, max r s, max_lt hr hs, fun y hy => ?_⟩
  obtain ⟨hf, hc⟩ := hcollar y ((le_max_left _ _).trans hy)
  exact ⟨hf, (and_iff_left fun hin => (not_lt_of_ge ((le_max_right _ _).trans hy))
    (mem_ball_zero_iff.mp (hsmall (image_mono ball_subset_closedBall hin)))).trans hc⟩

/-- A second disjoint chart remains a chart for the same filling after
puncturing the first. The two embeddings are fixed before either excision
(F 263–266, 1299–1302). -/
def DiskChart.after {ℓ' : FramedLink} {B' : BallFilling H ℓ'} (K : DiskChart F B')
    (separate : Disjoint (C.place '' closedBall 0 1) (K.place '' closedBall 0 1))
    (v : H ℓ') : DiskChart (K.puncture v) B where
  place := C.place
  oriented := C.oriented
  interior := C.interior
  separate := Fin.cases separate C.separate
  nullary := C.nullary
  inside := C.inside
  support y hy := (and_iff_left (fun hm => separate.le_bot
    ⟨mem_image_of_mem _ hy, image_mono ball_subset_closedBall hm⟩)).trans (C.support y hy)
  normal := C.normal
  collar := C.collar.and (eventually_nhdsSet_iff_forall.mpr fun _ hy =>
    C.place.continuous.continuousAt.eventually <|
      (K.place.isClosedMap _ isClosed_closedBall).isOpen_compl.mem_nhds
        (Set.disjoint_left.mp separate (mem_image_of_mem _ (sphere_subset_closedBall hy)))) |>.mono
    fun _ h => ⟨h.1.1, fun hy => (and_iff_left (fun hm => h.2
      (image_mono ball_subset_closedBall hm))).trans (h.1.2 hy)⟩

private theorem DiskChart.fill_carrier :
    F.surface.carrier = C.outside.carrier ∪ C.place '' (B.surface.carrier ∩ closedBall 0 1) := by
  ext x
  exact ⟨fun hx => (em (x ∈ C.hole)).elim (fun ⟨y, hy, he⟩ => Or.inr
    ⟨y, ⟨(C.support y (ball_subset_closedBall hy)).mp (he.symm ▸ hx),
      ball_subset_closedBall hy⟩, he⟩)
    (fun hn => Or.inl ⟨hx, hn⟩), fun h => h.elim And.left
      (fun ⟨y, hy, he⟩ => he ▸ (C.support y hy.2).mpr hy.1)⟩

/-- Grafting the marked disk into its new hole recovers the original
filling, pointwise on its other charts and framed germs (F 1299–1302). -/
theorem DiskChart.fill (v : H ℓ) : (C.puncture v).IsOrderedSubst (0 : Fin (F.n + 1)) B F := by
  let : IsEmpty (Fin B.n) := C.nullary ▸ Fin.isEmpty
  let e := (finSuccAboveEquiv (0 : Fin (F.n + 1))).trans
    (Equiv.sumEmpty {j : Fin (F.n + 1) // j ≠ 0} (Fin B.n)).symm
  have step (i : Fin F.n) : e i = .inl ⟨i.succ, i.succ_ne_zero⟩ :=
    congrArg Sum.inl (Subtype.ext (Fin.zero_succAbove i))
  refine ⟨e, fun i j hij => ?_, fun j => ?_, fun j => isEmptyElim j,
    C.fill_carrier, Eventually.of_forall fun _ => rfl, C.normal⟩
  · change graftPosition 0 (e i) < graftPosition 0 (e j)
    rw [step, step]
    exact Nat.mul_lt_mul_of_pos_right (Fin.succ_lt_succ_iff.mpr hij) (Nat.succ_pos _)
  · obtain ⟨i, eq⟩ := e.surjective (.inl j)
    have h := Sum.inl.inj ((step i).symm.trans eq)
    subst j
    have hinv := (congrArg e.symm eq.symm).trans (e.symm_apply_apply i)
    exact ⟨congrArg F.tag hinv, Eventually.of_forall fun y => congrArg (fun t => F.chart t y) hinv⟩

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k} {F : BallFilling A.H L}
  {B : BallFilling A.H ℓ}

/-- Evaluation of a punctured filling at its own disk label preserves its
ordinary skein class, including arbitrary spectator labels (F 1299–1302). -/
theorem DiskChart.mk_puncture (C : DiskChart F B) :
    Skein.mk (A := A) (C.puncture (A.ev B)) = Skein.mk F :=
  Skein.mk_eq_of_isSubst C.inside (C.fill _) rfl

end ExoticS4.Filling
