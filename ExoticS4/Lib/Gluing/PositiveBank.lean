/- The geometric vacuum bank of a positive filling (F l.267–280, 692–701). -/
module

public import ExoticS4.Lib.Gluing.Theory

/-!
# The vacuum bank of a positive filling

A positive filling is already transverse. Its defining map can be chosen zero
on the negative bank while keeping the complete germ along its sheet and the
input collars. This makes its negative bank an exact empty representative.
-/

@[expose] public noncomputable section

namespace ExoticS4

open Filter Metric Set
open scoped Manifold ContDiff Topology

/-- On an empty support, a lift with empty tube and constant path is the
vacuum lift (F l.220–228, X l.231–237). -/
theorem FramedLift.eq_empty_of_constant {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) (hs : S.carrier = ∅)
    (ht : L.tube = ∅) (hp : ∀ z, L.path z = T.zero) : L = FramedLift.empty T hs := by
  cases L with
  | mk collapse tube hOpen hSub hNormal hZero hOutside path =>
    change tube = ∅ at ht
    subst tube
    have hc : collapse = ContinuousMap.const W OnePoint.infty :=
      ContinuousMap.ext fun x => hOutside x (notMem_empty x)
    subst collapse
    unfold FramedLift.empty
    congr 1
    exact DFunLike.ext _ _ hp

/-- The exact empty framed surface and its constant lift determine the
vacuum object on the cut (F l.607–609, X l.231–237). -/
theorem CutTangle.eq_empty_of_constant {X : ClosedSmooth4} {cut : Cut X} {T : ThomModel}
    (t : CutTangle cut T) (hs : t.surface = (CutTangle.empty (cut := cut) T).surface)
    (ht : t.lift.tube = ∅) (hp : ∀ z, t.lift.path z = T.zero) : t = CutTangle.empty T := by
  cases t with
  | mk surface regular lift =>
    change surface = _ at hs
    subst surface
    unfold CutTangle.empty
    congr 1
    exact lift.eq_empty_of_constant Set.preimage_empty ht hp

namespace Filling

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {cut : Cut X} {F : Filling H X o c}

/-- A positive filling misses the actual cutting face, including all its
closed labelled balls (F l.692–701). -/
theorem IsPositive.transverseAt (h : F.IsPositive cut) : F.TransverseAt cut :=
  ⟨fun i => Set.disjoint_left.mpr fun _ ⟨y, hy, he⟩ hx =>
    (h.2 i y hy).ne' (he ▸ hx), fun x hx hz => ((h.1 x hx).ne' hz).elim⟩

/-- Retain the positive defining map and set it to zero at nonpositive heights
(F l.692–701). -/
def vacuumBankSurface (cut : Cut X) (S : SurfaceData X) : SurfaceData X :=
  ⟨S.carrier, fun x => if 0 < cut.f x then S.f x else 0⟩

/-- The zero extension leaves the original framed germ of a positive filling
unchanged (F l.587–598). -/
theorem vacuumBankSurface_sameGerm (h : F.IsPositive cut) :
    F.surface.SameGerm (vacuumBankSurface cut F.surface) :=
  have hh : ∀ᶠ x in 𝓝ˢ F.surface.carrier, 0 < cut.f x :=
    (isOpen_lt continuous_const cut.smooth.continuous).mem_nhdsSet.mpr (fun x hx => h.1 x hx)
  ⟨rfl, hh.mono fun _ hx => (ite_eq_left hx).symm⟩

/-- Change the irrelevant values of the defining map to zero on the negative
bank. On the positive bank away from the cut it retains the entire original
map. In particular all labelled sphere collars are unchanged (F l.587–598). -/
def withVacuumBank (h : F.IsPositive cut) : Filling H X o c where
  surface := vacuumBankSurface cut F.surface
  isFramedSurface := F.isFramedSurface.congr (vacuumBankSurface_sameGerm h)
  collar i := by
    have hnear : ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), 0 < cut.f (F.chart i y) :=
      eventually_nhdsSet_iff_forall.mpr fun y hy =>
        let ⟨_, _, hcover, _, hchart⟩ := F.isBallChart i
        let hc := (hchart y (hcover (sphere_subset_closedBall hy))).1.contMDiffAt.continuousAt
        (isOpen_lt continuous_const cut.smooth.continuous).mem_nhds
          (h.2 i y (sphere_subset_closedBall hy)) |> hc.eventually
    exact (hnear.and (F.collar i)).mono fun y hy =>
      ⟨(ite_eq_left hy.1).trans hy.2.1, hy.2.2⟩
  end_eq := by simp [Filter.cocompact_eq_bot]
  __ := F

/-- The stationary normalization preserves the original enumeration and so
has signed isotopy coefficient one (F l.203–207, 587–605). -/
theorem signedIsotopy_withVacuumBank {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (G : Filling A.H X o c) (h : G.IsPositive cut) :
    G.SignedIsotopy A.grade (withVacuumBank h) 1 :=
  .ordered (Φ := TauCeti.Diffeotopy.refl (𝓡 4) ∞ X) (e := Equiv.refl _)
    ⟨⟨∅, isCompact_empty, fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x)⟩,
      fun _ => rfl,
      fun _ => Eventually.of_forall fun _ => by
        rw [TauCeti.Diffeotopy.final_refl]
        rfl,
      by simp [withVacuumBank, vacuumBankSurface],
      by simpa [withVacuumBank, Filter.EventuallyEq] using (vacuumBankSurface_sameGerm h).2.symm⟩
    strictMono_id

/-- The normalized filling still lies wholly in the positive bank (F l.275–280). -/
theorem withVacuumBank_isPositive (h : F.IsPositive cut) : (withVacuumBank h).IsPositive cut := h

/-- Any restriction to nonpositive height has the exact empty framed surface
(F l.275–280 and 692–701). -/
theorem vacuumBankSurface_pullback {Y : Type} (h : F.IsPositive cut)
    (f : Y → X) (hf : ∀ x, cut.f (f x) ≤ 0) :
    (vacuumBankSurface cut F.surface).pullback f = SurfaceData.empty Y := by
  unfold SurfaceData.pullback vacuumBankSurface SurfaceData.empty
  congr 1
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => (not_lt_of_ge (hf x)) (h.1 _ hx)
  · exact funext fun x => ite_eq_right (not_lt_of_ge (hf x))

/-- The normalized negative bank has the empty sheet and defining map, no
input charts, and its entire bank exterior (F l.275–280, 607–609). -/
theorem restrictBank_neg_withVacuumBank (h : F.IsPositive cut)
    (ht : (withVacuumBank h).TransverseAt cut) :
    (withVacuumBank h).restrictBank ht .neg = BankRestriction.empty cut .neg := by
  simp only [restrictBank, BankRestriction.empty]
  congr 1
  · exact vacuumBankSurface_pullback h (Subtype.val : cut.bank .neg → X) Subtype.property
  · have hb (i : Fin F.n) : ¬ F.chart i 0 ∈ cut.bank .neg := fun hi =>
      (not_lt_of_ge hi) (h.2 i 0 (mem_closedBall_self zero_le_one))
    simp [withVacuumBank, hb]
  · exact Set.eq_univ_of_forall fun x hx =>
      let ⟨i, y, hy, he⟩ := mem_iUnion.mp hx
      (not_lt_of_ge x.property) (he ▸ h.2 i y (ball_subset_closedBall hy))

/-- In the normalized representative the cut itself has the exact empty
surface (F l.275–280 and X l.231–237). -/
theorem cutTangle_surface_withVacuumBank (h : F.IsPositive cut)
    (ht : (withVacuumBank h).TransverseAt cut) {T : ThomModel}
    (lift : FramedLift T ((withVacuumBank h).surface.pullback
      (Subtype.val : (withVacuumBank h).Exterior → X))) :
    (CutTangle.ofFilling ht lift).surface = (CutTangle.empty (cut := cut) T).surface :=
  (vacuumBankSurface_pullback h (Subtype.val : cut.Face → X) fun x => x.property.le).trans rfl

/-- The cut of the normalized representative is the actual vacuum when its
lift is constant there and the collapse tube misses the cut (F l.275–280,
692–701, X l.231–237). -/
theorem cutTangle_withVacuumBank_eq_empty (h : F.IsPositive cut)
    (ht : (withVacuumBank h).TransverseAt cut) {T : ThomModel}
    (lift : FramedLift T ((withVacuumBank h).surface.pullback
      (Subtype.val : (withVacuumBank h).Exterior → X)))
    (htube : ∀ x : cut.Face, ht.includeExterior x ∉ lift.tube)
    (hpath : ∀ z : unitInterval × cut.Face, lift.path (z.1, ht.includeExterior z.2) = T.zero) :
    CutTangle.ofFilling ht lift = CutTangle.empty T :=
  (CutTangle.ofFilling ht lift).eq_empty_of_constant (cutTangle_surface_withVacuumBank h ht lift)
    (Set.eq_empty_iff_forall_notMem.mpr htube) hpath

end Filling

namespace MarkedCutCaps

variable {k : Type} [Field k] {L : LasagnaTheory k} {X : ClosedSmooth4} {o : X.Orientation}
  {cut : Cut X} {T : ThomModel} {face : FaceTheory k o cut T}

/-- The marking of the exact empty bank, with the constant lift, is its vacuum
marking. The equality carries the boundary index (F l.607–609). -/
theorem markNeg_eq_vacuum (caps : MarkedCutCaps k L face) {t : face.Link}
    {B : Filling.BankRestriction (H := L.algebra.H) cut .neg} {lift : B.Lift T}
    (hMatch : B.Matches lift t) (ht : t = face.vac)
    (hB : B = Filling.BankRestriction.empty cut .neg)
    (htube : lift.tube = ∅) (hpath : ∀ z, lift.path z = T.zero) :
    HEq (caps.markNeg t B lift hMatch)
      (caps.markNeg face.vac (Filling.BankRestriction.empty cut .neg)
        (FramedLift.empty T Set.preimage_empty)
        (Filling.BankRestriction.empty_matches cut .neg T)) := by
  subst t B
  have hl := lift.eq_empty_of_constant Set.preimage_empty htube hpath
  subst lift
  rfl

/-- A positive filling, normalized by a sign-one stationary isotopy, reads its
actual negative bank as the vacuum. The given full lift is constant on that
bank and its collapse tube is disjoint from it (F l.275–280, 607–609, 692–701). -/
theorem markNeg_withVacuumBank (caps : MarkedCutCaps k L face)
    {F : Filling L.algebra.H X o (SurfaceData.empty X)} (h : F.IsPositive cut)
    (ht : (Filling.withVacuumBank h).TransverseAt cut)
    (lift : FramedLift T ((Filling.withVacuumBank h).surface.pullback
      (Subtype.val : (Filling.withVacuumBank h).Exterior → X)))
    (htube : ∀ x : (Filling.withVacuumBank h).Exterior, cut.f x ≤ 0 → x ∉ lift.tube)
    (hpath : ∀ s (x : (Filling.withVacuumBank h).Exterior), cut.f x ≤ 0 →
      lift.path (s, x) = T.zero) :
    HEq (caps.markNeg (CutTangle.ofFilling ht lift)
        ((Filling.withVacuumBank h).restrictBank ht .neg)
        ((Filling.withVacuumBank h).restrictBankLift ht T lift .neg)
        (Filling.BankRestriction.restrict_matches ht lift .neg))
      (caps.markNeg face.vac (Filling.BankRestriction.empty cut .neg)
        (FramedLift.empty T Set.preimage_empty)
        (Filling.BankRestriction.empty_matches cut .neg T)) :=
  caps.markNeg_eq_vacuum (Filling.BankRestriction.restrict_matches ht lift .neg)
    (Filling.cutTangle_withVacuumBank_eq_empty h ht lift
      (fun x => htube (ht.includeExterior x) x.property.le)
      (fun z => hpath z.1 (ht.includeExterior z.2) z.2.property.le))
    (Filling.restrictBank_neg_withVacuumBank h ht)
    (Set.eq_empty_iff_forall_notMem.mpr fun x => htube ⟨x.val.val, x.property⟩ x.val.property)
    (fun z => hpath z.1 ⟨z.2.val.val, z.2.property⟩ z.2.val.property)

end MarkedCutCaps

end ExoticS4
