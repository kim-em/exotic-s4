module

public import ExoticS4.Lib.Annular.MeridionalSlabs
public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Gluing.VacuumLiftExtension

/-!
# Sewing integral lifts over the two marked meridians

In F 223–228 and 427–438 one restricts the complete Thom trivialization
to a new face. The lifts on the two closed slabs sew uniquely when their
ordered normal equations, collapses and paths agree at both disks.
Movie time can be retained as a parameter.
-/

public noncomputable section

namespace ExoticS4.FramedLift

open Set Topology
open scoped unitInterval

variable {T : ThomModel} {W : Type} [TopologicalSpace W] {S : SurfaceData W}

/-- The normal tube is recovered from the normal collapse (F 220–228). -/
theorem mem_tube_iff_finite (L : FramedLift T S) (x : W) :
    x ∈ L.tube ↔ L.collapse x ≠ OnePoint.infty :=
  ⟨fun hx => let ⟨r, _, hr⟩ := L.normal x hx
             hr ▸ OnePoint.coe_ne_infty (r • S.f x),
   fun hx => Classical.byContradiction fun hn => hx (L.outside x hn)⟩

private theorem ext_collapse_path {L M : FramedLift T S}
    (hc : ∀ x, L.collapse x = M.collapse x) (hp : ∀ s x, L.path (s, x) = M.path (s, x)) :
    L = M :=
  ext_data hc (Set.ext fun x => (L.mem_tube_iff_finite x).trans
    ((hc x) ▸ (M.mem_tube_iff_finite x).symm)) hp

/-- The collapse and complete trivialization evaluated at one point of the
exterior (F 223–228). -/
@[expose] def readingAt (L : FramedLift T S) (x : W) : OnePoint E2 × (I → T.K) :=
  (L.collapse x, fun t => L.path (t, x))

end ExoticS4.FramedLift

namespace ExoticS4

open Set Topology
open scoped unitInterval

/-- A surface germ together with its marked integral trivialization (F 220–228). -/
structure LiftedGerm (T : ThomModel) (W : Type) [TopologicalSpace W] where
  /-- The geometric carrier and its ordered normal equation. -/
  surface : SurfaceData W
  /-- The normal collapse and the chosen path to its integral Thom cocycle. -/
  lift : FramedLift T surface

namespace LiftedGerm

variable {T : ThomModel} {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

/-- Restrict the surface, the normal equation and the entire lift (F 223–228). -/
@[expose] def pullback (G : LiftedGerm T W) (e : C(V, W)) : LiftedGerm T V :=
  ⟨G.surface.pullback e, G.lift.pullback e⟩

/-- Values needed to sew the ordered normal equation and its lift at a point
of a common face (F 223–228). -/
@[expose] def readingAt (G : LiftedGerm T W) (x : W) : E2 × (OnePoint E2 × (I → T.K)) :=
  (G.surface.f x, G.lift.readingAt x)

/-- The pointwise normal equation, collapse and path recover all marked data (F 220–228). -/
theorem ext_reading {G H : LiftedGerm T W}
    (h : ∀ x, G.readingAt x = H.readingAt x) : G = H := by
  obtain ⟨⟨K, f⟩, L⟩ := G
  obtain ⟨⟨J, g⟩, M⟩ := H
  have hc (x) : L.collapse x = M.collapse x := congrArg (fun v => v.2.1) (h x)
  have keys (D : SurfaceData W) (l : FramedLift T D) (x : W) :
      x ∈ D.carrier ↔ l.collapse x = ↑(0 : E2) := (Set.ext_iff.mp l.zero_fiber x).symm
  obtain rfl : K = J := Set.ext fun x =>
    (keys _ L x).trans ((hc x) ▸ (keys _ M x).symm)
  obtain rfl : f = g := funext fun x => congrArg Prod.fst (h x)
  exact congrArg (LiftedGerm.mk _) (FramedLift.ext_collapse_path hc
    (fun t x => congrArg (fun v => v.2.2 t) (h x)))

/-- The quotient gluing of collared exteriors with agreed normal equations,
collapses and paths. The output includes the sewn surface itself. These
are statements about the geometric data of F 223–236, 427–435. -/
theorem existsUnique_sew {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)]
    (e : ∀ i, C(U i, W))
    (hq : IsQuotientMap (fun a : Σ i, U i => e a.1 a.2))
    (G : ∀ i, LiftedGerm T (U i))
    (agree : ∀ i j x y, e i x = e j y → (G i).readingAt x = (G j).readingAt y) :
    ∃! H : LiftedGerm T W, ∀ i, H.pullback (e i) = G i :=
  let L (i) := (G i).lift
  let q : C((Σ i, U i), W) := ⟨_, hq.continuous⟩
  let c : C((Σ i, U i), OnePoint E2) := ⟨fun a => (L a.1).collapse a.2,
    continuous_sigma fun i => (L i).collapse.continuous⟩
  let ℓ (i : ι) : C(U i, C(I, T.K)) :=
    ((L i).path.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  let g : C((Σ i, U i), C(I, T.K)) :=
    ⟨fun a => ℓ a.1 a.2, continuous_sigma fun i => (ℓ i).continuous⟩
  have fc : Function.FactorsThrough c q := fun {a b} he =>
    congrArg (fun v => v.2.1) (agree a.1 b.1 _ _ he)
  have fg : Function.FactorsThrough g q := fun {a b} he =>
    ContinuousMap.ext fun t => congrArg (fun v => v.2.2 t) (agree a.1 b.1 _ _ he)
  let C₀ := hq.lift c fc
  let P := hq.lift g fg
  have hc (i) (x : U i) : C₀ (e i x) = (L i).collapse x :=
    ContinuousMap.congr_fun (hq.lift_comp c fc) ⟨i, x⟩
  have hp (i) (x : U i) (t : I) : P (e i x) t = (L i).path (t, x) :=
    ContinuousMap.congr_fun (ContinuousMap.congr_fun (hq.lift_comp g fg) ⟨i, x⟩) t
  have allPoints (A : W → Prop) (h : ∀ i x, A (e i x)) : ∀ w, A w :=
    fun w => let ⟨⟨i, x⟩, he⟩ := hq.surjective w
             he ▸ h i x
  have inTube (i) (x : U i) : C₀ (e i x) ≠ OnePoint.infty ↔ x ∈ (L i).tube :=
    (hc i x) ▸ ((L i).mem_tube_iff_finite x).symm
  let rep := Function.surjInv hq.surjective
  let S : SurfaceData W := ⟨C₀ ⁻¹' {↑(0 : E2)}, fun w => (G (rep w).1).surface.f (rep w).2⟩
  have hf (i) (x : U i) : S.f (e i x) = (G i).surface.f x :=
    congrArg Prod.fst (agree _ i _ x (Function.rightInverse_surjInv hq.surjective (e i x)))
  let H : FramedLift T S := {
    collapse := C₀
    tube := {w | C₀ w ≠ OnePoint.infty}
    isOpen_tube := isOpen_ne_fun C₀.continuous continuous_const
    carrier_subset := fun w (hx : C₀ w = ↑(0 : E2)) =>
      show C₀ w ≠ OnePoint.infty from hx ▸ OnePoint.coe_ne_infty _
    normal := allPoints _ fun i x hx => (hf i x) ▸ (hc i x) ▸ (L i).normal x ((inTube i x).mp hx)
    zero_fiber := rfl
    outside := fun _ h => Classical.not_not.mp h
    path := {
      toContinuousMap := P.uncurry.comp ⟨Prod.swap, continuous_swap⟩
      map_zero_left := allPoints _ fun i x => (hp i x 0).trans ((L i).path.map_zero_left x)
      map_one_left := allPoints _ fun i x => (hp i x 1).trans
        (((L i).path.map_one_left x).trans (congrArg T.sphere (hc i x).symm)) } }
  have restrict (i) (x : U i) : (LiftedGerm.mk S H).readingAt (e i x) = (G i).readingAt x :=
    Prod.ext (hf i x) (Prod.ext (hc i x) (funext (hp i x)))
  ⟨⟨S, H⟩, fun i => ext_reading (restrict i),
    fun _ hK => ext_reading (allPoints _ fun i x =>
      (congrArg (fun D => readingAt D x) (hK i)).trans (restrict i x).symm)⟩

end LiftedGerm
end ExoticS4

namespace ExoticS4.Annular.MeridionalCut

open Set Topology
open scoped unitInterval

variable {X A : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace A] [CompactSpace A] [T2Space A] {T : ThomModel}

/-- Restrict longitude while retaining the movie or family parameter
(F 378–384, 427–438). -/
@[expose] def familySlab (b : Bool) : C(A × (I × X), A × (Circle × X)) :=
  (ContinuousMap.id A).prodMap (slab b)

/-- A finite cover by compact plotting domains presents the quotient topology of the
movie (F 427–435). -/
theorem quotient_of_finite_cover {ι W : Type} {U : ι → Type} [Finite ι]
    [TopologicalSpace W] [T2Space W] [∀ i, TopologicalSpace (U i)] [∀ i, CompactSpace (U i)]
    (e : ∀ i, C(U i, W)) (cover : ∀ w, ∃ i u, e i u = w) :
    IsQuotientMap (fun a : Σ i, U i => e a.1 a.2) :=
  have hc : Continuous (fun a : Σ i, U i => e a.1 a.2) :=
    continuous_sigma fun i => (e i).continuous
  hc.isClosedMap.isQuotientMap hc fun w => let ⟨i, u, he⟩ := cover w; ⟨⟨i, u⟩, he⟩

variable (L : Bool → LiftedGerm T (A × (I × X)))

/-- Lifted slab movies with the same transverse coordinate at each of the
two joins. The outer and inner disk may carry different marked data
(F 223–228, 427–438). -/
@[expose] def MatchMeridians : Prop :=
  (∀ a x, (L false).readingAt (a, 0, x) = (L true).readingAt (a, 1, x)) ∧
  (∀ a x, (L false).readingAt (a, 1, x) = (L true).readingAt (a, 0, x))

omit [CompactSpace X] [T2Space X] [CompactSpace A] [T2Space A] in
private theorem agree_at_overlap (h : MatchMeridians L) {u v : A × (I × X)}
    (e : familySlab false u = familySlab true v) :
    (L false).readingAt u = (L true).readingAt v := by
  obtain ⟨a, s, x⟩ := u
  obtain ⟨b, t, y⟩ := v
  obtain rfl : a = b := congrArg Prod.fst e
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := slab_overlap.mp (congrArg Prod.snd e)
  exacts [h.2 a x, h.1 a x]

omit [CompactSpace X] [T2Space X] [CompactSpace A] [T2Space A] in
/-- Agreement on the two marked disks is exactly compatibility on all
overlaps of the physical slab cover (F 427–435). -/
theorem matchMeridians_iff_overlap : MatchMeridians L ↔
    ∀ i j u v, familySlab i u = familySlab j v → (L i).readingAt u = (L j).readingAt v := by
  constructor
  · intro h i j u v e
    have inj (b : Bool) : Function.Injective (familySlab (X := X) (A := A) b) :=
      Function.injective_id.prodMap (slab_injective b)
    cases i <;> cases j
    exacts [congrArg _ (inj _ e), agree_at_overlap L h e, (agree_at_overlap L h e.symm).symm,
      congrArg _ (inj _ e)]
  · intro h
    exact ⟨fun a x => h false true (a, 0, x) (a, 1, x)
      (Prod.ext rfl (slab_overlap.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)),
      fun a x => h false true (a, 1, x) (a, 0, x)
        (Prod.ext rfl (slab_overlap.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))⟩

/-- A matched pair of lifted germs on the two physical slabs determines a
unique lifted germ on their union, before taking isotopy classes or
cohomology (F 223–228, 427–438). -/
theorem existsUnique_sewLifts (h : MatchMeridians L) :
    ∃! H : LiftedGerm T (A × (Circle × X)), ∀ b, H.pullback (familySlab b) = L b :=
  LiftedGerm.existsUnique_sew familySlab (quotient_of_finite_cover familySlab fun w =>
    let ⟨b, u, he⟩ := slab_cover w.2
    ⟨b, (w.1, u), Prod.ext rfl he⟩) L ((matchMeridians_iff_overlap L).mp h)

/-- Sew the two independently marked slab exteriors (F 427–438). -/
def sewLifts (h : MatchMeridians L) : LiftedGerm T (A × (Circle × X)) :=
  (existsUnique_sewLifts L h).exists.choose

theorem sewLifts_restrict (h : MatchMeridians L) (b : Bool) :
    (sewLifts L h).pullback (familySlab b) = L b :=
  (existsUnique_sewLifts L h).exists.choose_spec b

/-- Either time half of the stack, keeping its spatial point (F 233–236). -/
def timeHalf {Y : Type} [TopologicalSpace Y] (i : Bool) : C(I × Y, I × Y) :=
  (⟨fun t => if i then secondHalf t else firstHalf t,
    by cases i <;> dsimp [firstHalf, secondHalf] <;> fun_prop⟩ : C(I, I)).prodMap
      (ContinuousMap.id Y)

/-- The two collared time halves cover the complete movie, including the gluing slice
(F 233–236). -/
theorem timeHalf_cover {Y : Type} [TopologicalSpace Y] (w : I × Y) :
    ∃ i u, timeHalf i u = w := by
  by_cases h : (w.1 : ℝ) ≤ 1 / 2
  · let t : I := ⟨2 * w.1, unitInterval.mul_pos_mem_iff zero_lt_two |>.mpr ⟨w.1.property.1, h⟩⟩
    exact ⟨false, (t, w.2), Prod.ext (Subtype.ext (by change 2 * (w.1 : ℝ) / 2 = _; ring)) rfl⟩
  · let t : I := ⟨2 * w.1 - 1,
      unitInterval.two_mul_sub_one_mem_iff.mpr ⟨(not_le.mp h).le, w.1.property.2⟩⟩
    exact ⟨true, (t, w.2), Prod.ext (Subtype.ext
      (by change (1 + (2 * (w.1 : ℝ) - 1)) / 2 = _; ring)) rfl⟩

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  (M : Bool → LiftedGerm T (I × Y))

/-- The common time slice includes the whole path of lifts (F 223–235). -/
@[expose] def MatchTime : Prop := ∀ y, (M false).readingAt (1, y) = (M true).readingAt (0, y)

/-- Stack two marked movies by putting them in their two closed time halves.
The normal germ and lift of each input are recovered by restriction (F 223–236). -/
theorem existsUnique_stack (h : MatchTime M) :
    ∃! H : LiftedGerm T (I × Y), ∀ i, H.pullback (timeHalf i) = M i :=
  have overlaps (s t : I) (e : firstHalf s = secondHalf t) : s = 1 ∧ t = 0 := by
    have ht : (s : ℝ) / 2 = (1 + (t : ℝ)) / 2 := congrArg Subtype.val e
    exact ⟨Subtype.ext (by change (s : ℝ) = 1; linarith [t.property.1, s.property.2]),
      Subtype.ext (by change (t : ℝ) = 0; linarith [t.property.1, s.property.2])⟩
  have inj (i : Bool) : Function.Injective (timeHalf (Y := Y) i) := fun u v he =>
    Prod.ext (Subtype.ext (by
      have ht := congrArg (fun w : I × Y => (w.1 : ℝ)) he
      cases i <;> simp [timeHalf, firstHalf, secondHalf] at ht <;> linarith))
      (show (timeHalf i u).2 = (timeHalf i v).2 from congrArg Prod.snd he)
  have cross {u v : I × Y} (he : timeHalf false u = timeHalf true v) :
      (M false).readingAt u = (M true).readingAt v := by
    obtain ⟨s, x⟩ := u
    obtain ⟨t, y⟩ := v
    obtain rfl : x = y := congrArg Prod.snd he
    obtain ⟨rfl, rfl⟩ := overlaps s t (congrArg Prod.fst he)
    exact h x
  LiftedGerm.existsUnique_sew timeHalf (quotient_of_finite_cover timeHalf timeHalf_cover) M
    fun i j u v he => by
      cases i <;> cases j
      exacts [congrArg _ (inj _ he), cross he, (cross he.symm).symm, congrArg _ (inj _ he)]

/-- The stack as a lifted surface in its original movie space (F 233–236). -/
def stack (h : MatchTime M) : LiftedGerm T (I × Y) := (existsUnique_stack M h).exists.choose

theorem stack_restrict (h : MatchTime M) (i : Bool) : (stack M h).pullback (timeHalf i) = M i :=
  (existsUnique_stack M h).exists.choose_spec i

/-- The lifted time stack commutes with spatial restriction, with both
separate input movies retained (F 223–236, 434–435). -/
theorem stack_pullback {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (h : MatchTime M) (f : C(Z, Y)) (N : Bool → LiftedGerm T (I × Z)) (hN : MatchTime N)
    (he : ∀ i, (M i).pullback ((ContinuousMap.id I).prodMap f) = N i) :
    (stack M h).pullback ((ContinuousMap.id I).prodMap f) = stack N hN :=
  (existsUnique_stack N hN).unique (fun i =>
    (congrArg (fun G => LiftedGerm.pullback G ((ContinuousMap.id I).prodMap f))
      (stack_restrict M h i)).trans (he i)) (stack_restrict N hN)

/-- Sewing independently marked slab movies and then stacking gives exactly
the lift obtained by stacking on each slab. The two spatial disks and the
intermediate time slice each retain their own marking (F 223–236, 427–438).
The inputs can have four different defining maps and lifts. -/
theorem sew_stack (G : Bool → Bool → LiftedGerm T (I × (I × X)))
    (meridians : ∀ i, MatchMeridians (G i)) (times : ∀ b, MatchTime (fun i => G i b)) :
    ∃ htime : MatchTime (fun i => sewLifts (G i) (meridians i)),
      ∃ hseam : MatchMeridians (fun b => stack (fun i => G i b) (times b)),
        stack (fun i => sewLifts (G i) (meridians i)) htime =
          sewLifts (fun b => stack (fun i => G i b) (times b)) hseam :=
  let F (i) := sewLifts (G i) (meridians i)
  have mark (i b t u) : (F i).readingAt (t, slab b u) = (G i b).readingAt (t, u) :=
    congrArg (fun D => LiftedGerm.readingAt D (t, u)) (sewLifts_restrict (G i) (meridians i) b)
  have htime : MatchTime F := fun w =>
    let ⟨b, u, hw⟩ := slab_cover w
    hw ▸ (mark false b 1 u).trans ((times b u).trans (mark true b 0 u).symm)
  let H := stack F htime
  let B (b) := stack (fun i => G i b) (times b)
  have restrict (b) : H.pullback (familySlab b) = B b :=
    stack_pullback F htime (slab b) _ (times b) fun i => sewLifts_restrict (G i) (meridians i) b
  have equivAt (b t u) : H.readingAt (t, slab b u) = (B b).readingAt (t, u) :=
    congrArg (fun D => LiftedGerm.readingAt D (t, u)) (restrict b)
  have matchAt (t : I) (x : X) {s u : I} (eqn : slab false (s, x) = slab true (u, x)) :
      (B false).readingAt (t, s, x) = (B true).readingAt (t, u, x) :=
    (equivAt false t _).symm.trans ((congrArg (fun v => H.readingAt (t, v)) eqn).trans
      (equivAt true t _))
  have hseam : MatchMeridians B :=
    ⟨fun t x => matchAt t x (slab_overlap.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩),
    fun t x => matchAt t x (slab_overlap.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
  ⟨htime, hseam, (existsUnique_sewLifts B hseam).unique restrict (sewLifts_restrict B hseam)⟩

end ExoticS4.Annular.MeridionalCut
