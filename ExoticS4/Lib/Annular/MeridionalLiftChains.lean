module

public import ExoticS4.Lib.Annular.MeridionalLiftSewing
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Singular chains on the markings of a fixed meridional movie

Fix the surface and its normal equation on the actual solid torus movie.
Its space of Thom lifts has the compact-open topology on the collapse and
the entire nullhomotopy. Cutting at the two meridians identifies this space
homeomorphically with pairs of local lifts matching at the two disks
(F 220–228, 427–438). This gives a strict inverse on ordinary singular
chains of the lift space.
-/

public noncomputable section

namespace ExoticS4.FramedLift

open Set Topology
open scoped unitInterval

variable {T : ThomModel} {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
  {S : SurfaceData W}

/-- Compact-open topology for the two varying maps in a lift of a fixed
surface (F 223–228). Their values also determine the normal tube. -/
scoped instance : TopologicalSpace (FramedLift T S) :=
  TopologicalSpace.induced
    (fun L : FramedLift T S => (L.collapse, L.path.toContinuousMap)) inferInstance

theorem continuous_collapse : Continuous (fun L : FramedLift T S => L.collapse) :=
  continuous_fst.comp (continuous_induced_dom (f :=
    fun L : FramedLift T S => (L.collapse, L.path.toContinuousMap)))

theorem continuous_path : Continuous (fun L : FramedLift T S => L.path.toContinuousMap) :=
  continuous_snd.comp (continuous_induced_dom (f :=
    fun L : FramedLift T S => (L.collapse, L.path.toContinuousMap)))

/-- Restriction through a spatial placement retains continuous families of
lifts, including all homotopy parameters (F 223–236). -/
theorem continuous_pullback (e : C(V, W)) :
    Continuous (fun L : FramedLift T S => L.pullback e) :=
  continuous_induced_rng.mpr (((ContinuousMap.continuous_precomp e).comp continuous_collapse).prodMk
    ((ContinuousMap.continuous_precomp ((ContinuousMap.id I).prodMap e)).comp continuous_path))

end ExoticS4.FramedLift

namespace ExoticS4.Annular.MeridionalCut

open Set Topology CategoryTheory
open scoped unitInterval ExoticS4.FramedLift

/-- Compact-open continuity is detected on a finite compact spatial cover
(F 427–435). The parameter space of the maps may be arbitrary. -/
private theorem continuous_of_restrictions {ι B U W Z : Type} [Finite ι] [TopologicalSpace B]
    [TopologicalSpace U] [CompactSpace U] [TopologicalSpace W] [T2Space W] [TopologicalSpace Z]
    (e : ι → C(U, W)) (cover : ∀ w, ∃ i u, e i u = w) (f : B → C(W, Z))
    (h : ∀ i, Continuous (fun b => (f b).comp (e i))) : Continuous f :=
  ContinuousMap.continuous_compactOpen.mpr fun K hK A hA =>
    have eqn : {b | MapsTo (f b) K A} =
        ⋂ i, {b | MapsTo ((f b).comp (e i)) ((e i) ⁻¹' K) A} :=
      Set.ext fun b => ⟨fun hb => mem_iInter.mpr fun _ _ hx => hb hx,
        fun hb w hw =>
          let ⟨i, u, hu⟩ := cover w
          have hm : MapsTo ((f b).comp (e i)) ((e i) ⁻¹' K) A := mem_iInter.mp hb i
          hu ▸ hm (show e i u ∈ K from hu ▸ hw)⟩
    eqn ▸ isOpen_iInter_of_finite fun i => (ContinuousMap.continuous_compactOpen.mp (h i))
      _ ((hK.isClosed.preimage (e i).continuous).isCompact) A hA

variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X] [CompactSpace A] [T2Space A]
  [CompactSpace X] [T2Space X] (T : ThomModel) (S : SurfaceData (A × (Circle × X)))

/-- Independent lifts of the two restrictions of one fixed normal equation.
Only the two meridional readings are matched (F 223–228, 427–438). -/
abbrev MatchedLifts := {L : ∀ b, FramedLift T (S.pullback (familySlab b)) //
  MatchMeridians (fun b => LiftedGerm.mk _ (L b))}

omit [CompactSpace A] [T2Space A] [CompactSpace X] [T2Space X] in
private theorem global_match (H : FramedLift T S) :
    MatchMeridians (fun b => (LiftedGerm.mk S H).pullback (familySlab b)) :=
  have eqn (a : A) (x : X) {s u : I} (h : slab false (s, x) = slab true (u, x)) :=
    congrArg (fun w => (LiftedGerm.mk S H).readingAt (a, w)) h
  ⟨fun a x => eqn a x (slab_overlap.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩),
    fun a x => eqn a x (slab_overlap.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩

private def cutLift (H : FramedLift T S) : MatchedLifts T S :=
  ⟨fun b => H.pullback (familySlab b), global_match T S H⟩

private theorem surjLift : Function.Surjective (cutLift T S) := fun L => by
  let B (b) : LiftedGerm T (A × (I × X)) := ⟨_, L.val b⟩
  obtain ⟨⟨S', H⟩, hH, _⟩ := existsUnique_sewLifts B L.property
  have localS (b) : S'.pullback (familySlab b) = S.pullback (familySlab b) :=
    congrArg LiftedGerm.surface (hH b)
  have cover {P : A × (Circle × X) → Prop} (h : ∀ b u, P (familySlab b u)) : ∀ w, P w :=
    fun w => let ⟨b, u, hu⟩ := slab_cover w.2
             (Prod.ext (by rfl) hu : familySlab b (w.1, u) = w) ▸ h b (w.1, u)
  have he : S' = S := by
    cases S' with | mk K f =>
      cases S with | mk J g =>
        exact congrArg₂ SurfaceData.mk
          (Set.ext (cover fun b u => Set.ext_iff.mp (congrArg SurfaceData.carrier (localS b)) u))
          (funext (cover fun b u => congrFun (congrArg SurfaceData.f (localS b)) u))
  subst S'
  exact ⟨H, Subtype.ext (funext fun b => (LiftedGerm.mk.inj (hH b)).2.eq)⟩

private def liftEquiv : FramedLift T S ≃ MatchedLifts T S :=
  Equiv.ofBijective (cutLift T S) ⟨fun L M h => by
    have e := LiftedGerm.ext_reading (G := ⟨S, L⟩) (H := ⟨S, M⟩) fun w =>
      let ⟨b, u, hu⟩ := slab_cover w.2
      (Prod.ext (by rfl) hu : familySlab b (w.1, u) = w) ▸
        congrArg (fun D => (LiftedGerm.mk _ (D.val b)).readingAt (w.1, u)) h
    exact (LiftedGerm.mk.inj e).2.eq, surjLift T S⟩

/-- Cutting and sewing are continuous inverses on the complete marked lift
spaces of a fixed movie (F 223–228, 427–438). -/
def liftHomeomorph : FramedLift T S ≃ₜ MatchedLifts T S :=
  let E := liftEquiv T S
  have read (L : MatchedLifts T S) (b : Bool) :
      (E.symm L).pullback (familySlab b) = L.val b :=
    congrArg (fun v => v.val b) (E.apply_symm_apply L)
  have coord (b : Bool) : Continuous (fun L : MatchedLifts T S => L.val b) :=
    (continuous_apply b).comp continuous_subtypeVal
  have cover (w : A × (Circle × X)) : ∃ b u, familySlab b u = w :=
    let ⟨b, u, hu⟩ := slab_cover w.2
    ⟨b, (w.1, u), Prod.ext rfl hu⟩
  let ec (b : Bool) := (ContinuousMap.id I).prodMap (familySlab (A := A) (X := X) b)
  have coverP (w : I × (A × (Circle × X))) : ∃ b u, ec b u = w :=
    let ⟨b, u, hu⟩ := cover w.2
    ⟨b, (w.1, u), Prod.ext rfl hu⟩
  { toEquiv := E
    continuous_toFun :=
      (continuous_pi fun b => FramedLift.continuous_pullback (T := T) (S := S)
        (familySlab b)).subtype_mk _
    continuous_invFun := continuous_induced_rng.mpr
      ((continuous_of_restrictions familySlab cover (fun L => (E.symm L).collapse) fun b =>
        (FramedLift.continuous_collapse.comp (coord b)).congr fun L =>
          (congrArg FramedLift.collapse (read L b)).symm).prodMk
        (continuous_of_restrictions ec coverP (fun L => (E.symm L).path.toContinuousMap) fun b =>
          (FramedLift.continuous_path.comp (coord b)).congr fun L =>
            (congrArg (fun v => FramedLift.path v |>.toContinuousMap) (read L b)).symm)) }

/-- The forward map is restriction of the chosen global lift, independently
on the two actual slabs (F 223–228, 427–438). -/
@[simp] theorem liftHomeomorph_apply (L : FramedLift T S) (b : Bool) :
    (liftHomeomorph T S L).val b = L.pullback (familySlab b) := (rfl)

/-- With constant coefficients, restriction is a chain isomorphism from the
space of global markings to the space of matched slab markings. Its inverse
sews every simplex, including positive-dimensional families of lifts
(F 223–228, 427–438). -/
def liftChainIso (k : Type) [CommRing k] :
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    chains.obj (TopCat.of (FramedLift T S)) ≅ chains.obj (TopCat.of (MatchedLifts T S)) :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (liftHomeomorph T S))

end ExoticS4.Annular.MeridionalCut
