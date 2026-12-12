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
theorem continuous_of_compact_restrictions {ι B W Z : Type} {U : ι → Type} [Finite ι]
    [TopologicalSpace B] [∀ i, TopologicalSpace (U i)] [∀ i, CompactSpace (U i)]
    [TopologicalSpace W] [T2Space W] [TopologicalSpace Z]
    (e : ∀ i, C(U i, W)) (cover : ∀ w, ∃ i u, e i u = w) (f : B → C(W, Z))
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

section Cover

variable {ι W : Type} {U : ι → Type} [Finite ι]
  [∀ i, TopologicalSpace (U i)] [∀ i, CompactSpace (U i)] [TopologicalSpace W] [T2Space W]
  (T : ThomModel) (S : SurfaceData W)
  (e : ∀ i, C(U i, W))

/-- Prescribe the complete lift on each piece of a cut movie. At a common
point all pieces retain the same normal equation, collapse and path (F 223–236). -/
abbrev CoverLifts :=
  {L : ∀ i, FramedLift T (S.pullback (e i)) // ∀ i j u v, e i u = e j v →
    (LiftedGerm.mk _ (L i)).readingAt u = (LiftedGerm.mk _ (L j)).readingAt v}

private def restrictCover (L : FramedLift T S) : CoverLifts T S e :=
  ⟨fun i => L.pullback (e i), fun _ _ _ _ h => congrArg (LiftedGerm.mk S L).readingAt h⟩

variable (cover : ∀ w, ∃ i u, e i u = w)

include cover in
omit [Finite ι] [∀ i, CompactSpace (U i)] [T2Space W] in
private theorem cover_ext {P : W → Prop} (h : ∀ i u, P (e i u)) (w : W) : P w :=
  let ⟨i, u, hu⟩ := cover w
  hu ▸ h i u

include cover in
private theorem restrictCover_bijective : Function.Bijective (restrictCover T S e) := by
  constructor
  · intro L M eqn
    exact (LiftedGerm.mk.inj (LiftedGerm.ext_reading (G := ⟨S, L⟩) (H := ⟨S, M⟩)
      (cover_ext e cover fun i u => congrArg
        (fun v : CoverLifts T S e => (LiftedGerm.mk _ (v.val i)).readingAt u) eqn))).2.eq
  · intro L
    let G (i) : LiftedGerm T (U i) := ⟨_, L.val i⟩
    obtain ⟨⟨S', H⟩, hH, _⟩ :=
      LiftedGerm.existsUnique_sew e (quotient_of_finite_cover e cover) G L.property
    have hs (i) : S'.pullback (e i) = S.pullback (e i) := congrArg LiftedGerm.surface (hH i)
    have eqn : S' = S := by
      cases S' with | mk K f =>
        cases S with | mk J g =>
          exact congrArg₂ SurfaceData.mk
            (Set.ext (cover_ext e cover fun i u =>
              Set.ext_iff.mp (congrArg SurfaceData.carrier (hs i)) u))
            (funext (cover_ext e cover fun i u => congrFun (congrArg SurfaceData.f (hs i)) u))
    subst S'
    exact ⟨H, Subtype.ext (funext fun i => (LiftedGerm.mk.inj (hH i)).2.eq)⟩

/-- Simultaneous restriction and sewing for a finite compact movie cover
are continuous inverses on the full spaces of lifts (F 223–236, 427–435). -/
def coverLiftHomeomorph (cover : ∀ w, ∃ i u, e i u = w) : FramedLift T S ≃ₜ CoverLifts T S e :=
  let E := Equiv.ofBijective _ (restrictCover_bijective T S e cover)
  have read (L : CoverLifts T S e) (i : ι) : (E.symm L).pullback (e i) = L.val i :=
    congrArg (fun v : CoverLifts T S e => v.val i) (E.apply_symm_apply L)
  have coord (i : ι) : Continuous (fun L : CoverLifts T S e => L.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  let ep (i) := (ContinuousMap.id I).prodMap (e i)
  have pc (w : I × W) : ∃ i u, ep i u = w :=
    let ⟨i, u, hu⟩ := cover w.2
    ⟨i, (w.1, u), Prod.ext rfl hu⟩
  { toEquiv := E
    continuous_toFun := (continuous_pi fun i =>
      FramedLift.continuous_pullback (T := T) (S := S) (e i)).subtype_mk _
    continuous_invFun := continuous_induced_rng.mpr
      ((continuous_of_compact_restrictions e cover (fun L => (E.symm L).collapse) fun i =>
        (FramedLift.continuous_collapse.comp (coord i)).congr fun L =>
          (congrArg FramedLift.collapse (read L i)).symm).prodMk
        (continuous_of_compact_restrictions ep pc (fun L => (E.symm L).path.toContinuousMap)
          fun i => (FramedLift.continuous_path.comp (coord i)).congr fun L =>
            (congrArg (fun v => v.path.toContinuousMap) (read L i)).symm)) }

/-- Recover any one of the locally prescribed Thom paths after sewing the
complete cover (F 223–236, 427–435). -/
theorem coverLiftHomeomorph_symm_restrict (L : CoverLifts T S e) (i : ι) :
    ((coverLiftHomeomorph T S e cover).symm L).pullback (e i) = L.val i :=
  congrArg (fun v : CoverLifts T S e => v.val i)
    ((coverLiftHomeomorph T S e cover).apply_symm_apply L)

end Cover

variable {A X : Type} [TopologicalSpace A] [TopologicalSpace X] [CompactSpace A] [T2Space A]
  [CompactSpace X] [T2Space X] (T : ThomModel) (S : SurfaceData (A × (Circle × X)))

/-- Independent lifts of the two restrictions of one fixed normal equation.
Only the two meridional evaluations are matched (F 223–228, 427–438). -/
abbrev MatchedLifts := {L : ∀ b, FramedLift T (S.pullback (familySlab b)) //
  MatchMeridians (fun b => LiftedGerm.mk _ (L b))}

/-- Cutting and sewing are continuous inverses on the complete marked lift
spaces of a fixed movie (F 223–228, 427–438). -/
def liftHomeomorph : FramedLift T S ≃ₜ MatchedLifts T S :=
  have cover (w : A × (Circle × X)) : ∃ b u, familySlab b u = w :=
    let ⟨b, u, hu⟩ := slab_cover w.2
    ⟨b, (w.1, u), Prod.ext rfl hu⟩
  (coverLiftHomeomorph T S familySlab cover).trans
    { toFun := fun L => ⟨L.val, (matchMeridians_iff_overlap _).mpr L.property⟩
      invFun := fun L => ⟨L.val, (matchMeridians_iff_overlap _).mp L.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _
      continuous_invFun := continuous_subtypeVal.subtype_mk _ }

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
