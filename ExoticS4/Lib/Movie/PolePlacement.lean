/-
Transport of an actual spherical link along a specified pole-chart path (F l.585–598).
-/
module

public import ExoticS4.Lib.Movie.LinkPole
public import ExoticS4.Lib.Movie.FramedSpatialTransport
public import TauCeti.Geometry.Manifold.Orientation.Sphere.Basic

/-!
# Moving the stereographic coordinates

A specified motion of the sphere moves a stereographic chart together with its
pole. If the moving pole avoids the link throughout a parameter interval, the
link has a smooth embedded trace with its original ordered normal equation.
The construction uses the motion of the whole chart. The path of pole points
alone does not specify a motion of axes.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function Filter TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The coordinate path is an actual smooth family of sphere diffeomorphisms.
The fixed reference stereographic chart is carried through this family, with
its original choice of axes. F l.585–598. -/
structure PolePlacement (S : TopologicalSpace.Opens ℝ) where
  /-- Forward and inverse coordinate motions are jointly smooth in the parameter. -/
  motion : (S × Sphere) ≃ₘ⟮(𝓘(ℝ, ℝ).prod (𝓡 3)), (𝓘(ℝ, ℝ).prod (𝓡 3))⟯ (S × Sphere)
  /-- The motion preserves the family parameter. -/
  fst_motion : ∀ p, (motion p).1 = p.1

namespace PolePlacement

variable {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S)

@[simp] theorem fst_motion_symm (x : S × Sphere) : (A.motion.symm x).1 = x.1 :=
  (A.fst_motion (A.motion.symm x)).symm.trans (congrArg Prod.fst (A.motion.apply_symm_apply x))

/-- A specified smooth path of linear isometries supplies a pole-chart path.
This includes the rotations used for aligning the reading axes (F l.596–598). -/
def ofLinearIsometries (S : TopologicalSpace.Opens ℝ) (R : ℝ → E4 ≃ₗᵢ[ℝ] E4)
    (hR : ContDiff ℝ ∞ (fun z : ℝ × E4 => R z.1 z.2)) : PolePlacement S where
  motion :=
    { toFun := fun z => (z.1, (R z.1).unitSphereEquiv z.2)
      invFun := fun z => (z.1, (R z.1).symm.unitSphereEquiv z.2)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (by simp))
      right_inv := fun z => Prod.ext rfl (Subtype.ext (by simp))
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_unitSphereEquiv_apply hR
          (contMDiff_subtypeVal.comp contMDiff_fst) contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        (contMDiff_unitSphereEquiv_apply (R := fun t => (R t).symm)
          hR.linearIsometryEquiv_symm_apply
          (contMDiff_subtypeVal.comp contMDiff_fst) contMDiff_snd) }
  fst_motion _ := rfl

/-- Positive rotations used for moving a reading chart preserve its outward
sphere orientation (F l.585–598). -/
theorem ofLinearIsometries_preserves_orientation (R : ℝ → E4 ≃ₗᵢ[ℝ] E4)
    (hR : ContDiff ℝ ∞ (fun z : ℝ × E4 => R z.1 z.2))
    (t : S) (hpos : 0 < LinearMap.det (R t).toLinearEquiv.toLinearMap) (x : Sphere) :
    let o := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
    Manifold.Orientation.IsOrientationPreservingAt o o
      (fun y => ((ofLinearIsometries S R hR).motion (t, y)).2) x :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.isOrientationPreservingAt_unitSphereEquiv
    hpos x

/-- The point at infinity in the transported coordinates (F l.590–591). -/
def pole (p : Sphere) (t : S) : Sphere := (A.motion (t, p)).2

/-- The transported inverse stereographic chart, valued in the original sphere. -/
def lift (p : Sphere) (x : S × E3) : Sphere :=
  (A.motion (x.1, (stereographic' 3 p).symm x.2)).2

/-- This projection is used on the complement of the moving pole. -/
def project (p : Sphere) (x : S × Sphere) : E3 :=
  stereographic' 3 p (A.motion.symm x).2

/-- The domain of the moving chart is precisely the complement of its pole. -/
theorem mem_source_iff (p : Sphere) (x : S × Sphere) :
    (A.motion.symm x).2 ∈ (stereographic' 3 p).source ↔ x.2 ≠ A.pole p x.1 := by
  simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
  exact not_congr ⟨fun h =>
    congrArg Prod.snd ((A.motion.apply_symm_apply x).symm.trans
      (congrArg A.motion (Prod.ext (A.fst_motion_symm x) h))),
    fun h =>
      let heq : x = A.motion (x.1, p) := Prod.ext (A.fst_motion (x.1, p)).symm h
      (congrArg (fun y => (A.motion.symm y).2) heq).trans
        (congrArg Prod.snd (A.motion.symm_apply_apply (x.1, p)))⟩

/-- The moving projection lifts to the same original sphere point. -/
theorem lift_project (p : Sphere) (x : S × Sphere) (hx : x.2 ≠ A.pole p x.1) :
    A.lift p (x.1, A.project p x) = x.2 := by
  unfold lift project
  rw [(stereographic' 3 p).left_inv ((A.mem_source_iff p x).mpr hx)]
  have htime : (x.1, (A.motion.symm x).2) = A.motion.symm x :=
    Prod.ext (A.fst_motion_symm x).symm rfl
  exact congrArg Prod.snd ((congrArg A.motion htime).trans (A.motion.apply_symm_apply x))

/-- The moving coordinate lift is jointly smooth, with the actual sphere as target. -/
theorem contMDiff_lift (p : Sphere) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ (A.lift p) :=
  contMDiff_snd.comp (A.motion.contMDiff.comp
    (contMDiff_fst.prodMk ((isSmoothEmbedding_stereographic'_symm p).contMDiff.comp contMDiff_snd)))

/-- Stereographic projection varies smoothly wherever the chosen pole is absent. -/
theorem contMDiffAt_project (p : Sphere) (x : S × Sphere) (hx : x.2 ≠ A.pole p x.1) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ (A.project p) x :=
  ((contMDiffOn_of_mem_maximalAtlas (stereographic'_mem_maximalAtlas p)).contMDiffAt
    ((stereographic' 3 p).open_source.mem_nhds ((A.mem_source_iff p x).mpr hx))).comp x
      (contMDiff_snd.comp A.motion.symm.contMDiff).contMDiffAt

/-- The spacetime complement of the path of poles (F l.590–598, MWW §4.2). -/
def poleComplement (p : Sphere) : TopologicalSpace.Opens (S × Sphere) :=
  ⟨{z | z.2 ≠ A.pole p z.1},
    isOpen_ne_fun continuous_snd
      (continuous_snd.comp (A.motion.continuous.comp (continuous_fst.prodMk continuous_const)))⟩

private theorem motion_lift_pair (p : Sphere) (x : S × E3) :
    A.motion (x.1, (stereographic' 3 p).symm x.2) = (x.1, A.lift p x) :=
  Prod.ext (A.fst_motion _) rfl

/-- Inverse stereographic projection stays in the moving pole complement. -/
theorem lift_mem_poleComplement (p : Sphere) (x : S × E3) :
    (x.1, A.lift p x) ∈ A.poleComplement p := by
  have h : A.motion.symm (x.1, A.lift p x) = (x.1, (stereographic' 3 p).symm x.2) :=
    (congrArg A.motion.symm (A.motion_lift_pair p x).symm).trans
      (A.motion.symm_apply_apply _)
  apply (A.mem_source_iff p (x.1, A.lift p x)).mp
  rw [h]
  exact (stereographic' 3 p).map_target (by simp)

/-- Projecting a lifted point recovers the complete Euclidean coordinates. -/
theorem project_lift (p : Sphere) (x : S × E3) :
    A.project p (x.1, A.lift p x) = x.2 := by
  unfold project
  rw [← A.motion_lift_pair p x, A.motion.symm_apply_apply]
  exact (stereographic' 3 p).right_inv (by simp)

/-- The actual moving stereographic trivialization of the spacetime complement
of the given pole path, preserving time (F l.590–598, MWW §4.2). -/
def puncturedDiffeomorph (p : Sphere) :
    (S × E3) ≃ₘ⟮((𝓘(ℝ, ℝ)).prod (𝓡 3)), ((𝓘(ℝ, ℝ)).prod (𝓡 3))⟯ A.poleComplement p where
  toFun x := ⟨(x.1, A.lift p x), A.lift_mem_poleComplement p x⟩
  invFun z := (z.val.1, A.project p z.val)
  left_inv x := Prod.ext rfl (A.project_lift p x)
  right_inv z := Subtype.ext (Prod.ext rfl (A.lift_project p z.val z.property))
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (A.poleComplement p) _).mp
      (contMDiff_fst.prodMk (A.contMDiff_lift p))
  contMDiff_invFun :=
    (contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      (fun z => (A.contMDiffAt_project p z.val z.property).comp z
        (f := Subtype.val) contMDiff_subtypeVal.contMDiffAt)

/-- Smooth embedding of the whole projected trace when the moving pole misses it.
The sphere tracks used here carry the original link parametrization. -/
theorem isSmoothEmbedding_project_trace {B : Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {HB : Type*}
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ E HB} [IB.Boundaryless]
    [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {k : B → Sphere} (hk : Manifold.IsSmoothEmbedding IB (𝓡 3) ∞ k)
    (p : Sphere) (hAvoid : ∀ t x, k x ≠ A.pole p t) :
    Manifold.IsSmoothEmbedding ((𝓘(ℝ, ℝ)).prod IB) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      (fun x : S × B => (x.1, A.project p (x.1, k x.2))) :=
  (A.puncturedDiffeomorph p).symm.isSmoothEmbedding_comp (by simp)
    ((Manifold.IsSmoothEmbedding.id.prodMap hk).codRestrict _
      (fun x => hAvoid x.1 x.2))

/-- In the moving chart the ordered normal equation is the original sphere
equation pulled back through the chosen lift. -/
def equation (L : FramedLink) (p : Sphere) (x : S × E3) : E2 :=
  L.f (A.lift p x)

/-- Smoothness of the original germ pulls back to the moving chart. -/
theorem contMDiffAt_equation (L : FramedLink) (p : Sphere) (x : S × E3)
    (hx : (A.lift p x : E4) ∈ L.cone) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) ∞ (A.equation L p) x :=
  ((L.smooth.self_of_nhdsSet _ hx).contMDiffAt.comp x
    (contMDiff_coe_sphere.comp (A.contMDiff_lift p)).contMDiffAt)

/-- The moving chart reads the same submersion on the link. Use a fixed
pole-free chart as the test for surjectivity of the ordered normal map. -/
theorem isRegularPoint_equation {L : FramedLink} (p₀ : LinkPole L) (p : Sphere)
    (t : S) (x : p₀.support) (hx : (stereographic' 3 p₀.point).symm x.val ≠ A.pole p t) :
    IsRegularPoint ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) (A.equation L p)
      (t, A.project p (t, (stereographic' 3 p₀.point).symm x.val)) := by
  let R : E3 → Sphere := (stereographic' 3 p₀.point).symm
  let G : E3 → S × E3 := fun y => (t, A.project p (t, R y))
  have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ R :=
    (isSmoothEmbedding_stereographic'_symm p₀.point).contMDiff
  have hRpair : ContMDiffAt (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      (fun y : E3 => (t, R y)) x :=
    contMDiffAt_const.prodMk hR.contMDiffAt
  have hG : ContMDiffAt (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ G x :=
    contMDiffAt_const.prodMk ((A.contMDiffAt_project p (t, R x) hx).comp
      (f := fun y : E3 => (t, R y)) x.val hRpair)
  have hlift : A.lift p (G x) = R x := A.lift_project p (t, R x) hx
  have hN : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) ∞ (A.equation L p) (G x) :=
    A.contMDiffAt_equation L p _ (by rw [hlift]; exact x.property.1)
  have hnear : ∀ᶠ y in 𝓝 x.val, R y ≠ A.pole p t :=
    (isOpen_ne_fun hR.continuous continuous_const).mem_nhds hx
  have heq : A.equation L p ∘ G =ᶠ[𝓝 x.val] p₀.equation :=
    hnear.mono fun y hy => congrArg (fun z : Sphere => L.f z) (A.lift_project p (t, R y) hy)
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, E2))
  rw [mfderiv_comp _ (hN.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))] at hd
  have hbase : IsRegularPoint (𝓡 3) 𝓘(ℝ, E2) p₀.equation x :=
    isRegularPoint_iff_surjective_fderiv.mpr (p₀.surjective_fderiv_equation x.property)
  have hcomp : Surjective ((mfderiv ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2)
      (A.equation L p) (G x)).comp (mfderiv (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) G x)) := by
    rw [hd]
    exact (tangentSpaceCast _ _ _).surjective.comp (isRegularPoint_iff.mp hbase)
  change IsRegularPoint ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) (A.equation L p) (G x)
  exact isRegularPoint_iff.mpr (Function.Surjective.of_comp
    (g := mfderiv (𝓡 3) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) G x) hcomp)

/-- The original sphere point of the link carried by the reference chart. -/
def spherePoint {L : FramedLink} (p₀ : LinkPole L) (x : p₀.support) : Sphere :=
  (stereographic' 3 p₀.point).symm x.val

/-- An actual framed link transported through a pole-free path has a compactly
supported spatial realization in the moving coordinates (F l.585–598). With
the whole chart prescribed, GM.2 transport applies to the original defining
map on a neighbourhood of the closed band. The exterior C is fixed. -/
theorem exists_framedTransport {L : FramedLink} (p₀ : LinkPole L) (p : Sphere)
    {l a b r : ℝ} (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hAvoid : ∀ t x, spherePoint p₀ x ≠ A.pole p t)
    {C : Set E3} (hC : IsClosed C)
    (hExterior : ∀ (t : S) x, A.project p (t, spherePoint p₀ x) ∉ C) :
    ∃ P : SpatialTransport E3 a C,
      (∀ t : S, (t : ℝ) ∈ Icc a b → ∀ x,
        P.motion t (A.project p (⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩, spherePoint p₀ x)) =
          A.project p (t, spherePoint p₀ x)) ∧
      ∀ᶠ z in 𝓝ˢ
        ({t : S | (t : ℝ) ∈ Icc a b} ×ˢ
          range (fun x => A.project p (⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩, spherePoint p₀ x))),
        A.equation L p (z.1, P.motion z.1 z.2) =
          A.equation L p (⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩, z.2) := by
  classical
  let aS : S := ⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩
  rcases isEmpty_or_nonempty p₀.support with hEmpty | hNonempty
  · let := hEmpty
    refine ⟨{
      motion := fun _ => Diffeomorph.refl _ _ _
      smooth := contMDiff_snd
      smooth_symm := contMDiff_snd
      at_base := fun _ => rfl
      support := ∅
      compact := isCompact_empty
      outside := fun _ _ _ => rfl
      fixed := fun _ _ _ => rfl }, fun _ _ x => isEmptyElim x, ?_⟩
    simp only [Set.range_eq_empty, Set.prod_empty, nhdsSet_empty, Filter.eventually_bot]
  · let := hNonempty
    let := p₀.chartedSpace
    let := p₀.isManifold
    let q : ℝ × p₀.support → E3 := fun z =>
      if hz : z.1 ∈ S then A.project p (⟨z.1, hz⟩, spherePoint p₀ z.2) else 0
    let N : ℝ × E3 → E2 := fun z =>
      if hz : z.1 ∈ S then A.equation L p (⟨z.1, hz⟩, z.2) else 0
    have hq (t : S) (x : p₀.support) : q (t, x) = A.project p (t, spherePoint p₀ x) :=
      dite_eq_left t.property
    have hN : (fun z : S × E3 => N (z.1, z.2)) = A.equation L p :=
      funext fun z => dite_eq_left z.1.property
    have hFrame : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓡 3) ∞ (spherePoint p₀) :=
      by
        let U : TopologicalSpace.Opens Sphere := ⟨{p₀.point}ᶜ, isOpen_compl_singleton⟩
        have hD := (stereographicDiffeomorph (n := 3) p₀.point).symm.isSmoothEmbedding_comp
          (by simp) p₀.isSmoothEmbedding
        have hIncl := (isSmoothEmbedding_subtypeVal_comp_iff (U := U)).mpr hD
        have heq : Subtype.val ∘ (stereographicDiffeomorph (n := 3) p₀.point).symm ∘
            (Subtype.val : p₀.support → E3) = spherePoint p₀ :=
          funext fun x => coe_stereographicDiffeomorph_symm_apply p₀.point x.val
        exact heq ▸ hIncl
    have hgraph : Manifold.IsSmoothEmbedding ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ))
        ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ (fun z : S × p₀.support => (z.1, q (z.1, z.2))) := by
      simpa only [hq] using A.isSmoothEmbedding_project_trace hFrame p hAvoid
    obtain ⟨W, hW, hCone, hSmooth⟩ := eventually_nhdsSet_iff_exists.mp L.smooth
    let O : Set (S × E3) := {z | (A.lift p z : E4) ∈ W ∧ z.2 ∉ C}
    have hLift : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 4) ∞
        (fun z => (A.lift p z : E4)) :=
      contMDiff_coe_sphere.comp (A.contMDiff_lift p)
    have hO : IsOpen O :=
      (hW.preimage hLift.continuous).inter (hC.isOpen_compl.preimage continuous_snd)
    have hlift (t : S) (x : p₀.support) :
        A.lift p (t, q (t, x)) = spherePoint p₀ x :=
      (congrArg (fun y => A.lift p (t, y)) (hq t x)).trans
        (A.lift_project p (t, spherePoint p₀ x) (hAvoid t x))
    have hqO (z : S × p₀.support) : (z.1, q (z.1, z.2)) ∈ O :=
      ⟨by rw [hlift]; exact hCone z.2.property.1, (hq z.1 z.2).symm ▸ hExterior z.1 z.2⟩
    have hNs : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2) ∞
        (fun z : S × E3 => N (z.1, z.2)) O := by
      rw [hN]
      exact fun z hz => ((hSmooth _ hz.1).contMDiffAt.comp z hLift.contMDiffAt).contMDiffWithinAt
    have hzero (z : S × p₀.support) : N (z.1, q (z.1, z.2)) = 0 := by
      rw [congrFun hN (z.1, q (z.1, z.2)), equation, hlift]
      exact L.f_eq_zero _ z.2.property.1
    have hreg (z : S × p₀.support) :
        IsRegularPoint ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E2)
          (fun y : S × E3 => N (y.1, y.2)) (z.1, q (z.1, z.2)) := by
      rw [hN, hq]
      exact A.isRegularPoint_equation p₀ p z.1 z.2 (hAvoid z.1 z.2)
    obtain ⟨P, hPath, hGerm⟩ := exists_framedSpatialTransport hla hab hbr hS hgraph hO hqO
      hNs hzero hreg (by simp) hC (fun _ hz => hz.2)
    have hbase (x : p₀.support) : q (a, x) = A.project p (aS, spherePoint p₀ x) :=
      hq aS x
    refine ⟨P, fun t ht x => by simpa only [hbase, hq] using hPath t ht x, ?_⟩
    have htend : Tendsto (fun z : S × E3 => ((z.1 : ℝ), z.2))
        (𝓝ˢ ({t : S | (t : ℝ) ∈ Icc a b} ×ˢ range (fun x => A.project p (aS, spherePoint p₀ x))))
        (𝓝ˢ (Icc a b ×ˢ range fun x => q (a, x))) :=
      (continuous_subtypeVal.prodMap continuous_id).tendsto_nhdsSet
        (fun z hz => ⟨hz.1, by simpa only [Prod.map_snd, id_eq, hbase] using hz.2⟩)
    exact (htend.eventually hGerm).mono fun z hz =>
      (congrFun hN (z.1, P.motion z.1 z.2)).symm.trans (hz.trans (congrFun hN (aS, z.2)))

end PolePlacement

end ExoticS4.Movie
