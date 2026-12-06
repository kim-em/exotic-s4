/-
The relative two-sided bar comparison for a product-collared cut in a face.
-/
module

public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Strict.RelativeCategory

/-!
# Marked relative excision

The geometric cut determines the two banks, the joining band, and all endpoint
configurations. These are the inputs to the length-zero formula and the relative
dg category of F l.254–266. The strict model keeps the signed shuffle on every bar
length. Its construction from the planar and spatial disk operations is a separate
geometric obligation.
-/

@[expose] public section

namespace ExoticS4

open DGCat Strict
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}

/-- The band and both bank actions for a collared cut, with their admissible
framed lifted profiles and generating tangles (F l.254–266). -/
structure MarkedBanks (k : Type) [Field k] (T : ThomModel) (C : S.ProductCollar) where
  /-- The band bicategory of the joining surface. -/
  bands : DGBicat k
  /-- The selected admissible configurations, with their geometry and complete lifts. -/
  profile : bands.Conf ↪ S.LiftedEndpoints T
  /-- The empty configuration of the band bicategory. -/
  vacuumProfile : bands.Conf
  vacuumProfile_eq : profile vacuumProfile = Cut.Seam.LiftedEndpoints.empty S T
  /-- The object assigned to a tangle on the joining strip. -/
  bandObj : ∀ p q : bands.Conf, C.BandTangle (profile p) (profile q) → (bands.Cat p q).Obj
  band_generate : ∀ p q, (bands.Cat p q).Generates (Set.range (bandObj p q))
  /-- The unit reads the product tangle with the fixed endpoint lift. -/
  band_unit : ∀ (p : bands.Conf) (b : C.BandTangle (profile p) (profile p)),
    b.IsProduct → bandObj p p b = bands.idObj p
  /-- Reading two ordered substrips agrees with horizontal dg stacking. -/
  band_stack : ∀ {p q r : bands.Conf} {a : C.BandTangle (profile p) (profile q)}
      {b : C.BandTangle (profile q) (profile r)} {ab : C.BandTangle (profile p) (profile r)},
      C.Stacks a b ab → bands.mulObj (bandObj p q a) (bandObj q r b) = bandObj p r ab
  /-- The right action on the negative bank. -/
  negative : bands.RightFamily
  /-- The left action on the positive bank in the common height order. -/
  positive : bands.LeftFamily
  /-- The object of a tangle on the negative bank. -/
  negObj : ∀ p : bands.Conf,
    S.PieceTangle .neg (profile p) → (negative.Cat p).Obj
  /-- The object of a tangle on the positive bank. -/
  posObj : ∀ p : bands.Conf,
    S.PieceTangle .pos (profile p) → (positive.Cat p).Obj
  neg_generate : ∀ p, (negative.Cat p).Generates (Set.range (negObj p))
  pos_generate : ∀ p, (positive.Cat p).Generates (Set.range (posObj p))

/-- Excision for the marked banks with values in the specified face (F l.254–266). -/
structure MarkedExcision (F : FaceTheory k o cut T) (C : S.ProductCollar)
    extends MarkedBanks k T C where
  /-- The comparison out of the signed relative category of the two banks. -/
  compare : DGFunctor (bands.relTensor negative positive) F.C
  compare_ff : compare.IsQuasiFullyFaithful
  /-- Its value on a transverse tangle read in the actual collar and both banks. -/
  compare_obj : ∀ (t : F.Link) (p : bands.Conf)
      (x : S.PieceTangle .neg (profile p)) (y : S.PieceTangle .pos (profile p)),
      C.Reading t (profile p) x y → compare.obj ⟨p, negObj p x, posObj p y⟩ = F.obj t

namespace MarkedExcision

variable {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)

/-- If the actual tangle crosses the joining strip, its length-zero reading
must use a different profile from the vacuum, already before localization
(F l.254–266, l.3180–3193, X l.7624–7628). -/
theorem profile_ne_vacuum_of_crossing {t : F.Link} {p : E.bands.Conf}
    {neg : S.PieceTangle .neg (E.profile p)} {pos : S.PieceTangle .pos (E.profile p)}
    (h : C.Reading t (E.profile p) neg pos) {z : S.carrier × Set.Icc (-C.width) C.width}
    (hz : C.placeBand z ∈ t.surface.carrier) : p ≠ E.vacuumProfile :=
  fun eq => by
    simpa only [eq, E.vacuumProfile_eq, Cut.Seam.LiftedEndpoints.empty,
      Finset.not_nonempty_empty] using Cut.Seam.ProductCollar.Reading.nonempty_profile C h z hz

/-- Insert a pair of bank arrows at the object of their common lifted band
(F l.254–266). The summand is fixed by the actual band, including its lift. -/
noncomputable def insert {x y : (E.bands.relTensor E.negative E.positive).Obj}
    (a : C.BandTangle (E.profile x.1) (E.profile y.1)) :
    GComplex.Hom
      (((E.negative.homModule x.2.1 y.2.1).obj (E.bandObj _ _ a)).tensor
        ((E.positive.homModule x.2.2 y.2.2).obj (E.bandObj _ _ a)))
      (F.C.Hom (E.compare.obj x) (E.compare.obj y)) :=
  (E.compare.map x y).comp
    (E.bands.relTensorInsert E.negative E.positive x y (E.bandObj _ _ a))

/-- At length zero, two homogeneous pairs compose at the band read in the
two ordered substrips. The coefficient is the Koszul sign of the two-sided
bar shuffle (F l.263–266, 562–576, 827–855). -/
theorem insert_stack {x y z : (E.bands.relTensor E.negative E.positive).Obj}
    {a : C.BandTangle (E.profile x.1) (E.profile y.1)}
    {b : C.BandTangle (E.profile y.1) (E.profile z.1)}
    {ab : C.BandTangle (E.profile x.1) (E.profile z.1)} (h : C.Stacks a b ab) :
    let A := E.bandObj _ _ a
    let B := E.bandObj _ _ b
    E.bands.mulObj A B = E.bandObj _ _ ab ∧
    ∀ {m : ((E.negative.homModule x.2.1 y.2.1).obj A).V}
      {u : ((E.positive.homModule x.2.2 y.2.2).obj A).V}
      {n : ((E.negative.homModule y.2.1 z.2.1).obj B).V}
      {v : ((E.positive.homModule y.2.2 z.2.2).obj B).V}
      {hm qm hu qu hn qn hv qv : ℤ},
      m ∈ ((E.negative.homModule x.2.1 y.2.1).obj A).deg hm qm →
      u ∈ ((E.positive.homModule x.2.2 y.2.2).obj A).deg hu qu →
      n ∈ ((E.negative.homModule y.2.1 z.2.1).obj B).deg hn qn →
      v ∈ ((E.positive.homModule y.2.2 z.2.2).obj B).deg hv qv →
      (F.C.comp (E.compare.obj x) (E.compare.obj y) (E.compare.obj z)).f
          ((E.insert (x := y) (y := z) b).f (n ⊗ₜ[k] v) ⊗ₜ[k]
            (E.insert (x := x) (y := y) a).f (m ⊗ₜ[k] u)) =
        (Int.negOnePow ((hn + hv) * (hm + hu) + hu * hn) : ℤ) •
          (E.compare.map x z).f
            ((E.bands.relTensorInsert E.negative E.positive x z (E.bands.mulObj A B)).f
              ((E.negative.composeCoefficients x.2.1 y.2.1 z.2.1 A B).f (m ⊗ₜ[k] n) ⊗ₜ[k]
                (E.positive.composeCoefficients x.2.2 y.2.2 z.2.2 A B).f (u ⊗ₜ[k] v))) := by
  exact ⟨E.band_stack h, fun {m u n v hm qm hu qu hn qn hv qv} hm' hu' hn' hv' =>
    (E.compare.map_comp x y z _ _).symm.trans <|
      (congrArg (E.compare.map x z).f
        (E.bands.relTensorComp_insert E.negative E.positive x y z _ _
          hm' hu' hn' hv')).trans (map_zsmul (E.compare.map x z).f _ _)⟩

/-- Read the empty generator on the negative bank at its specified vacuum profile
(F l.254–262, 607–609). -/
def vacuumNeg : S.PieceTangle .neg (E.profile E.vacuumProfile) :=
  E.vacuumProfile_eq.symm ▸ Cut.Seam.PieceTangle.empty S .neg T

/-- Read the empty generator on the positive bank at its specified vacuum profile
(F l.254–262, 607–609). -/
def vacuumPos : S.PieceTangle .pos (E.profile E.vacuumProfile) :=
  E.vacuumProfile_eq.symm ▸ Cut.Seam.PieceTangle.empty S .pos T

/-- The actual cut presentation of the vacuum in the relative category
(F l.254–262, 607–609). -/
def vacuum : (E.bands.relTensor E.negative E.positive).Obj :=
  ⟨E.vacuumProfile, E.negObj _ E.vacuumNeg, E.posObj _ E.vacuumPos⟩

/-- The comparison takes the collared empty tangle to the face vacuum
(F l.254–262, 607–609). -/
theorem compare_vacuum : E.compare.obj E.vacuum = F.vacObj := by
  exact E.compare_obj _ _ _ _ <|
    (fun (p : S.LiftedEndpoints T) (h : p = Cut.Seam.LiftedEndpoints.empty S T) =>
      show C.Reading F.vac p (h.symm ▸ Cut.Seam.PieceTangle.empty S .neg T)
          (h.symm ▸ Cut.Seam.PieceTangle.empty S .pos T) from
        match h.symm with | rfl => C.empty_reading T) _ E.vacuumProfile_eq

/-- The comparison preserves the length-zero unit of the marked vacuum
(F l.569–572, 607–609). -/
theorem compare_vacuum_id :
    (F.C.castHom E.compare_vacuum E.compare_vacuum).f
      ((E.compare.map E.vacuum E.vacuum).f
        (E.bands.relTensorUnit E.negative E.positive E.vacuum)) = F.C.id F.vacObj := by
  rw [show E.bands.relTensorUnit E.negative E.positive E.vacuum =
    (E.bands.relTensor E.negative E.positive).id E.vacuum from rfl,
    E.compare.map_id, castHom_id_obj]

end MarkedExcision

end ExoticS4
