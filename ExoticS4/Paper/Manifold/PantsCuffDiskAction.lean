module

public import ExoticS4.Lib.Gl2.Tangle.MatchingDG
public import ExoticS4.Lib.Annular.MeridionalFoamFamilies
public import ExoticS4.Lib.Annular.LiftedBandCorner
public import ExoticS4.Lib.Annular.SignedFillingAction
public import ExoticS4.Lib.Annular.MarkedFootSlide
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BoundaryDots

/-!
# Multiplying two dot movies inside the common cuff aperture

Use the reduced foam Hom of the two-foot matching. Postcomposition acts
on an arbitrary test complex in its original homological degrees. The
quantum-four coefficient of the composite vanishes already on chains,
so the same statement holds along a family of exterior markings.
(F 354–368, 578–586, 1206–1231.)
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.PantsCuffMovie.StrandDisk

open CategoryTheory Gl2 Tangle MatchingModel FoamCat.Reduced
open Annular.MeridionalCut Annular.LiftedBandCorner

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r a : Matching 1)

local notation "arc" => Matching.toArc P k r a
local notation "K" => matchingCx P arc
local notation "A" => homComplex K K

include hT in
/-- Two degree-two normalized movies on one strand have zero composite as
a reduced foam chain. This includes either sign convention for a single
dot (F 1206–1231, 1248–1255). -/
theorem two_movies {f g : (A).V} (hf : f ∈ (A).deg 0 2) (hg : g ∈ (A).deg 0 2) :
    homCompL K K K g f = 0 :=
  let prod := homCompL K K K g f
  have hp : prod ∈ (A).deg 0 4 := homCompL_mem K K K 0 4 0 2 g f hg hf
  have hc : (homEquiv P hT arc arc) prod ∈ Arc₀.homDeg hT arc arc 4 :=
    (homMap P hT arc arc).map_mem_deg hp
  have hdim : Module.finrank k (Arc₀.homDeg hT arc arc 4) = 0 :=
    (Matching.finrank_homDeg_toArc a a P k hT r 4).trans
    ((congrArg (fun c => arcRank 1 c 4) a.circleCount_self).trans (by decide))
  have bottom : Arc₀.homDeg hT arc arc 4 = ⊥ := Submodule.finrank_eq_zero.mp hdim
  (homEquiv P hT arc arc).map_eq_zero_iff.mp ((Submodule.mem_bot k).mp (bottom ▸ hc))

variable (W : Cx (FoamCat P k (Matching.Evens 1)))

/-- The signed disk action at fixed input quantum degree, retaining every
test chain and its differential (F 354–355, 578–586). -/
def postDot {g : (A).V} (hg : g ∈ (A).deg 0 2) (q : ℤ) :
    (homComplex W K).quantumCochains q ⟶ (homComplex W K).quantumCochains (q + 2) :=
  CochainComplex.ofHom (fun h => ModuleCat.ofHom ((homCompL W K K g).restrict
    fun _ hx => homCompL_mem W K K h (q + 2) 0 2 g _ hg (by simpa using hx)))
    (fun h => by
      simp only [GComplex.quantumCochains, CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext <|
        (show (homComplex W K).d (homCompL W K K g x.val) =
          homCompL W K K g ((homComplex W K).d x.val) from
          (homCompL_d W K K g x.val).trans (by
            simp only [hom_d_zero P arc arc, LinearMap.zero_apply, LinearMap.map_zero₂, zero_add,
              (A).sgn_deg 0 2 g hg, Int.negOnePow_zero, Units.val_one, one_zsmul])).symm))


include hT in
/-- Substitution stacks the two movies on the common blue interval. The
operator on every input is strictly zero, including noncycles (F 354–368). -/
theorem postDot_twice {f g : (A).V} (hf : f ∈ (A).deg 0 2) (hg : g ∈ (A).deg 0 2) (q : ℤ) :
    postDot r a W hf q ≫ postDot r a W hg (q + 2) = 0 :=
  HomologicalComplex.hom_ext _ _ fun h => ModuleCat.hom_ext (LinearMap.ext
    fun (x : (homComplex W K).deg h q) =>
    Subtype.ext ((homCompL_assoc W K K K x.val f g).symm.trans
      ((congrArg (fun b => homCompL W K K b x.val) (two_movies hT r a hf hg)).trans
        (LinearMap.map_zero₂ _ _))))

include hT in
/-- Both markings may vary along the collision family. Folding the two
decorations first kills every singular simplex, including the constant
double dot and its circuit of the cuff (F 354–368, 498–505, 1217–1226). -/
theorem placed_twice {X Y Z : TopCat.{0}} (u : X ⟶ Y) (v : Y ⟶ Z)
    {f g : (A).V} (hf : f ∈ (A).deg 0 2) (hg : g ∈ (A).deg 0 2) (q : ℤ) :
    placed u (postDot r a W hf q) ≫ placed v (postDot r a W hg (q + 2)) = 0 := by
  rw [placed_comp, postDot_twice hT]; simp [placed]

include hT in
/-- Fold the normalized quantum-two movie matrices of the signed disk
evaluation on a test chain. The representatives are the matrices before
specialization. Their reduced actions agree with the fibrewise formula
for the signed filling action (F 578–586, 1272–1283). -/
theorem signed_movies_twice (f g : K ⟶ (FoamCat.shiftCx 2).obj K) (x : (homComplex W K).V) :
    (fillingAction W 2 g).f ((fillingAction W 2 f).f x) = 0 :=
  (homCompL_assoc W K K K x _ _).symm.trans ((congrArg (fun b => homCompL W K K b x)
    (two_movies hT r a (fillingCycle_deg 2 f) (fillingCycle_deg 2 g))).trans
      (LinearMap.map_zero₂ _ _))

section Bends

open ExoticS4.Annular.RadialClosure

variable {B : Type} {X : FoamCat P k B} {Y Z : FoamCat P k (B ⊕ Unit)}

/-- Bend any composite of decorations on the marked output, including a
whole string on the two-foot strand. The first route uses the normalized
birth and the second the reflected disk, retaining their signs and shifts
(F 1248–1255, 1519–1545). -/
theorem signed_bends (d : Y ⟶ Z) (incoming : place.obj X ⟶ Y) (outgoing : Z ⟶ place.obj X) :
    ExoticS4.Annular.RadialClosure.homEquiv X Z (incoming ≫ d) =
        ExoticS4.Annular.RadialClosure.homEquiv X Y incoming ≫ close.map d ∧
      (leftHomEquiv Y X).symm (d ≫ outgoing) =
        leftClose.map d ≫ (leftHomEquiv Z X).symm outgoing :=
  ⟨by simp [ExoticS4.Annular.RadialClosure.homEquiv, Functor.map_comp, Category.assoc],
    by simp [leftHomEquiv_symm_apply, Functor.map_comp, Category.assoc]⟩

/-- A boundary dot commutes with the independently read product-foot
cylinder when one subdivision is exchanged for the other. The closure
retains the quantum-two shift and the actual closed relabelling
(F 817–825, 1248–1255, 1539–1544). -/
theorem dot_slide (Y : FoamCat P k (B ⊕ Unit)) (foot : FoamCat.BoundaryMark (B ⊕ Unit)) :
    close.map (FoamCat.boundaryDot foot _) ≫ close.map (FoamCat.shiftMap 2 (openFootSlide Y).hom) =
      closedFootSlide Y ≫ close.map (FoamCat.boundaryDot foot _) := by
  rw [← close_openFootSlide, ← Functor.map_comp, ← Functor.map_comp,
    FoamCat.boundaryDot_naturality]

end Bends

end ExoticS4.PantsCuffMovie.StrandDisk
