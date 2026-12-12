module

public import ExoticS4.Lib.Gluing.Theory

/-!
# Chain action of a signed ordinary filling in a marked disk

Use the normalized movie matrix for a presentation of a spherical cobordism.
Composition with this matrix acts on every reduced foam chain, including
nonclosed cone letters. On closed vacuum inputs it recovers the signed
ordinary cylinder marking of F 578–586, 1272–1302.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.FoamCat.Reduced

open CategoryTheory TensorProduct

variable {k R U : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} (W : Cx (FoamCat P k U)) {K L : Cx (FoamCat P k U)}
  (q : ℤ) (f : K ⟶ (FoamCat.shiftCx q).obj L)

/-- The normalized foam coefficient of the filling at its actual quantum
degree (F 578–586, 1272–1283). -/
def fillingCycle : (homComplex K L).V := (reduceHom K L).f (FoamCat.homIncl K L q f.f)

theorem fillingCycle_closed : (homComplex K L).d (fillingCycle q f) = 0 :=
  (reduceHom K L).map_closed (FoamCat.homIncl_closed q f)

theorem fillingCycle_deg : fillingCycle q f ∈ (homComplex K L).deg 0 q :=
  (reduceHom K L).map_mem_deg (FoamCat.homIncl_deg q f)

/-- Evaluate the normalized signed movie on the entire Hom out of a test
complex. The output shift records its exterior quantum degree (F 354–355,
578–586, 1272–1283). -/
def fillingAction : GComplex.Hom (homComplex W K) ((homComplex W L).qshift (-q)) where
  f := homCompL W K L (fillingCycle q f)
  comm := LinearMap.ext fun x => show homCompL W K L (fillingCycle q f) ((homComplex W K).d x) =
    (homComplex W L).d (homCompL W K L (fillingCycle q f) x) from
    ((homCompL_d W K L (fillingCycle q f) x).trans
    (by simp only [fillingCycle_closed, (homComplex K L).sgn_deg _ _ _ (fillingCycle_deg q f),
      Int.negOnePow_zero, Units.val_one, one_zsmul, LinearMap.map_zero₂, zero_add])).symm
  deg_le h t x hx := homCompL_mem W K L h (t - -q) 0 q _ _ (fillingCycle_deg q f)
    (by simpa only [sub_zero, sub_neg_eq_add, add_sub_cancel_right] using hx)

/-- On ordinary states the chain action induces the previously marked map
with its quantum shift. The equality is in the unshifted target cohomology
(F 578–586, 1272–1302). -/
theorem fillingAction_cls (x : (homComplex W K).V) (hx : (homComplex W K).d x = 0) :
    (homComplex W L).cls ((fillingAction W q f).f x) ((fillingAction W q f).map_closed hx) =
      mapFromShift W q f ((homComplex W K).cls x hx) :=
  ((homComp W K L).mapH₂_cls (fillingCycle_closed q f) hx).symm

/-- Changing the normalized movie by a chain homotopy changes its action by
a chain homotopy on the full Hom out of any test complex. The term on the
differential of the input is retained (F 578–586, 596–605). -/
theorem fillingAction_homotopy {g : K ⟶ (FoamCat.shiftCx q).obj L} (H : Cx.Homotopy f g) :
    let p := (reduceHom K L).f (FoamCat.homIncl K L q H.h)
    ∀ x : (homComplex W K).V,
      (homComplex W L).d (homCompL W K L p x) + homCompL W K L p ((homComplex W K).d x) =
        (fillingAction W q f).f x - (fillingAction W q g).f x :=
  let p := (reduceHom K L).f (FoamCat.homIncl K L q H.h)
  have hp := (reduceHom K L).map_mem_deg (FoamCat.homIncl_homog K L q (-1) H.h H.deg)
  have dp : (homComplex K L).d p = fillingCycle q f - fillingCycle q g := shiftedHomotopy_d H
  fun x => show _ = homCompL W K L (fillingCycle q f) x - homCompL W K L (fillingCycle q g) x from
    (congrArg (· + homCompL W K L p ((homComplex W K).d x)) (homCompL_d W K L p x)).trans
      (by simp only [dp, (homComplex K L).sgn_deg (-1) q p hp, Int.negOnePow_neg,
            Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, map_sub, map_neg,
            LinearMap.sub_apply, LinearMap.neg_apply, add_assoc, neg_add_cancel, add_zero])

end ExoticS4.Gl2.Tangle.FoamCat.Reduced

namespace ExoticS4.SignedBallMarking

open Gl2.Tangle Movie CategoryTheory

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T}
  {L : LasagnaTheory k} (M : SignedBallMarking A L)
  {a b : FramedLink} (c : SphericalCobordism a b)

local notation "D" => M.evaluator.signed
local notation "G" => M.evaluator.signed.spherical
local notation "q" => M.evaluator.signed.spherical.quantumDegree c

/-- Select a signed chain action for an ordinary spherical cylinder using
the presentation supplied by the disk marking (F 578–586, 1272–1302). -/
def cylinderAction : GComplex.Hom ((D).linkComplex a) (((D).linkComplex b).qshift (-q)) :=
  let m := ((G).presents a b c).choose
  FoamCat.Reduced.fillingAction Diagram.vacuum q
    (((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization b q).hom)

/-- Any presentation of an isotopic cylinder at the same exterior degree
gives an action homotopic to the selected one on every foam input. The
homotopy is taken in foam degree, with the stated quantum shift (F 582–605). -/
theorem cylinderAction_isotopic {c' : SphericalCobordism a b} (iso : c.Isotopic c')
    (m : (G).Presentation a b q) (hm : (G).represents m c') :
    let V := Diagram.vacuum (P := (D).pigments) (k := k)
    let K := ((G).diagram a).diagram.complex
    let N := ((G).diagram b).diagram.complex
    let f := ((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization b q).hom
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q, ∀ x : ((D).linkComplex a).V,
      ((D).linkComplex b).d (FoamCat.Reduced.homCompL V K N H x) +
        FoamCat.Reduced.homCompL V K N H (((D).linkComplex a).d x) =
        (M.cylinderAction c).f x - (FoamCat.Reduced.fillingAction V q f).f x :=
  let selected := ((G).presents a b c).choose
  let read (v : (G).Presentation a b q) := ((G).film v).rawMap (D).signedMovies.eventMap
  have moves := (G).complete ((G).presents a b c).choose_spec hm iso
  have compare : Cx.Homotopic (read selected) (read m) :=
    Relation.EqvGen.rec (motive := fun v w _ => Cx.Homotopic (read v) (read w))
      (fun _ _ h => (D).signedMovies.rawMap_homotopic_of_step h) (fun _ => .refl _)
      (fun _ _ _ h => h.symm) (fun _ _ _ _ _ h h' => h.trans h') moves
  let ⟨H⟩ := compare.comp_left ((G).targetNormalization b q).hom
  ⟨_, (FoamCat.Reduced.reduceHom _ _).map_mem_deg (FoamCat.homIncl_homog _ _ q (-1) H.h H.deg),
    FoamCat.Reduced.fillingAction_homotopy Diagram.vacuum q _ H⟩

/-- For any signed presentation of the actual cylinder, placement on a
closed input agrees with the ordinary lasagna marking. The selected movie
is used on all chains, and the comparison to the ordinary marking is made
on cohomology (F 578–586, 1272–1302). -/
theorem cylinder_fillingAction (m : (G).Presentation a b q) (hm : (G).represents m c)
    (v : ∀ i, L.algebra.H (c.filling.link i))
    (x : ((D).linkComplex a).V) (hx : ((D).linkComplex a).d x = 0)
    (input : ((D).linkComplex a).cls x hx = c.input ▸ M.label _ (v ⟨0, by have := c.one; omega⟩)) :
    let f := ((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization b q).hom
    let action := FoamCat.Reduced.fillingAction Diagram.vacuum q f
    ((D).linkComplex b).cls (action.f x) (action.map_closed hx) =
      M.label b (L.algebra.ev { c.filling with label := v }) :=
  (FoamCat.Reduced.fillingAction_cls Diagram.vacuum q _ x hx).trans
    ((congrArg ((D).signedMovies.evaluate m) input).trans
      ((LinearMap.congr_fun ((D).signedMovies.mapCobordism_eq_evaluate hm).symm _).trans
        (M.cylinder c v).symm))

/-- The selected action recovers the ordinary cylinder operation on every
closed state representing its marked input (F 578–586, 1272–1302). -/
theorem cylinderAction_agrees (v : ∀ i, L.algebra.H (c.filling.link i))
    (x : ((D).linkComplex a).V) (hx : ((D).linkComplex a).d x = 0)
    (input : ((D).linkComplex a).cls x hx = c.input ▸ M.label _ (v ⟨0, by have := c.one; omega⟩)) :
    ((D).linkComplex b).cls ((M.cylinderAction c).f x) ((M.cylinderAction c).map_closed hx) =
      M.label b (L.algebra.ev { c.filling with label := v }) :=
  M.cylinder_fillingAction c _ ((G).presents a b c).choose_spec v x hx input

open scoped TensorProduct in
/-- A ball of any arity acts by the cylinder of its exterior on the split
input complex. Every representative of the ordered tensor of ordinary
labels recovers the marked output, including for no labels (F 578–586,
1294–1302). -/
theorem exteriorAction_agrees {ℓ : FramedLink} (B : BallFilling L.algebra.H ℓ)
    (x : ((D).linkComplex (M.evaluator.inputs B.link)).V)
    (hx : ((D).linkComplex (M.evaluator.inputs B.link)).d x = 0)
    (input : ((D).linkComplex (M.evaluator.inputs B.link)).cls x hx =
      M.evaluator.states B.link (⨂ₜ[k] i, M.label _ (B.label i))) :
    let c := M.evaluator.exterior B.geometry
    ((D).linkComplex ℓ).cls ((M.cylinderAction c).f x) ((M.cylinderAction c).map_closed hx) =
      M.label ℓ (L.algebra.ev B) := by
  let c := M.evaluator.exterior B.geometry
  let m := ((G).presents _ _ c).choose
  have hm := ((G).presents _ _ c).choose_spec
  exact (FoamCat.Reduced.fillingAction_cls Diagram.vacuum _ _ x hx).trans
    ((congrArg ((D).signedMovies.evaluate m) input).trans
      ((LinearMap.congr_fun ((D).signedMovies.mapCobordism_eq_evaluate hm).symm _).trans
        (M.ball_eq B).symm))

end ExoticS4.SignedBallMarking
