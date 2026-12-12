module

public import ExoticS4.Lib.Annular.ConeBankFaces
public import ExoticS4.Lib.Annular.IdentitySector
public import ExoticS4.Lib.Gl2.Tangle.MatchingDG

/-!
# Lifting an ordinary filling through the marked cone

At the cut of F 561–576 a chain landing in a cone has a shifted-source
component and a target component. The second component gives a primitive for
the composite with the attaching arrow. This tests a proposed use of the
ordinary filling classes of F 578–586, even if one may change their cycle
representatives.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.Trace.ConeBlocks

open DGCat

variable {k : Type} [CommRing k] {C : DGCat k} {S Y K W : C.Obj}
  (B : ConeBlocks S Y K)

/-- Evaluate a source coefficient and its target correction as an actual cone
chain (F 561–576, 2587–2601). -/
def blockChain (u : (C.Hom W S).V) (v : (C.Hom W Y).V) : (C.Hom W K).V :=
  C.compL W S K B.inclX u + C.compL W Y K B.inclY v

private theorem even_sign {a b : C.Obj} {x : (C.Hom a b).V}
    (hx : x ∈ (C.Hom a b).deg 0 0) : (C.Hom a b).sgn x = x := by
  simpa using (C.Hom a b).sgn_deg 0 0 x hx

/-- The attaching arrow contributes with positive sign. This differential
formula applies to arbitrary coefficients, including noncycles (F 561–576). -/
theorem d_blockChain (u : (C.Hom W S).V) (v : (C.Hom W Y).V) :
    (C.Hom W K).d (B.blockChain u v) =
      B.blockChain ((C.Hom W S).d u) (C.compL W S Y B.arrow u + (C.Hom W Y).d v) := by
  simp only [blockChain, map_add, C.d_compL, B.d_inclX, B.d_inclY, even_sign B.inclX_deg,
    even_sign B.inclY_deg, LinearMap.map_zero₂, zero_add,
    C.compL_assoc, add_comm, add_left_comm]

/-- The source projection recovers the specified input before passing to
classes (F 569–576). -/
theorem project_blockChain (u : (C.Hom W S).V) (v : (C.Hom W Y).V) :
    C.compL W K S B.projX (B.blockChain u v) = u := by
  simp only [blockChain, map_add, ← C.compL_assoc, B.projX_inclX, B.projX_inclY,
    C.id_compL, LinearMap.map_zero₂, add_zero]

/-- A closed cone filling projects to a closed source coefficient (F 569–576). -/
theorem closed_project {z : (C.Hom W K).V} (hz : (C.Hom W K).d z = 0) :
    (C.Hom W S).d (C.compL W K S B.projX z) = 0 := by
  simp only [C.d_compL, B.d_projX, hz, LinearMap.zero_apply, map_zero, add_zero]

private theorem obstruction_primitive {z : (C.Hom W K).V} (hz : (C.Hom W K).d z = 0) :
    (C.Hom W Y).d (-C.compL W K Y B.projY z) =
      C.compL W S Y B.arrow (C.compL W K S B.projX z) := by
  simp only [map_neg, C.d_compL, B.d_projY, hz, map_zero, add_zero,
    LinearMap.neg_apply, neg_neg, C.compL_assoc]

/-- An ordinary source class admits a closed cone filling with that projected
class precisely when the attaching arrow annihilates it on cohomology.
For sufficiency the proof evaluates an actual cycle from a representative
and a primitive. Necessity allows *every* homologous representative at the
source (F 569–576, 578–586). -/
theorem exists_cycle_over_iff (ξ : (C.Hom W S).H) :
    (∃ (z : (C.Hom W K).V) (hz : (C.Hom W K).d z = 0),
      (C.Hom W S).cls _ (B.closed_project hz) = ξ) ↔
    (C.comp W S Y).mapH₂ ((C.Hom S Y).cls B.arrow B.d_arrow) ξ = 0 :=
  ⟨fun ⟨z, hz, hξ⟩ => hξ ▸ ((C.comp W S Y).mapH₂_cls B.d_arrow (B.closed_project hz)).trans
    (((C.Hom W Y).cls_eq_zero_iff_exists _ _).mpr ⟨_, B.obstruction_primitive hz⟩),
   fun hξ =>
    let ⟨u, hu, hclass⟩ := (C.Hom W S).exists_cls ξ
    have hz := ((C.comp W S Y).mapH₂_cls B.d_arrow hu).symm.trans
      ((congrArg ((C.comp W S Y).mapH₂ ((C.Hom S Y).cls B.arrow B.d_arrow)) hclass).trans hξ)
    let ⟨v, hv⟩ := ((C.Hom W Y).cls_eq_zero_iff_exists _ _).mp hz
    have boundary : (C.Hom W Y).d v = C.compL W S Y B.arrow u := hv
    have cycle : (C.Hom W K).d (B.blockChain u (-v)) = 0 := by
      exact (B.d_blockChain u (-v)).trans (by
        simp only [hu, map_neg, boundary, add_neg_cancel, blockChain, map_zero, add_zero])
    ⟨_, cycle, ((C.Hom W S).cls_congr _ _ (B.project_blockChain u (-v))).trans hclass⟩⟩

/-- The identity on the marked source can lift even up to cohomology exactly
when the attaching arrow is nullhomologous (F 569–576). This criterion applies
also after a cone is placed by a dg functor. -/
theorem lifts_identity_iff :
    (∃ (z : (C.Hom S K).V) (hz : (C.Hom S K).d z = 0),
      (C.Hom S S).cls _ (B.closed_project hz) = (C.Hom S S).cls _ (C.id_closed S)) ↔
      (C.Hom S Y).cls B.arrow B.d_arrow = 0 :=
  (B.exists_cycle_over_iff _).trans (by
    rw [((C.comp S S Y).mapH₂_cls B.d_arrow (C.id_closed S)).trans
      ((C.Hom S Y).cls_congr _ _ (C.compL_id S Y B.arrow))])

end ExoticS4.Strict.Trace.ConeBlocks

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle DGCat

variable {k R U : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  [Nontrivial R] {P : Gl2.Pigments R} (Z : FoamCat P k U) (n : ℤ)

local notation "K" => Cx.single Z n
local notation "F" => (fun _ : Unit => K)
local notation "D" => FoamCat.dgCatOn (FoamCat.coneFamily F (a := ()) (b := ()) (𝟙 K))
local notation "s" => (Sum.inr FoamCat.ConeExtension.shiftedSource : Unit ⊕ FoamCat.ConeExtension)
local notation "t" => (Sum.inl () : Unit ⊕ FoamCat.ConeExtension)
local notation "B" => FoamCat.coneBlocks F (a := ()) (b := ()) (𝟙 K)

omit [Nontrivial R] in
private theorem zero_commutator {A₀ B₀ : Cx (FoamCat P k U)} (ds : A₀.d = 0) (dt : B₀.d = 0)
    (x : A₀.X ⟶ B₀.X) : Cx.homDifferential (k := k) A₀ B₀ x = 0 := by
  rw [Cx.homDifferential_apply, ds, dt, Limits.comp_zero, Limits.zero_comp, sub_zero]

omit [Nontrivial R] in
private theorem shift_to_single_d (q : ℤ) (x : (FoamCat.homComplexQ (Cx.hShift K 1) K q).V) :
    (FoamCat.homComplexQ (Cx.hShift K 1) K q).d x = 0 :=
  have ds : (Cx.hShift K 1).d = 0 :=
    show (Int.negOnePow 1 : ℤ) • (0 : (K).X ⟶ (K).X) = 0 from smul_zero _
  have dt : ((FoamCat.shiftCx q).obj K).d = 0 :=
    Cx.mapMat_map_zero (FoamCat.shiftFunctor P k U q) _ _
  zero_commutator ds dt x

/-- The identity attaching arrow of a single actual web survives in cohomology.
The Hom from the shifted single web to the unshifted web has zero differential
in every quantum summand (F 1196–1201, 2587–2601). -/
theorem single_attaching_class_ne_zero :
    ((D).Hom s t).cls (B).arrow (B).d_arrow ≠ 0 :=
  let A := (D).Hom s t
  have d0 : A.d = 0 := GComplex.sum_ext (A := FoamCat.homComplexQ (Cx.hShift K 1) K)
    fun q x => (GComplex.sum_d_incl _ q x).trans
      ((congrArg _ (shift_to_single_d Z n q x)).trans (map_zero _))
  fun h =>
    let ⟨v, hv⟩ := (A.cls_eq_zero_iff_exists _ _).mp h
    have ha : (B).arrow = 0 := hv.symm.trans (LinearMap.congr_fun d0 v)
    single_cone_letter_nonclosed Z n ((B).d_inclX.trans
      ((congrArg ((D).compL _ _ _ (B).inclY) ha).trans (map_zero _)))

/-- Even allowing any homologous representative of the projected identity,
there is no closed replacement for the marked source inclusion of the actual
identity cone (F 569–576, 578–586). -/
theorem no_cycle_over_single_identity :
    ¬ ∃ (z : ((D).Hom s (.inr .cone)).V) (hz : ((D).Hom s (.inr .cone)).d z = 0),
      ((D).Hom s s).cls _ ((B).closed_project hz) =
        ((D).Hom s s).cls ((D).id s) ((D).id_closed s) :=
  fun lift => single_attaching_class_ne_zero Z n ((B).lifts_identity_iff.mp lift)

omit [Nontrivial R] in
/-- In any dg placement of the single-web identity cone, a cycle over the
marked source identity would kill the ordinary identity class of the
unshifted web in the target. Both the projected identity and the section
may be compared in cohomology (F 354–368, 569–586). -/
theorem placed_identity_vanishes {E : DGCat k} (G : DGFunctor D E)
    (lift : let M := FoamCat.mapConeBlocks G B
      ∃ (z : (E.Hom (G.obj s) (G.obj (.inr .cone))).V) (hz : (E.Hom _ _).d z = 0),
        (E.Hom _ _).cls _ (M.closed_project hz) = (E.Hom _ _).cls _ (E.id_closed (G.obj s))) :
    (E.Hom (G.obj t) (G.obj t)).cls _ (E.id_closed (G.obj t)) = 0 :=
  let M := FoamCat.mapConeBlocks G B
  let u := FoamCat.matrixIncl K (Cx.hShift K 1) (𝟙 (K).X)
  have du : ((D).Hom t s).d u = 0 := (FoamCat.matrixIncl_d _ _ _).trans
    ((congrArg (FoamCat.matrixIncl _ _) (Cx.hShift_to_d (k := k) K 1)).trans (map_zero _))
  have comp : (D).compL t s t (B).arrow u = (D).id t :=
    (FoamCat.coneFamily_comp F (a := ()) (b := ()) (𝟙 K) t s t _ _).trans
      (congrArg (FoamCat.matrixIncl _ _) (Category.id_comp _))
  have mapcomp : E.compL _ _ _ M.arrow ((G.map t s).f u) = E.id (G.obj t) :=
    (G.map_comp t s t u (B).arrow).symm.trans ((congrArg (G.map t t).f comp).trans (G.map_id t))
  have ident := ((E.comp _ _ _).mapH₂_cls M.d_arrow ((G.map t s).map_closed du)).trans
    ((E.Hom _ _).cls_congr _ _ mapcomp)
  ident.symm.trans (by rw [M.lifts_identity_iff.mp lift, map_zero, LinearMap.zero_apply])

end ExoticS4.Annular.PlanarStack

namespace ExoticS4.Gl2.Annular

open CategoryTheory Tangle Tangle.MatchingModel

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (hT : Transcendental k P.teeVal) {m : ℕ} (r a : Matching m)

local notation "arc" => Matching.toArc P k r a
local notation "web" => obj P arc 0
local notation "K" => matchingCx P arc
local notation "D" => (FoamCat.coneFamily (fun _ : Unit => K) (a := ()) (b := ()) (𝟙 K))
local notation "E" => FoamCat.Reduced.dgCatOn D
local notation "s" => (Sum.inr FoamCat.ConeExtension.shiftedSource : Unit ⊕ FoamCat.ConeExtension)

include hT in
/-- In the undeformed reduced disk of any matching, the undotted coordinate
of the ordinary identity is one. Consequently even in this specialization
no closed cone filling projects to that shifted identity class. This
includes the two nested four-foot boundary identities (F 569–586, 1196–1201,
X 1752–1760). -/
theorem reduced_matching_no_cycle_over_identity :
    let G := FoamCat.reduceFamily D
    let B := FoamCat.mapConeBlocks G
      (FoamCat.coneBlocks (fun _ : Unit => K) (a := ()) (b := ()) (𝟙 K))
    ¬ ∃ (z : ((E).Hom s (.inr .cone)).V) (hz : ((E).Hom _ _).d z = 0),
      ((E).Hom _ _).cls _ (B.closed_project hz) = ((E).Hom _ _).cls _ ((E).id_closed s) :=
  fun lift =>
    let A := FoamCat.Reduced.homComplex K K
    have dies := ExoticS4.Annular.PlanarStack.placed_identity_vanishes web 0
      (FoamCat.reduceFamily D) lift
    let ⟨v, hv⟩ := (A.cls_eq_zero_iff_exists _ _).mp dies
    have zero : FoamCat.Reduced.homId K = 0 :=
      hv.symm.trans (LinearMap.congr_fun (hom_d_zero P arc arc) v)
    have decoded := (homEquiv_id P hT arc).symm.trans
      ((congrArg (homEquiv P hT arc arc) zero).trans (map_zero _))
    one_ne_zero ((undottedCoordinate_identity hT r a).symm.trans
      ((congrArg (undottedCoordinate hT r a) decoded).trans (map_zero _)))

end ExoticS4.Gl2.Annular
