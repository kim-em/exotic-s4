module

public import ExoticS4.Lib.Annular.MeridionalFoamFamilies
public import ExoticS4.Lib.Annular.MeridionalMovieGrid
public import ExoticS4.Lib.Strict.DGBicat

/-!
# Evaluating the represented collar in a meridional presentation

At one fixed exterior, the two input arrows belong to the ordered tensor of
disk categories (F 354–368). Splitting a time collar introduces a representable
bar. Sewing all the marked patches and contracting this bar gives a map into
singular families with the original two output Hom coefficients. A marked
bend can be applied to either coefficient. F 567–576 contracts this collar
before taking the residual self-gluing coend.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open DGCat GComplex CategoryTheory TensorProduct
open scoped unitInterval ExoticS4.FramedLift Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {J : DGCat k} {D : GComplex k}
  {x z : J.Obj} (e : ChainIso (J.Hom x z) D)

local notation "M" => J.coyoneda z
local notation "A" => barTensor M (J.yoneda x)

/-- The actual co-Yoneda contraction with an independently routed target
coefficient. Positive word lengths here belong to the split-off time collar
(F 569–576). -/
def readCollar : Hom A D := e.hom.comp (yonedaAug M x)

/-- Insert the stationary identity at the marked band after undoing the
target bend (F 567–575). -/
def reopenCollar : Hom D A := (yonedaUnit M x).comp e.inv

/-- Contracting a length-zero collar pair computes the composite of its
two input arrows, in the specified order (F 561–575). -/
theorem readCollar_pair (y : J.Obj) (b : (J.Hom y z).V) (a : (J.Hom x y).V) :
    (readCollar e).f ((barPair M (J.yoneda x) y).f (b ⊗ₜ[k] a)) =
      e.hom.f (J.compL x y z b a) :=
  congrArg e.hom.f ((congrArg (yonedaAug M x).f (barPair_tmul _ _ _ _ _)).trans
    ((yonedaAugV_incl M x 0 _).trans (yonedaAug0_gen M x y b a)))

/-- The two signed boundary faces have the same output before
subtraction. Each face is evaluated at its own middle object, with all three
arrows free and in the original order (F 561–575). -/
theorem readCollar_faces {a b : J.Obj} (l : (J.Hom x a).V) (f : (J.Hom a b).V)
    (m : (J.Hom b z).V) :
    (readCollar e).f ((barPair M (J.yoneda x) b).f (m ⊗ₜ[k] J.compL x a b f l)) =
      e.hom.f (J.compL x a z (J.compL a b z m f) l) ∧
    (readCollar e).f ((barPair M (J.yoneda x) a).f (J.compL a b z m f ⊗ₜ[k] l)) =
      e.hom.f (J.compL x a z (J.compL a b z m f) l) :=
  ⟨(readCollar_pair e b _ _).trans (congrArg e.hom.f (J.assoc x a b z l f m).symm),
    readCollar_pair e a _ _⟩

private theorem read_extra (v : (A).V) : (readCollar e).f (yonedaK M x v) = 0 :=
  LinearMap.congr_fun (show (readCollar e).f ∘ₗ yonedaK M x = 0 from
    barTensor_ext fun n w => by
      change e.hom.f ((yonedaAug M x).f (yonedaK M x (barLayerIncl _ _ n w))) = 0
      rw [yonedaK_incl, yonedaAug_incl_succ, map_zero]) v

private theorem read_reopen (v : D.V) : (readCollar e).f ((reopenCollar e).f v) = v :=
  (congrArg e.hom.f (yonedaAug_unit M x (e.inv.f v))).trans (e.right_inv v)

/-- The cut homotopy on the cone. Its source part inserts an extra identity
with the suspended sign. Its target part unbends and restores the marked
identity band (F 567–576). -/
def collarStep : (cone (readCollar e)).V →ₗ[k] (cone (readCollar e)).V :=
  ((-yonedaK M x ∘ₗ LinearMap.fst k _ _) + (reopenCollar e).f ∘ₗ LinearMap.snd k _ _).prod 0

private theorem collarStep_apply (v : (A).V) (w : D.V) :
    collarStep e (v, w) = (-yonedaK M x v + (reopenCollar e).f w, 0) := rfl

/-- Both sides of the cone reduce in one step at this represented collar.
The source may be any sum of words and the target any foam chain, including
a nonclosed matrix of either parity (F 569–576). -/
theorem collarRemainder (v : (A).V) (w : D.V) :
    (cone (readCollar e)).cutRemainder (collarStep e) (v, w) = 0 := by
  have hu : (reopenCollar e).f ((readCollar e).f v) =
      (yonedaUnit M x).f ((yonedaAug M x).f v) :=
    congrArg (yonedaUnit M x).f (e.left_inv _)
  have hd := (reopenCollar e).comm_apply w
  have hk := yonedaK_spec M x v
  change (v, w) - ((cone (readCollar e)).d (collarStep e (v, w)) +
    collarStep e ((cone (readCollar e)).d (v, w))) = 0
  rw [collarStep_apply, cone_d_apply, cone_d_apply, collarStep_apply]
  simp only [map_zero, add_zero, map_add, map_neg, read_extra, read_reopen, hu, hd,
    neg_zero, zero_add, neg_neg, Prod.mk_add_mk, Prod.mk_sub_mk]
  exact Prod.ext (sub_eq_zero.mpr ((sub_eq_iff_eq_add.mp hk.symm).trans (by abel)))
    (sub_self w)

variable (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I)

/-- Sewing the physically matched patches as a morphism of parameter spaces
(F 223–236, 358–368). -/
abbrev movieGridIso :
    TopCat.of (CoverLifts T S (moviePatch r)) ≅ TopCat.of (FramedLift T S) :=
  TopCat.isoOfHomeo (sewMovieGrid T S r)

/-- Put the two time halves into the real exterior and its two independent
product apertures, and evaluate their represented collar on foam chains.
The output retains the sewn singular lift family (F 354–368, 567–576). -/
def sewCollar (q : ℤ) :
    foamChains (TopCat.of (CoverLifts T S (moviePatch r))) A q ⟶
      foamChains (TopCat.of (FramedLift T S)) D q :=
  placeFoamChains (movieGridIso T S r).hom (readCollar e) q

/-- On a single marked family the output simplex is the physical sewing
and its coefficient is the contraction in the chosen disk presentation (F 354–368). -/
theorem sewCollar_simplex (q : ℤ) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of (CoverLifts T S (moviePatch r)))) _⦋n⦌) :
    SSet.ιChainComplex _ s ≫ (sewCollar e T S r q).f n =
      (readCollar e).quantumCochains q ≫ SSet.ιChainComplex _
        ((TopCat.toSSet.map (movieGridIso T S r).hom).app _ s) :=
  placeFoamChains_simplex _ _ _ _

/-- Both time faces of the open word over the same six physical patches.
After sewing, their signed difference vanishes on the specified simplex in
each bidegree, including for nonclosed boundary-face chains (F 354–368, 561–576). -/
theorem sewCollar_faces {n : ℕ} (h q : ℤ)
    (s : (TopCat.toSSet.obj (TopCat.of (CoverLifts T S (moviePatch r)))) _⦋n⦌)
    {a b : J.Obj} (l : (J.Hom x a).V) (f : (J.Hom a b).V) (m : (J.Hom b z).V) :
    let place (w : (A).V) := (((sewCollar e T S r q).f n).f h).hom
      (foamSimplex s ⟨(A).proj (h, q) w, (A).proj_mem (h, q) w⟩)
    let pair := barPair M (J.yoneda x)
    place ((pair b).f (m ⊗ₜ[k] J.compL x a b f l)) -
      place ((pair a).f (J.compL a b z m f ⊗ₜ[k] l)) = 0 := by
  dsimp only
  apply sub_eq_zero.mpr
  rw [show sewCollar e T S r q = placeFoamChains _ (readCollar e) q from rfl,
    placeFoamChains_apply, placeFoamChains_apply]
  apply congrArg (foamSimplex _)
  apply Subtype.ext
  exact ((readCollar e).proj_apply _ _).trans
    ((congrArg (D.proj (h, q)) ((readCollar_faces e l f m).1.trans
      (readCollar_faces e l f m).2.symm)).trans ((readCollar e).proj_apply _ _).symm)

/-- Reopen and recut a specified singular generator of the sewn presentation.
Its independent target coefficient and its original lift family are recovered
together (F 567–575). -/
theorem sewCollar_reopen {n : ℕ} {h q : ℤ}
    (s : (TopCat.toSSet.obj (TopCat.of (FramedLift T S))) _⦋n⦌) (w : D.deg h q) :
    let E := movieGridIso T S r
    (((sewCollar e T S r q).f n).f h).hom
      (foamSimplex ((TopCat.toSSet.map E.inv).app _ s)
        ⟨(reopenCollar e).f w, (reopenCollar e).deg_le h q w.property⟩) = foamSimplex s w := by
  let E := TopCat.toSSet.mapIso (movieGridIso T S r)
  exact (placeFoamChains_apply _ (readCollar e) _ _).trans
    (congrArg₂ (fun t (a : D.deg h q) => foamSimplex t a)
      (ConcreteCategory.congr_hom ((E.app _).inv_hom_id) s)
      (Subtype.ext (read_reopen e w)))

/-- Recut the same marked movie into two different positive-radius
presentations. Transporting along this recut before sewing gives exactly the
same coefficient on every chain (F 358–368, 427–435). -/
theorem sewCollar_recut (r' : I) (q : ℤ) :
    let recut := movieGridIso T S r ≪≫ (movieGridIso T S r').symm
    let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
    (F.obj ((A).quantumCochains q)).map recut.hom ≫ sewCollar e T S r' q =
      sewCollar e T S r q := by
  let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  have he : (movieGridIso T S r ≪≫ (movieGridIso T S r').symm).hom ≫
      (movieGridIso T S r').hom = (movieGridIso T S r).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (F.map
    ((readCollar e).quantumCochains q)).app _) (((F.obj _).map_comp _ _).symm.trans
      (congrArg (F.obj _).map he)))

section Pair

variable (C E : DGCat k) (p t u : C.Obj × E.Obj)
  {Z : GComplex k} (bend : ChainIso ((C.tensor E).Hom p u) Z)
local notation "J₂" => C.tensor E

/-- Two independent foam stacks at the marked positive and negative time
halves. The later second-slot arrow crosses the earlier first-slot arrow.
This is the coefficient at the sewn simplex of `sewCollar_simplex`;
homogeneous arrows may have nonzero differential (F 203–217, 354–368). -/
theorem signedCollarPair (b : (C.Hom t.1 u.1).V) {d : (E.Hom t.2 u.2).V}
    {a : (C.Hom p.1 t.1).V} (c : (E.Hom p.2 t.2).V) {i j s v : ℤ}
    (hd : d ∈ (E.Hom t.2 u.2).deg i s) (ha : a ∈ (C.Hom p.1 t.1).deg j v) :
    (readCollar (J := J₂) bend).f
        ((barPair ((J₂).coyoneda u) ((J₂).yoneda p) t).f ((b ⊗ₜ d) ⊗ₜ[k] (a ⊗ₜ c))) =
      (Int.negOnePow (i * j) : ℤ) •
        bend.hom.f (C.compL _ _ _ b a ⊗ₜ[k] E.compL _ _ _ d c) :=
  (readCollar_pair (J := J₂) bend t _ _).trans
    ((congrArg bend.hom.f (tensor_comp_tmul C E p t u b c hd ha)).trans (map_zsmul _ _ _))

/-- The two time orders of independently supported foam arrows have the
Koszul interchange sign in the sewn coefficient (F 203–217, 354–368).
Both middle objects appear explicitly. -/
theorem switchSlots {a b : C.Obj} {c d : E.Obj}
    (bend : ChainIso ((C.tensor E).Hom (a, c) (b, d)) Z)
    {f : (C.Hom a b).V} {g : (E.Hom c d).V}
    {h j q v : ℤ} (hf : f ∈ (C.Hom a b).deg h q) (hg : g ∈ (E.Hom c d).deg j v) :
    let pair := barPair ((J₂).coyoneda (b, d)) ((J₂).yoneda (a, c))
    let read := (readCollar (J := J₂) bend).f
    read ((pair (b, c)).f ((C.id b ⊗ₜ g) ⊗ₜ[k] (f ⊗ₜ E.id c))) =
      (Int.negOnePow (j * h) : ℤ) • read ((pair (a, d)).f ((f ⊗ₜ E.id d) ⊗ₜ[k] (C.id a ⊗ₜ g))) := by
  dsimp only
  rw [signedCollarPair C E (a, c) (b, c) (b, d) bend _ _ hg hf,
    signedCollarPair C E (a, c) (a, d) (b, d) bend _ _ (E.id_deg d) (C.id_deg a)]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, compL_id, id_compL]

end Pair

end ExoticS4.Annular.MeridionalCut
