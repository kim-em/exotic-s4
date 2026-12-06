module

public import ExoticS4.Lib.Annular.MeridionalCollarReduction
public import ExoticS4.Lib.Annular.SignedFillingAction

/-!
# Simplicial substitution of varying marked normal data

Use a single Thom collapse and path on the product of the parameter simplex
with the movie. Both the ordered normal equation and its zero set may vary,
including in the retained exterior. F 313–324, 354–368 takes smooth families
of collared tangles. Here we sew their underlying normal data at fixed
apertures. This construction keeps the foam coefficient complex specified.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped unitInterval Simplicial

variable {ι W : Type} {U : ι → Type} [TopologicalSpace W] [∀ i, TopologicalSpace (U i)]
  (T : ThomModel) (e : ∀ i, C(U i, W))

/-- A parameterized global movie pulls back along the entire parameter map,
preserving the normal equation, collapse and integral path (F 313–324). -/
def reparametrize {P Q V : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace V] (f : C(P, Q)) (G : LiftedGerm T (Q × V)) : LiftedGerm T (P × V) :=
  G.pullback (f.prodMap (ContinuousMap.id V))

/-- Simplices of marked normal data on a movie. The carrier is part of each
simplex, and the Thom path is continuous jointly in all parameters (F 223–236). -/
def germFamilies (W : Type) [TopologicalSpace W] : SSet where
  obj n := LiftedGerm T (SimplexCategory.toTop₀.obj n.unop × W)
  map f := ↾(reparametrize T (SimplexCategory.toTop₀.map f.unop).hom)
  map_id n := ConcreteCategory.hom_ext _ _ fun G => LiftedGerm.ext_reading fun w =>
    congrArg (fun a => G.readingAt (a, w.2))
      (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_id n.unop) w.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun G => LiftedGerm.ext_reading fun w =>
    congrArg (fun a => G.readingAt (a, w.2))
      (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_comp g.unop f.unop) w.1)

/-- Local parameterized movies, checked at every physical overlap and every
value of the shared parameter (F 313–324, 354–365). -/
def PatchFamily (P : Type) [TopologicalSpace P] :=
  {G : ∀ i, LiftedGerm T (P × U i) // ∀ i j p u v, e i u = e j v →
    (G i).readingAt (p, u) = (G j).readingAt (p, v)}

/-- The matched exterior and input movies with every face and degeneracy
induced by pullback of their common parameter (F 313–324, 354–365). -/
def patchFamilies : SSet where
  obj n := PatchFamily T e (SimplexCategory.toTop₀.obj n.unop)
  map f := ↾(fun G => ⟨fun i => reparametrize T (SimplexCategory.toTop₀.map f.unop).hom (G.val i),
    fun i j p u v h => G.property i j ((SimplexCategory.toTop₀.map f.unop) p) u v h⟩)
  map_id n := ConcreteCategory.hom_ext _ _ fun G => Subtype.ext (funext fun i =>
    LiftedGerm.ext_reading fun w => congrArg (fun a => (G.val i).readingAt (a, w.2))
      (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_id n.unop) w.1))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun G => Subtype.ext (funext fun i =>
    LiftedGerm.ext_reading fun w => congrArg (fun a => (G.val i).readingAt (a, w.2))
      (ConcreteCategory.congr_hom (SimplexCategory.toTop₀.map_comp g.unop f.unop) w.1))

/-- Cut all parameter values simultaneously. Pullback in time, space and the
simplex parameter commute on the full marking (F 313–324, 427–435). -/
def cutFamily : germFamilies T W ⟶ patchFamilies T e where
  app _ := ↾(fun G => ⟨fun i => G.pullback ((ContinuousMap.id _).prodMap (e i)),
    fun _ _ p _ _ h => congrArg (fun w => G.readingAt (p, w)) h⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ =>
    LiftedGerm.ext_reading fun _ => rfl)

variable [Finite ι] [∀ i, CompactSpace (U i)] [T2Space W] (cover : ∀ w, ∃ i u, e i u = w)

/-- Uniquely sew a compact parameter family over the physical cover (F 313–324). -/
def parameterCutEquiv (P : Type) [TopologicalSpace P] [CompactSpace P] [T2Space P] :
    LiftedGerm T (P × W) ≃ PatchFamily T e P :=
  let leg i := (ContinuousMap.id P).prodMap (e i)
  have onto (w : P × W) : ∃ i v, leg i v = w :=
    let ⟨i, u, hu⟩ := cover w.2
    ⟨i, (w.1, u), Prod.ext rfl hu⟩
  let paste (G : PatchFamily T e P) :=
    LiftedGerm.existsUnique_sew leg (quotient_of_finite_cover leg onto) G.val
      (fun i j u _v h => (congrArg (fun p => (G.val i).readingAt (p, u.2))
        (congrArg Prod.fst h)).trans (G.property i j _ _ _ (congrArg Prod.snd h)))
  { toFun G := ⟨fun i => G.pullback (leg i), fun _ _ p _ _ h =>
      congrArg (fun w => G.readingAt (p, w)) h⟩
    invFun G := (paste G).exists.choose
    left_inv _ := (paste _).unique (paste _).exists.choose_spec (fun _ => rfl)
    right_inv G := Subtype.ext (funext (paste G).exists.choose_spec) }

/-- Simplicial sewing on a finite compact cover, with the geometry varying
in each individual patch. Inverting the natural restriction makes sewing
commute with every parameter map of simplices (F 313–324, 354–365). -/
def familySewing : patchFamilies T e ≅ germFamilies T W :=
  (NatIso.ofComponents (fun (n : SimplexCategoryᵒᵖ) =>
    letI : CompactSpace (SimplexCategory.toTop₀.obj n.unop) :=
      inferInstanceAs (CompactSpace (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))))
    letI : T2Space (SimplexCategory.toTop₀.obj n.unop) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.unop.len + 1))).t2Space
    (parameterCutEquiv T e cover (SimplexCategory.toTop₀.obj n.unop)).toIso)
    (fun f => (cutFamily T e).naturality f)).symm

section Refinement

variable {κ : Type} {V : κ → Type} [∀ j, TopologicalSpace (V j)]
  (e' : ∀ j, C(V j, W)) (index : κ → ι) (leg : ∀ j, C(V j, U (index j)))
  (factor : ∀ j x, e (index j) (leg j x) = e' j x)

/-- Subdivide each local family inside its own old chart. This uses only
the displayed parameterizations of physical patches (F 319–324, 427–435). -/
def refineFamily : patchFamilies T e ⟶ patchFamilies T e' where
  app _ := ↾(fun G => ⟨fun j => (G.val (index j)).pullback ((ContinuousMap.id _).prodMap (leg j)),
    fun a b p u v h => G.property _ _ p _ _ ((factor a u).trans (h.trans (factor b v).symm))⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ =>
    LiftedGerm.ext_reading fun _ => rfl)

/-- Refining the independent patch families and then inserting them recovers
the very same global simplex, for every string of faces and degeneracies
(F 319–324, 354–368, 427–435). -/
theorem refineFamily_sew [Finite κ] [∀ j, CompactSpace (V j)] (cover' : ∀ w, ∃ j v, e' j v = w) :
    refineFamily T e e' index leg factor ≫ (familySewing T e' cover').hom =
      (familySewing T e cover).hom :=
  let E := familySewing T e cover
  let E' := familySewing T e' cover'
  have cut : E.inv ≫ refineFamily T e e' index leg factor = E'.inv :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun G =>
      Subtype.ext (funext fun j => LiftedGerm.ext_reading fun w =>
        congrArg (fun a => G.readingAt (w.1, a)) (factor j w.2)))
  (cancel_epi E.inv).mp (by rw [← Category.assoc, cut, E'.inv_hom_id, E.inv_hom_id])

end Refinement

/-- A simplex of signed product cylinders as both feet move. The carrier,
ordered normal equation and entire integral trivialization vary with the feet
(X 1748–1760, F 223–236). -/
def movingCore {n : ℕ} (p q : C(SimplexCategory.toTop₀.obj ⦋n⦌, Disk)) (R : ℝ)
    (hp : ∀ a, ‖(p a : ℂ)‖ < R) (hq : ∀ a, ‖(q a : ℂ)‖ < R) (hne : ∀ a, p a ≠ q a) :
    (germFamilies T (I × SolidTorus)) _⦋n⦌ :=
  let param : C(SimplexCategory.toTop₀.obj ⦋n⦌ × (I × SolidTorus),
      SimplexCategory.toTop₀.obj ⦋n⦌) := ⟨Prod.fst, continuous_fst⟩
  let z : C(SimplexCategory.toTop₀.obj ⦋n⦌ × (I × SolidTorus), Disk) :=
    ⟨fun w => w.2.2.2, continuous_snd.comp (continuous_snd.comp continuous_snd)⟩
  let disk : C(Disk, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  ⟨_, CoreLift.lift R (disk.comp (p.comp param)) (disk.comp (q.comp param)) (disk.comp z)
    (fun w => hp w.1) (fun w => hq w.1) (fun w => Subtype.coe_ne_coe.mpr (hne w.1)) T⟩

/-- The sewn moving family restricts at each parameter to the independently
constructed signed four-foot cylinder with those feet (X 1752–1760). -/
theorem movingCore_slice {n : ℕ} (p q : C(SimplexCategory.toTop₀.obj ⦋n⦌, Disk)) (R : ℝ)
    (hp : ∀ a, ‖(p a : ℂ)‖ < R) (hq : ∀ a, ‖(q a : ℂ)‖ < R) (hne : ∀ a, p a ≠ q a)
    (a : SimplexCategory.toTop₀.obj ⦋n⦌) :
    (movingCore T p q R hp hq hne).pullback
      ((ContinuousMap.const (I × SolidTorus) a).prodMk (ContinuousMap.id _)) =
      ⟨_, coreCylinderLift (p a) (q a) R (hp a) (hq a) (hne a) T⟩ :=
  let param : C(SimplexCategory.toTop₀.obj ⦋n⦌ × (I × SolidTorus),
      SimplexCategory.toTop₀.obj ⦋n⦌) := ⟨Prod.fst, continuous_fst⟩
  let disk : C(SimplexCategory.toTop₀.obj ⦋n⦌ × (I × SolidTorus), Disk) :=
    ⟨fun w => w.2.2.2, continuous_snd.comp (continuous_snd.comp continuous_snd)⟩
  LiftedGerm.ext_reading fun w =>
    let eqn := movingFeet_value (p.comp param) (q.comp param) disk R
      (fun v => hp v.1) (fun v => hq v.1) (fun v => hne v.1) T (a, w)
    Prod.ext rfl (Prod.ext eqn.1 (funext eqn.2))

/-- The actual six-patch sewing on chains with the given disk coefficients.
This permits varying exterior normal equations, and commutes with both the
singular and foam differentials (F 354–368). -/
def exteriorFamilyChains {k : Type} [CommRing k] (r : I) (A : GComplex k) (q : ℤ) :=
  ((SSet.chainComplexFunctor (CochainComplex (ModuleCat k) ℤ)).obj (A.quantumCochains q)).mapIso
    (familySewing T (moviePatch r) (movie_cover r))

section Signed

open Gl2.Tangle FoamCat.Reduced

variable {k R U₀ : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} (V : Cx (FoamCat P k U₀)) {K L : Cx (FoamCat P k U₀)}
  (j : ℤ) (f : K ⟶ (FoamCat.shiftCx j).obj L) (r : I) (q : ℤ)

local notation "grid" => patchFamilies T (moviePatch r)
local notation "whole" => germFamilies T (I × SolidTorus)
local notation "sew" => familySewing T (moviePatch r) (movie_cover r)

/-- Insert the two marked inputs into the varying exterior and apply the
normalized filling matrix on its specified coefficient chart. The signed
output retains the sewn simplex (F 354–368, 578–586). -/
def placeFamilyFilling :
    (grid).chainComplex ((homComplex V K).quantumCochains q) ⟶
      (whole).chainComplex (((homComplex V L).qshift (-j)).quantumCochains q) :=
  (exteriorFamilyChains T r (homComplex V K) q).hom ≫
    ((SSet.chainComplexFunctor _).map ((fillingAction V j f).quantumCochains q)).app _

/-- The coefficient at each sewn simplex is the actual signed action,
including on nonclosed inputs (F 354–368, 578–586). -/
theorem placeFamilyFilling_simplex {n : ℕ} (s : (grid) _⦋n⦌) :
    (grid).ιChainComplex s ≫ (placeFamilyFilling T V j f r q).f n =
      (fillingAction V j f).quantumCochains q ≫ (whole).ιChainComplex ((sew).hom.app _ s) :=
  (SSet.ι_chainComplexMap_f_assoc _ _ _ _ s
    (Limits.Sigma.map (fun _ => (fillingAction V j f).quantumCochains q))).trans
      (Limits.Sigma.ι_map _ _)

end Signed
end ExoticS4.Annular.MeridionalCut
