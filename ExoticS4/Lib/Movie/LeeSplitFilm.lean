module

public import ExoticS4.Lib.Movie.LeeRoundedMovie

/-!
# The signed reading of an elementary closed split film

The exact word closes the two cuts of the elementary Morse matrix. Its
generated Lee map is the closed split with the original sign. The comparison
uses the given target normalization as part of the target chart
(F l.1272–1283, 1294–1306).
-/

@[expose] public noncomputable section

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.Cx

private theorem eqToHom_f_single {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} (e : K = L) : (eqToHom e).f = eqToHom (congrArg Cx.X e) := by
  cases e
  rfl

end ExoticS4.Gl2.Tangle.Cx

namespace ExoticS4.Gl2.Tangle.MovieTool.BentMorse

open MovieTool
open scoped Web

variable {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
  [Algebra k R] [Algebra k A] [Invertible (2 : R)] [Invertible (2 : A)]
  {P : Pigments R} {Event : ∀ {C : Type}, Diagram P k C → Diagram P k C → Type*}

/-- Close the exact elementary split, retaining the chosen turnback cut in the
factorization of the exterior (F l.1272–1283, 1294–1303). -/
def closedSplitWord (b : Bool) :
    Movie Event
      (.close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
      (.close (noCuts Unit) (.close (Bent.cut b)
        (.flat (FoamCat.swapArcs.surgery false true)))) :=
  .inContext (.close (noCuts Unit) (Bent.exterior b))
    (.morse (.saddle FoamCat.swapArcs false true Bool.false_ne_true))

private abbrev closeSplitSource (b : Bool) :=
  (FoamCat.reindex (noCuts Unit)).obj (saddleSource (P := P) (k := k) true b)

private theorem closedSplit_val (P : Pigments R) (b : Bool) :
    (closedSaddle (P := P) (k := k) true b).val =
      (closeSplitSource (P := P) (k := k) b).web.saddleMat P false true := by
  let W : Web Bool Bool := (FoamCat.swapArcs (P := P) (k := k)).web
  change ((W.reindex (Bent.cut b)).reindex (noCuts Unit)).proj ⬝
      ((W.reindex (Bent.cut b)).proj ⬝ W.saddleMat P false true) = _
  exact congrArg (((W.reindex (Bent.cut b)).reindex (noCuts Unit)).proj ⬝ ·)
      (Web.reindex_saddleMat (P := P) W (Bent.cut b) false true) |>.trans
    (Web.reindex_saddleMat (P := P) (W.reindex (Bent.cut b)) (noCuts Unit) false true)

private theorem specialize_closedSplit (φ : R →ₐ[k] A) (b : Bool) :
    (FoamCat.specialize P φ).map (closedSaddle (P := P) (k := k) true b) =
      closedSaddle (P := P.map φ.toRingHom) (k := k) true b := by
  apply FoamCat.hom_ext
  change (closedSaddle (P := P) (k := k) true b).val.map φ =
    (closedSaddle (P := P.map φ.toRingHom) (k := k) true b).val
  rw [closedSplit_val P, closedSplit_val (P.map φ.toRingHom)]
  refine Matrix.ext fun (σ τ : Bool → Bool) => ?_
  change φ ((closeSplitSource (P := P) (k := k) b).web.saddleMat P false true σ τ) =
    (closeSplitSource (P := P) (k := k) b).web.saddleMat (P.map φ.toRingHom) false true σ τ
  by_cases hστ : σ = τ
  · subst τ
    by_cases ha : (closeSplitSource (P := P) (k := k) b).web.Adm σ ∧ σ false = σ true
    all_goals simp [Web.saddleMat, Matrix.diagonal_apply_eq, Web.chi, Pigments.map, ha]
  · simp [Web.saddleMat, Matrix.diagonal_apply_ne _ hστ]

private theorem readClosed_single {V : Type*} [Category V] [Preadditive V]
    (F : FoamCat P k Empty ⥤ V) [F.Additive] (X : FoamCat P k Bool) (b : Bool) :
    (Cx.map F).obj ((Diagram.close (noCuts Unit) (.close (Bent.cut b) (.flat X))).complex) =
      Cx.single (F.obj ((FoamCat.reindex (noCuts Unit)).obj
        ((FoamCat.reindex (Bent.cut b)).obj X))) 0 :=
  (congrArg ((Cx.map F).obj) ((congrArg ((Cx.map (FoamCat.reindex (noCuts Unit))).obj)
    (Cx.map_single (FoamCat.reindex (Bent.cut b)) X 0)).trans (Cx.map_single _ _ _))).trans
    (Cx.map_single F _ 0)

/-- The single-term chart of the closed incoming word after reading its states
(F l.1272–1283, 1294–1303). -/
@[no_expose] def closedSplitSourceChart (φ : R →ₐ[k] A) (h : φ P.teeVal = 1) (b : Bool) :=
  eqToIso (readClosed_single (ExoticS4.Movie.SignedSphericalMovies.generatedLeeFunctor φ h)
    FoamCat.swapArcs b)

/-- The single-term chart of the closed outgoing word includes the raw
degree-one shift of the saddle (F l.1279–1280). -/
@[no_expose] def closedSplitTargetChart (φ : R →ₐ[k] A) (h : φ P.teeVal = 1) (b : Bool) :=
  eqToIso (readClosed_single (ExoticS4.Movie.SignedSphericalMovies.generatedLeeFunctor φ h)
    (FoamCat.swapArcs.surgery false true) b)

/-- The elementary closed word in the exact single-term charts is the
specialized closed saddle. No separate homotopy of Lee maps is needed for
this word (F l.1272–1283, 1294–1306). -/
theorem read_closedSplitWord (φ : R →ₐ[k] A) (h : φ P.teeVal = 1) (b : Bool)
    (eval : ∀ {C : Type} {D E : Diagram P k C}, Event D E → (D.complex ⟶ E.complex)) :
    (closedSplitSourceChart φ h b).inv ≫
      (Cx.map (ExoticS4.Movie.SignedSphericalMovies.generatedLeeFunctor φ h)).map
        ((closedSplitWord (Event := Event) b).map eval) ≫
      (closedSplitTargetChart φ h b).hom =
    Cx.singleMap ((FoamCat.leeStates (k := k) ((P.map_teeVal φ).trans h)).map
      (closedSaddle (P := P.map φ.toRingHom) true b)) 0 := by
  apply Cx.single_entry_ext
  simp only [closedSplitSourceChart, closedSplitTargetChart, eqToIso,
    Cx.comp_f, Mat_.comp_apply, Cx.singleMap, Cx.single, Cx.map, Functor.mapMat_,
    Cx.eqToHom_f_single, eqToHom_refl, Category.comp_id]
  let : Unique ((Diagram.close (noCuts Unit) (.close (Bent.cut b)
      (.flat (FoamCat.swapArcs (P := P) (k := k))))).complex.X.ι) := (inferInstance : Unique Unit)
  refine (Fintype.sum_unique _).trans ?_
  refine (congrArg (fun f => f ≫ _) (Mat_.id_apply_self _ _)).trans
    ((Category.id_comp _).trans ?_)
  exact congrArg (FoamCat.leeStates (k := k) ((P.map_teeVal φ).trans h)).map
    (specialize_closedSplit (k := k) φ b)

end ExoticS4.Gl2.Tangle.MovieTool.BentMorse

namespace ExoticS4.Movie.SignedSphericalMovies

open Gl2 Gl2.Tangle Gl2.Tangle.MovieTool Gl2.Tangle.MovieTool.BentMorse

variable {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
  [Algebra k R] [Algebra k A] [Invertible (2 : R)] [Invertible (2 : A)]
  {P : Pigments R} {Event : Type} {T : LocalTemplates P k Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P k B} {G : SphericalMovieGeometry T B realizes}
  (M : SignedSphericalMovies G) (φ : R →ₐ[k] A) (h : φ P.teeVal = 1)

local notation "Read" => Cx.map (generatedLeeFunctor φ h)

private theorem word_map_congr {D D' E E' : Diagram P k Empty}
    {w : Gl2.Tangle.Movie (TemplateEvent T) D E} {w' : Gl2.Tangle.Movie (TemplateEvent T) D' E'}
    (e : D = D') (f : E = E') (word : HEq w w') :
    (eqToIso (congrArg Diagram.complex e)).inv ≫ w.map M.eventMap ≫
      (eqToIso (congrArg Diagram.complex f)).hom = w'.map M.eventMap := by
  subst D'
  subst E'
  cases word
  simp

/-- An exact elementary split reading determines the endpoint comparison in
the generated evaluator. The target chart uses the actual degree
normalization of the spherical presentation (F l.1272–1283, 1294–1306). -/
theorem generatedLeeChain_closedSplitWord {source target : FramedLink} {q : ℤ}
    (m : G.Presentation source target q) (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b)) :
    let sourceChart := ((Read).mapIso (eqToIso (congrArg Diagram.complex src))).trans
      (closedSplitSourceChart φ h b)
    let targetChart := ((Read).mapIso (G.targetNormalization target q)).symm.trans
      (((Read).mapIso (eqToIso (congrArg Diagram.complex dst))).trans
        (closedSplitTargetChart φ h b))
    sourceChart.inv ≫ M.generatedLeeChain φ h m ≫ targetChart.hom =
      Cx.singleMap ((FoamCat.leeStates (k := k) ((P.map_teeVal φ).trans h)).map
        (closedSaddle (P := P.map φ.toRingHom) true b)) 0 := by
  dsimp only
  have raw := congrArg (Read).map (word_map_congr M src dst word)
  simp only [Functor.map_comp] at raw
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, generatedLeeChain, Functor.map_comp, Category.assoc]
  rw [← (Read).map_comp_assoc (G.targetNormalization target q).hom
      (G.targetNormalization target q).inv, Iso.hom_inv_id, (Read).map_id, Category.id_comp]
  calc
    _ = (closedSplitSourceChart φ h b).inv ≫
      ((Read).map (eqToIso (congrArg Diagram.complex src)).inv ≫
        (Read).map ((G.film m).rawMap M.eventMap) ≫
        (Read).map (eqToIso (congrArg Diagram.complex dst)).hom) ≫
      (closedSplitTargetChart φ h b).hom := by simp only [Category.assoc]
    _ = _ :=
      (congrArg (fun f => (closedSplitSourceChart φ h b).inv ≫ f ≫
        (closedSplitTargetChart φ h b).hom) raw).trans (read_closedSplitWord φ h b M.eventMap)

end ExoticS4.Movie.SignedSphericalMovies
