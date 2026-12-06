module

public import ExoticS4.Lib.Movie.LeeRoundedSplit
public import ExoticS4.Lib.Movie.LeeRelativeShell
public import ExoticS4.Lib.Movie.GeneratedLee

/-!
# Generated Lee evaluation of a placed split saddle

A signed movie presented in the closed split chart acts on the geometric
graft in the ordinary cup coordinates. The endpoint charts are on the
specialized complexes, including the target normalization (F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SignedSphericalMovies

open CategoryTheory Gl2 Gl2.Tangle LeeFilling
open Gl2.Tangle.MovieTool.BentMorse

/-- Read a label as the map from the one-term ground line (F l.1294–1303). -/
def singletonLabel {V : ModuleCat ℚ} (x : V) :
    groundLineCx ℚ ⟶ Cx.single V 0 :=
  Cx.singleMap (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V x)) 0

@[reassoc] private theorem singletonLabel_comp {V W : ModuleCat ℚ} (f : V ⟶ W) (x : V) :
    singletonLabel x ≫ Cx.singleMap f 0 = singletonLabel (f x) := by
  apply Cx.hom_ext
  funext i j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ℚ at r
  change (∑ _ : Unit, f (r • x)) = r • f x
  simp

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
  [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
  {Event : Type} {T : LocalTemplates P ℚ Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P ℚ B} {G : SphericalMovieGeometry T B realizes}
  (M : SignedSphericalMovies G) (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)

local notation "Q" => P.map φ.toRingHom
local notation "Read" => Cx.map (generatedLeeFunctor φ hLee)
local notation "States" => FoamCat.leeStates (k := ℚ) (Eq.trans (Pigments.map_teeVal P φ) hLee)
local notation "From[" b "]" => Functor.obj (FoamCat.reindex (noCuts Unit))
  (saddleSource (P := Q) (k := ℚ) true b)
local notation "To[" b "]" => Functor.obj (FoamCat.reindex (noCuts Unit))
  (saddleTarget (P := Q) (k := ℚ) true b)

/-- Compare the generated signed movie on every incoming graft label with
the geometric orientation sum on the actual outer boundary. The movie input
is its placed single-saddle reading in the indicated signed endpoint charts
(F l.1294–1306, 1351–1354). -/
theorem generatedLeeCobordism_roundedSplit_graft {source target : FramedLink}
    (S : SphericalCobordism source target)
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (b : Bool)
    (hPigment : ((Q).r false : A) ^ 2 = 2)
    {q : ℤ} {m : G.Presentation source target q} (hm : G.represents m S)
    (src : (Read).obj (G.diagram source).diagram.complex ≅ Cx.single ((States).obj From[b]) 0)
    (dst : (Read).obj (G.diagram target).diagram.complex ≅ Cx.single ((States).obj To[b]) 0)
    (reading : Cx.Homotopic (src.inv ≫ M.generatedLeeChain φ hLee m ≫ dst.hom)
      (Cx.singleMap ((States).map (closedSaddle true b)) 0))
    {F : BallFilling Label source} {D : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source) {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    let x : (States).obj From[b] :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
      splitInputState_mem Q hPigment _⟩
    ∃ y : (States).obj To[b],
      Subtype.val y = splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ out.symm)) ∧
      M.generatedLeeCobordism φ hLee S (Cx.chainClass₀ (singletonLabel x ≫ src.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ dst.inv) := by
  dsimp only
  let x : (States).obj From[b] :=
    ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
      splitInputState_mem Q hPigment _⟩
  let f := (States).map (closedSaddle true b)
  refine ⟨f x, S.stateAction_roundedSplit_graft Q hPigment C out seam v b positive hF graft, ?_⟩
  rw [M.generatedLeeCobordism_eq_evaluate φ hLee hm, M.generatedLeeEvaluate_chainClass]
  have hread : Cx.Homotopic (src.inv ≫ M.generatedLeeChain φ hLee m)
      (Cx.singleMap f 0 ≫ dst.inv) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      reading.comp_left dst.inv
  have hclass := (Cx.chainClass₀_eq_iff (k := ℚ) _ _).mpr (hread.comp_right (singletonLabel x))
  simpa only [Category.assoc, singletonLabel_comp_assoc] using hclass

/-- The local chart and signed endpoint comparison of one placed split serve
every relative recut of that split. The graft on the new presentation is
evaluated in the original signed coordinates (F l.1294–1306, 1351–1354). -/
theorem generatedLeeCobordism_roundedSplit_graft_of_isotopic {source target : FramedLink}
    {S S' : SphericalCobordism source target} (motion : S.Isotopic S')
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (b : Bool)
    (hPigment : ((Q).r false : A) ^ 2 = 2)
    {q : ℤ} {m : G.Presentation source target q} (hm : G.represents m S)
    {q' : ℤ} {n : G.Presentation source target q'} (hn : G.represents n S')
    (src : (Read).obj (G.diagram source).diagram.complex ≅ Cx.single ((States).obj From[b]) 0)
    (dst : (Read).obj (G.diagram target).diagram.complex ≅ Cx.single ((States).obj To[b]) 0)
    (reading : Cx.Homotopic (src.inv ≫ M.generatedLeeChain φ hLee m ≫ dst.hom)
      (Cx.singleMap ((States).map (closedSaddle true b)) 0))
    {F : BallFilling Label source} {D : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source) {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a) :
    let x : (States).obj From[b] :=
      ⟨splitInputState Q (fun c => LeeFilling.evaluate F (fun _ => c)),
      splitInputState_mem Q hPigment _⟩
    ∃ y : (States).obj To[b],
      Subtype.val y = splitOutputState Q (fun σ => LeeFilling.evaluate D (σ ∘ out.symm)) ∧
      M.generatedLeeCobordism φ hLee S' (Cx.chainClass₀ (singletonLabel x ≫ src.inv)) =
        Cx.chainClass₀ (singletonLabel y ≫ dst.inv) := by
  have comparison := M.generatedLeeChain_homotopic_of_isotopic φ hLee motion hm hn
  have movedReading : Cx.Homotopic (src.inv ≫ M.generatedLeeChain φ hLee n ≫ dst.hom)
      (src.inv ≫ M.generatedLeeChain φ hLee m ≫ dst.hom) := by
    simpa only [Category.assoc] using (comparison.symm.comp_right src.inv).comp_left dst.hom
  exact M.generatedLeeCobordism_roundedSplit_graft φ hLee S' (C.transport motion) out seam b
    hPigment hn src dst (movedReading.trans reading) positive hF v graft

end ExoticS4.Movie.SignedSphericalMovies
