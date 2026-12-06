module

public import ExoticS4.Paper.Handles.JetTelescope

/-! # Finite first-jet denominators on the retained cuff

A finite denominator word uses the existing marked left-module transition
at every letter. The total reindexing depends on the number of inverted
first-jet coefficients, so cap sewing compares degree-zero maps at the
same shifted stages (X l.6042–6063, 7624–7632; F l.3155–3179).
-/

@[expose] public section

namespace ExoticS4.Handles

open DGCat

variable {k : Type} [Field k] {C D E : DGCat k} {ι : Type}

/-- Read a finite denominator product at a marked cap coefficient.
As for `jetProduct`, the first letter acts last (X l.6042–6063). -/
def placedLeftJetWord (jets : ι → FirstJet C) (F : DGFunctor C D)
    (L : D.LeftModule) (b : C.Obj) (r : ℕ) :
    (word : List ι) → GComplex.Hom (jetStage (L.obj (F.obj b)) r)
      (jetStage (L.obj (F.obj b)) (r + word.length))
  | [] => GComplex.Hom.id _
  | i :: word => ((jets i).placedLeftNext F L b (r + word.length)).comp
      (placedLeftJetWord jets F L b r word)

/-- A comparison of the marked cap coefficient commutes with every finite
denominator word, with the stage shift also on the target cap
(X l.6042–6063, 7624–7632; F l.3175–3179). -/
theorem placedLeftJetWord_natural (jets : ι → FirstJet C) (F : DGFunctor C D)
    (G : DGFunctor D E) {L : D.LeftModule} {L' : E.LeftModule}
    (φ : L.Hom (G.restrictLeft L')) (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (L.obj (F.obj b)) r).V) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F L b r word).f x) =
      (placedLeftJetWord jets (F.comp G) L' b r word).f
        ((jetStageMap (φ.app (F.obj b)) r).f x) := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    exact ((jets i).placedLeftNext_natural F G φ b (r + word.length) _).trans
      (congrArg ((jets i).placedLeftNext (F.comp G) L' b (r + word.length)).f ih)

end ExoticS4.Handles
