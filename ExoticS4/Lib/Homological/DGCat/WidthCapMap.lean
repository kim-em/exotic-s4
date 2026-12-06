module

public import ExoticS4.Lib.Homological.DGCat.WidthDiagonal

/-!
# Naturality of the width cap comparison

The representable comparison in X 2226–2228 varies with the target object.
Its naturality on all homogeneous arrows permits a further arbitrary positive
cap to test the cap counit cone.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

open Strict Bimodule BarReassociate GComplex

variable {k : Type} [Field k] {C D : DGCat k} (J : DGFunctor C D) (L : D.LeftModule)

local notation "Δ" => diagonal D
local notation "U" => Bimodule.restrictTarget (diagonal D) J
local notation "G" => ofFunctor J

private theorem inducedNatural (a b : D.Obj) (f : (D.Hom a b).V) (x) :
    (J.widthInducedComparison L b).f
      ((((U).tensor G).tensorLeft L).actL a b f x) =
      (J.induceLeft (J.restrictLeft L)).actL a b f ((J.widthInducedComparison L a).f x) :=
  let P := L.asBimodule.tensor U
  let τ := J.tensorLeftAug L
  let r := (associatorInvHom L.asBimodule U G).left ()
  let z := (r.app a).f x
  let g := fun c => ((G).left c).actL a b f
  have h₁ := congrArg (barMap ((G).right b) τ).f (r.natural a b f x)
  have h₂ := congrArg (barMap ((G).right b) τ).f
    ((tensor_actL P G () a b f z).trans (P.barActL_apply G () a b f z))
  have h₃ := (LinearMap.congr_fun (barMapFirst_barMapV (M := (G).right a) (M' := (G).right b)
    g (L := P.left ()) (L' := J.restrictLeft L) (fun c => (τ.app c).f)) z).symm
  h₁.trans (h₂.trans (h₃.trans
    (((G).tensorLeft_actL (J.restrictLeft L) a b f ((barMap ((G).right a) τ).f z)).symm)))

/-- The comparison of the first two terms is a square of maps of left dg
modules. Passing to their cones gives the natural width comparison on the
negative cap (X 2226–2228, 2241–2242). -/
@[no_expose] def widthCapModule :
    ((J.widthCofiber Δ).tensorLeft L).Hom (J.relativeRemainder L 1) :=
  let ε := J.widthCounit Δ
  let first : (((U).tensor G).tensorLeft L).Hom (J.induceLeft (J.restrictLeft L)) :=
    ⟨J.widthInducedComparison L, inducedNatural J L⟩
  let second := (rightUnitHom L.asBimodule).left ()
  let sq := LeftModule.coneComparison (ε.tensorLeft L) (J.relativeAug L)
    first second (J.widthInducedComparison_comm L)
  let r := ε.tensorLeftCofiber L
  { app b := (sq.app b).comp (r.app b)
    natural a b f x := (congrArg (sq.app b).f (r.natural a b f x)).trans
      (sq.natural a b f ((r.app a).f x)) }

/-- Pairing the natural comparison with any right cap is an equivalence at
the level of the entire bar (X 2226–2228). -/
theorem widthCapModule_test_quasiIso (M : D.RightModule) :
    (barMap M (J.widthCapModule L)).QuasiIso :=
  barMap_quasiIso M _ (J.widthDiagonalCapComparison_quasiIso L)

end ExoticS4.DGCat.DGFunctor
