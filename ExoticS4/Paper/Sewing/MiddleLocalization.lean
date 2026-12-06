module

public import ExoticS4.Lib.Homological.DGCat.InducedCone

/-!
# The paired middle localization map

In Lemma 6.6 the two compression coefficients and the positive cap are
paired over the two middle banks and the already localized exterior
(X l.3447–3472). The forward map changes the middle diagonal, keeping all
three pairings and the exterior action.
-/

@[expose] public section

namespace ExoticS4.Sewing

open DGCat GComplex Strict

variable {k : Type} [Field k] {A Aa D : DGCat k}

/-- The forward middle map at a fixed exterior argument. `P` is the compression
coefficient with its localized exterior action, and `M` includes the exterior
representable and the remaining cap (X l.3447–3472). -/
noncomputable def middleLocalizationMap (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule) :
    Hom (barTensor M (P.tensorLeft ((Bimodule.diagonal A).tensorLeft L)))
      (barTensor M (P.tensorLeft (((Bimodule.ofFunctor j).restrictTarget j).tensorLeft L))) :=
  barMap M (P.mapTensorLeft (j.relativeDiagonalMap.tensorLeft L))

/-- A quasi-isomorphism preserves and reflects acyclicity. -/
private theorem acyclic_iff_of_quasiIso {X Y : GComplex k} (f : Hom X Y)
    (hf : f.QuasiIso) : X.Acyclic ↔ Y.Acyclic :=
  ⟨fun h y => by
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [h x, map_zero],
    fun h x => hf.1 ((h (f.mapH x)).trans (map_zero _).symm)⟩

private theorem testMapTensorLeft_quasiIso (M : D.RightModule) (P : Bimodule A D)
    {X Y : A.LeftModule} (φ : X.Hom Y) (hφ : ∀ a, (φ.app a).QuasiIso) :
    (barMap M (P.mapTensorLeft φ)).QuasiIso :=
  barMap_quasiIso M (P.mapTensorLeft φ) (fun d =>
    show (barMap (P.right d) φ).QuasiIso from barMap_quasiIso (P.right d) φ hφ)

/-- The cone of the paired middle map is acyclic exactly when the same
three bars with the relative diagonal cofiber are acyclic (X l.3468–3472). -/
theorem middleLocalization_quasiIso_iff (j : DGFunctor A Aa)
    (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule) :
    (middleLocalizationMap j M P L).QuasiIso ↔
      (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).Acyclic := by
  let φ := j.relativeDiagonalMap.tensorLeft L
  have hInner := j.relativeDiagonalMap.tensorLeftCofiber_quasiIso L
  have hInnerTest := testMapTensorLeft_quasiIso M P
    (j.relativeDiagonalMap.tensorLeftCofiber L) hInner
  have hOuter := barMap_quasiIso M (P.tensorLeftModuleCone φ)
    (fun d => ((P.tensorLeftModuleCone φ).app d).quasiIso_of_bijective
      (P.tensorLeftModuleCone_bijective φ d))
  exact
    let ψ := P.mapTensorLeft φ
    let hTest := (acyclic_iff_of_quasiIso (leftBarCone M ψ) (leftBarCone_quasiIso M ψ)).trans
      ((acyclic_iff_of_quasiIso (barMap M (P.tensorLeftModuleCone φ)) hOuter).trans
        (acyclic_iff_of_quasiIso
          (barMap M (P.mapTensorLeft (j.relativeDiagonalMap.tensorLeftCofiber L))) hInnerTest).symm)
    ⟨fun h => hTest.mp ((middleLocalizationMap j M P L).acyclic_cone h),
      fun h => (middleLocalizationMap j M P L).quasiIso_of_acyclic_cone (hTest.mpr h)⟩

end ExoticS4.Sewing
