/-
Derived induction of the pointed cone (X l.7624–7632, 7687–7689, 7962–7964).
-/
module

public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.DGCat.TensorLeftCone

/-!
# Derived induction preserves cones

The isomorphism from the cone of the induced map to the induced cone
is natural in the residual target action. The suspended summand changes
the parity of that action.
-/

@[expose] public section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Interchanging maps on the initial and final factors of the bar.
The initial maps must respect the parity used by the final map. -/
private theorem barMapFirst_interchange {M N : C.RightModule} {L L' : C.LeftModule}
    (o : Bool) (f : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (g₁ g₂ : ∀ c, (M.obj c).V →ₗ[k] (N.obj c).V)
    (h : ∀ c m, (g₁ c) (par o (M.obj c) m) = par o (N.obj c) (g₂ c m)) :
    barMapFirst g₁ L' ∘ₗ barMapV o M f = barMapV o N f ∘ₗ barMapFirst g₂ L := by
  refine barTensor_ext fun s z => ?_
  simp only [LinearMap.comp_apply, barMapV_incl, barMapFirst_incl, mapLayer]
  erw [barMapV_incl o N f, mapLayer]
  suffices hl : mapFirstLayerW g₁ (barT L' s) ∘ₗ mapLayerW o M (mapT o f s) =
      mapLayerW o N (mapT o f s) ∘ₗ mapFirstLayerW g₂ (barT L s) from
    congrArg (barLayerIncl N L' s) (LinearMap.congr_fun hl z)
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, mapFirstLayerW_gen, mapLayerW_gen, h]

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k} (P : Bimodule C D)
variable {X Y : C.LeftModule} (φ : X.Hom Y)

/-- Tensor a map of left modules with the fixed inducing bimodule, retaining
the target action (X l.7624–7632, 7962–7964). -/
noncomputable def mapTensorLeft : (P.tensorLeft X).Hom (P.tensorLeft Y) where
  app d := barMap (P.right d) φ
  natural d e g x := by
    change (barMap (P.right e) φ).f ((P.tensorLeft X).actL d e g x) =
      (P.tensorLeft Y).actL d e g ((barMap (P.right d) φ).f x)
    exact (congrArg (barMap (P.right e) φ).f (P.tensorLeft_actL X d e g x)).trans
      ((LinearMap.congr_fun (barMapFirst_barMapV (M := P.right d) (M' := P.right e)
        (fun c => (P.left c).actL d e g) (L := X) (L' := Y) (fun c => (φ.app c).f)) x).symm.trans
        (P.tensorLeft_actL Y d e g ((barMap (P.right d) φ).f x)).symm)


/-- Apply the left-module cone comparison before forgetting the target action
(X l.7624–7632, 7962–7964). -/
noncomputable def tensorLeftModuleCone :
    (LeftModule.cone (P.mapTensorLeft φ)).Hom (P.tensorLeft (LeftModule.cone φ)) where
  app d := leftBarCone (P.right d) φ
  natural d e g p := by
    obtain ⟨x, y⟩ := p
    change (leftBarCone (P.right e) φ).f
        ((LeftModule.cone (P.mapTensorLeft φ)).actL d e g (x, y)) =
      (P.tensorLeft (LeftModule.cone φ)).actL d e g ((leftBarCone (P.right d) φ).f (x, y))
    rw [LeftModule.cone_actL (P.mapTensorLeft φ) d e g x y]
    change barConeJ (P.right e) φ ((P.tensorLeft X).actL d e ((D.Hom d e).sgn g) x) +
        barConeI (P.right e) φ ((P.tensorLeft Y).actL d e g y) =
      (P.tensorLeft (LeftModule.cone φ)).actL d e g
        (barConeJ (P.right d) φ x + barConeI (P.right d) φ y)
    refine Eq.trans ?_ (map_add ((P.tensorLeft (LeftModule.cone φ)).actL d e g) _ _).symm
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (congrArg (barConeJ (P.right e) φ)
        (P.tensorLeft_actL X d e ((D.Hom d e).sgn g) x)).trans
        ((LinearMap.congr_fun (barMapFirst_interchange (M := P.right d) (N := P.right e)
          (L := X) (L' := LeftModule.cone φ) true (coneJ φ)
          (fun c => (P.left c).actL d e g)
          (fun c => (P.left c).actL d e ((D.Hom d e).sgn g))
          (fun c m => by
            have h := (P.act c d e).sgn_apply ((D.Hom d e).sgn g ⊗ₜ[k] m)
            rw [GComplex.tensor_sgn_tmul, GComplex.sgn_sgn] at h
            exact h)) x).symm.trans
          (P.tensorLeft_actL (LeftModule.cone φ) d e g (barConeJ (P.right d) φ x)).symm)
    · exact (congrArg (barConeI (P.right e) φ) (P.tensorLeft_actL Y d e g y)).trans
        ((LinearMap.congr_fun (barMapFirst_barMapV (M := P.right d) (M' := P.right e)
          (fun c => (P.left c).actL d e g) (L := Y) (L' := LeftModule.cone φ)
          (coneI φ)) y).symm.trans
          (P.tensorLeft_actL (LeftModule.cone φ) d e g (barConeI (P.right d) φ y)).symm)


/-- The cone comparison is invertible on underlying chains at each target
object (X l.7624–7632, 7962–7964). -/
theorem tensorLeftModuleCone_bijective (d : D.Obj) :
    Function.Bijective ((P.tensorLeftModuleCone φ).app d).f :=
  leftBarCone_bijective (P.right d) φ

/-- The comparison on the suspended coefficient at length zero, in
particular on the suspended representable unit (X l.7628–7632). -/
theorem tensorLeftModuleCone_suspendedPair (c : C.Obj) (d : D.Obj)
    (m : (P.obj c d).V) (x : (X.obj c).V) :
    ((P.tensorLeftModuleCone φ).app d).f ((barPair (P.right d) X c).f (m ⊗ₜ[k] x), 0) =
      (barPair (P.right d) (LeftModule.cone φ) c).f (((P.obj c d).sgn m) ⊗ₜ[k] (x, 0)) := by
  change barMapV true (P.right d) (L := X) (L' := LeftModule.cone φ) (coneJ φ)
        ((barPair (P.right d) X c).f (m ⊗ₜ[k] x)) + barConeI (P.right d) φ 0 =
      (barPair (P.right d) (LeftModule.cone φ) c).f
        (par true ((P.right d).obj c) m ⊗ₜ[k] coneJ φ c x)
  rw [map_zero, add_zero]
  exact barMapV_pair true (P.right d) (coneJ φ) c m x

end ExoticS4.Strict.Bimodule
