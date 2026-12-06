module

public import ExoticS4.Lib.Strict.RelativeComposition
public import ExoticS4.Lib.Strict.BimoduleTwist
public import ExoticS4.Lib.Strict.BarShuffleNaturality
public import ExoticS4.Lib.Homological.DGCat.ChangeOfRings

/-! # Sewing the evaluated knot caps

On either knot bar, the inner compression has a torus argument and a
splitting-surface argument. The remaining positive handlebody has the
opposite splitting-surface argument. Their transformations use the
same evaluation on the splitting surface, so the forward bar map
contracts by co-Yoneda and retains the torus argument (X l.3755–3763).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Sewing

open DGCat Strict TensorProduct

variable {k : Type} [CommRing k] {T C D : DGCat k}
    (F : DGFunctor C D) (G : DGFunctor T D) (vac : D.Obj)
    {P : Bimodule T C} {M : C.RightModule}
    (inner : P.Hom ((Bimodule.ofFunctor G).restrictTarget F))
    (positive : M.Hom (F.restrictRight (D.coyoneda vac)))

/-- Apply both knot-cap transformations and contract the evaluated splitting
surface. The torus-side parameter `a` remains on the compression output
(X l.3555–3558, 3613–3619, 3755–3763). -/
noncomputable def knotCapPairApp (a : T.Obj) :
    GComplex.Hom (barTensor M (P.left a)) (D.Hom (G.obj a) vac) :=
  (yonedaAug (D.coyoneda vac) (G.obj a)).comp (F.pushBarTensor positive (inner.left a))

/-- The marked length-zero word is the composition of the two evaluated
coefficients at the very same splitting-surface object (X l.3757–3763). -/
theorem knotCapPairApp_pair (a : T.Obj) (c : C.Obj) (m : (M.obj c).V)
    (x : (P.obj a c).V) :
    (knotCapPairApp F G vac inner positive a).f
        ((barPair M (P.left a) c).f (m ⊗ₜ[k] x)) =
      D.compL (G.obj a) (F.obj c) vac ((positive.app c).f m) ((inner.app a c).f x) := by
  exact (congrArg (yonedaAug (D.coyoneda vac) (G.obj a)).f
    (F.pushBarTensor_pair (M' := D.coyoneda vac) (L' := D.yoneda (G.obj a))
      positive (inner.left a) c m x)).trans
      ((yonedaAugV_incl (D.coyoneda vac) (G.obj a) 0 _).trans
        (yonedaAug0_gen (D.coyoneda vac) (G.obj a) (F.obj c) _ _))

private theorem knotCapPairApp_succ (a : T.Obj) (n : ℕ)
    (x : (barLayer M (P.left a) (n + 1)).V) :
    (knotCapPairApp F G vac inner positive a).f (barLayerIncl M (P.left a) (n + 1) x) = 0 := by
  exact (congrArg (yonedaAug (D.coyoneda vac) (G.obj a)).f
    (F.pushBarTensor_incl (M₂ := D.coyoneda vac) (L₂ := D.yoneda (G.obj a))
      positive (inner.left a) (n + 1) x)).trans
      (yonedaAug_incl_succ (D.coyoneda vac) (G.obj a) n _)

private theorem knotCapPairApp_natural (a b : T.Obj) (f : (T.Hom a b).V)
    (x : (barTensor M (P.left b)).V) :
    (knotCapPairApp F G vac inner positive a).f (P.barActR M a b x f) =
      D.compL (G.obj a) (G.obj b) vac ((knotCapPairApp F G vac inner positive b).f x)
        ((G.map a b).f f) := by
  let left := (knotCapPairApp F G vac inner positive a).f ∘ₗ (P.barActR M a b).flip f
  let right := (D.compL (G.obj a) (G.obj b) vac).flip ((G.map a b).f f) ∘ₗ
    (knotCapPairApp F G vac inner positive b).f
  suffices h : left = right from LinearMap.congr_fun h x
  refine barTensor_ext fun n y => ?_
  cases n with
  | zero =>
    suffices h : left ∘ₗ barLayerIncl M (P.left b) 0 =
        right ∘ₗ barLayerIncl M (P.left b) 0 from LinearMap.congr_fun h y
    refine layerW_ext fun c m z => ?_
    change (knotCapPairApp F G vac inner positive a).f
        (P.barActR M a b ((barPair M (P.left b) c).f (m ⊗ₜ[k] z)) f) =
      D.compL (G.obj a) (G.obj b) vac ((knotCapPairApp F G vac inner positive b).f
        ((barPair M (P.left b) c).f (m ⊗ₜ[k] z))) ((G.map a b).f f)
    rw [P.barActR_apply]
    erw [barMapV_pair false M (L := P.left b) (L' := P.left a)]
    simp only [par_false, knotCapPairApp_pair]
    erw [inner.natural_right a b c z f]
    exact (D.compL_assoc (G.obj a) (G.obj b) (F.obj c) vac
      ((G.map a b).f f) ((inner.app b c).f z) ((positive.app c).f m)).symm
  | succ n =>
    simp only [left, right, LinearMap.comp_apply, LinearMap.flip_apply, P.barActR_apply]
    erw [barMapV_incl false M (L := P.left b) (L' := P.left a)]
    simp only [knotCapPairApp_succ, map_zero, LinearMap.zero_apply]

/-- The paired transformations give a map on the full residual torus module
(X l.3755–3763). This is natural in every exterior arrow, including those
of nonzero bidegree. -/
noncomputable def knotCapPair :
    (P.tensorRight M).Hom (G.restrictRight (D.coyoneda vac)) where
  app := knotCapPairApp F G vac inner positive
  natural a b f x := by
    change (knotCapPairApp F G vac inner positive a).f
        (TensorProduct.lift (P.barActR M a b) (x ⊗ₜ[k] f)) = _
    exact (congrArg (knotCapPairApp F G vac inner positive a).f
      (TensorProduct.lift.tmul x f)).trans (knotCapPairApp_natural F G vac inner positive a b f x)

/-- If the positive cap reads the identity at the marked vacuum, the
comparison carries each length-zero compression coefficient to its own
evaluated value (X l.3762–3763, 3775–3777). -/
theorem knotCapPair_vacuum (c : C.Obj)
    (positive : M.Hom (F.restrictRight (D.coyoneda (F.obj c))))
    (a : T.Obj) (m : (M.obj c).V) (x : (P.obj a c).V)
    (marked : (positive.app c).f m = D.id (F.obj c)) :
    ((knotCapPair F G (F.obj c) inner positive).app a).f
        ((barPair M (P.left a) c).f (m ⊗ₜ[k] x)) =
      (inner.app a c).f x := by
  exact (knotCapPairApp_pair F G (F.obj c) inner positive a c m x).trans
    ((congrArg (fun m' => D.compL (G.obj a) (F.obj c) (F.obj c) m' ((inner.app a c).f x))
      marked).trans (D.id_compL (G.obj a) (F.obj c) ((inner.app a c).f x)))

/-- Apply the two knot-bar contractions independently over the common ground
ring, before the untouched bar-45 coefficient and the exterior fractions are
adjoined (X l.3725–3734, 3755–3774). Both residual torus actions are retained. -/
noncomputable def knotCapPairBoth {T' C' D' : DGCat k}
    (F' : DGFunctor C' D') (G' : DGFunctor T' D') (vac' : D'.Obj)
    {P' : Bimodule T' C'} {M' : C'.RightModule}
    (inner' : P'.Hom ((Bimodule.ofFunctor G').restrictTarget F'))
    (positive' : M'.Hom (F'.restrictRight (D'.coyoneda vac'))) :
    ((P.tensorRight M).boxtimes (P'.tensorRight M')).Hom
      ((G.tensor G').restrictRight ((D.coyoneda vac).boxtimes (D'.coyoneda vac'))) :=
  (knotCapPair F G vac inner positive).boxtimes G G' (knotCapPair F' G' vac' inner' positive')

end ExoticS4.Sewing
