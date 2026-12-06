module

public import ExoticS4.Paper.PageEstimate.MarkedCollar
public import ExoticS4.Paper.PlanarHom.GradedTransfer

/-! # Boundary arrows and the simple retract after testing a marked collar -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open scoped TensorProduct

variable {k : Type} [Field k] {R B C : DGCat k}

/-- Read a reflected boundary movie on a length-zero entry carrying a vacuum slot.
Sewing composes the mapped saddle and slot in the same order and leaves the right
test coefficient unchanged (X l.6813–6839, l.7377–7387, F l.245–266). -/
theorem vacuumHomComparison_barPair_movie
    (v : R.DGFunctor B) (F : B.DGFunctor C) {source target : B.Obj}
    (u : (B.Hom target source).V) (hu : (B.Hom target source).d u = 0)
    (du : u ∈ (B.Hom target source).deg 0 0) (N : R.RightModule) (a : R.Obj)
    (t : (R.Hom a a).V) (m : (N.obj a).V) (x : (B.Hom source (v.obj a)).V) :
    let xₜ : ((vacuumHom v source).obj a).V :=
      B.compL source (v.obj a) (v.obj a) ((v.map a a).f t) x
    (DGCat.barMap N (vacuumHomComparison v F target)).f
      ((DGCat.barMap N (vacuumHomMap v u hu du)).f
        ((DGCat.barPair N (vacuumHom v source) a).f (m ⊗ₜ[k] xₜ))) =
    (DGCat.barPair N (vacuumHom (v.comp F) (F.obj target)) a).f
      (m ⊗ₜ[k] C.compL (F.obj target) (F.obj source) (F.obj (v.obj a))
        (C.compL (F.obj source) (F.obj (v.obj a)) (F.obj (v.obj a))
          ((F.map (v.obj a) (v.obj a)).f ((v.map a a).f t))
          ((F.map source (v.obj a)).f x)) ((F.map target source).f u)) := by
  refine (congrArg (DGCat.barMap N (vacuumHomComparison v F target)).f
    (vacuumHomMap_barPair v u hu du N a m _)).trans ?_
  refine (DGCat.barMap_pair N (vacuumHomComparison v F target) a m _).trans ?_
  refine congrArg (fun z : (C.Hom (F.obj target) (F.obj (v.obj a))).V =>
    (DGCat.barPair N (vacuumHom (v.comp F) (F.obj target)) a).f (m ⊗ₜ[k] z)) ?_
  exact (F.map_comp target source (v.obj a) u _).trans <|
    congrArg (fun z => C.compL (F.obj target) (F.obj source) (F.obj (v.obj a)) z
      ((F.map target source).f u))
      (F.map_comp source (v.obj a) (v.obj a) x ((v.map a a).f t))

variable {Exterior : Type} [TopologicalSpace Exterior] {T : ThomModel}
  {pt : R.Obj} {vacuum : R.DGFunctor C}
  {read : (s : SurfaceData Exterior) → FramedLift T s → C.Obj}

/-- After any right test, the simple cap summand retracts from the sewn parallel test
in the same cohomological bidegree. The section transports the exterior inclusion through
the inverse of the comparison on cohomology. The marked comparison and closed cap arrows are inputs
(X l.6817–6839, l.7153–7168, F l.254–274). -/
theorem MarkedPageCollar.compareParallel_simple_retract (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : C.Obj}
    (incl : (C.Hom simple (read s lift)).V) (proj : (C.Hom (read s lift) simple).V)
    (hi : (C.Hom simple (read s lift)).d incl = 0) (hp : (C.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (C.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (C.Hom (read s lift) simple).deg 0 0)
    (split : C.compL simple (read s lift) simple proj incl = C.id simple) (N : R.RightModule) :
    let sewn := DGCat.barMap N (H.compareParallel s lift empty)
    let projection := DGCat.barMap N (vacuumHomMap vacuum incl hi di)
    ∃ sectionMap : (DGCat.barTensor N (vacuumHom vacuum simple)).H →ₗ[k]
        (DGCat.barTensor N (H.parallelTest s lift)).H,
      Function.RightInverse sectionMap (projection.comp sewn).mapH ∧
      ∀ h q ξ, ξ ∈ (DGCat.barTensor N (vacuumHom vacuum simple)).Hdeg h q →
        sectionMap ξ ∈ (DGCat.barTensor N (H.parallelTest s lift)).Hdeg h q :=
  let sewn := DGCat.barMap N (H.compareParallel s lift empty)
  let projection := DGCat.barMap N (vacuumHomMap vacuum incl hi di)
  let inclusion := DGCat.barMap N (vacuumHomMap vacuum proj hp dp)
  let quasiIso := H.compareParallel_test s lift empty N
  let e := LinearEquiv.ofBijective sewn.mapH quasiIso
  let retract := vacuumHom_tested_retract vacuum incl proj hi hp di dp split N
  ⟨e.symm.toLinearMap.comp inclusion.mapH,
    fun ξ => calc
      (projection.comp sewn).mapH (e.symm (inclusion.mapH ξ)) =
          projection.mapH (inclusion.mapH ξ) :=
        (GComplex.Hom.mapH_comp projection sewn _).trans
          (congrArg projection.mapH (e.apply_symm_apply (inclusion.mapH ξ)))
      _ = (projection.comp inclusion).mapH ξ := (GComplex.Hom.mapH_comp projection inclusion ξ).symm
      _ = ξ :=
        (congrArg (fun f => f.mapH ξ) retract).trans (GComplex.Hom.mapH_id _ ξ),
    fun _ _ ξ hξ =>
      let ⟨_z, hz, hz'⟩ := quasiIso.exists_mem_Hdeg (inclusion.mapH_mem_Hdeg hξ)
      e.injective (hz'.trans (e.apply_symm_apply (inclusion.mapH ξ)).symm) ▸ hz⟩

end ExoticS4.PageCalculation
