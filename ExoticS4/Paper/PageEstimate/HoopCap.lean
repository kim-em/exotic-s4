module

public import ExoticS4.Paper.PageEstimate.CapCoend
public import ExoticS4.Paper.PageEstimate.MarkedCollarTest

/-! # The cap action of the reflected hoop saddle -/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {D P Q : DGCat k}

/-- The cap action of a shifted saddle from `y'` to `y`. The boundary
arrow goes from `(y,x)` to `(y',x)` and acts contravariantly on the cap
(X l.6813–6831, l.7377–7387). -/
def hoopCapMap (i : D.DGFunctor P) (j : D.DGFunctor Q) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (closed : (Q.Hom y' y).d s = 0)
    (degree : s ∈ (Q.Hom y' y).deg 0 0) :
    GComplex.Hom ((capBank i).tensorObj (.ofFunctor j) x y')
      ((capBank i).tensorObj (.ofFunctor j) x y) where
  f := (capBank i).barActL (.ofFunctor j) x y' y s
  comm := LinearMap.ext fun z => by
    have hs : (Q.Hom y' y).sgn s = s := by
      simpa only [Int.negOnePow_zero, Units.val_one, one_smul] using
        (Q.Hom y' y).sgn_deg 0 0 s degree
    simpa only [LinearMap.comp_apply, closed, hs, map_zero, LinearMap.zero_apply, zero_add] using
      ((capBank i).d_barActL (.ofFunctor j) x y' y s z).symm
  deg_le h q _ hz := (capBank i).barActL_mem (.ofFunctor j) x y' y degree hz
    (zero_add h) (zero_add q)

/-- The cap keeps the same page entry and composes the saddle with the active
coefficient. In particular the passive bank's coefficient is unchanged
(X l.6822–6831, F l.267–279). -/
theorem hoopCapMap_pair (i : D.DGFunctor P) (j : D.DGFunctor Q) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (closed : (Q.Hom y' y).d s = 0)
    (degree : s ∈ (Q.Hom y' y).deg 0 0) (z : D.Obj)
    (g : (Q.Hom (j.obj z) y').V) (f : (P.Hom x (i.obj z)).V) :
    (hoopCapMap i j x s closed degree).f
      ((barPair ((Bimodule.ofFunctor j).right y') ((capBank i).left x) z).f (g ⊗ₜ[k] f)) =
      (barPair ((Bimodule.ofFunctor j).right y) ((capBank i).left x) z).f
        (Q.compL (j.obj z) y' y s g ⊗ₜ[k] f) :=
  barMapFirst_incl _ _ 0 _ |>.trans (congrArg (barLayerIncl _ _ 0)
    (mapFirstLayerW_gen _ _ _ _ _))

/-- The two opposite bends read the cap action as postcomposition with
`i(r(s))` on every chain in (11.2), with the normalized adjunction supplied
by the marked page placements (X l.6822–6831, F l.251–274). -/
theorem hoopCapMap_mate (i : D.DGFunctor P) {j : D.DGFunctor Q}
    {r : Q.DGFunctor D} (adj : NormalizedAdjunction j r) (x : P.Obj)
    {y' y : Q.Obj} (s : (Q.Hom y' y).V) (closed : (Q.Hom y' y).d s = 0)
    (degree : s ∈ (Q.Hom y' y).deg 0 0)
    (z : ((capBank i).tensorObj (.ofFunctor j) x y').V) :
    ((capCoendComparison i adj).app x y).f ((hoopCapMap i j x s closed degree).f z) =
      P.compL x (i.obj (r.obj y')) (i.obj (r.obj y))
        ((i.map (r.obj y') (r.obj y)).f ((r.map y' y).f s))
        (((capCoendComparison i adj).app x y').f z) := by
  have h := (capCoendComparison i adj).natural_left x y' y s z
  change ((capCoendComparison i adj).app x y).f
      (TensorProduct.lift ((capBank i).barActL (.ofFunctor j) x y' y) (s ⊗ₜ[k] z)) = _ at h
  rw [TensorProduct.lift.tmul] at h
  exact h

variable {R E : DGCat k} {T : ThomModel} {Exterior : Type} [TopologicalSpace Exterior]
  {pt : R.Obj} {vacuum : R.DGFunctor E}
  {read : (s : SurfaceData Exterior) → FramedLift T s → E.Obj}

/-- The marked collar test passes the row's bound to its simple label using
the given closed cap splitting over the same localized vacuum action
(X l.6833–6839, l.7153–7168). -/
theorem MarkedPageCollar.simple_cohGE (H : MarkedPageCollar pt vacuum read)
    (s : SurfaceData Exterior) (lift : FramedLift T s) (empty : H.annuli.HasEmptyStrips s lift)
    {simple : E.Obj} (incl : (E.Hom simple (read s lift)).V) (proj : (E.Hom (read s lift) simple).V)
    (hi : (E.Hom simple (read s lift)).d incl = 0) (hp : (E.Hom (read s lift) simple).d proj = 0)
    (di : incl ∈ (E.Hom simple (read s lift)).deg 0 0)
    (dp : proj ∈ (E.Hom (read s lift) simple).deg 0 0)
    (split : E.compL simple (read s lift) simple proj incl = E.id simple)
    (N : R.RightModule) (n : ℤ) (bound : (barTensor N (H.parallelTest s lift)).CohGE n) :
    (barTensor N (vacuumHom vacuum simple)).CohGE n := by
  obtain ⟨sectionMap, section_id, section_deg⟩ :=
    H.compareParallel_simple_retract s lift empty incl proj hi hp di dp split N
  refine GComplex.cohGE_iff.mpr fun h q low => (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
  have hz : sectionMap ξ = 0 := (Submodule.eq_bot_iff _).mp
    (GComplex.cohGE_iff.mp bound h q low) (sectionMap ξ) (section_deg h q ξ hξ)
  exact (section_id ξ).symm.trans (hz ▸ map_zero _)

end ExoticS4.PageCalculation
