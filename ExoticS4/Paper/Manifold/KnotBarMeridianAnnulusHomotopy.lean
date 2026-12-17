import ExoticS4.Paper.Manifold.KnotBarExteriorCuffWords

/-!
# The actual C7 leg loops and their meridian annulus homotopies

Lift the explicit four-sided meridian loop to its embedded rectangular
circle and move it across the already constructed annulus. Naturality of
the homotopy trace compares the actual leg circle with the central cuff,
including the moving basepoint (X 1493–1496).
-/

open AbstractSimplicialComplex Set Topology TauCeti
open scoped unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen

noncomputable section
namespace ExoticS4.KnotBar.Pants

/-- The meridian loop's reference corner is the specified rectangular
circle basepoint (X 1493–1496). -/
theorem exteriorMeridianCuff_base {n : ℕ} (e : Edge n) :
    exteriorMeridianCuff e RectangularCircle.base = exteriorMeridianCorner e false false := by
  apply Subtype.ext
  change truncatedEdgeBand e (RectangularCircle.coord RectangularCircle.base) = _
  rw [RectangularCircle.coord_base]
  rfl

/-- The explicit four-sided loop in the parameter circle of the actual
meridian. Its placement is exactly `exteriorMeridianLoop`, not an
independently chosen loop with the same image (X 1493–1496). -/
def exteriorMeridianParameterLoop {n : ℕ} (e : Edge n) :
    Path RectangularCircle.base RectangularCircle.base :=
  let h := (isClosedEmbedding_exteriorMeridianCuff e).isEmbedding.toHomeomorph
  let p : Path (h RectangularCircle.base) (h RectangularCircle.base) :=
    { toFun := fun t => ⟨exteriorMeridianLoop e t,
        range_exteriorMeridianLoop e ▸ mem_range_self t⟩
      continuous_toFun := (exteriorMeridianLoop e).continuous.subtype_mk _
      source' := Subtype.ext ((exteriorMeridianLoop e).source.trans
        (exteriorMeridianCuff_base e).symm)
      target' := Subtype.ext ((exteriorMeridianLoop e).target.trans
        (exteriorMeridianCuff_base e).symm) }
  (p.map h.symm.continuous).cast (h.symm_apply_apply _).symm (h.symm_apply_apply _).symm

/-- Exact factorization of the already based rectangular meridian
through its embedded circle parametrization (X 1493–1496). -/
theorem exteriorMeridianParameterLoop_place {n : ℕ} (e : Edge n) (t : I) :
    exteriorMeridianCuff e (exteriorMeridianParameterLoop e t) = exteriorMeridianLoop e t := by
  let h := (isClosedEmbedding_exteriorMeridianCuff e).isEmbedding.toHomeomorph
  exact congrArg Subtype.val (h.apply_symm_apply
    ⟨exteriorMeridianLoop e t, range_exteriorMeridianLoop e ▸ mem_range_self t⟩)

/-- The explicit parameter loop traverses the whole rectangular circle
(X 1493–1496). -/
theorem exteriorMeridianParameterLoop_surjective {n : ℕ} (e : Edge n) :
    Function.Surjective (exteriorMeridianParameterLoop e) := by
  intro a
  obtain ⟨t, ht⟩ := (range_exteriorMeridianLoop e).symm ▸
    (mem_range_self a : exteriorMeridianCuff e a ∈ range (exteriorMeridianCuff e))
  exact ⟨t, (isClosedEmbedding_exteriorMeridianCuff e).injective
    ((exteriorMeridianParameterLoop_place e t).trans ht)⟩

/-- A fixed level of the actual meridian annulus, as a continuous map
into the actual boundary (X 1493–1496). -/
def exteriorMeridianLevel {n : ℕ} (e : Edge n) (r : I) :
    C(RectangularCircle.Rim, frontier (closedFacePrismUnion n)) :=
  ⟨fun a => exteriorMeridianAnnulus e (a, r),
    (continuous_exteriorMeridianAnnulus e).comp (continuous_id.prodMk continuous_const)⟩

/-- The actual loop on each annulus level, with its moving corner
basepoint (X 1493–1496). -/
def exteriorMeridianLevelLoop {n : ℕ} (e : Edge n) (r : I) :
    Path (exteriorMeridianLevel e r RectangularCircle.base)
      (exteriorMeridianLevel e r RectangularCircle.base) :=
  (exteriorMeridianParameterLoop e).map (exteriorMeridianLevel e r).continuous

/-- The actual central level loop is pointwise the original explicit
four-sided cuff loop (X 1493–1496). -/
theorem exteriorMeridianLevelLoop_middle {n : ℕ} (e : Edge n) (t : I) :
    exteriorMeridianLevelLoop e meridianMiddle t = exteriorMeridianLoop e t :=
  (exteriorMeridianAnnulus_middle e _).trans (exteriorMeridianParameterLoop_place e t)

/-- Move the whole parametrized meridian to a chosen level inside its
actual annulus (X 1493–1496). -/
def exteriorMeridianLevelHomotopy {n : ℕ} (e : Edge n) (r : I) :
    (exteriorMeridianLevel e meridianMiddle).Homotopy (exteriorMeridianLevel e r) where
  toFun p := exteriorMeridianAnnulus e
    (p.2, Icc.convexComb meridianMiddle r p.1)
  continuous_toFun := (continuous_exteriorMeridianAnnulus e).comp
    (continuous_snd.prodMk (Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_fst))))
  map_zero_left _ := congrArg (fun u => exteriorMeridianAnnulus e (_, u))
    (Icc.convexComb_zero _ _)
  map_one_left _ := congrArg (fun u => exteriorMeridianAnnulus e (_, u))
    (Icc.convexComb_one _ _)

/-- The homotopy trace conjugates an actual annulus-level loop to the
central meridian, inside the actual boundary (X 1493–1496). -/
theorem exteriorMeridianLevelLoop_trace {n : ℕ} (e : Edge n) (r : I) :
    let H := exteriorMeridianLevelHomotopy e r
    Path.Homotopic.Quotient.mk (exteriorMeridianLevelLoop e meridianMiddle) =
      Path.Homotopic.Quotient.mk (H.evalAt RectangularCircle.base) ▷
        Path.Homotopic.Quotient.mk (exteriorMeridianLevelLoop e r) ▷
          (Path.Homotopic.Quotient.mk (H.evalAt RectangularCircle.base)).symm := by
  dsimp only
  have h := Path.Homotopic.Quotient.map_trans_evalAt (exteriorMeridianLevelHomotopy e r)
    (Path.Homotopic.Quotient.mk (exteriorMeridianParameterLoop e))
  have h' := congrArg (fun p => p ▷
    (Path.Homotopic.Quotient.mk
      ((exteriorMeridianLevelHomotopy e r).evalAt RectangularCircle.base)).symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, right_cancelled,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.mk_map, exteriorMeridianLevelLoop] using h'

end ExoticS4.KnotBar.Pants
