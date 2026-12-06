/-
Transport of integral Thom paths through geometric readings (F l.220–228, 692–713).
-/
module

public import ExoticS4.Lib.Gluing.CutGeometry

/-!
# Relative transport of lifts

A relative homotopy retains both parameters of the Thom trivialization.
Transport through an ambient motion uses the actual complement of the transported balls.
-/

@[expose] public noncomputable section

open Metric Set
open scoped Topology Manifold ContDiff unitInterval

namespace ExoticS4.Cut

open TauCeti

variable {X : ClosedSmooth4}

/-- Regularity of the height in the usual regular-value API (F l.267–280, 692–698). -/
theorem isRegularValue (cut : Cut X) : IsRegularValue (𝓡 4) 𝓘(ℝ, ℝ) cut.f 0 :=
  isRegularValue_iff.2 fun x hx => isRegularPoint_iff.2
    (ContinuousLinearMap.surjective_iff_ne_zero.2 (cut.regular x hx))

/-- The atlas of the actual three-dimensional cutting face (F l.229–236, 267–280). -/
noncomputable instance faceChartedSpace (cut : Cut X) :
    ChartedSpace (Fin 3 → ℝ) cut.Face :=
  regularLevelChartedSpace (fun x _ => (cut.smooth x).of_le (by simp))
    cut.isRegularValue (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)

/-- The regular cutting face is smooth in its induced atlas (F l.229–236). -/
instance faceIsManifold (cut : Cut X) : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ cut.Face :=
  isManifold_regularLevel (by simp) (fun x _ => cut.smooth x)
    cut.isRegularValue (show Module.finrank ℝ E4 - Module.finrank ℝ ℝ = 3 by simp)

end ExoticS4.Cut

namespace ExoticS4.Filling.TransverseAt

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {F : Filling H X o c} {cut : Cut X}

/-- A cleared ball stays on the bank containing its center. This justifies
the center test when retaining a labelled input in a bank (F l.692–701). -/
theorem mem_bank_iff (h : F.TransverseAt cut) (i : Fin F.n) (side : Cut.Side)
    {y : E4} (hy : y ∈ closedBall (0 : E4) 1) :
    F.chart i y ∈ cut.bank side ↔ F.chart i 0 ∈ cut.bank side := by
  let B := closedBall (0 : E4) 1
  let g : E4 → ℝ := cut.f ∘ F.chart i
  have hB : IsPreconnected B := (convex_closedBall (0 : E4) 1).isPreconnected
  have hg : ContinuousOn g B :=
    cut.smooth.continuous.comp_continuousOn (F.isBallChart i).continuousOn
  have h0 : (0 : E4) ∈ B := mem_closedBall_self zero_le_one
  have hn : (0 : ℝ) ∉ g '' B := fun ⟨z, hz, hgz⟩ =>
    Set.disjoint_left.mp (h.balls_clear i) (Set.mem_image_of_mem _ hz) hgz
  have pos {v w : E4} (hv : v ∈ B) (hw : w ∈ B) (hpos : 0 ≤ g v) : 0 < g w :=
    lt_of_not_ge fun hnonpos => hn (hB.intermediate_value hw hv hg ⟨hnonpos, hpos⟩)
  have neg {v w : E4} (hv : v ∈ B) (hw : w ∈ B) (hneg : g v ≤ 0) : g w < 0 :=
    lt_of_not_ge fun hnonneg => hn (hB.intermediate_value hv hw hg ⟨hneg, hnonneg⟩)
  cases side with
  | neg => exact ⟨fun hy' => (neg hy h0 hy').le, fun h0' => (neg h0 hy h0').le⟩
  | pos => exact ⟨fun hy' => (pos hy h0 hy').le, fun h0' => (pos h0 hy h0').le⟩

end ExoticS4.Filling.TransverseAt

namespace ExoticS4.FramedLift

variable {T : ThomModel} {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
  {S : SurfaceData W}

/-- Pullbacks along composed face inclusions restrict the same full path (F l.223–228). -/
theorem pullback_comp {Z : Type} [TopologicalSpace Z] (L : FramedLift T S)
    (f : C(Y, W)) (g : C(Z, Y)) : (L.pullback f).pullback g = L.pullback (f.comp g) :=
  rfl

/-- A homotopy through genuine lifts, fixed on the protected collars
(F l.225–228). Both the normal collapses and the full paths vary jointly
continuously, with both parameters retained on the boundary. -/
structure RelativeHomotopy (L R : FramedLift T S) (fixedRegion : Set W) where
  /-- Lifts throughout the homotopy. -/
  lift : I → FramedLift T S
  collapse_continuous : Continuous (fun z : I × W => (lift z.1).collapse z.2)
  path_continuous : Continuous (fun z : (I × I) × W => (lift z.1.1).path (z.1.2, z.2))
  at_zero : lift 0 = L
  at_one : lift 1 = R
  collapse_fixed : ∀ t x, x ∈ fixedRegion → (lift t).collapse x = L.collapse x
  path_fixed : ∀ t u x, x ∈ fixedRegion → (lift t).path (u, x) = L.path (u, x)

/-- Restrict a homotopy of lifts, including its agreement on the preimage
of every protected collar (F l.225–228, 698–700). -/
def RelativeHomotopy.pullback {L R : FramedLift T S} {P : Set W}
    (h : RelativeHomotopy L R P) (f : C(Y, W)) :
    RelativeHomotopy (L.pullback f) (R.pullback f) (f ⁻¹' P) where
  lift t := (h.lift t).pullback f
  collapse_continuous := h.collapse_continuous.comp
    (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  path_continuous := h.path_continuous.comp
    (continuous_fst.prodMk (f.continuous.comp continuous_snd))
  at_zero := congrArg (·.pullback f) h.at_zero
  at_one := congrArg (·.pullback f) h.at_one
  collapse_fixed := fun t x hx => h.collapse_fixed t (f x) hx
  path_fixed := fun t u x hx => h.path_fixed t u (f x) hx

/-- Change the presentation of the same surface data, retaining the entire
normal collapse and Thom path (F l.223–228). -/
def recast {S' : SurfaceData W} (L : FramedLift T S) (h : S = S') :
    FramedLift T S' := h ▸ L

@[simp] theorem recast_collapse {S' : SurfaceData W} (L : FramedLift T S)
    (h : S = S') (x : W) : (L.recast h).collapse x = L.collapse x := by
  subst S'
  rfl

@[simp] theorem recast_path {S' : SurfaceData W} (L : FramedLift T S)
    (h : S = S') (p : I × W) : (L.recast h).path p = L.path p := by
  subst S'
  rfl

/-- Restrict to one level of a common product collar (F l.223–228, 692–701). -/
def collarSlice (f : C(I × Y, W)) (t : I) : C(Y, W) :=
  f.comp ⟨(t, ·), continuous_const.prodMk continuous_id⟩

/-- When a common product collar reads the same framed sheet, its levels carry
a jointly continuous comparison of lifts. The comparison fixes the whole lift
over the fixed region of the collar (F l.223–228, 692–700). -/
def RelativeHomotopy.ofCollar (L : FramedLift T S) (f : C(I × Y, W))
    {S₀ : SurfaceData Y} (eqSurface : ∀ t, S.pullback (collarSlice f t) = S₀)
    (fixedRegion : Set Y) (fixed : ∀ t x, x ∈ fixedRegion → f (t, x) = f (0, x)) :
    RelativeHomotopy ((L.pullback (collarSlice f 0)).recast (eqSurface 0))
      ((L.pullback (collarSlice f 1)).recast (eqSurface 1)) fixedRegion where
  lift t := (L.pullback (collarSlice f t)).recast (eqSurface t)
  collapse_continuous := (L.collapse.continuous.comp f.continuous).congr
    (fun z => (recast_collapse (L.pullback (collarSlice f z.1)) (eqSurface z.1) z.2).symm)
  path_continuous :=
    (L.path.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      (f.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).congr
    (fun z => (recast_path (L.pullback (collarSlice f z.1.1))
      (eqSurface z.1.1) (z.1.2, z.2)).symm)
  at_zero := rfl
  at_one := rfl
  collapse_fixed t x hx :=
    (recast_collapse _ (eqSurface t) x).trans
      ((congrArg L.collapse (fixed t x hx)).trans
        (recast_collapse (L.pullback (collarSlice f 0)) (eqSurface 0) x).symm)
  path_fixed t u x hx :=
    (recast_path _ (eqSurface t) (u, x)).trans
      ((congrArg (fun y => L.path (u, y)) (fixed t x hx)).trans
        (recast_path (L.pullback (collarSlice f 0)) (eqSurface 0) (u, x)).symm)

end ExoticS4.FramedLift

namespace ExoticS4.Movie

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The inverse ambient map on the actual exterior after a motion
(F l.587–601, 698–701). -/
def moveExterior (F : Filling H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    C((move F Φ).Exterior, F.Exterior) :=
  ⟨fun x => ⟨Φ.final.symm x, fun h => by
    obtain ⟨i, y, hy, hxy⟩ := mem_iUnion.mp h
    exact x.property (mem_iUnion.mpr ⟨i, y, hy,
      (congrArg Φ.final hxy).trans (Φ.final.apply_symm_apply x)⟩)⟩,
    (Φ.final.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- Transport the original Thom collapse and its entire nullhomotopy with a
framed ambient motion of the filling (F l.220–228, 698–701). -/
def moveLift {T : ThomModel} {F : Filling H X o c}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    FramedLift T ((move F Φ).surface.pullback (Subtype.val : (move F Φ).Exterior → X)) :=
  let h : (F.surface.pullback (Subtype.val : F.Exterior → X)).pullback
      (moveExterior F Φ) = (move F Φ).surface.pullback Subtype.val :=
    congrArg (fun carrier => (⟨carrier, F.surface.f ∘ Φ.final.symm ∘ Subtype.val⟩ :
      SurfaceData (move F Φ).Exterior)) <| Set.ext fun x =>
      ⟨fun hx => ⟨Φ.final.symm x, hx, Φ.final.apply_symm_apply x⟩,
        fun ⟨_, hy, hxy⟩ => show Φ.final.symm x ∈ F.surface.carrier from
          (Φ.final.symm_apply_eq.mpr hxy.symm).symm ▸ hy⟩
  h ▸ L.pullback (moveExterior F Φ)

/-- An ambient motion carries the ball enumeration in order, so its signed
isotopy coefficient is one (F l.203–207, 587–601). -/
theorem signedIsotopy_move {k : Type} [CommRing k] (A : LasagnaAlgebra k)
    (F : Filling A.H X o c) (Φ : TauCeti.Diffeotopy (𝓡 4) ∞ X) :
    F.SignedIsotopy A.grade (move F Φ) 1 :=
  .ordered (realizesMotion_move F Φ) strictMono_id

end ExoticS4.Movie
