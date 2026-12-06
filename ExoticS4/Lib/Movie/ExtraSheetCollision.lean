module

public import ExoticS4.Lib.Movie.FrozenCrossing
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Additional sheets at a common projected point

F l.587–601. After a frozen sheet or crossing is written in flag-preserving
coordinates, its source point can be eliminated. Each frozen graph leaves
one scalar equation on the common value. At an active branch retain the
direction of the kernel in one of the two affine charts of the projective
line. This also works when the branch has critical height.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExtraSheetCollision

open Function ContinuousLinearMap TauCeti MeasureTheory
open scoped ContDiff

/-- A decoded spatial first jet: projected value and the two spatial columns. -/
abbrev SheetJet := FlagProjectionSpace × (FlagProjectionSpace × FlagProjectionSpace)

/-- Apply a physical change of target coordinates to the value and both
spatial derivatives of a sheet at a fixed outer time (F l.587–601). -/
def mapJet (φ : FlagProjectionSpace → FlagProjectionSpace) (j : SheetJet) : SheetJet :=
  (φ j.1, fderiv ℝ φ j.1 j.2.1, fderiv ℝ φ j.1 j.2.2)

/-- Passing to frozen-sheet coordinates preserves first-jet freedom.
Variations of the two derivative columns at fixed value are independent
copies of the same invertible target derivative (F l.587–601). -/
theorem isInvertible_mapJet {φ : FlagProjectionSpace → FlagProjectionSpace} {j : SheetJet}
    (smooth : ContDiffAt ℝ ∞ φ j.1) (inv : (fderiv ℝ φ j.1).IsInvertible) :
    (fderiv ℝ (mapJet φ) j).IsInvertible := by
  let D := fderiv ℝ φ j.1
  let T := fderiv ℝ (mapJet φ) j
  have hd := (smooth.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp (f := Prod.fst) j contDiffAt_fst
  have hm : ContDiffAt ℝ ∞ (mapJet φ) j := (smooth.comp j contDiffAt_fst).prodMk
    ((hd.clm_apply contDiffAt_snd.fst).prodMk (hd.clm_apply contDiffAt_snd.snd))
  have hT : HasFDerivAt (mapJet φ) T j := (hm.differentiableAt (by simp)).hasFDerivAt
  have hfst := hT.fst.unique
    ((smooth.differentiableAt (by simp)).hasFDerivAt.comp j hasFDerivAt_fst)
  have hb : HasFDerivAt (fun v : FlagProjectionSpace × FlagProjectionSpace =>
      (mapJet φ (j.1, v)).2) (D.prodMap D) j.2 := (D.prodMap D).hasFDerivAt
  have hcols :=
    (hT.snd.comp (f := fun v => (j.1, v)) j.2 (hasFDerivAt_prodMk_right j.1 j.2)).unique hb
  apply (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr
  apply (injective_iff_map_eq_zero T).mpr
  intro v hv
  have hx : v.1 = 0 := inv.injective
    ((DFunLike.congr_fun hfst v).symm.trans ((congrArg Prod.fst hv).trans D.map_zero.symm))
  have he : ((0, v.2) : SheetJet) = v := Prod.ext hx.symm rfl
  have hzero : D.prodMap D v.2 = 0 :=
    (DFunLike.congr_fun hcols v.2).symm.trans (congrArg Prod.snd ((congrArg T he).trans hv))
  exact Prod.ext hx (Prod.ext (inv.injective ((congrArg Prod.fst hzero).trans D.map_zero.symm))
    (inv.injective ((congrArg Prod.snd hzero).trans D.map_zero.symm)))

/-- There are three rows per active non-anchor, one per frozen sheet, three
per marked branch direction and two per marked height-critical source. -/
abbrev Normals (k f b h : ℕ) :=
  (Fin k → FlagProjectionSpace) × (Fin f → ℝ) ×
    (Fin b → FlagProjectionSpace) × (Fin h → FlagSourcePlane)

variable {k f b h : ℕ}

private abbrev Jets (k : ℕ) := Fin (k + 1) → SheetJet

/-- The common-point and marked-derivative equations on independent active
jets. A branch and a height test in this chart use different marked sources.
For a branch with critical height at the same source a different chart is
needed (F l.599–601). -/
def rows (frozen : FlagProjectionSpace →L[ℝ] (Fin f → ℝ))
    (mark : (Fin b ⊕ Fin h) ↪ Fin (k + 1)) (swap : Fin b → Bool) (slope : Fin b → ℝ) :
    (Fin (k + 1) → SheetJet) →L[ℝ] Normals k f b h :=
  let val (i : Fin (k + 1)) := (fst ℝ FlagProjectionSpace _).comp (proj (φ := fun _ => SheetJet) i)
  let cols (i : Fin (k + 1)) := (snd ℝ FlagProjectionSpace _).comp (proj (φ := fun _ => SheetJet) i)
  let dx (i : Fin (k + 1)) := (fst ℝ FlagProjectionSpace _).comp (cols i)
  let dy (i : Fin (k + 1)) := (snd ℝ FlagProjectionSpace _).comp (cols i)
  let height := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
  let branch (i : Fin b) :=
    let j := mark (.inl i)
    if swap i then dy j + slope i • dx j else dx j + slope i • dy j
  let critical (i : Fin h) :=
    let j := mark (.inr i)
    (height.comp (dx j)).prod (height.comp (dy j))
  (pi fun i : Fin k => val i.succ - val 0).prod
    ((frozen.comp (val 0)).prod ((pi branch).prod (pi critical)))

/-- The joint rank includes the extra value and derivative rows. The free
active anchor controls the fixed sheets, the remaining values control
differences, and the marked columns control the remaining normals (F l.599–601). -/
theorem surjective_rows {frozen : FlagProjectionSpace →L[ℝ] (Fin f → ℝ)}
    (hf : Surjective frozen) (mark : (Fin b ⊕ Fin h) ↪ Fin (k + 1))
    (swap : Fin b → Bool) (slope : Fin b → ℝ) :
    Surjective (rows frozen mark swap slope) := by
  rintro ⟨v, n, br, cr⟩
  obtain ⟨a, ha⟩ := hf n
  let values : Fin (k + 1) → FlagProjectionSpace := Fin.cases a (fun j => v j + a)
  let prescribed : Fin b ⊕ Fin h → FlagProjectionSpace × FlagProjectionSpace :=
    Sum.elim (fun i => if swap i then (0, br i) else (br i, 0))
      (fun i => ((0, 0, (cr i).1), (0, 0, (cr i).2)))
  let cols := extend mark prescribed (fun _ => 0)
  have hc (i) : cols (mark i) = prescribed i := mark.injective.extend_apply _ _ i
  let J : Jets k := fun i => (values i, cols i)
  refine ⟨J, Prod.ext (funext fun i => ?_) (Prod.ext ha
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))⟩
  · exact add_sub_cancel_right (v i) a
  · cases hs : swap i <;> simp [rows, J, hc, prescribed, hs]
  · change ((cols (mark (.inr i))).1.2.2, (cols (mark (.inr i))).2.2.2) = _
    rw [hc]
    rfl

/-- Append a distinct active sheet to an arbitrary already checked event.
Its independent value supplies the three new differences without changing
any higher-order normal of the primary event (F l.599–601). -/
theorem rank_with_extra_active {J R : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup R] [NormedSpace ℝ R] (primary : J →L[ℝ] R)
    (point : J →L[ℝ] FlagProjectionSpace)
    (rank : Surjective primary) :
    Surjective (fun v : J × SheetJet => (primary v.1, v.2.1 - point v.1)) :=
  fun ⟨u, w⟩ => let ⟨j, hj⟩ := rank u
    ⟨(j, w + point j, 0, 0), Prod.ext hj (add_sub_cancel_right _ _)⟩

/-- An already isolated event has as many base equations as configuration
variables. Each additional active sheet costs three rows for its two new
source variables. Each regular frozen sheet costs one scalar row after
eliminating its source. Either excess excludes a regular zero (F l.599–601). -/
theorem no_extra_at_isolated_event {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    (dim : Module.finrank ℝ E = Module.finrank ℝ R) {active frozen : ℕ}
    (extra : 0 < active + frozen)
    (F : E × (Fin active → FlagSourcePlane) →
      R × (Fin active → FlagProjectionSpace) × (Fin frozen → ℝ)) (p)
    (regular : F p = 0 → Surjective (fderiv ℝ F p)) : F p ≠ 0 := fun hz =>
  have bound := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ F p).toLinearMap) (regular hz)
  by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_prod,
       Module.finrank_pi_fintype, dim] at bound; omega

/-- The two kernel charts cover every branch of a projected immersion.
The slope variable costs one dimension, whereas its vanishing projected
velocity imposes three equations (F l.599–601). -/
theorem not_injective_iff_direction_zero (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) :
    ¬ Injective L ↔ ∃ t : ℝ, L (1, t) = 0 ∨ L (t, 1) = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := not_forall.mp (mt (injective_iff_map_eq_zero L).mpr h) |>.imp
      (fun _ => Classical.not_imp.mp)
    by_cases hx : v.1 = 0
    · have hy : v.2 ≠ 0 := fun he => hn (Prod.ext hx he)
      have he : v.2⁻¹ • v = (0, 1) := Prod.ext (by simp [hx]) (by simp [hy])
      exact ⟨0, Or.inr (he ▸ (map_smul L _ _).trans (by rw [hv, smul_zero]))⟩
    · have he : v.1⁻¹ • v = (1, v.1⁻¹ * v.2) := Prod.ext (by simp [hx]) rfl
      exact ⟨_, Or.inl (he ▸ (map_smul L _ _).trans (by rw [hv, smul_zero]))⟩
  · rintro ⟨t, h | h⟩ hi
    · exact one_ne_zero (congrArg Prod.fst (hi (h.trans L.map_zero.symm)))
    · exact one_ne_zero (congrArg Prod.snd (hi (h.trans L.map_zero.symm)))

/-- At a regular parameter a negative-dimensional extra-sheet collision is
empty. Eliminating a frozen sheet removes its two source coordinates and
leaves one normal row. Two branch clusters, a branch plus two other sheets,
a height-critical triple and a quintuple each satisfy the inequality
(F l.599–601). -/
theorem no_zero_of_regular
    (F : (ℝ × (Fin (k + 1) → FlagSourcePlane) × (Fin b → ℝ)) → Normals k f b h)
    (p : ℝ × (Fin (k + 1) → FlagSourcePlane) × (Fin b → ℝ))
    (regular : F p = 0 → Surjective (fderiv ℝ F p))
    (excess : 4 < (k + 1 + f) + 2 * (b + h)) : F p ≠ 0 := fun zero =>
  have dim := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ F p).toLinearMap) (regular zero)
  by simp [Normals, FlagProjectionSpace, FlagSourcePlane, Module.finrank_prod,
       Module.finrank_pi_fintype] at dim; omega

/-- The branch slopes are configuration variables, not independent
perturbations. Their variation preserves smoothness of the incidence equations. -/
private theorem smooth_rows (frozen : FlagProjectionSpace →L[ℝ] (Fin f → ℝ))
    (mark : (Fin b ⊕ Fin h) ↪ Fin (k + 1)) (swap : Fin b → Bool) :
    ContDiff ℝ ∞ (fun p : (Fin b → ℝ) × Jets k => rows frozen mark swap p.1 p.2) := by
  let sheet (j : Fin (k + 1)) : (Fin b → ℝ) × Jets k → SheetJet := fun z => z.2 j
  have hs (j) : ContDiff ℝ ∞ (sheet j) :=
    (proj (R := ℝ) (φ := fun _ : Fin (k + 1) => SheetJet) j).contDiff.comp contDiff_snd
  have branch (i : Fin b) := (hs (mark (.inl i))).snd
  have scalar (i : Fin b) : ContDiff ℝ ∞ (fun z : (Fin b → ℝ) × Jets k => z.1 i) :=
    (proj (R := ℝ) (φ := fun _ : Fin b => ℝ) i).contDiff.comp contDiff_fst
  refine (contDiff_pi.mpr fun i : Fin k => (hs i.succ).fst.sub (hs 0).fst).prodMk
    ((frozen.contDiff.comp (hs 0).fst).prodMk ((contDiff_pi.mpr fun i : Fin b => ?_).prodMk
      (contDiff_pi.mpr fun i : Fin h => ((hs (mark (.inr i))).snd.fst.snd.snd).prodMk
        ((hs (mark (.inr i))).snd.snd.snd.snd))))
  cases hi : swap i
  · simpa [rows, hi, sheet] using (branch i).fst.add ((scalar i).smul (branch i).snd)
  · simpa [rows, hi, sheet] using (branch i).snd.add ((scalar i).smul (branch i).fst)

/-- At almost every common coefficient the listed unwanted collisions are absent
throughout the chart. The input is the coefficient rank for the active first
jets, after passing to the fixed-sheet coordinates. It does not assume rank
of the collision equations (F l.587–601). -/
theorem ae_avoid_extra_sheets {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [CompleteSpace P] [MeasurableSpace P] [BorelSpace P]
    {frozen : FlagProjectionSpace →L[ℝ] (Fin f → ℝ)} (hf : Surjective frozen)
    (mark : (Fin b ⊕ Fin h) ↪ Fin (k + 1)) (swap : Fin b → Bool)
    (jet : (ℝ × (Fin (k + 1) → FlagSourcePlane) × (Fin b → ℝ)) × P → Fin (k + 1) → SheetJet)
    (U : Set ((ℝ × (Fin (k + 1) → FlagSourcePlane) × (Fin b → ℝ)) × P))
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ jet z)
    (rank : ∀ z ∈ U, Surjective (fderiv ℝ (fun a => jet (z.1, a)) z.2))
    (excess : 4 < (k + 1 + f) + 2 * (b + h)) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ q, (q, a) ∈ U →
      rows frozen mark swap q.2.2 (jet (q, a)) ≠ 0 := by
  let E := ℝ × (Fin (k + 1) → FlagSourcePlane) × (Fin b → ℝ)
  let F (z : E × P) := rows frozen mark swap z.1.2.2 (jet z)
  have slope : ContDiff ℝ ∞ (fun z : E × P => z.1.2.2) := contDiff_fst.snd.snd
  have hs z (hz : z ∈ U) : ContDiffAt ℝ ∞ F z :=
    (smooth_rows frozen mark swap).contDiffAt.comp (f := fun t : E × P => (t.1.2.2, jet t)) z
      (slope.contDiffAt.prodMk (smooth z hz))
  have full z (hz : z ∈ U) : Surjective (fderiv ℝ F z) := by
    let R := rows frozen mark swap z.1.2.2
    have hj := (smooth z hz).differentiableAt (by simp)
    have hd := R.hasFDerivAt.comp z.2
      (hj.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt).hasFDerivAt
    have he := (fderiv_slice_right ((hs z hz).differentiableAt (by simp))).symm.trans hd.fderiv
    exact Surjective.of_comp (f := fderiv ℝ F z) (g := inr ℝ _ _)
      (show Surjective ((fderiv ℝ F z).comp (inr ℝ _ _)) from
        he.symm ▸ (surjective_rows hf mark swap _).comp (rank z hz))
  filter_upwards [ae_isRegularParameterOn Measure.addHaar (f := F) (U := U) (c := 0)
    (fun z hz _ => hs z hz) (fun z hz _ => full z hz) (by simp)] with a ha
  exact fun q hq => no_zero_of_regular (fun t => F (t, a)) q
    (fun he => (fderiv_slice_left ((hs _ hq).differentiableAt (by simp))).symm ▸
      (isRegularParameterOn_iff.mp ha) q hq he) excess

end ExoticS4.Movie.ExtraSheetCollision
