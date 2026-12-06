module

public import ExoticS4.Lib.Movie.FlagGeneric
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Incidence ranks at critical points of outer time

F l.587–601. A regular scalar equation in a sheet graph has the same
spatial Hessian, up to a nonzero scalar, as its solved time at a critical
point. The same computation applies to the MM1/2 boundary equation, the
two-sheet difference for MM3/4, and the third sheet restricted to a
transverse still crossing for MM5.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recover the time minor, all spatial first derivatives and the entire
spatial Hessian of the raw equation from its smooth incidence graph.
For MM1/2 this is applied on the boundary, with height as the parameter.
For MM3/4 it also transfers the non-null constant-height tangent test.
For MM5 the spatial parameter is the common movie height (F l.599–601). -/
theorem confluence_graph_minors {F : ℝ × E → ℝ} {S : E → ℝ}
    (hF : ContDiffAt ℝ 2 F (S 0, 0)) (hS : ContDiffAt ℝ 2 S 0)
    (root : (fun x => F (S x, x)) =ᶠ[𝓝 0] fun _ => 0)
    (rank : fderiv ℝ F (S 0, 0) ≠ 0) (critical : fderiv ℝ S 0 = 0) :
    let L := fderiv ℝ F (S 0, 0)
    L (1, 0) ≠ 0 ∧ (∀ v, L (0, v) = 0) ∧ ∀ v w : E,
      fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, w) =
        -(L (1, 0) * fderiv ℝ (fderiv ℝ S) 0 v w) :=
  let g (x : E) := (S x, x)
  let L := fderiv ℝ F (S 0, 0)
  have hg : ContDiffAt ℝ 2 g 0 := hS.prodMk contDiffAt_id
  have dgraph : HasFDerivAt g ((fderiv ℝ S 0).prod (ContinuousLinearMap.id ℝ E)) 0 :=
    (hS.differentiableAt (by decide)).hasFDerivAt.prodMk (hasFDerivAt_id 0)
  have dg (v : E) : fderiv ℝ g 0 v = (0, v) := by
    simp [dgraph.fderiv, critical]
  have root' : F ∘ g =ᶠ[𝓝 0] fun _ => 0 := root
  have vertical (v : E) : L (0, v) = 0 :=
    have dz : fderiv ℝ (F ∘ g) 0 = 0 := root'.fderiv_eq.trans (fderiv_const_apply _)
    have chain := fderiv_comp 0 (f := g) (g := F)
      (hF.differentiableAt (by decide)) (hg.differentiableAt (by decide))
    by simpa only [ContinuousLinearMap.comp_apply, dg, zero_apply] using
      (DFunLike.congr_fun (chain.symm.trans dz) v)
  have split (u : ℝ) (v : E) : L (u, v) = u * L (1, 0) :=
    have eqn : (u, v) = u • ((1, 0) : ℝ × E) + (0, v) := by simp
    by rw [eqn, map_add, map_smul, vertical, add_zero, smul_eq_mul]
  have unit : L (1, 0) ≠ 0 := fun bad => rank (ContinuousLinearMap.ext
    fun z => (split z.1 z.2).trans (by simp [bad]))
  ⟨unit, vertical, fun v w =>
    let a := fderiv ℝ (fderiv ℝ g) 0 v w
    have ha : a.1 = fderiv ℝ (fderiv ℝ S) 0 v w :=
      ((ContinuousLinearMap.fst ℝ ℝ E).fderiv_fderiv_comp_apply hg v w).symm
    have hzero : fderiv ℝ (fderiv ℝ (F ∘ g)) 0 v w = 0 := by
      simp [root'.fderiv.fderiv_eq]
    have eqn := TauCeti.fderiv_fderiv_comp_apply (φ := g) hF hg v w
    have sum : fderiv ℝ (fderiv ℝ F) (S 0, 0) (0, v) (0, w) + a.1 * L (1, 0) = 0 :=
      calc
        _ = fderiv ℝ (fderiv ℝ F) (g 0) (0, v) (0, w) + L a :=
          congrArg (_ + ·) (split a.1 a.2).symm
        _ = 0 := by simpa only [dg] using eqn.symm.trans hzero
    by linarith only [ha ▸ sum]⟩

/-- Before splitting a height-regular branch, suppose the two physical
minors vanish along its boundary curve, with stationary outer time and
nonzero height velocity there. Full family rank already gives an invertible
(time, depth) minor. In coordinates (s,t,v) the depth column is the
projected kernel acceleration (Xᵥᵥ,Yᵥᵥ), so a Morse splitting direction
exists (F l.587–601, MM1/2). -/
theorem branch_fold_time_depth_minor {K : ℝ × FlagSourcePlane → FlagSourcePlane}
    {γ : ℝ → ℝ × FlagSourcePlane} (hK : DifferentiableAt ℝ K (γ 0))
    (hγ : DifferentiableAt ℝ γ 0) (zeros : K ∘ γ =ᶠ[𝓝 0] fun _ => 0)
    (rank : Surjective (fderiv ℝ K (γ 0))) (ht : (deriv γ 0).1 = 0)
    (hh : (deriv γ 0).2.1 ≠ 0) :
    let I := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((0 : FlagSourcePlane →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((fderiv ℝ K (γ 0)).comp I).IsInvertible :=
  let L := fderiv ℝ K (γ 0)
  let u := deriv γ 0
  have du : L u = 0 :=
    (hK.hasFDerivAt.comp_hasDerivAt 0 hγ.hasDerivAt).unique
      ((hasDerivAt_const 0 (0 : FlagSourcePlane)).congr_of_eventuallyEq zeros)
  (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq rfl).mpr fun y =>
    let ⟨v, hv⟩ := rank y
    let a := v.2.1 / u.2.1
    let w := v - a • u
    have hw : w.2.1 = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hh).symm
    have same : (v.1, (0 : ℝ), w.2.2) = w :=
      Prod.ext (by simp [w, u, ht]) (Prod.ext hw.symm rfl)
    ⟨(v.1, w.2.2), (congrArg L same).trans
      (show L (v - a • u) = y by rw [map_sub, map_smul, du, smul_zero, sub_zero, hv])⟩

/-- In a split MM1/2 chart the first projection minor is `2v`. Family
transversality is equivalent to a nonzero boundary differential of the
other minor, regardless of its inward derivative (F l.587–601). -/
theorem branch_fold_rank_iff {K : FlagSourcePlane × ℝ → ℝ} (hK : DifferentiableAt ℝ K 0) :
    Surjective (fderiv ℝ (fun z : FlagSourcePlane × ℝ => (2 * z.2, K z)) 0) ↔
      fderiv ℝ (fun w : FlagSourcePlane => K (w, 0)) 0 ≠ 0 :=
  let L := fderiv ℝ K 0
  let B := fderiv ℝ (fun w : FlagSourcePlane => K (w, 0)) 0
  let m (z : FlagSourcePlane × ℝ) := (2 * z.2, K z)
  have dm (v : FlagSourcePlane × ℝ) : fderiv ℝ m 0 v = (2 * v.2, L v) :=
    DFunLike.congr_fun ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : FlagSourcePlane × ℝ))).const_mul 2
      |>.prodMk hK.hasFDerivAt).fderiv v
  have db (v : FlagSourcePlane) : B v = L (v, 0) :=
    DFunLike.congr_fun (hK.hasFDerivAt.comp (f := fun w : FlagSourcePlane => (w, 0))
      0 (hasFDerivAt_prodMk_left (𝕜 := ℝ) 0 0)).fderiv v
  ⟨fun sur zero =>
    let ⟨v, hv⟩ := sur (0, 1)
    have he := (dm v).symm.trans hv
    have hz : v.2 = 0 := by linarith only [show 2 * v.2 = 0 from congrArg Prod.fst he]
    have ne : L (v.1, 0) = 1 := hz ▸ (show L (v.1, v.2) = 1 from congrArg Prod.snd he)
    zero_ne_one ((DFunLike.congr_fun zero v.1).symm.trans ((db v.1).trans ne)),
    fun nonzero y =>
      let r := y.1 / 2
      let ⟨w, hw⟩ := (LinearMap.surjective_iff_ne_zero (f := B.toLinearMap)).2
        (fun h => nonzero (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v))
        (y.2 - L (0, r))
      have val : L (w, r) = y.2 := calc
        _ = L ((w, 0) + (0, r)) := by simp
        _ = y.2 := by rw [map_add, ← db, show B w = _ from hw, sub_add_cancel]
      ⟨(w, r), (dm _).trans (Prod.ext (by dsimp [r]; ring) val)⟩⟩

/-- In graph coordinates add an affine displacement to one free sheet.
At the marked point its value and all spatial first derivatives vary
independently. These are the normal rows for the three confluence tests
(F l.587–601); on a branch one multiplies the displacement by signed depth
before taking the odd divided difference. -/
theorem confluence_affine_jet_rank {F : E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x) :
    let pert (c : ℝ × (E →L[ℝ] ℝ)) (z : E) := F z + c.1 + c.2 (z - x)
    Surjective (fderiv ℝ (fun c => (pert c x, fderiv ℝ (pert c) x)) 0) :=
  let pert (c : ℝ × (E →L[ℝ] ℝ)) (z : E) := F z + c.1 + c.2 (z - x)
  have jet (c : ℝ × (E →L[ℝ] ℝ)) : (pert c x, fderiv ℝ (pert c) x) = (F x, fderiv ℝ F x) + c :=
    Prod.ext (by simp [pert]) (by
      simpa [pert, Pi.add_def, Function.comp_def] using ((hF.hasFDerivAt.add_const c.1).add
        (c.2.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))).fderiv)
  have d := (hasFDerivAt_id (0 : ℝ × (E →L[ℝ] ℝ))).const_add (F x, fderiv ℝ F x)
  have derivative := (d.congr_of_eventuallyEq (Filter.Eventually.of_forall jet)).fderiv
  fun y => ⟨y, (DFunLike.congr_fun derivative y : _ = y)⟩

/-- In physical sheet coordinates `(x,t)`, the four rows in the still-pair
test are projection difference and the first height. Their rank is four
exactly when the two still slopes differ (F l.599–601, MM5). -/
theorem still_graph_pair_rank_iff {f g : FlagSourcePlane → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    let eqn (z : FlagSourcePlane × FlagSourcePlane) :=
      ((z.2.1 - z.1.1, g z.2 - f z.1, z.2.2 - z.1.2), z.1.2)
    Surjective (fderiv ℝ eqn 0) ↔ fderiv ℝ g 0 (1, 0) - fderiv ℝ f 0 (1, 0) ≠ 0 :=
  let D := fderiv ℝ f 0
  let J := fderiv ℝ g 0
  let Δ := J (1, 0) - D (1, 0)
  let eqn (z : FlagSourcePlane × FlagSourcePlane) :=
    ((z.2.1 - z.1.1, g z.2 - f z.1, z.2.2 - z.1.2), z.1.2)
  let a := ContinuousLinearMap.fst ℝ FlagSourcePlane FlagSourcePlane
  let b := ContinuousLinearMap.snd ℝ FlagSourcePlane FlagSourcePlane
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let t := ContinuousLinearMap.snd ℝ ℝ ℝ
  have diff (v : FlagSourcePlane × FlagSourcePlane) : fderiv ℝ eqn 0 v =
      ((v.2.1 - v.1.1, J v.2 - D v.1, v.2.2 - v.1.2), v.1.2) :=
    let dx := (x.comp b).hasFDerivAt (x := 0) |>.sub (x.comp a).hasFDerivAt
    let dy := (hg.hasFDerivAt.comp (f := b) 0 b.hasFDerivAt).sub
      (hf.hasFDerivAt.comp (f := a) 0 a.hasFDerivAt)
    let dt := (t.comp b).hasFDerivAt (x := 0) |>.sub (t.comp a).hasFDerivAt
    DFunLike.congr_fun (((dx.prodMk (dy.prodMk dt)).prodMk (t.comp a).hasFDerivAt).fderiv) v
  have shift (u : ℝ) (v : FlagSourcePlane × FlagSourcePlane) :
      J (v.2.1 + u, v.2.2) - D (v.1.1 + u, v.1.2) = J v.2 - D v.1 + u * Δ :=
    have move (z : FlagSourcePlane) : (z.1 + u, z.2) = z + u • ((1, 0) : FlagSourcePlane) :=
      Prod.ext (by simp) (by simp)
    by simp only [move, map_add, map_smul, smul_eq_mul, Δ]; ring
  ⟨fun sur bad =>
    let ⟨v, hv⟩ := sur ((0, 1, 0), 0)
    have eq := (diff v).symm.trans hv
    have h₁ : v.1.2 = 0 := congrArg Prod.snd eq
    have h₂ : v.2.2 - v.1.2 = 0 := congrArg (fun p => p.1.2.2) eq
    have h₃ : v.2.1 - v.1.1 = 0 := congrArg (fun p => p.1.1) eq
    have one : J v.2 - D v.1 = 1 := congrArg (fun p => p.1.2.1) eq
    have val := shift v.1.1 (0, 0)
    have vals : J (v.1.1, 0) - D (v.1.1, 0) = 0 := by simpa [show Δ = 0 from bad] using val
    have v1 : v.1 = (v.1.1, 0) := Prod.ext rfl h₁
    have v2 : v.2 = (v.1.1, 0) := Prod.ext (sub_eq_zero.mp h₃) ((sub_eq_zero.mp h₂).trans h₁)
    one_ne_zero (one.symm.trans ((congrArg₂ (· - ·) (congrArg J v2) (congrArg D v1)).trans vals)),
    fun nonzero y =>
      let v : FlagSourcePlane × FlagSourcePlane := ((0, y.2), (y.1.1, y.1.2.2 + y.2))
      let u := (y.1.2.1 - (J v.2 - D v.1)) / Δ
      have lateral : J (v.2.1 + u, v.2.2) - D (v.1.1 + u, v.1.2) = y.1.2.1 :=
        (shift u v).trans (by dsimp [u]; field_simp [show Δ ≠ 0 from nonzero]; ring)
      ⟨_, (diff ((v.1.1 + u, v.1.2), (v.2.1 + u, v.2.2))).trans
        (Prod.ext (Prod.ext (by dsimp [v]; ring) (Prod.ext lateral (by dsimp [v]; ring))) rfl)⟩⟩

end ExoticS4.Movie
