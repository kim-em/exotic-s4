/-
Symmetry of bar-tail shuffling under exchange of seams.
Route S K.9; F l.427–438, 562–576 and 661–662.
-/
module

public import ExoticS4.Lib.Strict.SeamSymmetry
public import ExoticS4.Lib.Strict.BarShuffleNaturality

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open BarShuffle GComplex TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k}

private theorem braid_first (a a' : C.Obj) (b : D.Obj)
    {f : (C.Hom a' a).V} {h q : ℤ} (hf : f ∈ (C.Hom a' a).deg h q) :
    ((braid C D).map (a', b) (a, b)).f (f ⊗ₜ[k] D.id b) = D.id b ⊗ₜ[k] f := by
  change koszul (C.Hom a' a) (D.Hom b b) (f ⊗ₜ[k] D.id b) = _
  rw [koszul_tmul _ _ hf (D.id_deg b), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

private theorem braid_second (a : C.Obj) (b b' : D.Obj)
    {g : (D.Hom b' b).V} {h q : ℤ} (hg : g ∈ (D.Hom b' b).deg h q) :
    ((braid C D).map (a, b') (a, b)).f (C.id a ⊗ₜ[k] g) = g ⊗ₜ[k] C.id a := by
  change koszul (C.Hom a a) (D.Hom b' b) (C.id a ⊗ₜ[k] g) = _
  rw [koszul_tmul _ _ (C.id_deg a) hg, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

private def braidTail (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj) :
    GComplex.Hom (barTailInternal (L.boxtimes K) (a, b)) (barTailInternal (K.boxtimes L) (b, a)) :=
  (braid C D).pushTail (L.boxtimesBraid K) (a, b)

set_option maxHeartbeats 1600000 in
-- Each induction step checks both orders of the dependent bar tails.
private theorem braidTail_ezIncl (L : C.LeftModule) (K : D.LeftModule) :
    ∀ (n : ℕ) {r s : ℕ}, r + s = n → ∀ (a : C.Obj) (b : D.Obj)
      {hu qu hv qv : ℤ} {u : (barT L r a).V} {v : (barT K s b).V},
      u ∈ (barT L r a).deg hu qu → v ∈ (barT K s b).deg hv qv →
      (braidTail L K a b).f (ezTotal L K a b (barTailIncl L a r u) (barTailIncl K b s v)) =
        (Int.negOnePow (hu * hv) : ℤ) •
          ezTotal K L b a (barTailIncl K b s v) (barTailIncl L a r u)
  | n, r, s, hn, a, b, hu, qu, hv, qv, u, v, hu_mem, hv_mem => by
    let H := braidTail L K a b
    let u₀ := barTailIncl L a r u
    let v₀ := barTailIncl K b s v
    let ε : ℤ := Int.negOnePow (hu * hv)
    have h₀ : H.f (ezZeroPart L K a b u₀ v₀) = ε • ezZeroPart K L b a v₀ u₀ := by
      dsimp only [u₀, v₀]
      rw [ezZeroPart_incl, ezZeroPart_incl]
      cases r <;> cases s
      · change ((braid C D).pushTail (L.boxtimesBraid K) (a, b)).f
          (barTailIncl (L.boxtimes K) (a, b) 0 (u ⊗ₜ[k] v)) = _
        rw [DGFunctor.pushTail_incl]
        change barTailIncl (K.boxtimes L) (b, a) 0
          (koszul (L.obj a) (K.obj b) (u ⊗ₜ[k] v)) = _
        let ι := barTailIncl (K.boxtimes L) (b, a) 0
        exact (congrArg ι (koszul_tmul (L.obj a) (K.obj b) hu_mem hv_mem)).trans
          (map_zsmul ι _ _)
      all_goals rw [map_zero, smul_zero]
    have hL : H.f (ezLeftPart L K a b u₀ v₀) = ε • ezRightPart K L b a v₀ u₀ := by
      rcases r with _ | r
      · dsimp only [u₀]
        rw [ezLeftPart_incl_zero, ezRightPart_incl_zero, map_zero, smul_zero]
      · let f := H.f ∘ₗ (ezLeftPart L K a b).flip v₀ ∘ₗ barTailIncl L a (r + 1)
        let g := (ε : k) • (ezRightPart K L b a v₀ ∘ₗ barTailIncl L a (r + 1))
        suffices h : u ∈ LinearMap.eqLocus f g from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus f g)
          fun a' hf qf f' u' hf_mem hu'_mem => ?_) hu_mem
        change H.f (ezLeftPart L K a b
            (barTailIncl L a (r + 1) (barGen C (barT L r) a a' f' u')) v₀) =
          (ε : k) • ezRightPart K L b a v₀
            (barTailIncl L a (r + 1) (barGen C (barT L r) a a' f' u'))
        have hv₀ := sumIncl_mem (fun i => barT K i b) s hv_mem
        dsimp only [H, braidTail]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, ezLeftPart_prepend,
          ezRightPart_prepend K L b a a' _ hv₀ hf_mem]
        erw [DGFunctor.pushTail_prepend (braid C D) (L.boxtimesBraid K) (a', b) (a, b),
          braid_first a a' b hf_mem, braidTail_ezIncl L K (r + s) rfl a' b hu'_mem hv_mem,
          map_zsmul, smul_smul]
        dsimp only [ε]
        rw [← Units.val_mul, ← Int.negOnePow_add]
        exact congrArg (· • _) (negOnePow_congr_even' _ _ (-hf * hv) (by ring))
    have hR : H.f (ezRightPart L K a b u₀ v₀) = ε • ezLeftPart K L b a v₀ u₀ := by
      rcases s with _ | s
      · dsimp only [v₀]
        rw [ezRightPart_incl_zero, ezLeftPart_incl_zero, map_zero, smul_zero]
      · let f := H.f ∘ₗ ezRightPart L K a b u₀ ∘ₗ barTailIncl K b (s + 1)
        let g := (ε : k) • ((ezLeftPart K L b a).flip u₀ ∘ₗ barTailIncl K b (s + 1))
        suffices h : v ∈ LinearMap.eqLocus f g from h.trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barStep_deg_le (S := LinearMap.eqLocus f g)
          fun b' hg qg g' v' hg_mem hv'_mem => ?_) hv_mem
        change H.f (ezRightPart L K a b u₀
            (barTailIncl K b (s + 1) (barGen D (barT K s) b b' g' v'))) =
          (ε : k) • ezLeftPart K L b a
            (barTailIncl K b (s + 1) (barGen D (barT K s) b b' g' v')) u₀
        have hu₀ := sumIncl_mem (fun i => barT L i a) r hu_mem
        dsimp only [H, braidTail]
        rw [Int.cast_smul_eq_zsmul, ← tailPrepend_incl, ezLeftPart_prepend,
          ezRightPart_prepend L K a b b' _ hu₀ hg_mem, map_zsmul]
        erw [DGFunctor.pushTail_prepend (braid C D) (L.boxtimesBraid K) (a, b') (a, b),
          braid_second a b b' hg_mem, braidTail_ezIncl L K (r + s) rfl a b' hu_mem hv'_mem,
          map_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
        dsimp only [ε]
        exact congrArg (fun h : ℤ => (Int.negOnePow h : ℤ) • _) (by ring)
    change H.f (ezTotal L K a b u₀ v₀) = ε • ezTotal K L b a v₀ u₀
    rw [ezTotal_apply_parts L K, map_add, map_add, h₀, hL, hR, ezTotal_apply_parts K L]
    simp only [smul_add, add_right_comm]
termination_by n _ _ _ _ _ _ _ _ _ _ _ _ _ => n
decreasing_by all_goals omega

/-- Exchanging the two bar coordinates exchanges the shuffles, with the Koszul
sign of the two suspended tails (F l.562–576). -/
theorem pushTail_ez_braid (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj)
    {u : (barTailInternal L a).V} {v : (barTailInternal K b).V} {hu qu hv qv : ℤ}
    (hU : u ∈ (barTailInternal L a).deg hu qu) (hV : v ∈ (barTailInternal K b).deg hv qv) :
    ((braid C D).pushTail (L.boxtimesBraid K) (a, b)).f (ezTotal L K a b u v) =
      (Int.negOnePow (hu * hv) : ℤ) • ezTotal K L b a v u := by
  let H := braidTail L K a b
  let ε : ℤ := Int.negOnePow (hu * hv)
  let f := H.f ∘ₗ (ezTotal L K a b).flip v
  let g := (ε : k) • ezTotal K L b a v
  suffices h : u ∈ LinearMap.eqLocus f g from h.trans (Int.cast_smul_eq_zsmul k _ _)
  refine (sum_deg_le (A := fun r => barT L r a) (S := LinearMap.eqLocus f g)
    fun r u' hu' => ?_) hU
  let u₀ := barTailIncl L a r u'
  let f' := H.f ∘ₗ ezTotal L K a b u₀
  let g' := (ε : k) • (ezTotal K L b a).flip u₀
  change v ∈ LinearMap.eqLocus f' g'
  refine (sum_deg_le (A := fun s => barT K s b) (S := LinearMap.eqLocus f' g')
    fun s v' hv' => ?_) hV
  exact (braidTail_ezIncl L K (r + s) rfl a b hu' hv').trans
    (Int.cast_smul_eq_zsmul k _ _).symm

end ExoticS4.DGCat
