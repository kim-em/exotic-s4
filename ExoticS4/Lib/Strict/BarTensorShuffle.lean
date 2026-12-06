/-
Eilenberg–Zilber shuffle for two-sided dg bars.
Route S K.9; F l.254–266, 427–438.
-/
module

public import ExoticS4.Lib.Strict.BarShuffle

/-! # Two-sided bar shuffles

The right coefficients pass across the first bar tail by Koszul symmetry.
The shuffle then interleaves the suspended seam arrows and combines the left
coefficients by the external tensor product.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k]

/-- Include a right coefficient and a bar tail into the full internal bar sum (F l.254–261). -/
def barTailEmbedHom {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj c).tensor (barTailInternal L c)) (barSum M L) :=
  (GComplex.sumLiftHom fun n =>
    (GComplex.sumInclHom (barLayer M L) n).comp
      (GComplex.sumInclHom (fun a => (M.obj a).tensor (barT L n a)) c)).comp
    (GComplex.tensorSumRightHom (M.obj c) (fun n => barT L n c))

/-- The inclusion on a right coefficient and a tail of a single length (F l.254–261). -/
theorem barTailEmbedHom_tmul {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (n : ℕ) (x : (barT L n c).V) :
    (barTailEmbedHom M L c).f (m ⊗ₜ[k] barTailIncl L c n x) =
      barSumIncl M L n (layerGen M (barT L n) c m x) := by
  let f (r : ℕ) := (GComplex.sumInclHom (barLayer M L) r).comp
    (GComplex.sumInclHom (fun a => (M.obj a).tensor (barT L r a)) c)
  change (GComplex.sumLiftHom f).f
      (GComplex.tensorSumRight (M.obj c) (fun n => barT L n c)
        (m ⊗ₜ[k] barTailIncl L c n x)) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]
  rfl

/-- Shuffle at a fixed pair of starting objects and a fixed pair of lengths (F l.254–266). -/
def barShuffleAt {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (c : C.Obj) (d : D.Obj) (r s : ℕ) :
    GComplex.Hom (((M.obj c).tensor (barT L r c)).tensor ((N.obj d).tensor (barT K s d)))
      (barSum (M.boxtimes N) (L.boxtimes K)) :=
  (barTailEmbedHom (M.boxtimes N) (L.boxtimes K) (c, d)).comp
    (((GComplex.Hom.id ((M.obj c).tensor (N.obj d))).tensorMap
      (ezInternalHom L K r s c d)).comp
      (GComplex.middleFour (M.obj c) (barT L r c) (N.obj d) (barT K s d)))

/-- Shuffle on a pair of two-sided bar layers (F l.254–266). -/
def barShuffleLayer {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ) :
    GComplex.Hom ((barLayer M L r).tensor (barLayer N K s))
      (barSum (M.boxtimes N) (L.boxtimes K)) :=
  (GComplex.sumLiftHom fun c =>
    (GComplex.sumLiftHom fun d => barShuffleAt M N L K c d r s).comp
      (GComplex.tensorSumRightHom ((M.obj c).tensor (barT L r c))
        (fun d => (N.obj d).tensor (barT K s d)))).comp
    (GComplex.tensorSumLeftHom (fun c => (M.obj c).tensor (barT L r c)) (barLayer N K s))

/-- Two-sided shuffle with the internal differential, before adding the endpoint and bar faces
(F l.254–266). -/
def barShuffleInternal {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) :
    GComplex.Hom ((barSum M L).tensor (barSum N K)) (barSum (M.boxtimes N) (L.boxtimes K)) :=
  (GComplex.sumLiftHom fun r =>
    (GComplex.sumLiftHom fun s => barShuffleLayer M N L K r s).comp
      (GComplex.tensorSumRightHom (barLayer M L r) (barLayer N K))).comp
    (GComplex.tensorSumLeftHom (barLayer M L) (barSum N K))

theorem barShuffleInternal_incl {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ)
    (x : (barLayer M L r).V) (y : (barLayer N K s).V) :
    (barShuffleInternal M N L K).f (barSumIncl M L r x ⊗ₜ[k] barSumIncl N K s y) =
      (barShuffleLayer M N L K r s).f (x ⊗ₜ[k] y) := by
  let f (i : ℕ) := (GComplex.sumLiftHom fun j => barShuffleLayer M N L K i j).comp
    (GComplex.tensorSumRightHom (barLayer M L i) (barLayer N K))
  change (GComplex.sumLiftHom f).f (GComplex.tensorSumLeft (barLayer M L) (barSum N K)
    (GComplex.sumIncl (barLayer M L) r x ⊗ₜ[k] GComplex.sumIncl (barLayer N K) s y)) = _
  refine (congrArg (GComplex.sumLiftHom f).f
    (GComplex.tensorSumLeft_incl_tmul (barLayer M L) (barSum N K) r x
      (GComplex.sumIncl (barLayer N K) s y))).trans ?_
  refine (GComplex.sumLiftHom_incl f r (x ⊗ₜ[k] GComplex.sumIncl (barLayer N K) s y)).trans ?_
  change (GComplex.sumLiftHom fun j => barShuffleLayer M N L K r j).f
    (GComplex.tensorSumRight (barLayer M L r) (barLayer N K)
      (x ⊗ₜ[k] GComplex.sumIncl (barLayer N K) s y)) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]

theorem barShuffleLayer_gen {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ) (c : C.Obj) (d : D.Obj)
    (m : (M.obj c).V) (n : (N.obj d).V) (x : (barT L r c).V) (y : (barT K s d).V) :
    (barShuffleLayer M N L K r s).f
      (layerGen M (barT L r) c m x ⊗ₜ[k] layerGen N (barT K s) d n y) =
      (barShuffleAt M N L K c d r s).f ((m ⊗ₜ[k] x) ⊗ₜ[k] (n ⊗ₜ[k] y)) := by
  let A a := (M.obj a).tensor (barT L r a)
  let B b := (N.obj b).tensor (barT K s b)
  let f a := (GComplex.sumLiftHom fun b => barShuffleAt M N L K a b r s).comp
    (GComplex.tensorSumRightHom (A a) B)
  change (GComplex.sumLiftHom f).f
    (GComplex.tensorSumLeft A (barLayer N K s)
      (GComplex.sumIncl A c (m ⊗ₜ[k] x) ⊗ₜ[k] GComplex.sumIncl B d (n ⊗ₜ[k] y))) = _
  refine (congrArg (GComplex.sumLiftHom f).f
    (GComplex.tensorSumLeft_incl_tmul A (barLayer N K s) c (m ⊗ₜ[k] x)
      (GComplex.sumIncl B d (n ⊗ₜ[k] y)))).trans ?_
  refine (GComplex.sumLiftHom_incl f c
    ((m ⊗ₜ[k] x) ⊗ₜ[k] GComplex.sumIncl B d (n ⊗ₜ[k] y))).trans ?_
  change (GComplex.sumLiftHom fun b => barShuffleAt M N L K c b r s).f
    (GComplex.tensorSumRight (A c) B ((m ⊗ₜ[k] x) ⊗ₜ[k] GComplex.sumIncl B d (n ⊗ₜ[k] y))) = _
  rw [GComplex.tensorSumRight_tmul_incl, GComplex.sumLiftHom_incl]

/-- The two-sided shuffle has the Koszul sign for passing the first tail across the second
right coefficient (F l.205, 254–266). -/
theorem barShuffleInternal_gen {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (r s : ℕ) (c : C.Obj) (d : D.Obj)
    (m : (M.obj c).V) {n : (N.obj d).V} {x : (barT L r c).V} (y : (barT K s d).V)
    {hx qx hn qn : ℤ} (hx_mem : x ∈ (barT L r c).deg hx qx) (hn_mem : n ∈ (N.obj d).deg hn qn) :
    (barShuffleInternal M N L K).f
        (barSumIncl M L r (layerGen M (barT L r) c m x) ⊗ₜ[k]
          barSumIncl N K s (layerGen N (barT K s) d n y)) =
      (Int.negOnePow (hx * hn) : ℤ) • (barTailEmbedHom (M.boxtimes N) (L.boxtimes K) (c, d)).f
        ((m ⊗ₜ[k] n) ⊗ₜ[k] ezTotal L K c d (barTailIncl L c r x) (barTailIncl K d s y)) := by
  rw [barShuffleInternal_incl, barShuffleLayer_gen, ezTotal_incl]
  let f := (barTailEmbedHom (M.boxtimes N) (L.boxtimes K) (c, d)).f ∘ₗ
    TensorProduct.map LinearMap.id (ezInternalHom L K r s c d).f
  exact (congrArg f (GComplex.middleFour_tmul _ _ _ _ m y hx_mem hn_mem)).trans (map_zsmul f _ _)

/-! ## The right endpoint face on the direct sum of tails -/

/-- Bilinear inclusion of the right coefficient and its tail. -/
def barTailEmbed {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    (M.obj c).V →ₗ[k] (barTailInternal L c).V →ₗ[k] (barSum M L).V :=
  LinearMap.compr₂ (TensorProduct.mk k _ _) (barTailEmbedHom M L c).f

/-- The signed right coefficient face, obtained by subtracting the tail face from the
two-sided bar boundary (F l.254–261). -/
def barRightFace {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) :
    (M.obj c).V →ₗ[k] (barTailInternal L c).V →ₗ[k] (barSum M L).V :=
  LinearMap.compr₂ (barTailEmbed M L c) (barFaceTotal M L) -
    ((barTailEmbed M L c).flip ∘ₗ barTailFace L c).flip ∘ₗ (M.obj c).sgn

theorem barFaceTotal_tailEmbed {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (z : (barTailInternal L c).V) :
    barFaceTotal M L (barTailEmbed M L c m z) =
      barTailEmbed M L c ((M.obj c).sgn m) (barTailFace L c z) + barRightFace M L c m z :=
  (add_sub_cancel _ _).symm

theorem barRightFace_zero {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (z : (L.obj c).V) :
    barRightFace M L c m (barTailIncl L c 0 z) = 0 := by
  change barFaceTotal M L ((barTailEmbedHom M L c).f (m ⊗ₜ[k] barTailIncl L c 0 z)) -
    barTailEmbed M L c ((M.obj c).sgn m) (barTailFace L c (barTailIncl L c 0 z)) = 0
  rw [barTailEmbedHom_tmul, barFaceTotal_incl_zero, barTailFace_incl_zero, map_zero, sub_zero]

theorem barRightFace_prepend {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c d : C.Obj)
    (m : (M.obj c).V) (f : (C.Hom d c).V) (z : (barTailInternal L d).V) :
    barRightFace M L c m (tailPrepend L c d f z) =
      -barTailEmbed M L d (M.actR d c ((M.obj c).sgn m) f) z := by
  suffices h : barRightFace M L c m ∘ₗ tailPrepend L c d f =
      -barTailEmbed M L d (M.actR d c ((M.obj c).sgn m) f) from LinearMap.congr_fun h z
  refine GComplex.sum_ext (A := fun n => barT L n d) fun n y => ?_
  change barRightFace M L c m (tailPrepend L c d f (barTailIncl L d n y)) =
    -barTailEmbed M L d (M.actR d c ((M.obj c).sgn m) f) (barTailIncl L d n y)
  rw [tailPrepend_incl]
  let g := barGen C (barT L n) c d f y
  change barFaceTotal M L ((barTailEmbedHom M L c).f (m ⊗ₜ[k] barTailIncl L c (n + 1) g)) -
    (barTailEmbedHom M L c).f
      ((M.obj c).sgn m ⊗ₜ[k] barTailFace L c (barTailIncl L c (n + 1) g)) =
    -(barTailEmbedHom M L d).f (M.actR d c ((M.obj c).sgn m) f ⊗ₜ[k] barTailIncl L d n y)
  rw [barTailEmbedHom_tmul, barFaceTotal_incl_succ, barTailFace_incl_succ,
    barTailEmbedHom_tmul, barTailEmbedHom_tmul]
  have h := (barOuterW_gen M (barT L n) (barFace L n) c m g).trans
    (congrArg (_ - ·) (barActRightL_gen M (barT L n) c d m f y))
  rw [show barOuter M L n (layerGen M (barT L (n + 1)) c m g) =
    layerGen M (barT L n) c ((M.obj c).sgn m) (barFace L n c g) -
      layerGen M (barT L n) d (M.actR d c ((M.obj c).sgn m) f) y from h, map_sub]
  abel

theorem barTailEmbed_incl {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (r : ℕ) (z : (barT L r c).V) :
    barTailEmbed M L c m (barTailIncl L c r z) = barSumIncl M L r (layerGen M (barT L r) c m z) :=
  barTailEmbedHom_tmul M L c m r z

theorem barTailEmbed_sgn {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (z : (barTailInternal L c).V) :
    (barSum M L).sgn (barTailEmbed M L c m z) =
      barTailEmbed M L c ((M.obj c).sgn m) ((barTailInternal L c).sgn z) :=
  ((barTailEmbedHom M L c).sgn_apply (m ⊗ₜ[k] z)).symm

/-- Shuffle formula with the lengths absorbed into the bar tails (F l.254–266). -/
theorem barShuffleInternal_embed {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (c : C.Obj) (d : D.Obj)
    (m : (M.obj c).V) {n : (N.obj d).V} {z : (barTailInternal L c).V}
    (w : (barTailInternal K d).V) {hz qz hn qn : ℤ}
    (hz_mem : z ∈ (barTailInternal L c).deg hz qz) (hn_mem : n ∈ (N.obj d).deg hn qn) :
    (barShuffleInternal M N L K).f (barTailEmbed M L c m z ⊗ₜ[k] barTailEmbed N K d n w) =
      (Int.negOnePow (hz * hn) : ℤ) •
        barTailEmbed (M.boxtimes N) (L.boxtimes K) (c, d) (m ⊗ₜ[k] n) (ezTotal L K c d z w) := by
  let f := (barShuffleInternal M N L K).f ∘ₗ
    (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip (barTailEmbed N K d n w) ∘ₗ
      barTailEmbed M L c m
  let g := ((Int.negOnePow (hz * hn) : ℤ) : k) •
    (barTailEmbed (M.boxtimes N) (L.boxtimes K) (c, d) (m ⊗ₜ[k] n) ∘ₗ
      (ezTotal L K c d).flip w)
  suffices h : z ∈ LinearMap.eqLocus f g from h.trans (Int.cast_smul_eq_zsmul k _ _)
  refine (GComplex.sum_deg_le (A := fun r => barT L r c) (S := LinearMap.eqLocus f g)
    fun r x hx => ?_) hz_mem
  let z' := barTailIncl L c r x
  let f' := (barShuffleInternal M N L K).f ∘ₗ
    TensorProduct.mk k (barSum M L).V (barSum N K).V (barTailEmbed M L c m z') ∘ₗ
      barTailEmbed N K d n
  let g' := ((Int.negOnePow (hz * hn) : ℤ) : k) •
    (barTailEmbed (M.boxtimes N) (L.boxtimes K) (c, d) (m ⊗ₜ[k] n) ∘ₗ
      ezTotal L K c d z')
  suffices h : f' = g' from LinearMap.congr_fun h w
  refine GComplex.sum_ext (A := fun s => barT K s d) fun s y => ?_
  change (barShuffleInternal M N L K).f
      (barTailEmbed M L c m (barTailIncl L c r x) ⊗ₜ[k]
        barTailEmbed N K d n (barTailIncl K d s y)) =
    ((Int.negOnePow (hz * hn) : ℤ) : k) •
      barTailEmbed (M.boxtimes N) (L.boxtimes K) (c, d) (m ⊗ₜ[k] n)
        (ezTotal L K c d (barTailIncl L c r x) (barTailIncl K d s y))
  rw [barTailEmbed_incl, barTailEmbed_incl, Int.cast_smul_eq_zsmul]
  exact barShuffleInternal_gen M N L K r s c d m y hx hn_mem

private theorem rightFace_first {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a a' : C.Obj) (b : D.Obj)
    (m : (M.obj a).V) {n : (N.obj b).V} {g : (C.Hom a' a).V}
    {u : (barTailInternal L a').V} (v : (barTailInternal K b).V)
    {hn qn hg qg hu qu : ℤ}
    (hn_mem : n ∈ (N.obj b).deg hn qn) (hg_mem : g ∈ (C.Hom a' a).deg hg qg)
    (hu_mem : u ∈ (barTailInternal L a').deg hu qu) :
    (Int.negOnePow ((hg - 1 + hu) * hn) : ℤ) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
        (ezLeftPart L K a b (tailPrepend L a a' g u) v) =
      (barShuffleInternal M N L K).f
        (barRightFace M L a m (tailPrepend L a a' g u) ⊗ₜ[k] barTailEmbed N K b n v) := by
  rw [ezLeftPart_prepend, barRightFace_prepend, barRightFace_prepend, neg_tmul, map_neg,
    barShuffleInternal_embed M N L K a' b _ v hu_mem hn_mem]
  let w := ezTotal L K a' b u v
  change (Int.negOnePow ((hg - 1 + hu) * hn) : ℤ) •
      (-barTailEmbed (M.boxtimes N) (L.boxtimes K) (a', b)
        ((boxtimesRightActHom M N (a', b) (a, b)).f
          ((((M.obj a).tensor (N.obj b)).sgn (m ⊗ₜ[k] n)) ⊗ₜ[k] (g ⊗ₜ[k] D.id b))) w) =
    -((Int.negOnePow (hu * hn) : ℤ) •
      barTailEmbed (M.boxtimes N) (L.boxtimes K) (a', b)
        (M.actR a' a ((M.obj a).sgn m) g ⊗ₜ[k] n) w)
  rw [GComplex.tensor_sgn_tmul, boxtimesRightActHom_tmul M N (a', b) (a, b)
    _ (D.id b) ((N.obj b).sgn_mem hn_mem) hg_mem]
  change (Int.negOnePow ((hg - 1 + hu) * hn) : ℤ) •
      (-barTailEmbed (M.boxtimes N) (L.boxtimes K) (a', b)
        ((Int.negOnePow (hn * hg) : ℤ) •
          (M.actR a' a ((M.obj a).sgn m) g ⊗ₜ[k] N.actR b b ((N.obj b).sgn n) (D.id b))) w) = _
  have hid : N.actR b b ((N.obj b).sgn n) (D.id b) = (N.obj b).sgn n :=
    N.act_id b _
  rw [hid, (N.obj b).sgn_deg hn qn n hn_mem, BarShuffle.tmul_zsmul'',
    smul_smul, ← Units.val_mul, ← Int.negOnePow_add, map_zsmul, LinearMap.smul_apply,
    smul_neg, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have h := BarShuffle.negOnePow_congr_even'
    ((hg - 1 + hu) * hn + (hn * hg + hn)) (hu * hn) (hn * hg) (by ring)
  rw [h]

private theorem rightFace_second {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b b' : D.Obj)
    (m : (M.obj a).V) {n : (N.obj b).V} {z : (barTailInternal L a).V}
    {f : (D.Hom b' b).V} (v : (barTailInternal K b').V)
    {hn qn hz qz hf qf : ℤ} (hn_mem : n ∈ (N.obj b).deg hn qn)
    (hz_mem : z ∈ (barTailInternal L a).deg hz qz) (hf_mem : f ∈ (D.Hom b' b).deg hf qf) :
    (Int.negOnePow (hz * hn) : ℤ) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
        (ezRightPart L K a b z (tailPrepend K b b' f v)) =
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn (barTailEmbed M L a m z) ⊗ₜ[k]
          barRightFace N K b n (tailPrepend K b b' f v)) := by
  have hn' := N.actR_mem b' b ((N.obj b).sgn_mem hn_mem) hf_mem rfl rfl
  rw [ezRightPart_prepend L K a b b' v hz_mem hf_mem, map_zsmul, barRightFace_prepend,
    barRightFace_prepend, barTailEmbed_sgn, (barTailInternal L a).sgn_deg hz qz z hz_mem,
    map_zsmul, tmul_neg, BarShuffle.zsmul_tmul'', map_neg, map_zsmul,
    barShuffleInternal_embed M N L K a b' _ v hz_mem hn']
  let w := ezTotal L K a b' z v
  change (Int.negOnePow (hz * hn) : ℤ) •
      ((Int.negOnePow (hz * (hf - 1)) : ℤ) • (-barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b')
        ((boxtimesRightActHom M N (a, b') (a, b)).f
          ((((M.obj a).tensor (N.obj b)).sgn (m ⊗ₜ[k] n)) ⊗ₜ[k] (C.id a ⊗ₜ[k] f))) w)) =
    -((Int.negOnePow hz : ℤ) • ((Int.negOnePow (hz * (hn + hf)) : ℤ) •
      barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b')
        ((M.obj a).sgn m ⊗ₜ[k] N.actR b' b ((N.obj b).sgn n) f) w))
  rw [GComplex.tensor_sgn_tmul, boxtimesRightActHom_tmul M N (a, b') (a, b)
    _ f ((N.obj b).sgn_mem hn_mem) (C.id_deg a), mul_zero, Int.negOnePow_zero,
    Units.val_one, one_smul]
  change (Int.negOnePow (hz * hn) : ℤ) •
      ((Int.negOnePow (hz * (hf - 1)) : ℤ) •
        (-barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b')
          (M.actR a a ((M.obj a).sgn m) (C.id a) ⊗ₜ[k] N.actR b' b ((N.obj b).sgn n) f) w)) = _
  have hid : M.actR a a ((M.obj a).sgn m) (C.id a) = (M.obj a).sgn m :=
    M.act_id a _
  rw [hid, smul_smul, smul_smul, smul_neg,
    ← Units.val_mul, ← Int.negOnePow_add, ← Units.val_mul, ← Int.negOnePow_add]
  have h := BarShuffle.negOnePow_congr_even'
    (hz * hn + hz * (hf - 1)) (hz + hz * (hn + hf)) (-hz) (by ring)
  rw [h]

private theorem tail_deg_le {C : DGCat k} (L : C.LeftModule) (a : C.Obj)
    (h q : ℤ) (S : Submodule k (barTailInternal L a).V)
    (h₀ : ∀ x : (L.obj a).V, x ∈ (L.obj a).deg h q → barTailIncl L a 0 x ∈ S)
    (hstep : ∀ (r : ℕ) (b : C.Obj) (hf qf : ℤ) (f : (C.Hom b a).V) (x : (barT L r b).V),
      f ∈ (C.Hom b a).deg (hf + 1) qf → x ∈ (barT L r b).deg (h - hf) (q - qf) →
        tailPrepend L a b f (barTailIncl L b r x) ∈ S) :
    (barTailInternal L a).deg h q ≤ S := by
  refine GComplex.sum_deg_le (A := fun n => barT L n a) fun r x hx => ?_
  rcases r with _ | r
  · exact h₀ x hx
  · refine (barStep_deg_le (W := barT L r) (c := a)
      (S := S.comap (barTailIncl L a (r + 1))) fun b hf qf f y hfy hy => ?_) hx
    change barTailIncl L a (r + 1) (barGen C (barT L r) a b f y) ∈ S
    rw [← tailPrepend_incl]
    exact hstep r b hf qf f y hfy hy

private theorem rightFace_ezZero {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj)
    (m : (M.obj a).V) (n : (N.obj b).V) (z : (barTailInternal L a).V)
    (w : (barTailInternal K b).V) :
    barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) (ezZeroPart L K a b z w) = 0 := by
  suffices h : LinearMap.compr₂ (ezZeroPart L K a b)
      (barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)) = 0 from
    LinearMap.congr_fun (LinearMap.congr_fun h z) w
  refine GComplex.sum_ext (A := fun r => barT L r a) fun r x =>
    GComplex.sum_ext (A := fun s => barT K s b) fun s y => ?_
  change barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
    (ezZeroPart L K a b (barTailIncl L a r x) (barTailIncl K b s y)) = 0
  rw [ezZeroPart_incl]
  cases r <;> cases s <;> simp only [map_zero, barRightFace_zero]

private theorem rightFace_ezLeft {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj)
    (m : (M.obj a).V) {n : (N.obj b).V} {z : (barTailInternal L a).V}
    (w : (barTailInternal K b).V) {hn qn hz qz : ℤ}
    (hn_mem : n ∈ (N.obj b).deg hn qn) (hz_mem : z ∈ (barTailInternal L a).deg hz qz) :
    (Int.negOnePow (hz * hn) : ℤ) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) (ezLeftPart L K a b z w) =
      (barShuffleInternal M N L K).f (barRightFace M L a m z ⊗ₜ[k] barTailEmbed N K b n w) := by
  let f := ((Int.negOnePow (hz * hn) : ℤ) : k) •
    (barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) ∘ₗ (ezLeftPart L K a b).flip w)
  let g := (barShuffleInternal M N L K).f ∘ₗ
    (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip (barTailEmbed N K b n w) ∘ₗ
      barRightFace M L a m
  suffices h : z ∈ LinearMap.eqLocus f g from (Int.cast_smul_eq_zsmul k _ _).symm.trans h
  refine tail_deg_le L a hz qz (LinearMap.eqLocus f g) ?_ ?_ hz_mem
  · intro x _
    change ((Int.negOnePow (hz * hn) : ℤ) : k) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
        (ezLeftPart L K a b (barTailIncl L a 0 x) w) =
      (barShuffleInternal M N L K).f
        (barRightFace M L a m (barTailIncl L a 0 x) ⊗ₜ[k] barTailEmbed N K b n w)
    rw [ezLeftPart_incl_zero, barRightFace_zero, map_zero, smul_zero, zero_tmul, map_zero]
  · intro r c h₁ q₁ g' x hg hx
    change ((Int.negOnePow (hz * hn) : ℤ) : k) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
        (ezLeftPart L K a b (tailPrepend L a c g' (barTailIncl L c r x)) w) =
      (barShuffleInternal M N L K).f
        (barRightFace M L a m (tailPrepend L a c g' (barTailIncl L c r x)) ⊗ₜ[k]
          barTailEmbed N K b n w)
    rw [Int.cast_smul_eq_zsmul, show hz = h₁ + 1 - 1 + (hz - h₁) by omega]
    exact rightFace_first M N L K a c b m w hn_mem hg
      (GComplex.sumIncl_mem (fun n => barT L n c) r hx)

private theorem rightFace_ezRight {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj)
    (m : (M.obj a).V) {n : (N.obj b).V} {z : (barTailInternal L a).V}
    (w : (barTailInternal K b).V) {hn qn hz qz : ℤ}
    (hn_mem : n ∈ (N.obj b).deg hn qn) (hz_mem : z ∈ (barTailInternal L a).deg hz qz) :
    (Int.negOnePow (hz * hn) : ℤ) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) (ezRightPart L K a b z w) =
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn (barTailEmbed M L a m z) ⊗ₜ[k] barRightFace N K b n w) := by
  let f := ((Int.negOnePow (hz * hn) : ℤ) : k) •
    (barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) ∘ₗ ezRightPart L K a b z)
  let g := (barShuffleInternal M N L K).f ∘ₗ
    TensorProduct.mk k (barSum M L).V (barSum N K).V ((barSum M L).sgn (barTailEmbed M L a m z)) ∘ₗ
      barRightFace N K b n
  suffices h : f = g from (Int.cast_smul_eq_zsmul k _ _).symm.trans (LinearMap.congr_fun h w)
  refine (barTailInternal K b).hom_ext fun hw qw y hy => ?_
  refine tail_deg_le K b hw qw (LinearMap.eqLocus f g) ?_ ?_ hy
  · intro x _
    change ((Int.negOnePow (hz * hn) : ℤ) : k) •
      barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
        (ezRightPart L K a b z (barTailIncl K b 0 x)) =
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn (barTailEmbed M L a m z) ⊗ₜ[k] barRightFace N K b n (barTailIncl K b 0 x))
    rw [ezRightPart_incl_zero, barRightFace_zero, map_zero, smul_zero, tmul_zero, map_zero]
  · intro r c h₁ q₁ f' x hf _
    exact (Int.cast_smul_eq_zsmul k _ _).trans
      (rightFace_second M N L K a b c m (barTailIncl K c r x) hn_mem hz_mem hf)

private theorem barShuffle_faces_embed {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (a : C.Obj) (b : D.Obj)
    (m : (M.obj a).V) {n : (N.obj b).V} {z : (barTailInternal L a).V}
    (w : (barTailInternal K b).V) {hn qn hz qz : ℤ}
    (hn_mem : n ∈ (N.obj b).deg hn qn) (hz_mem : z ∈ (barTailInternal L a).deg hz qz) :
    barFaceTotal (M.boxtimes N) (L.boxtimes K)
        ((barShuffleInternal M N L K).f (barTailEmbed M L a m z ⊗ₜ[k] barTailEmbed N K b n w)) =
      (barShuffleInternal M N L K).f
        (barFaceTotal M L (barTailEmbed M L a m z) ⊗ₜ[k] barTailEmbed N K b n w) +
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn (barTailEmbed M L a m z) ⊗ₜ[k]
          barFaceTotal N K (barTailEmbed N K b n w)) := by
  let σ : ℤ := Int.negOnePow (hz * hn)
  let right := barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n)
  let u := barTailEmbed M L a m z
  let v := barTailEmbed N K b n w
  have hright : σ • right (ezTotal L K a b z w) =
      (barShuffleInternal M N L K).f (barRightFace M L a m z ⊗ₜ[k] v) +
      (barShuffleInternal M N L K).f ((barSum M L).sgn u ⊗ₜ[k] barRightFace N K b n w) := by
    change (Int.negOnePow (hz * hn) : ℤ) •
        barRightFace (M.boxtimes N) (L.boxtimes K) (a, b) (m ⊗ₜ[k] n) (ezTotal L K a b z w) = _
    rw [ezTotal_apply_parts, map_add, map_add, rightFace_ezZero, zero_add, smul_add,
      rightFace_ezLeft M N L K a b m w hn_mem hz_mem,
      rightFace_ezRight M N L K a b m w hn_mem hz_mem]
  let e := barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b)
    (((M.obj a).tensor (N.obj b)).sgn (m ⊗ₜ[k] n))
  have htail₁ : σ • e (ezTotal L K a b (barTailFace L a z) w) =
      (barShuffleInternal M N L K).f
        (barTailEmbed M L a ((M.obj a).sgn m) (barTailFace L a z) ⊗ₜ[k] v) := by
    have hface := barTailFace_mem L a hz_mem
    change (Int.negOnePow (hz * hn) : ℤ) •
        barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b)
          (((M.obj a).tensor (N.obj b)).sgn (m ⊗ₜ[k] n)) (ezTotal L K a b (barTailFace L a z) w) = _
    rw [barShuffleInternal_embed M N L K a b _ w hface hn_mem, GComplex.tensor_sgn_tmul,
      (N.obj b).sgn_deg hn qn n hn_mem, BarShuffle.tmul_zsmul'', map_zsmul, LinearMap.smul_apply,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    have h : hz * hn + hn = (hz + 1) * hn := by ring
    rw [h]
  have htail₂ : σ • e (ezTotal L K a b ((barTailInternal L a).sgn z) (barTailFace K b w)) =
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn u ⊗ₜ[k] barTailEmbed N K b ((N.obj b).sgn n) (barTailFace K b w)) := by
    change (Int.negOnePow (hz * hn) : ℤ) •
        barTailEmbed (M.boxtimes N) (L.boxtimes K) (a, b)
          (((M.obj a).tensor (N.obj b)).sgn (m ⊗ₜ[k] n))
          (ezTotal L K a b ((barTailInternal L a).sgn z) (barTailFace K b w)) =
      (barShuffleInternal M N L K).f
        ((barSum M L).sgn (barTailEmbed M L a m z) ⊗ₜ[k]
          barTailEmbed N K b ((N.obj b).sgn n) (barTailFace K b w))
    rw [barTailEmbed_sgn, barShuffleInternal_embed M N L K a b _ _
      ((barTailInternal L a).sgn_mem hz_mem) ((N.obj b).sgn_mem hn_mem), GComplex.tensor_sgn_tmul]
  rw [barShuffleInternal_embed M N L K a b m w hz_mem hn_mem, map_zsmul,
    barFaceTotal_tailEmbed, ezTotal_face, map_add, smul_add, smul_add,
    barFaceTotal_tailEmbed M L, barFaceTotal_tailEmbed N K, add_tmul, tmul_add, map_add, map_add]
  change σ • e (ezTotal L K a b (barTailFace L a z) w) +
      σ • e (ezTotal L K a b ((barTailInternal L a).sgn z) (barTailFace K b w)) +
      σ • right (ezTotal L K a b z w) = _
  rw [htail₁, htail₂, hright]
  abel

/-- The two-sided shuffle commutes with the bar faces, with the tensor differential sign
on the faces in the second argument (F l.254–266, 427–438). -/
theorem barShuffle_faces {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (u : (barSum M L).V) (v : (barSum N K).V) :
    barFaceTotal (M.boxtimes N) (L.boxtimes K) ((barShuffleInternal M N L K).f (u ⊗ₜ[k] v)) =
      (barShuffleInternal M N L K).f (barFaceTotal M L u ⊗ₜ[k] v) +
      (barShuffleInternal M N L K).f ((barSum M L).sgn u ⊗ₜ[k] barFaceTotal N K v) := by
  let l := barFaceTotal (M.boxtimes N) (L.boxtimes K) ∘ₗ (barShuffleInternal M N L K).f
  let r := (barShuffleInternal M N L K).f ∘ₗ
    (TensorProduct.map (barFaceTotal M L) (LinearMap.id : (barSum N K).V →ₗ[k] (barSum N K).V) +
      TensorProduct.map (barSum M L).sgn (barFaceTotal N K))
  have hr (x : (barSum M L).V) (y : (barSum N K).V) :
      r (x ⊗ₜ[k] y) =
        (barShuffleInternal M N L K).f (barFaceTotal M L x ⊗ₜ[k] y) +
          (barShuffleInternal M N L K).f ((barSum M L).sgn x ⊗ₜ[k] barFaceTotal N K y) := by
    change (barShuffleInternal M N L K).f
      ((TensorProduct.map (barFaceTotal M L) (LinearMap.id : (barSum N K).V →ₗ[k] (barSum N K).V) +
        TensorProduct.map (barSum M L).sgn (barFaceTotal N K)) (x ⊗ₜ[k] y)) = _
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add]
  suffices h : l = r from (LinearMap.congr_fun h (u ⊗ₜ[k] v)).trans (hr u v)
  refine TensorProduct.ext' fun x y => ?_
  let lx := l ∘ₗ (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip y
  let rx := r ∘ₗ (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip y
  suffices h : lx = rx from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := barLayer M L) fun p x' => ?_
  refine LinearMap.congr_fun (layerW_ext (M := M) (W := barT L p)
    (f := lx ∘ₗ barSumIncl M L p) (g := rx ∘ₗ barSumIncl M L p) fun a m z => ?_) x'
  let u' := barSumIncl M L p (layerGen M (barT L p) a m z)
  let ly := l ∘ₗ TensorProduct.mk k (barSum M L).V (barSum N K).V u'
  let ry := r ∘ₗ TensorProduct.mk k (barSum M L).V (barSum N K).V u'
  suffices h : ly = ry from LinearMap.congr_fun h y
  refine GComplex.sum_ext (A := barLayer N K) fun q y' => ?_
  refine LinearMap.congr_fun (layerW_ext (M := N) (W := barT K q)
    (f := ly ∘ₗ barSumIncl N K q) (g := ry ∘ₗ barSumIncl N K q) fun b n w => ?_) y'
  let lx' := ly ∘ₗ barSumIncl N K q ∘ₗ (layerGen N (barT K q) b).flip w
  let rx' := ry ∘ₗ barSumIncl N K q ∘ₗ (layerGen N (barT K q) b).flip w
  suffices hx : lx' = rx' from LinearMap.congr_fun hx n
  refine (N.obj b).hom_ext fun hn qn n' hn_mem => ?_
  let v' := barSumIncl N K q (layerGen N (barT K q) b n' w)
  let lz := l ∘ₗ (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip v' ∘ₗ
    barSumIncl M L p ∘ₗ layerGen M (barT L p) a m
  let rz := r ∘ₗ (TensorProduct.mk k (barSum M L).V (barSum N K).V).flip v' ∘ₗ
    barSumIncl M L p ∘ₗ layerGen M (barT L p) a m
  suffices hz : lz = rz from LinearMap.congr_fun hz z
  refine (barT L p a).hom_ext fun hz qz z' hz_mem => ?_
  let u'' := barSumIncl M L p (layerGen M (barT L p) a m z')
  change l (u'' ⊗ₜ[k] v') = r (u'' ⊗ₜ[k] v')
  refine (show l (u'' ⊗ₜ[k] v') = _ from ?_).trans (hr u'' v').symm
  have h := barShuffle_faces_embed M N L K a b m (barTailIncl K b q w)
    hn_mem (GComplex.sumIncl_mem (fun r => barT L r a) p hz_mem)
  simpa only [l, u'', v', LinearMap.comp_apply, barTailEmbed_incl] using h

/-- The two-sided Eilenberg–Zilber shuffle is a bigraded chain map for the full bar
differential (F l.254–266, 427–438). -/
def barTensorShuffle {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) :
    GComplex.Hom ((barTensor M L).tensor (barTensor N K))
      (barTensor (M.boxtimes N) (L.boxtimes K)) where
  f := (barShuffleInternal M N L K).f
  comm := by
    refine TensorProduct.ext' fun (u : (barSum M L).V) (v : (barSum N K).V) => ?_
    let d₁ := (barSum M L).d
    let d₂ := (barSum N K).d
    let s₁ := (barSum M L).sgn
    let b₁ := barFaceTotal M L
    let b₂ := barFaceTotal N K
    let b₃ := barFaceTotal (M.boxtimes N) (L.boxtimes K)
    let f := (barShuffleInternal M N L K).f
    change f ((d₁ u + b₁ u) ⊗ₜ[k] v + s₁ u ⊗ₜ[k] (d₂ v + b₂ v)) =
      (barSum (M.boxtimes N) (L.boxtimes K)).d (f (u ⊗ₜ[k] v)) + b₃ (f (u ⊗ₜ[k] v))
    have hi : f (d₁ u ⊗ₜ[k] v + s₁ u ⊗ₜ[k] d₂ v) =
        (barSum (M.boxtimes N) (L.boxtimes K)).d (f (u ⊗ₜ[k] v)) :=
      (barShuffleInternal M N L K).comm_apply (u ⊗ₜ[k] v)
    have hb : b₃ (f (u ⊗ₜ[k] v)) =
        f (b₁ u ⊗ₜ[k] v) + f (s₁ u ⊗ₜ[k] b₂ v) := barShuffle_faces M N L K u v
    rw [← hi, hb, add_tmul, tmul_add, map_add, map_add, map_add, map_add]
    abel
  deg_le h q _ hx := (barShuffleInternal M N L K).deg_le h q hx

/-- At bar length zero the shuffle is the Koszul interchange of the four coefficients
(F l.205, 265). -/
theorem barTensorShuffle_pair {C D : DGCat k} (M : C.RightModule) (N : D.RightModule)
    (L : C.LeftModule) (K : D.LeftModule) (c : C.Obj) (d : D.Obj)
    (m : (M.obj c).V) {n : (N.obj d).V} {x : (L.obj c).V} (y : (K.obj d).V)
    {hx qx hn qn : ℤ} (hx_mem : x ∈ (L.obj c).deg hx qx) (hn_mem : n ∈ (N.obj d).deg hn qn) :
    (barTensorShuffle M N L K).f ((barPair M L c).f (m ⊗ₜ[k] x) ⊗ₜ[k]
        (barPair N K d).f (n ⊗ₜ[k] y)) =
      (Int.negOnePow (hx * hn) : ℤ) •
        (barPair (M.boxtimes N) (L.boxtimes K) (c, d)).f ((m ⊗ₜ[k] n) ⊗ₜ[k] (x ⊗ₜ[k] y)) := by
  change (barShuffleInternal M N L K).f
      (barLayerIncl M L 0 (layerGen M (barT L 0) c m x) ⊗ₜ[k]
        barLayerIncl N K 0 (layerGen N (barT K 0) d n y)) =
    (Int.negOnePow (hx * hn) : ℤ) •
      barLayerIncl (M.boxtimes N) (L.boxtimes K) 0
        (layerGen (M.boxtimes N) (barT (L.boxtimes K) 0) (c, d) (m ⊗ₜ[k] n) (x ⊗ₜ[k] y))
  rw [barLayerIncl_eq, barLayerIncl_eq, barLayerIncl_eq]
  refine (barShuffleInternal_gen M N L K 0 0 c d m y hx_mem hn_mem).trans ?_
  rw [ezTotal_incl, ezInternalHom]
  exact congrArg ((Int.negOnePow (hx * hn) : ℤ) • ·)
    (barTailEmbedHom_tmul (M.boxtimes N) (L.boxtimes K) (c, d) (m ⊗ₜ[k] n) 0 (x ⊗ₜ[k] y))

end ExoticS4.DGCat
