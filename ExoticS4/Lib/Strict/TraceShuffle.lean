/-
Cyclic Eilenberg–Zilber shuffle.
Route S K.9; F l.254–266, 562–576.
-/
module

public import ExoticS4.Lib.Strict.TraceShuffleInternal

/-!
# Eilenberg–Zilber shuffle for cyclic Hochschild chains

The compatibility with the right coefficient action supplies the cyclic-face
Leibniz rule. The other faces use the ordinary bar-tail shuffle.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat GComplex TensorProduct BarShuffle DGCat.BarEndpoint

variable {k : Type} [CommRing k] {C D : DGCat k}
variable (P : Bimodule C C) (Q : Bimodule D D)

open Classical in
/-- The right coefficient action on the sum of all bar lengths. -/
def rawRightTailTotal (a b c : C.Obj) (f : (C.Hom a b).V) :
    (barTailInternal (P.left b) c).V →ₗ[k] (barTailInternal (P.left a) c).V :=
  DirectSum.toModule k ℕ _ fun n =>
    barTailIncl (P.left a) c n ∘ₗ (rawRightTail P a b n c).flip f

theorem rawRightTailTotal_incl (a b c : C.Obj) (f : (C.Hom a b).V) (n : ℕ)
    (x : (barT (P.left b) n c).V) :
    rawRightTailTotal P a b c f (barTailIncl (P.left b) c n x) =
      barTailIncl (P.left a) c n (rawRightTail P a b n c x f) :=
  (congrArg (rawRightTailTotal P a b c f)
    (lof_dec_irrel (N := fun n => (barT (P.left b) n c).V)
      (fun a b => Classical.propDecidable (a = b)) instDecidableEqNat n x)).trans
    (DirectSum.toModule_lof k (M := fun n => (barT (P.left b) n c).V) n x)

theorem rawRightTailTotal_id (a c : C.Obj) (x : (barTailInternal (P.left a) c).V) :
    rawRightTailTotal P a a c (C.id a) x = x := by
  suffices h : rawRightTailTotal P a a c (C.id a) = LinearMap.id from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left a) n c) fun n v => ?_
  change rawRightTailTotal P a a c (C.id a) (barTailIncl (P.left a) c n v) = _
  rw [rawRightTailTotal_incl, rawRightTail_id]
  rfl

theorem rawRightTailTotal_prepend (a b c d : C.Obj) (f : (C.Hom a b).V) (g : (C.Hom d c).V)
    (x : (barTailInternal (P.left b) d).V) :
    rawRightTailTotal P a b c f (tailPrepend (P.left b) c d g x) =
      tailPrepend (P.left a) c d g (rawRightTailTotal P a b d f x) := by
  let F := rawRightTailTotal P a b c f ∘ₗ tailPrepend (P.left b) c d g
  let G := tailPrepend (P.left a) c d g ∘ₗ rawRightTailTotal P a b d f
  suffices h : F = G from LinearMap.congr_fun h x
  refine GComplex.sum_ext (A := fun n => barT (P.left b) n d) fun n v => ?_
  change rawRightTailTotal P a b c f (tailPrepend (P.left b) c d g (barTailIncl (P.left b) d n v)) =
    tailPrepend (P.left a) c d g (rawRightTailTotal P a b d f (barTailIncl (P.left b) d n v))
  rw [tailPrepend_incl, rawRightTailTotal_incl, rawRightTailTotal_incl, tailPrepend_incl,
    rawRightTail_gen]

set_option maxHeartbeats 1200000 in
-- Elaboration compares the external bimodule's recursive bar tails in all three shuffle parts.
/-- External shuffle commutes with the signed right action on its two coefficients. -/
theorem rawRightTailTotal_ezInternal (a₀ a₁ : C.Obj) (b₀ b₁ : D.Obj)
    {f : (C.Hom a₀ a₁).V} {g : (D.Hom b₀ b₁).V} {hf qf hg qg : ℤ}
    (hf_mem : f ∈ (C.Hom a₀ a₁).deg hf qf) (hg_mem : g ∈ (D.Hom b₀ b₁).deg hg qg) :
    ∀ (n : ℕ) {r s : ℕ}, r + s = n → ∀ (c : C.Obj) (d : D.Obj)
      {hx qx hy qy : ℤ} {x : (barT (P.left a₁) r c).V} {y : (barT (Q.left b₁) s d).V},
      x ∈ (barT (P.left a₁) r c).deg hx qx → y ∈ (barT (Q.left b₁) s d).deg hy qy →
      rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c, d) (f ⊗ₜ[k] g)
          (ezTotal (P.left a₁) (Q.left b₁) c d
            (barTailIncl (P.left a₁) c r x) (barTailIncl (Q.left b₁) d s y)) =
        (Int.negOnePow (hf * hy) : ℤ) •
          ezTotal (P.left a₀) (Q.left b₀) c d
            (barTailIncl (P.left a₀) c r (rawRightTail P a₀ a₁ r c x f))
            (barTailIncl (Q.left b₀) d s (rawRightTail Q b₀ b₁ s d y g))
  | n, r, s, hn, c, d, hx, qx, hy, qy, x, y, hx_mem, hy_mem => by
    let L := P.left a₁
    let K := Q.left b₁
    let L' := P.left a₀
    let K' := Q.left b₀
    let H := rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c, d) (f ⊗ₜ[k] g)
    let x₀ := barTailIncl L c r x
    let y₀ := barTailIncl K d s y
    let x₁ := barTailIncl L' c r (rawRightTail P a₀ a₁ r c x f)
    let y₁ := barTailIncl K' d s (rawRightTail Q b₀ b₁ s d y g)
    have h₀ : H (ezZeroPart L K c d x₀ y₀) =
        (Int.negOnePow (hf * hy) : ℤ) • ezZeroPart L' K' c d x₁ y₁ := by
      dsimp only [x₀, y₀, x₁, y₁]
      rw [ezZeroPart_incl, ezZeroPart_incl]
      cases r <;> cases s
      · change H (barTailIncl (L.boxtimes K) (c, d) 0 (x ⊗ₜ[k] y)) = _
        refine (rawRightTailTotal_incl (P.boxtimes Q) (a₀, b₀) (a₁, b₁)
          (c, d) (f ⊗ₜ[k] g) 0 (x ⊗ₜ[k] y)).trans ?_
        have h := boxtimesRightActHom_tmul (P.right c) (Q.right d)
          (a₀, b₀) (a₁, b₁) x g hy_mem hf_mem
        refine (congrArg (barTailIncl (L'.boxtimes K') (c, d) 0) h).trans ?_
        rw [map_zsmul, mul_comm hy hf]
        rfl
      all_goals rw [map_zero, smul_zero]
    have hL : H (ezLeftPart L K c d x₀ y₀) =
        (Int.negOnePow (hf * hy) : ℤ) • ezLeftPart L' K' c d x₁ y₁ := by
      rcases r with _ | r
      · dsimp only [x₀, x₁]
        rw [ezLeftPart_incl_zero, ezLeftPart_incl_zero, map_zero, smul_zero]
      · let F := H ∘ₗ (ezLeftPart L K c d).flip y₀ ∘ₗ barTailIncl L c (r + 1)
        let G := ((Int.negOnePow (hf * hy) : ℤ) : k) •
          ((ezLeftPart L' K' c d).flip y₁ ∘ₗ barTailIncl L' c (r + 1) ∘ₗ
            (rawRightTail P a₀ a₁ (r + 1) c).flip f)
        suffices h : F = G by
          exact (LinearMap.congr_fun h x).trans (Int.cast_smul_eq_zsmul k _ _)
        refine barStep_ext (W := barT L r) (c := c) fun c' j z => ?_
        change H (ezLeftPart L K c d (barTailIncl L c (r + 1) (barGen C (barT L r) c c' j z)) y₀) =
          ((Int.negOnePow (hf * hy) : ℤ) : k) •
            ezLeftPart L' K' c d (barTailIncl L' c (r + 1)
              (rawRightTail P a₀ a₁ (r + 1) c (barGen C (barT L r) c c' j z) f)) y₁
        rw [Int.cast_smul_eq_zsmul, rawRightTail_gen, ← tailPrepend_incl L c c',
          ← tailPrepend_incl L' c c', ezLeftPart_prepend, ezLeftPart_prepend]
        refine (rawRightTailTotal_prepend (P.boxtimes Q) (a₀, b₀) (a₁, b₁)
          (c, d) (c', d) (f ⊗ₜ[k] g) (j ⊗ₜ[k] D.id d) _).trans ?_
        let m := tailPrepend (L'.boxtimes K') (c, d) (c', d) (j ⊗ₜ[k] D.id d)
        let F' := m ∘ₗ rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c', d) (f ⊗ₜ[k] g)
          ∘ₗ (ezTotal L K c' d).flip y₀ ∘ₗ barTailIncl L c' r
        let G' := ((Int.negOnePow (hf * hy) : ℤ) : k) •
          (m ∘ₗ (ezTotal L' K' c' d).flip y₁ ∘ₗ barTailIncl L' c' r ∘ₗ
            (rawRightTail P a₀ a₁ r c').flip f)
        suffices h : F' = G' by
          exact (LinearMap.congr_fun h z).trans (Int.cast_smul_eq_zsmul k _ _)
        refine (barT L r c').hom_ext fun hz qz z' hz_mem => ?_
        change m (rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c', d) (f ⊗ₜ[k] g)
            (ezTotal L K c' d (barTailIncl L c' r z') y₀)) =
          ((Int.negOnePow (hf * hy) : ℤ) : k) • m
            (ezTotal L' K' c' d (barTailIncl L' c' r (rawRightTail P a₀ a₁ r c' z' f)) y₁)
        rw [Int.cast_smul_eq_zsmul]
        exact (congrArg m (rawRightTailTotal_ezInternal a₀ a₁ b₀ b₁ hf_mem hg_mem
          (r + s) rfl c' d hz_mem hy_mem)).trans (map_zsmul m _ _)
    have hR : H (ezRightPart L K c d x₀ y₀) =
        (Int.negOnePow (hf * hy) : ℤ) • ezRightPart L' K' c d x₁ y₁ := by
      rcases s with _ | s
      · dsimp only [y₀, y₁]
        rw [ezRightPart_incl_zero, ezRightPart_incl_zero, map_zero, smul_zero]
      · let F := H ∘ₗ ezRightPart L K c d x₀ ∘ₗ barTailIncl K d (s + 1)
        let G := ((Int.negOnePow (hf * hy) : ℤ) : k) •
          (ezRightPart L' K' c d x₁ ∘ₗ barTailIncl K' d (s + 1) ∘ₗ
            (rawRightTail Q b₀ b₁ (s + 1) d).flip g)
        have h : y ∈ LinearMap.eqLocus F G := by
          refine (barStep_deg_le (W := barT K s) (S := LinearMap.eqLocus F G)
            fun d' hj qj j z hj_mem hz_mem => ?_) hy_mem
          let z₀ := barTailIncl K d' s z
          let z₁ := barTailIncl K' d' s (rawRightTail Q b₀ b₁ s d' z g)
          have hx₀ : x₀ ∈ (barTailInternal L c).deg hx qx :=
            GComplex.sumIncl_mem _ _ hx_mem
          have hx₁ : x₁ ∈ (barTailInternal L' c).deg (hx + hf) (qx + qf) :=
            GComplex.sumIncl_mem _ _ (rawRightTail_mem P a₀ a₁ r c hx_mem hf_mem rfl rfl)
          change H (ezRightPart L K c d x₀
            (barTailIncl K d (s + 1) (barGen D (barT K s) d d' j z))) =
            ((Int.negOnePow (hf * hy) : ℤ) : k) • ezRightPart L' K' c d x₁ (barTailIncl K' d (s + 1)
              (rawRightTail Q b₀ b₁ (s + 1) d (barGen D (barT K s) d d' j z) g))
          rw [Int.cast_smul_eq_zsmul, rawRightTail_gen, ← tailPrepend_incl K d d',
            ← tailPrepend_incl K' d d',
            ezRightPart_prepend L K c d d' z₀ hx₀ hj_mem,
            ezRightPart_prepend L' K' c d d' z₁ hx₁ hj_mem, map_zsmul]
          refine (congrArg ((Int.negOnePow (hx * (hj + 1 - 1)) : ℤ) • ·)
            (rawRightTailTotal_prepend (P.boxtimes Q) (a₀, b₀) (a₁, b₁)
              (c, d) (c, d') (f ⊗ₜ[k] g) (C.id c ⊗ₜ[k] j) _)).trans ?_
          let m := tailPrepend (L'.boxtimes K') (c, d) (c, d') (C.id c ⊗ₜ[k] j)
          have hrec := rawRightTailTotal_ezInternal a₀ a₁ b₀ b₁ hf_mem hg_mem
            (r + s) rfl c d' hx_mem hz_mem
          refine (congrArg ((Int.negOnePow (hx * (hj + 1 - 1)) : ℤ) • m ·) hrec).trans ?_
          rw [map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
            ← Int.negOnePow_add, ← Int.negOnePow_add]
          have hExp : hx * (hj + 1 - 1) + hf * (hy - hj) =
              hf * hy + (hx + hf) * (hj + 1 - 1) + 2 * (-(hf * hj)) := by ring
          rw [negOnePow_congr_even' _ _ _ hExp]
        exact h.trans (Int.cast_smul_eq_zsmul k _ _)
    change H (ezTotal L K c d x₀ y₀) = (Int.negOnePow (hf * hy) : ℤ) • ezTotal L' K' c d x₁ y₁
    rw [ezTotal_apply_parts, map_add, map_add, h₀, hL, hR, ← smul_add, ← smul_add,
      ← ezTotal_apply_parts]
termination_by n _ _ _ _ _ _ _ _ _ _ _ _ _ => n
decreasing_by all_goals omega

/-- The signed right action commutes with the shuffle on total bar tails. -/
theorem rawRightTailTotal_ez (a₀ a₁ c : C.Obj) (b₀ b₁ d : D.Obj)
    {f : (C.Hom a₀ a₁).V} {g : (D.Hom b₀ b₁).V} {hf qf hg qg : ℤ}
    (hf_mem : f ∈ (C.Hom a₀ a₁).deg hf qf) (hg_mem : g ∈ (D.Hom b₀ b₁).deg hg qg)
    {hx qx hy qy : ℤ}
    {x : (barTailInternal (P.left a₁) c).V} {y : (barTailInternal (Q.left b₁) d).V}
    (hx_mem : x ∈ (barTailInternal (P.left a₁) c).deg hx qx)
    (hy_mem : y ∈ (barTailInternal (Q.left b₁) d).deg hy qy) :
    rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c, d) (f ⊗ₜ[k] g)
        (ezTotal (P.left a₁) (Q.left b₁) c d x y) =
      (Int.negOnePow (hf * hy) : ℤ) • ezTotal (P.left a₀) (Q.left b₀) c d
        (rawRightTailTotal P a₀ a₁ c f x) (rawRightTailTotal Q b₀ b₁ d g y) := by
  let H := rawRightTailTotal (P.boxtimes Q) (a₀, b₀) (a₁, b₁) (c, d) (f ⊗ₜ[k] g)
  let F := rawRightTailTotal P a₀ a₁ c f
  let G := rawRightTailTotal Q b₀ b₁ d g
  let E₁ := ezTotal (P.left a₁) (Q.left b₁) c d
  let E₂ := ezTotal (P.left a₀) (Q.left b₀) c d
  let χ := (Int.negOnePow (hf * hy) : ℤ)
  let l := H ∘ₗ E₁.flip y
  let r := (χ : k) • (E₂.flip (G y) ∘ₗ F)
  have hlr : x ∈ LinearMap.eqLocus l r := by
    refine (GComplex.sum_deg_le (A := fun r => barT (P.left a₁) r c)
      (S := LinearMap.eqLocus l r) fun m x' hx' => ?_) hx_mem
    let u := barTailIncl (P.left a₁) c m x'
    let l' := H ∘ₗ E₁ u
    let r' := (χ : k) • (E₂ (F u) ∘ₗ G)
    have h : y ∈ LinearMap.eqLocus l' r' := by
      refine (GComplex.sum_deg_le (A := fun r => barT (Q.left b₁) r d)
        (S := LinearMap.eqLocus l' r') fun n y' hy' => ?_) hy_mem
      let v := barTailIncl (Q.left b₁) d n y'
      change H (E₁ u v) = (χ : k) • E₂ (F u) (G v)
      dsimp only [F, G, u, v]
      rw [Int.cast_smul_eq_zsmul, rawRightTailTotal_incl, rawRightTailTotal_incl]
      exact rawRightTailTotal_ezInternal P Q a₀ a₁ b₀ b₁ hf_mem hg_mem (m + n) rfl c d hx' hy'
    exact h
  exact hlr.trans (Int.cast_smul_eq_zsmul k _ _)

open Classical in
/-- The cyclic face on the total raw cyclic tensors. -/
def rawCyclicTotal : RawChains P →ₗ[k] RawChains P :=
  DirectSum.toModule k ℕ (RawChains P) fun n => match n with
    | 0 => 0
    | n + 1 => (sumIncl (rawLayerComplex P) n) ∘ₗ rawCyclic P n

theorem rawCyclicTotal_incl_zero (x : RawLayer P 0) :
    rawCyclicTotal P (sumIncl (rawLayerComplex P) 0 x) = 0 :=
  (congrArg (rawCyclicTotal P)
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem rawCyclicTotal_incl_succ (n : ℕ) (x : RawLayer P (n + 1)) :
    rawCyclicTotal P (sumIncl (rawLayerComplex P) (n + 1) x) =
      sumIncl (rawLayerComplex P) n (rawCyclic P n x) :=
  (congrArg (rawCyclicTotal P)
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

theorem rawBoundary_eq_noncyclic_add_cyclic :
    rawBoundary P = rawNoncyclicTotal P + rawCyclicTotal P := by
  refine GComplex.sum_ext fun n x => ?_
  cases n with
  | zero =>
    rw [rawBoundary_incl_zero, LinearMap.add_apply, rawNoncyclicTotal_incl_zero,
      rawCyclicTotal_incl_zero, add_zero]
  | succ n =>
    rw [rawBoundary_incl_succ, LinearMap.add_apply, rawNoncyclicTotal_incl_succ,
      rawCyclicTotal_incl_succ, rawBoundaryLayer, LinearMap.add_apply, map_add]

theorem rawCyclicTotal_base_zero (a : C.Obj) (x : (P.obj a a).V) :
    rawCyclicTotal P ((rawBaseHom P a).f (barTailIncl (P.left a) a 0 x)) = 0 := by
  rw [rawBaseHom_incl, rawCyclicTotal_incl_zero]

theorem rawCyclicTotal_base_prepend (a b : C.Obj)
    {f : (C.Hom b a).V} {x : (barTailInternal (P.left a) b).V} {hf qf hx qx : ℤ}
    (hf_mem : f ∈ (C.Hom b a).deg hf qf) (hx_mem : x ∈ (barTailInternal (P.left a) b).deg hx qx) :
    rawCyclicTotal P ((rawBaseHom P a).f (tailPrepend (P.left a) a b f x)) =
      -((Int.negOnePow (hf * hx) : ℤ) •
        (rawBaseHom P b).f (rawRightTailTotal P b a b f x)) := by
  let F := rawCyclicTotal P ∘ₗ (rawBaseHom P a).f ∘ₗ tailPrepend (P.left a) a b f
  let G := -(((Int.negOnePow (hf * hx) : ℤ) : k) •
    ((rawBaseHom P b).f ∘ₗ rawRightTailTotal P b a b f))
  have h : x ∈ LinearMap.eqLocus F G := by
    refine (GComplex.sum_deg_le (A := fun n => barT (P.left a) n b)
      (S := LinearMap.eqLocus F G) fun n y hy => ?_) hx_mem
    change rawCyclicTotal P ((rawBaseHom P a).f
        (tailPrepend (P.left a) a b f (barTailIncl (P.left a) b n y))) =
      -(((Int.negOnePow (hf * hx) : ℤ) : k) • (rawBaseHom P b).f
        (rawRightTailTotal P b a b f (barTailIncl (P.left a) b n y)))
    rw [Int.cast_smul_eq_zsmul, tailPrepend_incl, rawBaseHom_incl, rawCyclicTotal_incl_succ]
    change sumIncl (rawLayerComplex P) n (rawCyclic P n (rawGen P n a b f y)) = _
    rw [rawCyclic_gen, rawRotate_tmul P n a b hf_mem hy, map_neg, map_zsmul, map_zsmul,
      rawRightTailTotal_incl, rawBaseHom_incl]
  exact h.trans (congrArg Neg.neg (Int.cast_smul_eq_zsmul k _ _))

set_option maxHeartbeats 600000 in
-- The cyclic face changes the product base object and normalizes two nested Koszul signs.
private theorem rawShuffleCyclicLeft_prepend (a a' : C.Obj) (b : D.Obj)
    {f : (C.Hom a' a).V} {x : (barTailInternal (P.left a) a').V}
    {y : (barTailInternal (Q.left b) b).V}
    {hf qf hx qx hy qy : ℤ} (hf_mem : f ∈ (C.Hom a' a).deg hf qf)
    (hx_mem : x ∈ (barTailInternal (P.left a) a').deg hx qx)
    (hy_mem : y ∈ (barTailInternal (Q.left b) b).deg hy qy) :
    rawCyclicTotal (P.boxtimes Q) ((rawBaseHom (P.boxtimes Q) (a, b)).f
        (ezLeftPart (P.left a) (Q.left b) a b (tailPrepend (P.left a) a a' f x) y)) =
      (rawShuffleInternal P Q).f
        (rawCyclicTotal P ((rawBaseHom P a).f (tailPrepend (P.left a) a a' f x)) ⊗ₜ[k]
          (rawBaseHom Q b).f y) := by
  let B := P.boxtimes Q
  let L := P.left a
  let K := Q.left b
  have hF : f ⊗ₜ[k] D.id b ∈ ((C.tensor D).Hom (a', b) (a, b)).deg hf qf :=
    GComplex.tmul_mem_tensorDeg _ _ hf_mem (D.id_deg b) (add_zero _) (add_zero _)
  have hT : ezTotal L K a' b x y ∈
      (barTailInternal (L.boxtimes K) (a', b)).deg (hx + hy) (qx + qy) :=
    (ezTotalInternalHom L K a' b).deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hx_mem hy_mem rfl rfl)
  rw [ezLeftPart_prepend]
  refine (rawCyclicTotal_base_prepend B (a, b) (a', b) hF hT).trans ?_
  have hAct := rawRightTailTotal_ez P Q a' a a' b b b hf_mem (D.id_deg b) hx_mem hy_mem
  rw [rawRightTailTotal_id] at hAct
  refine (congrArg (fun u => -((Int.negOnePow (hf * (hx + hy)) : ℤ) • (rawBaseHom B (a', b)).f u))
    hAct).trans ?_
  rw [rawCyclicTotal_base_prepend P a a' hf_mem hx_mem, neg_tmul, map_neg, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, zsmul_tmul'', map_zsmul, rawShuffleInternal_base]
  have hExp : hf * (hx + hy) + hf * hy = hf * hx + 2 * (hf * hy) := by ring
  rw [negOnePow_congr_even' _ _ _ hExp]

set_option maxHeartbeats 600000 in
-- The right coordinate carries both the shuffle sign and the sign from cyclic rotation.
private theorem rawShuffleCyclicRight_prepend (a : C.Obj) (b b' : D.Obj)
    {g : (D.Hom b' b).V} {x : (barTailInternal (P.left a) a).V}
    {y : (barTailInternal (Q.left b) b').V}
    {hg qg hx qx hy qy : ℤ} (hg_mem : g ∈ (D.Hom b' b).deg hg qg)
    (hx_mem : x ∈ (barTailInternal (P.left a) a).deg hx qx)
    (hy_mem : y ∈ (barTailInternal (Q.left b) b').deg hy qy) :
    rawCyclicTotal (P.boxtimes Q) ((rawBaseHom (P.boxtimes Q) (a, b)).f
        (ezRightPart (P.left a) (Q.left b) a b x (tailPrepend (Q.left b) b b' g y))) =
      (rawShuffleInternal P Q).f
        ((rawInternalComplex P).sgn ((rawBaseHom P a).f x) ⊗ₜ[k]
          rawCyclicTotal Q ((rawBaseHom Q b).f (tailPrepend (Q.left b) b b' g y))) := by
  let B := P.boxtimes Q
  let L := P.left a
  let K := Q.left b
  have hG : C.id a ⊗ₜ[k] g ∈ ((C.tensor D).Hom (a, b') (a, b)).deg hg qg :=
    GComplex.tmul_mem_tensorDeg _ _ (C.id_deg a) hg_mem (zero_add _) (zero_add _)
  have hT : ezTotal L K a b' x y ∈
      (barTailInternal (L.boxtimes K) (a, b')).deg (hx + hy) (qx + qy) :=
    (ezTotalInternalHom L K a b').deg_le _ _
      (GComplex.tmul_mem_tensorDeg _ _ hx_mem hy_mem rfl rfl)
  rw [ezRightPart_prepend L K a b b' y hx_mem hg_mem, map_zsmul, map_zsmul]
  refine (congrArg ((Int.negOnePow (hx * (hg - 1)) : ℤ) • ·)
    (rawCyclicTotal_base_prepend B (a, b) (a, b') hG hT)).trans ?_
  have hAct := rawRightTailTotal_ez P Q a a a b' b b' (C.id_deg a) hg_mem hx_mem hy_mem
  rw [rawRightTailTotal_id, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at hAct
  refine (congrArg (fun u => (Int.negOnePow (hx * (hg - 1)) : ℤ) •
    -((Int.negOnePow (hg * (hx + hy)) : ℤ) • (rawBaseHom B (a, b')).f u)) hAct).trans ?_
  rw [rawCyclicTotal_base_prepend Q b b' hg_mem hy_mem, ← (rawBaseHom P a).sgn_apply,
    (barTailInternal L a).sgn_eq_smul hx_mem, Int.cast_smul_eq_zsmul, map_zsmul, tmul_neg, map_neg,
    zsmul_tmul'', map_zsmul, tmul_zsmul'', map_zsmul, rawShuffleInternal_base, smul_neg,
    smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
    ← Int.negOnePow_add, ← Int.negOnePow_add]
  have hExp : hx * (hg - 1) + hg * (hx + hy) = hx + hg * hy + 2 * (hx * (hg - 1)) := by ring
  rw [negOnePow_congr_even' _ _ _ hExp]

private theorem rawShuffleCyclicLeft (a : C.Obj) (b : D.Obj)
    (x : (barTailInternal (P.left a) a).V) (y : (barTailInternal (Q.left b) b).V) :
    rawCyclicTotal (P.boxtimes Q) ((rawBaseHom (P.boxtimes Q) (a, b)).f
        (ezLeftPart (P.left a) (Q.left b) a b x y)) =
      (rawShuffleInternal P Q).f
        (rawCyclicTotal P ((rawBaseHom P a).f x) ⊗ₜ[k] (rawBaseHom Q b).f y) := by
  let L := P.left a
  let K := Q.left b
  let B := P.boxtimes Q
  let U := barTailInternal L a
  let V := barTailInternal K b
  let S := rawCyclicTotal B ∘ₗ (rawBaseHom B (a, b)).f
  let A := rawCyclicTotal P ∘ₗ (rawBaseHom P a).f
  let D := (rawBaseHom Q b).f
  let E := ezLeftPart L K a b
  let f := LinearMap.compr₂ E S
  let g : U.V →ₗ[k] V.V →ₗ[k] RawChains B := LinearMap.compr₂ (TensorProduct.mk k U.V V.V)
    ((rawShuffleInternal P Q).f ∘ₗ TensorProduct.map A D)
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine GComplex.sum_ext (A := fun n => barT L n a) fun n x' => ?_
  refine V.hom_ext fun hy qy y' hy_mem => ?_
  cases n with
  | zero =>
    change S (E (barTailIncl L a 0 x') y') =
      (rawShuffleInternal P Q).f (rawCyclicTotal P ((rawBaseHom P a).f
        (barTailIncl L a 0 x')) ⊗ₜ[k] D y')
    rw [ezLeftPart_incl_zero, map_zero, rawCyclicTotal_base_zero, zero_tmul, map_zero]
  | succ n =>
    let f' := S ∘ₗ E.flip y' ∘ₗ barTailIncl L a (n + 1)
    let g' := (rawShuffleInternal P Q).f ∘ₗ
      (TensorProduct.mk k (RawChains P) (RawChains Q)).flip (D y') ∘ₗ A ∘ₗ barTailIncl L a (n + 1)
    suffices h : f' = g' from LinearMap.congr_fun h x'
    refine (barT L (n + 1) a).hom_ext fun hx qx u hu => ?_
    refine (barStep_deg_le (W := barT L n) (S := LinearMap.eqLocus f' g')
      fun a' hf qf F v hF hv => ?_) hu
    change S (E (barTailIncl L a (n + 1) (barGen C (barT L n) a a' F v)) y') =
      (rawShuffleInternal P Q).f
        (A (barTailIncl L a (n + 1) (barGen C (barT L n) a a' F v)) ⊗ₜ[k] D y')
    rw [← tailPrepend_incl L a a']
    exact rawShuffleCyclicLeft_prepend P Q a a' b hF (GComplex.sumIncl_mem _ _ hv) hy_mem

private theorem rawShuffleCyclicRight (a : C.Obj) (b : D.Obj)
    (x : (barTailInternal (P.left a) a).V) (y : (barTailInternal (Q.left b) b).V) :
    rawCyclicTotal (P.boxtimes Q) ((rawBaseHom (P.boxtimes Q) (a, b)).f
        (ezRightPart (P.left a) (Q.left b) a b x y)) =
      (rawShuffleInternal P Q).f ((rawInternalComplex P).sgn ((rawBaseHom P a).f x) ⊗ₜ[k]
        rawCyclicTotal Q ((rawBaseHom Q b).f y)) := by
  let L := P.left a
  let K := Q.left b
  let B := P.boxtimes Q
  let U := barTailInternal L a
  let V := barTailInternal K b
  let S := rawCyclicTotal B ∘ₗ (rawBaseHom B (a, b)).f
  let A := (rawInternalComplex P).sgn ∘ₗ (rawBaseHom P a).f
  let d₁ := rawCyclicTotal Q ∘ₗ (rawBaseHom Q b).f
  let E := ezRightPart L K a b
  let f := (LinearMap.compr₂ E S).flip
  let g : V.V →ₗ[k] U.V →ₗ[k] RawChains B := (LinearMap.compr₂ (TensorProduct.mk k U.V V.V)
    ((rawShuffleInternal P Q).f ∘ₗ TensorProduct.map A d₁)).flip
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h y) x
  refine GComplex.sum_ext (A := fun n => barT K n b) fun n y' => ?_
  refine U.hom_ext fun hx qx x' hx_mem => ?_
  cases n with
  | zero =>
    change S (E x' (barTailIncl K b 0 y')) =
      (rawShuffleInternal P Q).f
        (A x' ⊗ₜ[k] rawCyclicTotal Q ((rawBaseHom Q b).f (barTailIncl K b 0 y')))
    rw [ezRightPart_incl_zero, map_zero, rawCyclicTotal_base_zero, tmul_zero, map_zero]
  | succ n =>
    let f' := S ∘ₗ E x' ∘ₗ barTailIncl K b (n + 1)
    let g' := (rawShuffleInternal P Q).f ∘ₗ
      TensorProduct.mk k (RawChains P) (RawChains Q) (A x') ∘ₗ d₁ ∘ₗ barTailIncl K b (n + 1)
    suffices h : f' = g' from LinearMap.congr_fun h y'
    refine (barT K (n + 1) b).hom_ext fun hy qy u hu => ?_
    refine (barStep_deg_le (W := barT K n) (S := LinearMap.eqLocus f' g')
      fun b' hg qg G v hG hv => ?_) hu
    change S (E x' (barTailIncl K b (n + 1) (barGen D (barT K n) b b' G v))) =
      (rawShuffleInternal P Q).f
        (A x' ⊗ₜ[k] d₁ (barTailIncl K b (n + 1) (barGen D (barT K n) b b' G v)))
    rw [← tailPrepend_incl K b b']
    exact rawShuffleCyclicRight_prepend P Q a b b' hG hx_mem (GComplex.sumIncl_mem _ _ hv)

private theorem rawShuffleCyclicZero (a : C.Obj) (b : D.Obj)
    (x : (barTailInternal (P.left a) a).V) (y : (barTailInternal (Q.left b) b).V) :
    rawCyclicTotal (P.boxtimes Q) ((rawBaseHom (P.boxtimes Q) (a, b)).f
      (ezZeroPart (P.left a) (Q.left b) a b x y)) = 0 := by
  let L := P.left a
  let K := Q.left b
  let B := P.boxtimes Q
  let f := LinearMap.compr₂ (ezZeroPart L K a b)
    (rawCyclicTotal B ∘ₗ (rawBaseHom B (a, b)).f)
  suffices h : f = 0 from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine GComplex.sum_ext (A := fun r => barT L r a) fun r x' =>
    GComplex.sum_ext (A := fun s => barT K s b) fun s y' => ?_
  change rawCyclicTotal B ((rawBaseHom B (a, b)).f
    (ezZeroPart L K a b (barTailIncl L a r x') (barTailIncl K b s y'))) = 0
  rw [ezZeroPart_incl]
  cases r <;> cases s
  · exact rawCyclicTotal_base_zero B (a, b) (x' ⊗ₜ[k] y')
  all_goals rw [map_zero, map_zero]

/-- The cyclic face satisfies the signed Leibniz rule on the external shuffle (F l.562–576). -/
theorem rawShuffleInternal_cyclic (x : RawChains P) (y : RawChains Q) :
    rawCyclicTotal (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) =
      (rawShuffleInternal P Q).f (rawCyclicTotal P x ⊗ₜ[k] y) +
        (rawShuffleInternal P Q).f ((rawInternalComplex P).sgn x ⊗ₜ[k] rawCyclicTotal Q y) := by
  let B := LinearMap.compr₂ (TensorProduct.mk k _ _) (rawShuffleInternal P Q).f
  let f := LinearMap.compr₂ B (rawCyclicTotal (P.boxtimes Q))
  let g := B ∘ₗ rawCyclicTotal P +
    (B.flip ∘ₗ rawCyclicTotal Q).flip ∘ₗ (rawInternalComplex P).sgn
  suffices h : f = g from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine rawBaseHom_ext P fun a x' => ?_
  refine rawBaseHom_ext Q fun b y' => ?_
  change rawCyclicTotal (P.boxtimes Q)
      ((rawShuffleInternal P Q).f ((rawBaseHom P a).f x' ⊗ₜ[k] (rawBaseHom Q b).f y')) =
    (rawShuffleInternal P Q).f
      (rawCyclicTotal P ((rawBaseHom P a).f x') ⊗ₜ[k] (rawBaseHom Q b).f y') +
    (rawShuffleInternal P Q).f
      ((rawInternalComplex P).sgn ((rawBaseHom P a).f x') ⊗ₜ[k]
        rawCyclicTotal Q ((rawBaseHom Q b).f y'))
  rw [rawShuffleInternal_base, ezTotal_apply_parts, map_add, map_add, map_add, map_add,
    rawShuffleCyclicZero, zero_add, rawShuffleCyclicLeft, rawShuffleCyclicRight]

/-- The two parts of the Hochschild boundary satisfy Leibniz under the shuffle. -/
theorem rawShuffleInternal_boundary (x : RawChains P) (y : RawChains Q) :
    rawBoundary (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) =
      (rawShuffleInternal P Q).f (rawBoundary P x ⊗ₜ[k] y) +
      (rawShuffleInternal P Q).f ((rawInternalComplex P).sgn x ⊗ₜ[k] rawBoundary Q y) := by
  rw [rawBoundary_eq_noncyclic_add_cyclic P, rawBoundary_eq_noncyclic_add_cyclic Q,
    rawBoundary_eq_noncyclic_add_cyclic (P.boxtimes Q), LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, rawShuffleInternal_noncyclic, rawShuffleInternal_cyclic]
  simp only [add_tmul, tmul_add, map_add]
  abel

/-- Eilenberg–Zilber shuffle for the unnormalized cyclic Hochschild complexes. -/
def rawShuffle : Hom ((rawComplex P).tensor (rawComplex Q)) (rawComplex (P.boxtimes Q)) where
  f := (rawShuffleInternal P Q).f
  comm := TensorProduct.ext' fun (x : RawChains P) (y : RawChains Q) => by
    let U := rawInternalComplex P
    let V := rawInternalComplex Q
    change (rawShuffleInternal P Q).f
        ((((U.d x + rawBoundary P x) ⊗ₜ[k] y +
          U.sgn x ⊗ₜ[k] (V.d y + rawBoundary Q y)) : (U.tensor V).V)) =
      (rawInternalComplex (P.boxtimes Q)).d ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y)) +
        rawBoundary (P.boxtimes Q) ((rawShuffleInternal P Q).f (x ⊗ₜ[k] y))
    have h := (rawShuffleInternal P Q).comm_apply (x ⊗ₜ[k] y)
    rw [GComplex.tensor_d_tmul] at h
    rw [rawShuffleInternal_boundary, ← h]
    simp only [add_tmul, tmul_add, map_add]
    abel
  deg_le h q := (rawShuffleInternal P Q).deg_le h q

end ExoticS4.Strict.Trace
