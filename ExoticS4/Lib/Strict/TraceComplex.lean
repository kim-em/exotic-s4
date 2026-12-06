/-
Normalized cyclic Hochschild dg complexes for strict ordinary and twisted coefficients, Route S K.9.
F l.205-217, 254-266; X l.253-256, 1752-1756, 5857-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceNormalization

/-!
# The normalized cyclic Hochschild `GComplex`

This file descends the cyclic Hochschild boundary from `RawChains P` to the
scalar-identity normalized direct-sum module `Chains P`, proves square-zero and
bidegree `(1, 0)` of the total differential `internalD P + boundary P`, and
assembles `Trace.complex P : GComplex k` together with its twisted counterpart
`Trace.twistedComplex P T = Trace.complex (P.twist T)` and the surjective
normalization chain map `Trace.normalizeChainHom`.

Functoriality under strict bimodule maps, length-zero/one boundary formulas, and
balanced evaluations are in `TraceMap`. No positivity or homological-degree-zero
restriction is imposed, and everything holds over any commutative ring `k`.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- Extensionality for degree-preserving chain maps. -/
@[ext]
theorem Hom.ext {A B : GComplex k} {φ ψ : Hom A B} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ
  cases ψ
  congr

/-- Degree-preserving chain maps commute with every homogeneous projection. -/
theorem Hom.comp_proj {A B : GComplex k} (φ : Hom A B) (p : ℤ × ℤ) :
    φ.f ∘ₗ A.proj p = B.proj p ∘ₗ φ.f := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply]
  by_cases hp : (h, q) = p
  · subst hp
    rw [A.proj_of_mem (h, q) hx, B.proj_of_mem (h, q) (φ.deg_le h q hx)]
  · rw [A.proj_of_mem_ne hp hx, map_zero, B.proj_of_mem_ne hp (φ.deg_le h q hx)]

/-- A surjective chain map is surjective on every homogeneous bidegree summand. -/
theorem Hom.surjective_deg {A B : GComplex k} (φ : Hom A B)
    (hsurj : Function.Surjective φ.f) {h q : ℤ} {y : B.V} (hy : y ∈ B.deg h q) :
    ∃ x ∈ A.deg h q, φ.f x = y := by
  rcases hsurj y with ⟨z, rfl⟩
  refine ⟨A.proj (h, q) z, A.proj_mem (h, q) z, ?_⟩
  exact (LinearMap.congr_fun (φ.comp_proj (h, q)) z).trans (B.proj_of_mem (h, q) hy)

/-- Naturality of the Koszul interchange with respect to degree-preserving chain maps. -/
theorem koszul_natural {A A' B B' : GComplex k} (φ : Hom A A') (ψ : Hom B B') :
    koszul A' B' ∘ₗ TensorProduct.map φ.f ψ.f =
      TensorProduct.map ψ.f φ.f ∘ₗ koszul A B := by
  refine tensor_hom_ext A B fun h q r s x y hx hy => ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [koszul_tmul A' B' (φ.deg_le h q hx) (ψ.deg_le r s hy),
    koszul_tmul A B hx hy, map_zsmul, TensorProduct.map_tmul]

end ExoticS4.GComplex

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

/-! ### Graded internal chain map for normalization -/

/-- Normalization on open tails commutes with internal differentials. -/
theorem normalizeTail_d (a : C.Obj) : ∀ (n : ℕ) (c : C.Obj),
    normalizeTail P a n c ∘ₗ (barT (P.left a) n c).d =
      tailD P a n c ∘ₗ normalizeTail P a n c
  | 0, _ => rfl
  | n + 1, c => by
    classical
    refine barStep_ext fun b f y => ?_
    have ih : normalizeTail P a n b ((barT (P.left a) n b).d y) =
        tailD P a n b (normalizeTail P a n b y) :=
      LinearMap.congr_fun (normalizeTail_d a n b) y
    have h₁ : normalizeTail P a (n + 1) c
        ((barT (P.left a) (n + 1) c).d (barGen C (barT (P.left a) n) c b f y)) =
        -prepend P a n b c ((C.Hom b c).d f) (normalizeTail P a n b y) -
          prepend P a n b c ((C.Hom b c).sgn f) (tailD P a n b (normalizeTail P a n b y)) := by
      refine (congrArg (normalizeTail P a (n + 1) c)
        (barStep_d_gen (barT (P.left a) n) c b f y)).trans ?_
      refine (map_sub (normalizeTail P a (n + 1) c) _ _).trans ?_
      refine congrArg₂ (· - ·)
        ((map_neg (normalizeTail P a (n + 1) c) _).trans
          (congrArg Neg.neg (normalizeTail_gen P a n b c ((C.Hom b c).d f) y)))
        ((normalizeTail_gen P a n b c ((C.Hom b c).sgn f) ((barT (P.left a) n b).d y)).trans
          (congrArg (prepend P a n b c ((C.Hom b c).sgn f)) ih))
    have h₂ : tailD P a (n + 1) c
        (normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f y)) =
        -prepend P a n b c ((C.Hom b c).d f) (normalizeTail P a n b y) -
          prepend P a n b c ((C.Hom b c).sgn f) (tailD P a n b (normalizeTail P a n b y)) := by
      refine (congrArg (tailD P a (n + 1) c) (normalizeTail_gen P a n b c f y)).trans ?_
      refine (DirectSum.lmap_lof
        (fun d => tensorInternal (-reducedD C d c) (-reducedParity C d c) (tailD P a n d)) b
        (reduce C b c f ⊗ₜ normalizeTail P a n b y)).trans ?_
      simp only [prepend, tensorInternal, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.neg_apply, LinearMap.id_apply, reducedD_reduce, reducedParity_reduce,
        TensorProduct.neg_tmul, map_add, map_neg, sub_eq_add_neg]
    exact h₁.trans h₂.symm

/-- Normalization on open tails preserves both total degrees. -/
theorem normalizeTail_mem (a : C.Obj) : ∀ (n : ℕ) (c : C.Obj) {h q : ℤ}
    {x : (barT (P.left a) n c).V},
    x ∈ (barT (P.left a) n c).deg h q →
      normalizeTail P a n c x ∈ (normalizedTail P a n c).deg h q
  | 0, c, h, q, x, hx => by
    rw [normalizedTail_degree_zero]
    exact hx
  | n + 1, c, h, q, x, hx => by
    refine (barStep_deg_le (S := ((normalizedTail P a (n + 1) c).deg h q).comap
      (normalizeTail P a (n + 1) c)) fun b h₁ q₁ f y hf hy => ?_) hx
    change normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f y) ∈
      (normalizedTail P a (n + 1) c).deg h q
    rw [normalizeTail_gen]
    have hmem := prepend_mem P a n b c hf (normalizeTail_mem a n b hy)
    have hh : (h₁ + 1) + (h - h₁) - 1 = h := by omega
    have hq : q₁ + (q - q₁) = q := by omega
    rwa [hh, hq] at hmem

/-- Open-tail normalization as a degree-preserving chain map of internal complexes. -/
def normalizeTailHom (a : C.Obj) (n : ℕ) (c : C.Obj) :
    GComplex.Hom (barT (P.left a) n c) (normalizedTail P a n c) where
  f := normalizeTail P a n c
  comm := (normalizeTail_d P a n c).trans (congrArg (· ∘ₗ normalizeTail P a n c)
    (normalizedTail_d P a n c).symm)
  deg_le _ _ _ hx := normalizeTail_mem P a n c hx

/-- Layer normalization as a degree-preserving chain map of internal complexes. -/
def normalizeLayerHom (n : ℕ) :
    GComplex.Hom (rawLayerComplex P n) (layerComplex P n) where
  f := normalizeLayer P n
  comm := by
    classical
    refine GComplex.sum_ext fun a x => ?_
    exact ((congrArg (normalizeLayer P n)
      (GComplex.sum_d_incl (fun a => barT (P.left a) n a) a x)).trans
      (normalizeLayer_incl P n a _)).trans
      (((congrArg (GComplex.sumIncl (fun a => normalizedTail P a n a) a)
        ((normalizeTailHom P a n a).comm_apply x)).trans
        (GComplex.sum_d_incl (fun a => normalizedTail P a n a) a _).symm).trans
        (congrArg (layerComplex P n).d (normalizeLayer_incl P n a x).symm))
  deg_le h q := GComplex.sum_deg_le
    (S := ((layerComplex P n).deg h q).comap (normalizeLayer P n))
    fun a x hx => by
      change normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a x) ∈
        (layerComplex P n).deg h q
      rw [normalizeLayer_incl]
      exact GComplex.sumIncl_mem (fun a => normalizedTail P a n a) a
        ((normalizeTailHom P a n a).deg_le h q hx)

/-- Normalization on a single raw layer summand. -/
theorem normalize_incl (n : ℕ) (x : RawLayer P n) :
    normalize P (GComplex.sumIncl (rawLayerComplex P) n x) =
      GComplex.sumIncl (layerComplex P) n (normalizeLayer P n x) := by
  rw [show GComplex.sumIncl (rawLayerComplex P) n x =
      DirectSum.lof k ℕ (fun n => RawLayer P n) n x from lof_dec_irrel _ _ n x,
    show GComplex.sumIncl (layerComplex P) n (normalizeLayer P n x) =
      DirectSum.lof k ℕ (fun n => Layer P n) n (normalizeLayer P n x) from
      lof_dec_irrel _ _ n (normalizeLayer P n x)]
  exact DirectSum.lmap_lof (fun n => normalizeLayer P n) n x

/-- Full normalization as a degree-preserving chain map of internal complexes. -/
def normalizeInternalHom :
    GComplex.Hom (rawInternalComplex P) (internalComplex P) where
  f := normalize P
  comm := GComplex.sum_ext fun n x =>
    ((congrArg (normalize P) (GComplex.sum_d_incl (rawLayerComplex P) n x)).trans
      (normalize_incl P n _)).trans
      (((congrArg (GComplex.sumIncl (layerComplex P) n)
        ((normalizeLayerHom P n).comm_apply x)).trans
        (GComplex.sum_d_incl (layerComplex P) n _).symm).trans
        (congrArg (internalComplex P).d (normalize_incl P n x).symm))
  deg_le h q := GComplex.sum_deg_le
    (S := ((internalComplex P).deg h q).comap (normalize P))
    fun n x hx => by
      change normalize P (GComplex.sumIncl (rawLayerComplex P) n x) ∈
        (internalComplex P).deg h q
      rw [normalize_incl]
      exact GComplex.sumIncl_mem (layerComplex P) n
        ((normalizeLayerHom P n).deg_le h q hx)

/-- Normalization intertwines the raw internal differential with `internalD`. -/
theorem normalize_rawInternalD (x : RawChains P) :
    normalize P ((rawInternalComplex P).d x) = internalD P (normalize P x) :=
  (show normalize P ((rawInternalComplex P).d x) = (internalComplex P).d (normalize P x) from
    (normalizeInternalHom P).comm_apply x).trans
    (LinearMap.congr_fun (internalComplex_d P) (normalize P x))

/-! ### Normalized right tail action and rotation -/

/-- Right coefficient action on normalized open tails (fixing the acting morphism). -/
def rightTailAct (a b : C.Obj) (f : (C.Hom a b).V) :
    (n : ℕ) → (c : C.Obj) → Tail P b n c →ₗ[k] Tail P a n c
  | 0, c => ((P.right c).actR a b).flip f
  | n + 1, _ => DirectSum.lmap fun d =>
      TensorProduct.map LinearMap.id (rightTailAct a b f n d)

theorem rightTailAct_add (a b : C.Obj) (f g : (C.Hom a b).V) :
    ∀ (n : ℕ) (c : C.Obj),
      rightTailAct P a b (f + g) n c = rightTailAct P a b f n c + rightTailAct P a b g n c
  | 0, c => LinearMap.ext fun x => LinearMap.congr_fun (map_add (((P.right c).actR a b).flip) f g) x
  | n + 1, c => by
    classical
    refine DirectSum.linearMap_ext k (M := fun d => Reduced C d c ⊗[k] Tail P b n d)
      fun d => TensorProduct.ext' fun u y => ?_
    change DirectSum.lmap (fun d₁ => TensorProduct.map
        (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c) (rightTailAct P a b (f + g) n d₁))
        (DirectSum.lof k C.Obj (fun d₁ => Reduced C d₁ c ⊗[k] Tail P b n d₁) d (u ⊗ₜ y)) =
      DirectSum.lmap (fun d₁ => TensorProduct.map
        (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c) (rightTailAct P a b f n d₁))
        (DirectSum.lof k C.Obj (fun d₁ => Reduced C d₁ c ⊗[k] Tail P b n d₁) d (u ⊗ₜ y)) +
      DirectSum.lmap (fun d₁ => TensorProduct.map
        (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c) (rightTailAct P a b g n d₁))
        (DirectSum.lof k C.Obj (fun d₁ => Reduced C d₁ c ⊗[k] Tail P b n d₁) d (u ⊗ₜ y))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, rightTailAct_add a b f g n d,
      LinearMap.add_apply, tmul_add, map_add]

theorem rightTailAct_smul (a b : C.Obj) (r : k) (f : (C.Hom a b).V) :
    ∀ (n : ℕ) (c : C.Obj),
      rightTailAct P a b (r • f) n c = r • rightTailAct P a b f n c
  | 0, c => LinearMap.ext fun x =>
      LinearMap.congr_fun (map_smul (((P.right c).actR a b).flip) r f) x
  | n + 1, c => by
    classical
    refine DirectSum.linearMap_ext k (M := fun d => Reduced C d c ⊗[k] Tail P b n d)
      fun d => TensorProduct.ext' fun u y => ?_
    change DirectSum.lmap (fun d₁ => TensorProduct.map
        (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c) (rightTailAct P a b (r • f) n d₁))
        (DirectSum.lof k C.Obj (fun d₁ => Reduced C d₁ c ⊗[k] Tail P b n d₁) d (u ⊗ₜ y)) =
      r • DirectSum.lmap (fun d₁ => TensorProduct.map
        (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c) (rightTailAct P a b f n d₁))
        (DirectSum.lof k C.Obj (fun d₁ => Reduced C d₁ c ⊗[k] Tail P b n d₁) d (u ⊗ₜ y))
    rw [DirectSum.lmap_lof, DirectSum.lmap_lof]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, rightTailAct_smul a b r f n d,
      LinearMap.smul_apply, tmul_smul, map_smul]

/-- Bilinear right coefficient action on normalized open tails. -/
def rightTail (a b : C.Obj) (n : ℕ) (c : C.Obj) :
    Tail P b n c →ₗ[k] (C.Hom a b).V →ₗ[k] Tail P a n c :=
  ({ toFun := fun f => rightTailAct P a b f n c
     map_add' := fun f g => rightTailAct_add P a b f g n c
     map_smul' := fun r f => rightTailAct_smul P a b r f n c } :
    (C.Hom a b).V →ₗ[k] Tail P b n c →ₗ[k] Tail P a n c).flip

/-- Normalization commutes with the lifted right coefficient action. -/
theorem normalizeTail_rawRightTail (a b : C.Obj) : ∀ (n : ℕ) (c : C.Obj)
    (y : (barT (P.left b) n c).V) (f : (C.Hom a b).V),
    normalizeTail P a n c (rawRightTail P a b n c y f) =
      rightTail P a b n c (normalizeTail P b n c y) f
  | 0, _, _, _ => rfl
  | n + 1, c, y, f => by
    suffices hmap : normalizeTail P a (n + 1) c ∘ₗ (rawRightTail P a b (n + 1) c).flip f =
        rightTailAct P a b f (n + 1) c ∘ₗ normalizeTail P b (n + 1) c from
      LinearMap.congr_fun hmap y
    refine barStep_ext fun d g z => ?_
    change normalizeTail P a (n + 1) c
      (rawRightTail P a b (n + 1) c (barGen C (barT (P.left b) n) c d g z) f) =
      rightTailAct P a b f (n + 1) c
        (normalizeTail P b (n + 1) c (barGen C (barT (P.left b) n) c d g z))
    rw [rawRightTail_gen, normalizeTail_gen, normalizeTail_gen,
      normalizeTail_rawRightTail a b n d z f]
    classical
    exact (DirectSum.lmap_lof (fun d₁ => TensorProduct.map
      (LinearMap.id : Reduced C d₁ c →ₗ[k] Reduced C d₁ c)
      (rightTailAct P a b f n d₁)) d (reduce C d c g ⊗ₜ normalizeTail P b n d z)).symm

/-- Cyclic rotation with normalized tail input. -/
def rotate (n : ℕ) (a b : C.Obj) :
    (C.Hom b a).V ⊗[k] Tail P a n b →ₗ[k] Tail P b n b :=
  TensorProduct.lift (rightTail P b a n b) ∘ₗ
    GComplex.koszul (C.Hom b a) (normalizedTail P a n b)

/-- Normalization commutes with cyclic rotation, killing degenerate tails in `rawRotate`. -/
theorem normalizeTail_rawRotate (n : ℕ) (a b : C.Obj) :
    normalizeTail P b n b ∘ₗ rawRotate P n a b =
      rotate P n a b ∘ₗ TensorProduct.map LinearMap.id (normalizeTail P a n b) := by
  have hlift : normalizeTail P b n b ∘ₗ TensorProduct.lift (rawRightTail P b a n b) =
      TensorProduct.lift (rightTail P b a n b) ∘ₗ
        TensorProduct.map (normalizeTail P a n b) LinearMap.id := by
    refine TensorProduct.ext' fun y f => ?_
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, normalizeTail_rawRightTail]
  have hkos : TensorProduct.map (normalizeTail P a n b) (LinearMap.id : (C.Hom b a).V →ₗ[k] _) ∘ₗ
      GComplex.koszul (C.Hom b a) (barT (P.left a) n b) =
      GComplex.koszul (C.Hom b a) (normalizedTail P a n b) ∘ₗ
        TensorProduct.map LinearMap.id (normalizeTail P a n b) :=
    (GComplex.koszul_natural (GComplex.Hom.id (C.Hom b a)) (normalizeTailHom P a n b)).symm
  calc
    normalizeTail P b n b ∘ₗ rawRotate P n a b
      = (normalizeTail P b n b ∘ₗ TensorProduct.lift (rawRightTail P b a n b)) ∘ₗ
          GComplex.koszul (C.Hom b a) (barT (P.left a) n b) :=
        (LinearMap.comp_assoc _ _ _).symm
    _ = TensorProduct.lift (rightTail P b a n b) ∘ₗ
          (TensorProduct.map (normalizeTail P a n b) LinearMap.id ∘ₗ
            GComplex.koszul (C.Hom b a) (barT (P.left a) n b)) := by
        rw [hlift, LinearMap.comp_assoc]
    _ = rotate P n a b ∘ₗ TensorProduct.map LinearMap.id (normalizeTail P a n b) := by
        rw [hkos, ← LinearMap.comp_assoc]; rfl

/-! ### Universal descent through `normalizeTail` and `normalizeLayer` -/

/-- Predicate that a linear map on `(barT (P.left a) n c).V` vanishes whenever at least
one bar slot carries a scalar identity. -/
def VanishesOnDegenTail (a : C.Obj) : (n : ℕ) → {c : C.Obj} →
    {W : Type} → [AddCommGroup W] → [Module k W] →
    ((barT (P.left a) n c).V →ₗ[k] W) → Prop
  | 0, _, _, _, _, _ => True
  | n + 1, c, _, _, _, g =>
      (∀ x, g (barGen C (barT (P.left a) n) c c (C.id c) x) = 0) ∧
      (∀ b (f : (C.Hom b c).V),
        VanishesOnDegenTail a n (g ∘ₗ barGen C (barT (P.left a) n) c b f))

theorem VanishesOnDegenTail.comp_left {a : C.Obj} : ∀ {n : ℕ} {c : C.Obj}
    {W W' : Type} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    {g : (barT (P.left a) n c).V →ₗ[k] W} (h : W →ₗ[k] W'),
    VanishesOnDegenTail P a n g → VanishesOnDegenTail P a n (h ∘ₗ g)
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, h, ⟨h₁, h₂⟩ =>
      ⟨fun x => (congrArg h (h₁ x)).trans (map_zero h),
       fun b f => VanishesOnDegenTail.comp_left h (h₂ b f)⟩

theorem VanishesOnDegenTail.add {a : C.Obj} : ∀ {n : ℕ} {c : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {g₁ g₂ : (barT (P.left a) n c).V →ₗ[k] W},
    VanishesOnDegenTail P a n g₁ → VanishesOnDegenTail P a n g₂ →
      VanishesOnDegenTail P a n (g₁ + g₂)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, ⟨h₁, h₂⟩, ⟨k₁, k₂⟩ =>
      ⟨fun x => (LinearMap.add_apply _ _ _).trans
         ((congrArg₂ (· + ·) (h₁ x) (k₁ x)).trans (add_zero 0)),
       fun b f => VanishesOnDegenTail.add (h₂ b f) (k₂ b f)⟩

theorem VanishesOnDegenTail.sub {a : C.Obj} : ∀ {n : ℕ} {c : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {g₁ g₂ : (barT (P.left a) n c).V →ₗ[k] W},
    VanishesOnDegenTail P a n g₁ → VanishesOnDegenTail P a n g₂ →
      VanishesOnDegenTail P a n (g₁ - g₂)
  | 0, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, ⟨h₁, h₂⟩, ⟨k₁, k₂⟩ =>
      ⟨fun x => (LinearMap.sub_apply _ _ _).trans
         ((congrArg₂ (· - ·) (h₁ x) (k₁ x)).trans (sub_self 0)),
       fun b f => VanishesOnDegenTail.sub (h₂ b f) (k₂ b f)⟩

theorem VanishesOnDegenTail.congr {a : C.Obj} {_n : ℕ} {c : C.Obj}
    {W : Type} [AddCommGroup W] [Module k W]
    {g₁ g₂ : (barT (P.left a) _n c).V →ₗ[k] W} (heq : g₁ = g₂)
    (hg : VanishesOnDegenTail P a _n g₁) : VanishesOnDegenTail P a _n g₂ :=
  heq ▸ hg

/-- Linear wrapper for `prepend` in the tail argument. -/
def prependLinear (a : C.Obj) (n : ℕ) (b c : C.Obj) (f : (C.Hom b c).V) :
    Tail P a n b →ₗ[k] Tail P a (n + 1) c where
  toFun := prepend P a n b c f
  map_add' u v := by
    classical
    simp only [prepend, tmul_add, map_add]
  map_smul' r u := by
    classical
    simp only [prepend, tmul_smul, map_smul, RingHom.id_apply]

/-- Open-tail normalization vanishes on all degenerate open tails. -/
theorem vanishesOnDegenTail_normalizeTail (a : C.Obj) : ∀ (n : ℕ) (c : C.Obj),
    VanishesOnDegenTail P a n (normalizeTail P a n c)
  | 0, _ => trivial
  | n + 1, c =>
    ⟨fun x => by rw [normalizeTail_gen, prepend_id],
     fun b f => by
       have heq : normalizeTail P a (n + 1) c ∘ₗ barGen C (barT (P.left a) n) c b f =
           prependLinear P a n b c f ∘ₗ normalizeTail P a n b :=
         LinearMap.ext fun y => normalizeTail_gen P a n b c f y
       exact VanishesOnDegenTail.congr P heq.symm
         (VanishesOnDegenTail.comp_left P (prependLinear P a n b c f)
           (vanishesOnDegenTail_normalizeTail a n b))⟩

open Classical in
/-- Descend any linear map vanishing on degenerate open tails to `Tail P a n c`. -/
def liftNormalizeTail (a : C.Obj) : (n : ℕ) → {c : C.Obj} →
    {W : Type} → [AddCommGroup W] → [Module k W] →
    (g : (barT (P.left a) n c).V →ₗ[k] W) →
    (hg : VanishesOnDegenTail P a n g) →
    { l : Tail P a n c →ₗ[k] W // l ∘ₗ normalizeTail P a n c = g }
  | 0, _, _, _, _, g, _ => ⟨g, rfl⟩
  | n + 1, c, W, _, _, g, ⟨h_id, h_step⟩ =>
    let step : ∀ b, { L : (C.Hom b c).V →ₗ[k] (Tail P a n b →ₗ[k] W) //
        ∀ (f : (C.Hom b c).V) (y : (barT (P.left a) n b).V),
          L f (normalizeTail P a n b y) = g (barGen C (barT (P.left a) n) c b f y) } :=
      fun b =>
        let fn : (C.Hom b c).V → (Tail P a n b →ₗ[k] W) :=
          fun f =>
            (liftNormalizeTail a n (g ∘ₗ barGen C (barT (P.left a) n) c b f) (h_step b f)).val
        have hfn : ∀ (f : (C.Hom b c).V) (y : (barT (P.left a) n b).V),
            fn f (normalizeTail P a n b y) = g (barGen C (barT (P.left a) n) c b f y) :=
          fun f y => LinearMap.congr_fun
            (liftNormalizeTail a n
              (g ∘ₗ barGen C (barT (P.left a) n) c b f) (h_step b f)).property y
        ⟨{ toFun := fn
           map_add' := fun f₁ f₂ => LinearMap.ext ((normalizeTail_surjective P a n b).forall.2
             fun y => by
               rw [LinearMap.add_apply, hfn, hfn, hfn, map_add, LinearMap.add_apply, map_add])
           map_smul' := fun r f => LinearMap.ext ((normalizeTail_surjective P a n b).forall.2
             fun y => by
               rw [LinearMap.smul_apply, hfn, hfn, map_smul, LinearMap.smul_apply, map_smul]
               rfl) }, hfn⟩
    have hker : ∀ b, identities C b c ≤ LinearMap.ker (step b).val := fun b =>
      Submodule.span_le.2 fun _ ⟨hbc, hf⟩ => by
        subst hbc; subst hf
        exact LinearMap.ext ((normalizeTail_surjective P a n b).forall.2 fun y =>
          ((step b).property (C.id b) y).trans (h_id y))
    let summand (b : C.Obj) : Reduced C b c ⊗[k] Tail P a n b →ₗ[k] W :=
      TensorProduct.lift ((identities C b c).liftQ (step b).val (hker b))
    ⟨DirectSum.toModule k C.Obj W summand,
      barStep_ext fun b f y => by
        have h₁ : DirectSum.toModule k C.Obj W summand
            (prepend P a n b c f (normalizeTail P a n b y)) =
            summand b (reduce C b c f ⊗ₜ normalizeTail P a n b y) :=
          DirectSum.toModule_lof k (M := fun b => Reduced C b c ⊗[k] Tail P a n b) b
            (reduce C b c f ⊗ₜ normalizeTail P a n b y)
        exact (congrArg (DirectSum.toModule k C.Obj W summand)
          (normalizeTail_gen P a n b c f y)).trans (h₁.trans ((step b).property f y))⟩

/-- After prepending any arrow `f`, the normalized noncyclic face kills all degenerate tails. -/
theorem vanishesOnDegenTail_face (a : C.Obj) : ∀ (n : ℕ) (c d : C.Obj) (f : (C.Hom c d).V),
    VanishesOnDegenTail P a n
      (normalizeTail P a n d ∘ₗ barFace (P.left a) n d ∘ₗ barGen C (barT (P.left a) n) d c f)
  | 0, _, _, _ => trivial
  | m + 1, c, d, f => by
    refine ⟨?_, ?_⟩
    · intro x
      change normalizeTail P a (m + 1) d
        (barFace (P.left a) (m + 1) d
          (barGen C (barT (P.left a) (m + 1)) d c f
            (barGen C (barT (P.left a) m) c c (C.id c) x))) = 0
      have hbf : barFace (P.left a) (m + 1) d
          (barGen C (barT (P.left a) (m + 1)) d c f
            (barGen C (barT (P.left a) m) c c (C.id c) x)) =
          barGen C (barT (P.left a) m) d c ((C.Hom c d).sgn f) x -
            barGen C (barT (P.left a) m) d c ((C.Hom c d).sgn f)
              (barFace (P.left a) m c (barGen C (barT (P.left a) m) c c (C.id c) x)) := by
        refine (barFaceStep_gen (barT (P.left a) m) (barFace (P.left a) m) d c f
          (barGen C (barT (P.left a) m) c c (C.id c) x)).trans ?_
        refine congrArg (· - _) ?_
        exact (barMulL_gen (barT (P.left a) m) d c c f (C.id c) x).trans
          (congrArg (fun u => barGen C (barT (P.left a) m) d c u x)
            (C.compL_id c d ((C.Hom c d).sgn f)))
      rw [hbf, map_sub, normalizeTail_gen, normalizeTail_gen, normalizeTail_face_id, sub_self]
    · intro b g
      have heq : (normalizeTail P a (m + 1) d ∘ₗ barFace (P.left a) (m + 1) d ∘ₗ
          barGen C (barT (P.left a) (m + 1)) d c f) ∘ₗ barGen C (barT (P.left a) m) c b g =
          prependLinear P a m b d (C.compL b c d ((C.Hom c d).sgn f) g) ∘ₗ
            normalizeTail P a m b -
          prependLinear P a m c d ((C.Hom c d).sgn f) ∘ₗ
            (normalizeTail P a m c ∘ₗ barFace (P.left a) m c ∘ₗ
              barGen C (barT (P.left a) m) c b g) := by
        refine LinearMap.ext fun y => ?_
        change normalizeTail P a (m + 1) d
          (barFace (P.left a) (m + 1) d
            (barGen C (barT (P.left a) (m + 1)) d c f
              (barGen C (barT (P.left a) m) c b g y))) = _
        have hbf : barFace (P.left a) (m + 1) d
            (barGen C (barT (P.left a) (m + 1)) d c f
              (barGen C (barT (P.left a) m) c b g y)) =
            barGen C (barT (P.left a) m) d b (C.compL b c d ((C.Hom c d).sgn f) g) y -
              barGen C (barT (P.left a) m) d c ((C.Hom c d).sgn f)
                (barFace (P.left a) m c (barGen C (barT (P.left a) m) c b g y)) :=
          (barFaceStep_gen (barT (P.left a) m) (barFace (P.left a) m) d c f
            (barGen C (barT (P.left a) m) c b g y)).trans
            (congrArg (· - _) (barMulL_gen (barT (P.left a) m) d c b f g y))
        rw [hbf, map_sub, normalizeTail_gen, normalizeTail_gen]
        rfl
      exact VanishesOnDegenTail.congr P heq.symm
        (VanishesOnDegenTail.sub P
          (VanishesOnDegenTail.comp_left P _ (vanishesOnDegenTail_normalizeTail P a m b))
          (VanishesOnDegenTail.comp_left P _ (vanishesOnDegenTail_face a m b c g)))

open Classical in
/-- Each cyclic-base component of `normalizeLayer ∘ rawBoundaryLayer` kills degenerate tails. -/
theorem vanishesOnDegenTail_rawBoundary (n : ℕ) (a : C.Obj) :
    VanishesOnDegenTail P a (n + 1)
      (normalizeLayer P n ∘ₗ rawBoundaryLayer P n ∘ₗ
        GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a) := by
  refine ⟨fun x => normalizeLayer_boundary_leading_id P n a x, fun b f => ?_⟩
  let lofLayer (e : C.Obj) : Tail P e n e →ₗ[k] Layer P n :=
    DirectSum.lof k C.Obj (fun d => Tail P d n d) e
  have heq : (normalizeLayer P n ∘ₗ rawBoundaryLayer P n ∘ₗ
      GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a) ∘ₗ
        barGen C (barT (P.left a) n) a b f =
      lofLayer a ∘ₗ (normalizeTail P a n a ∘ₗ barFace (P.left a) n a ∘ₗ
        barGen C (barT (P.left a) n) a b f) +
      ((-lofLayer b ∘ₗ rotate P n a b ∘ₗ
        TensorProduct.mk k (C.Hom b a).V (Tail P a n b) f) ∘ₗ normalizeTail P a n b) := by
    refine LinearMap.ext fun y => ?_
    change normalizeLayer P n (rawNoncyclic P n (rawGen P n a b f y) +
      rawCyclic P n (rawGen P n a b f y)) = _
    rw [map_add, rawNoncyclic_gen, rawCyclic_gen, map_neg, normalizeLayer_incl, normalizeLayer_incl]
    refine congrArg₂ (· + ·) rfl (congrArg Neg.neg (congrArg (lofLayer b) ?_))
    exact LinearMap.congr_fun (normalizeTail_rawRotate P n a b) (f ⊗ₜ y)
  exact VanishesOnDegenTail.congr P heq.symm
    (VanishesOnDegenTail.add P
      (VanishesOnDegenTail.comp_left P _ (vanishesOnDegenTail_face P a n b a f))
      (VanishesOnDegenTail.comp_left P _ (vanishesOnDegenTail_normalizeTail P a n b)))

open Classical in
/-- The descended cyclic Hochschild boundary on normalized layers. -/
def boundaryLayer (n : ℕ) : Layer P (n + 1) →ₗ[k] Layer P n :=
  DirectSum.toModule k C.Obj (Layer P n) fun a =>
    (liftNormalizeTail P a (n + 1)
      (normalizeLayer P n ∘ₗ rawBoundaryLayer P n ∘ₗ
        GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
      (vanishesOnDegenTail_rawBoundary P n a)).val

/-- `boundaryLayer` intertwines `rawBoundaryLayer` along the surjective normalization map. -/
theorem boundaryLayer_normalize (n : ℕ) :
    boundaryLayer P n ∘ₗ normalizeLayer P (n + 1) =
      normalizeLayer P n ∘ₗ rawBoundaryLayer P n := by
  classical
  refine GComplex.sum_ext fun a x => ?_
  have hlof : boundaryLayer P n
      (DirectSum.lof k C.Obj (fun a => Tail P a (n + 1) a) a (normalizeTail P a (n + 1) a x)) =
      (liftNormalizeTail P a (n + 1)
        (normalizeLayer P n ∘ₗ rawBoundaryLayer P n ∘ₗ
          GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
        (vanishesOnDegenTail_rawBoundary P n a)).val (normalizeTail P a (n + 1) a x) :=
    DirectSum.toModule_lof k (M := fun a => Tail P a (n + 1) a) a (normalizeTail P a (n + 1) a x)
  exact (congrArg (boundaryLayer P n) (normalizeLayer_incl P (n + 1) a x)).trans
    (hlof.trans (LinearMap.congr_fun
      (liftNormalizeTail P a (n + 1)
        (normalizeLayer P n ∘ₗ rawBoundaryLayer P n ∘ₗ
          GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
        (vanishesOnDegenTail_rawBoundary P n a)).property x))

open Classical in
/-- The cyclic Hochschild boundary on the normalized direct-sum realization `Chains P`. -/
def boundary : Chains P →ₗ[k] Chains P :=
  DirectSum.toModule k ℕ (Chains P) fun n => match n with
    | 0 => 0
    | n + 1 => GComplex.sumIncl (layerComplex P) n ∘ₗ boundaryLayer P n

theorem boundary_incl_zero (x : Layer P 0) :
    boundary P (GComplex.sumIncl (layerComplex P) 0 x) = 0 :=
  (congrArg (boundary P)
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem boundary_incl_succ (n : ℕ) (x : Layer P (n + 1)) :
    boundary P (GComplex.sumIncl (layerComplex P) (n + 1) x) =
      GComplex.sumIncl (layerComplex P) n (boundaryLayer P n x) :=
  (congrArg (boundary P)
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

/-- `boundary` intertwines `rawBoundary` along `normalize`. -/
theorem boundary_normalize :
    boundary P ∘ₗ normalize P = normalize P ∘ₗ rawBoundary P := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | n
  · simp only [LinearMap.comp_apply, normalize_incl, boundary_incl_zero, rawBoundary_incl_zero,
      map_zero]
  · simp only [LinearMap.comp_apply, normalize_incl, boundary_incl_succ, rawBoundary_incl_succ]
    exact congrArg (GComplex.sumIncl (layerComplex P) n)
      (LinearMap.congr_fun (boundaryLayer_normalize P n) x)

theorem boundary_normalize_apply (x : RawChains P) :
    boundary P (normalize P x) = normalize P (rawBoundary P x) :=
  LinearMap.congr_fun (boundary_normalize P) x

/-! ### Square-zero, anticommutativity, bigrading, and total `GComplex` -/

/-- Consecutive normalized cyclic boundaries compose to zero. -/
theorem boundaryLayer_sq (n : ℕ) (x : Layer P (n + 2)) :
    boundaryLayer P n (boundaryLayer P (n + 1) x) = 0 := by
  rcases normalizeLayer_surjective P (n + 2) x with ⟨z, rfl⟩
  have h₁ := LinearMap.congr_fun (boundaryLayer_normalize P (n + 1)) z
  have h₂ := LinearMap.congr_fun (boundaryLayer_normalize P n) (rawBoundaryLayer P (n + 1) z)
  simp only [LinearMap.comp_apply] at h₁ h₂
  rw [h₁, h₂, rawBoundaryLayer_sq, map_zero]

/-- The cyclic Hochschild boundary squares to zero on `Chains P`. -/
theorem boundary_sq : boundary P ∘ₗ boundary P = 0 := by
  refine LinearMap.ext ((normalize_surjective P).forall.2 fun z => ?_)
  simp only [LinearMap.comp_apply, boundary_normalize_apply, LinearMap.zero_apply]
  rw [← LinearMap.comp_apply (rawBoundary P) (rawBoundary P) z, rawBoundary_sq,
    LinearMap.zero_apply, map_zero]

/-- The internal differential and cyclic boundary anticommute on `Chains P`. -/
theorem internalD_boundary_anti :
    internalD P ∘ₗ boundary P = -(boundary P ∘ₗ internalD P) := by
  refine LinearMap.ext ((normalize_surjective P).forall.2 fun z => ?_)
  have hanti : (rawInternalComplex P).d (rawBoundary P z) =
      -rawBoundary P ((rawInternalComplex P).d z) :=
    LinearMap.congr_fun (rawBoundary_anti P) z
  calc
    internalD P (boundary P (normalize P z))
      = internalD P (normalize P (rawBoundary P z)) :=
        congrArg (internalD P) (boundary_normalize_apply P z)
    _ = normalize P ((rawInternalComplex P).d (rawBoundary P z)) :=
        (normalize_rawInternalD P (rawBoundary P z)).symm
    _ = -normalize P (rawBoundary P ((rawInternalComplex P).d z)) :=
        (congrArg (normalize P) hanti).trans (map_neg (normalize P) _)
    _ = -boundary P (normalize P ((rawInternalComplex P).d z)) :=
        congrArg Neg.neg (boundary_normalize_apply P ((rawInternalComplex P).d z)).symm
    _ = -boundary P (internalD P (normalize P z)) :=
        congrArg (fun w => -boundary P w) (normalize_rawInternalD P z)

/-- The total differential on normalized Hochschild chains `Chains P`. -/
def totalD : Chains P →ₗ[k] Chains P := internalD P + boundary P

/-- The total differential on normalized Hochschild chains squares to zero. -/
theorem totalD_sq : totalD P ∘ₗ totalD P = 0 := by
  refine LinearMap.ext ((normalize_surjective P).forall.2 fun z => ?_)
  have hcomm : ∀ y : RawChains P, totalD P (normalize P y) = normalize P ((rawComplex P).d y) := by
    intro y
    change internalD P (normalize P y) + boundary P (normalize P y) =
      normalize P ((rawInternalComplex P).d y + rawBoundary P y)
    rw [map_add, normalize_rawInternalD, boundary_normalize_apply]
  change totalD P (totalD P (normalize P z)) = 0
  rw [hcomm z, hcomm ((rawComplex P).d z), (rawComplex P).d_d z, map_zero]

/-- Surjectivity of `normalizeInternalHom.f` in its exact carrier type. -/
theorem normalizeInternalHom_surjective :
    Function.Surjective (normalizeInternalHom P).f :=
  normalize_surjective P

/-- The normalized cyclic boundary has bidegree `(1, 0)`. -/
theorem boundary_mem {h q : ℤ} {x : Chains P} (hx : x ∈ degree P h q) :
    boundary P x ∈ degree P (h + 1) q := by
  rcases (normalizeInternalHom P).surjective_deg (normalizeInternalHom_surjective P) hx with
    ⟨z, hz, rfl⟩
  have hb : boundary P ((normalizeInternalHom P).f z) =
      (normalizeInternalHom P).f (rawBoundary P z) := boundary_normalize_apply P z
  rw [hb]
  exact (normalizeInternalHom P).deg_le (h + 1) q (rawBoundary_mem P hz)

/-- The total normalized Hochschild differential has bidegree `(1, 0)`. -/
theorem totalD_mem {h q : ℤ} {x : Chains P} (hx : x ∈ degree P h q) :
    totalD P x ∈ degree P (h + 1) q :=
  add_mem (internalD_mem P hx) (boundary_mem P hx)

/-- The normalized cyclic Hochschild chain complex of `C` with coefficients in `P`
(F l.214-217, 254-266; X l.253-256, 1752-1756, 5860-5864). -/
def complex : GComplex k where
  V := Chains P
  deg := degree P
  d := totalD P
  sgn := (internalComplex P).sgn
  isInternal := degree_isInternal P
  d_sq := totalD_sq P
  d_deg _ _ _ hx := totalD_mem P hx
  sgn_deg := (internalComplex P).sgn_deg

/-- The normalized twisted trace complex, with coefficient `P(a, T b)` (X l.5857-5861). -/
abbrev twistedComplex (T : DGFunctor C C) : GComplex k := complex (P.twist T)

/-- Normalization is a surjective degree-preserving chain map from `rawComplex P` to `complex P`. -/
def normalizeChainHom : GComplex.Hom (rawComplex P) (complex P) where
  f := normalize P
  comm := LinearMap.ext fun z =>
    (map_add (normalize P) ((rawInternalComplex P).d z) (rawBoundary P z)).trans
      (congrArg₂ (· + ·) (normalize_rawInternalD P z) (boundary_normalize_apply P z).symm)
  deg_le h q _ hz := (normalizeInternalHom P).deg_le h q hz

end ExoticS4.Strict.Trace
