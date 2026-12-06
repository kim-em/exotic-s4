/-
Normalized matching-Hom transfer on the shifted left bar (F l.1334–1354).
-/
module

public import ExoticS4.Lib.Strict.QTransfer
public import ExoticS4.Lib.Homological.DGCat.BarHigherChain
public import ExoticS4.Lib.Strict.SlideOperations

/-! # Evaluating cochains on shifted bar tensors

Curried cochains read the outermost arrow first. Their grading records the
quantum sum of the letters, so no absolute reference quantum label enters the
transfer or its differential. The endpoint equations extend across all
retained arrows.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Strict

open DGCat TensorProduct DirectSum

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The same linear category with all arrows reversed (F l.1334–1337). -/
@[reducible] def LinCat.reverse (A : LinCat k) : LinCat k where
  Obj := A.Obj
  Hom a b := A.Hom b a
  comp a b c := (A.comp c b a).flip
  assoc f g h := (A.assoc h g f).symm

/-- Read a coefficient bimodule from the other end of the word (F l.1334–1337). -/
@[reducible] def Coeff.reverse {A : LinCat k} (M : Coeff A) : Coeff A.reverse where
  B b := { X := fun a => (M.B a).X b }
  l b {a a'} := M.r (a := a') (a' := a) b
  r {b b'} a := M.l a (b := b') (b' := b)
  d b a := M.d a b
  deg b a := M.deg a b
  l_l b {_a _a' _a''} g g' x := M.r_r b g' g x
  r_r a f f' x := M.l_l a f' f x
  l_r f g x := (M.l_r g f x).symm
  d_d b a := M.d_d a b
  d_l b {_a _a'} g := M.d_r b g
  d_r a f := M.d_l a f
  d_deg b a := M.d_deg a b
  l_deg b {_a _a'} g := M.r_deg b g
  r_deg a f := M.l_deg a f

namespace EndpointBar

variable (U V : DGFunctor C D) (hC : C.IsLinear) (z : D.Obj)

/-- The end coefficients curried from the terminal arrow (F l.1334–1337). -/
abbrev coeff := (natCoeff hC U V).reverse

section Step

variable {W : C.Obj → GComplex k} (c : C.Obj)
variable {Y : Type} [AddCommGroup Y] [Module k Y]

open Classical in
/-- Assemble a family of bilinear evaluations into the linear map of the next
bar tensor (F l.1334–1337). -/
def stepEval :
    (∀ a, (C.Hom a c).V →ₗ[k] (W a).V →ₗ[k] Y) →ₗ[k] (barStep C W c).V →ₗ[k] Y where
  toFun f := DirectSum.toModule k C.Obj Y fun a => TensorProduct.lift (f a)
  map_add' f g := by
    apply barStep_ext
    intro a u t
    simp only [barGen_apply, Pi.add_apply, LinearMap.add_apply]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
    rfl
  map_smul' r f := by
    apply barStep_ext
    intro a u t
    simp only [barGen_apply, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    rfl

open Classical in
theorem stepEval_gen (f : ∀ a, (C.Hom a c).V →ₗ[k] (W a).V →ₗ[k] Y)
    (a : C.Obj) (u : (C.Hom a c).V) (t : (W a).V) :
    stepEval c f (barGen C W c a u t) = f a u t := by
  simp only [stepEval, LinearMap.coe_mk, AddHom.coe_mk, barGen_apply]
  erw [DirectSum.toModule_lof]
  rfl

end Step

/-- A curried coefficient cochain gives a linear evaluation on an actual shifted
bar tensor of any length (F l.1334–1337). -/
def eval (y : C.Obj) : ∀ n (a : C.Obj),
    (((coeff U V hC).B y).iter n).X a →ₗ[k]
      (barT (exteriorHom U z) n a).V →ₗ[k] (D.Hom z (V.obj y)).V
  | 0, a => D.compL z (U.obj a) (V.obj y)
  | n + 1, a =>
    (stepEval a).comp <| LinearMap.pi fun b =>
      (LinearMap.llcomp k _ _ _ (eval y n b)).comp (LinearMap.proj b)

theorem eval_succ_gen (y : C.Obj) (n : ℕ) (a b : C.Obj)
    (φ : (((coeff U V hC).B y).iter (n + 1)).X a)
    (u : (C.Hom b a).V) (t : (barT (exteriorHom U z) n b).V) :
    eval U V hC z y (n + 1) a φ (barGen C (barT (exteriorHom U z) n) a b u t) =
      eval U V hC z y n b (φ b u) t := by
  rw [eval]
  change stepEval a _ (barGen C (barT (exteriorHom U z) n) a b u t) = _
  erw [stepEval_gen]
  rfl

/-- Successive sign changes for reverse-order cochains (F l.1334–1340). -/
def liftSign : ℕ → k
  | 0 => 1
  | n + 1 => Tower.sign (n + 1) * liftSign n

/-- All bar arities of the evaluated transformation. The reverse-order
cochain uses the sign change with successive ratios `(-1)^n` (F l.1334–1340). -/
def operations (φ : (coeff U V hC).tower.Tot) :
    BarHigher.Operations (exteriorHom U z) (exteriorHom V z) :=
  fun n a => (liftSign n : k) • eval U V hC z a n a (φ n a)

/-- The permitted bidegree of each value depends on the sum of quantum degrees
already read. All arrows have homological degree zero (F l.1337). -/
def wordDeg (y : C.Obj) : ∀ n (a : C.Obj), ℤ → ℤ →
    Submodule k ((((coeff U V hC).B y).iter n).X a)
  | 0, a, h, q => (D.Hom (U.obj a) (V.obj y)).deg h q
  | n + 1, a, h, q =>
    { carrier := {φ | ∀ b (g : (C.Hom b a).V) (r : ℤ), g ∈ (C.Hom b a).deg 0 r →
        φ b g ∈ wordDeg y n b h (q + r)}
      zero_mem' := fun _ _ _ _ => zero_mem _
      add_mem' := fun hp hq b g r hg => add_mem (hp b g r hg) (hq b g r hg)
      smul_mem' := fun s _ hp b g r hg => Submodule.smul_mem _ s (hp b g r hg) }

/-- The weighted cochains at each arity of the end (F l.1334–1340). -/
def colDeg (n : ℕ) (h : ℤ) : Submodule k ((coeff U V hC).Col n) :=
  Submodule.pi Set.univ fun a => wordDeg U V hC a n a h 0

/-- The cochain grading keeps the quantum shifts along each word (F l.1337). -/
theorem wordDeg_map {y y' : C.Obj}
    (f : Fam.Hom ((coeff U V hC).B y) ((coeff U V hC).B y'))
    (r s : ℤ)
    (hf : ∀ a h q x, x ∈ wordDeg U V hC y 0 a h q →
      f a x ∈ wordDeg U V hC y' 0 a (h + r) (q + s)) :
    ∀ n a h q x, x ∈ wordDeg U V hC y n a h q →
      Fam.iterMap f n a x ∈ wordDeg U V hC y' n a (h + r) (q + s)
  | 0, a, h, q, x, hx => hf a h q x hx
  | n + 1, a, h, q, x, hx => by
    intro b g t hg
    have he := wordDeg_map f r s hf n b h (q + t) (x b g) (hx b g t hg)
    rwa [add_right_comm q t s] at he

private theorem wordDeg_pre {y a b : C.Obj} {n : ℕ} {h q p : ℤ}
    {φ : (((coeff U V hC).B y).iter (n + 1)).X a}
    (hφ : φ ∈ wordDeg U V hC y (n + 1) a h q)
    {f : (C.Hom b a).V} (hf : f ∈ (C.Hom b a).deg 0 p) :
    (((coeff U V hC).B y).iter n).pre f φ ∈ wordDeg U V hC y (n + 1) b h (q + p) := by
  intro c g r hg
  change φ c (C.compL c b a f g) ∈ wordDeg U V hC y n c h (q + p + r)
  have hm := C.compL_mem c b a hf hg (add_zero 0) rfl
  simpa only [add_assoc] using hφ c (C.compL c b a f g) (p + r) hm

private theorem wordDeg_Ds {y : C.Obj} : ∀ n a h q φ,
    φ ∈ wordDeg U V hC y n a h q →
    (coeff U V hC).Ds y n a φ ∈ wordDeg U V hC y (n + 1) a h q
  | 0, a, h, q, φ, hφ => by
    intro b f r hf
    change -D.compL (U.obj b) (U.obj a) (V.obj y) φ ((U.map b a).f f) ∈
      (D.Hom (U.obj b) (V.obj y)).deg h (q + r)
    exact neg_mem (D.compL_mem _ _ _ hφ ((U.map b a).deg_le 0 r hf) (add_zero _) rfl)
  | n + 1, a, h, q, φ, hφ => by
    intro b f r hf
    have hm := neg_mem (add_mem (wordDeg_pre U V hC hφ hf)
      (wordDeg_Ds n b h (q + r) (φ b f) (hφ b f r hf)))
    exact hm

private theorem wordDeg_delta0 {n : ℕ} {h : ℤ} {φ : (coeff U V hC).Col n}
    (hφ : φ ∈ colDeg U V hC n h) :
    (coeff U V hC).δ0 n φ ∈ colDeg U V hC (n + 1) h := by
  intro a _ b f r hf
  change Fam.iterMap ((coeff U V hC).rho f) n b (φ b) ∈ wordDeg U V hC a n b h (0 + r)
  have hm := wordDeg_map U V hC ((coeff U V hC).rho f) 0 r
    (fun c h q z hz => D.compL_mem _ _ _ ((V.map b a).deg_le 0 r hf) hz
      (add_comm 0 h) (add_comm r q)) n b h 0 (φ b) (hφ b (Set.mem_univ b))
  simpa only [add_zero] using hm

/-- The weighted transformation tower for the actual bar tensors. Its grading
remembers the sum of quantum degrees in every composable word (F l.1334–1340). -/
def tower : Tower k :=
  let M := coeff U V hC
  { M.tower with
    deg := colDeg U V hC
    d_deg := by
      intro n h φ hφ a _
      have hm := wordDeg_map U V hC (M.d a) 1 0
        (fun b t q z hz => by
          change (D.Hom (U.obj b) (V.obj a)).d z ∈ (D.Hom (U.obj b) (V.obj a)).deg (t + 1) (q + 0)
          rw [add_zero]
          exact (D.Hom (U.obj b) (V.obj a)).d_deg t q z hz)
        n a h 0 (φ a) (hφ a (Set.mem_univ a))
      exact hm
    δ_deg := by
      intro n h φ hφ
      refine add_mem (wordDeg_delta0 U V hC hφ) ?_
      exact fun a _ => wordDeg_Ds U V hC n a h 0 (φ a) (hφ a (Set.mem_univ a)) }

include hC in
private theorem arrow_eq_zero {a b : C.Obj} {r q : ℤ} (hr : r ≠ 0)
    {f : (C.Hom a b).V} (hf : f ∈ (C.Hom a b).deg r q) : f = 0 := by
  let A := C.Hom a b
  have hz : A.proj (r, q) f = 0 := by
    refine Submodule.iSup_induction _ (motive := fun f => A.proj (r, q) f = 0)
      (hC.mem_hPart a b f) (fun p g hg => ?_) (map_zero _) (fun g g' h h' => by
        rw [map_add, h, h', add_zero])
    exact A.proj_of_mem_ne (p := (r, q)) (r := (0, p))
      (fun e => hr (congrArg Prod.fst e).symm) hg
  exact (A.proj_of_mem (r, q) hf).symm.trans hz

/-- Reading a graded word on the bar preserves its quantum degree and includes
the homological shift of every arrow (F l.1334–1340). -/
theorem eval_mem (y : C.Obj) : ∀ n a r s h q φ x,
    φ ∈ wordDeg U V hC y n a r s → x ∈ (barT (exteriorHom U z) n a).deg h q →
    eval U V hC z y n a φ x ∈ (D.Hom z (V.obj y)).deg (r + n + h) (s + q)
  | 0, a, r, s, h, q, φ, x, hφ, hx => D.compL_mem _ _ _ hφ hx (by omega) rfl
  | n + 1, a, r, s, h, q, φ, x, hφ, hx => by
    refine (barStep_deg_le
      (S := ((D.Hom z (V.obj y)).deg (r + (n + 1 : ℕ) + h) (s + q)).comap
        (eval U V hC z y (n + 1) a φ)) ?_) hx
    intro b h₁ q₁ u t hu ht
    change eval U V hC z y (n + 1) a φ (barGen C (barT (exteriorHom U z) n) a b u t) ∈
      (D.Hom z (V.obj y)).deg (r + (n + 1 : ℕ) + h) (s + q)
    rw [eval_succ_gen]
    by_cases hh : h₁ + 1 = 0
    · have hφu := hφ b u q₁ (hh ▸ hu)
      have := eval_mem y n b r (s + q₁) (h - h₁) (q - q₁) (φ b u) t hφu ht
      rwa [show r + n + (h - h₁) = r + (n + 1 : ℕ) + h by omega,
        show s + q₁ + (q - q₁) = s + q by omega] at this
    · rw [arrow_eq_zero hC hh hu, map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _

/-- Weight-zero cochains at total homological degree zero evaluate to bigraded
endpoint operations (F l.1334–1340). -/
theorem operations_degree {φ : (tower U V hC).Tot} (hφ : φ ∈ (tower U V hC).totDeg 0) :
    BarHigher.DegreeZero (operations U V hC z φ) := by
  intro n a h q x hx
  have ha := hφ n a (Set.mem_univ a)
  have hm := eval_mem U V hC z a n a (0 - n) 0 h q (φ n a) x ha hx
  rw [show (0 : ℤ) - n + n + h = h by omega, zero_add] at hm
  exact Submodule.smul_mem _ _ hm

private theorem wordDeg_mem_hPart (y : C.Obj) :
    ∀ n a r q (φ : (((coeff U V hC).B y).iter n).X a),
      φ ∈ wordDeg U V hC y n a r q →
      φ ∈ Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart r) n a
  | 0, _, _, q, _, hφ => Submodule.mem_iSup_of_mem q hφ
  | n + 1, a, r, q, φ, hφ => by
    intro b f
    refine Submodule.iSup_induction _
      (motive := fun f => φ b f ∈
        Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart r) n b)
      (hC.mem_hPart b a f)
      (fun p g hg => wordDeg_mem_hPart y n b r (q + p) _ (hφ b g p hg))
      (by rw [map_zero]; exact zero_mem _)
      (fun g g' hg hg' => by rw [map_add]; exact add_mem hg hg')

section Transfer

variable (R : QTransferData U V)

/-- The Hom contraction acts on the output of every curried word (F l.1334–1354). -/
def familyHomotopy (y : C.Obj) : Fam.Hom ((coeff U V hC).B y) ((coeff U V hC).B y) :=
  fun a => (R.retract a y).homotopy

/-- Apply the Hom contraction to each coefficient in a weighted column (F l.1334–1354). -/
def columnHomotopy (n : ℕ) : (coeff U V hC).Col n →ₗ[k] (coeff U V hC).Col n :=
  LinearMap.pi fun a => (Fam.iterMap (familyHomotopy U V hC R a) n a).comp (LinearMap.proj a)

private theorem columnHomotopy_deg (n : ℕ) {t : ℤ} {φ : (coeff U V hC).Col n}
    (hφ : φ ∈ colDeg U V hC n t) :
    columnHomotopy U V hC R n φ ∈ colDeg U V hC n (t - 1) := by
  intro a _
  have hg := wordDeg_map U V hC (familyHomotopy U V hC R a) (-1) 0
    (fun b j q x hx => by
      change (R.retract b a).homotopy x ∈ (D.Hom (U.obj b) (V.obj a)).deg (j + -1) (q + 0)
      rw [add_zero, ← sub_eq_add_neg]
      exact (R.retract b a).homotopy_deg hx)
    n a t 0 (φ a) (hφ a (Set.mem_univ a))
  change Fam.iterMap (familyHomotopy U V hC R a) n a (φ a) ∈ wordDeg U V hC a n a (t - 1) 0
  simpa only [sub_eq_add_neg, add_zero] using hg

private theorem word_primitive (y : C.Obj) {t : ℤ} (ht : t ≠ 0) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a),
      φ ∈ Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart t) n a →
      Fam.iterMap ((coeff U V hC).d y) n a φ = 0 →
      Fam.iterMap ((coeff U V hC).d y) n a
        (Fam.iterMap (familyHomotopy U V hC R y) n a φ) = φ
  | 0, a, φ, hφ, hd => by
    let e := R.retract a y
    apply e.primitive hd
    refine Submodule.iSup_induction _ (motive := fun x => e.project.f x = 0) hφ
      (fun q x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    have hm := e.project.map_mem_deg hx
    rwa [R.concentrated a y t q ht, Submodule.mem_bot] at hm
  | n + 1, a, φ, hφ, hd => by
    funext b
    exact LinearMap.ext fun f =>
      word_primitive y ht n b (φ b f) (hφ b f)
        (LinearMap.congr_fun (congrFun hd b) f)

end Transfer


private theorem barT_ext {L : C.LeftModule} {n : ℕ} {a : C.Obj} {Y : Type}
    [AddCommGroup Y] [Module k Y]
    {f g : (barT L (n + 1) a).V →ₗ[k] Y}
    (h : ∀ b u t, f (barGen C (barT L n) a b u t) = g (barGen C (barT L n) a b u t)) :
    f = g := barStep_ext (W := barT L n) h

private theorem barT_ext₂ {L : C.LeftModule} {n : ℕ} {a : C.Obj} {Y : Type}
    [AddCommGroup Y] [Module k Y]
    {f g : (barT L (n + 2) a).V →ₗ[k] Y}
    (h : ∀ b c u v t,
      f (barGen C (barT L (n + 1)) a b u (barGen C (barT L n) b c v t)) =
        g (barGen C (barT L (n + 1)) a b u (barGen C (barT L n) b c v t))) :
    f = g := barStep_ext₂ (W := barT L n) h

private theorem sgn_of_mem_hPart (A : GComplex k) {r : ℤ} {x : A.V} (hx : x ∈ A.hPart r) :
    A.sgn x = (Int.negOnePow r : ℤ) • x := by
  refine Submodule.iSup_induction _ (motive := fun x => A.sgn x = (Int.negOnePow r : ℤ) • x) hx
    (fun q x hx => A.sgn_deg r q x hx) (by simp)
    (fun x y hx hy => by rw [map_add, hx, hy, smul_add])

/-- The internal differential commutes with word evaluation with the shifted
homological sign (F l.1283, 1334–1340). -/
theorem eval_d (y : C.Obj) (r : ℤ) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a)
      (x : (barT (exteriorHom U z) n a).V),
      φ ∈ Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart r) n a →
      (D.Hom z (V.obj y)).d (eval U V hC z y n a φ x) =
        eval U V hC z y n a (Fam.iterMap ((coeff U V hC).d y) n a φ) x +
        (Int.negOnePow (r + n) : ℤ) • eval U V hC z y n a φ ((barT (exteriorHom U z) n a).d x)
  | 0, a, φ, x, hφ => by
    have hd := D.d_compL z (U.obj a) (V.obj y) φ x
    rw [sgn_of_mem_hPart _ hφ, map_zsmul, LinearMap.smul_apply] at hd
    rw [Nat.cast_zero, add_zero]
    exact hd
  | n + 1, a, φ, x, hφ => by
    let d := (D.Hom z (V.obj y)).d
    let s := (Int.negOnePow (r + (n + 1 : ℕ)) : ℤ)
    suffices he : d ∘ₗ eval U V hC z y (n + 1) a φ =
        eval U V hC z y (n + 1) a (Fam.iterMap ((coeff U V hC).d y) (n + 1) a φ) +
        s • (eval U V hC z y (n + 1) a φ ∘ₗ (barT (exteriorHom U z) (n + 1) a).d) from
      LinearMap.congr_fun he x
    refine barT_ext (L := exteriorHom U z) fun b f t => ?_
    have hstep : (barT (exteriorHom U z) (n + 1) a).d
        (barGen C (barT (exteriorHom U z) n) a b f t) =
        -barGen C (barT (exteriorHom U z) n) a b f ((barT (exteriorHom U z) n b).d t) := by
      change (barStep C (barT (exteriorHom U z) n) a).d _ = _
      rw [barStep_d_gen, hC.d_eq_zero, GComplex.sgn_of_mem_hPart_zero _ (hC.mem_hPart b a f)]
      simp only [map_zero, LinearMap.zero_apply, neg_zero, zero_sub]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hstep, map_neg]
    erw [eval_succ_gen U V hC z y n a b φ f t,
      eval_succ_gen U V hC z y n a b _ f t,
      eval_succ_gen U V hC z y n a b φ f ((barT (exteriorHom U z) n b).d t)]
    have hs : (r + ((n + 1 : ℕ) : ℤ)) = r + n + 1 := by omega
    dsimp only [d, s]
    rw [hs, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_neg, neg_neg]
    exact eval_d y r n b (φ b f) t (hφ b f)

private theorem left_act (F : DGFunctor C D) {a b : C.Obj} (f : (C.Hom a b).V)
    (x : ((exteriorHom F z).obj a).V) :
    (exteriorHom F z).actL a b f x = D.compL z (F.obj a) (F.obj b) ((F.map a b).f f) x := rfl

private theorem eval_rho {y y' : C.Obj} (g : (C.Hom y' y).V) :
    ∀ n a (φ : (((coeff U V hC).B y').iter n).X a) (x : (barT (exteriorHom U z) n a).V),
      eval U V hC z y n a (Fam.iterMap ((coeff U V hC).rho g) n a φ) x =
        D.compL z (V.obj y') (V.obj y) ((V.map y' y).f g) (eval U V hC z y' n a φ x)
  | 0, a, φ, x => D.compL_assoc z (U.obj a) (V.obj y') (V.obj y) x φ ((V.map y' y).f g)
  | n + 1, a, φ, x => by
    suffices he : eval U V hC z y (n + 1) a
        (Fam.iterMap ((coeff U V hC).rho g) (n + 1) a φ) =
        (D.compL z (V.obj y') (V.obj y) ((V.map y' y).f g)).comp
          (eval U V hC z y' (n + 1) a φ) from LinearMap.congr_fun he x
    refine barT_ext (L := exteriorHom U z) fun b f t => ?_
    simp only [LinearMap.comp_apply]
    erw [eval_succ_gen U V hC z y n a b _ f t, eval_succ_gen U V hC z y' n a b φ f t]
    exact eval_rho g n b (φ b f) t

set_option maxHeartbeats 600000 in
-- The merge face and the cofree evaluation unfold two dependent tensor steps.
private theorem eval_Ds (y : C.Obj) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a) (x : (barT (exteriorHom U z) (n + 1) a).V),
      eval U V hC z y (n + 1) a ((coeff U V hC).Ds y n a φ) x =
        -eval U V hC z y n a φ (barFace (exteriorHom U z) n a x)
  | 0, a, φ, x => by
    suffices he : eval U V hC z y 1 a ((coeff U V hC).Ds y 0 a φ) =
        -(eval U V hC z y 0 a φ ∘ₗ barFace (exteriorHom U z) 0 a) from LinearMap.congr_fun he x
    refine barT_ext (L := exteriorHom U z) fun b f t => ?_
    simp only [LinearMap.neg_apply, LinearMap.comp_apply]
    erw [eval_succ_gen U V hC z y 0 a b _ f t]
    have hact := barFaceZero_gen (exteriorHom U z) a b f t
    change eval U V hC z y 0 b ((coeff U V hC).D0 y a φ b f) t =
      -eval U V hC z y 0 a φ
        (barFaceZero (exteriorHom U z) a (barGen C (exteriorHom U z).obj a b f t))
    rw [hact, left_act]
    change D.compL z (U.obj b) (V.obj y) (-D.compL (U.obj b) (U.obj a) (V.obj y) φ
        ((U.map b a).f f)) t =
      -D.compL z (U.obj a) (V.obj y) φ (D.compL z (U.obj b) (U.obj a) ((U.map b a).f f) t)
    rw [map_neg, LinearMap.neg_apply, D.compL_assoc]
  | n + 1, a, φ, x => by
    suffices he : eval U V hC z y (n + 2) a ((coeff U V hC).Ds y (n + 1) a φ) =
        -(eval U V hC z y (n + 1) a φ ∘ₗ barFace (exteriorHom U z) (n + 1) a) from
      LinearMap.congr_fun he x
    refine barT_ext₂ (L := exteriorHom U z) fun b c f g t => ?_
    have hf := GComplex.sgn_of_mem_hPart_zero _ (hC.mem_hPart b a f)
    simp only [LinearMap.neg_apply, LinearMap.comp_apply]
    change eval U V hC z y (n + 2) a ((coeff U V hC).Ds y (n + 1) a φ)
      (barGen C (barT (exteriorHom U z) (n + 1)) a b f
        (barGen C (barT (exteriorHom U z) n) b c g t)) =
      -eval U V hC z y (n + 1) a φ (barFaceStep C (barT (exteriorHom U z) n)
        (barFace (exteriorHom U z) n) a (barGen C (barStep C (barT (exteriorHom U z) n)) a b f
          (barGen C (barT (exteriorHom U z) n) b c g t)))
    rw [barFaceStep_gen, barMulL_gen, hf, map_sub]
    erw [eval_succ_gen U V hC z y (n + 1) a b _ f _,
      eval_succ_gen U V hC z y n a c φ _ t,
      eval_succ_gen U V hC z y n a b φ f _]
    let p : (((coeff U V hC).B y).iter (n + 1)).X b :=
      Fam.pre (((coeff U V hC).B y).iter n) f φ
    have hd : (coeff U V hC).Ds y (n + 1) a φ b f =
        -(p + (coeff U V hC).Ds y n b (φ b f)) := rfl
    rw [hd, map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
    erw [eval_succ_gen U V hC z y n b c p g t,
      eval_Ds y n b (φ b f) (barGen C (barT (exteriorHom U z) n) b c g t)]
    rw [sub_eq_add_neg]
    rfl

private theorem eval_exterior {z' : D.Obj} (g : (D.Hom z' z).V) (y : C.Obj) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a) (x : (barT (exteriorHom U z) n a).V),
      D.compL z' z (V.obj y) (eval U V hC z y n a φ x) g =
        eval U V hC z' y n a φ
          (mapT false (L := exteriorHom U z) (L' := exteriorHom U z')
            (fun b => (D.compL z' z (U.obj b)).flip g) n a x)
  | 0, a, φ, x => D.compL_assoc z' z (U.obj a) (V.obj y) g x φ
  | n + 1, a, φ, x => by
    let P := fun b => (D.compL z' z (U.obj b)).flip g
    suffices he : (D.compL z' z (V.obj y)).flip g ∘ₗ eval U V hC z y (n + 1) a φ =
        eval U V hC z' y (n + 1) a φ ∘ₗ
          mapT false (L := exteriorHom U z) (L' := exteriorHom U z') P (n + 1) a from
      LinearMap.congr_fun he x
    refine barT_ext (L := exteriorHom U z) fun b f t => ?_
    simp only [LinearMap.comp_apply, mapT]
    have hm := mapStep_gen false (mapT false (L := exteriorHom U z) (L' := exteriorHom U z') P n)
      a b f t
    rw [spar_false] at hm
    erw [hm, eval_succ_gen U V hC z y n a b φ f t,
      eval_succ_gen U V hC z' y n a b φ f _]
    exact eval_exterior g y n b (φ b f) t

/-- Precomposition by any exterior arrow commutes with all transferred
operations at the same retained exterior (F l.1324–1337, 2587–2595). -/
theorem operations_exterior {z' : D.Obj} (g : (D.Hom z' z).V)
    (φ : (tower U V hC).Tot) (n : ℕ) (a : C.Obj) (x : (barT (exteriorHom U z) n a).V) :
    D.compL z' z (V.obj a) (operations U V hC z φ n a x) g =
      operations U V hC z' φ n a (mapT false
        (fun b => (D.compL z' z (U.obj b)).flip g) n a x) := by
  change D.compL z' z (V.obj a) ((liftSign n : k) • eval U V hC z a n a (φ n a) x) g =
    (liftSign n : k) • eval U V hC z' a n a (φ n a)
      (mapT false (fun b => (D.compL z' z (U.obj b)).flip g) n a x)
  rw [map_smul, LinearMap.smul_apply, eval_exterior U V hC z g a n a (φ n a) x]

/-- The horizontal end differential evaluated on a generator of the stepped bar
(F l.1334–1340). -/
theorem eval_delta_gen (n : ℕ) (a b : C.Obj) (φ : (coeff U V hC).Col n)
    (g : (C.Hom b a).V) (t : (barT (exteriorHom U z) n b).V) :
    eval U V hC z a (n + 1) a ((coeff U V hC).δ n φ a)
      (barGen C (barT (exteriorHom U z) n) a b g t) =
      D.compL z (V.obj b) (V.obj a) ((V.map b a).f g) (eval U V hC z b n b (φ b) t) -
        eval U V hC z a n a (φ a) (barFace (exteriorHom U z) n a
          (barGen C (barT (exteriorHom U z) n) a b g t)) := by
  let M := coeff U V hC
  let x := barGen C (barT (exteriorHom U z) n) a b g t
  change eval U V hC z a (n + 1) a (M.δ0 n φ a + M.Ds a n a (φ a)) x = _
  rw [map_add, LinearMap.add_apply, eval_Ds]
  have h : (M.δ0 n φ a) b g = Fam.iterMap (M.rho g) n b (φ b) := rfl
  erw [eval_succ_gen U V hC z a n a b (M.δ0 n φ a) g t, h, eval_rho]
  rw [sub_eq_add_neg]

set_option maxHeartbeats 800000 in
-- The two sides elaborate shifted bar tensors and dependent cochain evaluations.
/-- A cocycle of the weighted end satisfies the bottom chain equation of the
actual shifted bar in all positive arities (F l.1334–1354). -/
theorem operations_endpoint {φ : (tower U V hC).Tot}
    (hφ : φ ∈ (tower U V hC).totDeg 0) (hD : (tower U V hC).D φ = 0)
    (n : ℕ) (a : C.Obj) :
    ((exteriorHom V z).obj a).d ∘ₗ operations U V hC z φ (n + 1) a -
      operations U V hC z φ (n + 1) a ∘ₗ (barT (exteriorHom U z) (n + 1) a).d =
      BarHigher.endpointResidual (operations U V hC z φ) n a := by
  let M := coeff U V hC
  let T := tower U V hC
  let F := operations U V hC z φ
  have hφ' : φ (n + 1) a ∈ Fam.iterSub
      (fun b => (D.Hom (U.obj b) (V.obj a)).hPart (0 - (n + 1 : ℕ))) (n + 1) a :=
    wordDeg_mem_hPart U V hC a (n + 1) a _ 0 _ (hφ (n + 1) a (Set.mem_univ a))
  have hd : (Tower.sign (n + 1) : k) • T.d (n + 1) (φ (n + 1)) + T.δ n (φ n) = 0 :=
    (T.D_succ φ n).symm.trans (congrFun hD (n + 1))
  refine barT_ext (L := exteriorHom U z) fun b g t => ?_
  let x := barGen C (barT (exteriorHom U z) n) a b g t
  let e := eval U V hC z a (n + 1) a
  have hd' : (Tower.sign (n + 1) : k) • e (T.d (n + 1) (φ (n + 1)) a) x =
      -e (T.δ n (φ n) a) x := by
    let u : (((M.B a).iter (n + 1)).X a) := T.d (n + 1) (φ (n + 1)) a
    let v : (((M.B a).iter (n + 1)).X a) := T.δ n (φ n) a
    have hv : (Tower.sign (n + 1) : k) • u + v = 0 := congrFun hd a
    have h := congrArg (fun y => e y x) hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      map_zero, LinearMap.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  have he := eval_d U V hC z a (0 - (n + 1 : ℕ)) (n + 1) a (φ (n + 1) a) x hφ'
  rw [sub_add_cancel, Int.negOnePow_zero, Units.val_one, one_smul] at he
  have hres : BarHigher.endpointResidual F n a x = (liftSign n : k) •
      (eval U V hC z a n a (φ n a) (barFace (exteriorHom U z) n a x) -
        D.compL z (V.obj b) (V.obj a) ((V.map b a).f g)
          (eval U V hC z b n b (φ n b) t)) := by
    change F n a (barFace (exteriorHom U z) n a x) -
      barFaceZero (exteriorHom V z) a (BarHigher.entry F (n + 1) 1 a x) = _
    have hf := BarHigher.entry_gen F n 0 a b g t
    rw [BarHigher.entry_zero] at hf
    have hact := barFaceZero_gen (exteriorHom V z) a b g (F n b t)
    dsimp only [x]
    erw [hf, hact]
    change (liftSign n : k) • eval U V hC z a n a (φ n a) (barFace (exteriorHom U z) n a x) -
      D.compL z (V.obj b) (V.obj a) ((V.map b a).f g)
        ((liftSign n : k) • eval U V hC z b n b (φ n b) t) = _
    rw [map_smul, smul_sub]
  change ((exteriorHom V z).obj a).d (F (n + 1) a x) -
    F (n + 1) a ((barT (exteriorHom U z) (n + 1) a).d x) =
    BarHigher.endpointResidual F n a x
  change (D.Hom z (V.obj a)).d ((liftSign (n + 1) : k) • e (φ (n + 1) a) x) -
    (liftSign (n + 1) : k) • e (φ (n + 1) a) ((barT (exteriorHom U z) (n + 1) a).d x) = _
  change (D.Hom z (V.obj a)).d (e (φ (n + 1) a) x) = e (T.d (n + 1) (φ (n + 1)) a) x +
    e (φ (n + 1) a) ((barT (exteriorHom U z) (n + 1) a).d x) at he
  rw [map_smul, he, smul_add, add_sub_cancel_right, liftSign, mul_comm, ← smul_smul, hd', hres]
  change (liftSign n : k) • (-e (M.δ n (φ n) a) x) = _
  rw [eval_delta_gen U V hC z n a b (φ n) g t, neg_sub]


/-- A cochain is normalized when it vanishes on every word with an identity
letter (F l.1370–1371). -/
def normalizedWord (y : C.Obj) : ∀ n (a : C.Obj),
    Submodule k ((((coeff U V hC).B y).iter n).X a)
  | 0, _ => ⊤
  | n + 1, a =>
    { carrier := {φ | φ a (C.id a) = 0 ∧ ∀ b f, φ b f ∈ normalizedWord y n b}
      zero_mem' := ⟨rfl, fun _ _ => zero_mem _⟩
      add_mem' := fun hp hq =>
        ⟨by rw [Fam.cofree_add_apply, LinearMap.add_apply, hp.1, hq.1, add_zero],
          fun b f => add_mem (hp.2 b f) (hq.2 b f)⟩
      smul_mem' := fun s _ hp =>
        ⟨by rw [Fam.cofree_smul_apply, LinearMap.smul_apply, hp.1, smul_zero],
          fun b f => Submodule.smul_mem _ s (hp.2 b f)⟩ }

/-- Normalized cochains in a whole column (F l.1370–1371). -/
def normalizedCol (n : ℕ) : Submodule k ((coeff U V hC).Col n) :=
  Submodule.pi Set.univ fun a => normalizedWord U V hC a n a

/-- A linear map on the coefficients preserves normalized words (F l.1370–1371). -/
theorem normalized_iterMap {y y' : C.Obj}
    (f : Fam.Hom ((coeff U V hC).B y) ((coeff U V hC).B y')) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a), φ ∈ normalizedWord U V hC y n a →
      Fam.iterMap f n a φ ∈ normalizedWord U V hC y' n a
  | 0, _, _, _ => Submodule.mem_top
  | n + 1, a, φ, hφ => by
    refine ⟨?_, fun b g => normalized_iterMap f n b (φ b g) (hφ.2 b g)⟩
    change Fam.iterMap f n a (φ a (C.id a)) = 0
    rw [hφ.1, map_zero]

private theorem rho_id_iter (y : C.Obj) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a),
      Fam.iterMap ((coeff U V hC).rho (C.id y)) n a φ = φ
  | 0, a, φ => by
    change D.compL (U.obj a) (V.obj y) (V.obj y) ((V.map y y).f (C.id y)) φ = φ
    rw [V.map_id, D.id_compL]
  | n + 1, a, φ => funext fun b => LinearMap.ext fun g => rho_id_iter y n b (φ b g)

private theorem Ds_at_id (y : C.Obj) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a), φ ∈ normalizedWord U V hC y n a →
      (coeff U V hC).Ds y n a φ a (C.id a) = -φ
  | 0, a, φ, _ => by
    change -D.compL (U.obj a) (U.obj a) (V.obj y) φ ((U.map a a).f (C.id a)) = -φ
    rw [U.map_id, D.compL_id]
  | n + 1, a, φ, hφ => by
    let p : (((coeff U V hC).B y).iter (n + 1)).X a :=
      Fam.pre (((coeff U V hC).B y).iter n) (C.id a) φ
    change -(p + (coeff U V hC).Ds y n a (φ a (C.id a))) = -φ
    have hp : p = φ := by
      funext b
      apply LinearMap.ext
      intro f
      change φ b (C.compL b a a (C.id a) f) = φ b f
      exact congrArg (φ b) (C.id_compL b a f)
    rw [hφ.1, map_zero, add_zero, hp]

private theorem normalized_Ds_tail (y : C.Obj) :
    ∀ n a (φ : (((coeff U V hC).B y).iter n).X a), φ ∈ normalizedWord U V hC y n a →
      ∀ b f, (coeff U V hC).Ds y n a φ b f ∈ normalizedWord U V hC y n b
  | 0, _, _, _, _, _ => Submodule.mem_top
  | n + 1, a, φ, hφ, b, f => by
    let p : (((coeff U V hC).B y).iter (n + 1)).X b :=
      Fam.pre (((coeff U V hC).B y).iter n) f φ
    change -(p + (coeff U V hC).Ds y n b (φ b f)) ∈ normalizedWord U V hC y (n + 1) b
    refine ⟨?_, ?_⟩
    · have hp : p b (C.id b) = φ b f := by
        change φ b (C.compL b b a f (C.id b)) = φ b f
        rw [C.compL_id]
      rw [Fam.cofree_neg_apply, LinearMap.neg_apply, Fam.cofree_add_apply, LinearMap.add_apply,
        Ds_at_id U V hC y n b (φ b f) (hφ.2 b f), hp, add_neg_cancel, neg_zero]
    · intro c g
      rw [Fam.cofree_neg_apply, LinearMap.neg_apply, Fam.cofree_add_apply, LinearMap.add_apply]
      exact neg_mem (add_mem (hφ.2 c (C.compL c b a f g))
        (normalized_Ds_tail y n b (φ b f) (hφ.2 b f) c g))

/-- The end differential preserves normalized columns (F l.1370–1371). -/
theorem normalized_delta {n : ℕ} {φ : (coeff U V hC).Col n}
    (hφ : φ ∈ normalizedCol U V hC n) :
    (coeff U V hC).δ n φ ∈ normalizedCol U V hC (n + 1) := by
  intro a _
  refine ⟨?_, fun b f => ?_⟩
  · change ((coeff U V hC).δ0 n φ a + (coeff U V hC).Ds a n a (φ a)) a (C.id a) = 0
    rw [Fam.cofree_add_apply, LinearMap.add_apply, Coeff.δ0_apply, rho_id_iter,
      Ds_at_id U V hC a n a (φ a) (hφ a (Set.mem_univ a)), add_neg_cancel]
  · change ((coeff U V hC).δ0 n φ a + (coeff U V hC).Ds a n a (φ a)) b f ∈
      normalizedWord U V hC a n b
    rw [Fam.cofree_add_apply, LinearMap.add_apply, Coeff.δ0_apply]
    exact add_mem (normalized_iterMap U V hC ((coeff U V hC).rho f) n b (φ b)
      (hφ b (Set.mem_univ b))) (normalized_Ds_tail U V hC a n a (φ a) (hφ a (Set.mem_univ a)) b f)

/-- The weighted end restricted to normalized cochains (F l.1334–1340, 1370–1371). -/
def normalizedTower : Tower k :=
  let T := tower U V hC
  { T with
    deg := fun n h => T.deg n h ⊓ normalizedCol U V hC n
    d_deg := fun n h _ hx => ⟨T.d_deg n h _ hx.1, fun a _ =>
      normalized_iterMap U V hC ((coeff U V hC).d a) n a _ (hx.2 a (Set.mem_univ a))⟩
    δ_deg := fun n h _ hx => ⟨T.δ_deg n h _ hx.1, normalized_delta U V hC hx.2⟩ }

private theorem eval_degenerate {n : ℕ} {a y : C.Obj} {x : (barT (exteriorHom U z) n a).V}
    (h : BarHigher.Degenerate (exteriorHom U z) n a x) :
    ∀ φ, φ ∈ normalizedWord U V hC y n a → eval U V hC z y n a φ x = 0 := by
  induction h with
  | head n c t =>
    intro φ hφ
    erw [eval_succ_gen U V hC z y n c c φ (C.id c) t, hφ.1, map_zero, LinearMap.zero_apply]
  | tail n c b f t _ ih =>
    intro φ hφ
    erw [eval_succ_gen U V hC z y n c b φ f t]
    exact ih (φ b f) (hφ.2 b f)

/-- The evaluation descends to the normalized bar (F l.1370–1371). -/
theorem operations_normalized {φ : (tower U V hC).Tot}
    (hφ : ∀ n, φ n ∈ normalizedCol U V hC n) :
    BarHigher.Normalized (operations U V hC z φ) := by
  intro n a x hx
  change (liftSign n : k) • eval U V hC z a n a (φ n a) x = 0
  rw [eval_degenerate U V hC z hx _ (hφ n a (Set.mem_univ a)), smul_zero]

variable (R : QTransferData U V)

include R in
private theorem normalized_col_exact (n : ℕ) {t : ℤ} (ht : t ≠ 0) :
    (normalizedTower U V hC).ColExact n t := by
  intro φ hφ hd
  refine ⟨columnHomotopy U V hC R n φ, ⟨columnHomotopy_deg U V hC R n hφ.1, ?_⟩, ?_⟩
  · exact fun a _ => normalized_iterMap U V hC (familyHomotopy U V hC R a) n a _
      (hφ.2 a (Set.mem_univ a))
  · exact funext fun a => word_primitive U V hC R a ht n a (φ a)
      (wordDeg_mem_hPart U V hC a n a t 0 (φ a) (hφ.1 a (Set.mem_univ a)))
      (congrFun hd a)

include R in
/-- A normalized degree-zero slide with zero projected object maps has a
normalized primitive in the product end (F l.1334–1354). -/
theorem normalized_exists_primitive_of_project_zero
    {φ : (normalizedTower U V hC).Tot}
    (hφ : φ ∈ (normalizedTower U V hC).totDeg 0)
    (hD : (normalizedTower U V hC).D φ = 0)
    (hp : ∀ a, (R.retract a a).project.f (φ 0 a) = 0) :
    ∃ ψ ∈ (normalizedTower U V hC).totDeg (-1), (normalizedTower U V hC).D ψ = φ := by
  exact
    let T := normalizedTower U V hC
    let y := columnHomotopy U V hC R 0 (φ 0)
    have hy : y ∈ T.deg 0 (-1) :=
      ⟨columnHomotopy_deg U V hC R 0 (t := 0) (hφ 0).1, fun _ _ => Submodule.mem_top⟩
    have hd : T.d 0 (φ 0) = 0 := (T.D_zero φ).symm.trans (congrFun hD 0)
    have hdy : T.d 0 y = φ 0 := funext fun a =>
      (R.retract a a).primitive (congrFun hd a) (hp a)
    (T.exists_primitive_of_zeroth hφ hD
      (fun s hs => normalized_col_exact U V hC R s (by omega)) hy hdy).imp
      (fun _ h => ⟨h.1, h.2.1⟩)

include R in
/-- Two normalized extensions of the same nonempty prefix are homotopic
relative to every column of that prefix (F l.1334–1354). -/
theorem normalized_exists_primitive_rel_prefix
    {φ : (normalizedTower U V hC).Tot}
    (hφ : φ ∈ (normalizedTower U V hC).totDeg 0)
    (hD : (normalizedTower U V hC).D φ = 0)
    {m : ℕ} (hm : 0 < m) (hzero : ∀ s < m, φ s = 0) :
    ∃ ψ ∈ (normalizedTower U V hC).totDeg (-1), (normalizedTower U V hC).D ψ = φ ∧
      ∀ s < m, ψ s = 0 := by
  exact (normalizedTower U V hC).exists_extension (n := -1) (ψ₀ := 0) (m := m)
    hφ hD (fun _ _ => zero_mem _)
    (fun s hs => (congrFun (map_zero (normalizedTower U V hC).D) s).trans
      (hzero s hs).symm)
    (fun s hs => normalized_col_exact U V hC R s (by omega))

include R in
/-- Every normalized compatible finite prefix extends. In particular the
length-two choice may be specified when its global prefix equations are
known (F l.1334–1354). -/
theorem normalized_transfer_extension {m : ℕ} (hm : 2 ≤ m)
    (seed : (normalizedTower U V hC).Tot)
    (hdeg : ∀ s < m, seed s ∈ (normalizedTower U V hC).deg s (0 - (s : ℤ)))
    (hclosed : ∀ s < m, (normalizedTower U V hC).D seed s = 0) :
    ∃ φ ∈ (normalizedTower U V hC).totDeg 0, (normalizedTower U V hC).D φ = 0 ∧
      ∀ s < m, φ s = seed s := by
  let T := normalizedTower U V hC
  simpa only [map_zero] using
    T.exists_extension (n := 0) (c := 0) (ψ₀ := seed) (m := m)
      (zero_mem _) (map_zero _) hdeg hclosed
      (fun s hs => normalized_col_exact U V hC R s (by omega))

set_option maxHeartbeats 600000 in
-- Pointwise exactness is evaluated in the dependent normalized columns.
/-- Ordinary naturality after projection lifts through the normalized end in all
arities (F l.1334–1354, 1370–1371). -/
theorem normalized_transfer (x : (tower U V hC).E 0)
    (hx : x ∈ (tower U V hC).deg 0 0) (hdx : (tower U V hC).d 0 x = 0)
    (hnat : ∀ (a b : C.Obj) (f : (C.Hom a b).V),
      (R.retract a b).project.f ((coeff U V hC).δ 0 x b a f) = 0) :
    ∃ φ ∈ (normalizedTower U V hC).totDeg 0, (normalizedTower U V hC).D φ = 0 ∧ φ 0 = x := by
  let T := normalizedTower U V hC
  let y := columnHomotopy U V hC R 1 (T.δ 0 x)
  have hx' : x ∈ T.deg 0 0 := ⟨hx, fun _ _ => Submodule.mem_top⟩
  have hy : y ∈ T.deg 1 (-1) := by
    have h := T.δ_deg 0 0 x hx'
    exact ⟨columnHomotopy_deg U V hC R 1 h.1, fun a _ =>
      normalized_iterMap U V hC (familyHomotopy U V hC R a) 1 a _
        (h.2 a (Set.mem_univ a))⟩
  have hclosed : T.d 1 (T.δ 0 x) = 0 := by
    rw [T.d_δ]
    change T.δ 0 ((tower U V hC).d 0 x) = 0
    rw [hdx, map_zero]
  have hdy : T.d 1 y = T.δ 0 x := by
    funext b a
    apply LinearMap.ext
    intro f
    exact (R.retract a b).primitive
      (LinearMap.congr_fun (congrFun (congrFun hclosed b) a) f) (hnat a b f)
  exact T.exists_cocycle_extending (fun s hs => normalized_col_exact U V hC R s (by omega))
    hx' hdx hy hdy.symm

/-- The zero-arity operation is the prescribed object map acting by
postcomposition (F l.1346–1354). -/
theorem operations_zero (φ : (tower U V hC).Tot) (a : C.Obj)
    (x : ((exteriorHom U z).obj a).V) :
    operations U V hC z φ 0 a x = D.compL z (U.obj a) (V.obj a) (φ 0 a) x := by
  change (1 : k) • D.compL z (U.obj a) (V.obj a) (φ 0 a) x = _
  rw [one_smul]

/-- A realized arity depends only on the corresponding cochain column
(F l.1334–1340). -/
theorem operations_congr (φ ψ : (tower U V hC).Tot) {n : ℕ} (h : φ n = ψ n) (a : C.Obj) :
    operations U V hC z φ n a = operations U V hC z ψ n a := by
  unfold operations
  rw [h]

/-- The zero-arity map of the cocycle commutes with the differential
(F l.1334–1354). -/
theorem operations_zero_chain {φ : (tower U V hC).Tot}
    (hφ : φ ∈ (tower U V hC).totDeg 0) (hD : (tower U V hC).D φ = 0)
    (a : C.Obj) :
    ((exteriorHom V z).obj a).d ∘ₗ operations U V hC z φ 0 a =
      operations U V hC z φ 0 a ∘ₗ ((exteriorHom U z).obj a).d := by
  have hdc : (tower U V hC).d 0 (φ 0) = 0 :=
    ((tower U V hC).D_zero φ).symm.trans (congrFun hD 0)
  apply LinearMap.ext
  intro t
  simp only [LinearMap.comp_apply, operations_zero]
  change (D.Hom z (V.obj a)).d (D.compL z (U.obj a) (V.obj a) (φ 0 a) t) =
    D.compL z (U.obj a) (V.obj a) (φ 0 a) ((D.Hom z (U.obj a)).d t)
  have hc : (D.Hom (U.obj a) (V.obj a)).d (φ 0 a) = 0 := congrFun hdc a
  have hh : φ 0 a ∈ (D.Hom (U.obj a) (V.obj a)).deg 0 0 := hφ 0 a (Set.mem_univ a)
  rw [D.d_compL, hc, (D.Hom (U.obj a) (V.obj a)).sgn_deg 0 0 _ hh]
  simp

/-- Realize a weighted cocycle as a coherent map of the shifted left bars. This
applies also to the cocycle produced from a prescribed normalized prefix
(F l.1334–1354). -/
def coherentOfCocycle (φ : (tower U V hC).Tot)
    (hφ : φ ∈ (tower U V hC).totDeg 0) (hD : (tower U V hC).D φ = 0)
    (a : C.Obj) : CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
      (BarHigher.leftData (exteriorHom V z) a) :=
  BarHigher.leftCoherentMap (operations U V hC z φ) (operations_degree U V hC z hφ)
    (operations_zero_chain U V hC z hφ hD) (operations_endpoint U V hC z hφ hD) a

/-- Coherent realization retains every entry of the endpoint operations
(F l.1334–1354). -/
theorem coherentOfCocycle_f (φ : (tower U V hC).Tot)
    (hφ : φ ∈ (tower U V hC).totDeg 0) (hD : (tower U V hC).D φ = 0)
    (a : C.Obj) :
    (coherentOfCocycle U V hC z φ hφ hD a).chainMap.f =
      BarHigher.realize (operations U V hC z φ) a :=
  BarHigher.leftCoherentMap_f _ _ _ _ _

/-- The transfer yields actual normalized operations on the shifted left bar,
with the assigned slide in arity zero and the chain equations in every
retained length (F l.1334–1354, 1370–1371). -/
theorem exists_operations (x : (tower U V hC).E 0)
    (hx : x ∈ (tower U V hC).deg 0 0) (hdx : (tower U V hC).d 0 x = 0)
    (hnat : ∀ (a b : C.Obj) (f : (C.Hom a b).V),
      (R.retract a b).project.f ((coeff U V hC).δ 0 x b a f) = 0) :
    ∃ F : BarHigher.Operations (exteriorHom U z) (exteriorHom V z),
      BarHigher.DegreeZero F ∧ BarHigher.Normalized F ∧
      (∀ a (t : ((exteriorHom U z).obj a).V), F 0 a t = D.compL z (U.obj a) (V.obj a) (x a) t) ∧
      ∀ a, ∃ G : CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
          (BarHigher.leftData (exteriorHom V z) a),
        G.chainMap.f = BarHigher.realize F a := by
  obtain ⟨φ, hφ, hD, h0⟩ := normalized_transfer U V hC R x hx hdx hnat
  have hd : φ ∈ (tower U V hC).totDeg 0 := fun n => (hφ n).1
  let F := operations U V hC z φ
  have hF (a : C.Obj) (t : ((exteriorHom U z).obj a).V) :
      F 0 a t = D.compL z (U.obj a) (V.obj a) (x a) t :=
    (operations_zero U V hC z φ a t).trans
      (congrArg (fun (η : (tower U V hC).E 0) => D.compL z (U.obj a) (V.obj a) (η a) t) h0)
  exact ⟨F, operations_degree U V hC z hd, operations_normalized U V hC z (fun n => (hφ n).2),
    hF, fun a => ⟨coherentOfCocycle U V hC z φ hd hD a, coherentOfCocycle_f U V hC z φ hd hD a⟩⟩

end EndpointBar
end ExoticS4.Strict
