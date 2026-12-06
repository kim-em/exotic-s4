/-
Cyclic Hochschild faces for arbitrary strict dg bimodule coefficients, Route S K.9.
F l.205-217; X l.253-256, 5860-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceGrading
public import ExoticS4.Lib.Strict.BarEndpoint
public import ExoticS4.Lib.Homological.Koszul

/-!
# Cyclic Hochschild boundary before normalization

The noncyclic faces are the existing two-sided bar tail faces. The cyclic face
moves the first actual arrow past the suspended remaining tail, using Koszul
symmetry, and applies the strict right coefficient action. These maps retain
all homological and quantum degrees and apply to twisted coefficients as well.

The raw boundary and its evaluation in normalized chains are distinct from a
boundary endomorphism of normalized chains: the latter also requires proving
that the total face sum preserves the normalization kernel (constructed in
`TraceNormalization` and `TraceComplex`). This file proves raw anticommutativity,
raw square-zero, and bidegree `(1, 0)`, assembling the unnormalized cyclic
Hochschild complex `rawComplex`.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Strict.Trace
open TensorProduct DirectSum DGCat DGCat.BarEndpoint
variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

/-- Linear dependence of a tail map on its coefficient map. -/
def rawTailMapLinear (o : Bool) (L L' : C.LeftModule) (n : ℕ) (c : C.Obj) :
    (∀ d, (L.obj d).V →ₗ[k] (L'.obj d).V) →ₗ[k]
      ((barT L n c).V →ₗ[k] (barT L' n c).V) where
  toFun g := mapT o g n c
  map_add' g g' := congrArg (fun f => f c) (funext (mapT_add_endpoint o g g' n))
  map_smul' r g := congrArg (fun f => f c) (funext (mapT_smul o r g n))

/-- The strict right action lifted to the final coefficient of an unnormalized tail. -/
def rawRightTail (a b : C.Obj) (n : ℕ) (c : C.Obj) :
    (barT (P.left b) n c).V →ₗ[k] (C.Hom a b).V →ₗ[k] (barT (P.left a) n c).V :=
  ((rawTailMapLinear false (P.left b) (P.left a) n c).comp
    (LinearMap.pi fun d => ((P.right d).actR a b).flip)).flip

/-- Formula for the lifted coefficient action. -/
theorem rawRightTail_apply (a b : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (barT (P.left b) n c).V) (f : (C.Hom a b).V) :
    rawRightTail P a b n c x f =
      mapT false (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip f) n c x := rfl

/-- The lifted right action satisfies the full dg Leibniz rule. -/
theorem d_rawRightTail (a b : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (barT (P.left b) n c).V) (f : (C.Hom a b).V) :
    (barT (P.left a) n c).d (rawRightTail P a b n c x f) =
      rawRightTail P a b n c ((barT (P.left b) n c).d x) f +
        rawRightTail P a b n c ((barT (P.left b) n c).sgn x) ((C.Hom a b).d f) := by
  simpa only [rawRightTail_apply, sg_false, one_smul, LinearMap.comp_apply] using
    sub_eq_iff_eq_add'.mp
    ((mapT_d false (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f)
      (fun d => ((P.right d).actR a b).flip ((C.Hom a b).d f) ∘ₗ (P.obj b d).sgn)
      (fun d y =>
        show (P.obj a d).d ((P.right d).actR a b y f) -
            sg false • (P.right d).actR a b ((P.obj b d).d y) f =
            (P.right d).actR a b ((P.obj b d).sgn y) ((C.Hom a b).d f) from by
          simpa only [sg_false, one_smul] using
            (congrArg (fun z => z - (P.right d).actR a b ((P.obj b d).d y) f)
              ((P.right d).d_actR a b y f)).trans (add_sub_cancel_left _ _)) n c x).trans
      (LinearMap.congr_fun (mapT_parity (L := P.left b) (L' := P.left a)
        (fun d => ((P.right d).actR a b).flip ((C.Hom a b).d f)) n c) x))

/-- The lifted right action adds both homological and quantum degrees. -/
theorem rawRightTail_mem (a b : C.Obj) (n : ℕ) (c : C.Obj)
    {x : (barT (P.left b) n c).V} {f : (C.Hom a b).V} {h₁ q₁ h₂ q₂ h q : ℤ}
    (hx : x ∈ (barT (P.left b) n c).deg h₁ q₁) (hf : f ∈ (C.Hom a b).deg h₂ q₂)
    (hh : h₁ + h₂ = h) (hq : q₁ + q₂ = q) :
    rawRightTail P a b n c x f ∈ (barT (P.left a) n c).deg h q := by
  simpa only [rawRightTail_apply, hh, hq] using
    mapT_bideg false h₂ q₂ (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f)
      (fun d _ _ y hy => (P.right d).actR_mem a b hy hf rfl rfl) n c h₁ q₁ x hx

/-- The right action on an unnormalized tail as a bigraded chain map. -/
def rawRightTailHom (a b : C.Obj) (n : ℕ) (c : C.Obj) :
    GComplex.Hom ((barT (P.left b) n c).tensor (C.Hom a b))
      (barT (P.left a) n c) where
  f := TensorProduct.lift (rawRightTail P a b n c)
  comm := TensorProduct.ext' fun x f => (d_rawRightTail P a b n c x f).symm
  deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ x f hx hf =>
    rawRightTail_mem P a b n c hx hf (by omega) (by omega)

/-- The internal complex of a raw cyclic layer, with each bar slot suspended. -/
abbrev rawLayerComplex (n : ℕ) : GComplex k :=
  GComplex.sum C.Obj fun a => barT (P.left a) n a

/-- Unnormalized cyclic tensors of length `n`. -/
abbrev RawLayer (n : ℕ) := (rawLayerComplex P n).V

/-- The internal complex of the direct-sum raw realization. -/
abbrev rawInternalComplex : GComplex k := GComplex.sum ℕ (rawLayerComplex P)

/-- The raw direct-sum realization, prior to normalization. -/
abbrev RawChains := (rawInternalComplex P).V

/-- Rotation before the bar suspension, on the underlying tensor modules. -/
def rawRotate (n : ℕ) (a b : C.Obj) :
    (C.Hom b a).V ⊗[k] (barT (P.left a) n b).V →ₗ[k]
      (barT (P.left b) n b).V :=
  TensorProduct.lift (rawRightTail P b a n b) ∘ₗ
    GComplex.koszul (C.Hom b a) (barT (P.left a) n b)

/-- Rotation before the bar suspension, as a bigraded chain map. -/
def rawRotateHom (n : ℕ) (a b : C.Obj) :
    GComplex.Hom ((C.Hom b a).tensor (barT (P.left a) n b))
      (barT (P.left b) n b) :=
  (rawRightTailHom P b a n b).comp
    (GComplex.koszulHom (C.Hom b a) (barT (P.left a) n b))

/-- A positive-length raw cyclic tensor, retaining its cyclic base object. -/
def rawGen (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) : RawLayer P (n + 1) :=
  GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a
    (barGen C (barT (P.left a) n) a b f x)

/-- Maps out of a positive-length raw layer are determined by actual generators. -/
theorem rawPositive_ext {W : Type} [AddCommGroup W] [Module k W] (n : ℕ)
    {f g : RawLayer P (n + 1) →ₗ[k] W}
    (h : ∀ a b u x, f (rawGen P n a b u x) = g (rawGen P n a b u x)) : f = g :=
  GComplex.sum_ext fun a x => LinearMap.congr_fun
    (barStep_ext
      (f := f ∘ₗ GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
      (g := g ∘ₗ GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
      (fun b u x => h a b u x)) x

open Classical in
/-- The cyclic face on the first bar slot. The arrow crosses the entire remaining
suspended tail, including the cyclic coefficient. The leading minus sign is the
boundary convention compatible with `DGCat.barFace`. -/
def rawCyclic (n : ℕ) : RawLayer P (n + 1) →ₗ[k] RawLayer P n :=
  DirectSum.toModule k C.Obj (RawLayer P n) fun a =>
    DirectSum.toModule k C.Obj (RawLayer P n) fun b =>
      -(GComplex.sumIncl (fun b => barT (P.left b) n b) b) ∘ₗ
        rawRotate P n a b

open Classical in
/-- The noncyclic composition and left-action faces. -/
def rawNoncyclic (n : ℕ) : RawLayer P (n + 1) →ₗ[k] RawLayer P n :=
  DirectSum.lmap fun a => barFace (P.left a) n a

/-- The actual raw cyclic Hochschild boundary, using both strict coefficient actions. -/
def rawBoundaryLayer (n : ℕ) : RawLayer P (n + 1) →ₗ[k] RawLayer P n :=
  rawNoncyclic P n + rawCyclic P n

open Classical in
/-- All cyclic faces as an endomorphism of the raw direct-sum realization. -/
def rawBoundary : RawChains P →ₗ[k] RawChains P :=
  DirectSum.toModule k ℕ (RawChains P) fun n => match n with
    | 0 => 0
    | n + 1 => (GComplex.sumIncl (rawLayerComplex P) n) ∘ₗ rawBoundaryLayer P n

/-- The cyclic face is the negative rotated right action on every generator. -/
theorem rawCyclic_gen (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    rawCyclic P n (rawGen P n a b f x) =
      -GComplex.sumIncl (fun b => barT (P.left b) n b) b
        (rawRotate P n a b (f ⊗ₜ x)) := by
  classical
  change
    (DirectSum.toModule k C.Obj (⨁ d : C.Obj, (barT (P.left d) n d).V) (fun a =>
      DirectSum.toModule k C.Obj (⨁ d : C.Obj, (barT (P.left d) n d).V) (fun b =>
        -(DirectSum.lof k C.Obj (fun d => (barT (P.left d) n d).V) b) ∘ₗ
          rawRotate P n a b)))
      (DirectSum.lof k C.Obj
        (fun a => ⨁ b : C.Obj, (C.Hom b a).V ⊗[k] (barT (P.left a) n b).V) a
        (DirectSum.lof k C.Obj (fun b => (C.Hom b a).V ⊗[k]
          (barT (P.left a) n b).V) b (f ⊗ₜ x))) =
      -DirectSum.lof k C.Obj (fun d => (barT (P.left d) n d).V) b
        (rawRotate P n a b (f ⊗ₜ x))
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.neg_apply]

/-- Internal differentiation of an actual positive-length generator. -/
theorem rawGen_d (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    (rawLayerComplex P (n + 1)).d (rawGen P n a b f x) =
      -rawGen P n a b ((C.Hom b a).d f) x -
        rawGen P n a b ((C.Hom b a).sgn f) ((barT (P.left a) n b).d x) :=
  (GComplex.sum_d_incl (fun a => barT (P.left a) (n + 1) a) a
    (barGen C (barT (P.left a) n) a b f x)).trans
    ((congrArg (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a)
      (barStep_d_gen (barT (P.left a) n) a b f x)).trans
      ((map_sub _ _ _).trans (congrArg₂ (· - ·) (map_neg _ _) rfl)))

/-- Rotation commutes with the unsuspended tensor differential. -/
theorem rawRotate_d (n : ℕ) (a b : C.Obj)
    (z : (C.Hom b a).V ⊗[k] (barT (P.left a) n b).V) :
    rawRotate P n a b (((C.Hom b a).tensor (barT (P.left a) n b)).d z) =
      (barT (P.left b) n b).d (rawRotate P n a b z) :=
  (rawRotateHom P n a b).comm_apply z

/-- The rotation Leibniz rule on a pure tensor. -/
theorem rawRotate_d_tmul (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    rawRotate P n a b ((C.Hom b a).d f ⊗ₜ x) +
      rawRotate P n a b ((C.Hom b a).sgn f ⊗ₜ (barT (P.left a) n b).d x) =
      (barT (P.left b) n b).d (rawRotate P n a b (f ⊗ₜ x)) :=
  (map_add (rawRotate P n a b) _ _).symm.trans (rawRotate_d P n a b (f ⊗ₜ x))

/-- Rotation preserves both total tensor degrees before desuspending the first slot. -/
theorem rawRotate_mem (n : ℕ) (a b : C.Obj) {h q : ℤ}
    {z : (C.Hom b a).V ⊗[k] (barT (P.left a) n b).V}
    (hz : z ∈ ((C.Hom b a).tensor (barT (P.left a) n b)).deg h q) :
    rawRotate P n a b z ∈ (barT (P.left b) n b).deg h q :=
  (rawRotateHom P n a b).deg_le h q hz

/-- The noncyclic faces anticommute with internal differentiation. -/
theorem rawNoncyclic_anti (n : ℕ) (x : RawLayer P (n + 1)) :
    (rawLayerComplex P n).d (rawNoncyclic P n x) =
      -rawNoncyclic P n ((rawLayerComplex P (n + 1)).d x) :=
  DFinsupp.ext fun a => barFace_anti (P.left a) n a
    ((show ⨁ a : C.Obj, (barT (P.left a) (n + 1) a).V from x) a)

/-- Consecutive noncyclic faces have square zero. -/
theorem rawNoncyclic_sq (n : ℕ) (x : RawLayer P (n + 2)) :
    rawNoncyclic P n (rawNoncyclic P (n + 1) x) = 0 :=
  DFinsupp.ext fun a => barFace_sq (P.left a) n a
    ((show ⨁ a : C.Obj, (barT (P.left a) (n + 2) a).V from x) a)

/-- The cyclic face anticommutes with internal differentiation. -/
theorem rawCyclic_anti (n : ℕ) :
    (rawLayerComplex P n).d ∘ₗ rawCyclic P n =
      -(rawCyclic P n ∘ₗ (rawLayerComplex P (n + 1)).d) := by
  refine rawPositive_ext P n fun a b f x => ?_
  change (rawLayerComplex P n).d (rawCyclic P n (rawGen P n a b f x)) =
    -rawCyclic P n ((rawLayerComplex P (n + 1)).d (rawGen P n a b f x))
  rw [rawCyclic_gen, map_neg, GComplex.sum_d_incl, rawGen_d,
    map_sub, map_neg, rawCyclic_gen, rawCyclic_gen]
  simpa only [map_add, neg_neg, sub_neg_eq_add] using
    congrArg (fun z => -GComplex.sumIncl (fun b => barT (P.left b) n b) b z)
      (rawRotate_d_tmul P n a b f x).symm

open Classical in
/-- The noncyclic face acts separately at each cyclic base object. -/
theorem rawNoncyclic_incl (n : ℕ) (a : C.Obj) (x : (barT (P.left a) (n + 1) a).V) :
    rawNoncyclic P n (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a x) =
      GComplex.sumIncl (fun a => barT (P.left a) n a) a (barFace (P.left a) n a x) :=
  DirectSum.lmap_lof (fun a => barFace (P.left a) n a) a x

/-- The noncyclic faces have bidegree `(1,0)`. -/
theorem rawNoncyclic_mem (n : ℕ) {h q : ℤ} {x : RawLayer P (n + 1)}
    (hx : x ∈ (rawLayerComplex P (n + 1)).deg h q) :
    rawNoncyclic P n x ∈ (rawLayerComplex P n).deg (h + 1) q :=
  (GComplex.sum_deg_le (S := ((rawLayerComplex P n).deg (h + 1) q).comap
    (rawNoncyclic P n)) (fun a x hx =>
      show rawNoncyclic P n
        (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a x) ∈
          (rawLayerComplex P n).deg (h + 1) q from
      (rawNoncyclic_incl P n a x).symm ▸
        GComplex.sumIncl_mem _ a (barFace_deg (P.left a) n a h q x hx))) hx

/-- Desuspension in the cyclic face raises homological degree by exactly one. -/
theorem rawCyclic_mem (n : ℕ) {h q : ℤ} {x : RawLayer P (n + 1)}
    (hx : x ∈ (rawLayerComplex P (n + 1)).deg h q) :
    rawCyclic P n x ∈ (rawLayerComplex P n).deg (h + 1) q :=
  (GComplex.sum_deg_le (S := ((rawLayerComplex P n).deg (h + 1) q).comap
    (rawCyclic P n)) (fun a x hx =>
      (barStep_deg_le
        (S := (((rawLayerComplex P n).deg (h + 1) q).comap (rawCyclic P n)).comap
          (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a))
        (fun b h₁ q₁ f x hf hx =>
          show rawCyclic P n (rawGen P n a b f x) ∈
            (rawLayerComplex P n).deg (h + 1) q from
          (rawCyclic_gen P n a b f x).symm ▸ neg_mem
            (GComplex.sumIncl_mem _ b (rawRotate_mem P n a b
              (GComplex.tmul_mem_tensorDeg _ _ hf hx (by omega) (by omega)))))) hx)) hx

/-- The complete raw face sum anticommutes with the internal differential. -/
theorem rawBoundaryLayer_anti (n : ℕ) (x : RawLayer P (n + 1)) :
    (rawLayerComplex P n).d (rawBoundaryLayer P n x) =
      -rawBoundaryLayer P n ((rawLayerComplex P (n + 1)).d x) :=
  (map_add (rawLayerComplex P n).d _ _).trans
    ((congrArg₂ (· + ·) (rawNoncyclic_anti P n x)
      (LinearMap.congr_fun (rawCyclic_anti P n) x)).trans (neg_add _ _).symm)

/-- The complete raw face sum has bidegree `(1,0)` in every length. -/
theorem rawBoundaryLayer_mem (n : ℕ) {h q : ℤ} {x : RawLayer P (n + 1)}
    (hx : x ∈ (rawLayerComplex P (n + 1)).deg h q) :
    rawBoundaryLayer P n x ∈ (rawLayerComplex P n).deg (h + 1) q :=
  add_mem (rawNoncyclic_mem P n hx) (rawCyclic_mem P n hx)

/-- The exterior identity acts trivially on every unnormalized tail. -/
theorem rawRightTail_id (a : C.Obj) (n : ℕ) (c : C.Obj)
    (x : (barT (P.left a) n c).V) : rawRightTail P a a n c x (C.id a) = x :=
  (rawRightTail_apply P a a n c x (C.id a)).trans
    ((congrArg (fun g => mapT false (L := P.left a) (L' := P.left a) g n c x)
      (funext fun d => LinearMap.ext fun y => (P.right d).actR_id a y)).trans
      (mapT_id n c x))

/-- Rotating an actual identity introduces no Koszul sign. -/
theorem rawRotate_id (n : ℕ) (a : C.Obj) (x : (barT (P.left a) n a).V) :
    rawRotate P n a a (C.id a ⊗ₜ x) = x := by
  have hmap : rawRotate P n a a ∘ₗ
      TensorProduct.mk k (C.Hom a a).V (barT (P.left a) n a).V (C.id a) = LinearMap.id := by
    refine (barT (P.left a) n a).hom_ext fun h q y hy => ?_
    change TensorProduct.lift (rawRightTail P a a n a)
      (GComplex.koszul (C.Hom a a) (barT (P.left a) n a) (C.id a ⊗ₜ y)) = y
    simpa only [GComplex.koszul_tmul (C.Hom a a) (barT (P.left a) n a)
      (C.id_deg a) hy, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      TensorProduct.lift.tmul] using rawRightTail_id P a n a y
  exact LinearMap.congr_fun hmap x

/-- Explicit noncyclic face formula on an actual cyclic generator. -/
theorem rawNoncyclic_gen (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    rawNoncyclic P n (rawGen P n a b f x) =
      GComplex.sumIncl (fun a => barT (P.left a) n a) a
        (barFace (P.left a) n a (barGen C (barT (P.left a) n) a b f x)) :=
  rawNoncyclic_incl P n a (barGen C (barT (P.left a) n) a b f x)

/-- Composing the first suspended arrow with an identity leaves the tail unchanged. -/
theorem barMul_identity (W : C.Obj → GComplex k) (c : C.Obj) :
    barMulL C W c c (C.id c) = LinearMap.id := by
  refine barStep_ext fun b f x => ?_
  simp only [barMulL_gen, C.sgn_id, C.id_compL, LinearMap.id_apply]

/-- The leading identity face equals the original tail modulo a new leading identity. -/
theorem barFace_identity_succ (L : C.LeftModule) (n : ℕ) (c : C.Obj)
    (x : (barStep C (barT L n) c).V) :
    barFace L (n + 1) c (barGen C (barT L (n + 1)) c c (C.id c) x) =
      x - barGen C (barT L n) c c (C.id c) (barFace L n c x) :=
  (barFaceStep_gen (barT L n) (barFace L n) c c (C.id c) x).trans
    (congrArg₂ (· - ·) (LinearMap.congr_fun (barMul_identity (barT L n) c) x)
      (congrArg (fun f => barGen C (barT L n) c c f (barFace L n c x)) (C.sgn_id c)))

/-- The lifted right action acts on the endpoint without altering a prepended bar letter. -/
theorem rawRightTail_gen (a b : C.Obj) (n : ℕ) (c d : C.Obj)
    (g : (C.Hom d c).V) (y : (barT (P.left b) n d).V) (f : (C.Hom a b).V) :
    rawRightTail P a b (n + 1) c (barGen C (barT (P.left b) n) c d g y) f =
      barGen C (barT (P.left a) n) c d g (rawRightTail P a b n d y f) :=
  mapStep_gen false (mapT false (L := P.left b) (L' := P.left a)
    (fun e => ((P.right e).actR a b).flip f) n) c d g y

/-- The lifted right action is associative in the acting morphism. -/
theorem rawRightTail_comp (a b e : C.Obj) (n : ℕ) (c : C.Obj)
    (y : (barT (P.left e) n c).V) (g : (C.Hom b e).V) (f : (C.Hom a b).V) :
    rawRightTail P a b n c (rawRightTail P b e n c y g) f =
      rawRightTail P a e n c y (C.compL a b e g f) := by
  refine (mapT_comp false false
    (L := P.left e) (L' := P.left b) (L'' := P.left a)
    (fun d => ((P.right d).actR a b).flip f)
    (fun d => ((P.right d).actR b e).flip g) n c y).trans ?_
  have hfun : (fun d => (((P.right d).actR a b).flip f :
        ((P.left b).obj d).V →ₗ[k] ((P.left a).obj d).V) ∘ₗ ((P.right d).actR b e).flip g) =
      (fun d => ((P.right d).actR a e).flip (C.compL a b e g f)) :=
    funext fun d => LinearMap.ext fun z => (P.right d).actR_actR a b e f g z
  exact congrArg (fun fn => mapT false (L := P.left e) (L' := P.left a) fn n c y) hfun

/-- The lifted right action commutes with every noncyclic bar face. -/
theorem rawRightTail_face (a b : C.Obj) (n : ℕ) (c : C.Obj)
    (t : (barT (P.left b) (n + 1) c).V) (f : (C.Hom a b).V) :
    rawRightTail P a b n c (barFace (P.left b) n c t) f =
      barFace (P.left a) n c (rawRightTail P a b (n + 1) c t f) := by
  simpa only [rawRightTail_apply, sg_false, one_smul] using
    mapT_face false (L := P.left b) (L' := P.left a)
      (fun d => ((P.right d).actR a b).flip f)
      (fun d d' g x => (P.commute a b d d' g x f).symm) n c t

/-- Formula for rotation on homogeneous pure tensors. -/
theorem rawRotate_tmul (n : ℕ) (a b : C.Obj) {h₁ q₁ h₂ q₂ : ℤ}
    {f : (C.Hom b a).V} {x : (barT (P.left a) n b).V}
    (hf : f ∈ (C.Hom b a).deg h₁ q₁) (hx : x ∈ (barT (P.left a) n b).deg h₂ q₂) :
    rawRotate P n a b (f ⊗ₜ x) =
      (Int.negOnePow (h₁ * h₂) : ℤ) • rawRightTail P b a n b x f := by
  change TensorProduct.lift (rawRightTail P b a n b)
    (GComplex.koszul (C.Hom b a) (barT (P.left a) n b) (f ⊗ₜ x)) = _
  rw [GComplex.koszul_tmul _ _ hf hx, map_zsmul, TensorProduct.lift.tmul]

private theorem negOnePow_eq_of_even_diff (u v m : ℤ) (h : u = v + 2 * m) :
    (Int.negOnePow u : ℤ) = (Int.negOnePow v : ℤ) := by
  have hu : Int.negOnePow u = Int.negOnePow v := by
    rw [h, Int.negOnePow_add, Int.negOnePow_even (2 * m) (even_two_mul m), mul_one]
  exact congrArg Units.val hu

/-- Consecutive raw cyclic Hochschild boundaries compose to zero in every length. -/
theorem rawBoundaryLayer_sq (n : ℕ) (x : RawLayer P (n + 2)) :
    rawBoundaryLayer P n (rawBoundaryLayer P (n + 1) x) = 0 := by
  suffices hmap : rawBoundaryLayer P n ∘ₗ rawBoundaryLayer P (n + 1) = 0 from
    LinearMap.congr_fun hmap x
  refine (rawLayerComplex P (n + 2)).hom_ext fun h q _ hz => ?_
  refine (GComplex.sum_deg_le
    (S := LinearMap.ker (rawBoundaryLayer P n ∘ₗ rawBoundaryLayer P (n + 1)))
    (fun a u hu => ?_)) hz
  refine (barStep_deg_le
    (S := (LinearMap.ker (rawBoundaryLayer P n ∘ₗ rawBoundaryLayer P (n + 1))).comap
      (GComplex.sumIncl (fun a => barT (P.left a) (n + 2) a) a))
    (fun b h₁ q₁ f t hf ht => ?_)) hu
  refine (barStep_deg_le
    (S := ((LinearMap.ker (rawBoundaryLayer P n ∘ₗ rawBoundaryLayer P (n + 1))).comap
      (GComplex.sumIncl (fun a => barT (P.left a) (n + 2) a) a)).comap
      (barGen C (barT (P.left a) (n + 1)) a b f))
    (fun c h₂ q₂ g y hg hy => ?_)) ht
  change rawBoundaryLayer P n (rawBoundaryLayer P (n + 1)
    (rawGen P (n + 1) a b f (barGen C (barT (P.left a) n) b c g y))) = 0
  set t₀ : (barT (P.left a) (n + 1) b).V := barGen C (barT (P.left a) n) b c g y
  have ht₀ : t₀ ∈ (barT (P.left a) (n + 1) b).deg (h₂ + (h - h₁ - h₂)) (q₂ + (q - q₁ - q₂)) :=
    barGen_mem (barT (P.left a) n) b c hg hy rfl rfl
  have hface_t₀ : barFace (P.left a) n b t₀ ∈
      (barT (P.left a) n b).deg (h₂ + (h - h₁ - h₂) + 1) (q₂ + (q - q₁ - q₂)) :=
    barFace_deg (P.left a) n b _ _ t₀ ht₀
  have hcomp_fg : C.compL c b a f g ∈ (C.Hom c a).deg ((h₁ + 1) + (h₂ + 1)) (q₁ + q₂) :=
    C.compL_mem c b a hf hg rfl rfl
  have hryf : rawRightTail P b a n c y f ∈
      (barT (P.left b) n c).deg ((h - h₁ - h₂) + (h₁ + 1)) ((q - q₁ - q₂) + q₁) :=
    rawRightTail_mem P b a n c hy hf rfl rfl
  have hsgn_f : (C.Hom b a).sgn f = (Int.negOnePow (h₁ + 1) : ℤ) • f :=
    (C.Hom b a).sgn_deg (h₁ + 1) q₁ f hf
  -- Expand `(rawNoncyclic + rawCyclic) ∘ (rawNoncyclic + rawCyclic)` into four pieces:
  have hnn : rawNoncyclic P n (rawNoncyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) = 0 :=
    rawNoncyclic_sq P n _
  have hnon_step : rawNoncyclic P (n + 1) (rawGen P (n + 1) a b f t₀) =
      (Int.negOnePow (h₁ + 1) : ℤ) • rawGen P n a c (C.compL c b a f g) y -
        (Int.negOnePow (h₁ + 1) : ℤ) • rawGen P n a b f (barFace (P.left a) n b t₀) := by
    have hbf : barFace (P.left a) (n + 1) a (barGen C (barT (P.left a) (n + 1)) a b f t₀) =
        (Int.negOnePow (h₁ + 1) : ℤ) • barGen C (barT (P.left a) n) a c (C.compL c b a f g) y -
          (Int.negOnePow (h₁ + 1) : ℤ) •
            barGen C (barT (P.left a) n) a b f (barFace (P.left a) n b t₀) := by
      refine (barFaceStep_gen (barT (P.left a) n) (barFace (P.left a) n) a b f t₀).trans ?_
      refine (congrArg (· - barGen C (barT (P.left a) n) a b ((C.Hom b a).sgn f)
        (barFace (P.left a) n b t₀)) (barMulL_gen (barT (P.left a) n) a b c f g y)).trans ?_
      rw [hsgn_f, map_zsmul, LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply,
        map_zsmul, LinearMap.smul_apply]
    exact (rawNoncyclic_gen P (n + 1) a b f t₀).trans
      ((congrArg (GComplex.sumIncl (fun a => barT (P.left a) (n + 1) a) a) hbf).trans
        ((map_sub _ _ _).trans (congrArg₂ (· - ·) (map_zsmul _ _ _) (map_zsmul _ _ _))))
  have hcn : rawCyclic P n (rawNoncyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) =
      -((Int.negOnePow ((h₁ + 1) + ((h₁ + 1) + (h₂ + 1)) * (h - h₁ - h₂)) : ℤ) •
        GComplex.sumIncl (fun d => barT (P.left d) n d) c
          (rawRightTail P c a n c y (C.compL c b a f g))) +
      ((Int.negOnePow ((h₁ + 1) + (h₁ + 1) * (h₂ + (h - h₁ - h₂) + 1)) : ℤ) •
        GComplex.sumIncl (fun d => barT (P.left d) n d) b
          (rawRightTail P b a n b (barFace (P.left a) n b t₀) f)) := by
    rw [hnon_step, map_sub, map_zsmul, map_zsmul,
      rawCyclic_gen, rawCyclic_gen, rawRotate_tmul P n a c hcomp_fg hy,
      rawRotate_tmul P n a b hf hface_t₀, map_zsmul, map_zsmul, smul_neg, smul_neg,
      sub_neg_eq_add, smul_smul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Units.val_mul, ← Int.negOnePow_add]
  have hc1 : rawCyclic P (n + 1) (rawGen P (n + 1) a b f t₀) =
      -((Int.negOnePow ((h₁ + 1) * (h₂ + (h - h₁ - h₂))) : ℤ) •
        rawGen P n b c g (rawRightTail P b a n c y f)) := by
    rw [rawCyclic_gen, rawRotate_tmul P (n + 1) a b hf ht₀, map_zsmul]
    exact congrArg Neg.neg (congrArg ((Int.negOnePow ((h₁ + 1) * (h₂ + (h - h₁ - h₂))) : ℤ) • ·)
      (congrArg (GComplex.sumIncl (fun d => barT (P.left d) (n + 1) d) b)
        (rawRightTail_gen P b a n b c g y f)))
  have hnc : rawNoncyclic P n (rawCyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) =
      -((Int.negOnePow ((h₁ + 1) + (h₁ + 1) * (h₂ + (h - h₁ - h₂) + 1)) : ℤ) •
        GComplex.sumIncl (fun d => barT (P.left d) n d) b
          (rawRightTail P b a n b (barFace (P.left a) n b t₀) f)) := by
    rw [hc1, map_neg, map_zsmul, rawNoncyclic_gen]
    have hrf : barFace (P.left b) n b (barGen C (barT (P.left b) n) b c g
        (rawRightTail P b a n c y f)) =
        rawRightTail P b a n b (barFace (P.left a) n b t₀) f := by
      rw [← rawRightTail_gen P b a n b c g y f, ← rawRightTail_face P b a n b t₀ f]
    rw [hrf, negOnePow_eq_of_even_diff
      ((h₁ + 1) * (h₂ + (h - h₁ - h₂)))
      ((h₁ + 1) + (h₁ + 1) * (h₂ + (h - h₁ - h₂) + 1))
      (-(h₁ + 1)) (by ring)]
  have hcc : rawCyclic P n (rawCyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) =
      (Int.negOnePow ((h₁ + 1) + ((h₁ + 1) + (h₂ + 1)) * (h - h₁ - h₂)) : ℤ) •
        GComplex.sumIncl (fun d => barT (P.left d) n d) c
          (rawRightTail P c a n c y (C.compL c b a f g)) := by
    rw [hc1, map_neg, map_zsmul, rawCyclic_gen, smul_neg, neg_neg,
      rawRotate_tmul P n b c hg hryf, map_zsmul, rawRightTail_comp P c b a n c y f g,
      smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      negOnePow_eq_of_even_diff
        ((h₁ + 1) * (h₂ + (h - h₁ - h₂)) + (h₂ + 1) * (h - h₁ - h₂ + (h₁ + 1)))
        ((h₁ + 1) + ((h₁ + 1) + (h₂ + 1)) * (h - h₁ - h₂))
        ((h₁ + 1) * h₂) (by ring)]
  calc
    rawBoundaryLayer P n (rawBoundaryLayer P (n + 1) (rawGen P (n + 1) a b f t₀))
      = (rawNoncyclic P n (rawNoncyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) +
          rawCyclic P n (rawNoncyclic P (n + 1) (rawGen P (n + 1) a b f t₀))) +
        (rawNoncyclic P n (rawCyclic P (n + 1) (rawGen P (n + 1) a b f t₀)) +
          rawCyclic P n (rawCyclic P (n + 1) (rawGen P (n + 1) a b f t₀))) := by
        simp only [rawBoundaryLayer, LinearMap.add_apply, map_add]
    _ = 0 := by
        rw [hnn, zero_add, hcn, hnc, hcc]
        abel

theorem rawBoundary_incl_zero (x : RawLayer P 0) :
    rawBoundary P (GComplex.sumIncl (rawLayerComplex P) 0 x) = 0 :=
  (congrArg (rawBoundary P)
    (lof_dec_irrel _ instDecidableEqNat 0 x)).trans (DirectSum.toModule_lof k 0 x)

theorem rawBoundary_incl_succ (n : ℕ) (x : RawLayer P (n + 1)) :
    rawBoundary P (GComplex.sumIncl (rawLayerComplex P) (n + 1) x) =
      GComplex.sumIncl (rawLayerComplex P) n (rawBoundaryLayer P n x) :=
  (congrArg (rawBoundary P)
    (lof_dec_irrel _ instDecidableEqNat (n + 1) x)).trans (DirectSum.toModule_lof k (n + 1) x)

/-- The raw cyclic boundary squares to zero on the direct-sum realization. -/
theorem rawBoundary_sq : rawBoundary P ∘ₗ rawBoundary P = 0 := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | _ | n
  · simp only [LinearMap.comp_apply, rawBoundary_incl_zero, map_zero, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, rawBoundary_incl_succ, rawBoundary_incl_zero,
      LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, rawBoundary_incl_succ, rawBoundaryLayer_sq, map_zero,
      LinearMap.zero_apply]

/-- The raw cyclic boundary anticommutes with the internal differential on all lengths. -/
theorem rawBoundary_anti :
    (rawInternalComplex P).d ∘ₗ rawBoundary P =
      -(rawBoundary P ∘ₗ (rawInternalComplex P).d) := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | n
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, GComplex.sum_d_incl,
      rawBoundary_incl_zero, map_zero, neg_zero]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, GComplex.sum_d_incl,
      rawBoundary_incl_succ, rawBoundaryLayer_anti, map_neg]

/-- The raw total differential squares to zero. -/
theorem rawTotal_sq :
    ((rawInternalComplex P).d + rawBoundary P) ∘ₗ
      ((rawInternalComplex P).d + rawBoundary P) = 0 := by
  refine GComplex.sum_ext fun n x => ?_
  rcases n with _ | _ | n
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawBoundary_incl_zero, add_zero, GComplex.d_d, map_zero, LinearMap.zero_apply]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawBoundary_incl_zero, rawBoundary_incl_succ, map_add, add_zero, GComplex.d_d, map_zero,
      LinearMap.zero_apply, rawBoundaryLayer_anti, map_neg, zero_add, add_neg_cancel]
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, GComplex.sum_d_incl,
      rawBoundary_incl_succ, map_add, GComplex.d_d, map_zero, LinearMap.zero_apply,
      rawBoundaryLayer_anti, rawBoundaryLayer_sq, map_neg, zero_add, add_zero, add_neg_cancel]

/-- The raw cyclic boundary has bidegree `(1, 0)` on the direct-sum realization. -/
theorem rawBoundary_mem {h q : ℤ} {x : RawChains P}
    (hx : x ∈ (rawInternalComplex P).deg h q) :
    rawBoundary P x ∈ (rawInternalComplex P).deg (h + 1) q := by
  refine GComplex.sum_deg_le (A := rawLayerComplex P)
    (S := ((rawInternalComplex P).deg (h + 1) q).comap (rawBoundary P))
    (fun n y hy => ?_) hx
  change rawBoundary P (GComplex.sumIncl (rawLayerComplex P) n y) ∈
    (rawInternalComplex P).deg (h + 1) q
  rcases n with _ | n
  · rw [rawBoundary_incl_zero]
    exact zero_mem _
  · rw [rawBoundary_incl_succ]
    exact GComplex.sumIncl_mem (rawLayerComplex P) n (rawBoundaryLayer_mem P n hy)

/-- The unnormalized cyclic Hochschild complex of `C` with coefficients in `P`. -/
def rawComplex : GComplex k where
  V := RawChains P
  deg := (rawInternalComplex P).deg
  d := (rawInternalComplex P).d + rawBoundary P
  sgn := (rawInternalComplex P).sgn
  isInternal := (rawInternalComplex P).isInternal
  d_sq := rawTotal_sq P
  d_deg h q _ hx := add_mem ((rawInternalComplex P).d_deg h q _ hx) (rawBoundary_mem P hx)
  sgn_deg := (rawInternalComplex P).sgn_deg

end ExoticS4.Strict.Trace
