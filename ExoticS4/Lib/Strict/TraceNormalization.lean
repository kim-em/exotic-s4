/-
Projection to scalar-identity normalized strict cyclic tensors, Route S K.9.
F l.214-217; X l.253-256, 5860-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceBoundary

/-!
# The raw-to-normalized cyclic tensor projection

Every bar slot is projected modulo scalar object identities. These projections
are surjective over any commutative ring; no splitting of the identity submodule
is chosen. The raw boundary can therefore be evaluated in normalized chains.

This file proves surjectivity of the slotwise projection and the leading-identity
cancellation `normalizeLayer_boundary_leading_id`; full descent of the cyclic
boundary to normalized chains, total square-zero, and `Trace.complex` are proved
in `TraceComplex` and `TraceMap`.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Strict.Trace
open TensorProduct DirectSum DGCat
variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

/-- Project every actual bar arrow to its scalar-identity quotient. -/
def normalizeTail (a : C.Obj) : (n : ℕ) → (c : C.Obj) →
    (barT (P.left a) n c).V →ₗ[k] Tail P a n c
  | 0, _ => LinearMap.id
  | n + 1, c => DirectSum.lmap fun b =>
      TensorProduct.map (reduce C b c) (normalizeTail a n b)

/-- Projection from a raw cyclic layer to the existing normalized layer. -/
def normalizeLayer (n : ℕ) : RawLayer P n →ₗ[k] Layer P n :=
  DirectSum.lmap fun a => normalizeTail P a n a

/-- The full raw-to-normalized direct-sum projection. -/
def normalize : RawChains P →ₗ[k] Chains P :=
  DirectSum.lmap fun n => normalizeLayer P n

/-- Normalization of an open tail is onto over any commutative ring. -/
theorem normalizeTail_surjective (a : C.Obj) (n : ℕ) (c : C.Obj) :
    Function.Surjective (normalizeTail P a n c) := by
  induction n generalizing c with
  | zero => exact Function.surjective_id
  | succ n ih => exact (DirectSum.lmap_surjective
      (fun b => TensorProduct.map (reduce C b c) (normalizeTail P a n b))).2 fun b =>
      TensorProduct.map_surjective (identities C b c).mkQ_surjective (ih b)

/-- Every normalized cyclic layer is represented by raw tensors. -/
theorem normalizeLayer_surjective (n : ℕ) : Function.Surjective (normalizeLayer P n) :=
  (DirectSum.lmap_surjective (fun a => normalizeTail P a n a)).2
    fun a => normalizeTail_surjective P a n a

/-- Every normalized chain has an unnormalized representative. -/
theorem normalize_surjective : Function.Surjective (normalize P) :=
  (DirectSum.lmap_surjective (fun n => normalizeLayer P n)).2
    fun n => normalizeLayer_surjective P n

open Classical in
/-- Projection preserves the actual arrow-prepending operation. -/
theorem normalizeTail_gen (a : C.Obj) (n : ℕ) (b c : C.Obj)
    (f : (C.Hom b c).V) (x : (barT (P.left a) n b).V) :
    normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f x) =
      prepend P a n b c f (normalizeTail P a n b x) :=
  DirectSum.lmap_lof
    (fun b => TensorProduct.map (reduce C b c) (normalizeTail P a n b)) b (f ⊗ₜ x)

open Classical in
/-- Projection on every positive-length raw cyclic generator. -/
theorem normalizeLayer_rawGen (n : ℕ) (a b : C.Obj) (f : (C.Hom b a).V)
    (x : (barT (P.left a) n b).V) :
    normalizeLayer P (n + 1) (rawGen P n a b f x) =
      DirectSum.lof k C.Obj (fun a => Tail P a (n + 1) a) a
        (prepend P a n b a f (normalizeTail P a n b x)) :=
  (DirectSum.lmap_lof (fun a => normalizeTail P a (n + 1) a) a
    (barGen C (barT (P.left a) n) a b f x)).trans
    (congrArg (DirectSum.lof k C.Obj (fun a => Tail P a (n + 1) a) a)
      (normalizeTail_gen P a n b a f x))

open Classical in
/-- A scalar identity bar slot is killed, without imposing a coefficient relation. -/
theorem normalizeLayer_rawGen_id (n : ℕ) (a : C.Obj)
    (x : (barT (P.left a) n a).V) :
    normalizeLayer P (n + 1) (rawGen P n a a (C.id a) x) = 0 :=
  (normalizeLayer_rawGen P n a a (C.id a) x).trans
    ((congrArg (DirectSum.lof k C.Obj (fun a => Tail P a (n + 1) a) a)
      (prepend_id P a n a (normalizeTail P a n a x))).trans (map_zero _))

/-- Evaluate the actual raw cyclic boundary in normalized tensor chains.
Its domain is raw chains: independence of the representative remains to prove. -/
def rawBoundaryToNormalized : RawChains P →ₗ[k] Chains P :=
  normalize P ∘ₗ rawBoundary P

open Classical in
/-- Projection on a fixed cyclic-base summand. -/
theorem normalizeLayer_incl (n : ℕ) (a : C.Obj) (x : (barT (P.left a) n a).V) :
    normalizeLayer P n (GComplex.sumIncl (fun a => barT (P.left a) n a) a x) =
      DirectSum.lof k C.Obj (fun a => Tail P a n a) a (normalizeTail P a n a x) :=
  DirectSum.lmap_lof (fun a => normalizeTail P a n a) a x

/-- After normalization the noncyclic leading-identity face is the original tail. -/
theorem normalizeTail_face_id (a : C.Obj) : ∀ (n : ℕ) (c : C.Obj)
    (x : (barT (P.left a) n c).V),
    normalizeTail P a n c
      (barFace (P.left a) n c (barGen C (barT (P.left a) n) c c (C.id c) x)) =
        normalizeTail P a n c x
  | 0, c, x =>
    (congrArg (normalizeTail P a 0 c)
      (barFaceZero_gen (P.left a) c c (C.id c) x)).trans ((P.left a).id_actL c x)
  | n + 1, c, x =>
    (congrArg (normalizeTail P a (n + 1) c)
      (barFace_identity_succ (P.left a) n c x)).trans
      ((map_sub (normalizeTail P a (n + 1) c) _ _).trans
        ((congrArg₂ (· - ·) rfl
          ((normalizeTail_gen P a n c c (C.id c) (barFace (P.left a) n c x)).trans
            (prepend_id P a n c
              (normalizeTail P a n c (barFace (P.left a) n c x))))).trans (sub_zero _)))

/-- Cancellation of the full normalized face sum when the leading bar is an identity.
This proves a genuine normalization case, not descent for identities in arbitrary slots. -/
theorem normalizeLayer_boundary_leading_id (n : ℕ) (a : C.Obj)
    (x : (barT (P.left a) n a).V) :
    normalizeLayer P n (rawBoundaryLayer P n (rawGen P n a a (C.id a) x)) = 0 := by
  change normalizeLayer P n
    (rawNoncyclic P n (rawGen P n a a (C.id a) x) +
      rawCyclic P n (rawGen P n a a (C.id a) x)) = 0
  rw [map_add, rawNoncyclic_gen, rawCyclic_gen, rawRotate_id, map_neg,
    normalizeLayer_incl, normalizeLayer_incl, normalizeTail_face_id, add_neg_cancel]

end ExoticS4.Strict.Trace
