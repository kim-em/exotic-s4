/-
Internal differentials on reduced dg bar letters, Route S K.9.
F l.214-217; X l.253-256, 5860-5864.
-/
module

public import ExoticS4.Lib.Strict.TraceModules

/-!
# Internal differentials survive normalization

Scalar object identities are closed and even. Thus both the internal differential
and parity descend to a reduced bar slot. This is separate from the cyclic bar
boundary, whose multiplication faces only descend after cancellation.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum

variable {k : Type} [CommRing k] (C : DGCat k)

/-- The differential kills the scalar identity submodule. -/
theorem identities_le_ker_d (a b : C.Obj) :
    identities C a b ≤ LinearMap.ker (C.Hom a b).d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨rfl, rfl⟩
  exact C.id_closed a

/-- Parity fixes the scalar identity submodule pointwise. -/
theorem identities_le_fixed (a b : C.Obj) :
    identities C a b ≤ LinearMap.eqLocus (C.Hom a b).sgn LinearMap.id := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨rfl, rfl⟩
  exact C.sgn_id a

/-- The differential on a reduced dg bar letter, before suspension. -/
def reducedD (a b : C.Obj) : Reduced C a b →ₗ[k] Reduced C a b :=
  (identities C a b).mapQ (identities C a b) (C.Hom a b).d
    (fun x hx => show (C.Hom a b).d x ∈ identities C a b from
      (identities_le_ker_d C a b hx).symm ▸ zero_mem _)

/-- The parity on a reduced dg bar letter, before suspension. -/
def reducedParity (a b : C.Obj) : Reduced C a b →ₗ[k] Reduced C a b :=
  (identities C a b).mapQ (identities C a b) (C.Hom a b).sgn
    (fun x hx => show (C.Hom a b).sgn x ∈ identities C a b from
      (show (C.Hom a b).sgn x = x from identities_le_fixed C a b hx).symm ▸ hx)

/-- Reduction commutes with the actual internal differential. -/
@[simp] theorem reducedD_reduce (a b : C.Obj) (f : (C.Hom a b).V) :
    reducedD C a b (reduce C a b f) = reduce C a b ((C.Hom a b).d f) := rfl

/-- Reduction commutes with the actual parity operator. -/
@[simp] theorem reducedParity_reduce (a b : C.Obj) (f : (C.Hom a b).V) :
    reducedParity C a b (reduce C a b f) = reduce C a b ((C.Hom a b).sgn f) := rfl

/-- The reduced internal differential squares to zero. -/
theorem reducedD_sq (a b : C.Obj) (x : Reduced C a b) :
    reducedD C a b (reducedD C a b x) = 0 := by
  rcases (identities C a b).mkQ_surjective x with ⟨f, rfl⟩
  exact (congrArg (reduce C a b) ((C.Hom a b).d_d f)).trans (map_zero _)

/-- Reduced parity is still an involution. -/
theorem reducedParity_sq (a b : C.Obj) (x : Reduced C a b) :
    reducedParity C a b (reducedParity C a b x) = x :=
  Submodule.Quotient.induction_on _ x fun f =>
    congrArg (reduce C a b) ((C.Hom a b).sgn_sgn f)

/-- The internal differential is odd after reduction. -/
theorem reducedD_parity (a b : C.Obj) (x : Reduced C a b) :
    reducedD C a b (reducedParity C a b x) =
      -reducedParity C a b (reducedD C a b x) :=
  Submodule.Quotient.induction_on _ x fun f =>
    (congrArg (reduce C a b) ((C.Hom a b).d_sgn f)).trans (map_neg _ _)

section TensorInternal

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The tensor internal differential with an explicitly supplied left parity. -/
def tensorInternal (d s : V →ₗ[k] V) (δ : W →ₗ[k] W) :
    V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map d LinearMap.id + TensorProduct.map s δ

/-- Oddness of the left differential is exactly the tensor square-zero cancellation. -/
theorem tensorInternal_sq (d s : V →ₗ[k] V) (δ : W →ₗ[k] W)
    (hd : ∀ x, d (d x) = 0) (hs : ∀ x, d (s x) = -s (d x))
    (hδ : ∀ y, δ (δ y) = 0) :
    (tensorInternal d s δ).comp (tensorInternal d s δ) = 0 := by
  refine TensorProduct.ext' fun x y => ?_
  simp [tensorInternal, LinearMap.comp_apply, map_add, hd, hs, hδ, TensorProduct.neg_tmul]

end TensorInternal

/-- Suspending a reduced letter negates both differential and parity. -/
theorem shiftedReducedD_sq (a b : C.Obj) (x : Reduced C a b) :
    (-reducedD C a b) ((-reducedD C a b) x) = 0 := by
  simp only [LinearMap.neg_apply, map_neg, neg_neg, reducedD_sq]

/-- The shifted differential remains odd for the shifted parity. -/
theorem shiftedReducedD_parity (a b : C.Obj) (x : Reduced C a b) :
    (-reducedD C a b) ((-reducedParity C a b) x) =
      -(-reducedParity C a b) ((-reducedD C a b) x) := by
  simpa only [LinearMap.neg_apply, map_neg, neg_neg] using reducedD_parity C a b x

variable {C} (P : Bimodule C C)

/-- Internal differential on a normalized bar tail. Every bar letter is suspended,
so its differential and its parity both acquire a minus sign (F l.214-217). -/
def tailD (a : C.Obj) : (n : ℕ) → (c : C.Obj) → Tail P a n c →ₗ[k] Tail P a n c
  | 0, c => (P.obj a c).d
  | n + 1, c => DirectSum.lmap fun b =>
      tensorInternal (-reducedD C b c) (-reducedParity C b c) (tailD a n b)

set_option backward.isDefEq.respectTransparency false in
/-- The internal differential squares to zero on every normalized tensor word. -/
theorem tailD_sq (a : C.Obj) (n : ℕ) (c : C.Obj) :
    ∀ x : Tail P a n c, tailD P a n c (tailD P a n c x) = 0 := by
  induction n generalizing c with
  | zero => exact (P.obj a c).d_d
  | succ n ih =>
    exact fun x => DFinsupp.ext fun b =>
      LinearMap.congr_fun
        (tensorInternal_sq (-reducedD C b c) (-reducedParity C b c) (tailD P a n b)
          (shiftedReducedD_sq C b c) (shiftedReducedD_parity C b c) (ih b))
          ((show ⨁ b : C.Obj, Reduced C b c ⊗[k] Tail P a n b from x) b)

/-- The internal differential on the direct-sum normalized tensor module.
The cyclic multiplication/action boundary is not included in this operator. -/
def internalD : Chains P →ₗ[k] Chains P :=
  DirectSum.lmap fun n => DirectSum.lmap fun a => tailD P a n a

/-- The internal part is square-zero in all lengths and both coefficient variables. -/
theorem internalD_sq (x : Chains P) : internalD P (internalD P x) = 0 :=
  DFinsupp.ext fun n => DFinsupp.ext fun a => tailD_sq P a n a (x n a)

end ExoticS4.Strict.Trace
