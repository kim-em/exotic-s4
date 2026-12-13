/-
Local nilpotence of the adjoint action of a commuting product (Paper X, Section 13.1,
X l.8060–8077; blueprint/notes-D-sec11-15.md §C.6 item 6).
-/
module

public import ExoticS4.Lib.Algebra.Commutator
public import ExoticS4.Lib.Algebra.Toolkit
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Locally nilpotent adjoint of a commuting product

Section 13.1 of Paper X (X l.8060–8077) uses that adjoints of the seam factors `b_{i,j}` are
locally nilpotent on cohomology and concludes that the adjoint of their product
`u_j = ∏ b_{i,j} / ∏ t_{e,j}` is locally nilpotent. This file proves the purely algebraic core of
that step for a not necessarily commutative ring `R`.

For `x : R`, `adEnd R x` is the `ℤ`-linear endomorphism `y ↦ x * y - y * x`; it agrees with the
pointwise `ad x` of `Commutator.lean`. Only `ℤ`-linearity is needed, so the statement applies
to arbitrary noncommutative rings.

## Main results

* `adEnd_mul`: `adEnd (v * w) = adL v ∘ adEnd w + adR w ∘ adEnd v`.
* `adEnd_commute`: `u * v = v * u` implies `Commute (adEnd u) (adEnd v)`.
* `adEnd_mul_locallyNilpotent`: if `u * v = v * u` and `adEnd u` and `adEnd v` kill every
  element of `R` after some power (depending on the element), then so does `adEnd (u * v)`.
* `adEnd_list_prod_locallyNilpotent`: the same for the product of a pairwise-commuting list.
  This is the form used for the finite product of seam factors `u_j` in Paper X l.8060–8077.
-/

@[expose] public section

namespace ExoticS4

section AdLocallyNilpotent

variable {R : Type*} [Ring R]

/-- Left multiplication by `x` as a `ℤ`-linear endomorphism of `R`. -/
def adL (x : R) : R →ₗ[ℤ] R :=
  (AddMonoidHom.mulLeft x).toIntLinearMap

/-- Right multiplication by `x` as a `ℤ`-linear endomorphism of `R`. -/
def adR (x : R) : R →ₗ[ℤ] R :=
  (AddMonoidHom.mulRight x).toIntLinearMap

@[simp] theorem adL_apply (x y : R) : adL x y = x * y := rfl
@[simp] theorem adR_apply (x y : R) : adR x y = y * x := rfl

theorem adL_mul (x y : R) : adL (R := R) (x * y) = (adL x).comp (adL y) := by
  ext z; simp [adL, mul_assoc]

theorem adR_mul (x y : R) : adR (R := R) (x * y) = (adR y).comp (adR x) := by
  ext z; simp [adR, mul_assoc]

/-- Left and right multiplication commute. -/
theorem adL_adR_commute (x y : R) : Commute (adL (R := R) x) (adR (R := R) y) := by
  ext z; simp [adL, adR, mul_assoc]

/-- `adL` of a commuting product commutes. -/
theorem adL_commute {u v : R} (h : u * v = v * u) :
    Commute (adL (R := R) u) (adL (R := R) v) := by
  ext y
  simp only [mul_apply_eq_comp, adL_apply]
  rw [← mul_assoc, ← mul_assoc, h]

/-- `adR` of a commuting product commutes. -/
theorem adR_commute {u v : R} (h : u * v = v * u) :
    Commute (adR (R := R) u) (adR (R := R) v) := by
  ext y
  simp only [mul_apply_eq_comp, adR_apply]
  rw [mul_assoc, mul_assoc, h]

/-- The adjoint endomorphism `ad x = L x - R x`. -/
def adEnd (x : R) : R →ₗ[ℤ] R := adL x - adR x

@[simp] theorem adEnd_apply (x y : R) : adEnd (R := R) x y = x * y - y * x := by
  simp [adEnd, adL, adR]

/-- `adEnd x` agrees with the pointwise `ad x` of `Commutator.lean`. -/
theorem adEnd_eq_ad (x y : R) : adEnd (R := R) x y = ad x y := rfl

/-- The adjoint of a product splits over the adjoints of the factors:
`adEnd (v * w) = adL v * adEnd w + adR w * adEnd v` (operator multiplication is composition).
Paper X, §13.1, X l.8060–8077. -/
theorem adEnd_mul (v w : R) :
    adEnd (R := R) (v * w) = adL v * adEnd w + adR w * adEnd v := by
  ext y
  simp only [mul_apply_eq_comp, adEnd_apply, adL_apply, adR_apply, LinearMap.add_apply]
  noncomm_ring

/-- `adL x` and `adEnd x` commute. -/
theorem adL_adEnd_commute' (x : R) :
    Commute (adL (R := R) x) (adEnd (R := R) x) := by
  have h1 : Commute (adL (R := R) x) (adL (R := R) x) := Commute.refl _
  have h2 : Commute (adL (R := R) x) (adR (R := R) x) := adL_adR_commute x x
  exact h1.sub_right h2

/-- `adR x` and `adEnd x` commute. -/
theorem adR_adEnd_commute' (x : R) :
    Commute (adR (R := R) x) (adEnd (R := R) x) := by
  have h1 : Commute (adR (R := R) x) (adL (R := R) x) := by
    rw [Commute.symm_iff]
    exact adL_adR_commute x x
  have h2 : Commute (adR (R := R) x) (adR (R := R) x) := Commute.refl _
  exact h1.sub_right h2

/-- `adL u` and `adEnd v` commute when `u * v = v * u`. -/
theorem adL_adEnd_commute_of_commute {u v : R} (h : u * v = v * u) :
    Commute (adL (R := R) u) (adEnd (R := R) v) := by
  have h1 : Commute (adL (R := R) u) (adL (R := R) v) := adL_commute h
  have h2 : Commute (adL (R := R) u) (adR (R := R) v) := adL_adR_commute u v
  exact h1.sub_right h2

/-- `adR v` and `adEnd u` commute when `u * v = v * u`. -/
theorem adR_adEnd_commute_of_commute {u v : R} (h : u * v = v * u) :
    Commute (adR (R := R) v) (adEnd (R := R) u) := by
  have h1 : Commute (adR (R := R) v) (adL (R := R) u) := by
    rw [Commute.symm_iff]
    exact adL_adR_commute u v
  have h2 : Commute (adR (R := R) v) (adR (R := R) u) := adR_commute h.symm
  exact h1.sub_right h2

/-- If `u * v = v * u`, then `adEnd u` and `adEnd v` commute. -/
theorem adEnd_commute {u v : R} (h : u * v = v * u) :
    Commute (adEnd (R := R) u) (adEnd (R := R) v) := by
  have hL : Commute (adL (R := R) u) (adEnd (R := R) v) := adL_adEnd_commute_of_commute h
  have hR : Commute (adR (R := R) u) (adEnd (R := R) v) := by
    have h1 : Commute (adR (R := R) u) (adL (R := R) v) := by
      rw [Commute.symm_iff]
      exact adL_adR_commute v u
    have h2 : Commute (adR (R := R) u) (adR (R := R) v) := adR_commute h
    exact h1.sub_right h2
  change Commute (adL (R := R) u - adR (R := R) u) (adEnd (R := R) v)
  exact hL.sub_left hR

/-- The two summands of `adEnd (u * v)` commute when `u * v = v * u`.
This is the commutation input to `locallyNilpotent_add` in the product theorem below. -/
theorem adFactor_commute {u v : R} (h : u * v = v * u) :
    Commute (adL (R := R) u * adEnd (R := R) v) (adR (R := R) v * adEnd (R := R) u) := by
  -- First component of the first factor commutes with the whole second factor.
  have h1 : Commute (adL (R := R) u) (adR (R := R) v) := adL_adR_commute u v
  have h2 : Commute (adL (R := R) u) (adEnd (R := R) u) := (adL_adEnd_commute' u)
  have hFirst : Commute (adL (R := R) u) (adR (R := R) v * adEnd (R := R) u) :=
    h1.mul_right h2
  -- Second component of the first factor commutes with the whole second factor.
  have h3 : Commute (adEnd (R := R) v) (adR (R := R) v) := (adR_adEnd_commute' v).symm
  have h4 : Commute (adEnd (R := R) v) (adEnd (R := R) u) := (adEnd_commute h).symm
  have hSecond : Commute (adEnd (R := R) v) (adR (R := R) v * adEnd (R := R) u) :=
    h3.mul_right h4
  exact hFirst.mul_left hSecond

/-- If `u * v = v * u` and `adEnd u`, `adEnd v` kill every element after some power, so does
`adEnd (u * v)`. This is the algebraic core of the Paper X, §13.1, l.8060–8077 seam-factor step. -/
theorem adEnd_mul_locallyNilpotent {u v : R} (h : u * v = v * u)
    (hu : ∀ y : R, ∃ n : ℕ, (adEnd (R := R) u ^ n) y = 0)
    (hv : ∀ y : R, ∃ n : ℕ, (adEnd (R := R) v ^ n) y = 0)
    (y : R) : ∃ n : ℕ, (adEnd (R := R) (u * v) ^ n) y = 0 := by
  have hA : ∀ x : R, ∃ n : ℕ, ((adL (R := R) u * adEnd (R := R) v) ^ n) x = 0 :=
    fun x => locallyNilpotent_mul_of_commute_right (adL_adEnd_commute_of_commute h) hv x
  have hB : ∀ x : R, ∃ n : ℕ, ((adR (R := R) v * adEnd (R := R) u) ^ n) x = 0 := by
    intro x
    have hcomm : Commute (adR (R := R) v) (adEnd (R := R) u) :=
      adR_adEnd_commute_of_commute h
    exact locallyNilpotent_mul_of_commute_right hcomm hu x
  have key := locallyNilpotent_add (adL (R := R) u * adEnd (R := R) v)
    (adR (R := R) v * adEnd (R := R) u) (adFactor_commute h) hA hB
  have heq : adL (R := R) u * adEnd (R := R) v + adR (R := R) v * adEnd (R := R) u =
      adEnd (R := R) (u * v) := (adEnd_mul u v).symm
  rw [heq] at key
  exact key y


/-- `adEnd 1 = 0`. -/
theorem adEnd_one : adEnd (R := R) 1 = 0 := by
  ext y
  simp [adEnd_apply]

/-- If `c` commutes with every member of a list, it commutes with the product of the list. -/
theorem mul_list_prod_eq_list_prod_mul_of_forall_mem {c : R} {l : List R}
    (h : ∀ b ∈ l, c * b = b * c) : c * l.prod = l.prod * c := by
  induction l with
  | nil => simp
  | cons b s ih =>
      have hb : c * b = b * c := h b (by simp)
      have hs : ∀ d ∈ s, c * d = d * c := fun d hd => h d (by simp [hd])
      calc c * (b * s.prod) = (c * b) * s.prod := by rw [mul_assoc]
        _ = (b * c) * s.prod := by rw [hb]
        _ = b * (c * s.prod) := by rw [mul_assoc]
        _ = b * (s.prod * c) := by rw [ih hs]
        _ = (b * s.prod) * c := by rw [mul_assoc]

/-- The adjoint of the product of a pairwise-commuting list is pointwise locally nilpotent if
each factor's adjoint is. This is the finite-product form of the Paper X,
§13.1, l.8060–8077 seam-factor step (`u_j = ∏ b_{i,j} / ∏ t_{e,j}`). -/
theorem adEnd_list_prod_locallyNilpotent {l : List R}
    (h : l.Pairwise (fun a b => a * b = b * a))
    (hloc : ∀ a ∈ l, ∀ y : R, ∃ n : ℕ, (adEnd (R := R) a ^ n) y = 0)
    (y : R) : ∃ n : ℕ, (adEnd (R := R) l.prod ^ n) y = 0 := by
  induction l generalizing y with
  | nil =>
      refine ⟨1, ?_⟩
      simp [List.prod_nil, adEnd_one]
  | cons a t ih =>
      rw [List.pairwise_cons] at h
      have ht : ∀ b ∈ t, a * b = b * a := h.1
      have htail : t.Pairwise (fun a b => a * b = b * a) := h.2
      have hloc_head : ∀ z : R, ∃ n : ℕ, (adEnd (R := R) a ^ n) z = 0 :=
        fun z => hloc a (by simp) z
      have hloc_tail : ∀ b ∈ t, ∀ z : R, ∃ n : ℕ, (adEnd (R := R) b ^ n) z = 0 :=
        fun b hb => hloc b (by simp [hb])
      have hcomm : a * t.prod = t.prod * a := mul_list_prod_eq_list_prod_mul_of_forall_mem ht
      have htail_ln : ∀ z : R, ∃ n : ℕ, (adEnd (R := R) t.prod ^ n) z = 0 :=
        fun z => ih htail hloc_tail z
      exact adEnd_mul_locallyNilpotent hcomm hloc_head htail_ln y

end AdLocallyNilpotent

end ExoticS4

