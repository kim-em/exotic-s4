import Mathlib

/-!
# The Frobenius algebra of the planar functor

The engine of `blueprint/spikes/X-page-first-extensions.md` (Section 2,
`scripts/four_holed_surfaces.py`) reads the surface category `BN(F)` of the four-holed sphere
through the planar functor `Ψ : BN(F) → Vect` induced by an embedding of `F` in the
two-sphere: a circle goes to `W = K[X]/(X²)` and a pair of pants to the multiplication or the
comultiplication. This file contains the algebra on that side.

* `Frob.mul`, `Frob.comul`, `Frob.dot`: the structure maps of `W`, in the basis `1`, `X`.
* `Frob.mul_comul`: `γ → a b → γ` is `2 · dot_γ`.
* `Frob.comul_mul`: `a b → γ → a b` is `dot_a + dot_b`.
* `Frob.Harm K n`: the tensors of `W^{⊗ n}` killed by the caps between adjacent factors, the
  value of `Ψ` on the simple label of highest weight `n` on a family of `n` parallel curves.
* `Frob.harmEquiv`, `Frob.finrank_harm`: a harmonic tensor is determined by its coefficients
  at the `n + 1` words `X … X 1 … 1`, which are arbitrary, so `dim Harm_n = n + 1`. In the
  script this is the assertion `H.shape[1] == k + 1` of `harm`.

These are statements about the image of `Ψ`. That `Ψ` is injective on the Hom spaces of
`BN(F)` used in the note is its hypothesis (H6) and is not addressed here.
-/

namespace ExoticS4.PageTrace.Frob

variable (K : Type) [CommRing K]

/-- `W = K[X]/(X²)` with the basis `1` (`false`) and `X` (`true`). -/
abbrev W : Type := Bool → K

/-- `W ⊗ W` with the basis of pairs. -/
abbrev W2 : Type := Bool × Bool → K

/-- The multiplication of `W`: the pair of pants from two circles to one. -/
def mul : W2 K →ₗ[K] W K where
  toFun f x := if x then f (false, true) + f (true, false) else f (false, false)
  map_add' f g := by funext x; cases x <;> simp [add_add_add_comm]
  map_smul' c f := by funext x; cases x <;> simp [mul_add]

/-- The comultiplication of `W`: the pair of pants from one circle to two,
`1 ↦ 1 ⊗ X + X ⊗ 1`, `X ↦ X ⊗ X`. -/
def comul : W K →ₗ[K] W2 K where
  toFun g p := if p.1 && p.2 then g true else if p.1 || p.2 then g false else 0
  map_add' f g := by funext ⟨a, b⟩; cases a <;> cases b <;> simp
  map_smul' c f := by funext ⟨a, b⟩; cases a <;> cases b <;> simp

/-- The dot on a circle: multiplication by `X`. -/
def dot : W K →ₗ[K] W K where
  toFun g x := if x then g false else 0
  map_add' f g := by funext x; cases x <;> simp
  map_smul' c f := by funext x; cases x <;> simp

/-- The dot on the first of two circles. -/
def dotL : W2 K →ₗ[K] W2 K where
  toFun f p := if p.1 then f (false, p.2) else 0
  map_add' f g := by funext ⟨a, b⟩; cases a <;> simp
  map_smul' c f := by funext ⟨a, b⟩; cases a <;> simp

/-- The dot on the second of two circles. -/
def dotR : W2 K →ₗ[K] W2 K where
  toFun f p := if p.2 then f (p.1, false) else 0
  map_add' f g := by funext ⟨a, b⟩; cases b <;> simp
  map_smul' c f := by funext ⟨a, b⟩; cases b <;> simp

variable {K}

/-- **`γ → a b → γ` is twice the dot.** Two pairs of pants glued along both peripheral cuffs
are an annulus with a handle. -/
theorem mul_comul : mul K ∘ₗ comul K = (2 : K) • dot K :=
  LinearMap.ext fun g => funext fun x => by cases x <;> simp [mul, comul, dot, two_mul]

/-- **`a b → γ → a b` is the sum of the two dots.** Two pairs of pants glued along the
essential cuff are two annuli joined by a tube, which is cut by the neck relation. -/
theorem comul_mul : comul K ∘ₗ mul K = dotL K + dotR K :=
  LinearMap.ext fun f => funext fun ⟨a, b⟩ => by
    cases a <;> cases b <;> simp [mul, comul, dotL, dotR, add_comm]

theorem mul_comul_apply (g : W K) : mul K (comul K g) = (2 : K) • dot K g :=
  LinearMap.congr_fun mul_comul g

theorem comul_mul_apply (f : W2 K) : comul K (mul K f) = dotL K f + dotR K f :=
  LinearMap.congr_fun comul_mul f

/-- Two dots on a circle are zero. -/
theorem dot_dot : dot K ∘ₗ dot K = 0 :=
  LinearMap.ext fun g => funext fun x => by cases x <;> simp [dot]

/-- A dot slides across a pair of pants. -/
theorem dot_mul : dot K ∘ₗ mul K = mul K ∘ₗ dotL K :=
  LinearMap.ext fun f => funext fun x => by cases x <;> simp [mul, dot, dotL]

theorem mul_dotL_eq_mul_dotR : mul K ∘ₗ dotL K = mul K ∘ₗ dotR K :=
  LinearMap.ext fun f => funext fun x => by cases x <;> simp [mul, dotL, dotR]

theorem comul_dot : comul K ∘ₗ dot K = dotL K ∘ₗ comul K :=
  LinearMap.ext fun g => funext fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [comul, dot, dotL]

theorem dotL_comul_eq_dotR_comul : dotL K ∘ₗ comul K = dotR K ∘ₗ comul K :=
  LinearMap.ext fun g => funext fun ⟨a, b⟩ => by cases a <;> cases b <;> simp [comul, dotL, dotR]

theorem dot_ne_zero [Nontrivial K] : dot K ≠ 0 := fun h => by
  have := congrFun (LinearMap.congr_fun h (fun _ => 1)) true
  simp [dot] at this

/-- The comultiplication is injective. -/
theorem comul_injective : Function.Injective (comul K) := fun f g h => by
  funext x
  cases x
  · simpa [comul] using congrFun h (false, true)
  · simpa [comul] using congrFun h (true, true)

/-! ### Harmonic tensors -/

section Harm

variable (K)

/-- **The simple label of highest weight `n`**: the tensors of `W^{⊗ n}` killed by the caps
between adjacent factors, where the cap is the pairing `⟨1, X⟩ = ⟨X, 1⟩ = 1`,
`⟨1, 1⟩ = ⟨X, X⟩ = 0`. A tensor is a function on words `w : Fin n → Bool`, and the cap at
the positions `i, i + 1` evaluates to the sum of the two coefficients at the words that have
`1, X` and `X, 1` there. This is the image of the Jones–Wenzl projector of the
Temperley–Lieb algebra at loop value `2`. -/
def Harm (n : ℕ) : Submodule K ((Fin n → Bool) → K) where
  carrier := {c | ∀ i j : Fin n, j.val = i.val + 1 → ∀ w : Fin n → Bool, w i ≠ w j →
    c (w ∘ Equiv.swap i j) + c w = 0}
  add_mem' {a b} ha hb i j h w hw := by
    simp only [Pi.add_apply]
    linear_combination ha i j h w hw + hb i j h w hw
  zero_mem' i j h w hw := by simp
  smul_mem' r c hc i j h w hw := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination r * hc i j h w hw

variable {K} {n : ℕ}

/-- The sign of a word: `-1` to the sum of the positions of its letters `X`. -/
def wordSign (K : Type) [CommRing K] (w : Fin n → Bool) : K :=
  ∏ i, if w i then (-1) ^ i.val else 1

/-- The number of letters `X` of a word. -/
def wordCount (w : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => w i = true).card,
    Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩

/-- The word `X … X 1 … 1` with `m` letters `X`. -/
def stdWord (m : Fin (n + 1)) : Fin n → Bool := fun i => decide (i.val < m.val)

theorem wordCount_stdWord (m : Fin (n + 1)) : wordCount (stdWord m) = m := by
  apply Fin.ext
  simp only [wordCount, stdWord, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  exact min_eq_right (Nat.le_of_lt_succ m.isLt)

theorem wordCount_comp (w : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    wordCount (w ∘ π) = wordCount w :=
  Fin.ext (show (Finset.univ.filter fun i => (w ∘ π) i = true).card =
    (Finset.univ.filter fun i => w i = true).card from Finset.card_equiv π (by simp))

theorem wordSign_mul_self (w : Fin n → Bool) : wordSign K w * wordSign K w = 1 := by
  rw [wordSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  · rw [← mul_pow]; simp
  · simp

/-- Moving a letter `X` by one position changes the sign of a word. -/
theorem wordSign_swap {i j : Fin n} (h : j.val = i.val + 1) (w : Fin n → Bool)
    (hw : w i ≠ w j) : wordSign K (w ∘ Equiv.swap i j) = -wordSign K w := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  simp only [wordSign]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      (if (w ∘ Equiv.swap i j) k then (-1 : K) ^ k.val else 1) =
      ∏ k ∈ (Finset.univ.erase i).erase j, (if w k then (-1 : K) ^ k.val else 1) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hrest]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h]
  cases hi : w i <;> cases hj' : w j <;> simp_all [pow_succ]

/-- Two words with the same number of letters `X` differ by a permutation. -/
theorem exists_perm_of_wordCount_eq {w w' : Fin n → Bool} (h : wordCount w = wordCount w') :
    ∃ π : Equiv.Perm (Fin n), w' = w ∘ π := by
  have h1 : Fintype.card {i // w' i = true} = Fintype.card {i // w i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (congrArg Fin.val h).symm
  have h2 : Fintype.card {i // ¬ w' i = true} = Fintype.card {i // ¬ w i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let e := Fintype.equivOfCardEq h1
  let f := Fintype.equivOfCardEq h2
  refine ⟨Equiv.subtypeCongr e f, funext fun i => ?_⟩
  by_cases hi : w' i = true
  · have : Equiv.subtypeCongr e f i = e ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    rw [Function.comp_apply, this, hi, (e ⟨i, hi⟩).property]
  · have : Equiv.subtypeCongr e f i = f ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    have hi' : w' i = false := by simpa using hi
    have hf : w (f ⟨i, hi⟩) = false := by simpa using (f ⟨i, hi⟩).property
    rw [Function.comp_apply, this, hi', hf]

/-- For a harmonic tensor the coefficient of a word, multiplied by its sign, does not change
under a permutation of the positions. -/
theorem signed_coeff_comp {c : (Fin n → Bool) → K} (hc : c ∈ Harm K n) (π : Equiv.Perm (Fin n))
    (w : Fin n → Bool) : wordSign K (w ∘ π) * c (w ∘ π) = wordSign K w * c w := by
  have hswap : ∀ (i j : Fin n), j.val = i.val + 1 → ∀ w : Fin n → Bool,
      wordSign K (w ∘ Equiv.swap i j) * c (w ∘ Equiv.swap i j) = wordSign K w * c w := by
    intro i j h w
    by_cases hw : w i = w j
    · have : w ∘ Equiv.swap i j = w := funext fun k => by
        rw [Function.comp_apply]
        rcases eq_or_ne k i with rfl | hki
        · rw [Equiv.swap_apply_left, hw]
        rcases eq_or_ne k j with rfl | hkj
        · rw [Equiv.swap_apply_right, hw]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [this]
    · rw [wordSign_swap h w hw]
      linear_combination (-wordSign K w) * hc i j h w hw
  cases n with
  | zero => rw [Subsingleton.elim π 1]; rfl
  | succ n =>
    have hmem : π ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    revert w
    induction hmem using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hswap i.castSucc i.succ (by simp)
    | one => intro w; rfl
    | mul x y _ _ hx hy =>
      intro w
      have : w ∘ ⇑(x * y) = (w ∘ x) ∘ y := rfl
      rw [this, hy, hx]

variable (K n) in
/-- The harmonic tensor with prescribed coefficients at the words `X … X 1 … 1`. -/
def harmOfCoeff : (Fin (n + 1) → K) →ₗ[K] Harm K n where
  toFun a := ⟨fun w => wordSign K w * a (wordCount w), fun i j h w hw => by
    change wordSign K (w ∘ Equiv.swap i j) * a (wordCount (w ∘ Equiv.swap i j)) +
      wordSign K w * a (wordCount w) = 0
    rw [wordSign_swap h w hw, wordCount_comp]; ring⟩
  map_add' a b := Subtype.ext (funext fun w => by simp [mul_add])
  map_smul' r a := Subtype.ext (funext fun w => by simp [mul_left_comm])

variable (K n) in
/-- **Harmonic tensors are determined by their coefficients at the `n + 1` words
`X … X 1 … 1`**, and these are arbitrary. -/
def harmEquiv : (Fin (n + 1) → K) ≃ₗ[K] Harm K n :=
  { harmOfCoeff K n with
    invFun := fun c m => wordSign K (stdWord m) * c.val (stdWord m)
    left_inv := fun a => funext fun m => by
      change wordSign K (stdWord m) * (wordSign K (stdWord m) * a (wordCount (stdWord m))) = a m
      rw [← mul_assoc, wordSign_mul_self, one_mul, wordCount_stdWord]
    right_inv := fun c => Subtype.ext (funext fun w => by
      change wordSign K w * (wordSign K (stdWord (wordCount w)) *
        c.val (stdWord (wordCount w))) = c.val w
      obtain ⟨π, hπ⟩ := exists_perm_of_wordCount_eq
        (w := w) (w' := stdWord (wordCount w)) (wordCount_stdWord _).symm
      rw [hπ, signed_coeff_comp c.property, ← mul_assoc, wordSign_mul_self, one_mul]) }

/-- **`dim Harm_n = n + 1`.** -/
theorem finrank_harm [Nontrivial K] : Module.finrank K (Harm K n) = n + 1 := by
  rw [← (harmEquiv K n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end Harm

end ExoticS4.PageTrace.Frob
