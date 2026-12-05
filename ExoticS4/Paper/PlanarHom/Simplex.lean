import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.LinearCombination

/-!
# Contraction of augmented simplices with unit incidences (paper X, lines 4140-4199)

The passage "From powers to pure labels" in the proof of Proposition 7.2 of "Exotic four-spheres
detected by Khovanov homology" uses twice that "the augmented chain complex of a simplex" is
contractible:

* lines 4148-4152: for a fixed leading tensor word, the associated graded of the adjacent-pair
  complex is indexed by subsets of the occurrences of `10` in the word, and its differential
  deletes one member with a sign;
* lines 4185-4191: padding maps basis words to basis words *up to units*, so that for each
  basis word of the cut complex the nonempty set of available paddings gives "a contractible
  augmented simplex, with signed incidence maps".

Since the second use only controls the incidences up to units, we prove the contraction for
arbitrary unit incidence coefficients `u J t` (the coefficient of `J \ {t}` in the differential
of `J`), subject only to the relation that makes the differential square to zero.  The standard
signs are the special case `Incidence.std`.

The chain module is `Finset T →₀ R`, with the basis element `J` in degree `|J|`; the empty set
is the augmentation.  The maps `d` and `h` are homogeneous of degrees `-1` and `+1`, so the
identities proved here are identities of graded maps.
-/

namespace ExoticS4.PlanarHom

variable {T : Type*} [DecidableEq T] {R : Type*} [CommRing R]

/-- Unit incidence coefficients on the subsets of `T`: `u J t` is the coefficient of `J \ {t}`
in the differential of `J`, for `t ∈ J`.  The relation `anti` says that the two ways of deleting
two elements cancel. -/
structure Incidence (T : Type*) [DecidableEq T] (R : Type*) [CommRing R] where
  /-- The incidence coefficient of `J \ {t}` in the boundary of `J`. -/
  u : Finset T → T → Rˣ
  anti : ∀ (J : Finset T) (s t : T), s ∈ J → t ∈ J → s ≠ t →
    (u J t : R) * u (J.erase t) s + u J s * u (J.erase s) t = 0

namespace Incidence

variable (I : Incidence T R)

/-- The differential of the augmented simplex: delete one element. -/
noncomputable def d : (Finset T →₀ R) →ₗ[R] (Finset T →₀ R) :=
  Finsupp.lsum R fun J => ∑ t ∈ J, (I.u J t : R) • Finsupp.lsingle (J.erase t)

/-- The contracting homotopy determined by an element `t₀`: insert `t₀` if it is absent. -/
noncomputable def h (t₀ : T) : (Finset T →₀ R) →ₗ[R] (Finset T →₀ R) :=
  Finsupp.lsum R fun J =>
    if t₀ ∈ J then 0 else (((I.u (insert t₀ J) t₀)⁻¹ : Rˣ) : R) • Finsupp.lsingle (insert t₀ J)

theorem d_single (J : Finset T) (r : R) :
    I.d (Finsupp.single J r) = ∑ t ∈ J, Finsupp.single (J.erase t) ((I.u J t : R) * r) := by
  simp [d, Finsupp.smul_single]

theorem h_single_of_mem {t₀ : T} {J : Finset T} (ht : t₀ ∈ J) (r : R) :
    I.h t₀ (Finsupp.single J r) = 0 := by
  simp [h, ht]

theorem h_single_of_notMem {t₀ : T} {J : Finset T} (ht : t₀ ∉ J) (r : R) :
    I.h t₀ (Finsupp.single J r) =
      Finsupp.single (insert t₀ J) ((((I.u (insert t₀ J) t₀)⁻¹ : Rˣ) : R) * r) := by
  simp [h, ht, Finsupp.smul_single]

/-- The differential squares to zero. -/
theorem d_comp_d : I.d ∘ₗ I.d = 0 := by
  apply Finsupp.lhom_ext
  intro J r
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_single, map_sum]
  rw [Finset.sum_sigma']
  apply Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩)
  · rintro ⟨t, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only
    rw [Finset.erase_right_comm (a := t) (b := s), ← Finsupp.single_add]
    have := I.anti J s t hx.2.2 hx.1 hx.2.1
    rw [show (I.u (J.erase t) s : R) * ((I.u J t : R) * r) +
      (I.u (J.erase s) t : R) * ((I.u J s : R) * r) =
      ((I.u J t : R) * I.u (J.erase t) s + I.u J s * I.u (J.erase s) t) * r by ring, this]
    simp
  · rintro ⟨t, s⟩ hx _ heq
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact hx.2.1 heq.1
  · rintro ⟨t, s⟩ _
    rfl
  · rintro ⟨t, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩

/-- **The augmented simplex with unit incidences is contractible**: `d h + h d = 1`. -/
theorem d_comp_h_add (t₀ : T) : I.d ∘ₗ I.h t₀ + I.h t₀ ∘ₗ I.d = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro J r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  by_cases ht : t₀ ∈ J
  · rw [h_single_of_mem I ht, map_zero, zero_add, d_single, map_sum,
      Finset.sum_eq_single_of_mem t₀ ht]
    · rw [h_single_of_notMem I (Finset.notMem_erase t₀ J), Finset.insert_erase ht]
      congr 1
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · intro t htJ hne
      exact h_single_of_mem I (Finset.mem_erase.2 ⟨Ne.symm hne, ht⟩) _
  · rw [h_single_of_notMem I ht, d_single, Finset.sum_insert ht, Finset.erase_insert ht,
      d_single, map_sum, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
    · congr 1
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · intro t htJ
      have hne : t ≠ t₀ := fun h => ht (h ▸ htJ)
      rw [h_single_of_notMem I (fun hm => ht (Finset.mem_of_mem_erase hm)),
        ← Finset.erase_insert_of_ne (Ne.symm hne), ← Finsupp.single_add]
      have key := I.anti (insert t₀ J) t₀ t (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem htJ) (Ne.symm hne)
      rw [Finset.erase_insert ht] at key
      set a := I.u (insert t₀ J) t₀
      set b := I.u ((insert t₀ J).erase t) t₀
      have : (I.u (insert t₀ J) t : R) * ((a⁻¹ : Rˣ) * r) + ((b⁻¹ : Rˣ) : R) * (I.u J t * r) =
          ((a⁻¹ : Rˣ) : R) * (b⁻¹ : Rˣ) * r *
            ((I.u (insert t₀ J) t : R) * b + a * I.u J t) := by
        have ha : (a : R) * (a⁻¹ : Rˣ) = 1 := Units.mul_inv a
        have hb : (b : R) * (b⁻¹ : Rˣ) = 1 := Units.mul_inv b
        linear_combination (-(I.u (insert t₀ J) t : R) * (a⁻¹ : Rˣ) * r) * hb -
          ((b⁻¹ : Rˣ) : R) * I.u J t * r * ha
      rw [this, key, mul_zero, Finsupp.single_zero]

/-- If `T` is nonempty, the augmented simplex is exact: every cycle is a boundary. -/
theorem ker_d_eq_range_d [Nonempty T] : LinearMap.ker I.d = LinearMap.range I.d := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  apply le_antisymm
  · intro z hz
    have := LinearMap.congr_fun (I.d_comp_h_add t₀) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.1 hz, map_zero, add_zero] at this
    exact ⟨_, this⟩
  · rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun I.d_comp_d y

/-- The standard signs of the augmented simplex on a linearly ordered set: deleting the `a`-th
element of `J` in increasing order has sign `(-1)^(a-1)` (paper lines 4144-4145, 4151). -/
def std (T : Type*) [DecidableEq T] [LinearOrder T] (R : Type*) [CommRing R] : Incidence T R where
  u J t := (-1) ^ (J.filter (· < t)).card
  anti := by
    have key : ∀ (J : Finset T) (s t : T), s ∈ J → s < t →
        (((-1 : Rˣ) ^ (J.filter (· < t)).card : Rˣ) : R) *
            ((-1 : Rˣ) ^ ((J.erase t).filter (· < s)).card : Rˣ) +
          ((-1 : Rˣ) ^ (J.filter (· < s)).card : Rˣ) *
            ((-1 : Rˣ) ^ ((J.erase s).filter (· < t)).card : Rˣ) = 0 := by
      intro J s t hs hst
      have h1 : (J.erase t).filter (· < s) = J.filter (· < s) := by
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        simp [not_lt.2 hst.le]
      have h2 : (J.filter (· < t)).card = ((J.erase s).filter (· < t)).card + 1 := by
        rw [Finset.filter_erase, Finset.card_erase_add_one]
        simp [hs, hst]
      rw [h1, h2, pow_succ]
      push_cast
      ring
    intro J s t hs ht hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key J s t hs h
    · rw [add_comm]
      exact key J t s ht h

end Incidence

/-! ### Two disjointness remarks used with the simplex argument -/

/-- "Occurrences of `10` in a word are disjoint" (paper line 4149): a word cannot have `10` at
the positions `(i, i + 1)` and at the overlapping positions `(i + 1, i + 2)`. -/
theorem not_overlap_occurrence (v : ℕ → Bool) (i : ℕ) :
    ¬ ((v i = true ∧ v (i + 1) = false) ∧ (v (i + 1) = true ∧ v (i + 2) = false)) := by
  rintro ⟨⟨-, h⟩, ⟨h', -⟩⟩
  rw [h] at h'
  exact Bool.false_ne_true h'

/-- "Overlapping pairs cannot both be short arcs in a matching on the same side" (paper lines
4188-4189): if an involution pairs `i` with `j` and `j` with `l`, then `l = i`.  Hence the
available paddings of a basis word are pairwise disjoint adjacent pairs, and any set of them can
be erased simultaneously. -/
theorem eq_of_overlap_arcs {α : Type*} (m : α → α) (hm : ∀ x, m (m x) = x) {i j l : α}
    (hij : m i = j) (hjl : m j = l) : l = i := by
  rw [← hjl, ← hij, hm]

end ExoticS4.PlanarHom
