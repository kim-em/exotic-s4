module

public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates
import ExoticS4.Paper.Handles.CuffJetLeading
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Truncated.Basic

/-! # Successive determinant-one congruence kernels of cuff jets -/

public section

open Polynomial Matrix
open scoped commutatorElement

namespace ExoticS4.Handles

variable {K : Type*} [Field K]

local notation "J[" n "]" => AdjoinRoot (X ^ n : K[X])
local notation "t[" n "]" => AdjoinRoot.root (X ^ n : K[X])

/-- The one-step reduction uses the same quotient map as the represented jet
group (X l.5620–5637). -/
@[expose] noncomputable def cuffTruncation (K : Type*) [Field K] (n : ℕ) :
    AdjoinRoot (X ^ (n + 1) : K[X]) →ₐ[K] AdjoinRoot (X ^ n : K[X]) :=
  AdjoinRoot.algHomOfDvd K _ _ (pow_dvd_pow X n.le_succ)

private theorem cuffTopCoeff_injective (n : ℕ) :
    Function.Injective (fun a : K => t[n + 1] ^ n * algebraMap K (J[n + 1]) a) := by
  intro a b h
  change AdjoinRoot.mk (X ^ (n + 1)) X ^ n * AdjoinRoot.mk (X ^ (n + 1)) (C a) =
    AdjoinRoot.mk (X ^ (n + 1)) X ^ n * AdjoinRoot.mk (X ^ (n + 1)) (C b) at h
  simp only [← map_pow, ← map_mul, AdjoinRoot.mk_eq_mk] at h
  apply sub_eq_zero.mp
  simpa [coeff_X_pow_mul'] using (X_pow_dvd_iff.mp h) n n.lt_succ_self

/-- The kernel of a one-step truncation consists of the top monomials
(X l.5635–5637). -/
theorem cuffTruncation_eq_zero_iff (n : ℕ) (z : J[n + 1]) :
    cuffTruncation K n z = 0 ↔
      ∃ a : K, z = t[n + 1] ^ n * algebraMap K (J[n + 1]) a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  simp only [cuffTruncation, AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_eq_zero]
  have hform (a : K) :
      AdjoinRoot.mk (X ^ (n + 1)) p = t[n + 1] ^ n * algebraMap K (J[n + 1]) a ↔
        X ^ (n + 1) ∣ p - X ^ n * C a := by
    change AdjoinRoot.mk (X ^ (n + 1)) p =
      AdjoinRoot.mk (X ^ (n + 1)) X ^ n * AdjoinRoot.mk (X ^ (n + 1)) (C a) ↔ _
    simp only [← map_pow, ← map_mul, AdjoinRoot.mk_eq_mk]
  simp_rw [hform]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.coeff 0, ?_⟩
    rw [← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp))
  · rintro ⟨a, ha⟩
    simpa only [sub_add_cancel] using
      dvd_add ((pow_dvd_pow X n.le_succ).trans ha) (dvd_mul_right (X ^ n) (C a))

private theorem cuffTopCoeff_det_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (a : Matrix ι ι K) :
    (1 + t[n + 1] ^ n • a.map (algebraMap K J[n + 1])).det = 1 ↔ a.trace = 0 := by
  have hd : (t[n + 1] ^ n) ^ 2 = 0 := by
    change ((AdjoinRoot.mk (X ^ (n + 1))) X ^ n) ^ 2 = 0
    rw [← pow_mul, ← map_pow, AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow _ (by omega)
  rw [det_one_add_smul, hd, mul_zero, add_zero,
    ← AddMonoidHom.map_trace (algebraMap K J[n + 1]) a, mul_comm]
  have htest : t[n + 1] ^ n * algebraMap K J[n + 1] a.trace =
      t[n + 1] ^ n * algebraMap K J[n + 1] 0 ↔ a.trace = 0 :=
    (cuffTopCoeff_injective n).eq_iff
  simpa using htest

/-- At any positive order the kernel on determinant-one matrices consists exactly
of `1 + t ^ n • A` with `A` a unique traceless residue matrix (X l.5620–5637). -/
theorem cuffSLCongruence_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 0 < n) (g : Matrix ι ι J[n + 1]) :
    (g.map (cuffTruncation K n) = 1 ∧ g.det = 1) ↔
      ∃! a : Matrix ι ι K, a.trace = 0 ∧ g = 1 + t[n + 1] ^ n • a.map (algebraMap K J[n + 1]) := by
  constructor
  · rintro ⟨hg, hdet⟩
    have hz : (g - 1).map (cuffTruncation K n) = 0 := by
      change (cuffTruncation K n).toRingHom.mapMatrix (g - 1) = 0
      rw [map_sub, map_one,
        show (cuffTruncation K n).toRingHom.mapMatrix g = 1 from hg, sub_self]
    choose entries hentries using fun i j : ι =>
      (cuffTruncation_eq_zero_iff n ((g - 1) i j)).mp
        (congrArg (fun a : Matrix ι ι J[n] => a i j) hz)
    have heq : g = 1 + t[n + 1] ^ n • (Matrix.of entries).map (algebraMap K J[n + 1]) := by
      rw [add_comm (1 : Matrix ι ι J[n + 1]), ← sub_eq_iff_eq_add]
      exact Matrix.ext hentries
    refine ⟨Matrix.of entries, ⟨(cuffTopCoeff_det_iff hn _).mp (heq ▸ hdet), heq⟩, ?_⟩
    exact fun a ha => Matrix.ext fun i j => (cuffTopCoeff_injective n)
      (congrArg (fun m : Matrix ι ι J[n + 1] => m i j) (add_left_cancel (ha.2.symm.trans heq)))
  · rintro ⟨a, ⟨ha, rfl⟩, -⟩
    refine ⟨?_, (cuffTopCoeff_det_iff hn a).mpr ha⟩
    change (cuffTruncation K n).toRingHom.mapMatrix
      (1 + t[n + 1] ^ n • a.map (algebraMap K J[n + 1])) = 1
    suffices h : (cuffTruncation K n).toRingHom.mapMatrix
        (t[n + 1] ^ n • a.map (algebraMap K J[n + 1])) = 0 by
      rw [map_add, map_one, h, add_zero]
    exact Matrix.ext fun i j => (cuffTruncation_eq_zero_iff n _).mpr ⟨a i j, rfl⟩

/-- The represented cuff argument uses the rank-two specialization of the
successive determinant-one kernel (X l.5635–5637). -/
theorem cuffSL2_congruence_iff {n : ℕ} (hn : 0 < n)
    (g : SpecialLinearGroup (Fin 2) J[n + 1]) :
    SpecialLinearGroup.map (cuffTruncation K n).toRingHom g = 1 ↔
      ∃! a : Matrix (Fin 2) (Fin 2) K,
        a.trace = 0 ∧ g.val = 1 + t[n + 1] ^ n • a.map (algebraMap K J[n + 1]) := by
  rw [← cuffSLCongruence_iff hn]
  exact ⟨fun h => ⟨congrArg Subtype.val h, g.prop⟩, fun h => Subtype.ext h.1⟩


/-- A traceless residue matrix determines a determinant-one point of the
successive congruence kernel (X l.5635–5637). -/
@[expose] noncomputable def cuffSL2_ofLeading {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin 2) (Fin 2) K) (hA : A.trace = 0) :
    SpecialLinearGroup (Fin 2) J[n + 1] :=
  ⟨1 + t[n + 1] ^ n • A.map (algebraMap K J[n + 1]), by
    exact (cuffTopCoeff_det_iff hn A).mpr hA⟩


/-- Reduction to any lower jet order (X l.5620–5637). -/
@[expose] noncomputable def cuffTruncationTo {m N : ℕ} (h : m ≤ N) : J[N] →ₐ[K] J[m] :=
  AdjoinRoot.algHomOfDvd K _ _ (pow_dvd_pow X h)

/-- A lift of a leading coefficient can change only the terms of higher order
(X l.5635–5637). -/
theorem cuffSL2_lift_leading {n N : ℕ} (hn : 0 < n) (hle : n + 1 ≤ N)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.trace = 0) (g : SpecialLinearGroup (Fin 2) J[N])
    (hg : SpecialLinearGroup.map (cuffTruncationTo (K := K) hle).toRingHom g =
      cuffSL2_ofLeading hn A hA) :
    ∃ C : Matrix (Fin 2) (Fin 2) J[N],
      g.val = 1 + t[N] ^ n • (A.map (algebraMap K J[N]) + t[N] • C) := by
  let r := cuffTruncationTo (K := K) hle
  let base := 1 + t[N] ^ n • A.map (algebraMap K J[N])
  have hb : r.toRingHom.mapMatrix (g.val - base) = 0 := by
    have he := congrArg Subtype.val hg
    change r.toRingHom.mapMatrix g.val = 1 + t[n + 1] ^ n • A.map (algebraMap K J[n + 1]) at he
    rw [map_sub, he, sub_eq_zero, show base = _ from rfl, map_add, map_one,
      RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul r.toRingHom)]
    have hr : r.toRingHom t[N] = t[n + 1] := AdjoinRoot.algHomOfDvd_root _ _ _
    have hc : (A.map (algebraMap K J[N])).map r.toRingHom = A.map (algebraMap K J[n + 1]) :=
      Matrix.ext fun i j => r.commutes (A i j)
    rw [map_pow, hr, hc]
  have hentry (x : J[N]) (hx : r x = 0) : ∃ c : J[N], x = t[N] ^ (n + 1) * c := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hx' : X ^ (n + 1) ∣ p := by
      simpa only [r, cuffTruncationTo, AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_eq_zero] using hx
    obtain ⟨q, rfl⟩ := hx'
    exact ⟨AdjoinRoot.mk _ q, by rw [map_mul, map_pow]; rfl⟩
  choose c hc using fun i j : Fin 2 => hentry ((g.val - base) i j)
    (congrArg (fun M : Matrix (Fin 2) (Fin 2) J[n + 1] => M i j) hb)
  refine ⟨Matrix.of c, ?_⟩
  have heq : g.val - base = t[N] ^ (n + 1) • Matrix.of c := Matrix.ext hc
  rw [sub_eq_iff_eq_add] at heq
  rw [heq]
  simp only [base, smul_add, smul_smul, ← pow_succ, add_assoc, add_comm]


private theorem cuffTruncationTo_surjective {m N : ℕ} (h : m ≤ N) :
    Function.Surjective (cuffTruncationTo (K := K) h) := by
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk _ p, AdjoinRoot.algHomOfDvd_mk (pow_dvd_pow X h) p⟩

private theorem cuffTruncationTo_comp {l m N : ℕ} (hl : l ≤ m) (hm : m ≤ N) :
    (cuffTruncationTo (K := K) hl).comp (cuffTruncationTo hm) = cuffTruncationTo (hl.trans hm) := by
  apply AdjoinRoot.algHom_ext
  simp [cuffTruncationTo]

/-- For a subgroup of determinant-one points above first order, surjectivity
onto the preceding stage forces it to contain the whole top congruence layer.
The commutators of lifts at depths `j` and `1` give the layer at depth `j + 1`
(X l.5624, 5635–5637). -/
theorem cuffSL2Kernel_mem_of_surjective (h₂ : (2 : K) ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    (H : Subgroup (SpecialLinearGroup (Fin 2) J[j + 2]))
    (hs : ∀ x : SpecialLinearGroup (Fin 2) J[j + 1], ∃ y ∈ H,
      SpecialLinearGroup.map (cuffTruncation K (j + 1)).toRingHom y = x)
    (g : SpecialLinearGroup (Fin 2) J[j + 2])
    (hg : SpecialLinearGroup.map (cuffTruncation K (j + 1)).toRingHom g = 1) : g ∈ H := by
  let t := t[j + 2]
  let f := algebraMap K J[j + 2]
  have ht : t ^ (j + 2) = 0 := by
    change AdjoinRoot.mk (X ^ (j + 2) : K[X]) X ^ (j + 2) = 0
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
  have ht₂ : t ^ (j + 1) * t ^ (j + 1) = 0 := by
    rw [← pow_add]
    exact pow_eq_zero_of_le (by omega) ht
  let L := cuffLeadingCoefficients f (t ^ (j + 1)) ht₂ H
  have hL (A B : Matrix (Fin 2) (Fin 2) K) (hA : A.trace = 0) (hB : B.trace = 0) :
      A * B - B * A ∈ L := by
    obtain ⟨x, hxH, hx⟩ := hs (cuffSL2_ofLeading hj A hA)
    obtain ⟨C, hC⟩ := cuffSL2_lift_leading hj (Nat.le_succ (j + 1)) hA x hx
    let le : 2 ≤ j + 1 := by omega
    let r := (cuffTruncationTo (K := K) le).toRingHom
    have hr : Function.Surjective r := cuffTruncationTo_surjective le
    let : NeZero (j + 1) := ⟨Nat.succ_ne_zero j⟩
    let : IsLocalHom r := IsLocalHom.of_surjective r hr
    obtain ⟨y₀, hy₀⟩ := SpecialLinearGroup.map_surjective r hr (cuffSL2_ofLeading (by decide) B hB)
    obtain ⟨y, hyH, hy⟩ := hs y₀
    have hy' : SpecialLinearGroup.map (cuffTruncationTo (K := K)
        (le.trans (Nat.le_succ (j + 1)))).toRingHom y = cuffSL2_ofLeading (by decide) B hB := by
      rw [← cuffTruncationTo_comp le (Nat.le_succ (j + 1))]
      change SpecialLinearGroup.map (r.comp (cuffTruncation K (j + 1)).toRingHom) y = _
      rw [← SpecialLinearGroup.map_comp_map, MonoidHom.comp_apply]
      exact (congrArg (SpecialLinearGroup.map r) hy).trans hy₀
    obtain ⟨D, hD⟩ := cuffSL2_lift_leading (by decide) _ hB y hy'
    apply (mem_cuffLeadingCoefficients f _ ht₂ H _).mpr
    refine ⟨⁅x, y⁆, H.mul_mem (H.mul_mem (H.mul_mem hxH hyH) (H.inv_mem hxH)) (H.inv_mem hyH), ?_⟩
    exact cuffJet_commutator_leading f hj t ht x y A B C D hC
      (by simpa only [t, f, RingHom.mapMatrix_apply, pow_one] using hD)
  obtain ⟨A, ⟨hA, he⟩, -⟩ := (cuffSL2_congruence_iff j.zero_lt_succ g).mp hg
  obtain ⟨q, hq, hqA⟩ := (mem_cuffLeadingCoefficients f _ ht₂ H A).mp
    (traceZero_mem_of_brackets h₂ L hL A hA)
  have heq : g = q := Subtype.ext (he.trans hqA.symm)
  exact heq.symm ▸ hq


/-- At first order, a single nonzero diagonal coefficient forces the entire
kernel into a subgroup surjecting onto the constant group (X l.5620–5635). -/
theorem cuffSL2FirstKernel_mem_of_diagonal (h₂ : (2 : K) ≠ 0)
    (H : Subgroup (SpecialLinearGroup (Fin 2) J[2]))
    (hs : ∀ x : SpecialLinearGroup (Fin 2) J[1], ∃ y ∈ H,
      SpecialLinearGroup.map (cuffTruncation K 1).toRingHom y = x)
    (d : K) (hd : d ≠ 0)
    (hdiag : cuffSL2_ofLeading (by decide) (!![d, 0; 0, -d] : Matrix (Fin 2) (Fin 2) K)
      (by simp [Matrix.trace_fin_two]) ∈ H)
    (g : SpecialLinearGroup (Fin 2) J[2])
    (hg : SpecialLinearGroup.map (cuffTruncation K 1).toRingHom g = 1) : g ∈ H := by
  let t := t[2]
  let f := algebraMap K J[2]
  let r := cuffTruncation K 1
  have ht : t * t = 0 := by
    change AdjoinRoot.mk (X ^ 2 : K[X]) X * AdjoinRoot.mk (X ^ 2 : K[X]) X = 0
    rw [← map_mul, ← pow_two, AdjoinRoot.mk_eq_zero]
  let L := cuffLeadingCoefficients f t ht H
  have hmem (A : Matrix (Fin 2) (Fin 2) K) := mem_cuffLeadingCoefficients f t ht H A
  have hscale (U V : Matrix (Fin 2) (Fin 2) J[2])
      (he : r.toRingHom.mapMatrix U = r.toRingHom.mapMatrix V) : t • U = t • V := by
    have hz : r.toRingHom.mapMatrix (U - V) = 0 := by rw [map_sub, he, sub_self]
    rw [← sub_eq_zero, ← smul_sub]
    refine Matrix.ext fun i j => ?_
    have hz' : r ((U - V) i j) = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) J[1] => M i j) hz
    obtain ⟨a, ha⟩ := (cuffTruncation_eq_zero_iff 1 _).mp hz'
    change t * (U - V) i j = 0
    rw [ha, pow_one, ← mul_assoc, ht, zero_mul]
  have hconj (u : SpecialLinearGroup (Fin 2) K) (A : Matrix (Fin 2) (Fin 2) K)
      (hA : A ∈ L) : u.val * A * (u⁻¹).val ∈ L := by
    obtain ⟨q, hq, hqA⟩ := (hmem A).mp hA
    let f₀ := algebraMap K J[1]
    obtain ⟨w, hw, hw₀⟩ := hs (SpecialLinearGroup.map f₀ u)
    have hmap (M : Matrix (Fin 2) (Fin 2) K) :
        r.toRingHom.mapMatrix (f.mapMatrix M) = f₀.mapMatrix M :=
      Matrix.ext fun i j => r.commutes (M i j)
    have hred : r.toRingHom.mapMatrix w.val = f₀.mapMatrix u.val := congrArg Subtype.val hw₀
    have hredInv : r.toRingHom.mapMatrix (w⁻¹).val = f₀.mapMatrix (u⁻¹).val := by
      have he := congrArg (fun z : SpecialLinearGroup (Fin 2) J[1] => z⁻¹) hw₀
      rw [← map_inv, ← map_inv] at he
      exact congrArg Subtype.val he
    have hm : t • (w.val * f.mapMatrix A * (w⁻¹).val) =
        t • f.mapMatrix (u.val * A * (u⁻¹).val) := by
      apply hscale
      rw [map_mul, map_mul, hred, hredInv, hmap, hmap, map_mul, map_mul]
    apply (hmem _).mpr
    refine ⟨w * q * w⁻¹, H.mul_mem (H.mul_mem hw hq) (H.inv_mem hw), ?_⟩
    change w.val * q.val * (w⁻¹).val = _
    rw [hqA, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, hm,
      show w.val * (w⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel w)]
  let upper (a : K) : SpecialLinearGroup (Fin 2) K := ⟨!![1, a; 0, 1], by simp⟩
  let lower (a : K) : SpecialLinearGroup (Fin 2) K := ⟨!![1, 0; a, 1], by simp⟩
  have hu (a : K) : (upper a)⁻¹ = upper (-a) := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    change (!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, a; 0, 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hl (a : K) : (lower a)⁻¹ = lower (-a) := by
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    change (!![1, 0; -a, 1] : Matrix (Fin 2) (Fin 2) K) * !![1, 0; a, 1] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨A, ⟨hA, he⟩, -⟩ := (cuffSL2_congruence_iff (by decide) g).mp hg
  have hdL : !![d, 0; 0, -d] ∈ L :=
    (hmem _).mpr ⟨_, hdiag, by simp only [cuffSL2_ofLeading, pow_one, t, f,
      RingHom.mapMatrix_apply]⟩
  have hA' : A ∈ L := by
    apply traceZero_mem_of_root_conjugation h₂ L _ hd hdL A hA
    intro B hB a
    constructor
    · simpa only [hu, upper] using hconj (upper a) B hB
    · simpa only [hl, lower] using hconj (lower a) B hB
  obtain ⟨z, hz, hzA⟩ := (hmem A).mp hA'
  have heq : g = z := Subtype.ext (by
    rw [he, hzA]
    simp only [t, f, RingHom.mapMatrix_apply, pow_one])
  exact heq.symm ▸ hz

section Represented

open TauCeti WithConv

/-- The rank-two kernel normal form also applies to the represented jet groups.
The matrix equivalence carries the represented reduction to the polynomial
quotient map (X l.5635–5637). -/
theorem cuffSL2_jetCongruence_iff {k : Type} [Field k] {n : ℕ} (hn : 0 < n)
    (g : WithConv (HopfAlgebra.jetHopfAlgebra k (SpecialLinear.coordinateHopfAlgebra k 2)
      (n + 1) →ₐ[k] k)) :
    BialgHom.mapDomain (HopfAlgebra.jetTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) n)
        g = 1 ↔
      ∃! a : Matrix (Fin 2) (Fin 2) k, a.trace = 0 ∧
        (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n g).val =
          1 + AdjoinRoot.root (X ^ (n + 1) : k[X]) ^ n •
            a.map (algebraMap k (AdjoinRoot (X ^ (n + 1) : k[X]))) := by
  rw [← cuffSL2_congruence_iff hn]
  let e := (HopfAlgebra.jetPointsMulEquiv k (SpecialLinear.coordinateHopfAlgebra k 2) k n).trans
    (SpecialLinear.pointsMulEquiv (R := k) (A := AdjoinRoot (X ^ n : k[X])) 2)
  have he : e (BialgHom.mapDomain
      (HopfAlgebra.jetTruncation k (SpecialLinear.coordinateHopfAlgebra k 2) n) g) =
        SpecialLinearGroup.map (cuffTruncation k n).toRingHom
          (ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv k k n g) := by
    simp only [e, MulEquiv.trans_apply, HopfAlgebra.jetPointsMulEquiv_mapDomain_jetTruncation,
      ArcGroup.Unipotent.sl2JetAmbientMatrixEquiv]
    exact SpecialLinear.pointsMulEquiv_mapValue k 2 _ _
  rw [← he, ← map_one e, e.injective.eq_iff]

end Represented

end ExoticS4.Handles
