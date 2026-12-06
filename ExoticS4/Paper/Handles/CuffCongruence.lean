module

public import ExoticS4.Lib.ArcGroup.Unipotent.SL2JetCoordinates
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! # Successive determinant-one congruence kernels of cuff jets -/

public section

open Polynomial Matrix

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
