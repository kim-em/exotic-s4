module

public import ExoticS4.Lib.Gluing.SweepBarAction
public import ExoticS4.Lib.Homological.DGCat.WidthCounit
public import ExoticS4.Lib.Algebra.Support
public import ExoticS4.Spikes.DiagonalCofiberBimodule

/-!
# Persistence of a signed sweep relation through the width triangle

At X l.2238–2242 the support argument first establishes the same relation on
the original Hom or cap and on the bar through smaller widths. Its two signed
end insertions then act on the concrete cofiber. Nilpotence exponents may
depend on the individual cohomology class.
-/

@[expose] public section

namespace ExoticS4.SignedSweepReading

open Strict DGCat GComplex
open Spikes.R19 (coneConnecting coneConnecting_cls exact_coneIncl_coneConnecting)

variable {k : Type} [Field k] {C D E : DGCat k} {a : E.Obj} {b : D.Obj}
    (s : SignedSweepReading (E.Hom a a)) (t : SignedSweepReading (D.Hom b b))

/-- Difference between the target and source Laurent readings at a Hom or cap
(X l.2065–2068, 2238–2242). -/
def endDifference (P : Bimodule E D) (n : ℤ) : Module.End k (P.obj a b).V :=
  (show Module.End k (P.obj a b).V from (P.left a).actL b b (t.chainCoeff n)) -
    ((P.right b).actR a a).flip (s.chainCoeff n)

/-- Both readings commute with the differential, including the even-degree
sign on the target insertion (F l.2472–2484, X l.2238–2242). -/
theorem endDifference_comm (P : Bimodule E D) (n : ℤ) (x : (P.obj a b).V) :
    endDifference s t P n ((P.obj a b).d x) = (P.obj a b).d (endDifference s t P n x) := by
  let l : Module.End k (P.obj a b).V := (P.left a).actL b b (t.chainCoeff n)
  let r : Module.End k (P.obj a b).V := ((P.right b).actR a a).flip (s.chainCoeff n)
  have hl : l ((P.obj a b).d x) = (P.obj a b).d (l x) := by
    change (P.left a).actL b b _ (((P.left a).obj b).d x) =
      ((P.left a).obj b).d ((P.left a).actL b b (t.chainCoeff n) x)
    simpa only [t.chainCoeff_closed, t.chainCoeff_sgn,
      show (P.left a).actL b b 0 x = 0 from map_zero (((P.left a).actL b b).flip x),
      zero_add] using ((P.left a).d_actL b b (t.chainCoeff n) x).symm
  have hr : r ((P.obj a b).d x) = (P.obj a b).d (r x) := by
    change (P.right b).actR a a (((P.right b).obj a).d x) _ =
      ((P.right b).obj a).d ((P.right b).actR a a x (s.chainCoeff n))
    simpa only [s.chainCoeff_closed, map_zero, add_zero] using
      ((P.right b).d_actR a a x (s.chainCoeff n)).symm
  exact (congrArg₂ (fun u v : (P.obj a b).V => u - v) hl hr).trans
    (map_sub (P.obj a b).d (l x) (r x)).symm

/-- The end difference on total cohomology, including readings in nonzero
bidegrees (X l.2064–2068). -/
def endDifferenceH (P : Bimodule E D) (n : ℤ) : Module.End k (P.obj a b).H :=
  mapTotalH (endDifference s t P n) (endDifference_comm s t P n)

private theorem difference_pair {P Q : Bimodule E D} (f : P.Hom Q) (n : ℤ)
    (x : (P.obj a b).V) (y : (Q.obj a b).V) :
    endDifference s t f.cofiber n (x, y) = (endDifference s t P n x, endDifference s t Q n y) :=
  congrArg (fun z => z - ((P.right b).actR a a x (s.chainCoeff n),
                           (Q.right b).actR a a y (s.chainCoeff n)))
    ((LeftModule.cone_actL (f.left a) b b (t.chainCoeff n) x y).trans
      (congrArg (fun u => ((P.left a).actL b b u x, (Q.left a).actL b b (t.chainCoeff n) y))
        (t.chainCoeff_sgn n)))

private theorem incl_difference {P Q : Bimodule E D} (f : P.Hom Q) (n : ℤ) :
    Function.Semiconj (coneIncl (f.app a b)).mapH (endDifferenceH s t Q n)
      (endDifferenceH s t f.cofiber n) := fun ξ => by
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact GComplex.cls_congr _ _ _ ((difference_pair s t f n 0 x).trans
    (congrArg (fun z => (z, endDifference s t Q n x)) (map_zero _))).symm

private theorem connecting_difference {P Q : Bimodule E D} (f : P.Hom Q) (n : ℤ) :
    Function.Semiconj (coneConnecting (f.app a b)) (endDifferenceH s t f.cofiber n)
      (endDifferenceH s t P n) := fun ξ => by
  obtain ⟨⟨x, y⟩, hx, rfl⟩ := exists_cls ξ
  exact GComplex.cls_congr _ _ _ (congrArg Prod.fst (difference_pair s t f n x y))

/-- If every class on the two earlier terms is killed by some iterate of the
signed difference, the same holds on the cofiber (X l.2238–2242). -/
theorem endDifferenceH_cofiber_locallyNilpotent {P Q : Bimodule E D} (f : P.Hom Q) (n : ℤ)
    (hP : ∀ x, ∃ i : ℕ, (endDifferenceH s t P n)^[i] x = 0)
    (hQ : ∀ y, ∃ j : ℕ, (endDifferenceH s t Q n)^[j] y = 0)
    (z : (f.cofiber.obj a b).H) : ∃ m : ℕ, (endDifferenceH s t f.cofiber n)^[m] z = 0 :=
  let ι := (coneIncl (f.app a b)).mapH
  let δ := coneConnecting (f.app a b)
  let θ := endDifferenceH s t f.cofiber n
  let ⟨i, hi⟩ := hP (δ z)
  let ⟨y, hy⟩ := (exact_coneIncl_coneConnecting (f.app a b) (θ^[i] z)).mp
    (((connecting_difference s t f n).iterate_right i z).trans hi)
  let ⟨j, hj⟩ := hQ y
  ⟨j + i, (Function.iterate_add_apply θ j i z).trans
    ((congrArg θ^[j] hy.symm).trans (((incl_difference s t f n).iterate_right j y).symm.trans
      ((congrArg ι hj).trans (map_zero ι))))⟩

/-- The original geometric relation and its smaller-bar relation force the
corresponding exterior difference into every support prime of the width
cofiber with the indicated scalar reading (X l.2238–2242). -/
theorem mem_prime_widthCofiber_of_endDifference (J : DGFunctor C D) (P : Bimodule E D)
    (n : ℤ) {R : Type*} [CommRing R] [Module R ((J.widthCofiber P).obj a b).H]
    (r : R) (hr : ∀ z, endDifferenceH s t (J.widthCofiber P) n z = r • z)
    (hBar : ∀ x, ∃ i : ℕ,
      (endDifferenceH s t ((P.restrictTarget J).tensor (Bimodule.ofFunctor J)) n)^[i] x = 0)
    (hP : ∀ x, ∃ i : ℕ, (endDifferenceH s t P n)^[i] x = 0)
    {p : PrimeSpectrum R} (hp : p ∈ Module.support R ((J.widthCofiber P).obj a b).H) :
    r ∈ p.asIdeal :=
  mem_of_mem_support_of_locallyNilpotent (M := ((J.widthCofiber P).obj a b).H) (fun z =>
    let ⟨m, hm⟩ := endDifferenceH_cofiber_locallyNilpotent s t (J.widthCounit P) n hBar hP z
    ⟨m, (smul_iterate_apply r m z).symm.trans
      ((congrArg (fun f => f^[m] z) (funext hr).symm).trans hm)⟩) hp

end ExoticS4.SignedSweepReading
