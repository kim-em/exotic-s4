module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Homological.DGCat.BarLengthPage
public import ExoticS4.Lib.Strict.BarReassociate

/-!
# Exterior sweep coefficients on a strict cap sewing

An old-end evaluation of a signed sweep cycle gives a closed, even arrow.
If that end is retained by a strict cap bimodule, its action inserts the
arrow on the corresponding cap of every bar string (F l.2748–2756,
3020–3021, X l.2062–2072).
-/

@[expose] public noncomputable section

namespace ExoticS4.SignedSweepReading

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {A : GComplex k} (R : SignedSweepReading A)

/-- The actual representative obtained by applying the old-end evaluation
to the signed cycle (F l.2505–2543). -/
def chainCoeff (n : ℤ) : A.V := R.place.f (R.cycle n).val

/-- Evaluation preserves the closed signed representative (F l.2505–2543). -/
theorem chainCoeff_closed (n : ℤ) : A.d (R.chainCoeff n) = 0 :=
  R.place.map_closed (R.cycle n).property

/-- The representative has the bidegree of the corresponding Laurent
coefficient (F l.2472–2484). -/
theorem chainCoeff_deg (n : ℤ) : R.chainCoeff n ∈ A.deg (-2 * n) (2 * n) :=
  R.place.deg_le _ _ (R.cycle_deg n)

/-- Paired coefficients have even homological degree (F l.2472–2484). -/
theorem chainCoeff_sgn (n : ℤ) : A.sgn (R.chainCoeff n) = R.chainCoeff n := by
  simp only [A.sgn_deg _ _ _ (R.chainCoeff_deg n), show (-2 : ℤ) * n = 2 * (-n) by ring,
    Int.negOnePow_two_mul, Units.val_one, one_zsmul]

/-- The cycle used for the bar lift represents the specified sweep
coefficient (F l.2472–2484, 2505–2543). -/
theorem coeff_eq_chainCoeff (n : ℤ) : R.coeff n = A.cls (R.chainCoeff n)
    (R.chainCoeff_closed n) :=
  R.place.mapH_cls _ _

section CapActions

variable {E C F : DGCat k} (P : Bimodule E C) (Q : Bimodule C F) (a : E.Obj) (b : F.Obj)

local notation "M" => Q.right b
local notation "Ncap" => P.left a
local notation "B" => barTensor (M) (Ncap)

/-- Lift a signed reading at the target exterior to the first cap factor
(F l.2748–2756, 3020–3021). -/
def liftLeft (T : SignedSweepReading (F.Hom b b)) (n : ℤ) : (B).V →ₗ[k] (B).V :=
  P.barActL Q a b b (T.chainCoeff n)

/-- Lift a signed reading at the source exterior to the last cap factor
(F l.2748–2756, 3020–3021). -/
def liftRight (T : SignedSweepReading (E.Hom a a)) (n : ℤ) : (B).V →ₗ[k] (B).V :=
  (P.barActR (M) a a).flip (T.chainCoeff n)

/-- The left exterior lift commutes with the full signed differential
(F l.2748–2756, 3020–3021). -/
theorem liftLeft_comm (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (x : (B).V) :
    T.liftLeft P Q a b n ((B).d x) = (B).d (T.liftLeft P Q a b n x) := by
  change P.barActL Q a b b (T.chainCoeff n) ((P.tensorObj Q a b).d x) =
    (P.tensorObj Q a b).d (P.barActL Q a b b (T.chainCoeff n) x)
  simpa only [T.chainCoeff_closed, T.chainCoeff_sgn,
    show P.barActL Q a b b 0 x = 0 from LinearMap.congr_fun (map_zero (P.barActL Q a b b)) x,
    zero_add] using (P.d_barActL Q a b b (T.chainCoeff n) x).symm

/-- The right exterior lift commutes with the full signed differential
(F l.2748–2756, 3020–3021). -/
theorem liftRight_comm (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (x : (B).V) :
    T.liftRight P Q a b n ((B).d x) = (B).d (T.liftRight P Q a b n x) := by
  simpa only [liftRight, LinearMap.flip_apply, T.chainCoeff_closed, map_zero, add_zero] using
    (P.d_barActR (M) a a x (T.chainCoeff n)).symm

/-- The two readings act independently on the two cap factors
(F l.2995–2999, 3020–3021). -/
theorem lifts_commute (U : SignedSweepReading (F.Hom b b))
    (T : SignedSweepReading (E.Hom a a)) (m n : ℤ) (x : (B).V) :
    U.liftLeft P Q a b m (T.liftRight P Q a b n x) =
      T.liftRight P Q a b n (U.liftLeft P Q a b m x) :=
  P.barActL_barActR Q a a b b (U.chainCoeff m) x (T.chainCoeff n)

/-- On each length of the ground bar the target reading acts on the first
cap, with the other factors retained (F l.2748–2756, 3020–3021). -/
theorem liftLeft_incl (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (s : ℕ)
    (x : (barLayer (M) (Ncap) s).V) :
    T.liftLeft P Q a b n (barLayerIncl (M) (Ncap) s x) =
      barLayerIncl (M) (Ncap) s
        (mapFirstLayerW (fun d => (Q.left d).actL b b (T.chainCoeff n)) (barT (Ncap) s) x) :=
  (P.barActL_apply Q a b b _ _).trans (barMapFirst_incl _ (Ncap) s x)

/-- On each length of the ground bar the source reading acts on the last
cap, with the other factors retained (F l.2748–2756, 3020–3021). -/
theorem liftRight_incl (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (s : ℕ)
    (x : (barLayer (M) (Ncap) s).V) :
    T.liftRight P Q a b n (barLayerIncl (M) (Ncap) s x) =
      barLayerIncl (M) (Ncap) s
        (mapLayer false (M) (L := Ncap) (L' := Ncap)
          (fun d => ((P.right d).actR a a).flip (T.chainCoeff n)) s x) :=
  (P.barActR_apply (M) a a _ _).trans (barMapV_incl false (M) _ s x)

/-- The target reading preserves the actual length filtration
(F l.2748–2756, 3020–3021). -/
theorem liftLeft_preservesLength (T : SignedSweepReading (F.Hom b b)) (n : ℤ) :
    PreservesLengthLinear (M) (Ncap) (T.liftLeft P Q a b n) :=
  fun s _ hz => barLength_le (M) (Ncap) s
    ((barLength (M) (Ncap) s).comap (T.liftLeft P Q a b n))
    (fun t ht x => show T.liftLeft P Q a b n (barLayerIncl (M) (Ncap) t x) ∈
      barLength (M) (Ncap) s from
      (T.liftLeft_incl P Q a b n t x).symm ▸ barLayerIncl_mem_length (M) (Ncap) ht _) hz

/-- The source reading preserves the actual length filtration
(F l.2748–2756, 3020–3021). -/
theorem liftRight_preservesLength (T : SignedSweepReading (E.Hom a a)) (n : ℤ) :
    PreservesLengthLinear (M) (Ncap) (T.liftRight P Q a b n) :=
  fun s _ hz => barLength_le (M) (Ncap) s
    ((barLength (M) (Ncap) s).comap (T.liftRight P Q a b n))
    (fun t ht x => show T.liftRight P Q a b n (barLayerIncl (M) (Ncap) t x) ∈
      barLength (M) (Ncap) s from
      (T.liftRight_incl P Q a b n t x).symm ▸ barLayerIncl_mem_length (M) (Ncap) ht _) hz

/-- The leading action on a length layer is exactly the target cap action
(F l.3020–3021, X l.2069–2070). -/
theorem liftLeft_top (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (s : ℕ) :
    barTopLinear (M) (Ncap) (T.liftLeft P Q a b n) s =
      mapFirstLayerW (fun d => (Q.left d).actL b b (T.chainCoeff n)) (barT (Ncap) s) :=
  LinearMap.ext fun x =>
    (congrArg (barLayerProj (M) (Ncap) s) (T.liftLeft_incl P Q a b n s x)).trans
      (barLayerProj_incl (M) (Ncap) s _)

/-- The leading action on a length layer is exactly the source cap action
(F l.3020–3021, X l.2069–2070). -/
theorem liftRight_top (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (s : ℕ) :
    barTopLinear (M) (Ncap) (T.liftRight P Q a b n) s =
      mapLayer false (M) (L := Ncap) (L' := Ncap)
        (fun d => ((P.right d).actR a a).flip (T.chainCoeff n)) s :=
  LinearMap.ext fun x =>
    (congrArg (barLayerProj (M) (Ncap) s) (T.liftRight_incl P Q a b n s x)).trans
      (barLayerProj_incl (M) (Ncap) s _)

/-- The target lift induces the action of the specified Laurent coefficient
on the retained end of cohomology (F l.2995–2999, 3020–3021). -/
theorem liftLeft_mapH (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (ξ : (B).H) :
    GComplex.mapTotalH (T.liftLeft P Q a b n) (T.liftLeft_comm P Q a b n) ξ =
      (P.barActLHom Q a b b).mapH₂ (T.coeff n) ξ := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.mapTotalH_cls, T.coeff_eq_chainCoeff]
  exact (GComplex.cls_congr (P.tensorObj Q a b) _ _
    (TensorProduct.lift.tmul (f' := P.barActL Q a b b) (T.chainCoeff n) x).symm).trans
      ((P.barActLHom Q a b b).mapH₂_cls (T.chainCoeff_closed n) hx).symm

/-- The source lift induces the action of the specified Laurent coefficient
on the retained end of cohomology (F l.2995–2999, 3020–3021). -/
theorem liftRight_mapH (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (ξ : (B).H) :
    GComplex.mapTotalH (T.liftRight P Q a b n) (T.liftRight_comm P Q a b n) ξ =
      (P.barActRHom (M) a a).mapH₂ ξ (T.coeff n) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.mapTotalH_cls, T.coeff_eq_chainCoeff, GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ (TensorProduct.lift.tmul _ _).symm

/-- Strict bimodule comparisons carry the target sweep lift, in particular
either arrow of the resolved-cap comparison (F l.3014–3017, 3020–3021). -/
theorem liftLeft_natural {U : Bimodule E F} (φ : Bimodule.Hom (P.tensor Q) U)
    (T : SignedSweepReading (F.Hom b b)) (n : ℤ) (x : (B).V) :
    (φ.app a b).f (T.liftLeft P Q a b n x) =
      (U.left a).actL b b (T.chainCoeff n) ((φ.app a b).f x) :=
  (congrArg (φ.app a b).f
    (Bimodule.BarReassociate.tensor_actL P Q a b b (T.chainCoeff n) x).symm).trans
      (φ.natural_left a b b (T.chainCoeff n) x)

/-- Strict bimodule comparisons carry the source sweep lift, in particular
either arrow of the resolved-cap comparison (F l.3014–3017, 3020–3021). -/
theorem liftRight_natural {U : Bimodule E F} (φ : Bimodule.Hom (P.tensor Q) U)
    (T : SignedSweepReading (E.Hom a a)) (n : ℤ) (x : (B).V) :
    (φ.app a b).f (T.liftRight P Q a b n x) =
      (U.right b).actR a a ((φ.app a b).f x) (T.chainCoeff n) :=
  (congrArg (φ.app a b).f
    (Bimodule.BarReassociate.tensor_actR P Q a a b x (T.chainCoeff n)).symm).trans
      (φ.natural_right a a b x (T.chainCoeff n))

end CapActions

end ExoticS4.SignedSweepReading
