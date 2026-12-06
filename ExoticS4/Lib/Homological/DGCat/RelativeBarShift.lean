/-
Degree shifts for the layer estimate in III.1 (X l.3808–3811, 8150–8152).
-/
module

public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Strict.BarFirst

/-!
# Testing at an arbitrary lower bound

Moving the quantum grading of the right coefficient commutes with testing by
the two-sided bar. This lets the bound-one cofiber test be applied repeatedly
to right modules whose diagonal lower bound has already increased.
-/

@[expose] public section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k]

/-- The diagonal lower bound is equivalent to bounding every homogeneous low-degree cycle. -/
theorem cohGE_iff_cycle_bounds (A : GComplex k) (n : ℤ) :
    A.CohGE n ↔ ∀ h q : ℤ, h + q < n →
      ∀ x ∈ A.deg h q, A.d x = 0 → ∃ y, A.d y = x := by
  constructor
  · intro H h q hn x hx hd
    have hm : A.cls x hd ∈ A.Hδ (h + q) :=
      Submodule.mem_iSup_of_mem h
        (show A.cls x hd ∈ A.Hdeg h (h + q - h) from
          ⟨⟨x, hd⟩, by
            change x ∈ A.deg h (h + q - h)
            simpa only [add_sub_cancel_left] using hx, rfl⟩)
    rw [H (h + q) hn, Submodule.mem_bot] at hm
    exact (cls_eq_zero_iff_exists A x hd).1 hm
  · intro H j hj
    apply eq_bot_iff.2
    refine iSup_le fun h η hη => ?_
    obtain ⟨⟨x, hd⟩, hx, rfl⟩ := hη
    exact (Submodule.mem_bot k).2 ((cls_eq_zero_iff_exists A x hd).2
      (H h (j - h) (by omega) x hx hd))

/-- A quantum shift moves the diagonal lower bound by the same amount. -/
theorem qshift_cohGE_iff (A : GComplex k) (j n : ℤ) :
    (A.qshift j).CohGE n ↔ A.CohGE (n - j) := by
  rw [cohGE_iff_cycle_bounds, cohGE_iff_cycle_bounds]
  constructor
  · intro H h q hn x hx hd
    have hx' : x ∈ (A.qshift j).deg h (q + j) := by
      change x ∈ A.deg h (q + j - j)
      rwa [add_sub_cancel_right]
    exact H h (q + j) (by omega) x hx' hd
  · intro H h q hn x hx hd
    exact H h (q - j) (by omega) x hx hd

/-- A homological suspension lowers the diagonal bound by one. -/
theorem shift_cohGE_iff (A : GComplex k) (n : ℤ) :
    A.shift.CohGE n ↔ A.CohGE (n + 1) := by
  rw [cohGE_iff_cycle_bounds, cohGE_iff_cycle_bounds]
  constructor
  · intro H h q hn x hx hd
    have hx' : x ∈ A.shift.deg (h - 1) q := by
      change x ∈ A.deg (h - 1 + 1) q
      rwa [sub_add_cancel]
    have hd' : A.shift.d x = 0 := by
      change -A.d x = 0
      rw [hd, neg_zero]
    obtain ⟨y, hy⟩ := H (h - 1) q (by omega) x hx' hd'
    exact ⟨-y, (map_neg _ _).trans hy⟩
  · intro H h q hn x hx hd
    change -A.d x = 0 at hd
    obtain ⟨y, hy⟩ := H (h + 1) q (by omega) x hx (neg_eq_zero.mp hd)
    exact ⟨-y, by change -A.d (-y) = x; rw [map_neg, neg_neg, hy]⟩

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Quantum regrading of a right dg module, with its original action and differential. -/
@[reducible] def RightModule.qshift (M : C.RightModule) (j : ℤ) : C.RightModule where
  obj c := (M.obj c).qshift j
  act a b :=
    { f := (M.act a b).f
      comm := (M.act a b).comm
      deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ m f hm hf =>
        M.actR_mem a b (q₁ := q₁ - j) hm hf (by omega) (by omega) }
  act_id := M.act_id
  act_act := M.act_act

/-- The identity on values, from a right module to its quantum regrading. -/
def qshiftId (M : C.RightModule) (j : ℤ) (c : C.Obj) :
    (M.obj c).V →ₗ[k] ((M.qshift j).obj c).V :=
  LinearMap.id

private def qshiftIdInv (M : C.RightModule) (j : ℤ) (c : C.Obj) :
    ((M.qshift j).obj c).V →ₗ[k] (M.obj c).V :=
  LinearMap.id

/-- The quantum shift of the first factor commutes with the two-sided bar. -/
noncomputable def barTensorQshift (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    GComplex.Hom ((barTensor M L).qshift j) (barTensor (M.qshift j) L) where
  f := barMapFirst (qshiftId M j) L
  comm := by
    have h := barMapFirst_d (qshiftId M j) 0 (qshiftId M j)
      (fun _ x => (zero_add _).symm) (fun _ _ => rfl) (fun _ _ _ _ => rfl) L
    have hz : barMapFirst (M := M) (M' := M.qshift j) 0 L = 0 :=
      (barMapFirstLinear M (M.qshift j) L).map_zero
    rw [hz, zero_add] at h
    exact h.symm
  deg_le h q x hx := by
    have he c a b (y : (M.obj c).V) (hy : y ∈ (M.obj c).deg a b) :
        qshiftId M j c y ∈ ((M.qshift j).obj c).deg (0 + a) (j + b) := by
      change y ∈ (M.obj c).deg (0 + a) (j + b - j)
      simpa only [zero_add, add_sub_cancel_left] using hy
    have hy := barMapFirst_bideg 0 j (qshiftId M j) he L h (q - j) x hx
    change barMapFirst (qshiftId M j) L x ∈ (barTensor (M.qshift j) L).deg h q
    rw [zero_add, show j + (q - j) = q by omega] at hy
    exact hy

/-- Regrading at the endpoint changes no bar chains. -/
theorem barTensorQshift_bijective (M : C.RightModule) (L : C.LeftModule) (j : ℤ) :
    Function.Bijective (barTensorQshift M L j).f := by
  have h := (barMapFirst_comp (qshiftIdInv M j) (qshiftId M j) L).trans (barMapFirst_id M L)
  have h' := (barMapFirst_comp (qshiftId M j) (qshiftIdInv M j) L).trans
    (barMapFirst_id (M.qshift j) L)
  have hl : Function.LeftInverse
      (fun x => barMapFirst (qshiftIdInv M j) L x) (fun x => barMapFirst (qshiftId M j) L x) :=
    fun x => LinearMap.congr_fun h x
  have hr : Function.RightInverse
      (fun x => barMapFirst (qshiftIdInv M j) L x) (fun x => barMapFirst (qshiftId M j) L x) :=
    fun x => LinearMap.congr_fun h' x
  exact ⟨hl.injective, hr.surjective⟩

/-- Testing with a quantum-regraded right module shifts the lower bound of the tested bar. -/
theorem barTensor_qshift_cohGE_iff (M : C.RightModule) (L : C.LeftModule) (j n : ℤ) :
    (barTensor (M.qshift j) L).CohGE n ↔ (barTensor M L).CohGE (n - j) := by
  have h := (barTensorQshift M L j).quasiIso_of_bijective (barTensorQshift_bijective M L j)
  refine Iff.trans ?_ (GComplex.qshift_cohGE_iff (barTensor M L) j n)
  exact ⟨fun hB => GComplex.CohGE.of_injective _ h.1 hB,
    fun hA => GComplex.CohGE.of_surjective _ h.2 hA⟩

/-- A left module of relative bound `d` adds `d` to any diagonal lower bound
on the right module (X l.3808–3811). -/
theorem LeftModule.HasRelativeBound.add_test_bound {L : C.LeftModule} {d n : ℤ}
    (hL : L.HasRelativeBound d) (M : C.RightModule) (hM : M.CohGE n) :
    (barTensor M L).CohGE (d + n) := by
  have hM' : (M.qshift (-n)).CohGE 0 := fun c =>
    (GComplex.qshift_cohGE_iff (M.obj c) (-n) 0).2 (by simpa using hM c)
  have h := (barTensor_qshift_cohGE_iff M L (-n) d).1 (hL (M.qshift (-n)) hM')
  simpa only [sub_neg_eq_add] using h

end ExoticS4.DGCat
