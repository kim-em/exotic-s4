module

public import ExoticS4.Paper.SewingWidth
public import ExoticS4.Lib.Homological.DGCat.WidthCounit

/-!
# Adding one geometric width tuple

At X l.2223–2228 two different tuples of the same total width are added
separately. The index below orders by total width and enumerates the finite
set of bounded tuples within a total. Missing tuples give empty transitions.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedInitialSewing

open DGCat Strict
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} (S : MarkedInitialSewing Y P)

/-- One marked cut and one colour on that cut (X l.2025–2028). -/
abbrev WidthSite (_ : MarkedInitialSewing Y P) :=
  (Fin 11 × Fin Y.geometry.numColors) ⊕
    (Σ j : Fin 3, Fin (3 * (pin.marking j).genus - 3) × Fin (P.geometry j).geometry.numColors)

/-- All the actual tangle widths on the exterior and the three marked pages
(X l.2025–2028, 2223). -/
def widthTuple (a : S.localized.Obj) : S.WidthSite → ℕ
  | .inl (e, i) => S.slotWidth a e i
  | .inr ⟨j, e, i⟩ => S.cuffWidth a j e i

theorem sum_widthTuple (a : S.localized.Obj) : ∑ i, S.widthTuple a i = S.totalWidth a := by
  simp [widthTuple, totalWidth, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]

/-- First index reserved for tuples of a given total (X l.2223–2224). -/
def blockStart (I : Type) [Fintype I] : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart I n + Fintype.card (I → Fin (n + 1))

private theorem blockStart_strict (I : Type) [Fintype I] : StrictMono (blockStart I) :=
  strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (Fintype.card_pos (α := I → Fin (n + 1)))

/-- Enumerate the bounded tuples in one total-width block (X l.2223–2224). -/
def tupleIndex {I : Type} [Fintype I] (n : ℕ) (v : I → Fin (n + 1)) : ℕ :=
  blockStart I n + (Fintype.equivFin _ v).val

private theorem tupleIndex_lt {I : Type} [Fintype I] {n m : ℕ} (h : n < m)
    (v : I → Fin (n + 1)) (w : I → Fin (m + 1)) : tupleIndex n v < tupleIndex m w :=
  calc tupleIndex n v < blockStart I (n + 1) := Nat.add_lt_add_left (Fintype.equivFin _ v).isLt _
       _ ≤ blockStart I m := (blockStart_strict I).monotone h
       _ ≤ tupleIndex m w := Nat.le_add_right _ _

private theorem tupleIndex_eq {I : Type} [Fintype I] {n m : ℕ} (v : I → Fin (n + 1))
    (w : I → Fin (m + 1)) (h : tupleIndex n v = tupleIndex m w) : ∀ i, (v i).val = (w i).val :=
  have nm : n = m := le_antisymm (le_of_not_gt fun h' => (tupleIndex_lt h' w v).ne h.symm)
    (le_of_not_gt fun h' => (tupleIndex_lt h' v w).ne h)
  by
    subst m
    exact fun i => congrArg (fun q : I → Fin (n + 1) => (q i).val)
      ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (n := blockStart I n) h)))

/-- Each marked component lies between zero and the total width (X l.2223–2224). -/
def boundedTuple (a : S.localized.Obj) : S.WidthSite → Fin (S.totalWidth a + 1) :=
  fun i => ⟨S.widthTuple a i, Nat.lt_succ_of_le ((Finset.single_le_sum
    (f := S.widthTuple a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (S.sum_widthTuple a))⟩

/-- Index of the actual width tuple. Tuples of smaller total width come
first, with one index per tuple within the same total (X l.2223–2225). -/
def widthIndex (a : S.localized.Obj) : ℕ :=
  tupleIndex (S.totalWidth a) (S.boundedTuple a)

theorem widthIndex_lt_of_totalWidth_lt {a b : S.localized.Obj} (h : S.totalWidth a < S.totalWidth b) :
    S.widthIndex a < S.widthIndex b := tupleIndex_lt h _ _

theorem widthTuple_eq_of_widthIndex_eq {a b : S.localized.Obj} (h : S.widthIndex a = S.widthIndex b) :
    S.widthTuple a = S.widthTuple b := funext (tupleIndex_eq _ _ h)

private theorem tupleIndex_congr {I : Type} [Fintype I] {n m : ℕ}
    (v : I → Fin (n + 1)) (w : I → Fin (m + 1)) (hn : n = m)
    (h : ∀ i, (v i).val = (w i).val) : tupleIndex n v = tupleIndex m w := by
  subst m
  exact congrArg (tupleIndex n) (funext fun i => Fin.ext (h i))

theorem widthIndex_eq_iff {a b : S.localized.Obj} :
    S.widthIndex a = S.widthIndex b ↔ S.widthTuple a = S.widthTuple b :=
  ⟨S.widthTuple_eq_of_widthIndex_eq, fun h => tupleIndex_congr _ _
    ((S.sum_widthTuple a).symm.trans ((congrArg (fun v : S.WidthSite → ℕ => ∑ i, v i) h).trans
      (S.sum_widthTuple b))) (congrFun h)⟩

/-- A strict drop at one cut and colour with no increase elsewhere lands
strictly earlier, regardless of the enumeration of the block (X l.2235–2237). -/
theorem widthIndex_lt_of_component_drop {a b : S.localized.Obj} (i : S.WidthSite)
    (hi : S.widthTuple a i < S.widthTuple b i)
    (h : ∀ j, S.widthTuple a j ≤ S.widthTuple b j) : S.widthIndex a < S.widthIndex b :=
  S.widthIndex_lt_of_totalWidth_lt (by
    rw [← S.sum_widthTuple, ← S.sum_widthTuple]
    exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩)

/-- At an earlier geometric index some component misses the new bound, even
within a tie in total width (X l.2223–2237). -/
theorem exists_width_deficit {old new : S.localized.Obj}
    (h : S.widthIndex old < S.widthIndex new) :
    ∃ i, S.widthTuple old i < S.widthTuple new i := by
  by_contra! hle
  have ne := mt S.widthIndex_eq_iff.mpr h.ne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact h.asymm (S.widthIndex_lt_of_component_drop i (lt_of_le_of_ne (hle i) hi.symm) hle)

/-- For an arrow between a new and an old geometric index, use the commutative
end symbol ring on its total cohomology. At a deficit the old coefficient is
zero by the pole bound, so the end comparison gives the assumption below
(F l.2482–2499). The product over sites (with 1 at inactive sites) kills every
class up to a class-dependent power (X l.2235–2242). -/
theorem widthProduct_torsion {old new : S.localized.Obj} (h : S.widthIndex old < S.widthIndex new)
    {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] (θ : S.WidthSite → A)
    (deficit : ∀ i, S.widthTuple old i < S.widthTuple new i →
      ∀ v : V, ∃ n : ℕ, θ i ^ n • v = 0) (v : V) :
    ∃ n : ℕ, (∏ i, θ i) ^ n • v = 0 := by
  obtain ⟨i, hi⟩ := S.exists_width_deficit h
  obtain ⟨n, hn⟩ := deficit i hi v
  obtain ⟨b, hb⟩ := pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem θ (Finset.mem_univ i)) n
  exact ⟨n, by rw [hb, mul_comm, mul_smul, hn, smul_zero]⟩

private theorem tupleIndex_zero {I : Type} [Fintype I] (v : I → Fin (0 + 1)) :
    tupleIndex 0 v = 0 :=
  have h := (Fintype.equivFin _ v).isLt
  have card : Fintype.card (I → Fin (0 + 1)) = 1 := by simp
  show 0 + _ = 0 from by omega

private theorem tupleIndex_le_zero_iff {I : Type} [Fintype I] (n : ℕ) (v : I → Fin (n + 1)) :
    tupleIndex n v ≤ 0 ↔ n ≤ 0 := by
  cases n with
  | zero => simp [tupleIndex_zero]
  | succ n =>
    have lt := tupleIndex_lt (Nat.zero_lt_succ n) (fun _ : I => (0 : Fin 1)) v
    rw [tupleIndex_zero] at lt
    exact iff_of_false (Nat.not_le_of_lt lt) (Nat.not_succ_le_zero n)

/-- The first stage consists of exactly the width-zero geometric arguments
and hence has the original cap restrictions (X l.2027–2028, 2223–2225). -/
theorem zero_iff_widthIndex_le_zero (a : S.localized.Obj) : S.Zero a ↔ S.widthIndex a ≤ 0 :=
  (S.zero_iff_totalWidth_le_zero a).trans (tupleIndex_le_zero_iff _ _).symm

/-- At each transition the marked complex is the full restricted sewing on
the new bound. The maps are the geometric bar inclusions (X l.2223–2228,
2244–2245). -/
theorem zeroIncl_quasiIso_of_tupleSteps
    (steps : ∀ n, (fullBarMap S.pos S.neg
      (P := fun a => S.widthIndex a ≤ n) (Q := fun a => S.widthIndex a ≤ n + 1)
      (fun _ h => h.trans (Nat.le_succ n))).QuasiIso) : S.zeroIncl.QuasiIso :=
  S.zeroIncl_quasiIso_of_indexBarMaps S.widthIndex S.zero_iff_widthIndex_le_zero steps

/-- A refined step includes the full subcategory through the previous tuple
into the one through the next tuple (X l.2223–2225). -/
def tupleInclusion (n : ℕ) :
    DGFunctor (S.localized.fullSubcategory (fun a => S.widthIndex a ≤ n))
      (S.localized.fullSubcategory (fun a => S.widthIndex a ≤ n + 1)) :=
  fullSubcategoryMap fun _ h => h.trans (Nat.le_succ n)

/-- The diagonal triangle at a single geometric tuple (X l.2225–2228). -/
def tupleCofiber (n : ℕ) :=
  (S.tupleInclusion n).widthCofiber (Bimodule.diagonal _)

/-- A surviving Hom has two new endpoints, both carrying the unique tuple
at this transition (X l.2226–2228, 2238–2240). -/
theorem new_indices_of_nonacyclic (n : ℕ)
    (a b : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).Obj)
    (h : ¬ ((S.tupleCofiber n).obj a b).Acyclic) :
    S.widthIndex a.val = n + 1 ∧ S.widthIndex b.val = n + 1 := by
  let incl (c : S.localized.Obj) (hc : S.widthIndex c ≤ n) : S.widthIndex c ≤ n + 1 :=
    hc.trans (Nat.le_succ n)
  have ha (old : S.widthIndex a.val ≤ n) := h
    (fullSubcategoryMap_diagonal_acyclic (B := S.localized) incl ⟨a.val, old⟩ b).1
  have hb (old : S.widthIndex b.val ≤ n) := h
    (fullSubcategoryMap_diagonal_acyclic (B := S.localized) incl ⟨b.val, old⟩ a).2
  exact ⟨Nat.le_antisymm a.property (Nat.lt_of_not_ge ha),
    Nat.le_antisymm b.property (Nat.lt_of_not_ge hb)⟩

private theorem positive_site_of_new {n : ℕ} (a : S.localized.Obj)
    (ha : S.widthIndex a = n + 1) :
    ∃ i : S.WidthSite, ∀ c : S.localized.Obj, S.widthIndex c = n + 1 → 0 < S.widthTuple c i := by
  have pos : ∃ i, 0 < S.widthTuple a i := by
    by_contra! hz
    have zero : S.Zero a := ⟨fun e i => Nat.eq_zero_of_le_zero (hz (.inl (e, i))),
      fun j e i => Nat.eq_zero_of_le_zero (hz (.inr ⟨j, e, i⟩))⟩
    have := (S.zero_iff_widthIndex_le_zero a).mp zero
    omega
  obtain ⟨i, hi⟩ := pos
  exact ⟨i, fun c hc => (congrFun (S.widthTuple_eq_of_widthIndex_eq (hc.trans ha.symm)) i).symm ▸ hi⟩

/-- If pairing the step with both caps survives, there is a specific cut and
colour positive at every newly added object. Thus the leading coefficient
test may use the same site throughout this step (X l.2228–2237). -/
theorem positive_site_of_tuplePairing (n : ℕ)
    (M : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).RightModule)
    (L : (S.localized.fullSubcategory (fun x => S.widthIndex x ≤ n + 1)).LeftModule)
    (h : ¬ (barTensor M ((S.tupleCofiber n).tensorLeft L)).Acyclic) :
    ∃ i : S.WidthSite, ∀ c : S.localized.Obj, S.widthIndex c = n + 1 → 0 < S.widthTuple c i := by
  have ex : ∃ a b, ¬ ((S.tupleCofiber n).obj a b).Acyclic := by
    by_contra! hall
    exact h (barTensor_acyclic _ _ fun b => barTensor_acyclic_right _ _ fun a => hall a b)
  obtain ⟨a, b, hab⟩ := ex
  have ha := (S.new_indices_of_nonacyclic n a b hab).1
  exact S.positive_site_of_new a.val ha

/-- Failure of the actual geometric bar map also locates a single common
positive component, before identifying its cone with any dg quotient
(X l.2223–2228, 2242–2245). -/
theorem positive_site_of_tupleStep_failure (n : ℕ)
    (h : ¬ (fullBarMap S.pos S.neg
      (P := fun a => S.widthIndex a ≤ n) (Q := fun a => S.widthIndex a ≤ n + 1)
      (fun _ hc => hc.trans (Nat.le_succ n))).QuasiIso) :
    ∃ i : S.WidthSite, ∀ c : S.localized.Obj, S.widthIndex c = n + 1 → 0 < S.widthTuple c i := by
  have ex : ∃ c, S.widthIndex c = n + 1 := by
    by_contra! he
    apply h
    exact fullBarMap_quasiIso_of_iff _ _ _ fun a => ⟨fun ha => ha.trans (Nat.le_succ n),
      fun ha => Nat.le_of_lt_succ (lt_of_le_of_ne ha (he a))⟩
  obtain ⟨a, ha⟩ := ex
  exact S.positive_site_of_new a ha

end ExoticS4.MarkedInitialSewing
