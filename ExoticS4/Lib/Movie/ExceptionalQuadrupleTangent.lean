module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleFamily
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.StdBasis

/-!
# Affine MM10 catalogue admission

F lines 596–601 and Bar-Natan Figure 12. Use the four independent sheet
equations as linear coordinates. On each coordinate line only one sheet
equation survives. This is the triple that omits that sheet, so evaluating
outer time and movie height on that line recovers its physical height slope.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple.Tangent

open Function

/-- The four signed defining equations, indexed by the physical sheets. -/
abbrev Rows := Fin 4 → ℝ
/-- Outer time, movie height and the two planar coordinates. -/
abbrev Space := (ℝ × ℝ) × Plane

/-- In physical order the reference triples omit sheets 3, 1, 0 and 2. -/
def Ordered (l : Rows) : Prop := l 3 < l 1 ∧ l 1 < l 0 ∧ l 0 < l 2

/-- Relabel physical sheets only after sorting their measured slopes. -/
theorem exists_ordered_labels (l : Rows) (hl : Injective l) :
    ∃ π : Equiv.Perm (Fin 4), Ordered (l ∘ π) := by
  let rank : Equiv.Perm (Fin 4) :=
    { toFun := ![2,1,3,0], invFun := ![3,1,0,2], left_inv := by decide, right_inv := by decide }
  let σ := Tuple.sort l
  have hs : StrictMono (l ∘ σ) := (Tuple.monotone_sort l).strictMono_of_injective
    (hl.comp σ.injective)
  exact ⟨rank.trans σ, hs (show (0 : Fin 4) < 1 by decide),
    hs (show (1 : Fin 4) < 2 by decide), hs (show (2 : Fin 4) < 3 by decide)⟩

/-- The temporal and planar slope parameters recovered from four ordered
physical event slopes. -/
def temporal (l : Rows) := (l 0 - l 3) / (l 2 - l 0)
/-- Fourth planar sheet slope reconstructed from the measured triple heights. -/
def planar (l : Rows) := temporal l * ((l 2 - l 1) / (l 1 - l 3))
/-- Common positive clock scale of the reference chart. -/
def heightScale (l : Rows) := 1 / (temporal l * (l 2 - l 3))

/-- The reconstructed model lies in the positive reference chamber and its
physical height change is increasing. -/
theorem moduli (l : Rows) (hl : Ordered l) :
    0 < temporal l ∧ 1 < planar l ∧ 0 < heightScale l := by
  obtain ⟨h31,h10,h02⟩ := hl
  have hr : 0 < temporal l := div_pos (by linarith) (by linarith)
  refine ⟨hr, ?_, div_pos one_pos (mul_pos hr (by linarith))⟩
  unfold planar temporal
  rw [div_mul_div_comm, lt_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith only [mul_pos (sub_pos.mpr h10) (sub_pos.mpr (h31.trans (h10.trans h02)))]

/-- The two moduli reproduce all four physical triple heights after the same
height translation and positive rescaling at each fixed outer time. -/
theorem calibrates (l : Rows) (hl : Ordered l) (i : Fin 4) :
    heightScale l * (l i - l 3) = heightSlopeTriple (planar l) (temporal l) 1 i := by
  obtain ⟨h31,h10,h02⟩ := hl
  have hA : l 2 - l 3 ≠ 0 := by linarith
  have hB : l 0 - l 3 ≠ 0 := by linarith
  have hC : l 2 - l 0 ≠ 0 := by linarith
  have hD : l 1 - l 3 ≠ 0 := by linarith
  have hm := moduli l ⟨h31,h10,h02⟩
  have h2 : planar l + temporal l ≠ 0 := by linarith [hm.1, hm.2.1]
  have hr : temporal l + 1 ≠ 0 := by linarith [hm.1]
  fin_cases i <;> simp only [heightSlopeTriple]
  · change heightScale l * (l 0 - l 3) = _
    apply (eq_div_iff hr).mpr
    unfold heightScale temporal
    field_simp
    ring
  · change heightScale l * (l 1 - l 3) = _
    apply (eq_div_iff h2).mpr
    unfold heightScale planar temporal
    field_simp
    ring
  · change heightScale l * (l 2 - l 3) = _
    unfold heightScale temporal
    field_simp
  · simp

/-- List the four normal equations in their physical sheet order. -/
def flatten : (Plane × Plane) ≃ₗ[ℝ] Rows where
  toFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  invFun v := ((v 0,v 1),(v 2,v 3))
  left_inv _ := rfl
  right_inv _ := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

/-- The actual four signed equations of the affine reference, as one
invertible coordinate map. -/
def reference (m r : ℝ) : Space ≃ₗ[ℝ] Rows := (heightSlopeCoordinates m r).trans flatten

theorem reference_apply (m r : ℝ) (z : Space) (i : Fin 4) :
    reference m r z i = heightSlopeEquation m r z.1.1 z.1.2 i z.2 := by
  fin_cases i <;> rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Read a flag covector on the line of simultaneous vanishing of the other
three signed plane equations. -/
def column (F : E ≃ₗ[ℝ] Rows) (a : E →ₗ[ℝ] ℝ) (i : Fin 4) : ℝ :=
  a (F.symm (Pi.single i 1))

/-- Physical height change per unit outer time along the omitted-sheet triple. -/
def slope (F : E ≃ₗ[ℝ] Rows) (outer height : E →ₗ[ℝ] ℝ) (i : Fin 4) : ℝ :=
  column F height i / column F outer i

/-- Outer time covector in the reference spacetime. -/
def outerRef : Space →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ _ _)
/-- Movie height covector in the reference spacetime. -/
def heightRef : Space →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ _ _)

theorem reference_outer (m r : ℝ) (i : Fin 4) :
    column (reference m r) outerRef i = ![1+r, -(m+r), -r, -1] i := by
  let v : Rows := Pi.single i 1
  change v 0 - m * v 1 + (v 0 - v 1 - v 2) - v 3 - (1-r) * (v 0-v 1-v 2) = _
  fin_cases i <;> norm_num [v, Pi.single_apply] <;> ring

theorem reference_height (m r : ℝ) (i : Fin 4) :
    column (reference m r) heightRef i = ![1, -1, -1, 0] i := by
  let v : Rows := Pi.single i 1
  change v 0 - v 1 - v 2 = _
  fin_cases i <;> norm_num [v, Pi.single_apply]

private theorem reference_regular {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (i : Fin 4) :
    column (reference m r) outerRef i ≠ 0 := by
  fin_cases i <;> simp [reference_outer] <;> linarith

private theorem reference_slope (m r : ℝ) (i : Fin 4) :
    slope (reference m r) outerRef heightRef i = heightSlopeTriple m r 1 i := by
  unfold slope
  rw [reference_outer, reference_height]
  fin_cases i
  · change (1 : ℝ) / (1+r) = 1 / (r+1)
    rw [add_comm]
  · change (-1 : ℝ) / (-(m+r)) = 1 / (m+r)
    simp only [neg_div_neg_eq]
  · change (-1 : ℝ) / (-r) = 1 / r
    simp only [neg_div_neg_eq]
  · norm_num [heightSlopeTriple]

/-- Relabel the four normals and give each its own nonzero defining scale. -/
def matchRows (π : Equiv.Perm (Fin 4)) (k : Rows) (hk : ∀ i, k i ≠ 0) : Rows ≃ₗ[ℝ] Rows where
  toFun v i := k i * v (π i)
  invFun v j := v (π.symm j) / k (π.symm j)
  left_inv v := by ext j; simp [hk]
  right_inv v := by ext i; simp [mul_comm (k i), hk]
  map_add' v w := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp [mul_left_comm]

private theorem matchRows_single (π : Equiv.Perm (Fin 4)) (k : Rows) (hk : ∀ i, k i ≠ 0)
    (i : Fin 4) : matchRows π k hk (Pi.single (π i) 1) = k i • Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j; simp [matchRows]
  · simp [matchRows, h]

private theorem ext_on_triples (F : E ≃ₗ[ℝ] Rows) (π : Equiv.Perm (Fin 4))
    {a b : E →ₗ[ℝ] ℝ} (h : ∀ i, column F a (π i) = column F b (π i)) : a = b := by
  apply ((Pi.basisFun ℝ (Fin 4)).map F.symm).ext
  intro j
  obtain ⟨i, rfl⟩ := π.surjective j
  simpa [column, Pi.basisFun_apply] using h i

/-- A labelled, flag-preserving linear catalogue chart for the whole affine
arrangement. It includes the physical sheet correspondence and the signs of
its defining scales. Movie height increases for each fixed outer parameter. -/
structure ModelChart (F : E ≃ₗ[ℝ] Rows) (outer height : E →ₗ[ℝ] ℝ) where
  /-- Planar slope of the fourth reference sheet. -/
  m : ℝ
  /-- Temporal slope of the fourth reference sheet. -/
  r : ℝ
  chamber : 1 < m ∧ 0 < r
  /-- Reference omission label to physical sheet label. -/
  labels : Equiv.Perm (Fin 4)
  /-- Signed scale for each of the four physical defining functions. -/
  scale : Rows
  nonzero : ∀ i, scale i ≠ 0
  /-- Increasing scale and outer-time shear for physical movie height. -/
  speed : ℝ
  /-- Slope subtracted from physical movie height. -/
  shift : ℝ
  increasing : 0 < speed
  /-- One invertible linear chart for all four projected sheets. -/
  chart : E ≃ₗ[ℝ] Space
  time_eq : ∀ z, (chart z).1.1 = outer z
  height_eq : ∀ z, (chart z).1.2 = speed * (height z - shift * outer z)
  equations : ∀ z i, heightSlopeEquation m r (chart z).1.1 (chart z).1.2 i (chart z).2 =
    scale i * F z (labels i)

/-- Sort the four physical height slopes, recover both reference moduli and
construct the simultaneous flag chart. -/
theorem nonempty_modelChart_of_slopes (F : E ≃ₗ[ℝ] Rows) (outer height : E →ₗ[ℝ] ℝ)
    (ho : ∀ i, column F outer i ≠ 0) (hd : Injective (slope F outer height)) :
    Nonempty (ModelChart F outer height) := by
  obtain ⟨π, hord⟩ := exists_ordered_labels _ hd
  let l := slope F outer height ∘ π
  let G := reference (planar l) (temporal l)
  obtain ⟨hr, hm, ha⟩ := moduli l hord
  have hgo (i : Fin 4) : column G outerRef i ≠ 0 := reference_regular hm hr i
  let k (i : Fin 4) := column F outer (π i) / column G outerRef i
  have hk (i : Fin 4) : k i ≠ 0 := div_ne_zero (ho _) (hgo i)
  have hks (i : Fin 4) : k i * column G outerRef i = column F outer (π i) :=
    div_mul_cancel₀ _ (hgo i)
  let C := F.trans ((matchRows π k hk).trans G.symm)
  have hcol (i : Fin 4) : C (F.symm (Pi.single (π i) 1)) = k i • G.symm (Pi.single i 1) := by
    simp only [C, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, matchRows_single, map_smul]
  have houter : outerRef.comp C.toLinearMap = outer := by
    apply ext_on_triples F π
    intro i
    change outerRef (C (F.symm (Pi.single (π i) 1))) = _
    rw [hcol, map_smul]
    exact hks i
  have hheight : heightRef.comp C.toLinearMap =
      heightScale l • (height - l 3 • outer) := by
    apply ext_on_triples F π
    intro i
    change heightRef (C (F.symm (Pi.single (π i) 1))) =
      heightScale l * (column F height (π i) - l 3 * column F outer (π i))
    rw [hcol, map_smul]
    have href := (reference_slope (planar l) (temporal l) i).trans (calibrates l hord i).symm
    have ht := (div_eq_iff (hgo i)).mp href
    have ht' : l i * column F outer (π i) = column F height (π i) := div_mul_cancel₀ _ (ho _)
    change k i * column G heightRef i = _
    rw [ht, ← ht', ← hks i]
    ring
  refine ⟨⟨planar l, temporal l, ⟨hm,hr⟩, π, k, hk, heightScale l, l 3, ha, C,
    fun z => DFunLike.congr_fun houter z, fun z => DFunLike.congr_fun hheight z, ?_⟩⟩
  intro z i
  rw [← reference_apply]
  change G (G.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The chart identifies the four physical zero sets, including at the central
quadruple and at every noncentral movie height. -/
theorem ModelChart.sheet_iff {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (C : ModelChart F outer height) (z : E) (i : Fin 4) :
    heightSlopeEquation C.m C.r (C.chart z).1.1 (C.chart z).1.2 i (C.chart z).2 = 0 ↔
      F z (C.labels i) = 0 := by simp [C.equations, C.nonzero]

/-- The two fixed-time rank tests on signed normal coordinates. A triple
has no invisible velocity at fixed outer time. A pair has no invisible
velocity when both outer time and movie height are fixed. -/
structure Ranked (F : E ≃ₗ[ℝ] Rows) (outer height : E →ₗ[ℝ] ℝ) : Prop where
  triple : ∀ i (v : E), outer v = 0 → (∀ j : Fin 4, j ≠ i → F v j = 0) → v = 0
  pair : ∀ i j : Fin 4, i ≠ j → ∀ v : E, outer v = 0 → height v = 0 →
    F v i = 0 → F v j = 0 → v = 0

/-- Fixed-time triple rank supplies a physical clock on each omitted-sheet line. -/
theorem Ranked.outer_ne {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (h : Ranked F outer height) (i : Fin 4) : column F outer i ≠ 0 := by
  intro he
  have hz := h.triple i (F.symm (Pi.single i 1)) he (fun j hj => by simp [hj])
  have hx := congrArg (fun z => F z i) hz
  simp at hx

/-- Two different omitted triples share a pair of sheets. Equal physical
height slopes would give the common pair a nonzero invisible still velocity. -/
theorem Ranked.distinct {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (h : Ranked F outer height) : Injective (slope F outer height) := by
  let line (i : Fin 4) := (column F outer i)⁻¹ • F.symm (Pi.single i 1)
  have clk (i : Fin 4) : outer (line i) = 1 := by
    change outer ((column F outer i)⁻¹ • _) = _
    rw [map_smul]
    exact inv_mul_cancel₀ (h.outer_ne i)
  have ht (i : Fin 4) : height (line i) = slope F outer height i := by
    simp [line, slope, column, div_eq_inv_mul]
  have coord (i j : Fin 4) (hj : j ≠ i) : F (line i) j = 0 := by simp [line, hj]
  intro i j hij
  by_contra hn
  have others : ∀ i j : Fin 4, i ≠ j → ∃ k m : Fin 4,
      k ≠ m ∧ k ≠ i ∧ k ≠ j ∧ m ≠ i ∧ m ≠ j := by decide
  obtain ⟨k, m, hkm, hki, hkj, hmi, hmj⟩ := others i j hn
  have he := h.pair k m hkm (line i - line j) (by simp [clk]) (by simp [ht, hij])
    (by simp [coord _ _ hki, coord _ _ hkj]) (by simp [coord _ _ hmi, coord _ _ hmj])
  have hx := congrArg (fun z => F z i) (sub_eq_zero.mp he)
  simp [line, hn, h.outer_ne i] at hx

/-- The rank-safe projected affine MM10 germ always admits a reference model.
Both moduli and the single chart are constructed from the measured flag. -/
theorem nonempty_modelChart_of_rank {F : E ≃ₗ[ℝ] Rows} {outer height : E →ₗ[ℝ] ℝ}
    (h : Ranked F outer height) : Nonempty (ModelChart F outer height) :=
  nonempty_modelChart_of_slopes F outer height h.outer_ne h.distinct

end ExoticS4.Movie.ExceptionalQuadruple.Tangent
