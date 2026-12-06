module

public import ExoticS4.Lib.Annular.MeridionalCut

/-!
# The two geometric slabs of the meridional self-cut

F 263–266 and 574–576 split off a collar before contracting its representable.
The two pieces of the solid torus meet at two meridional disks. A real height
with just one zero disk cannot have opposite signs along the two sides of a
single product core. Cutting its oppositely oriented partner at the same time
does not remove this obstruction on either component (X 1748–1760).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set TauCeti
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Any real height changing sign between two interior levels on a fixed core
has a zero away from the marked disk (F 254–266, X 1752–1756). -/
theorem second_zero_of_opposite_signs (g : C(Circle × X, ℝ)) (x : X)
    {s t : I} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (h : 0 ∈ uIcc (g (close (s, x))) (g (close (t, x)))) :
    ∃ z : Circle, z ≠ 1 ∧ g (z, x) = 0 := by
  obtain ⟨u, hu, he⟩ := intermediate_value_uIcc
    (f := fun v : I => g (close (v, x)))
    (g.continuous.comp
      (close.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn h
  exact ⟨unitToCircle u, fun e => ((unitToCircle_eq_one_iff u).mp e).elim
    (ne_of_gt (hs.trans_le ((uIcc_of_le hst) ▸ hu).1))
    (ne_of_lt (lt_of_le_of_lt ((uIcc_of_le hst) ▸ hu).2 ht)), he⟩

/-- The longitudinal coordinate in the first of the two closed product slabs
(F 574–576). -/
def firstHalf (t : I) : I :=
  ⟨t / 2, unitInterval.div_mem t.property.1 zero_le_two (by linarith [t.property.2])⟩

/-- The longitudinal coordinate in the returning product slab (F 574–576). -/
def secondHalf (t : I) : I :=
  ⟨(1 + t) / 2, unitInterval.div_mem (by linarith [t.property.1]) zero_le_two
    (by linarith [t.property.2])⟩

/-- Include either closed slab in the solid torus, preserving the entire
transverse coordinate (F 574–576, X 1748–1756). -/
def slab (returning : Bool) : C(I × X, Circle × X) :=
  close.comp ⟨fun p => (if returning then secondHalf p.1 else firstHalf p.1, p.2),
    by cases returning <;> dsimp [firstHalf, secondHalf] <;> fun_prop⟩

private theorem same_half {u v : I} (b : Bool) :
    unitToCircle (if b then secondHalf u else firstHalf u) =
      unitToCircle (if b then secondHalf v else firstHalf v) → u = v := by
  intro e
  have h := eq_or_of_unitToCircle_eq e
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Subtype.ext_iff,
    firstHalf, secondHalf, Set.Icc.coe_zero, Set.Icc.coe_one] at h ⊢ <;>
    grind [u.property, v.property]

/-- Each half is a genuine product chart with no identifications inside it. -/
theorem slab_injective (b : Bool) : Function.Injective (slab (X := X) b) :=
  fun _ _ h => Prod.ext (same_half b (congrArg Prod.fst h)) (congrArg (Prod.snd : Circle × X → X) h)

/-- The two charts meet only on the indicated pairs of ends, with the
transverse point fixed on both disks (F 574–576). -/
theorem slab_overlap {p q : I × X} :
    slab false p = slab true q ↔ p.2 = q.2 ∧
      ((p.1 = 1 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 1)) := by
  change close (firstHalf p.1, p.2) = close (secondHalf q.1, q.2) ↔ _
  rw [close_eq_iff]
  simp only [Subtype.ext_iff, firstHalf, secondHalf, Set.Icc.coe_zero, Set.Icc.coe_one]
  grind [p.1.property, q.1.property]

/-- The closed slabs together cover the whole solid torus (F 574–576). -/
theorem slab_cover (p : Circle × X) : ∃ b q, slab b q = p := by
  obtain ⟨u, hu⟩ := unitToCircle_surjective p.1
  by_cases h : (u : ℝ) ≤ 1 / 2
  · let v : I := ⟨2 * u, (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨u.property.1, h⟩⟩
    have e : firstHalf v = u := Subtype.ext (by dsimp [firstHalf, v]; ring)
    exact ⟨false, (v, p.2), Prod.ext ((congrArg unitToCircle e).trans hu) rfl⟩
  · let v : I := ⟨2 * u - 1,
      unitInterval.two_mul_sub_one_mem_iff.mpr ⟨(not_le.mp h).le, u.property.2⟩⟩
    have e : secondHalf v = u := Subtype.ext (by dsimp [secondHalf, v]; ring)
    exact ⟨true, (v, p.2), Prod.ext ((congrArg unitToCircle e).trans hu) rfl⟩

private def glueDomain : C((I × X) ⊕ (I × X), Circle × X) :=
  ⟨Sum.elim (slab false) (slab true), continuous_sum_dom.mpr
    ⟨(slab false).continuous, (slab true).continuous⟩⟩

private theorem glueDomain_surjective : Function.Surjective (glueDomain (X := X)) := by
  intro p
  obtain ⟨b, q, h⟩ := slab_cover p
  cases b
  · exact ⟨.inl q, h⟩
  · exact ⟨.inr q, h⟩

/-- Continuous data on the two slabs sew uniquely when they agree at both
marked disks. The profiles at the two disks can be chosen independently
(F 263–266, 574–576). In particular this applies to the whole normal defining
map of a framed cylinder, as well as to its support. -/
theorem existsUnique_sew_slabs [CompactSpace X] [T2Space X]
    (f g : C(I × X, Y)) (outer : ∀ x, f (0, x) = g (1, x))
    (inner : ∀ x, f (1, x) = g (0, x)) :
    ∃! h : C(Circle × X, Y), h.comp (slab false) = f ∧ h.comp (slab true) = g := by
  let q := glueDomain (X := X)
  have hq := q.continuous.isClosedMap.isQuotientMap q.continuous glueDomain_surjective
  let data : C((I × X) ⊕ (I × X), Y) :=
    ⟨Sum.elim f g, continuous_sum_dom.mpr ⟨f.continuous, g.continuous⟩⟩
  have agree {p r : I × X} (h : slab false p = slab true r) : f p = g r := by
    obtain ⟨h₂, h₁⟩ := slab_overlap.mp h
    rcases p with ⟨t, x⟩
    rcases r with ⟨u, y⟩
    cases h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact inner x
    · exact outer x
  have hf : Function.FactorsThrough data q := by
    rintro (p | p) (r | r) h
    · exact congrArg f (slab_injective false h)
    · exact agree h
    · exact (agree h.symm).symm
    · exact congrArg g (slab_injective true h)
  let H := hq.lift data hf
  have restrict := ContinuousMap.congr_fun (hq.lift_comp data hf)
  refine ⟨H, ⟨ContinuousMap.ext fun p => restrict (.inl p),
    ContinuousMap.ext fun p => restrict (.inr p)⟩, fun K hK => ContinuousMap.ext fun p => ?_⟩
  obtain ⟨b, r, rfl⟩ := slab_cover p
  cases b
  · exact (ContinuousMap.congr_fun hK.1 r).trans (restrict (.inl r)).symm
  · exact (ContinuousMap.congr_fun hK.2 r).trans (restrict (.inr r)).symm

end ExoticS4.Annular.MeridionalCut
