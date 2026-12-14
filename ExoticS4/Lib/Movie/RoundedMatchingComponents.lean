/- Components of the planar rounded matching (F l.1203–1206). -/
module

public import ExoticS4.Lib.Movie.RoundedMatchingArcs
public import Mathlib.Analysis.Convex.PathConnected

/-! The upper and lower semicircles remain connected through the straight collars. -/

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open Set

variable {m : ℕ}

private theorem monotoneOn_heightSquare : MonotoneOn heightSquare (Ici 0) := by
  intro x hx y hy hxy
  have hsq := (sq_le_sq₀ (show 0 ≤ x from hx) (show 0 ≤ y from hy)).mpr hxy
  exact mul_le_mul hsq (Real.smoothTransition.monotone (sub_le_sub_right hsq 1))
    (Real.smoothTransition.nonneg _) (sq_nonneg y)

/-- Each upper arc, including its straight ends, is path connected
(F l.1203–1206). -/
theorem isPathConnected_upperArc (a : Matching m) (i : Matching.Evens m) :
    IsPathConnected (upperArc a i) := by
  let l := endpoint (leftEnd a i)
  let r := endpoint (rightEnd a i)
  let c := (l + r) / 2
  let ρ := (r - l) / 2
  have hlen : ((leftEnd a i).val : ℝ) + 1 ≤ (rightEnd a i).val := by
    exact_mod_cast (leftEnd_lt_rightEnd a i)
  have hρ : 2 ≤ ρ := by
    simp only [ρ, r, l, endpoint]
    linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have htop : heightSquare ρ = ρ ^ 2 := heightSquare_eq_sq (by rwa [abs_of_nonneg hρ0])
  let f := fun y : ℝ => (c - Real.sqrt (ρ ^ 2 - heightSquare y), y)
  let g := fun y : ℝ => (c + Real.sqrt (ρ ^ 2 - heightSquare y), y)
  have heq : upperArc a i = f '' Icc 0 ρ ∪ g '' Icc 0 ρ := by
    ext p
    change (0 ≤ p.2 ∧ heightSquare p.2 = (p.1 - l) * (r - p.1)) ↔ _
    constructor
    · rintro ⟨hy0, hp⟩
      have he : (p.1 - c) ^ 2 = ρ ^ 2 - heightSquare p.2 := by
        dsimp only [c, ρ]
        nlinarith only [hp]
      have hy : p.2 ≤ ρ := by
        by_contra! h
        have hs := heightSquare_eq_sq (show 2 ≤ |p.2| by
          rw [abs_of_nonneg hy0]
          linarith)
        have hpgt := (sq_lt_sq₀ hρ0 hy0).mpr h
        linarith only [he, hs, hpgt, sq_nonneg (p.1 - c)]
      have hsqrt : Real.sqrt (ρ ^ 2 - heightSquare p.2) = |p.1 - c| := by
        rw [← he, Real.sqrt_sq_eq_abs]
      rcases le_total p.1 c with h | h
      · refine Or.inl ⟨p.2, ⟨hy0, hy⟩, Prod.ext ?_ rfl⟩
        change c - Real.sqrt (ρ ^ 2 - heightSquare p.2) = p.1
        rw [hsqrt, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · refine Or.inr ⟨p.2, ⟨hy0, hy⟩, Prod.ext ?_ rfl⟩
        change c + Real.sqrt (ρ ^ 2 - heightSquare p.2) = p.1
        rw [hsqrt, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    · have hsq (y : ℝ) (hy : y ∈ Icc 0 ρ) :
          Real.sqrt (ρ ^ 2 - heightSquare y) ^ 2 = ρ ^ 2 - heightSquare y :=
        Real.sq_sqrt (sub_nonneg.mpr ((monotoneOn_heightSquare hy.1 hρ0 hy.2).trans_eq htop))
      rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨hy.1, ?_⟩
        change heightSquare y = (c - Real.sqrt (ρ ^ 2 - heightSquare y) - l) *
          (r - (c - Real.sqrt (ρ ^ 2 - heightSquare y)))
        dsimp only [c, ρ] at *
        nlinarith only [hsq y hy]
      · refine ⟨hy.1, ?_⟩
        change heightSquare y = (c + Real.sqrt (ρ ^ 2 - heightSquare y) - l) *
          (r - (c + Real.sqrt (ρ ^ 2 - heightSquare y)))
        dsimp only [c, ρ] at *
        nlinarith only [hsq y hy]
  have hf : Continuous f := (continuous_const.sub
    (continuous_const.sub contDiff_heightSquare.continuous).sqrt).prodMk continuous_id
  have hg : Continuous g := (continuous_const.add
    (continuous_const.sub contDiff_heightSquare.continuous).sqrt).prodMk continuous_id
  have hc := (convex_Icc (𝕜 := ℝ) 0 ρ).isPathConnected (nonempty_Icc.mpr hρ0)
  have hfρ : f ρ = (c, ρ) := by simp only [f, htop, sub_self, Real.sqrt_zero, sub_zero]
  have hgρ : g ρ = (c, ρ) := by simp only [g, htop, sub_self, Real.sqrt_zero, add_zero]
  rw [heq]
  exact (hc.image hf).union (hc.image hg)
    ⟨(c, ρ), ⟨ρ, ⟨hρ0, le_rfl⟩, hfρ⟩, ⟨ρ, ⟨hρ0, le_rfl⟩, hgρ⟩⟩

/-- Each lower arc, including its straight ends, is path connected
(F l.1203–1206). -/
theorem isPathConnected_lowerArc (b : Matching m) (i : Matching.Evens m) :
    IsPathConnected (lowerArc b i) := by
  rw [lowerArc_eq_image]
  exact (isPathConnected_upperArc b i).image (continuous_fst.prodMk continuous_snd.neg)

/-- The upper arc meets the line exactly at the endpoints of its matching
pair (F l.1203–1206). -/
theorem endpoint_mem_upperArc (a : Matching m) (i : Matching.Evens m) (j : Fin (2 * m)) :
    (endpoint j, 0) ∈ upperArc a i ↔ j = i.val ∨ j = a.σ i.val := by
  rw [mem_upperArc_collar _ _ _ (by norm_num)]
  simp only [le_refl, true_and, endpoint_strictMono.injective.eq_iff]
  rcases le_total i.val (a.σ i.val) with h | h
  · simp only [leftEnd, rightEnd, min_eq_left h, max_eq_right h]
  · simp only [leftEnd, rightEnd, min_eq_right h, max_eq_left h, or_comm]

/-- The reflected arc meets the line at the same marked endpoints
(F l.1203–1206). -/
theorem endpoint_mem_lowerArc (b : Matching m) (i : Matching.Evens m) (j : Fin (2 * m)) :
    (endpoint j, 0) ∈ lowerArc b i ↔ j = i.val ∨ j = b.σ i.val := by
  simp only [lowerArc, mem_preimage, neg_zero, endpoint_mem_upperArc]

/-- An arc in one half-plane meets an arc in the other half-plane only at a
marked endpoint (F l.1203–1206). -/
theorem upperArc_inter_lowerArc_onLine (a b : Matching m) (i j : Matching.Evens m)
    {p : ℝ × ℝ} (hp : p ∈ upperArc a i ∩ lowerArc b j) :
    p.2 = 0 ∧ (p.1 = endpoint i.val ∨ p.1 = endpoint (a.σ i.val)) := by
  have hup : 0 ≤ p.2 := hp.1.1
  have hdown : 0 ≤ -p.2 := by exact hp.2.1
  have hy : p.2 = 0 := le_antisymm (neg_nonneg.mp hdown) hup
  have he := (mem_upperArc_collar a i p (by simp [hy])).mp hp.1
  rcases le_total i.val (a.σ i.val) with h | h
  · exact ⟨hy, by simpa only [leftEnd, rightEnd, min_eq_left h, max_eq_right h] using he.2⟩
  · exact ⟨hy, by simpa only [leftEnd, rightEnd, min_eq_right h, max_eq_left h, or_comm]
      using he.2⟩

/-- Following an upper arc and then a lower arc joins the even endpoint to
its alternating successor on the rounded carrier (F l.1203–1206). -/
theorem joinedIn_successor (a b : Matching m) (i : Matching.Evens m) :
    JoinedIn (carrier a b) (endpoint i.val, 0) (endpoint ((a.evenPerm b) i).val, 0) := by
  let j := a.evenPerm b i
  have hj : b.σ j.val = a.σ i.val := b.σ_σ _
  have hu₀ := (endpoint_mem_upperArc a i i.val).mpr (Or.inl rfl)
  have hu₁ := (endpoint_mem_upperArc a i (a.σ i.val)).mpr (Or.inr rfl)
  have hl₀ := (endpoint_mem_lowerArc b j (a.σ i.val)).mpr (Or.inr hj.symm)
  have hl₁ := (endpoint_mem_lowerArc b j j.val).mpr (Or.inl rfl)
  exact (((isPathConnected_upperArc a i).joinedIn _ hu₀ _ hu₁).mono
      (fun _ hx => Or.inl (mem_iUnion.mpr ⟨i, hx⟩))).trans
    (((isPathConnected_lowerArc b j).joinedIn _ hl₀ _ hl₁).mono
      (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j, hx⟩)))

/-- Every cycle of the flat web follows an actual path in the rounded
carrier (F l.1203–1206). -/
theorem joinedIn_sameCycle (a b : Matching m) {i j : Matching.Evens m}
    (h : (a.evenPerm b).SameCycle i j) :
    JoinedIn (carrier a b) (endpoint i.val, 0) (endpoint j.val, 0) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply]
    exact JoinedIn.refl (Or.inl (mem_iUnion.mpr
      ⟨i, (endpoint_mem_upperArc a i i.val).mpr (Or.inl rfl)⟩))
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (joinedIn_successor a b ((a.evenPerm b ^ n) i))

private theorem sameCycle_of_upper_lower {a b : Matching m} {i j : Matching.Evens m}
    {p : ℝ × ℝ} (hp : p ∈ upperArc a i ∩ lowerArc b j) : (a.evenPerm b).SameCycle i j := by
  obtain ⟨hy, hx | hx⟩ := upperArc_inter_lowerArc_onLine a b i j hp
  · have he : p = (endpoint i.val, 0) := Prod.ext hx hy
    have h := (endpoint_mem_lowerArc b j i.val).mp (he ▸ hp.2)
    rcases h with h | h
    · exact (Subtype.ext h) ▸ Equiv.Perm.SameCycle.rfl
    · exact ((b.even_apply_iff j.val).mp (h ▸ i.property) j.property).elim
  · have he : p = (endpoint (a.σ i.val), 0) := Prod.ext hx hy
    have h := (endpoint_mem_lowerArc b j (a.σ i.val)).mp (he ▸ hp.2)
    rcases h with h | h
    · exact ((a.even_apply_iff i.val).mp (h.symm ▸ j.property) i.property).elim
    · have hsucc : (a.evenPerm b) i = j := Subtype.ext
        (show b.σ (a.σ i.val) = j.val from (congrArg b.σ h).trans (b.σ_σ j.val))
      exact ⟨1, by rwa [zpow_one]⟩

private abbrev Side (m : ℕ) := Matching.Evens m ⊕ Matching.Evens m

private def evenEnd (u : Side m) : Matching.Evens m := u.elim id id

private def halfArc (a b : Matching m) (u : Side m) : Set (ℝ × ℝ) :=
  u.elim (upperArc a) (lowerArc b)

private theorem mem_carrier_iff {a b : Matching m} {p : ℝ × ℝ} :
    p ∈ carrier a b ↔ ∃ u : Side m, p ∈ halfArc a b u := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨Sum.inr i, hi⟩
  · rintro ⟨i | i, hi⟩
    · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)

private theorem isClosed_halfArc (a b : Matching m) (u : Side m) :
    IsClosed (halfArc a b u) := by
  rcases u with i | j
  · exact isClosed_upperArc a i
  · exact (isClosed_upperArc b j).preimage (continuous_fst.prodMk continuous_snd.neg)

private theorem sameCycle_of_halfArc_inter {a b : Matching m} {u v : Side m} {p : ℝ × ℝ}
    (h : p ∈ halfArc a b u ∩ halfArc a b v) : (a.evenPerm b).SameCycle (evenEnd u) (evenEnd v) := by
  rcases u with i | i <;> rcases v with j | j
  · by_cases he : i = j
    · subst j
      exact Equiv.Perm.SameCycle.rfl
    · exact ((Set.disjoint_left.mp (upperArc_pairwise a he)) h.1 h.2).elim
  · exact sameCycle_of_upper_lower h
  · exact (sameCycle_of_upper_lower ⟨h.2, h.1⟩).symm
  · by_cases he : i = j
    · subst j
      exact Equiv.Perm.SameCycle.rfl
    · exact ((Set.disjoint_left.mp (upperArc_pairwise b he))
        (show (p.1, -p.2) ∈ upperArc b i from h.1)
        (show (p.1, -p.2) ∈ upperArc b j from h.2)).elim

private def orbitCarrier (a b : Matching m) (i : Matching.Evens m) : Set (carrier a b) :=
  {p | ∃ u : Side m, (a.evenPerm b).SameCycle i (evenEnd u) ∧ p.val ∈ halfArc a b u }

private theorem isClopen_orbitCarrier (a b : Matching m) (i : Matching.Evens m) :
    IsClopen (orbitCarrier a b i) := by
  have hclosed (P : Side m → Prop) :
      IsClosed {p : carrier a b | ∃ u, P u ∧ p.val ∈ halfArc a b u} := by
    have he : {p : carrier a b | ∃ u, P u ∧ p.val ∈ halfArc a b u} =
        ⋃ u : {u // P u}, Subtype.val ⁻¹' halfArc a b u.val := by
      ext p
      exact ⟨fun ⟨u, hu, hp⟩ => mem_iUnion.mpr ⟨⟨u, hu⟩, hp⟩, fun hp => by
        obtain ⟨u, hu⟩ := mem_iUnion.mp hp
        exact ⟨u.val, u.property, hu⟩⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun u => (isClosed_halfArc a b u.val).preimage
      continuous_subtypeVal
  refine ⟨hclosed _, isClosed_compl_iff.mp ?_⟩
  have he : (orbitCarrier a b i)ᶜ =
      {p : carrier a b | ∃ u, ¬ (a.evenPerm b).SameCycle i (evenEnd u) ∧
        p.val ∈ halfArc a b u} := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu⟩ := mem_carrier_iff.mp p.property
      exact ⟨u, fun hs => hp ⟨u, hs, hu⟩, hu⟩
    · rintro ⟨u, hu, hp⟩ ⟨v, hv, hq⟩
      exact hu (hv.trans (sameCycle_of_halfArc_inter ⟨hq, hp⟩))
  rw [he]
  exact hclosed _

private theorem markedPoint_mem_carrier (a b : Matching m) (i : Matching.Evens m) :
    (endpoint i.val, 0) ∈ carrier a b :=
  mem_carrier_iff.mpr ⟨Sum.inl i, (endpoint_mem_upperArc a i i.val).mpr (Or.inl rfl)⟩

/-- The connected components of the physical rounding on the marked even
ends are exactly the cycles of the alternating permutation (F l.1203–1206). -/
theorem mem_connectedComponentIn_iff_sameCycle (a b : Matching m) (i j : Matching.Evens m) :
    (endpoint j.val, 0) ∈ connectedComponentIn (carrier a b) (endpoint i.val, 0) ↔
      (a.evenPerm b).SameCycle i j := by
  constructor
  · rw [connectedComponentIn_eq_image (markedPoint_mem_carrier a b i)]
    rintro ⟨q, hq, hq'⟩
    have hi : (⟨(endpoint i.val, 0), markedPoint_mem_carrier a b i⟩ : carrier a b) ∈
        orbitCarrier a b i :=
      ⟨Sum.inl i, Equiv.Perm.SameCycle.rfl, (endpoint_mem_upperArc a i i.val).mpr (Or.inl rfl)⟩
    obtain ⟨u, hu, hp⟩ := (isClopen_orbitCarrier a b i).connectedComponent_subset hi hq
    exact hu.trans (sameCycle_of_halfArc_inter (v := Sum.inl j)
      ⟨hq' ▸ hp, (endpoint_mem_upperArc a j j.val).mpr (Or.inl rfl)⟩)
  · intro h
    obtain ⟨γ, hγ⟩ := joinedIn_sameCycle a b h
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
      ⟨0, γ.source⟩ (range_subset_iff.mpr hγ) ⟨1, γ.target⟩

private def mark (a b : Matching m) (i : Matching.Evens m) : carrier a b :=
  ⟨(endpoint i.val, 0), markedPoint_mem_carrier a b i⟩

private theorem markComponent_eq_iff (a b : Matching m) (i : Matching.Evens m) (p : carrier a b) :
    ConnectedComponents.mk p = ConnectedComponents.mk (mark a b i) ↔
      p.val ∈ connectedComponentIn (carrier a b) (endpoint i.val, 0) := by
  rw [ConnectedComponents.coe_eq_coe',
    connectedComponentIn_eq_image (markedPoint_mem_carrier a b i)]
  exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨q, hq, he⟩ => Subtype.ext he ▸ hq⟩

private theorem exists_markComponent (a b : Matching m) (p : carrier a b) :
    ∃ i, ConnectedComponents.mk p = ConnectedComponents.mk (mark a b i) := by
  obtain ⟨u, hu⟩ := mem_carrier_iff.mp p.property
  refine ⟨evenEnd u, (markComponent_eq_iff a b _ _).mpr ?_⟩
  rcases u with i | i
  · exact (isPathConnected_upperArc a i).isConnected.isPreconnected.subset_connectedComponentIn
      ((endpoint_mem_upperArc a i i.val).mpr (Or.inl rfl))
      (fun _ h => Or.inl (mem_iUnion.mpr ⟨i, h⟩)) hu
  · exact (isPathConnected_lowerArc b i).isConnected.isPreconnected.subset_connectedComponentIn
      ((endpoint_mem_lowerArc b i i.val).mpr (Or.inl rfl))
      (fun _ h => Or.inr (mem_iUnion.mpr ⟨i, h⟩)) hu

/-- The alternating cycles of the matching are the connected components of
the planar rounding (F l.1203–1206). -/
def componentsEquiv (a b : Matching m) :
    Quotient (Equiv.Perm.SameCycle.setoid (a.evenPerm b)) ≃ ConnectedComponents (carrier a b) := by
  have he (i j : Matching.Evens m) :
      ConnectedComponents.mk (mark a b j) = ConnectedComponents.mk (mark a b i) ↔
        (a.evenPerm b).SameCycle i j :=
    (markComponent_eq_iff a b i (mark a b j)).trans (mem_connectedComponentIn_iff_sameCycle a b i j)
  let f : Quotient (Equiv.Perm.SameCycle.setoid (a.evenPerm b)) →
      ConnectedComponents (carrier a b) :=
    Quotient.lift (ConnectedComponents.mk ∘ mark a b) fun i j h => ((he i j).mpr h).symm
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun i j h => ?_
    exact Quotient.sound ((he i j).mp h.symm)
  · intro q
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨i, hi⟩ := exists_markComponent a b p
    exact ⟨Quotient.mk _ i, hi.symm⟩

end ExoticS4.Movie.RoundedMatching
