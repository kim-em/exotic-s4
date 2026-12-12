/-
Ray-reduction lower bounds on cohomology of bigraded complexes (Paper X, Lemma 10.4),
mapping cone exactness on bidegrees, short exact sequence closure, iterated cones,
and persistence along exhaustive covers and filtrations.
-/
module

public import ExoticS4.Lib.Homological.Cohomology

/-!
# Ray-reduction lower bounds for `GComplex`

This module develops general, purely homological criteria for proving cohomological diagonal
lower bounds `A.CohGE N` (`H_δ^{<N}(A) = 0`) and homological upper bounds `A.CohHLE M`
(`H^{>M,*}(A) = 0`) on native bigraded complexes `GComplex k` over an arbitrary commutative
ring `k`.

## Main results

* **Bidegree primitives and stability:** `CohGE_iff_Hdeg_eq_bot`, monotonicity, quasi-isomorphism
  invariance, direct-sum stability (`sum_CohGE_iff`, `sum_CohHLE_iff`), and exact shift
  equivalences for `shift`, `unshift`, `qshift`, and `bidegShift`.
* **Mapping cone long exact sequence:** `coneProj`, `coneConnect`, exactness at target, cone,
  and source in every bidegree `(h, q)`, surjectivity/injectivity criteria
  (`cone_surjective_of_Hdeg_cone_eq_bot`, `cone_injective_of_Hdeg_cone_eq_bot`), and cone
  transport of `CohGE` and `CohHLE`.
* **General `(a, b)`-ray reduction and Paper X Lemma 10.4:**
  `Hdeg_eq_bot_of_cone_ray` and `CohGE_of_cone_CohGE_of_CohHLE` show that if
  `r : Hom (bidegShift C a b) C` shifts bidegrees by `(-a, -b)` with `0 < a` and `a + b ≤ 0`,
  then `(cone r).CohGE N` together with `C.CohHLE M` implies `C.CohGE N`. Specializing to
  `(a, b) = (2, -2)` gives Paper X Lemma 10.4 for bidegree-`(-2, 2)` chain endomorphisms
  (`CohGE_of_cone_negTwo_two_of_CohHLE` and `CohGE_of_cone_outgoing_negTwo_two_of_CohHLE`).
  The dual injective-ray direction for bidegree-`(2, -2)` maps is also provided
  (`CohGE_of_cone_two_negTwo_of_CohHLE`).
* **Iterated cones:** `CohGE_of_sequential_cone`, `CohGE_of_iterated_cone`, and
  `CohGE_of_cone_tower` extend ray reduction to commuting and sequential multi-ray cones.
* **Short exact sequences and exhaustive filtrations:** `ShortExact.CohGE_middle` / `_left` /
  `_right`, `CohGE_of_exhaustive_injective`, `CohGE_of_directed_subcomplexes`, and
  `CohGE_of_ascending_filtration`.
-/

@[expose] public section

namespace ExoticS4.GComplex.RayReduction

open ExoticS4.GComplex DirectSum

variable {k : Type} [CommRing k]

/-! ### Section 1: Bidegree cohomology primitives and stability -/

/-- Vanishing of `H^{h,q}(A)` is equivalent to every homogeneous cocycle of bidegree `(h, q)`
being a coboundary. -/
theorem Hdeg_eq_bot_iff_primitives {A : GComplex k} {h q : ℤ} :
    A.Hdeg h q = ⊥ ↔ ∀ x ∈ A.deg h q, A.d x = 0 → ∃ y, A.d y = x := by
  constructor
  · intro hbot x hx hd
    have hcls : A.cls x hd ∈ A.Hdeg h q := A.cls_mem_Hdeg hd hx
    rw [hbot, Submodule.mem_bot] at hcls
    exact (A.cls_eq_zero_iff_exists x hd).mp hcls
  · intro hp
    rw [eq_bot_iff]
    intro ξ hξ
    obtain ⟨x, hd, hx, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
    exact (A.cls_eq_zero_iff_exists x hd).mpr (hp x hx hd)

/-- Diagonal vanishing `A.CohGE N` holds iff `H^{h,q}(A) = ⊥` for all `h + q < N`. -/
theorem CohGE_iff_Hdeg_eq_bot {A : GComplex k} {N : ℤ} :
    A.CohGE N ↔ ∀ h q : ℤ, h + q < N → A.Hdeg h q = ⊥ := by
  constructor
  · intro hA h q hlt
    rw [eq_bot_iff, ← hA (h + q) hlt]
    exact A.Hdeg_le_Hδ rfl
  · intro hdeg m hm
    rw [eq_bot_iff]
    refine iSup_le fun h => ?_
    rw [hdeg h (m - h) (by omega)]

/-- Extracting bidegree vanishing from a diagonal lower bound `A.CohGE N`. -/
theorem Hdeg_eq_bot_of_CohGE {A : GComplex k} {N h q : ℤ}
    (hA : A.CohGE N) (hlt : h + q < N) : A.Hdeg h q = ⊥ :=
  CohGE_iff_Hdeg_eq_bot.mp hA h q hlt

/-- Homogeneous projection fixes classes already lying in `H^{p.1, p.2}`. -/
theorem HProj_of_mem_Hdeg (A : GComplex k) {p : ℤ × ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg p.1 p.2) : A.HProj p ξ = ξ := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [A.HProj_cls]
  exact A.cls_congr _ hx (A.proj_of_mem p hdeg)

/-- A diagonal lower bound `CohGE` can be weakened to any smaller threshold. -/
theorem CohGE_mono {A : GComplex k} {M N : ℤ} (hA : A.CohGE N) (hMN : M ≤ N) :
    A.CohGE M :=
  fun m hm => hA m (lt_of_lt_of_le hm hMN)

/-- A homological upper bound `CohHLE` can be weakened to any larger threshold. -/
theorem CohHLE_mono {A : GComplex k} {M M' : ℤ} (hA : A.CohHLE M) (hMM' : M ≤ M') :
    A.CohHLE M' :=
  fun h q hh => hA h q (lt_of_le_of_lt hMM' hh)

/-- A chain map injective on cohomology reflects vanishing of each bidegree. -/
theorem Hdeg_eq_bot_of_injective {A B : GComplex k} (φ : Hom A B)
    (hφ : Function.Injective φ.mapH) {h q : ℤ} (hB : B.Hdeg h q = ⊥) :
    A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have hmem := φ.mapH_mem_Hdeg hξ
  rw [hB, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot k).mpr (hφ (hmem.trans (map_zero _).symm))

/-- A chain map surjective on cohomology pushes forward vanishing of each bidegree. -/
theorem Hdeg_eq_bot_of_surjective {A B : GComplex k} (φ : Hom A B)
    (hφ : Function.Surjective φ.mapH) {h q : ℤ} (hA : A.Hdeg h q = ⊥) :
    B.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, rfl⟩ := hφ η
  have hproj : A.HProj (h, q) ξ = 0 := by
    have hm := A.HProj_mem (h, q) ξ
    rwa [hA, Submodule.mem_bot] at hm
  have heq : φ.mapH ξ = B.HProj (h, q) (φ.mapH ξ) := (HProj_of_mem_Hdeg B hη).symm
  rw [Submodule.mem_bot, heq, ← φ.mapH_HProj, hproj, map_zero]

/-- A chain map injective on cohomology pulls back `CohHLE`. -/
theorem CohHLE_of_injective {A B : GComplex k} (φ : Hom A B)
    (hφ : Function.Injective φ.mapH) {M : ℤ} (hB : B.CohHLE M) : A.CohHLE M :=
  fun h q hh => Hdeg_eq_bot_of_injective φ hφ (hB h q hh)

/-- A chain map surjective on cohomology pushes forward `CohHLE`. -/
theorem CohHLE_of_surjective {A B : GComplex k} (φ : Hom A B)
    (hφ : Function.Surjective φ.mapH) {M : ℤ} (hA : A.CohHLE M) : B.CohHLE M :=
  fun h q hh => Hdeg_eq_bot_of_surjective φ hφ (hA h q hh)

/-- A quasi-isomorphism preserves and reflects `CohGE`. -/
theorem CohGE_iff_of_quasiIso {A B : GComplex k} (φ : Hom A B) (hφ : φ.QuasiIso) (N : ℤ) :
    A.CohGE N ↔ B.CohGE N :=
  ⟨CohGE.of_surjective φ hφ.2, CohGE.of_injective φ hφ.1⟩

/-- A zigzag of quasi-isomorphisms preserves and reflects `CohGE`. -/
theorem CohGE_iff_of_quasiIsomorphic {A B : GComplex k} (h : QuasiIsomorphic A B) (N : ℤ) :
    A.CohGE N ↔ B.CohGE N := by
  refine ⟨CohGE.of_quasiIsomorphic h, ?_⟩
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact CohGE.of_quasiIsomorphic ⟨Z, g, f, hg, hf⟩

/-- A quasi-isomorphism preserves and reflects `CohHLE`. -/
theorem CohHLE_iff_of_quasiIso {A B : GComplex k} (φ : Hom A B) (hφ : φ.QuasiIso) (M : ℤ) :
    A.CohHLE M ↔ B.CohHLE M :=
  ⟨CohHLE_of_surjective φ hφ.2, CohHLE_of_injective φ hφ.1⟩

/-- A zigzag of quasi-isomorphisms preserves and reflects `CohHLE`. -/
theorem CohHLE_iff_of_quasiIsomorphic {A B : GComplex k} (h : QuasiIsomorphic A B) (M : ℤ) :
    A.CohHLE M ↔ B.CohHLE M := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  exact ⟨fun hA => CohHLE_of_surjective g hg.2 (CohHLE_of_injective f hf.1 hA),
    fun hB => CohHLE_of_surjective f hf.2 (CohHLE_of_injective g hg.1 hB)⟩

/-- Direct-sum stability of bidegree vanishing over any commutative ring. -/
theorem sum_Hdeg_eq_bot_iff {ι : Type} (X : ι → GComplex k) {h q : ℤ} :
    (GComplex.sum ι X).Hdeg h q = ⊥ ↔ ∀ i, (X i).Hdeg h q = ⊥ := by
  classical
  constructor
  · intro hsum i
    rw [Hdeg_eq_bot_iff_primitives]
    intro x hx hd
    have hmem : sumIncl X i x ∈ (GComplex.sum ι X).deg h q := sumIncl_mem X i hx
    have hds : (GComplex.sum ι X).d (sumIncl X i x) = 0 := by
      rw [sum_d_incl, hd, map_zero]
    obtain ⟨y, hy⟩ := Hdeg_eq_bot_iff_primitives.mp hsum (sumIncl X i x) hmem hds
    let y' : ⨁ j, (X j).V := y
    refine ⟨y' i, ?_⟩
    have hcomp := congrArg (fun w : ⨁ j, (X j).V => w i) hy
    change (X i).d (y' i) = (DirectSum.lof k ι (fun j => (X j).V) i x) i at hcomp
    simpa [DirectSum.lof_eq_of] using hcomp
  · intro hX
    rw [Hdeg_eq_bot_iff_primitives]
    intro x hx hd
    let z : ⨁ i, (X i).V := x
    have hx' (i : ι) : z i ∈ (X i).deg h q := by
      refine (sum_deg_le (A := X) (S := ((X i).deg h q).comap (component k ι _ i)) ?_) hx
      intro j y hy
      change component k ι (fun a => (X a).V) i (lof k ι (fun a => (X a).V) j y) ∈ (X i).deg h q
      rw [component.of]
      split
      · rename_i he
        subst j
        exact hy
      · exact zero_mem _
    have hd' (i : ι) : (X i).d (z i) = 0 :=
      congrArg (fun w : ⨁ i, (X i).V => w i) hd
    choose y hy using fun i => Hdeg_eq_bot_iff_primitives.mp (hX i) (z i) (hx' i) (hd' i)
    refine ⟨DFinsupp.mk z.support (fun i => y i), DFinsupp.ext fun i => ?_⟩
    change (X i).d ((DFinsupp.mk (β := fun j => (X j).V) z.support (fun j => y j)) i) = z i
    by_cases hi : i ∈ z.support
    · rw [DFinsupp.mk_of_mem hi, hy]
    · rw [DFinsupp.mk_of_notMem hi, map_zero, DFinsupp.notMem_support_iff.mp hi]

/-- A direct sum satisfies `CohGE N` iff every summand satisfies `CohGE N`. -/
theorem sum_CohGE_iff {ι : Type} (X : ι → GComplex k) (N : ℤ) :
    (GComplex.sum ι X).CohGE N ↔ ∀ i, (X i).CohGE N := by
  simp only [CohGE_iff_Hdeg_eq_bot, sum_Hdeg_eq_bot_iff]
  exact ⟨fun h i h' q hlt => h h' q hlt i, fun h h' q hlt i => h i h' q hlt⟩

/-- A direct sum satisfies `CohHLE M` iff every summand satisfies `CohHLE M`. -/
theorem sum_CohHLE_iff {ι : Type} (X : ι → GComplex k) (M : ℤ) :
    (GComplex.sum ι X).CohHLE M ↔ ∀ i, (X i).CohHLE M := by
  simp only [CohHLE, sum_Hdeg_eq_bot_iff]
  exact ⟨fun h i h' q hlt => h h' q hlt i, fun h h' q hlt i => h i h' q hlt⟩

/-! ### Section 2: General bidegree shifts and shift invariance -/

/-- The general bidegree shift `bidegShift A a b`, with
`(bidegShift A a b).deg h q = A.deg (h + a) (q + b)`, unchanged differential `A.d`, and
parity `(-1)^a • A.sgn`.

A chain map `Hom (bidegShift A a b) B` sends `A.deg (h + a) (q + b)` into `B.deg h q`, i.e.
acts with bidegree `(-a, -b)`. -/
@[reducible] def bidegShift (A : GComplex k) (a b : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h + a) (q + b)
  d := A.d
  sgn := ((Int.negOnePow a : ℤˣ) : ℤ) • A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + a, p.2 + b), fun p => (p.1 - a, p.2 - b),
      fun p => by simp, fun p => by simp⟩
  d_sq := A.d_sq
  d_deg := fun h q x hx => by
    have := A.d_deg (h + a) (q + b) x hx
    rwa [show h + a + 1 = h + 1 + a by ring] at this
  sgn_deg := fun h q x hx => by
    rw [LinearMap.smul_apply, A.sgn_deg (h + a) (q + b) x hx, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add]
    have he : a + (h + a) = h + (a + a) := by ring
    rw [he, Int.negOnePow_add, Int.negOnePow_even (a + a) ⟨a, rfl⟩, mul_one]

/-- The homogeneous part of `bidegShift A a b` at `(h, q)` is `A.deg (h + a) (q + b)`. -/
@[simp] theorem bidegShift_deg (A : GComplex k) (a b h q : ℤ) :
    (bidegShift A a b).deg h q = A.deg (h + a) (q + b) := rfl

/-- The cohomology submodule `H^{h,q}(bidegShift A a b)` coincides definitionally with
`H^{h + a, q + b}(A)`. -/
@[simp] theorem bidegShift_Hdeg (A : GComplex k) (a b h q : ℤ) :
    (bidegShift A a b).Hdeg h q = A.Hdeg (h + a) (q + b) := rfl

/-- Canonical cohomology isomorphism `H(A.shift) ≃ₗ[k] H(A)`. -/
def shiftHEquiv (A : GComplex k) : A.shift.H ≃ₗ[k] A.H :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _
      (LinearMap.id.restrict (p := A.shift.cocycles) (q := A.cocycles) fun x hx => by
        simp only [cocycles, LinearMap.mem_ker] at hx ⊢
        exact neg_eq_zero.mp hx)
      (by
        rintro ⟨x, _⟩ ⟨y, hy⟩
        let y' : A.V := y
        refine ⟨-y', ?_⟩
        change A.d (-y') = x
        change (-A.d) y' = x at hy
        rw [map_neg]
        exact hy))
    (Submodule.mapQ _ _
      (LinearMap.id.restrict (p := A.cocycles) (q := A.shift.cocycles) fun x hx => by
        simp only [cocycles, LinearMap.mem_ker] at hx ⊢
        exact neg_eq_zero.mpr hx)
      (by
        rintro ⟨x, _⟩ ⟨y, hy⟩
        let y' : A.V := y
        refine ⟨-y', ?_⟩
        change (-A.d) (-y') = x
        change A.d y' = x at hy
        rw [LinearMap.neg_apply, map_neg, neg_neg]
        exact hy))
    (LinearMap.ext fun ξ => by obtain ⟨x, hx, rfl⟩ := exists_cls ξ; rfl)
    (LinearMap.ext fun ξ => by obtain ⟨x, hx, rfl⟩ := exists_cls ξ; rfl)

/-- Action of `shiftHEquiv` on a cocycle class. -/
theorem shiftHEquiv_cls (A : GComplex k) (x : A.V) (hx : A.shift.d x = 0) :
    shiftHEquiv A (A.shift.cls x hx) = A.cls x (neg_eq_zero.mp hx) := rfl

/-- Action of `(shiftHEquiv A).symm` on a cocycle class. -/
theorem shiftHEquiv_symm_cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    (shiftHEquiv A).symm (A.cls x hx) = A.shift.cls x (neg_eq_zero.mpr hx) := rfl

/-- `shiftHEquiv` maps `H^{h,q}(A.shift)` into `H^{h + 1, q}(A)`. -/
theorem shiftHEquiv_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.shift.H}
    (hξ : ξ ∈ A.shift.Hdeg h q) : shiftHEquiv A ξ ∈ A.Hdeg (h + 1) q := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.shift.exists_cls_of_mem_Hdeg hξ
  exact A.cls_mem_Hdeg (neg_eq_zero.mp hx) hdeg

/-- `(shiftHEquiv A).symm` maps `H^{h + 1, q}(A)` into `H^{h,q}(A.shift)`. -/
theorem shiftHEquiv_symm_mem_Hdeg (A : GComplex k) {h q : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg (h + 1) q) : (shiftHEquiv A).symm ξ ∈ A.shift.Hdeg h q := by
  obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  exact A.shift.cls_mem_Hdeg (neg_eq_zero.mpr hx) hdeg

/-- Bidegree vanishing of `A.shift` at `(h, q)` is equivalent to that of `A` at `(h + 1, q)`. -/
theorem shift_Hdeg_eq_bot_iff (A : GComplex k) (h q : ℤ) :
    A.shift.Hdeg h q = ⊥ ↔ A.Hdeg (h + 1) q = ⊥ := by
  simp only [Hdeg_eq_bot_iff_primitives]
  constructor
  · intro hs x hx hd
    obtain ⟨y, hy⟩ := hs x hx (neg_eq_zero.mpr hd)
    let y' : A.V := y
    exact ⟨-y', by rw [map_neg]; exact hy⟩
  · intro hA x hx hd
    obtain ⟨y, hy⟩ := hA x hx (neg_eq_zero.mp hd)
    let y' : A.V := y
    exact ⟨-y', by change (-A.d) (-y') = x; rw [LinearMap.neg_apply, map_neg, neg_neg]; exact hy⟩

/-- Bidegree vanishing of `A.unshift` at `(h, q)` is equivalent to that of `A` at `(h - 1, q)`. -/
theorem unshift_Hdeg_eq_bot_iff (A : GComplex k) (h q : ℤ) :
    A.unshift.Hdeg h q = ⊥ ↔ A.Hdeg (h - 1) q = ⊥ := by
  simp only [Hdeg_eq_bot_iff_primitives]
  constructor
  · intro hu x hx hd
    obtain ⟨y, hy⟩ := hu x hx (neg_eq_zero.mpr hd)
    let y' : A.V := y
    exact ⟨-y', by rw [map_neg]; exact hy⟩
  · intro hA x hx hd
    obtain ⟨y, hy⟩ := hA x hx (neg_eq_zero.mp hd)
    let y' : A.V := y
    exact ⟨-y', by change (-A.d) (-y') = x; rw [LinearMap.neg_apply, map_neg, neg_neg]; exact hy⟩

/-- Bidegree vanishing of `A.qshift j` at `(h, q)` is equivalent to that of `A` at
`(h, q - j)`. -/
theorem qshift_Hdeg_eq_bot_iff (A : GComplex k) (j h q : ℤ) :
    (A.qshift j).Hdeg h q = ⊥ ↔ A.Hdeg h (q - j) = ⊥ := Iff.rfl

/-- Bidegree vanishing of `bidegShift A a b` at `(h, q)` is equivalent to that of `A` at
`(h + a, q + b)`. -/
theorem bidegShift_Hdeg_eq_bot_iff (A : GComplex k) (a b h q : ℤ) :
    (bidegShift A a b).Hdeg h q = ⊥ ↔ A.Hdeg (h + a) (q + b) = ⊥ := Iff.rfl

/-- Shift invariance of `CohGE`: `A[1]` has bound `N` iff `A` has bound `N + 1`. -/
theorem shift_CohGE_iff (A : GComplex k) (N : ℤ) :
    A.shift.CohGE N ↔ A.CohGE (N + 1) := by
  simp only [CohGE_iff_Hdeg_eq_bot, shift_Hdeg_eq_bot_iff]
  exact ⟨fun hs h q hlt => by simpa [sub_add_cancel] using hs (h - 1) q (by omega),
    fun hA h q hlt => hA (h + 1) q (by omega)⟩

/-- Unshift invariance of `CohGE`: `A[-1]` has bound `N` iff `A` has bound `N - 1`. -/
theorem unshift_CohGE_iff (A : GComplex k) (N : ℤ) :
    A.unshift.CohGE N ↔ A.CohGE (N - 1) := by
  simp only [CohGE_iff_Hdeg_eq_bot, unshift_Hdeg_eq_bot_iff]
  exact ⟨fun hu h q hlt => by simpa [add_sub_cancel_right] using hu (h + 1) q (by omega),
    fun hA h q hlt => hA (h - 1) q (by omega)⟩

/-- Quantum shift invariance of `CohGE`: `A{j}` has bound `N` iff `A` has bound `N - j`. -/
theorem qshift_CohGE_iff (A : GComplex k) (j N : ℤ) :
    (A.qshift j).CohGE N ↔ A.CohGE (N - j) := by
  simp only [CohGE_iff_Hdeg_eq_bot, qshift_Hdeg_eq_bot_iff]
  exact ⟨fun hq h q hlt => by simpa [add_sub_cancel_right] using hq h (q + j) (by omega),
    fun hA h q hlt => hA h (q - j) (by omega)⟩

/-- General bidegree shift invariance of `CohGE`. -/
theorem bidegShift_CohGE_iff (A : GComplex k) (a b N : ℤ) :
    (bidegShift A a b).CohGE N ↔ A.CohGE (N + a + b) := by
  simp only [CohGE_iff_Hdeg_eq_bot, bidegShift_Hdeg_eq_bot_iff]
  exact ⟨fun hs h q hlt => by
      simpa [sub_add_cancel] using hs (h - a) (q - b) (by omega),
    fun hA h q hlt => hA (h + a) (q + b) (by omega)⟩

/-- Shift invariance of `CohHLE`: `A[1]` has upper bound `M` iff `A` has upper bound `M + 1`. -/
theorem shift_CohHLE_iff (A : GComplex k) (M : ℤ) :
    A.shift.CohHLE M ↔ A.CohHLE (M + 1) := by
  simp only [CohHLE, shift_Hdeg_eq_bot_iff]
  exact ⟨fun hs h q hlt => by simpa [sub_add_cancel] using hs (h - 1) q (by omega),
    fun hA h q hlt => hA (h + 1) q (by omega)⟩

/-- Unshift invariance of `CohHLE`: `A[-1]` has upper bound `M` iff `A` has upper bound `M - 1`. -/
theorem unshift_CohHLE_iff (A : GComplex k) (M : ℤ) :
    A.unshift.CohHLE M ↔ A.CohHLE (M - 1) := by
  simp only [CohHLE, unshift_Hdeg_eq_bot_iff]
  exact ⟨fun hu h q hlt => by simpa [add_sub_cancel_right] using hu (h + 1) q (by omega),
    fun hA h q hlt => hA (h - 1) q (by omega)⟩

/-- Quantum shift leaves homological upper bounds `CohHLE` unchanged. -/
theorem qshift_CohHLE_iff (A : GComplex k) (j M : ℤ) :
    (A.qshift j).CohHLE M ↔ A.CohHLE M := by
  simp only [CohHLE, qshift_Hdeg_eq_bot_iff]
  exact ⟨fun hq h q hlt => by simpa [add_sub_cancel_right] using hq h (q + j) hlt,
    fun hA h q hlt => hA h (q - j) hlt⟩

/-- General bidegree shift invariance of `CohHLE`. -/
theorem bidegShift_CohHLE_iff (A : GComplex k) (a b M : ℤ) :
    (bidegShift A a b).CohHLE M ↔ A.CohHLE (M + a) := by
  simp only [CohHLE, bidegShift_Hdeg_eq_bot_iff]
  exact ⟨fun hs h q hlt => by
      simpa [sub_add_cancel] using hs (h - a) (q - b) (by omega),
    fun hA h q hlt => hA (h + a) (q + b) (by omega)⟩

/-! ### Section 3: Mapping cone triangle and long exact sequence on `Hdeg` -/

/-- The canonical projection `cone φ → A.shift` completing the mapping cone triangle
`A → B → cone φ → A[1]`. -/
def coneProj {A B : GComplex k} (φ : Hom A B) : Hom (cone φ) A.shift where
  f := LinearMap.fst k A.V B.V
  comm := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    change ((cone φ).d ((a, b) : A.V × B.V)).1 = -A.d a
    rw [cone_d_apply]
  deg_le := fun _ _ _ hx => hx.1

/-- The connecting homomorphism `H(cone φ) → H(A)` of the mapping cone triangle, shifting
bidegree `(h, q) ↦ (h + 1, q)`. -/
def coneConnect {A B : GComplex k} (φ : Hom A B) : (cone φ).H →ₗ[k] A.H :=
  (shiftHEquiv A).toLinearMap ∘ₗ (coneProj φ).mapH

/-- Formula for `coneConnect` on the class of a cone cocycle `(a, b)`. -/
theorem coneConnect_cls {A B : GComplex k} (φ : Hom A B) (a : A.V) (b : B.V)
    (hab : (cone φ).d ((a, b) : A.V × B.V) = 0) :
    coneConnect φ ((cone φ).cls ((a, b) : A.V × B.V) hab) =
      A.cls a (by
        have h1 := congrArg Prod.fst hab
        rw [cone_d_apply] at h1
        exact neg_eq_zero.mp h1) := rfl

/-- The connecting homomorphism shifts bidegree by `(1, 0)`. -/
theorem coneConnect_mem_Hdeg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {ζ : (cone φ).H}
    (hζ : ζ ∈ (cone φ).Hdeg h q) : coneConnect φ ζ ∈ A.Hdeg (h + 1) q :=
  shiftHEquiv_mem_Hdeg A ((coneProj φ).mapH_mem_Hdeg hζ)

/-- In the cone triangle, the composite `H(A) → H(B) → H(cone φ)` is zero. -/
theorem coneIncl_mapH_comp {A B : GComplex k} (φ : Hom A B) (ξ : A.H) :
    (coneIncl φ).mapH (φ.mapH ξ) = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, Hom.mapH_cls, cls_eq_zero_iff_exists]
  refine ⟨(a, 0), ?_⟩
  rw [cone_d_apply, ha, neg_zero, map_zero, add_zero]
  rfl

/-- In the cone triangle, the composite `H(B) → H(cone φ) → H(A[1])` is zero. -/
theorem coneProj_mapH_coneIncl {A B : GComplex k} (φ : Hom A B) (η : B.H) :
    (coneProj φ).mapH ((coneIncl φ).mapH η) = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_cls η
  rw [Hom.mapH_cls, Hom.mapH_cls]
  exact map_zero (Submodule.mkQ _)

/-- In the cone triangle, `coneConnect φ ((coneIncl φ).mapH η) = 0`. -/
theorem coneConnect_coneIncl {A B : GComplex k} (φ : Hom A B) (η : B.H) :
    coneConnect φ ((coneIncl φ).mapH η) = 0 := by
  change shiftHEquiv A ((coneProj φ).mapH ((coneIncl φ).mapH η)) = 0
  rw [coneProj_mapH_coneIncl, map_zero]

/-- In the cone triangle, the composite `H(cone φ) → H(A) → H(B)` is zero. -/
theorem mapH_coneConnect {A B : GComplex k} (φ : Hom A B) (ζ : (cone φ).H) :
    φ.mapH (coneConnect φ ζ) = 0 := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_cls ζ
  rw [coneConnect_cls, Hom.mapH_cls, cls_eq_zero_iff_exists]
  have h2 := congrArg Prod.snd hab
  rw [cone_d_apply] at h2
  exact ⟨-b, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h2).symm⟩

/-- Exactness of `H(A) → H(B) → H(cone φ)` at `H(B)`. -/
theorem exact_at_target {A B : GComplex k} (φ : Hom A B) {η : B.H}
    (hη : (coneIncl φ).mapH η = 0) : ∃ ξ : A.H, φ.mapH ξ = η := by
  obtain ⟨b, hb, rfl⟩ := exists_cls η
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hη
  obtain ⟨⟨a', b'⟩, he⟩ := hη
  rw [cone_d_apply] at he
  have ha' : A.d a' = 0 := neg_eq_zero.mp (congrArg Prod.fst he)
  have hb' : φ.f a' + B.d b' = b := congrArg Prod.snd he
  refine ⟨A.cls a' ha', ?_⟩
  rw [Hom.mapH_cls]
  exact B.cls_eq_of_sub_eq_d _ hb (-b') (by rw [map_neg, ← hb']; abel)

/-- Bidegree exactness of `H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)` at `H^{h,q}(B)`. -/
theorem exact_at_target_Hdeg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {η : B.H}
    (hdeg : η ∈ B.Hdeg h q) (hη : (coneIncl φ).mapH η = 0) :
    ∃ ξ ∈ A.Hdeg h q, φ.mapH ξ = η := by
  obtain ⟨ξ, rfl⟩ := exact_at_target φ hη
  refine ⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ, ?_⟩
  rw [φ.mapH_HProj, HProj_of_mem_Hdeg B hdeg]

/-- Exactness of `H(B) → H(cone φ) → H(A)` at `H(cone φ)`. -/
theorem exact_at_cone {A B : GComplex k} (φ : Hom A B) {ζ : (cone φ).H}
    (hζ : coneConnect φ ζ = 0) : ∃ η : B.H, (coneIncl φ).mapH η = ζ := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := exists_cls ζ
  rw [coneConnect_cls, cls_eq_zero_iff_exists] at hζ
  obtain ⟨u, hu⟩ := hζ
  have h2 : φ.f a + B.d b = 0 := by
    have := congrArg Prod.snd hab
    rwa [cone_d_apply] at this
  have hbc : B.d (b + φ.f u) = 0 := by
    rw [map_add, ← φ.comm_apply, hu, add_comm, h2]
  refine ⟨B.cls (b + φ.f u) hbc, ?_⟩
  rw [Hom.mapH_cls]
  refine (cone φ).cls_eq_of_sub_eq_d _ hab (u, 0) ?_
  rw [cone_d_apply, hu, map_zero, add_zero]
  refine Prod.ext ?_ ?_
  · change -a = (0 : A.V) - a
    rw [zero_sub]
  · change φ.f u = (b + φ.f u) - b
    abel

/-- Bidegree exactness of `H^{h,q}(B) → H^{h,q}(cone φ) → H^{h + 1, q}(A)` at
`H^{h,q}(cone φ)`. -/
theorem exact_at_cone_Hdeg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {ζ : (cone φ).H}
    (hdeg : ζ ∈ (cone φ).Hdeg h q) (hζ : coneConnect φ ζ = 0) :
    ∃ η ∈ B.Hdeg h q, (coneIncl φ).mapH η = ζ := by
  obtain ⟨η, hη⟩ := exact_at_cone φ hζ
  refine ⟨B.HProj (h, q) η, B.HProj_mem (h, q) η, ?_⟩
  rw [(coneIncl φ).mapH_HProj, hη]
  exact HProj_of_mem_Hdeg (cone φ) hdeg

/-- Exactness of `H(cone φ) → H(A) → H(B)` at `H(A)`. -/
theorem exact_at_source {A B : GComplex k} (φ : Hom A B) {ξ : A.H}
    (hξ : φ.mapH ξ = 0) : ∃ ζ : (cone φ).H, coneConnect φ ζ = ξ := by
  obtain ⟨a, ha, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
  obtain ⟨b, hb⟩ := hξ
  have hab : (cone φ).d ((a, -b) : A.V × B.V) = 0 := by
    rw [cone_d_apply, ha, neg_zero, map_neg, hb, add_neg_cancel]
    rfl
  exact ⟨(cone φ).cls (a, -b) hab, rfl⟩

/-- Bidegree exactness of `H^{h - 1, q}(cone φ) → H^{h,q}(A) → H^{h,q}(B)` at `H^{h,q}(A)`. -/
theorem exact_at_source_Hdeg {A B : GComplex k} (φ : Hom A B) {h q : ℤ} {ξ : A.H}
    (hdeg : ξ ∈ A.Hdeg h q) (hξ : φ.mapH ξ = 0) :
    ∃ ζ ∈ (cone φ).Hdeg (h - 1) q, coneConnect φ ζ = ξ := by
  obtain ⟨a, ha, hadeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hdeg
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
  obtain ⟨b, hb⟩ := hξ
  obtain ⟨b', hb'deg, hb'⟩ := B.exists_primitive_of_mem_deg (φ.map_mem_deg hadeg) b hb
  have hab : (cone φ).d ((a, -b') : A.V × B.V) = 0 := by
    rw [cone_d_apply, ha, neg_zero, map_neg, hb', add_neg_cancel]
    rfl
  refine ⟨(cone φ).cls (a, -b') hab, ?_, rfl⟩
  refine (cone φ).cls_mem_Hdeg hab ?_
  rw [mem_cone_deg, sub_add_cancel]
  exact ⟨hadeg, neg_mem hb'deg⟩

/-- If `H^{h,q}(cone φ) = ⊥`, then `φ.mapH` is surjective onto `H^{h,q}(B)`. -/
theorem cone_surjective_of_Hdeg_cone_eq_bot {A B : GComplex k} (φ : Hom A B) {h q : ℤ}
    (hcone : (cone φ).Hdeg h q = ⊥) {η : B.H} (hη : η ∈ B.Hdeg h q) :
    ∃ ξ ∈ A.Hdeg h q, φ.mapH ξ = η := by
  have hzero : (coneIncl φ).mapH η = 0 := by
    have hm := (coneIncl φ).mapH_mem_Hdeg hη
    rwa [hcone, Submodule.mem_bot] at hm
  exact exact_at_target_Hdeg φ hη hzero

/-- If `H^{h - 1, q}(cone φ) = ⊥`, then `φ.mapH` is injective on `H^{h,q}(A)`. -/
theorem cone_injective_of_Hdeg_cone_eq_bot {A B : GComplex k} (φ : Hom A B) {h q : ℤ}
    (hcone : (cone φ).Hdeg (h - 1) q = ⊥) {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q)
    (h0 : φ.mapH ξ = 0) : ξ = 0 := by
  obtain ⟨ζ, hζdeg, rfl⟩ := exact_at_source_Hdeg φ hξ h0
  rw [hcone, Submodule.mem_bot] at hζdeg
  rw [hζdeg, map_zero]

/-- Vanishing of `H^{h,q}(B)` from vanishing of `H^{h,q}(A)` and `H^{h,q}(cone φ)`. -/
theorem Hdeg_target_eq_bot_of_cone {A B : GComplex k} (φ : Hom A B) {h q : ℤ}
    (hA : A.Hdeg h q = ⊥) (hcone : (cone φ).Hdeg h q = ⊥) : B.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  obtain ⟨ξ, hξ, rfl⟩ := cone_surjective_of_Hdeg_cone_eq_bot φ hcone hη
  rw [hA, Submodule.mem_bot] at hξ
  rw [Submodule.mem_bot, hξ, map_zero]

/-- Vanishing of `H^{h,q}(A)` from vanishing of `H^{h,q}(B)` and `H^{h - 1, q}(cone φ)`. -/
theorem Hdeg_source_eq_bot_of_cone {A B : GComplex k} (φ : Hom A B) {h q : ℤ}
    (hB : B.Hdeg h q = ⊥) (hcone : (cone φ).Hdeg (h - 1) q = ⊥) : A.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have h0 : φ.mapH ξ = 0 := by
    have hm := φ.mapH_mem_Hdeg hξ
    rwa [hB, Submodule.mem_bot] at hm
  exact (Submodule.mem_bot k).mpr (cone_injective_of_Hdeg_cone_eq_bot φ hcone hξ h0)

/-- Vanishing of `H^{h,q}(cone φ)` from vanishing of `H^{h,q}(B)` and `H^{h + 1, q}(A)`. -/
theorem Hdeg_cone_eq_bot {A B : GComplex k} (φ : Hom A B) {h q : ℤ}
    (hB : B.Hdeg h q = ⊥) (hA : A.Hdeg (h + 1) q = ⊥) : (cone φ).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ζ hζ
  have h0 : coneConnect φ ζ = 0 := by
    have hm := coneConnect_mem_Hdeg φ hζ
    rwa [hA, Submodule.mem_bot] at hm
  obtain ⟨η, hη, rfl⟩ := exact_at_cone_Hdeg φ hζ h0
  rw [hB, Submodule.mem_bot] at hη
  rw [Submodule.mem_bot, hη, map_zero]

/-- Diagonal lower bound on `B` from bounds on `A` and `cone φ`. -/
theorem CohGE_target_of_cone {A B : GComplex k} (φ : Hom A B) {N : ℤ}
    (hA : A.CohGE N) (hcone : (cone φ).CohGE N) : B.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun _ _ hlt =>
    Hdeg_target_eq_bot_of_cone φ (Hdeg_eq_bot_of_CohGE hA hlt) (Hdeg_eq_bot_of_CohGE hcone hlt)

/-- Diagonal lower bound on `A` from bounds on `B` and `cone φ`. -/
theorem CohGE_source_of_cone {A B : GComplex k} (φ : Hom A B) {N : ℤ}
    (hB : B.CohGE N) (hcone : (cone φ).CohGE (N - 1)) : A.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun h q hlt =>
    Hdeg_source_eq_bot_of_cone φ (Hdeg_eq_bot_of_CohGE hB hlt)
      (Hdeg_eq_bot_of_CohGE hcone (by omega))

/-- Diagonal lower bound on `cone φ` from bounds on `B` and `A`. -/
theorem CohGE_cone {A B : GComplex k} (φ : Hom A B) {N : ℤ}
    (hB : B.CohGE N) (hA : A.CohGE (N + 1)) : (cone φ).CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun h q hlt =>
    Hdeg_cone_eq_bot φ (Hdeg_eq_bot_of_CohGE hB hlt) (Hdeg_eq_bot_of_CohGE hA (by omega))

/-- Homological upper bound on `cone φ` from upper bounds on `A` and `B`. -/
theorem CohHLE_cone {A B : GComplex k} (φ : Hom A B) {M_A M_B : ℤ}
    (hA : A.CohHLE M_A) (hB : B.CohHLE M_B) : (cone φ).CohHLE (max M_B (M_A - 1)) :=
  fun h q hh =>
    Hdeg_cone_eq_bot φ (hB h q (lt_of_le_of_lt (le_max_left _ _) hh))
      (hA (h + 1) q (by have := lt_of_le_of_lt (le_max_right M_B (M_A - 1)) hh; omega))

/-- Homological upper bound on `B` from upper bounds on `A` and `cone φ`. -/
theorem CohHLE_target_of_cone {A B : GComplex k} (φ : Hom A B) {M : ℤ}
    (hA : A.CohHLE M) (hcone : (cone φ).CohHLE M) : B.CohHLE M :=
  fun h q hh => Hdeg_target_eq_bot_of_cone φ (hA h q hh) (hcone h q hh)

/-- Homological upper bound on `A` from upper bounds on `B` and `cone φ`. -/
theorem CohHLE_source_of_cone {A B : GComplex k} (φ : Hom A B) {M : ℤ}
    (hB : B.CohHLE M) (hcone : (cone φ).CohHLE (M - 1)) : A.CohHLE M :=
  fun h q hh => Hdeg_source_eq_bot_of_cone φ (hB h q hh) (hcone (h - 1) q (by omega))

/-! ### Section 4: General `(a, b)`-ray reduction and Paper X Lemma 10.4 -/

/-- **General surjective ray induction.** Let `r : Hom (bidegShift C a b) C` be a chain map of
bidegree `(-a, -b)`. If `H(cone r)` vanishes at every point `(h + n*a, q + n*b)` along the ray
and `H(C)` vanishes at some point `(h + K*a, q + K*b)` along the ray, then `H^{h,q}(C) = ⊥`. -/
theorem Hdeg_eq_bot_of_cone_ray {C : GComplex k} {a b : ℤ}
    (r : Hom (bidegShift C a b) C) {h q : ℤ}
    (hcone : ∀ n : ℕ, (cone r).Hdeg (h + n * a) (q + n * b) = ⊥)
    (hbdd : ∃ K : ℕ, C.Hdeg (h + K * a) (q + K * b) = ⊥) :
    C.Hdeg h q = ⊥ := by
  obtain ⟨K, hK⟩ := hbdd
  induction K generalizing h q with
  | zero => simpa using hK
  | succ K ih =>
    have hnext : C.Hdeg (h + a) (q + b) = ⊥ := by
      refine ih (fun n => ?_) ?_
      · convert hcone (n + 1) using 2 <;> push_cast <;> ring
      · convert hK using 2 <;> push_cast <;> ring
    have hcone0 : (cone r).Hdeg h q = ⊥ := by simpa using hcone 0
    exact Hdeg_target_eq_bot_of_cone r hnext hcone0

/-- Pointwise ray reduction from `(cone r).CohGE N` and bounded vanishing along the ray
`(h + n*a, q + n*b)`, whenever `a + b ≤ 0`. -/
theorem Hdeg_eq_bot_of_cone_CohGE_of_bddAbove {C : GComplex k} {a b N h q : ℤ}
    (hab : a + b ≤ 0) (r : Hom (bidegShift C a b) C)
    (hcone : (cone r).CohGE N) (hlt : h + q < N)
    (hbdd : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → C.Hdeg (h + n * a) (q + n * b) = ⊥) :
    C.Hdeg h q = ⊥ := by
  obtain ⟨K, hK⟩ := hbdd
  refine Hdeg_eq_bot_of_cone_ray r (fun n => ?_) ⟨K, hK K le_rfl⟩
  refine Hdeg_eq_bot_of_CohGE hcone ?_
  have hnonpos : (n : ℤ) * (a + b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hab
  linarith

/-- **General `(a, b)`-ray reduction for `CohGE` under `CohHLE`.**
If `r : Hom (bidegShift C a b) C` shifts bidegree by `(-a, -b)` with `0 < a` and `a + b ≤ 0`,
and `C` is cohomologically bounded above (`C.CohHLE M`), then `(cone r).CohGE N` implies
`C.CohGE N`. -/
theorem CohGE_of_cone_CohGE_of_CohHLE {C : GComplex k} {a b M N : ℤ}
    (ha : 0 < a) (hab : a + b ≤ 0) (r : Hom (bidegShift C a b) C)
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE N := by
  rw [CohGE_iff_Hdeg_eq_bot]
  intro h q hlt
  refine Hdeg_eq_bot_of_cone_CohGE_of_bddAbove hab r hcone hlt ?_
  refine ⟨(M + 1 - h).toNat, fun n hn => hM _ _ ?_⟩
  have h1 : M + 1 - h ≤ (n : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hn)
  have h2 : (n : ℤ) ≤ (n : ℤ) * a := by nlinarith
  linarith

/-- Symmetric ray reduction for `a < 0` and `a + b ≤ 0`, when `C` is cohomologically bounded
below in homological degree (`∀ h q, h < M → C.Hdeg h q = ⊥`). -/
theorem CohGE_of_cone_CohGE_of_CohHGE {C : GComplex k} {a b M N : ℤ}
    (ha : a < 0) (hab : a + b ≤ 0) (r : Hom (bidegShift C a b) C)
    (hcone : (cone r).CohGE N) (hM : ∀ h q : ℤ, h < M → C.Hdeg h q = ⊥) : C.CohGE N := by
  rw [CohGE_iff_Hdeg_eq_bot]
  intro h q hlt
  refine Hdeg_eq_bot_of_cone_CohGE_of_bddAbove hab r hcone hlt ?_
  refine ⟨(h + 1 - M).toNat, fun n hn => hM _ _ ?_⟩
  have h1 : h + 1 - M ≤ (n : ℤ) := le_trans (Int.self_le_toNat _) (Int.ofNat_le.mpr hn)
  have h2 : (n : ℤ) * a ≤ -(n : ℤ) := by nlinarith
  linarith

/-- **General injective ray induction.** Let `r : Hom (bidegShift C (-a) b) C` be a chain map
of bidegree `(a, -b)`. If `H(cone r)` vanishes at `(h + (n + 1)*a - 1, q - (n + 1)*b)` for all
`n : ℕ` and `H(C)` vanishes at some `(h + K*a, q - K*b)`, then `H^{h,q}(C) = ⊥`. -/
theorem Hdeg_eq_bot_of_cone_injective_ray {C : GComplex k} {a b : ℤ}
    (r : Hom (bidegShift C (-a) b) C) {h q : ℤ}
    (hcone : ∀ n : ℕ, (cone r).Hdeg (h + (n + 1 : ℕ) * a - 1) (q - (n + 1 : ℕ) * b) = ⊥)
    (hbdd : ∃ K : ℕ, C.Hdeg (h + K * a) (q - K * b) = ⊥) :
    C.Hdeg h q = ⊥ := by
  obtain ⟨K, hK⟩ := hbdd
  induction K generalizing h q with
  | zero => simpa using hK
  | succ K ih =>
    have hnext : C.Hdeg (h + a) (q - b) = ⊥ := by
      refine ih (fun n => ?_) ?_
      · convert hcone (n + 1) using 2 <;> push_cast <;> ring
      · convert hK using 2 <;> push_cast <;> ring
    have hcone0 : (cone r).Hdeg (h + a - 1) (q - b) = ⊥ := by
      simpa using hcone 0
    have hsrc : (bidegShift C (-a) b).Hdeg (h + a) (q - b) = ⊥ :=
      Hdeg_source_eq_bot_of_cone r hnext hcone0
    have hsrc' : C.Hdeg (h + a + -a) (q - b + b) = ⊥ := hsrc
    simpa only [add_neg_cancel_right, sub_add_cancel] using hsrc'

/-- Dual `(a, -b)`-ray reduction for a bidegree-`(a, -b)` map `r : Hom (bidegShift C (-a) b) C`
with `0 < a` and `a ≤ b`: `(cone r).CohGE N` and `C.CohHLE M` yield
`C.CohGE (N + 1 + (b - a))`. -/
theorem CohGE_of_cone_CohGE_of_CohHLE_injective {C : GComplex k} {a b M N : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (r : Hom (bidegShift C (-a) b) C)
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + 1 + (b - a)) := by
  rw [CohGE_iff_Hdeg_eq_bot]
  intro h q hlt
  refine Hdeg_eq_bot_of_cone_injective_ray r (fun n => ?_) ?_
  · refine Hdeg_eq_bot_of_CohGE hcone ?_
    have hnonpos : (n : ℤ) * (a - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (by omega)
    have hcast : ((n + 1 : ℕ) : ℤ) * a - ((n + 1 : ℕ) : ℤ) * b =
        (n : ℤ) * (a - b) + (a - b) := by push_cast; ring
    linarith
  · refine ⟨(M + 1 - h).toNat, hM _ _ ?_⟩
    have h1 : M + 1 - h ≤ ((M + 1 - h).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((M + 1 - h).toNat : ℤ) ≤ ((M + 1 - h).toNat : ℤ) * a := by nlinarith
    linarith

/-- Outgoing-map ray reduction: for `r : Hom C (bidegShift C (-a) b)` (of bidegree `(-a, b)`),
if `0 < a`, `a ≤ b`, `(cone r).CohGE N`, and `C.CohHLE M`, then `C.CohGE (N + a - b)`.
In particular, when `a = b`, `C.CohGE N`. -/
theorem CohGE_of_cone_outgoing_CohGE_of_CohHLE {C : GComplex k} {a b M N : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (r : Hom C (bidegShift C (-a) b))
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + a - b) := by
  let r' : Hom (bidegShift C a (-b)) C :=
    { f := r.f
      comm := r.comm
      deg_le := fun h q x hx => by
        have hy := r.deg_le (h + a) (q + -b) hx
        have hy' : r.f x ∈ C.deg (h + a + -a) (q + -b + b) := hy
        change r.f x ∈ C.deg h q
        simpa only [add_neg_cancel_right, neg_add_cancel_right] using hy' }
  have hcone' : (cone r').CohGE (N + a - b) := by
    rw [CohGE_iff_Hdeg_eq_bot]
    intro h q hlt
    rw [Hdeg_eq_bot_iff_primitives]
    intro x hx hd
    have hx' : x ∈ (cone r).deg (h + a) (q - b) := by
      rcases x with ⟨u, v⟩
      rw [mem_cone_deg] at hx ⊢
      refine ⟨?_, ?_⟩
      · have hu : u ∈ C.deg (h + 1 + a) (q + -b) := hx.1
        change u ∈ C.deg (h + a + 1) (q - b)
        rwa [show h + a + 1 = h + 1 + a by omega, show q - b = q + -b by omega]
      · have hv : v ∈ C.deg h q := hx.2
        change v ∈ C.deg (h + a + -a) (q - b + b)
        rwa [add_neg_cancel_right, sub_add_cancel]
    exact Hdeg_eq_bot_iff_primitives.mp (Hdeg_eq_bot_of_CohGE hcone (by omega)) x hx' hd
  exact CohGE_of_cone_CohGE_of_CohHLE ha (by omega) r' hcone' hM

/-! #### Functoriality of cones and Paper X Lemma 10.4 specializations -/

/-- The chain map on mapping cones induced by a commutative square of chain maps. -/
def coneMap {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (eA : Hom A A') (eB : Hom B B') (hsq : ∀ x : A.V, eB.f (φ.f x) = φ'.f (eA.f x)) :
    Hom (cone φ) (cone φ') where
  f := LinearMap.prodMap eA.f eB.f
  comm := by
    refine LinearMap.ext fun ⟨u, v⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply]
    change (eA.f ((cone φ).d (u, v)).1, eB.f ((cone φ).d (u, v)).2) =
      (cone φ').d (eA.f u, eB.f v)
    rw [cone_d_apply, cone_d_apply]
    exact Prod.ext (by rw [map_neg, eA.comm_apply])
      (by rw [map_add, hsq, eB.comm_apply])
  deg_le := fun _ _ ⟨_, _⟩ ⟨hu, hv⟩ => ⟨eA.deg_le _ _ hu, eB.deg_le _ _ hv⟩

/-- A chain map with a two-sided chain inverse is a quasi-isomorphism. -/
theorem quasiIso_of_inv {A B : GComplex k} (e : Hom A B) (eInv : Hom B A)
    (hL : ∀ x, eInv.f (e.f x) = x) (hR : ∀ y, e.f (eInv.f y) = y) : e.QuasiIso := by
  have hcompL : ∀ ξ : A.H, eInv.mapH (e.mapH ξ) = ξ := fun ξ => by
    rw [← Hom.mapH_comp, Hom.mapH_congr (ψ := Hom.id A) hL, Hom.mapH_id]
  have hcompR : ∀ η : B.H, e.mapH (eInv.mapH η) = η := fun η => by
    rw [← Hom.mapH_comp, Hom.mapH_congr (ψ := Hom.id B) hR, Hom.mapH_id]
  exact ⟨fun ξ₁ ξ₂ h => by rw [← hcompL ξ₁, ← hcompL ξ₂, h], fun η => ⟨eInv.mapH η, hcompR η⟩⟩

/-- If two chain maps are intertwined by chain isomorphisms, their mapping cones are
quasi-isomorphic and hence satisfy the same `CohGE` bounds. -/
theorem cone_CohGE_of_iso {A B A' B' : GComplex k} (φ : Hom A B) (φ' : Hom A' B')
    (eA : Hom A A') (eAInv : Hom A' A) (eB : Hom B B') (eBInv : Hom B' B)
    (hAL : ∀ x, eAInv.f (eA.f x) = x) (hAR : ∀ x, eA.f (eAInv.f x) = x)
    (hBL : ∀ y, eBInv.f (eB.f y) = y) (hBR : ∀ y, eB.f (eBInv.f y) = y)
    (hsq : ∀ x : A.V, eB.f (φ.f x) = φ'.f (eA.f x)) {N : ℤ}
    (hcone : (cone φ).CohGE N) : (cone φ').CohGE N := by
  have hsqInv : ∀ x' : A'.V, eBInv.f (φ'.f x') = φ.f (eAInv.f x') := fun x' => by
    have h := congrArg eBInv.f (hsq (eAInv.f x'))
    rw [hBL, hAR] at h
    exact h.symm
  let f := coneMap φ φ' eA eB hsq
  let g := coneMap φ' φ eAInv eBInv hsqInv
  have hqi : f.QuasiIso := quasiIso_of_inv f g
    (fun ⟨u, v⟩ => Prod.ext (hAL u) (hBL v))
    (fun ⟨u, v⟩ => Prod.ext (hAR u) (hBR v))
  exact (CohGE_iff_of_quasiIso f hqi N).mp hcone

private def toShiftShiftQshiftTwo (C : GComplex k) :
    Hom (bidegShift C 2 (-2)) (C.shift.shift.qshift 2) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change C.d x = -(-C.d x)
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h + 1 + 1) (q - 2)
    change x ∈ C.deg (h + 2) (q + -2) at hx
    rwa [show h + 1 + 1 = h + 2 by omega, show q - 2 = q + -2 by omega]

private def fromShiftShiftQshiftTwo (C : GComplex k) :
    Hom (C.shift.shift.qshift 2) (bidegShift C 2 (-2)) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change -(-C.d x) = C.d x
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h + 2) (q + -2)
    change x ∈ C.deg (h + 1 + 1) (q - 2) at hx
    rwa [show h + 2 = h + 1 + 1 by omega, show q + -2 = q - 2 by omega]

private def toUnshiftUnshiftQshiftNegTwo (C : GComplex k) :
    Hom (bidegShift C (-2) 2) (C.unshift.unshift.qshift (-2)) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change C.d x = -(-C.d x)
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h - 1 - 1) (q - -2)
    change x ∈ C.deg (h + -2) (q + 2) at hx
    rwa [show h - 1 - 1 = h + -2 by omega, show q - -2 = q + 2 by omega]

private def fromUnshiftUnshiftQshiftNegTwo (C : GComplex k) :
    Hom (C.unshift.unshift.qshift (-2)) (bidegShift C (-2) 2) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change -(-C.d x) = C.d x
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h + -2) (q + 2)
    change x ∈ C.deg (h - 1 - 1) (q - -2) at hx
    rwa [show h + -2 = h - 1 - 1 by omega, show q + 2 = q - -2 by omega]

private def toUnshiftUnshiftQshiftTwo (C : GComplex k) :
    Hom (bidegShift C (-2) (-2)) (C.unshift.unshift.qshift 2) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change C.d x = -(-C.d x)
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h - 1 - 1) (q - 2)
    change x ∈ C.deg (h + -2) (q + -2) at hx
    rwa [show h - 1 - 1 = h + -2 by omega, show q - 2 = q + -2 by omega]

private def fromUnshiftUnshiftQshiftTwo (C : GComplex k) :
    Hom (C.unshift.unshift.qshift 2) (bidegShift C (-2) (-2)) where
  f := LinearMap.id
  comm := LinearMap.ext fun x => by
    change -(-C.d x) = C.d x
    rw [neg_neg]
  deg_le := fun h q x hx => by
    change x ∈ C.deg (h + -2) (q + -2)
    change x ∈ C.deg (h - 1 - 1) (q - 2) at hx
    rwa [show h + -2 = h - 1 - 1 by omega, show q + -2 = q - 2 by omega]

/-- **Paper X Lemma 10.4 (pointwise ray version).** Let `r : Hom (C.shift.shift.qshift 2) C` be
a bidegree-`(-2, 2)` chain endomorphism of `C`. If `(cone r).CohGE N` and `H^{h + 2k, q - 2k}(C)`
vanishes for sufficiently large `k`, then `H^{h, q}(C) = ⊥` whenever `h + q < N`. -/
theorem Hdeg_eq_bot_of_cone_negTwo_two_of_ray {C : GComplex k}
    (r : Hom (C.shift.shift.qshift 2) C) {N h q : ℤ}
    (hcone : (cone r).CohGE N) (hlt : h + q < N)
    (hbdd : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → C.Hdeg (h + 2 * n) (q - 2 * n) = ⊥) :
    C.Hdeg h q = ⊥ := by
  let r' : Hom (bidegShift C 2 (-2)) C := r.comp (toShiftShiftQshiftTwo C)
  have hcone' : (cone r').CohGE N :=
    cone_CohGE_of_iso r r' (fromShiftShiftQshiftTwo C) (toShiftShiftQshiftTwo C)
      (Hom.id C) (Hom.id C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hcone
  refine Hdeg_eq_bot_of_cone_CohGE_of_bddAbove (a := 2) (b := -2) (by omega) r' hcone' hlt ?_
  obtain ⟨K, hK⟩ := hbdd
  refine ⟨K, fun n hn => ?_⟩
  rw [show h + (n : ℤ) * 2 = h + 2 * n by ring, show q + (n : ℤ) * (-2) = q - 2 * n by ring]
  exact hK n hn

/-- **Paper X Lemma 10.4 (headline ray-reduction lower bound).**
Let `r : Hom (C.shift.shift.qshift 2) C` be a bidegree-`(-2, 2)` chain endomorphism of `C`.
If `(cone r).CohGE N` and `C.CohHLE M`, then `C.CohGE N`. -/
theorem CohGE_of_cone_negTwo_two_of_CohHLE {C : GComplex k}
    (r : Hom (C.shift.shift.qshift 2) C) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE N := by
  let r' : Hom (bidegShift C 2 (-2)) C := r.comp (toShiftShiftQshiftTwo C)
  have hcone' : (cone r').CohGE N :=
    cone_CohGE_of_iso r r' (fromShiftShiftQshiftTwo C) (toShiftShiftQshiftTwo C)
      (Hom.id C) (Hom.id C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hcone
  exact CohGE_of_cone_CohGE_of_CohHLE (a := 2) (b := -2) (by omega) (by omega) r' hcone' hM

/-- **Paper X Lemma 10.4 (outgoing `(-2, 2)` convention).**
For a bidegree-`(-2, 2)` chain map written as `r : Hom C (C.unshift.unshift.qshift (-2))`,
if `(cone r).CohGE N` and `C.CohHLE M`, then `C.CohGE N`. -/
theorem CohGE_of_cone_outgoing_negTwo_two_of_CohHLE {C : GComplex k}
    (r : Hom C (C.unshift.unshift.qshift (-2))) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE N := by
  let r' : Hom C (bidegShift C (-2) 2) := (fromUnshiftUnshiftQshiftNegTwo C).comp r
  have hcone' : (cone r').CohGE N :=
    cone_CohGE_of_iso r r' (Hom.id C) (Hom.id C) (fromUnshiftUnshiftQshiftNegTwo C)
      (toUnshiftUnshiftQshiftNegTwo C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) hcone
  have hres := CohGE_of_cone_outgoing_CohGE_of_CohHLE (a := 2) (b := 2) (by omega) (by omega)
    r' hcone' hM
  rwa [show N + 2 - 2 = N by omega] at hres

/-- **Dual `(2, -2)` ray reduction (injective ray).**
For a bidegree-`(2, -2)` chain map `r : Hom (C.unshift.unshift.qshift (-2)) C`, if
`(cone r).CohGE N` and `C.CohHLE M`, then `C.CohGE (N + 1)` (and hence `C.CohGE N`). -/
theorem CohGE_of_cone_two_negTwo_of_CohHLE {C : GComplex k}
    (r : Hom (C.unshift.unshift.qshift (-2)) C) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + 1) := by
  let r' : Hom (bidegShift C (-2) 2) C := r.comp (toUnshiftUnshiftQshiftNegTwo C)
  have hcone' : (cone r').CohGE N :=
    cone_CohGE_of_iso r r' (fromUnshiftUnshiftQshiftNegTwo C) (toUnshiftUnshiftQshiftNegTwo C)
      (Hom.id C) (Hom.id C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hcone
  have hres := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r' hcone' hM
  rwa [show N + 1 + (2 - 2) = N + 1 by omega] at hres

/-- Outgoing dual `(2, -2)` ray reduction: for `r : Hom C (C.shift.shift.qshift 2)`, if
`(cone r).CohGE N` and `C.CohHLE M`, then `C.CohGE (N + 1)`. -/
theorem CohGE_of_cone_outgoing_two_negTwo_of_CohHLE {C : GComplex k}
    (r : Hom C (C.shift.shift.qshift 2)) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : C.CohHLE M) : C.CohGE (N + 1) := by
  let r0 : Hom C (bidegShift C 2 (-2)) := (fromShiftShiftQshiftTwo C).comp r
  have hcone0 : (cone r0).CohGE N :=
    cone_CohGE_of_iso r r0 (Hom.id C) (Hom.id C) (fromShiftShiftQshiftTwo C)
      (toShiftShiftQshiftTwo C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hcone
  let r' : Hom (bidegShift C (-2) 2) C :=
    { f := r0.f
      comm := r0.comm
      deg_le := fun h q x hx => by
        have hy := r0.deg_le (h + -2) (q + 2) hx
        have hy' : r0.f x ∈ C.deg (h + -2 + 2) (q + 2 + -2) := hy
        change r0.f x ∈ C.deg h q
        simpa only [neg_add_cancel_right, add_neg_cancel_right] using hy' }
  have hcone' : (cone r').CohGE N := by
    rw [CohGE_iff_Hdeg_eq_bot]
    intro h q hlt
    rw [Hdeg_eq_bot_iff_primitives]
    intro x hx hd
    have hx' : x ∈ (cone r0).deg (h - 2) (q + 2) := by
      rcases x with ⟨u, v⟩
      rw [mem_cone_deg] at hx ⊢
      refine ⟨?_, ?_⟩
      · have hu : u ∈ C.deg (h + 1 + -2) (q + 2) := hx.1
        change u ∈ C.deg (h - 2 + 1) (q + 2)
        rwa [show h - 2 + 1 = h + 1 + -2 by omega]
      · have hv : v ∈ C.deg h q := hx.2
        change v ∈ C.deg (h - 2 + 2) (q + 2 + -2)
        rwa [sub_add_cancel, add_neg_cancel_right]
    exact Hdeg_eq_bot_iff_primitives.mp (Hdeg_eq_bot_of_CohGE hcone0 (by omega)) x hx' hd
  have hres := CohGE_of_cone_CohGE_of_CohHLE_injective (a := 2) (b := 2) (by omega) (by omega)
    r' hcone' hM
  rwa [show N + 1 + (2 - 2) = N + 1 by omega] at hres

/-- For a bidegree-`(2, 2)` chain map `r : Hom (C.unshift.unshift.qshift 2) C`, the ray
`(h - 2k, q - 2k)` decreases both `h` and `δ = h + q`, so `(cone r).CohGE N` together with a
homological lower bound on `C` yields `C.CohGE N`. -/
theorem CohGE_of_cone_unshift_unshift_qshift_two_of_CohHGE {C : GComplex k}
    (r : Hom (C.unshift.unshift.qshift 2) C) {M N : ℤ}
    (hcone : (cone r).CohGE N) (hM : ∀ h q : ℤ, h < M → C.Hdeg h q = ⊥) : C.CohGE N := by
  let r' : Hom (bidegShift C (-2) (-2)) C := r.comp (toUnshiftUnshiftQshiftTwo C)
  have hcone' : (cone r').CohGE N :=
    cone_CohGE_of_iso r r' (fromUnshiftUnshiftQshiftTwo C) (toUnshiftUnshiftQshiftTwo C)
      (Hom.id C) (Hom.id C) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) hcone
  exact CohGE_of_cone_CohGE_of_CohHGE (a := -2) (b := -2) (by omega) (by omega) r' hcone' hM

/-! ### Section 5: Iterated cones and multi-ray reduction -/

/-- The mapping cone of a ray map `r : Hom (bidegShift C a b) C` with `0 ≤ a` inherits the
homological upper bound `CohHLE M` of `C`. -/
theorem cone_CohHLE_of_ray {C : GComplex k} {a b M : ℤ} (ha : 0 ≤ a)
    (r : Hom (bidegShift C a b) C) (hM : C.CohHLE M) : (cone r).CohHLE M := by
  have hsrc : (bidegShift C a b).CohHLE (M - a) := by
    rw [bidegShift_CohHLE_iff]
    simpa [sub_add_cancel] using hM
  have hmax : max M (M - a - 1) = M := max_eq_left (by omega)
  simpa only [hmax] using CohHLE_cone r hsrc hM

/-- Sequential two-step ray reduction: if `r₁` is a ray map on `C` and `r₂` is a ray map on
`cone r₁`, then `(cone r₂).CohGE N` and `C.CohHLE M` imply `C.CohGE N`. -/
theorem CohGE_of_sequential_cone {C : GComplex k} {a₁ b₁ a₂ b₂ M N : ℤ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ + b₁ ≤ 0) (ha₂ : 0 < a₂) (hab₂ : a₂ + b₂ ≤ 0)
    (r₁ : Hom (bidegShift C a₁ b₁) C)
    (r₂ : Hom (bidegShift (cone r₁) a₂ b₂) (cone r₁))
    (hcone₂ : (cone r₂).CohGE N) (hM : C.CohHLE M) : C.CohGE N := by
  have hM₁ : (cone r₁).CohHLE M := cone_CohHLE_of_ray (le_of_lt ha₁) r₁ hM
  have hcone₁ : (cone r₁).CohGE N := CohGE_of_cone_CohGE_of_CohHLE ha₂ hab₂ r₂ hcone₂ hM₁
  exact CohGE_of_cone_CohGE_of_CohHLE ha₁ hab₁ r₁ hcone₁ hM

/-- Given two commuting ray endomorphisms `r₁, r₂` of `C`, the induced chain endomorphism of
`cone r₁` acting diagonally as `(u, v) ↦ (r₂ u, r₂ v)`. -/
def coneMapOfComm {C : GComplex k} {a₁ b₁ a₂ b₂ : ℤ}
    (r₁ : Hom (bidegShift C a₁ b₁) C) (r₂ : Hom (bidegShift C a₂ b₂) C)
    (hcomm : ∀ x : C.V, r₁.f (r₂.f x) = r₂.f (r₁.f x)) :
    Hom (bidegShift (cone r₁) a₂ b₂) (cone r₁) where
  f := LinearMap.prodMap r₂.f r₂.f
  comm := by
    refine LinearMap.ext fun ⟨u, v⟩ => ?_
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply]
    change (r₂.f ((cone r₁).d (u, v)).1, r₂.f ((cone r₁).d (u, v)).2) =
      (cone r₁).d (r₂.f u, r₂.f v)
    rw [cone_d_apply, cone_d_apply]
    exact Prod.ext (by rw [map_neg, r₂.comm_apply]) (by rw [map_add, hcomm, r₂.comm_apply])
  deg_le := fun h q x hx => by
    obtain ⟨u, v⟩ := x
    obtain ⟨hu, hv⟩ := hx
    refine ⟨?_, r₂.deg_le h q hv⟩
    have hu' : u ∈ (bidegShift C a₂ b₂).deg (h + 1 + a₁) (q + b₁) := by
      change u ∈ C.deg (h + 1 + a₁ + a₂) (q + b₁ + b₂)
      change u ∈ C.deg (h + a₂ + 1 + a₁) (q + b₂ + b₁) at hu
      convert hu using 2 <;> ring
    exact r₂.deg_le (h + 1 + a₁) (q + b₁) hu'

/-- The 2-step Koszul-type iterated cone of two commuting ray endomorphisms `r₁, r₂` of `C`. -/
abbrev iteratedCone {C : GComplex k} {a₁ b₁ a₂ b₂ : ℤ}
    (r₁ : Hom (bidegShift C a₁ b₁) C) (r₂ : Hom (bidegShift C a₂ b₂) C)
    (hcomm : ∀ x : C.V, r₁.f (r₂.f x) = r₂.f (r₁.f x)) : GComplex k :=
  cone (coneMapOfComm r₁ r₂ hcomm)

/-- **Iterated ray reduction for commuting endomorphisms.**
If `r₁, r₂` are commuting ray endomorphisms of `C` with `0 < a₁`, `a₁ + b₁ ≤ 0`, `0 < a₂`,
`a₂ + b₂ ≤ 0`, then `(iteratedCone r₁ r₂ hcomm).CohGE N` and `C.CohHLE M` imply `C.CohGE N`. -/
theorem CohGE_of_iterated_cone {C : GComplex k} {a₁ b₁ a₂ b₂ M N : ℤ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ + b₁ ≤ 0) (ha₂ : 0 < a₂) (hab₂ : a₂ + b₂ ≤ 0)
    (r₁ : Hom (bidegShift C a₁ b₁) C) (r₂ : Hom (bidegShift C a₂ b₂) C)
    (hcomm : ∀ x : C.V, r₁.f (r₂.f x) = r₂.f (r₁.f x))
    (hcone : (iteratedCone r₁ r₂ hcomm).CohGE N) (hM : C.CohHLE M) : C.CohGE N :=
  CohGE_of_sequential_cone ha₁ hab₁ ha₂ hab₂ r₁ (coneMapOfComm r₁ r₂ hcomm) hcone hM

/-- A finite sequential tower of ray cones starting at `C`. -/
inductive RayConeTower : GComplex k → GComplex k → Type 1 where
  /-- Length-zero tower from `C` to `C`. -/
  | nil (C : GComplex k) : RayConeTower C C
  /-- Adjoin one ray cone step with `0 < a` and `a + b ≤ 0`. -/
  | cons {C D : GComplex k} {a b : ℤ} (ha : 0 < a) (hab : a + b ≤ 0)
      (r : Hom (bidegShift C a b) C) (rest : RayConeTower (cone r) D) : RayConeTower C D

/-- Multi-step ray reduction along any finite `RayConeTower`: if the top iterated cone `D`
satisfies `D.CohGE N` and the base complex `C` satisfies `C.CohHLE M`, then `C.CohGE N`. -/
theorem CohGE_of_cone_tower {C D : GComplex k} (T : RayConeTower C D) {M N : ℤ}
    (hD : D.CohGE N) (hM : C.CohHLE M) : C.CohGE N := by
  induction T with
  | nil _ => exact hD
  | cons ha hab r rest ih =>
    have hcone : (cone r).CohGE N := ih hD (cone_CohHLE_of_ray (le_of_lt ha) r hM)
    exact CohGE_of_cone_CohGE_of_CohHLE ha hab r hcone hM

/-! ### Section 6: Short exact sequences and extension closure -/

/-- A short exact sequence `0 → A → B → C → 0` of bigraded chain complexes. -/
structure ShortExact (A B C : GComplex k) where
  /-- The injective chain map `A → B`. -/
  i : Hom A B
  /-- The surjective chain map `B → C`. -/
  p : Hom B C
  /-- Injectivity of `i` on underlying modules. -/
  i_injective : Function.Injective i.f
  /-- Surjectivity of `p` on underlying modules. -/
  p_surjective : Function.Surjective p.f
  /-- Exactness at `B`: `ker p = range i`. -/
  exact : ∀ x : B.V, p.f x = 0 ↔ ∃ a : A.V, i.f a = x

namespace ShortExact

/-- The canonical short exact sequence `0 → B → cone φ → A[1] → 0` of a mapping cone. -/
def ofCone {A B : GComplex k} (φ : Hom A B) : ShortExact B (cone φ) A.shift where
  i := coneIncl φ
  p := coneProj φ
  i_injective := fun _ _ h => congrArg Prod.snd h
  p_surjective := fun a => ⟨(a, 0), rfl⟩
  exact := fun ⟨_, b⟩ =>
    ⟨fun ha => ⟨b, Prod.ext ha.symm rfl⟩, fun ⟨_, hb⟩ => (congrArg Prod.fst hb).symm⟩

/-- In a short exact sequence, every homogeneous element of `C` lifts to a homogeneous element
of `B` of the same bidegree. -/
theorem exists_lift_mem_deg {A B C : GComplex k} (E : ShortExact A B C)
    {h q : ℤ} {c : C.V} (hc : c ∈ C.deg h q) :
    ∃ b ∈ B.deg h q, E.p.f b = c := by
  obtain ⟨b, rfl⟩ := E.p_surjective c
  refine ⟨B.proj (h, q) b, B.proj_mem (h, q) b, ?_⟩
  rw [E.p.proj_apply, C.proj_of_mem (h, q) hc]

/-- In a short exact sequence, every homogeneous element of `ker p` comes from a homogeneous
element of `A` of the same bidegree. -/
theorem exists_preimage_mem_deg {A B C : GComplex k} (E : ShortExact A B C)
    {h q : ℤ} {b : B.V} (hb : b ∈ B.deg h q) (hp : E.p.f b = 0) :
    ∃ a ∈ A.deg h q, E.i.f a = b := by
  obtain ⟨a, rfl⟩ := (E.exact b).mp hp
  refine ⟨A.proj (h, q) a, A.proj_mem (h, q) a, ?_⟩
  rw [E.i.proj_apply, B.proj_of_mem (h, q) hb]

/-- Exactness at the middle term `H^{h,q}(B)` of a short exact sequence. -/
theorem exact_middle_Hdeg {A B C : GComplex k} (E : ShortExact A B C) {h q : ℤ}
    {η : B.H} (hη : η ∈ B.Hdeg h q) (hp : E.p.mapH η = 0) :
    ∃ ξ ∈ A.Hdeg h q, E.i.mapH ξ = η := by
  obtain ⟨b, hdb, hbdeg, rfl⟩ := B.exists_cls_of_mem_Hdeg hη
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hp
  obtain ⟨c, hc⟩ := hp
  obtain ⟨c', hc'deg, hc'⟩ := C.exists_primitive_of_mem_deg (E.p.map_mem_deg hbdeg) c hc
  obtain ⟨y, hydeg, hy⟩ := E.exists_lift_mem_deg hc'deg
  have hker : E.p.f (b - B.d y) = 0 := by
    rw [map_sub, E.p.comm_apply, hy, hc', sub_self]
  have hsubdeg : b - B.d y ∈ B.deg h q := by
    refine sub_mem hbdeg ?_
    simpa [sub_add_cancel] using B.d_deg (h - 1) q y hydeg
  obtain ⟨a, hadeg, ha⟩ := E.exists_preimage_mem_deg hsubdeg hker
  have hda : A.d a = 0 := E.i_injective (by
    rw [E.i.comm_apply, ha, map_sub, hdb, B.d_d, sub_self, map_zero])
  refine ⟨A.cls a hda, A.cls_mem_Hdeg hda hadeg, ?_⟩
  rw [Hom.mapH_cls]
  exact B.cls_eq_of_sub_eq_d _ hdb (-y) (by rw [map_neg, ha]; abel)

/-- Vanishing of `H^{h,q}(B)` from vanishing of `H^{h,q}(A)` and `H^{h,q}(C)`. -/
theorem Hdeg_middle_eq_bot {A B C : GComplex k} (E : ShortExact A B C) {h q : ℤ}
    (hA : A.Hdeg h q = ⊥) (hC : C.Hdeg h q = ⊥) : B.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro η hη
  have hp : E.p.mapH η = 0 := by
    have hm := E.p.mapH_mem_Hdeg hη
    rwa [hC, Submodule.mem_bot] at hm
  obtain ⟨ξ, hξ, rfl⟩ := E.exact_middle_Hdeg hη hp
  rw [hA, Submodule.mem_bot] at hξ
  rw [Submodule.mem_bot, hξ, map_zero]

/-- Vanishing of `H^{h,q}(A)` from vanishing of `H^{h,q}(B)` and `H^{h - 1, q}(C)`. -/
theorem Hdeg_left_eq_bot {A B C : GComplex k} (E : ShortExact A B C) {h q : ℤ}
    (hB : B.Hdeg h q = ⊥) (hC : C.Hdeg (h - 1) q = ⊥) : A.Hdeg h q = ⊥ := by
  rw [Hdeg_eq_bot_iff_primitives]
  intro a hadeg hda
  have hdb : B.d (E.i.f a) = 0 := E.i.map_closed hda
  obtain ⟨b, hb⟩ := Hdeg_eq_bot_iff_primitives.mp hB (E.i.f a) (E.i.map_mem_deg hadeg) hdb
  obtain ⟨b', hb'deg, hb'⟩ := B.exists_primitive_of_mem_deg (E.i.map_mem_deg hadeg) b hb
  have hpc : C.d (E.p.f b') = 0 := by
    rw [← E.p.comm_apply, hb']
    exact (E.exact (E.i.f a)).mpr ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := Hdeg_eq_bot_iff_primitives.mp hC (E.p.f b') (E.p.map_mem_deg hb'deg) hpc
  obtain ⟨c', hc'deg, hc'⟩ := C.exists_primitive_of_mem_deg (E.p.map_mem_deg hb'deg) c hc
  obtain ⟨w, hwdeg, hw⟩ := E.exists_lift_mem_deg hc'deg
  have hker : E.p.f (b' - B.d w) = 0 := by
    rw [map_sub, E.p.comm_apply, hw, hc', sub_self]
  have hsubdeg : b' - B.d w ∈ B.deg (h - 1) q := by
    refine sub_mem hb'deg ?_
    simpa [sub_add_cancel] using B.d_deg (h - 1 - 1) q w hwdeg
  obtain ⟨u, _, hu⟩ := E.exists_preimage_mem_deg hsubdeg hker
  refine ⟨u, E.i_injective ?_⟩
  rw [E.i.comm_apply, hu, map_sub, hb', B.d_d, sub_zero]

/-- Vanishing of `H^{h,q}(C)` from vanishing of `H^{h,q}(B)` and `H^{h + 1, q}(A)`. -/
theorem Hdeg_right_eq_bot {A B C : GComplex k} (E : ShortExact A B C) {h q : ℤ}
    (hB : B.Hdeg h q = ⊥) (hA : A.Hdeg (h + 1) q = ⊥) : C.Hdeg h q = ⊥ := by
  rw [Hdeg_eq_bot_iff_primitives]
  intro c hcdeg hdc
  obtain ⟨b, hbdeg, hb⟩ := E.exists_lift_mem_deg hcdeg
  have hker : E.p.f (B.d b) = 0 := by rw [E.p.comm_apply, hb, hdc]
  obtain ⟨a, hadeg, ha⟩ := E.exists_preimage_mem_deg (B.d_deg h q b hbdeg) hker
  have hda : A.d a = 0 := E.i_injective (by rw [E.i.comm_apply, ha, B.d_d, map_zero])
  obtain ⟨u, hu⟩ := Hdeg_eq_bot_iff_primitives.mp hA a hadeg hda
  obtain ⟨u', hu'deg, hu'⟩ := A.exists_primitive_of_mem_deg hadeg u hu
  have hcycle : B.d (b - E.i.f u') = 0 := by
    rw [map_sub, ← E.i.comm_apply, hu', ha, sub_self]
  have hsubdeg : b - E.i.f u' ∈ B.deg h q := by
    refine sub_mem hbdeg ?_
    simpa [add_sub_cancel_right] using E.i.map_mem_deg hu'deg
  obtain ⟨y, hy⟩ := Hdeg_eq_bot_iff_primitives.mp hB (b - E.i.f u') hsubdeg hcycle
  refine ⟨E.p.f y, ?_⟩
  rw [← E.p.comm_apply, hy, map_sub, hb, (E.exact (E.i.f u')).mpr ⟨u', rfl⟩, sub_zero]

/-- **Extension closure for `CohGE`:** in `0 → A → B → C → 0`, if `A.CohGE N` and `C.CohGE N`,
then `B.CohGE N`. -/
theorem CohGE_middle {A B C : GComplex k} (E : ShortExact A B C) {N : ℤ}
    (hA : A.CohGE N) (hC : C.CohGE N) : B.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun _ _ hlt =>
    E.Hdeg_middle_eq_bot (Hdeg_eq_bot_of_CohGE hA hlt) (Hdeg_eq_bot_of_CohGE hC hlt)

/-- **Left bound in a short exact sequence:** in `0 → A → B → C → 0`, if `B.CohGE N` and
`C.CohGE (N - 1)` (in particular `C.CohGE (N + 1)` or `C.CohGE N`), then `A.CohGE N`. -/
theorem CohGE_left {A B C : GComplex k} (E : ShortExact A B C) {N : ℤ}
    (hB : B.CohGE N) (hC : C.CohGE (N - 1)) : A.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun h q hlt =>
    E.Hdeg_left_eq_bot (Hdeg_eq_bot_of_CohGE hB hlt) (Hdeg_eq_bot_of_CohGE hC (by omega))

/-- **Left bound (stronger hypothesis form):** `B.CohGE N` and `C.CohGE (N + 1)` imply
`A.CohGE N`. -/
theorem CohGE_left_of_succ {A B C : GComplex k} (E : ShortExact A B C) {N : ℤ}
    (hB : B.CohGE N) (hC : C.CohGE (N + 1)) : A.CohGE N :=
  E.CohGE_left hB (CohGE_mono hC (by omega))

/-- **Right bound in a short exact sequence:** in `0 → A → B → C → 0`, if `B.CohGE N` and
`A.CohGE (N + 1)`, then `C.CohGE N`. -/
theorem CohGE_right {A B C : GComplex k} (E : ShortExact A B C) {N : ℤ}
    (hB : B.CohGE N) (hA : A.CohGE (N + 1)) : C.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun h q hlt =>
    E.Hdeg_right_eq_bot (Hdeg_eq_bot_of_CohGE hB hlt) (Hdeg_eq_bot_of_CohGE hA (by omega))

/-- Extension closure for `CohHLE`: in `0 → A → B → C → 0`, `A.CohHLE M` and `C.CohHLE M` imply
`B.CohHLE M`. -/
theorem CohHLE_middle {A B C : GComplex k} (E : ShortExact A B C) {M : ℤ}
    (hA : A.CohHLE M) (hC : C.CohHLE M) : B.CohHLE M :=
  fun h q hh => E.Hdeg_middle_eq_bot (hA h q hh) (hC h q hh)

/-- Left homological upper bound in a short exact sequence. -/
theorem CohHLE_left {A B C : GComplex k} (E : ShortExact A B C) {M : ℤ}
    (hB : B.CohHLE M) (hC : C.CohHLE (M - 1)) : A.CohHLE M :=
  fun h q hh => E.Hdeg_left_eq_bot (hB h q hh) (hC (h - 1) q (by omega))

/-- Right homological upper bound in a short exact sequence. -/
theorem CohHLE_right {A B C : GComplex k} (E : ShortExact A B C) {M : ℤ}
    (hB : B.CohHLE M) (hA : A.CohHLE (M + 1)) : C.CohHLE M :=
  fun h q hh => E.Hdeg_right_eq_bot (hB h q hh) (hA (h + 1) q (by omega))

end ShortExact

/-! ### Section 7: Exhaustive covers, directed subcomplexes, and ascending filtrations -/

/-- If every homogeneous cohomology class of `C` is in the image of `(incl i).mapH` for some
stage `i`, then bidegree vanishing on all stages `F i` implies bidegree vanishing on `C`. -/
theorem Hdeg_eq_bot_of_exhaustive_mapH {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) {h q : ℤ}
    (hexh : ∀ ξ ∈ C.Hdeg h q, ∃ i, ∃ η ∈ (F i).Hdeg h q, (incl i).mapH η = ξ)
    (hF : ∀ i, (F i).Hdeg h q = ⊥) : C.Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨i, η, hη, rfl⟩ := hexh ξ hξ
  rw [hF i, Submodule.mem_bot] at hη
  rw [Submodule.mem_bot, hη, map_zero]

/-- Persistence of `CohGE` along a family of chain maps that exhaustively covers homogeneous
cohomology classes. -/
theorem CohGE_of_exhaustive_mapH {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) {N : ℤ}
    (hexh : ∀ h q : ℤ, ∀ ξ ∈ C.Hdeg h q, ∃ i, ∃ η ∈ (F i).Hdeg h q, (incl i).mapH η = ξ)
    (hF : ∀ i, (F i).CohGE N) : C.CohGE N :=
  CohGE_iff_Hdeg_eq_bot.mpr fun h q hlt =>
    Hdeg_eq_bot_of_exhaustive_mapH incl (hexh h q) fun i => Hdeg_eq_bot_of_CohGE (hF i) hlt

/-- Persistence of `CohHLE` along a family of chain maps that exhaustively covers homogeneous
cohomology classes. -/
theorem CohHLE_of_exhaustive_mapH {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) {M : ℤ}
    (hexh : ∀ h q : ℤ, ∀ ξ ∈ C.Hdeg h q, ∃ i, ∃ η ∈ (F i).Hdeg h q, (incl i).mapH η = ξ)
    (hF : ∀ i, (F i).CohHLE M) : C.CohHLE M :=
  fun h q hh => Hdeg_eq_bot_of_exhaustive_mapH incl (hexh h q) fun i => hF i h q hh

/-- Every exhaustive family of injective chain maps into `C` exhausts homogeneous cohomology
classes of `C`. -/
theorem exhaustive_mapH_of_injective {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) (hinj : ∀ i, Function.Injective (incl i).f)
    (hcov : ∀ x : C.V, ∃ i, ∃ y : (F i).V, (incl i).f y = x)
    (h q : ℤ) (ξ : C.H) (hξ : ξ ∈ C.Hdeg h q) :
    ∃ i, ∃ η ∈ (F i).Hdeg h q, (incl i).mapH η = ξ := by
  obtain ⟨x, hx, hxdeg, rfl⟩ := C.exists_cls_of_mem_Hdeg hξ
  obtain ⟨i, y, hy⟩ := hcov x
  let y' : (F i).V := (F i).proj (h, q) y
  have hy' : (incl i).f y' = x := by
    change (incl i).f ((F i).proj (h, q) y) = x
    rw [(incl i).proj_apply, hy, C.proj_of_mem (h, q) hxdeg]
  have hdy' : (F i).d y' = 0 := hinj i (by rw [(incl i).comm_apply, hy', hx, map_zero])
  refine ⟨i, (F i).cls y' hdy', (F i).cls_mem_Hdeg hdy' ((F i).proj_mem (h, q) y), ?_⟩
  rw [Hom.mapH_cls]
  exact C.cls_congr _ hx hy'

/-- Persistence of `CohGE` along an exhaustive cover of `C` by injective chain maps. -/
theorem CohGE_of_exhaustive_injective {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) (hinj : ∀ i, Function.Injective (incl i).f)
    (hcov : ∀ x : C.V, ∃ i, ∃ y : (F i).V, (incl i).f y = x) {N : ℤ}
    (hF : ∀ i, (F i).CohGE N) : C.CohGE N :=
  CohGE_of_exhaustive_mapH incl (exhaustive_mapH_of_injective incl hinj hcov) hF

/-- Persistence of `CohHLE` along an exhaustive cover of `C` by injective chain maps. -/
theorem CohHLE_of_exhaustive_injective {ι : Type*} {C : GComplex k} {F : ι → GComplex k}
    (incl : ∀ i, Hom (F i) C) (hinj : ∀ i, Function.Injective (incl i).f)
    (hcov : ∀ x : C.V, ∃ i, ∃ y : (F i).V, (incl i).f y = x) {M : ℤ}
    (hF : ∀ i, (F i).CohHLE M) : C.CohHLE M :=
  CohHLE_of_exhaustive_mapH incl (exhaustive_mapH_of_injective incl hinj hcov) hF

/-- A graded subcomplex of a `GComplex k`: a submodule closed under `d`, `sgn`, and all
homogeneous projections `proj p`. -/
structure GradedSubcomplex (C : GComplex k) where
  /-- The underlying `k`-submodule. -/
  carrier : Submodule k C.V
  /-- Closure under the differential. -/
  d_mem : ∀ x ∈ carrier, C.d x ∈ carrier
  /-- Closure under the parity operator. -/
  sgn_mem : ∀ x ∈ carrier, C.sgn x ∈ carrier
  /-- Closure under homogeneous projections. -/
  proj_mem : ∀ p x, x ∈ carrier → C.proj p x ∈ carrier

namespace GradedSubcomplex

/-- View a `GradedSubcomplex C` as a `GComplex k` with the induced bigrading and differential. -/
def toGComplex {C : GComplex k} (S : GradedSubcomplex C) : GComplex k where
  V := S.carrier
  deg h q := (C.deg h q).comap S.carrier.subtype
  d := C.d.restrict S.d_mem
  sgn := C.sgn.restrict S.sgn_mem
  isInternal := by
    refine isInternal_of_proj _ (fun _ : ℤ × ℤ => C.V) id
      (fun p => C.proj p ∘ₗ S.carrier.subtype) ?_ ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨s, hs⟩ := C.exists_sum_proj x.val
      have hx : x = ∑ p ∈ s, (⟨C.proj p x.val, S.proj_mem p x.val x.property⟩ : S.carrier) :=
        Subtype.ext (by simpa only [Submodule.coe_sum] using hs)
      rw [hx]
      refine Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem p ?_
      exact C.proj_mem p x.val
    · intro i p hne x hx
      exact C.proj_of_mem_ne (r := i) (fun h => hne h.symm) hx
    · intro x hx
      exact Subtype.ext (C.eq_zero_of_proj x.val hx)
  d_sq := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    exact C.d_d x.val
  d_deg := fun h q x hx => C.d_deg h q x.val hx
  sgn_deg := fun h q x hx => Subtype.ext (C.sgn_deg h q x.val hx)

/-- The canonical injective chain inclusion of a graded subcomplex into `C`. -/
def incl {C : GComplex k} (S : GradedSubcomplex C) : Hom S.toGComplex C where
  f := S.carrier.subtype
  comm := rfl
  deg_le := fun _ _ _ hx => hx

/-- The inclusion of a graded subcomplex is injective. -/
theorem incl_injective {C : GComplex k} (S : GradedSubcomplex C) :
    Function.Injective S.incl.f := Subtype.val_injective

end GradedSubcomplex

/-- **Directed subcomplex persistence for `CohGE`:** if `S` is a directed family of graded
subcomplexes of `C` with `⨆ i, (S i).carrier = ⊤` and every `(S i).toGComplex` satisfies
`CohGE N`, then `C.CohGE N`. -/
theorem CohGE_of_directed_subcomplexes {ι : Type*} [Nonempty ι] {C : GComplex k}
    (S : ι → GradedSubcomplex C)
    (hdir : Directed (· ≤ ·) fun i => (S i).carrier)
    (htop : ⨆ i, (S i).carrier = ⊤) {N : ℤ}
    (hS : ∀ i, (S i).toGComplex.CohGE N) : C.CohGE N := by
  refine CohGE_of_exhaustive_injective (fun i => (S i).incl) (fun i => (S i).incl_injective)
    (fun x => ?_) hS
  have hx : x ∈ ⨆ i, (S i).carrier := htop.symm ▸ Submodule.mem_top
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed (fun i => (S i).carrier) hdir).mp hx
  exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- **Directed subcomplex persistence for `CohHLE`:** if `S` is a directed family of graded
subcomplexes of `C` with `⨆ i, (S i).carrier = ⊤` and every `(S i).toGComplex` satisfies
`CohHLE M`, then `C.CohHLE M`. -/
theorem CohHLE_of_directed_subcomplexes {ι : Type*} [Nonempty ι] {C : GComplex k}
    (S : ι → GradedSubcomplex C)
    (hdir : Directed (· ≤ ·) fun i => (S i).carrier)
    (htop : ⨆ i, (S i).carrier = ⊤) {M : ℤ}
    (hS : ∀ i, (S i).toGComplex.CohHLE M) : C.CohHLE M := by
  refine CohHLE_of_exhaustive_injective (fun i => (S i).incl) (fun i => (S i).incl_injective)
    (fun x => ?_) hS
  have hx : x ∈ ⨆ i, (S i).carrier := htop.symm ▸ Submodule.mem_top
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed (fun i => (S i).carrier) hdir).mp hx
  exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- **Ascending filtration persistence for `CohGE`:** given an `ℕ`-indexed sequence of complexes
`F n` with transition maps `step n : Hom (F n) (F (n + 1))` and cohomologically exhaustive maps
`incl n : Hom (F n) C`, if `(F 0).CohGE N` and every transition cone `(cone (step n)).CohGE N`,
then `C.CohGE N`. -/
theorem CohGE_of_ascending_filtration {C : GComplex k} {F : ℕ → GComplex k}
    (step : ∀ n, Hom (F n) (F (n + 1))) (incl : ∀ n, Hom (F n) C) {N : ℤ}
    (hexh : ∀ h q : ℤ, ∀ ξ ∈ C.Hdeg h q, ∃ n, ∃ η ∈ (F n).Hdeg h q, (incl n).mapH η = ξ)
    (h0 : (F 0).CohGE N) (hstep : ∀ n, (cone (step n)).CohGE N) : C.CohGE N := by
  refine CohGE_of_exhaustive_mapH incl hexh fun n => ?_
  induction n with
  | zero => exact h0
  | succ n ih => exact CohGE_target_of_cone (step n) ih (hstep n)

/-- **Ascending filtration persistence for `CohHLE`:** if `(F 0).CohHLE M` and every transition
cone satisfies `(cone (step n)).CohHLE M`, then `C.CohHLE M`. -/
theorem CohHLE_of_ascending_filtration {C : GComplex k} {F : ℕ → GComplex k}
    (step : ∀ n, Hom (F n) (F (n + 1))) (incl : ∀ n, Hom (F n) C) {M : ℤ}
    (hexh : ∀ h q : ℤ, ∀ ξ ∈ C.Hdeg h q, ∃ n, ∃ η ∈ (F n).Hdeg h q, (incl n).mapH η = ξ)
    (h0 : (F 0).CohHLE M) (hstep : ∀ n, (cone (step n)).CohHLE M) : C.CohHLE M := by
  refine CohHLE_of_exhaustive_mapH incl hexh fun n => ?_
  induction n with
  | zero => exact h0
  | succ n ih => exact CohHLE_target_of_cone (step n) ih (hstep n)

end ExoticS4.GComplex.RayReduction
