/-
Paper F, proof of Theorem 7.1: a rank bound on the first page of a filtration bounds the rank of
the cohomology of every finite skeleton and of the filtered colimit.
-/
module

public import ExoticS4.Lib.Homological.SkeletalConvergence

/-!
# Ranks of a filtered complex are bounded by its first page (F l.≈4352-4353)

At the end of the dimension estimate in the proof of Theorem 7.1, paper F bounds "the total
rank in the required degrees on the first page of the length filtration" and concludes: "The
same bound holds on every finite skeleton by the cohomology exact sequences, hence on their
filtered colimit" (F l.≈4352-4353).

This file proves the homological algebra of that sentence for an exhaustive increasing
filtration `F : GComplex.Filtration A` (see `ExoticS4.Lib.Homological.Filtration`). The first
page in bidegree `(h, q)` consists of `H^{h,q}(stage 0)` and the cohomologies
`H^{h,q}(cone (F.next i))` of the layers. Ranks are `Module.rank`, so no finite-dimensionality
is assumed.

* `GComplex.rank_Hdeg_le_of_cone`: for a chain map `φ : A → B`, exactness of
  `H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)` at `H^{h,q}(B)` gives
  `rank H^{h,q}(B) ≤ rank H^{h,q}(A) + rank H^{h,q}(cone φ)`.
* `GComplex.Filtration.rank_stage_Hdeg_le`: every finite skeleton is bounded by its part of
  the first page, `rank H^{h,q}(stage n) ≤ rank H^{h,q}(stage 0) +
  ∑_{i < n} rank H^{h,q}(cone (F.next i))`.
* `GComplex.Filtration.rank_Hdeg_le_of_stage`: a finite bound `D` on the ranks of all stages
  bounds the rank of `H^{h,q}(A)`, since the images of the stages exhaust `H^{h,q}(A)`.
* `GComplex.Filtration.rank_Hdeg_le_of_firstPage`: the combination, a finite bound on the
  first page bounds `H^{h,q}(A)`.
* `GComplex.sum_rank_Hdeg_le_of_cone`, `GComplex.Filtration.sum_rank_stage_Hdeg_le`,
  `GComplex.Filtration.sum_rank_Hdeg_le_of_stage`,
  `GComplex.Filtration.sum_rank_Hdeg_le_of_firstPage`: the same bounds for the total rank over
  a finite set of bidegrees, the form used in the paper.

**Scope.** The colimit bounds assume a finite bound `D : ℕ`, which is the case in the paper.
The length filtration of the bar construction and the counting of the first page are not
formalized here.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- **Exactness of `H^{h,q}(A) → H^{h,q}(B) → H^{h,q}(cone φ)` at `H^{h,q}(B)`.** A class of
`H^{h,q}(B)` that dies in `cone φ` is the image of a class of `H^{h,q}(A)`. -/
theorem exists_mem_Hdeg_of_coneIncl_mapH_eq_zero (φ : Hom A B) {h q : ℤ} {η : B.H}
    (hη : η ∈ B.Hdeg h q) (hz : (coneIncl φ).mapH η = 0) :
    ∃ ξ ∈ A.Hdeg h q, φ.mapH ξ = η := by
  obtain ⟨ξ, hξ⟩ := exists_mapH_eq_of_coneIncl φ hz
  refine ⟨A.HProj (h, q) ξ, A.HProj_mem (h, q) ξ, ?_⟩
  rw [φ.mapH_HProj, hξ, B.HProj_of_mem_Hdeg hη]

/-- **The rank of `H^{h,q}(B)` is bounded by those of `H^{h,q}(A)` and `H^{h,q}(cone φ)`**
(F l.≈4352-4353, "by the cohomology exact sequences"). By rank-nullity for
`H^{h,q}(B) → H^{h,q}(cone φ)`, whose kernel is the image of `H^{h,q}(A)` by exactness. -/
theorem rank_Hdeg_le_of_cone (φ : Hom A B) (h q : ℤ) :
    Module.rank k (B.Hdeg h q) ≤
      Module.rank k (A.Hdeg h q) + Module.rank k ((cone φ).Hdeg h q) := by
  set g : B.Hdeg h q →ₗ[k] (cone φ).H := (coneIncl φ).mapH.domRestrict (B.Hdeg h q)
  set f : A.Hdeg h q →ₗ[k] B.Hdeg h q :=
    φ.mapH.restrict fun _ hξ => φ.mapH_mem_Hdeg hξ
  have hker : LinearMap.ker g ≤ LinearMap.range f := by
    rintro ⟨η, hη⟩ hz
    obtain ⟨ξ, hξ, he⟩ := exists_mem_Hdeg_of_coneIncl_mapH_eq_zero φ hη hz
    exact ⟨⟨ξ, hξ⟩, Subtype.ext he⟩
  have hrange : LinearMap.range g ≤ (cone φ).Hdeg h q := by
    rintro _ ⟨⟨η, hη⟩, rfl⟩
    exact (coneIncl φ).mapH_mem_Hdeg hη
  rw [← LinearMap.rank_range_add_rank_ker g, add_comm]
  gcongr
  · exact (Submodule.rank_mono hker).trans (rank_range_le f)
  · exact Submodule.rank_mono hrange

/-- `rank_Hdeg_le_of_cone` summed over a finite set of bidegrees. -/
theorem sum_rank_Hdeg_le_of_cone (φ : Hom A B) (S : Finset (ℤ × ℤ)) :
    ∑ p ∈ S, Module.rank k (B.Hdeg p.1 p.2) ≤
      ∑ p ∈ S, Module.rank k (A.Hdeg p.1 p.2) +
        ∑ p ∈ S, Module.rank k ((cone φ).Hdeg p.1 p.2) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => rank_Hdeg_le_of_cone φ p.1 p.2

namespace Filtration

variable (F : Filtration A)

/-- **Every finite skeleton is bounded by the first page** (F l.≈4352-4353, "the same bound
holds on every finite skeleton by the cohomology exact sequences"): the rank of
`H^{h,q}(stage n)` is at most that of `H^{h,q}(stage 0)` plus those of the layers
`H^{h,q}(cone (F.next i))`, `i < n`. -/
theorem rank_stage_Hdeg_le (h q : ℤ) :
    ∀ n : ℕ, Module.rank k ((F.stage n).Hdeg h q) ≤
      Module.rank k ((F.stage 0).Hdeg h q) +
        ∑ i ∈ Finset.range n, Module.rank k ((cone (F.next i)).Hdeg h q)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (rank_Hdeg_le_of_cone (F.next n) h q).trans (by gcongr; exact rank_stage_Hdeg_le h q n)

/-- `rank_stage_Hdeg_le` summed over a finite set of bidegrees. -/
theorem sum_rank_stage_Hdeg_le (S : Finset (ℤ × ℤ)) (n : ℕ) :
    ∑ p ∈ S, Module.rank k ((F.stage n).Hdeg p.1 p.2) ≤
      ∑ p ∈ S, Module.rank k ((F.stage 0).Hdeg p.1 p.2) +
        ∑ i ∈ Finset.range n, ∑ p ∈ S, Module.rank k ((cone (F.next i)).Hdeg p.1 p.2) := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => F.rank_stage_Hdeg_le p.1 p.2 n

/-- The image of `H^{h,q}(stage n)` in `H(A)`. -/
noncomputable def imageHdeg (n : ℕ) (h q : ℤ) : Submodule k A.H :=
  ((F.stage n).Hdeg h q).map (F.incl n).mapH

/-- The image of a stage lies in `H^{h,q}(A)`. -/
theorem imageHdeg_le_Hdeg (n : ℕ) (h q : ℤ) : F.imageHdeg n h q ≤ A.Hdeg h q := by
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (F.incl n).mapH_mem_Hdeg hξ

/-- The images of the stages increase. -/
theorem imageHdeg_mono (h q : ℤ) : Monotone fun n => F.imageHdeg n h q := by
  intro n n' hle
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rintro _ ⟨ξ, hξ, rfl⟩
  exact ⟨_, F.trans_mem_Hdeg n hξ m, F.incl_mapH_trans n ξ m⟩

/-- **The images of the stages exhaust `H^{h,q}(A)`**: a class of `A` comes from some stage,
and its `(h, q)` component may be taken. -/
theorem exists_mem_imageHdeg {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    ∃ n, ξ ∈ F.imageHdeg n h q := by
  obtain ⟨n, η, rfl⟩ := F.exhaustive ξ
  refine ⟨n, (F.stage n).HProj (h, q) η, (F.stage n).HProj_mem (h, q) η, ?_⟩
  rw [Hom.mapH_HProj, A.HProj_of_mem_Hdeg hξ]

/-- Finitely many classes of `H^{h,q}(A)` come from a common stage. -/
theorem exists_subset_imageHdeg {h q : ℤ} (s : Finset (A.Hdeg h q)) :
    ∃ n, ∀ x ∈ s, (x : A.H) ∈ F.imageHdeg n h q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨n', hn'⟩ := F.exists_mem_imageHdeg x.property
    refine ⟨max n n', fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact F.imageHdeg_mono h q (le_max_right n n') hn'
    · exact F.imageHdeg_mono h q (le_max_left n n') (hn y hy)

/-- **A finite bound on the stages bounds the filtered colimit** (F l.≈4353, "hence on their
filtered colimit"). If `rank H^{h,q}(stage n) ≤ D` for every `n`, then
`rank H^{h,q}(A) ≤ D`: a linearly independent finite family of `H^{h,q}(A)` lies in the
image of a single stage, whose rank is at most `D`. -/
theorem rank_Hdeg_le_of_stage {h q : ℤ} {D : ℕ}
    (hD : ∀ n, Module.rank k ((F.stage n).Hdeg h q) ≤ D) :
    Module.rank k (A.Hdeg h q) ≤ D := by
  refine rank_le fun s hs => ?_
  obtain ⟨n, hn⟩ := F.exists_subset_imageHdeg s
  have hv : LinearIndependent k fun i : s => (i : A.Hdeg h q) := hs
  let w : s → F.imageHdeg n h q := fun i => ⟨((i : A.Hdeg h q) : A.H), hn i i.property⟩
  have hw : LinearIndependent k w :=
    LinearIndependent.of_comp (F.imageHdeg n h q).subtype
      (hv.map' (A.Hdeg h q).subtype (Submodule.ker_subtype _))
  have h1 := hw.cardinal_le_rank
  rw [Cardinal.mk_coe_finset] at h1
  exact_mod_cast (h1.trans (rank_map_le _ _)).trans (hD n)

/-- **A finite bound on the first page bounds the cohomology of the filtered complex**
(F l.≈4352-4353): if `rank H^{h,q}(stage 0) + ∑_{i < n} rank H^{h,q}(cone (F.next i)) ≤ D` for
every `n`, then `rank H^{h,q}(A) ≤ D`. -/
theorem rank_Hdeg_le_of_firstPage {h q : ℤ} {D : ℕ}
    (hD : ∀ n, Module.rank k ((F.stage 0).Hdeg h q) +
      ∑ i ∈ Finset.range n, Module.rank k ((cone (F.next i)).Hdeg h q) ≤ D) :
    Module.rank k (A.Hdeg h q) ≤ D :=
  F.rank_Hdeg_le_of_stage fun n => (F.rank_stage_Hdeg_le h q n).trans (hD n)

/-- A finite-dimensional `H^{h,q}(A)` is the image of a single stage. -/
theorem exists_Hdeg_le_imageHdeg {h q : ℤ} [FiniteDimensional k (A.Hdeg h q)] :
    ∃ n, A.Hdeg h q ≤ F.imageHdeg n h q := by
  classical
  let b := Module.finBasis k (A.Hdeg h q)
  obtain ⟨n, hn⟩ := F.exists_subset_imageHdeg (Finset.univ.image b)
  have hle : (⊤ : Submodule k (A.Hdeg h q)).map (A.Hdeg h q).subtype ≤ F.imageHdeg n h q := by
    rw [← b.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hn (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  exact ⟨n, fun x hx => hle ⟨⟨x, hx⟩, trivial, rfl⟩⟩

/-- **Summed form of `rank_Hdeg_le_of_stage`** (F l.≈4353): a finite bound `D` on the total
rank of the stages over a finite set `S` of bidegrees bounds the total rank of `A` over `S`.
Each `H^{p}(A)`, `p ∈ S`, has rank at most `D`, hence is the image of a single stage; a common
stage serves for all of `S`. -/
theorem sum_rank_Hdeg_le_of_stage (S : Finset (ℤ × ℤ)) {D : ℕ}
    (hD : ∀ n, ∑ p ∈ S, Module.rank k ((F.stage n).Hdeg p.1 p.2) ≤ D) :
    ∑ p ∈ S, Module.rank k (A.Hdeg p.1 p.2) ≤ D := by
  have hfin : ∀ p ∈ S, ∃ n, A.Hdeg p.1 p.2 ≤ F.imageHdeg n p.1 p.2 := by
    intro p hp
    have hr : Module.rank k (A.Hdeg p.1 p.2) ≤ D := F.rank_Hdeg_le_of_stage fun n =>
      (Finset.single_le_sum (f := fun p : ℤ × ℤ => Module.rank k ((F.stage n).Hdeg p.1 p.2))
        (fun _ _ => zero_le) hp).trans (hD n)
    have : FiniteDimensional k (A.Hdeg p.1 p.2) :=
      Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
    exact F.exists_Hdeg_le_imageHdeg
  choose! N hN using hfin
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) (hD (S.sup N))
  refine (Submodule.rank_mono ((hN p hp).trans
    (F.imageHdeg_mono p.1 p.2 (Finset.le_sup hp)))).trans ?_
  exact rank_map_le _ _

/-- **Summed form of `rank_Hdeg_le_of_firstPage`** (F l.≈4352-4353): a finite bound on the
total rank of the first page over a finite set `S` of bidegrees bounds the total rank of the
cohomology of `A` over `S`. -/
theorem sum_rank_Hdeg_le_of_firstPage (S : Finset (ℤ × ℤ)) {D : ℕ}
    (hD : ∀ n, ∑ p ∈ S, Module.rank k ((F.stage 0).Hdeg p.1 p.2) +
      ∑ i ∈ Finset.range n, ∑ p ∈ S, Module.rank k ((cone (F.next i)).Hdeg p.1 p.2) ≤ D) :
    ∑ p ∈ S, Module.rank k (A.Hdeg p.1 p.2) ≤ D :=
  F.sum_rank_Hdeg_le_of_stage S fun n => (F.sum_rank_stage_Hdeg_le S n).trans (hD n)

end Filtration

end GComplex

end ExoticS4
