import ExoticS4.Paper.PlanarHom.Cycle
import ExoticS4.Lib.Homological.GComplex

/-!
# The cut complex interface and the placement cofiber bound (paper X, lines 4035-4136)

This file states, as the structure `CutComplexModel`, exactly which facts about the cut complex
`C` of a planar surface and its track-respecting subcomplex `A` are used by the propagation
argument (`Propagation.lean`, `Cycle.lean`), and derives from them the homological conclusion
that the proof of Proposition 7.2 of "Exotic four-spheres detected by Khovanov homology" draws
in the paragraph "Recovery of the annular Homs" (text lines 4115-4136):

* `CutComplexModel.mem_range_of_d_mem_range`: a chain of combined degree zero whose differential
  lies in `A` lies in `A` ("the required vanishing of cycles" in `C/A`, line 4114);
* `CutComplexModel.cocycle_mem_range`: every cocycle of `C` of combined degree zero lies in `A`;
* `CutComplexModel.cone_cohGE`: the cofiber of `A → C` has cohomology in `δ ≥ 1`.  With the
  identification of `A` with the tensor product of the annular Hom complexes (lines 4116-4127,
  not formalized here) this is the placement cofiber bound of Proposition 7.2(3) on powers
  (line 4130).

## What the interface assumes (model faithfulness, lines 4035-4057)

`CutComplexModel k S` is to be constructed by the gl₂ foundation (`Lib/Gl2`, with the cut formula
of Theorem F:1.1) for the spine data `S` of two multicurves in normal form.  Its fields say:

1. `C` and `A` are fixed inputs, the marked cut and its track-respecting subcomplex.
   `A → C` is the inclusion of a bigraded subcomplex
   (`incl_injective`, `incl_deg`).
2. `C` has no chains of positive homological degree or of combined degree
   `δ = h + q < 0` (`deg_h`, `deg_neg`).  This is the support bound
   of lines 4052-4055, whose arithmetic is `twiceDelta_nonneg`.
3. The chains of combined degree zero are spanned by the basis words `Spine.Word`: bars of
   crossingless matchings related by flips, with all vertex circles undotted digons
   (`zero`, `deg_zero`).  This is lines 4055-4057, with arithmetic `twiceDelta_eq_zero_iff`.
   The realization is injective and respects the bidegree of each word.
4. There is a coefficient functional `face` on `C`, reading off the coefficients of the basis
   words whose letters are undotted degree-one flips and whose vertex circles are all undotted;
   such a basis word is determined by its bars.  On the differential of a degree-zero word it
   gives the signed sum of the end faces, each with a unit coefficient (`face_d`).  This
   encodes: an end face applies the outermost flip at the vertex and merges two undotted digons
   with coefficient `1 · 1 = 1` up to the bar sign (lines 4075-4078); internal bar faces contain
   a letter of quantum degree two, so are different basis words; a bar of length zero has no
   end face at its ports.
5. `A` is spanned by basis words all of whose matchings respect tracks: it contains the
   degree-zero words that do (`word_mem`), and `face` vanishes on it at bars that do not
   (`face_incl`).  This is the definition at lines 4060-4062.

Nothing is assumed about the signs beyond being units, about planarity of the vertex unlinks, or
about the multiplication of the arc algebra beyond item 4.
-/

namespace ExoticS4.PlanarHom

open ExoticS4

/-- The total bar length of a degree-zero word. -/
def Spine.Word.len {E : Type*} [Fintype E] {S : Spine E} (w : S.Word) : ℤ :=
  ∑ e, (((w.bar e).length : ℤ) - 1)

theorem Spine.Word.len_eq_zero_iff {E : Type*} [Fintype E] {S : Spine E} (w : S.Word) :
    w.len = 0 ↔ ∀ e, (w.bar e).length = 1 := by
  have hpos : ∀ e, 1 ≤ (w.bar e).length := fun e =>
    List.length_pos_iff.2 (w.ne_nil e)
  rw [Spine.Word.len, Finset.sum_eq_zero_iff_of_nonneg fun e _ => by have := hpos e; omega]
  constructor
  · intro h e
    have := h e (Finset.mem_univ e)
    omega
  · intro h e _
    rw [h e]; rfl

/-- **The cut complex of a planar surface and its track-respecting subcomplex**, as used in the
proof of Proposition 7.2 (paper X, lines 4035-4062).  See the module docstring for the meaning
of the fields.  Constructing an instance (together with a quasi-isomorphism from the Hom complex
of the two planar generators to `C`, which is the cut formula of Theorem F:1.1) is the task of
the gl₂ foundation. -/
structure CutComplexModel (k : Type) [Field k] {E : Type} [Fintype E] [DecidableEq E]
    (S : Spine E) (C A : GComplex k) where
  /-- The inclusion `A → C`. -/
  incl : GComplex.Hom A C
  incl_injective : Function.Injective incl.f
  incl_deg : ∀ h q a, incl.f a ∈ C.deg h q → a ∈ A.deg h q
  /-- The homological degree is minus the total bar length (X, lines 4039–4045). -/
  deg_h : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥
  /-- No chains in negative combined degree. -/
  deg_neg : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥
  /-- The chain of a formal combination of degree-zero basis words. -/
  zero : (S.Word →₀ k) →ₗ[k] C.V
  /-- Distinct formal words remain independent in the marked complex. -/
  zero_injective : Function.Injective zero
  /-- A basis word of total bar length `r` has bidegree `(-r, r)`. -/
  zero_deg : ∀ w : S.Word, zero (Finsupp.single w 1) ∈ C.deg (-w.len) w.len
  /-- Chains of combined degree zero are combinations of degree-zero basis words. -/
  deg_zero : ∀ h q : ℤ, h + q = 0 → ∀ x ∈ C.deg h q, ∃ z, zero z = x
  /-- The signs of the end faces. -/
  sign : S.Word → E × Bool → kˣ
  /-- Coefficients on the basis words with undotted degree-one letters and undotted circles. -/
  face : C.V →ₗ[k] (S.Bars →₀ k)
  face_d : ∀ z, face (C.d (zero z)) = Spine.endBoundary (fun w P => (sign w P : k)) z
  face_incl : ∀ a F, ¬ S.Respects F → face (incl.f a) F = 0
  word_mem : ∀ w : S.Word, S.Respects w.bar → zero (Finsupp.single w 1) ∈ LinearMap.range incl.f

namespace CutComplexModel

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  {C A : GComplex k} (M : CutComplexModel k S C A)

/-- **No cycles of combined degree zero in `C/A`** (paper X, line 4114): a chain of combined
degree zero whose differential lies in `A` lies in `A`. -/
theorem mem_range_of_d_mem_range {h q : ℤ} (hq : h + q = 0) {x : C.V} (hx : x ∈ C.deg h q)
    (hd : C.d x ∈ LinearMap.range M.incl.f) : x ∈ LinearMap.range M.incl.f := by
  obtain ⟨z, rfl⟩ := M.deg_zero h q hq x hx
  obtain ⟨a, ha⟩ := hd
  have hsupp := Spine.respects_of_endBoundary (fun w P => (M.sign w P : k))
    (fun w P => (M.sign w P).isUnit) z (fun F hF => by
      rw [← M.face_d, ← ha]
      exact M.face_incl a F hF)
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w hw => ?_
  have : Finsupp.single w (z w) = z w • Finsupp.single w (1 : k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul]
  exact Submodule.smul_mem _ _ (M.word_mem w (hsupp w hw))

/-- Every cocycle of the cut complex of combined degree zero lies in the track-respecting
subcomplex: `H⁰_δ(A) → H⁰_δ(C)` is surjective on cocycles (and injective since `C/A` has no
chains of negative degree). -/
theorem cocycle_mem_range {h q : ℤ} (hq : h + q = 0) {x : C.V} (hx : x ∈ C.deg h q)
    (hd : C.d x = 0) : x ∈ LinearMap.range M.incl.f :=
  M.mem_range_of_d_mem_range hq hx (hd ▸ Submodule.zero_mem _)

omit M in
/-- The differential of the cone, in components. -/
theorem cone_d_apply {A B : GComplex k} (φ : GComplex.Hom A B) (a : A.V) (b : B.V) :
    (GComplex.cone φ).d ((a, b) : A.V × B.V) = ((-A.d a, φ.f a + B.d b) : A.V × B.V) := by
  change (LinearMap.coprod (LinearMap.prod (-A.d) φ.f) (LinearMap.inr k A.V B.V ∘ₗ B.d)) (a, b) = _
  simp

/-- **The cofiber of `A → C` has cohomology in `δ ≥ 1`** (paper X, Proposition 7.2(3) on powers,
lines 4128-4130, once `A` is identified with the tensor product of the annular Hom complexes). -/
theorem cone_cohGE : (GComplex.cone M.incl).CohGE 1 := by
  intro m hm
  rw [GComplex.Hδ, iSup_eq_bot]
  intro h
  rw [GComplex.Hdeg, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
    Submodule.ker_mkQ]
  rintro ⟨⟨a, c⟩, hcyc⟩ hdeg
  have hdeg' : a ∈ A.deg (h + 1) (m - h) ∧ c ∈ C.deg h (m - h) := hdeg
  have hcyc' : -A.d a = 0 ∧ M.incl.f a + C.d c = 0 := by
    have : (GComplex.cone M.incl).d ((a, c) : A.V × C.V) = 0 := LinearMap.mem_ker.1 hcyc
    rw [cone_d_apply] at this
    exact Prod.mk_eq_zero.1 this
  -- `c` lies in `A`
  have hc : c ∈ LinearMap.range M.incl.f := by
    rcases lt_or_eq_of_le (show m ≤ 0 by omega) with hlt | rfl
    · have : c = 0 := by
        have h0 := hdeg'.2
        rw [M.deg_neg h (m - h) (by omega)] at h0
        exact (Submodule.mem_bot k).1 h0
      exact this ▸ Submodule.zero_mem _
    · refine M.mem_range_of_d_mem_range (by omega) hdeg'.2 ?_
      have : C.d c = M.incl.f (-a) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_right hcyc'.2
      exact this ▸ ⟨_, rfl⟩
  obtain ⟨a', rfl⟩ := hc
  -- then `(a, c)` is the coboundary of `(a', 0)`
  have ha : a = -A.d a' := by
    apply M.incl_injective
    have h1 := LinearMap.congr_fun M.incl.comm a'
    simp only [LinearMap.comp_apply] at h1
    rw [map_neg, h1]
    exact eq_neg_of_add_eq_zero_left hcyc'.2
  refine ⟨(a', 0), ?_⟩
  have e := cone_d_apply M.incl a' 0
  rw [map_zero, add_zero, ← ha] at e
  exact e

end CutComplexModel

end ExoticS4.PlanarHom
