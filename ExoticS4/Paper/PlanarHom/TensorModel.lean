import ExoticS4.Paper.PlanarHom.Shuffle
import ExoticS4.Paper.PlanarHom.Recovery
import ExoticS4.Paper.PlanarHom.AnnularBound

/-!
# Recovery of the annular Homs in combined degree zero (paper X, lines 4115-4130)

`CutComplexTensorModel` extends the interface `CutComplexModel` of `Recovery.lean` by the two
further facts about the cut complex that the paragraph "Recovery of the annular Homs" of the proof
of Proposition 7.2 uses, in the form needed in combined degree zero:

* **internal faces between tracks** (`cross`, `cross_d`): at an edge, the arc algebra on
  track-respecting matchings is the tensor product of the arc algebras of the tracks (lines
  4115-4117), so the product of two adjacent flips in different tracks is a basis element, and
  its coefficient in the differential of a degree-zero chain of `A` is the signed sum over the
  words having that internal face;
* **the Alexander-Whitney map** (`aw`, `aw_d`, `aw_unsorted`, `aw_deg`, `aw_indep`): there is a
  complex `P`, the tensor product of the annular cut complexes of the primitive components, and
  a chain map `A → P` which in degree zero is the projection onto the sorted words, these being
  linearly independent in `P`.  (This is the easy half of the Eilenberg-Zilber comparison of
  line 4124; the splitting of vertex circles and endpoint actions, lines 4117-4119, is what
  makes `P` a tensor product.)

Together with the Brundan-Stroppel bound for `P` (which holds for a tensor product of complexes
satisfying it, by the Künneth formula in the lowest degree), we prove:

* `CutComplexTensorModel.bar_length_of_cocycle`: a cocycle of the cut complex of combined
  degree zero is supported on words of bar length zero;
* `CutComplexTensorModel.brundanStroppelBound`: the cut complex of the surface satisfies the
  Brundan-Stroppel bound, so that the Hom between planar generators on `δ = 0` is concentrated
  at `q = 0` (Proposition 7.2(1)), "At weight zero only length zero contributes" (line 4130).

The proof combines the propagation argument (the cocycle lies in `A`), the shuffle lemma
`Spine.bar_length_of_sorted` (it is determined by its values on sorted words), and the bound
on `P` applied to its Alexander-Whitney image.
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

/-- **The cut complex with its tensor structure over the tracks** (paper X, lines 4115-4127).
See the module docstring.  To be constructed by the gl₂ foundation together with
`CutComplexModel`. -/
structure CutComplexTensorModel (k : Type) [Field k] {E : Type} [Fintype E] [DecidableEq E]
    (S : Spine E) extends CutComplexModel k S where
  /-- Labels of the feet on each edge, one label per track. -/
  τ : ∀ e, Fin (S.k e) → ℕ
  nonInterleaving : ∀ e, NonInterleaving (τ e)
  /-- The labels are the tracks. -/
  respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ
  /-- A basis word of combined degree zero has bidegree `(-r, r)`, `r` its bar length. -/
  zero_deg : ∀ w : S.Word, zero (Finsupp.single w 1) ∈ C.deg (-w.len) w.len
  /-- The signs of the internal faces. -/
  crossSign : S.Word → E → ℕ → kˣ
  /-- Coefficients on the basis words having a product of two flips in different tracks. -/
  cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k)
  cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
    cross (C.d (zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z
  /-- The tensor product of the annular cut complexes of the primitive components. -/
  P : GComplex k
  /-- The Alexander-Whitney map on chains of `A` of combined degree zero. -/
  aw : (S.Word →₀ k) →ₗ[k] P.V
  /-- The Alexander-Whitney map is a chain map. -/
  aw_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) → C.d (zero z) = 0 →
    P.d (aw z) = 0
  /-- It kills the words that are not sorted. -/
  aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ → aw (Finsupp.single w 1) = 0
  aw_deg : ∀ w : S.Word, aw (Finsupp.single w 1) ∈ P.deg (-w.len) w.len
  /-- The sorted words are linearly independent in the tensor product. -/
  aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) → aw c = 0 →
    c = 0
  /-- The Brundan-Stroppel bound for the tensor product of the annular complexes. -/
  bs : P.BrundanStroppelBound

namespace CutComplexTensorModel

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  (M : CutComplexTensorModel k S)

omit [Fintype E] [DecidableEq E] in
theorem map_eq_sum {W : Type*} [AddCommGroup W] [Module k W] (f : (S.Word →₀ k) →ₗ[k] W)
    (z : S.Word →₀ k) : f z = ∑ w ∈ z.support, z w • f (Finsupp.single w 1) := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A cocycle of combined degree zero is supported on track-respecting words. -/
theorem preserves_of_cocycle (z : S.Word →₀ k) (hd : M.C.d (M.zero z) = 0) :
    ∀ w ∈ z.support, w.Preserves M.τ := by
  intro w hw
  refine (M.respects_iff w).1 (Spine.respects_of_endBoundary (fun w P => (M.sign w P : k))
    (fun w P => (M.sign w P).isUnit) z (fun F _ => ?_) w hw)
  rw [← M.face_d, hd, map_zero]
  rfl

/-- **A cocycle of the cut complex of combined degree zero has bar length zero**
(paper X, line 4130: "At weight zero only length zero contributes"). -/
theorem bar_length_of_cocycle (z : S.Word →₀ k) (hd : M.C.d (M.zero z) = 0) :
    ∀ w ∈ z.support, ∀ e, (w.bar e).length = 1 := by
  classical
  have hpres := M.preserves_of_cocycle z hd
  have hcross : Spine.crossBoundary M.τ (fun w e i => (M.crossSign w e i : k)) z = 0 := by
    rw [← M.cross_d z hpres, hd, map_zero]
  refine Spine.bar_length_of_sorted M.nonInterleaving _ (fun w e i => (M.crossSign w e i).isUnit)
    z hpres hcross fun w₀ hw₀ hs₀ => ?_
  rw [← Spine.Word.len_eq_zero_iff]
  by_contra hlen
  have hpos : 0 < w₀.len := by
    have : 0 ≤ w₀.len := Finset.sum_nonneg fun e _ => by
      have := List.length_pos_iff.2 (w₀.ne_nil e); omega
    omega
  -- the part of `z` on sorted words of the same bar length
  set c := z.filter fun w => w.Sorted M.τ ∧ w.len = w₀.len with hc
  have hproj : M.aw c = M.P.proj (-w₀.len, w₀.len) (M.aw z) := by
    rw [map_eq_sum M.aw c, map_eq_sum M.aw z, map_sum, hc, Finsupp.support_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_smul]
    split_ifs with hp
    · rw [Finsupp.filter_apply_pos (fun w => w.Sorted M.τ ∧ w.len = w₀.len) z hp,
        M.P.proj_of_mem (-w₀.len, w₀.len) (by rw [← hp.2]; exact M.aw_deg w)]
    · by_cases hs : w.Sorted M.τ
      · have hne : ((-w.len, w.len) : ℤ × ℤ) ≠ (-w₀.len, w₀.len) := fun h =>
          hp ⟨hs, congrArg Prod.snd h⟩
        rw [M.P.proj_of_mem_ne (r := (-w.len, w.len)) hne (M.aw_deg w), smul_zero]
      · rw [M.aw_unsorted w (hpres w hw) hs, map_zero, smul_zero]
  have hzero : M.aw c = 0 := by
    refine M.bs (-w₀.len) w₀.len (by omega) (by omega) _ ?_ ?_
    · rw [hproj]; exact M.P.proj_mem (-w₀.len, w₀.len) _
    · rw [hproj, M.P.d_proj_shift, M.aw_d z hpres hd, map_zero]
  have hc0 := M.aw_indep c (fun w hw => by
    rw [hc, Finsupp.support_filter, Finset.mem_filter] at hw
    exact ⟨hw.2.1, hpres w hw.1⟩) hzero
  have : c w₀ = z w₀ :=
    Finsupp.filter_apply_pos (fun w => w.Sorted M.τ ∧ w.len = w₀.len) z ⟨hs₀, rfl⟩
  rw [hc0, Finsupp.zero_apply] at this
  exact (Finsupp.mem_support_iff.1 hw₀) this.symm

/-- **The cut complex of the surface satisfies the Brundan-Stroppel bound**: on `δ = 0` its
cocycles lie in bidegree `(0, 0)`.  Hence the Hom between planar generators on a surface is
concentrated at `q = 0` on `δ = 0` (Proposition 7.2(1)). -/
theorem brundanStroppelBound : M.C.BrundanStroppelBound := by
  intro h q hq hh x hx hd
  obtain ⟨z, rfl⟩ := M.deg_zero h q hq x hx
  have hlen := M.bar_length_of_cocycle z hd
  have h00 : M.zero z ∈ M.C.deg 0 0 := by
    rw [map_eq_sum M.toCutComplexModel.zero z]
    refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
    have := M.zero_deg w
    rwa [(Spine.Word.len_eq_zero_iff w).2 (hlen w hw), neg_zero] at this
  have hne : ((0, 0) : ℤ × ℤ) ≠ (h, q) := fun e => by
    have := congrArg Prod.fst e
    simp only at this
    omega
  rw [← M.C.proj_of_mem (h, q) hx, M.C.proj_of_mem_ne (r := (0, 0)) hne h00]

end CutComplexTensorModel

end ExoticS4.PlanarHom
