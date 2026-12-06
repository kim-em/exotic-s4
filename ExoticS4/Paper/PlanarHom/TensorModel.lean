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
* **the Alexander-Whitney map** (`aw`, `aw_quasiIso`, `aw_unsorted`, `aw_indep`): the
  target is the tensor product of the supplied marked annular track cuts. A quasi-isomorphism
  `aw` from the full track subcomplex induces the sorted-word map on its combined-degree-zero
  diagonal. The vertex circle and endpoint action split of lines 4117–4119 is needed to
  construct this comparison.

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

/-- The ordered tensor product of the marked annular track cuts (X, lines 4124–4126).
The comparison for the empty family is with the scalar complex. -/
def trackTensor (k : Type) [Field k] (tracks : List (GComplex k)) : GComplex k :=
  tracks.foldr GComplex.tensor (GComplex.unit k)

/-- **The cut complex with its tensor structure over the tracks** (paper X, lines 4115-4127).
See the module docstring.  To be constructed by the gl₂ foundation together with
`CutComplexModel`. -/
structure CutComplexTensorModel (k : Type) [Field k] {E : Type} [Fintype E] [DecidableEq E]
    (S : Spine E) (C A : GComplex k) (tracks : List (GComplex k))
    extends CutComplexModel k S C A where
  /-- Labels of the feet on each edge, one label per track. -/
  τ : ∀ e, Fin (S.k e) → ℕ
  nonInterleaving : ∀ e, NonInterleaving (τ e)
  /-- The labels are the tracks. -/
  respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ
  /-- The signs of the internal faces. -/
  crossSign : S.Word → E → ℕ → kˣ
  /-- Coefficients on the basis words having a product of two flips in different tracks. -/
  cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k)
  cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
    cross (C.d (zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z
  /-- The lift of track-respecting words to the actual track subcomplex. -/
  trackZero : (S.Word →₀ k) →ₗ[k] A.V
  incl_trackZero : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
    incl.f (trackZero z) = zero z
  /-- The Alexander–Whitney comparison on the full track subcomplex. -/
  aw : GComplex.Hom A (trackTensor k tracks)
  aw_quasiIso : aw.QuasiIso
  /-- The comparison kills unsorted track words. -/
  aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ →
    aw.f (trackZero (Finsupp.single w 1)) = 0
  /-- The sorted words are linearly independent in the target. -/
  aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) →
    aw.f (trackZero c) = 0 → c = 0
  /-- The Brundan–Stroppel bound for the tensor product of the annular complexes. -/
  bs : (trackTensor k tracks).BrundanStroppelBound

namespace CutComplexTensorModel

variable {k : Type} [Field k] {E : Type} [Fintype E] [DecidableEq E] {S : Spine E}
  {C A : GComplex k} {tracks : List (GComplex k)} (M : CutComplexTensorModel k S C A tracks)

omit [Fintype E] [DecidableEq E] in
theorem map_eq_sum {W : Type*} [AddCommGroup W] [Module k W] (f : (S.Word →₀ k) →ₗ[k] W)
    (z : S.Word →₀ k) : f z = ∑ w ∈ z.support, z w • f (Finsupp.single w 1) := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Restriction of the full comparison to track words (X, lines 4119–4127). -/
noncomputable def awWords : (S.Word →₀ k) →ₗ[k] (trackTensor k tracks).V :=
  M.aw.f ∘ₗ M.trackZero

private theorem awWords_deg (w : S.Word) (hw : w.Preserves M.τ) :
    M.awWords (Finsupp.single w 1) ∈ (trackTensor k tracks).deg (-w.len) w.len := by
  have hincl := M.incl_trackZero (Finsupp.single w 1) (by simpa using hw)
  apply M.aw.deg_le _ _
  apply M.incl_deg
  rw [hincl]
  exact M.zero_deg w

private theorem d_awWords_eq_zero (z : S.Word →₀ k)
    (hz : ∀ w ∈ z.support, w.Preserves M.τ) (hd : C.d (M.zero z) = 0) :
    (trackTensor k tracks).d (M.awWords z) = 0 := by
  have hA : A.d (M.trackZero z) = 0 := by
    apply M.incl_injective
    rw [← LinearMap.comp_apply, M.incl.comm, LinearMap.comp_apply, M.incl_trackZero z hz,
      hd, map_zero]
  rw [awWords, LinearMap.comp_apply, ← LinearMap.comp_apply, ← M.aw.comm,
    LinearMap.comp_apply, hA, map_zero]

/-- A cocycle of combined degree zero is supported on track-respecting words. -/
theorem preserves_of_cocycle (z : S.Word →₀ k) (hd : C.d (M.zero z) = 0) :
    ∀ w ∈ z.support, w.Preserves M.τ := by
  intro w hw
  refine (M.respects_iff w).1 (Spine.respects_of_endBoundary (fun w P => (M.sign w P : k))
    (fun w P => (M.sign w P).isUnit) z (fun F _ => ?_) w hw)
  rw [← M.face_d, hd, map_zero]
  rfl

/-- **A cocycle of the cut complex of combined degree zero has bar length zero**
(paper X, line 4130: "At weight zero only length zero contributes"). -/
theorem bar_length_of_cocycle (z : S.Word →₀ k) (hd : C.d (M.zero z) = 0) :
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
  have hproj : M.awWords c = (trackTensor k tracks).proj (-w₀.len, w₀.len) (M.awWords z) := by
    rw [map_eq_sum M.awWords c, map_eq_sum M.awWords z, map_sum, hc, Finsupp.support_filter,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_smul]
    split_ifs with hp
    · rw [Finsupp.filter_apply_pos (fun w => w.Sorted M.τ ∧ w.len = w₀.len) z hp,
        (trackTensor k tracks).proj_of_mem (-w₀.len, w₀.len) (by rw [← hp.2]; exact M.awWords_deg w (hpres w hw))]
    · by_cases hs : w.Sorted M.τ
      · have hne : ((-w.len, w.len) : ℤ × ℤ) ≠ (-w₀.len, w₀.len) := fun h =>
          hp ⟨hs, congrArg Prod.snd h⟩
        rw [(trackTensor k tracks).proj_of_mem_ne (r := (-w.len, w.len)) hne (M.awWords_deg w (hpres w hw)), smul_zero]
      · rw [show M.awWords (Finsupp.single w 1) = 0 from M.aw_unsorted w (hpres w hw) hs,
          map_zero, smul_zero]
  have hzero : M.awWords c = 0 := by
    refine M.bs (-w₀.len) w₀.len (by omega) (by omega) _ ?_ ?_
    · rw [hproj]; exact (trackTensor k tracks).proj_mem (-w₀.len, w₀.len) _
    · rw [hproj, (trackTensor k tracks).d_proj_shift, M.d_awWords_eq_zero z hpres hd, map_zero]
  have hc0 := M.aw_indep c (fun w hw => by
    rw [hc, Finsupp.support_filter, Finset.mem_filter] at hw
    exact ⟨hw.2.1, hpres w hw.1⟩) hzero
  have : c w₀ = z w₀ :=
    Finsupp.filter_apply_pos (fun w => w.Sorted M.τ ∧ w.len = w₀.len) z ⟨hs₀, rfl⟩
  rw [hc0, Finsupp.zero_apply] at this
  exact (Finsupp.mem_support_iff.1 hw₀) this.symm

include M in
/-- **The cut complex of the surface satisfies the Brundan-Stroppel bound**: on `δ = 0` its
cocycles lie in bidegree `(0, 0)`.  Hence the Hom between planar generators on a surface is
concentrated at `q = 0` on `δ = 0` (Proposition 7.2(1)). -/
theorem brundanStroppelBound : C.BrundanStroppelBound := by
  intro h q hq hh x hx hd
  obtain ⟨z, rfl⟩ := M.deg_zero h q hq x hx
  have hlen := M.bar_length_of_cocycle z hd
  have h00 : M.zero z ∈ C.deg 0 0 := by
    rw [map_eq_sum M.toCutComplexModel.zero z]
    refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ ?_
    have := M.zero_deg w
    rwa [(Spine.Word.len_eq_zero_iff w).2 (hlen w hw), neg_zero] at this
  have hne : ((0, 0) : ℤ × ℤ) ≠ (h, q) := fun e => by
    have := congrArg Prod.fst e
    simp only at this
    omega
  rw [← C.proj_of_mem (h, q) hx, C.proj_of_mem_ne (r := (0, 0)) hne h00]

end CutComplexTensorModel

end ExoticS4.PlanarHom
