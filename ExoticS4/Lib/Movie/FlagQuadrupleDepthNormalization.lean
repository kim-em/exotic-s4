module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleDepth
public import ExoticS4.Lib.Movie.FlagQuadrupleGraphDeformation

/-!
# Flattening the actual MM10 depth germs

F lines 596–601. Evaluate the graph chart on the original quadruple, including
its fourth ambient coordinate. The embedded family has distinct central depths,
so a single increasing change of depth works for all four graph germs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch

open Filter Set Function ExceptionalQuadruple.Depth
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}

/-- The depth graph is read from the true lifted graph patch. -/
def depths (P : QuadrupleGraphPatch A q c) (z : ℝ × FlagSourcePlane) (i : Fin 4) : ℝ :=
  (P.graph z i).2

theorem smooth_depths (P : QuadrupleGraphPatch A q c) : ContDiff ℝ ∞ P.depths :=
  contDiff_pi.mpr fun i => (((contDiff_apply ℝ _ i).comp P.smooth).snd)

theorem depths_zero (P : QuadrupleGraphPatch A q c) (i : Fin 4) :
    P.depths 0 i = (A.embed q.val.1 (q.val.2 i)).2 := by
  have he := P.lifts.self_of_nhds i
  simp only [add_zero, P.source_center] at he
  simpa only [depths, sourceLift, OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),
    unpackBraid, braidCenter] using (congrArg Prod.snd he).symm

theorem injective_depths (P : QuadrupleGraphPatch A q c) : Injective (P.depths 0) := by
  intro i j hij
  rw [P.depths_zero, P.depths_zero] at hij
  exact q.property.1 ((A.embedding _).injective (Prod.ext (q.property.2 i j) hij))

/-- A common compactly supported ambient depth change preserving the two
graph normal coordinates near the actual sheets. Because it fixes all
projected coordinates, it also keeps every projected crossing and event. -/
theorem exists_depth_flattening (P : QuadrupleGraphPatch A q c)
    {U : Set (ℝ × FlagSourcePlane)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    Nonempty (Flattening P.depths U) := exists_flattening _ P.smooth_depths P.injective_depths hU h0

/-- Include the independent lateral coordinate in the support. The compact
base and depth footprints now bound the support in the full parameterized
ambient space; all four projected coordinates are fixed by the diffeomorphism. -/
theorem exists_ambient_depth_flattening (P : QuadrupleGraphPatch A q c)
    {U : Set ((ℝ × FlagSourcePlane) × ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    Nonempty (Flattening (fun z : (ℝ × FlagSourcePlane) × ℝ => P.depths z.1) U) :=
  exists_flattening _ (P.smooth_depths.comp contDiff_fst) P.injective_depths hU h0

/-- F lines 596–601. The physical quadruple supplies both its own depth
levels and the common four-sheet normalization in the given neighborhood. -/
theorem exists_physical_depth_normalization [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (h : FlagGeneric A) (q : A.multiple 4) (hs : q.val.1 ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i, q.val.2 i ∈ A.core) {U : Set ((ℝ × FlagSourcePlane) × ℝ)}
    (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ (c : ℝ) (P : QuadrupleGraphPatch A q c),
      Nonempty (Flattening (fun z : (ℝ × FlagSourcePlane) × ℝ => P.depths z.1) U) := by
  obtain ⟨c, ⟨P⟩⟩ := exists_patch h q hs hq
  exact ⟨c, P, P.exists_ambient_depth_flattening hU h0⟩

end ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch
