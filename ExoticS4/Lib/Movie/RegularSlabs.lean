/-
Regular slab flows retaining the actual paths (F l.587-598, 698-713).
-/
module

public import TauCeti.Geometry.Manifold.Morse.Deformation.Band
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Regular slabs

A regular slab is a *whole compact height band* on a boundaryless continued
sheet. Compactness of an arbitrary portion of that sheet is not enough. These
data keep the smooth unit-speed flow, so later movie readers can use its actual
paths instead of choosing unrelated endpoint identifications.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] {f : M → ℝ} {a b : ℝ}

/-- F l.587-598: an actual smooth descending flow across a saturated regular
band. The stored path is part of the data, not just its endpoint equivalence. -/
structure RegularSlabFlow (I : ModelWithCorners ℝ E H) (f : M → ℝ) (a b : ℝ) where
  /-- The actual descending motion of the continued sheet. -/
  flow : Flow ℝ M
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => flow p.1 p.2)
  antitone : ∀ x, Antitone (fun t => f (flow t x))
  strict : ∀ x t, a ≤ f x → f x ≤ b → 0 < t → f (flow t x) < f x
  unitSpeed : ∀ x t, 0 ≤ t → a ≤ f x - t → f x ≤ b → f (flow t x) = f x - t

/-- F l.587-598: the compact saturated band, not an arbitrary compact portion,
constructs the flow used by regular movie strips. -/
theorem nonempty_regularSlabFlow (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s) :
    Nonempty (RegularSlabFlow I f a b) := by
  obtain ⟨φ, hφ, ha, hs, hu⟩ := exists_flow_apply_eq_sub hf hc (fun x hxa hxb =>
    mvfderiv_eq_zero_iff.not.mp (isRegularPoint_iff_mvfderiv_ne_zero.mp
      ((hr (f x) ⟨hxa, hxb⟩).isRegularPoint rfl)))
  exact ⟨⟨φ, hφ, ha, hs, hu⟩⟩

namespace RegularSlabFlow

variable (D : RegularSlabFlow I f a b)

/-- The actual smooth time map of the stored slab flow. -/
def timeMap (r : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  ⟨(D.flow.toHomeomorph r).toEquiv,
    D.smooth.comp (contMDiff_const.prodMk contMDiff_id),
    D.smooth.comp (contMDiff_const.prodMk contMDiff_id)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The time-map formula is retained exactly. -/
@[simp] theorem timeMap_apply (r : ℝ) (x : M) : D.timeMap r x = D.flow r x := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Ascending from the lower boundary follows the stored flow backwards. -/
theorem height_ascending (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    {x : M} (hx : f x = a) {s : ℝ} (hs : s ∈ Icc a b) :
    f (D.flow (a - s) x) = s := by
  simpa only [neg_sub, add_sub_cancel] using
    D.flow.apply_neg_eq_add_of_apply_eq_sub hf.continuous
      (fun x => (D.antitone x).antitoneOn _) D.unitSpeed
      (fun x t hxa ht => (D.strict x t hxa.ge (hxa.trans_le hab) ht).trans_eq hxa)
      hx (sub_nonneg.mpr hs.1) (by linarith [hs.2])

/-- F l.587-598: the entire closed band is the product of its lower level and
its height interval, using the same stored flow as the level paths. -/
def bandProduct (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b) :
    f ⁻¹' Icc a b ≃ₜ (f ⁻¹' {a}) × Icc a b :=
  D.flow.bandHomeomorph hf.continuous (fun x => (D.antitone x).antitoneOn _)
    D.unitSpeed (fun x t hx ht =>
      (D.strict x t hx.ge (hx.trans_le hab) ht).trans_eq hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- F l.587-598: the product coordinates preserve the actual height. -/
theorem bandProduct_height (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (x : f ⁻¹' Icc a b) : ((D.bandProduct hf hab x).2 : ℝ) = f x :=
  D.flow.coe_bandHomeomorph_apply_snd _ _ _ _ x

/-- F l.587-598: on the open band the stored product coordinates and their
inverse are smooth for the actual regular-level atlas. -/
def interiorProduct (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (ha : IsRegularValue I 𝓘(ℝ) f a) {n : ℕ}
    (hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n) :
    letI := regularLevelChartedSpace (fun _ _ => hf.contMDiffAt.of_le (by simp)) ha hn
    (⟨f ⁻¹' Ioo a b, isOpen_Ioo.preimage hf.continuous⟩ : TopologicalSpace.Opens M)
      ≃ₘ⟮I, 𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)⟯
      {x : M // f x = a} × (⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
  D.flow.bandInteriorDiffeomorph D.smooth hf (fun x => (D.antitone x).antitoneOn _)
    D.unitSpeed (fun x t hx ht =>
      (D.strict x t hx.ge (hx.trans_le hab) ht).trans_eq hx) hn ha

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (e : C^∞⟮I, M; 𝓘(ℝ, V), V⟯) (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)

/-- F l.587-598: an actual jointly smooth embedded path, moving the lower level
up through the slab. It is defined on the entire continued sheet, so compact
parts can be extended by the boundaryless isotopy-extension theorem. -/
def ascendingIsotopy : SmoothIsotopy e
    (e.comp (D.timeMap (a - b)).toContMDiffMap) where
  toContMDiffMap := ⟨fun p => e (D.flow ((p.1 : ℝ) * (a - b)) p.2),
    e.contMDiff.comp (D.smooth.comp
      (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul contMDiff_const).prodMk
        contMDiff_snd))⟩
  map_zero_left x := by simp
  map_one_left x := by simp [ContMDiffMap.comp_apply]
  isSmoothEmbedding t := isSmoothEmbedding_comp_diffeomorph
    (D.timeMap ((t : ℝ) * (a - b))) he

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [T2Space M] in
include he in
/-- F l.587-598, 698-713: the stored regular-level paths extend to an actual
compactly supported ambient motion, fixing any closed protected set disjoint
from the entire embedded slab. The time change is the one in isotopy extension.
This statement transports levels; it does not assert a simultaneous ambient
straightening of the two-dimensional band. -/
theorem exists_ambientLevelMotion (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hab : a ≤ b)
    (hc : IsCompact (f ⁻¹' Icc a b)) {C : Set V} (hC : IsClosed C)
    (havoid : ∀ x, f x ∈ Icc a b → e x ∉ C) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ x, f x = a → Φ (t, e x) =
        e (D.flow ((unitInterval.smoothTransition t : ℝ) * (a - b)) x)) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) := by
  have hlevel : IsCompact {x | f x = a} := hc.of_isClosed_subset
    (isClosed_eq hf.continuous continuous_const) (fun x hx => ⟨hx.ge, hx.le.trans hab⟩)
  have htrack (t : unitInterval) (x : M) (hx : f x = a) :
      D.ascendingIsotopy e he (t, x) ∉ C := by
    have hs : a + (t : ℝ) * (b - a) ∈ Icc a b :=
      ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
    have hh : f (D.flow ((t : ℝ) * (a - b)) x) = a + (t : ℝ) * (b - a) := by
      simpa only [show a - (a + (t : ℝ) * (b - a)) = (t : ℝ) * (a - b) by ring]
        using D.height_ascending hf hab hx hs
    exact havoid _ (hh.symm ▸ hs)
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    (D.ascendingIsotopy e he).exists_diffeotopy_apply_eq_of_forall_notMem
      (m := ⊤) hlevel hlevel hC htrack (fun _ _ hx hnot => (hnot hx).elim) le_top le_top
  exact ⟨Φ, K, hK, hout, hΦ, hfix⟩

end RegularSlabFlow

end ExoticS4.Movie
