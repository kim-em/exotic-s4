/-
Normal coordinates for framed movie bands (F l.587–598).
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Keeping the original defining map in tubular coordinates

The fibrewise inverse function theorem is assembled along the entire zero section.
It corrects a transverse parametrization using the original defining map, rather
than replacing that map by a linearized framing. The parameter manifold may include
both real height and a level manifold. The resulting domain is open and contains
the whole zero section, so it includes neighbourhoods of the cut heights.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

variable {E H B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- F l.587–598: invert the original normal equation in each transverse fibre,
with jointly smooth inverse on one open neighbourhood of the entire zero section.
The forward map retains the base parameter exactly. No compactness is needed. -/
theorem exists_normalCoordinateInverse {φ : B × F → F} {O : Set (B × F)}
    (hφ : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ φ O)
    (hO : IsOpen O) (hzeroO : ∀ x, (x, (0 : F)) ∈ O)
    (hzero : ∀ x, φ (x, 0) = 0)
    (htrans : ∀ x, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun v => φ (x, v)) 0).IsInvertible) :
    ∃ Φ : PartialDiffeomorph (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F))
        (B × F) (B × F) ∞,
      (∀ x, (x, (0 : F)) ∈ Φ.source) ∧ Φ.source ⊆ O ∧
      (∀ x, (x, (0 : F)) ∈ Φ.target) ∧
      (∀ p, Φ p = (p.1, φ p)) ∧
      (∀ p ∈ Φ.target, (Φ.symm p).1 = p.1 ∧ φ (Φ.symm p) = p.2) ∧
      ∀ x, Φ.symm (x, 0) = (x, 0) := by
  have hlocal (x : B) := isLocalDiffeomorphAt_fst_prodMk hφ hO (hzeroO x)
    BoundarylessManifold.isInteriorPoint (by simp) (htrans x)
  obtain ⟨Φ, hs, hsub, -, -, hΦ⟩ :=
    exists_partialDiffeomorph_near_section_of_isLocalDiffeomorphAt hlocal hO
      (range_subset_iff.mpr hzeroO) isOpen_univ (subset_univ _)
      (continuous_id.prodMk continuous_const) Prod.fst continuous_fst (fun _ => rfl)
      (by simpa only [comp_def, hzero] using (isInducing_prodMkLeft (0 : F)))
  have hcore (x : B) : Φ (x, 0) = (x, 0) := by simp [hΦ, hzero]
  refine ⟨Φ, fun x => hs (mem_range_self x), hsub,
    fun x => hcore x ▸ Φ.map_source (hs (mem_range_self x)),
    congrFun hΦ, ?_, fun x => by
      simpa only [hcore x, PartialDiffeomorph.coe_toPartialEquiv_symm]
        using Φ.left_inv (hs (mem_range_self x))⟩
  intro p hp
  have hright : ((Φ.symm p).1, φ (Φ.symm p)) = p := by
    simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hΦ] using Φ.right_inv hp
  exact Prod.mk.inj hright

section Retraction

variable {V G A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [J.Boundaryless]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold J ∞ A]
  [TopologicalSpace.PseudoMetrizableSpace A]

omit [CompleteSpace E] [I.Boundaryless] [CompleteSpace F] in
/-- The original normal equation together with any smooth retraction gives
framed tubular coordinates. This uses the full equation, with no replacement
of its normal germ (F l.596–598). -/
theorem exists_framedTube_of_retraction {q : B → A} {r : A → B} {N : A → F}
    (hq : Manifold.IsSmoothEmbedding I J ∞ q) (hr : ContMDiff J I ∞ r)
    (hrq : LeftInverse r q) (hN : ContMDiff J 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ x, N (q x) = 0)
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, F) N (q x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    ∃ Φ : PartialDiffeomorph J (I.prod 𝓘(ℝ, F)) A (B × F) ∞,
      (∀ x, q x ∈ Φ.source) ∧
      (∀ x, (x, (0 : F)) ∈ Φ.target) ∧
      (∀ y, Φ y = (r y, N y)) ∧
      (∀ p ∈ Φ.target, N (Φ.symm p) = p.2) ∧
      ∀ x, Φ.symm (x, 0) = q x := by
  have hker (x : B) : (mfderiv I J q x).range = (mfderiv J 𝓘(ℝ, F) N (q x)).ker :=
    IsRegularPoint.range_mfderiv_eq_ker_mfderiv (.of_forall hzero) (hreg x)
      (hq.isImmersion.isDiffImmersionAt (by simp) x).mfderiv_injective hdim
  have hsplit (x : B) : (mfderiv J I r (q x)).comp (mfderiv I J q x) =
      ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp x (hr.mdifferentiable (by simp) _)
      (hq.contMDiff.mdifferentiable (by simp) _), show r ∘ q = id from funext hrq, mfderiv_id]
    rfl
  have hinj (x : B) : Injective ((mfderiv J I r (q x)).prod
      (mfderiv J 𝓘(ℝ, F) N (q x))) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨u, rfl⟩ := (hker x).symm ▸
      (show v ∈ (mfderiv J 𝓘(ℝ, F) N (q x)).ker from congrArg Prod.snd hv)
    exact (congrArg (mfderiv I J q x)
      ((congrArg (fun L => L u) (hsplit x)).symm.trans (congrArg Prod.fst hv))).trans
      (map_zero _)
  have hlocal (x : B) : IsLocalDiffeomorphAt J (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (r y, N y)) (q x) :=
    isLocalDiffeomorphAt_of_injective_mfderiv (hr.prodMk hN).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
      ((mfderiv_prodMk (hr.mdifferentiable (by simp) _)
        (hN.mdifferentiable (by simp) _)).symm ▸ hinj x)
      (by simpa only [Module.finrank_prod] using hdim.symm)
  have : Nonempty A := Nonempty.map q inferInstance
  obtain ⟨Φ, hs, -, -, -, hΦ⟩ :=
    exists_partialDiffeomorph_near_section_of_isLocalDiffeomorphAt hlocal
      isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
      hq.contMDiff.continuous r hr.continuous hrq
      ((show (fun y : A => (r y, N y)) ∘ q = (fun x : B => (x, (0 : F))) from
        funext fun x => Prod.ext (hrq x) (hzero x)).symm ▸
        (isInducing_prodMkLeft (0 : F)))
  have hcore (x : B) : Φ (q x) = (x, 0) :=
    (congrFun hΦ (q x)).trans (Prod.ext (hrq x) (hzero x))
  refine ⟨Φ, fun x => hs (mem_range_self x),
    fun x => hcore x ▸ Φ.map_source (hs (mem_range_self x)), congrFun hΦ, ?_,
    fun x => by simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hcore x]
      using Φ.left_inv (hs (mem_range_self x))⟩
  exact fun p hp => by
    simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hΦ] using
      congrArg Prod.snd (Φ.right_inv hp)

omit [CompleteSpace E] [CompleteSpace F] in
/-- Framed tubular coordinates constructed from an embedded regular zero sheet
and its original defining map (F l.596–598). The inverse is jointly smooth on
an open neighbourhood of the whole zero section and sends `(x,0)` to `q x`.
Neither a tubular embedding nor a normal-germ equality is an input. -/
theorem exists_framedTube [T2Space A] [SecondCountableTopology A]
    {q : B → A} {N : A → F}
    (hq : Manifold.IsSmoothEmbedding I J ∞ q) (hN : ContMDiff J 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ x, N (q x) = 0)
    (hreg : ∀ x, IsRegularPoint J 𝓘(ℝ, F) N (q x))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    ∃ W : TopologicalSpace.Opens A, ∃ hW : range q ⊆ W,
      ∃ Φ : PartialDiffeomorph J (I.prod 𝓘(ℝ, F)) W (B × F) ∞,
        (∀ x, (⟨q x, hW (mem_range_self x)⟩ : W) ∈ Φ.source) ∧
        (∀ x, (x, (0 : F)) ∈ Φ.target) ∧
        (∀ p ∈ Φ.target, N (Φ.symm p : A) = p.2) ∧
        ∀ x, (Φ.symm (x, 0) : A) = q x := by
  obtain ⟨W, hW, hqW, -, r, hr, hrq⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding q hq).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  have hqW' : range q ⊆ W := by simpa using hqW
  obtain ⟨Φ, hsource, htarget, -, hnormal, hcore⟩ := exists_framedTube_of_retraction
    (hq.codRestrict (⟨W, hW⟩ : TopologicalSpace.Opens A) (fun x => hqW' (mem_range_self x)))
    (hr.comp_contMDiff contMDiff_subtypeVal (fun y => y.property))
    (fun x => by simpa using hrq x) (hN.comp contMDiff_subtypeVal) hzero
    (fun x => IsRegularPoint.comp (f := N) (g := Subtype.val)
      (hreg x) (isRegularPoint_subtype_val _)) hdim
  exact ⟨⟨W, hW⟩, hqW', Φ, hsource, htarget, hnormal,
    fun x => congrArg Subtype.val (hcore x)⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- A real-time framed tube, with actual height retained exactly. The time
coordinate in the retraction is replaced by actual time before applying the
inverse function theorem. Thus the inverse parametrizes spatial tubes at fixed
height, including off the zero section (F l.587–598). -/
theorem exists_spatialFramedTube [T2Space B] [SecondCountableTopology B]
    {q : ℝ × B → V} {N : ℝ × V → F}
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun p => (p.1, q p)))
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ N)
    (hzero : ∀ p, N (p.1, q p) = 0)
    (hreg : ∀ p, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      N (p.1, q p))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V) :
    ∃ W : TopologicalSpace.Opens (ℝ × V),
      ∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))
          ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) W ((ℝ × B) × F) ∞,
        (∀ p, (p, (0 : F)) ∈ Φ.target) ∧
        (∀ p ∈ Φ.target, (Φ.symm p : ℝ × V).1 = p.1.1 ∧
          N (Φ.symm p : ℝ × V) = p.2) ∧
        ∀ p, (Φ.symm (p, 0) : ℝ × V) = (p.1, q p) := by
  obtain ⟨W, hW, hqW, -, r, hr, hrq⟩ :=
    (SmoothEmbedding.ofIsSmoothEmbedding (fun p => (p.1, q p)) hq).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  have hqW' (p : ℝ × B) : (p.1, q p) ∈ W := by
    simpa using hqW (mem_range_self p)
  have hrq' (p : ℝ × B) : r (p.1, q p) = p := by simpa using hrq p
  obtain ⟨Φ, -, htarget, hΦ, hnormal, hcore⟩ := exists_framedTube_of_retraction
    (hq.codRestrict (⟨W, hW⟩ : TopologicalSpace.Opens (ℝ × V)) hqW')
    ((contMDiff_fst.comp contMDiff_subtypeVal).prodMk
      (contMDiff_snd.comp (hr.comp_contMDiff contMDiff_subtypeVal (fun y => y.property))))
    (fun p => by simp only [comp_apply, hrq' p])
    (hN.comp contMDiff_subtypeVal) hzero
    (fun p => IsRegularPoint.comp (f := N) (g := Subtype.val)
      (hreg p) (isRegularPoint_subtype_val _))
    (by simpa only [Module.finrank_prod, Module.finrank_self, add_assoc] using congrArg (1 + ·) hdim)
  refine ⟨⟨W, hW⟩, Φ, htarget, fun p hp => ⟨?_, hnormal p hp⟩,
    fun p => congrArg Subtype.val (hcore p)⟩
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm, hΦ, comp_apply] using
    congrArg (fun z : (ℝ × B) × F => z.1.1) (Φ.right_inv hp)

end Retraction

section Radius

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]

/-- A single positive closed normal disc fits over any compact portion of the
zero section of an open tube. Applied to a compact time interval times the
compact level, this supplies a uniform thickening including its time ends. -/
theorem exists_uniformNormalDisc {K : Set X} (hK : IsCompact K)
    {O : Set (X × Y)} (hO : IsOpen O) (hzero : ∀ x ∈ K, (x, (0 : Y)) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ K ×ˢ Metric.closedBall (0 : Y) ε ⊆ O := by
  obtain ⟨U, W, -, hW, hKU, h0W, hUW⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : Y))) hO
    (fun ⟨x, y⟩ ⟨hx, hy⟩ => (show y = (0 : Y) from hy).symm ▸ hzero x hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (h0W (mem_singleton (0 : Y))))
  exact ⟨δ / 2, half_pos hδ,
    (Set.prod_mono hKU ((Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball)).trans hUW⟩

end Radius

end ExoticS4.Movie
