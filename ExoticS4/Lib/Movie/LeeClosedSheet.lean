module

public import ExoticS4.Lib.Movie.LeeSurfaceParity
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# Closed sheets of a Lee filling

A sheet with no incident input or output circles is already a compact
oriented surface in the given ambient four-ball. It needs no caps to
show the Euler parity of its orientation weight (F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Filter Metric Module Set TauCeti
open scoped ContDiff Manifold Topology

variable {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) (c : Sheet F)

/-- A sheet without outgoing incidence lies entirely in the compact part.
Any point at larger radius belongs to the same component as its conical ray
at the cutoff (F l.199–209, 1294–1306). -/
private theorem norm_le_of_no_output (e : EndRadius F)
    (hOut : ∀ z, e.outputSheet z ≠ c) {x : F.surface.carrier}
    (hx : ConnectedComponents.mk x = c) : ‖x.val‖ ≤ e.radius := by
  by_contra! h
  have hpos := e.pos.trans h
  have hc := (e.cone x.val h.le).mp x.property
  let z : linkSupport L := ⟨‖x.val‖⁻¹ • x.val,
    (L.smul_mem_cone _ (inv_pos.mpr hpos) _).mpr hc,
    mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hpos.ne'])⟩
  have hback : e.ray z ⟨‖x.val‖, h.le⟩ = x :=
    Subtype.ext (by change ‖x.val‖ • (‖x.val‖⁻¹ • x.val) = x.val; simp [smul_smul, hpos.ne'])
  exact hOut (.mk z) ((e.ray_component z ⟨‖x.val‖, h.le⟩).trans ((congrArg _ hback).trans hx))

/-- A sheet without incoming incidence misses each closed input ball,
including the boundary where the original collar reads its input link
(F l.199–209, 1294–1306). -/
private theorem not_mem_inputBall_of_no_input
    (hIn : ∀ i z, inputSheet F i z ≠ c) {x : F.surface.carrier}
    (hx : ConnectedComponents.mk x = c) (i : Fin F.n) :
    x.val ∉ F.chart i '' closedBall (0 : E4) 1 := by
  rintro ⟨y, hy, hxy⟩
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · exact Set.disjoint_left.mp F.isFramedSurface.disjoint x.property
      (mem_iUnion.mpr ⟨i, y, mem_ball_zero_iff.mpr h, hxy⟩)
  · have hs := mem_sphere_zero_iff_norm.mpr h
    have hc := (((subset_of_mem_nhdsSet (F.collar i)) hs).2 h.ge).mp (hxy.symm ▸ x.property)
    let z : linkSupport (F.link i) := ⟨y, hc, hs⟩
    have hp : inputPoint F i z = x := Subtype.ext hxy
    exact hIn i (.mk z) ((congrArg _ hp).trans hx)

/-- The Euler number of a sheet that meets no input or output circle is even.
The proof uses its actual ambient carrier with the original ordered normal
framing, regardless of the other sheets or balls (F l.1294–1306). -/
theorem even_sheetEuler_of_noBoundary (e : EndRadius F)
    (hIn : ∀ i z, inputSheet F i z ≠ c) (hOut : ∀ z, e.outputSheet z ≠ c) :
    Even (sheetEuler F c) := by
  let := (exists_fillingSurfaceAtlas F).choose
  let : LocallyConnectedSpace F.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier
  let Y : Set F.surface.carrier := {x | ConnectedComponents.mk x = c}
  have hY : IsClopen Y :=
    (isClopen_discrete {c}).preimage ConnectedComponents.continuous_coe
  let j : F.surface.carrier → E4 := Subtype.val
  let C := j '' Y
  let D := j '' Yᶜ
  have hj := F.isFramedSurface.isClosed.isClosedEmbedding_subtypeVal
  have hC : IsClosed C := hj.isClosedMap _ hY.1
  have hD : IsClosed D := hj.isClosedMap _ hY.2.isClosed_compl
  let K := ⋃ i, F.chart i '' closedBall (0 : E4) 1
  have hK : IsClosed K := (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (F.isBallChart i).continuousOn).isClosed
  have near : ∀ᶠ x in 𝓝ˢ C, x ∉ K ∪ D :=
    (hK.union hD).isOpen_compl.mem_nhdsSet.mpr (by
      rintro x ⟨y, hy, rfl⟩ (hk | hd)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hk
        exact not_mem_inputBall_of_no_input F c hIn hy i hi
      · obtain ⟨z, hz, he⟩ := hd
        exact hz (Subtype.ext he ▸ hy))
  have hsub : C ⊆ F.surface.carrier := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  let S : SurfaceData E4 := ⟨C, F.surface.f⟩
  have hS : IsFramedSurface S ∅ :=
    { isClosed := hC
      disjoint := disjoint_empty _
      f_eq_zero x hx := F.isFramedSurface.f_eq_zero x (hsub hx)
      smooth := F.isFramedSurface.smooth.filter_mono (nhdsSet_mono hsub)
      zeros := by
        filter_upwards [near, F.isFramedSurface.zeros.filter_mono (nhdsSet_mono hsub)]
          with x hx hz hf
        refine (hz hf).elim (fun hs => Or.inl ⟨⟨x, hs⟩, ?_, rfl⟩) (fun hh => ?_)
        · by_contra h
          exact hx (.inr ⟨⟨x, hs⟩, h, rfl⟩)
        · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hh
          exact (hx (.inl (mem_iUnion.mpr ⟨i, y, ball_subset_closedBall hy, rfl⟩))).elim
      submersion x hx := F.isFramedSurface.submersion x (hsub hx) }
  have hcompact : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset hC (by
    rintro x ⟨y, hy, rfl⟩
    exact mem_closedBall_zero_iff.mpr (norm_le_of_no_output F c e hOut hy))
  obtain ⟨Q, hQ⟩ := exists_covering_regularPatch hS
  let := Q.chartedSpaceOfCover hQ
  let := Q.isManifoldOfCover hQ
  let : CompactSpace C := isCompact_iff_compactSpace.mp hcompact
  have hYconn : ConnectedSpace Y := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
    subst c
    have hYx : Y = connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
    rw [hYx]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let equiv : Y ≃ₜ C := hj.isEmbedding.homeomorphImage Y
  let : ConnectedSpace C := equiv.connectedSpace_iff.mp hYconn
  let := FiniteCWType.of_isManifold C 𝓘(ℝ, Fin 2 → ℝ)
  let o := (Q.tangentOrientation hQ stdOrientation).toHomologicalOrientation (n := 1) (by simp)
  have he := eulerChar_eq_sum_range_finrank_singularHomology (E := Fin 2 → ℝ) C ℚ
  simp only [finrank_fin_fun, ← bettiNumber_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, neg_one_sq, one_mul, neg_one_mul] at he
  have he₀ := equiv.toHomotopyEquiv.bettiNumber_eq ℚ 0
  have he₁ := equiv.toHomotopyEquiv.bettiNumber_eq ℚ 1
  have he₂ := equiv.toHomotopyEquiv.bettiNumber_eq ℚ 2
  have hEq : sheetEuler F c = eulerChar C := by
    change (bettiNumber ℚ Y 0 : ℤ) - bettiNumber ℚ Y 1 + bettiNumber ℚ Y 2 = _
    rw [he₀, he₁, he₂, he]
    ring
  rw [hEq]
  exact even_eulerChar_capped o

/-- The exponent of a closed sheet is exactly minus one half of its Euler
number, including when other sheets meet the input or output (F l.1294–1306,
Ren–Willis equation (12)). -/
theorem two_mul_exponent_of_noBoundary (e : EndRadius F)
    (hIn : ∀ i z, inputSheet F i z ≠ c) (hOut : ∀ z, e.outputSheet z ≠ c) :
    2 * exponent F e.outputSheet c = -sheetEuler F c := by
  let : IsEmpty {z // e.outputSheet z = c} := ⟨fun z => hOut z.val z.property⟩
  let : IsEmpty {z : InputCircle F // inputSheet F z.1 z.2 = c} :=
    ⟨fun z => hIn z.val.1 z.val.2 z.property⟩
  rw [exponent, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  obtain ⟨d, hd⟩ := even_sheetEuler_of_noBoundary F c e hIn hOut
  omega

end ExoticS4.Movie.LeeFilling
