/-
Parallel pairs of a framed torus as lasagna fillings.
-/
module

public import ExoticS4.Lib.Lasagna.Compress
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Parallel pairs of a framed torus

Theorem 1.1(1) (X l.75-80) and Theorem 1.2 (X l.269-272) use, for a torus `T` with a product
neighbourhood `ι : T² × ℝ² → W`, the lasagna fillings `P_j` consisting of `j` pairs of parallel
copies of `T`, the two members of each pair oppositely oriented, with the product framing and no
input balls. This file constructs them as actual fillings.

In the auxiliary chart the parallel copies have coordinates `(m, 0)` for `m = 1, …, 2j`.
For the filling we compress this chart into the open half-unit disk of the given cap. The defining
map on the image of the auxiliary chart is
`torusGerm ∘ pr₂ ∘ ι⁻¹` with `torusGerm (u, v) = (sin (π u), v)`. Its derivative at `(m, 0)` is
`diag ((-1)^m π, 1)`, so that the product framing of each copy is used and the copies `2i - 1`
and `2i` receive opposite orientations.

* `torusSurface ι j`, `isFramedSurface_torusSurface`: the surface and the proof that it is a
  framed surface when `ι` is an injective local diffeomorphism.
* `Filling.torusPairs`: the filling `P_j` of a compact four-manifold.
* `Skein.mk_torusPairs_zero`: `P_0` is the empty filling in the skein module.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter

set_option quotPrecheck false in
/-- The model with corners of `T² × ℝ²`. -/
scoped notation "𝓣" => ((𝓡 1).prod (𝓡 1)).prod (𝓡 2)

/-- The map `(u, v) ↦ (sin (π u), v)` of the normal plane, whose zeros `(m, 0)`, `m ∈ ℤ`, are
transverse with the sign `(-1)^m`. -/
noncomputable def torusGerm (z : E2) : E2 := !₂[Real.sin (z 0 * Real.pi), z 1]

/-- The points `(m, 0)`, `1 ≤ m ≤ 2j`, of the normal plane. -/
def torusPoints (j : ℕ) : Set E2 := {z | z 1 = 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * j ∧ z 0 = m}

theorem torusPoints_zero : torusPoints 0 = ∅ := by
  ext z
  simp only [torusPoints, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ m h1 h2
  omega

theorem torusPoints_finite (j : ℕ) : (torusPoints j).Finite := by
  refine ((Finset.range (2 * j + 1)).finite_toSet.image
    fun m : ℕ => (!₂[(m : ℝ), 0] : E2)).subset ?_
  rintro z ⟨h1, m, -, hm, h0⟩
  refine ⟨m, by simp; omega, ?_⟩
  ext i
  fin_cases i
  · simp [h0]
  · simp [h1]

theorem torusGerm_eq_zero {j : ℕ} {z : E2} (hz : z ∈ torusPoints j) : torusGerm z = 0 := by
  obtain ⟨h1, m, -, -, h0⟩ := hz
  ext i
  fin_cases i
  · simp [torusGerm, h0, Real.sin_nat_mul_pi]
  · simp [torusGerm, h1]

/-- In the strip `1/2 < u < 2j + 1/2` the zeros of `torusGerm` are the points `(m, 0)`,
`1 ≤ m ≤ 2j`. -/
theorem mem_torusPoints_of_torusGerm_eq_zero {j : ℕ} {z : E2} (h1 : 1 / 2 < z 0)
    (h2 : z 0 < 2 * j + 1 / 2) (h : torusGerm z = 0) : z ∈ torusPoints j := by
  have e0 : Real.sin (z 0 * Real.pi) = 0 := by simpa [torusGerm] using congrFun (congrArg (⇑) h) 0
  have e1 : z 1 = 0 := by simpa [torusGerm] using congrFun (congrArg (⇑) h) 1
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 e0
  have hz : z 0 = n := (mul_right_cancel₀ Real.pi_ne_zero hn).symm
  rw [hz] at h1 h2
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
    linarith
  have hn2 : n ≤ 2 * j := by
    by_contra hlt
    have : ((2 * j + 1 : ℤ) : ℝ) ≤ n := by exact_mod_cast (by omega : (2 * j + 1 : ℤ) ≤ n)
    push_cast at this
    linarith
  refine ⟨e1, n.toNat, by omega, by omega, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm

theorem contDiff_torusGerm : ContDiff ℝ ∞ torusGerm := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_sin.comp
      (((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff).mul contDiff_const)
  · exact (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff

/-- `torusGerm` is a submersion at the points where `cos (π u) ≠ 0`. -/
theorem surjective_fderiv_torusGerm {z : E2} (hz : Real.cos (z 0 * Real.pi) ≠ 0) :
    Function.Surjective (fderiv ℝ torusGerm z) := by
  have h0 : HasFDerivAt (fun x : E2 => Real.sin (x 0 * Real.pi))
      ((Real.cos (z 0 * Real.pi) * Real.pi) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ))
      z := by
    have h1 : HasFDerivAt (fun x : E2 => x 0) (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * Real.pi))
        (Real.cos (z 0 * Real.pi) * Real.pi) (z 0) := by
      simpa using ((hasDerivAt_id (z 0)).mul_const Real.pi).sin
    exact h2.comp_hasFDerivAt z h1
  have h1 : HasFDerivAt (fun x : E2 => x 1) (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have key := fun i => (hasStrictFDerivAt_euclidean.1
    (contDiff_torusGerm.hasStrictFDerivAt (x := z) (by simp)) i).hasFDerivAt
  have hc : Real.cos (z 0 * Real.pi) * Real.pi ≠ 0 := mul_ne_zero hz Real.pi_ne_zero
  intro w
  refine ⟨!₂[w 0 / (Real.cos (z 0 * Real.pi) * Real.pi), w 1], ?_⟩
  ext i
  fin_cases i
  · have e := DFunLike.congr_fun ((key 0).unique h0)
      (!₂[w 0 / (Real.cos (z 0 * Real.pi) * Real.pi), w 1] : E2)
    simpa [mul_div_cancel₀ _ hc] using e
  · have e := DFunLike.congr_fun ((key 1).unique h1)
      (!₂[w 0 / (Real.cos (z 0 * Real.pi) * Real.pi), w 1] : E2)
    simpa using e

/-- The fixed normal-coordinate compression used for the parallel pairs (X l.8164–8169). -/
noncomputable abbrev torusPairsDisk : OpenPartialHomeomorph E2 E2 :=
  OpenPartialHomeomorph.univBall 0 (1 / 2)

/-- Compress the auxiliary normal plane into the open half-unit disk of the given cap.
One chart serves all multiplicities, so adjoining a pair keeps all earlier placements
(X l.701–712, 8164–8169). -/
noncomputable def torusPairsChart {W : Type} (ι : (Circle × Circle) × E2 → W)
    (p : (Circle × Circle) × E2) : W :=
  ι (p.1, torusPairsDisk p.2)

theorem torusPairsChart_injective {W : Type} {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) : Function.Injective (torusPairsChart ι) := by
  intro p q h
  have he : (p.1, torusPairsDisk p.2) = (q.1, torusPairsDisk q.2) := hι h
  exact Prod.ext (Prod.ext_iff.mp he).1 (torusPairsDisk.injOn
    (by simp [torusPairsDisk]) (by simp [torusPairsDisk]) (Prod.ext_iff.mp he).2)

/-- The auxiliary chart lies inside the original normal disk, with room for a collar
(X l.701–712, 8164–8169). -/
theorem torusPairsChart_range_subset {W : Type} (ι : (Circle × Circle) × E2 → W) :
    range (torusPairsChart ι) ⊆ ι '' {p | ‖p.2‖ < 1 / 2} := by
  rintro _ ⟨p, rfl⟩
  refine ⟨(p.1, torusPairsDisk p.2), ?_, rfl⟩
  have hp := torusPairsDisk.map_source (show p.2 ∈ torusPairsDisk.source by simp [torusPairsDisk])
  simpa only [torusPairsDisk, mem_ball_zero_iff, mem_ofPred_eq,
    OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 2)] using hp

section Manifold

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

omit [IsManifold (𝓡 4) ∞ W] in
theorem isLocalDiffeomorph_torusPairsChart {ι : (Circle × Circle) × E2 → W}
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) :
    IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ (torusPairsChart ι) := by
  let disk := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) torusPairsDisk
    OpenPartialHomeomorph.contDiff_univBall.contDiffOn
    (by simpa only [torusPairsDisk,
        OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 2)] using
      (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : E2)) (r := 1 / 2)))
  have hDisk : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ torusPairsDisk := fun z =>
    TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := disk)
      (by simp [disk, torusPairsDisk]) fun _ _ => by
        rw [TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
        rfl
  have hProduct := (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph
      |>.prodMap hDisk
  exact fun p => (hProduct p).comp (hg := hloc (p.1, torusPairsDisk p.2))

omit [IsManifold (𝓡 4) ∞ W] in
/-- The inverse of an injective local diffeomorphism is smooth on its image. -/
theorem contMDiffAt_invFun {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (p : (Circle × Circle) × E2) :
    ContMDiffAt (𝓡 4) 𝓣 ∞ (Function.invFun ι) (ι p) := by
  have hp := hloc p
  refine hp.contMDiffAt_localInverse.congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse_open_source.mem_nhds hp.localInverse_mem_source] with y hy
  have h : ι (hp.localInverse y) = y := hp.localInverse_right_inv hy
  calc Function.invFun ι y = Function.invFun ι (ι (hp.localInverse y)) := by rw [h]
    _ = hp.localInverse y := Function.leftInverse_invFun hι _

/-- The parallel copies of `ι` with the alternating product framing and the
zero extension off the chart (X l.231–237, 8164–8169, F l.220–228). -/
noncomputable def torusSurface (ι : (Circle × Circle) × E2 → W) (j : ℕ) : SurfaceData W :=
  open scoped Classical in
  ⟨ι '' (univ ×ˢ torusPoints j), fun x =>
    if x ∈ range ι then torusGerm (Function.invFun ι x).2 else 0⟩

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
theorem torusSurface_f_apply {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (j : ℕ) (p : (Circle × Circle) × E2) : (torusSurface ι j).f (ι p) = torusGerm p.2 := by
  simp [torusSurface, Function.leftInverse_invFun hι p]

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The off-chart extension gives the defining map of the marked empty cut
(X l.231–237, 8164–8169, F l.220–228). -/
theorem torusSurface_f_off {ι : (Circle × Circle) × E2 → W} {j : ℕ} {x : W}
    (hx : x ∉ range ι) : (torusSurface ι j).f x = 0 := by
  simp [torusSurface, hx]

omit [IsManifold (𝓡 4) ∞ W] in
theorem contMDiffAt_torusSurface_f {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) (p : (Circle × Circle) × E2) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ (torusSurface ι j).f (ι p) := by
  have h1 : ContMDiffAt (𝓡 4) (𝓡 2) ∞ (fun x => (Function.invFun ι x).2) (ι p) :=
    (contMDiffAt_invFun hι hloc p).snd
  refine (contDiff_torusGerm.contMDiff.contMDiffAt.comp (ι p) h1).congr_of_eventuallyEq ?_
  filter_upwards [hloc.isOpenMap.isOpen_range.mem_nhds (mem_range_self p)] with x hx
  simp [torusSurface, hx]

omit [IsManifold (𝓡 4) ∞ W] in
/-- **The parallel copies of an embedded framed torus form a framed surface.** -/
theorem isFramedSurface_torusSurface [T2Space W] {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    IsFramedSurface (torusSurface ι j) ∅ where
  isClosed := ((isCompact_univ.prod (torusPoints_finite j).isCompact).image
    hloc.contMDiff.continuous).isClosed
  disjoint := disjoint_empty _
  f_eq_zero := by
    rintro x ⟨p, hp, rfl⟩
    rw [torusSurface_f_apply hι]
    exact torusGerm_eq_zero hp.2
  smooth := by
    refine eventually_of_mem (hloc.isOpenMap.isOpen_range.mem_nhdsSet.2 (image_subset_range _ _))
      ?_
    rintro x ⟨p, rfl⟩
    exact contMDiffAt_torusSurface_f hι hloc j p
  zeros := by
    have hopen : IsOpen {p : (Circle × Circle) × E2 | 1 / 2 < p.2 0 ∧ p.2 0 < 2 * j + 1 / 2} := by
      have hc : Continuous fun p : (Circle × Circle) × E2 => p.2 0 :=
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp continuous_snd
      exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    refine eventually_of_mem ((hloc.isOpenMap _ hopen).mem_nhdsSet.2 ?_) ?_
    · rintro x ⟨p, ⟨-, -, m, hm1, hm2, h0⟩, rfl⟩
      refine ⟨p, ⟨?_, ?_⟩, rfl⟩
      · rw [h0]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        linarith
      · rw [h0]
        have : (m : ℝ) ≤ 2 * j := by exact_mod_cast hm2
        linarith
    · rintro x ⟨p, ⟨h1, h2⟩, rfl⟩ h
      rw [torusSurface_f_apply hι] at h
      exact Or.inl ⟨p, ⟨mem_univ _, mem_torusPoints_of_torusGerm_eq_zero h1 h2 h⟩, rfl⟩
  submersion := by
    rintro x ⟨p, ⟨-, hq⟩, rfl⟩
    have hcos : Real.cos (p.2 0 * Real.pi) ≠ 0 := by
      obtain ⟨-, m, -, -, h0⟩ := hq
      rw [h0, Real.cos_nat_mul_pi]
      exact pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
    have hσ : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 4) (fun z : E2 => ι (p.1, z)) p.2 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓣 (fun z : E2 => (p.1, z)) p.2 :=
        ((contMDiff_const.prodMk contMDiff_id :
          ContMDiff 𝓘(ℝ, E2) 𝓣 ∞ (fun z : E2 => (p.1, z))).mdifferentiable (by simp)) _
      exact ((hloc p).contMDiffAt.mdifferentiableAt (by simp)).comp p.2 h1
    have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E2) (torusSurface ι j).f (ι p) :=
      (contMDiffAt_torusSurface_f hι hloc j p).mdifferentiableAt (by simp)
    have hcomp : (torusSurface ι j).f ∘ (fun z : E2 => ι (p.1, z)) = torusGerm := by
      funext z
      exact torusSurface_f_apply hι j (p.1, z)
    have hchain := mfderiv_comp p.2 hf hσ
    rw [hcomp] at hchain
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) torusGerm p.2) := by
      rw [mfderiv_eq_fderiv]
      exact surjective_fderiv_torusGerm hcos
    rw [hchain] at hsurj
    exact Function.Surjective.of_comp hsurj

/-- **The filling `P_j`**: `j` pairs of parallel copies of the core torus of the injective
local diffeomorphism `ι`, the two members of each pair oppositely oriented, with the product
framing and no input balls (Theorem 1.1(1), X l.75-80; Theorem 1.2, X l.269-272). -/
noncomputable def Filling.torusPairs [T2Space W] [CompactSpace W] (H : FramedLink → Type)
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) : Filling H W o c where
  n := 0
  chart i := i.elim0
  link i := i.elim0
  label i := i.elim0
  surface := torusSurface (torusPairsChart ι) j
  isBallChart i := i.elim0
  disjoint i := i.elim0
  isFramedSurface := by
    rw [iUnion_of_empty]
    exact isFramedSurface_torusSurface (torusPairsChart_injective hι)
      (isLocalDiffeomorph_torusPairsChart hloc) j
  collar i := i.elim0
  end_eq := by simp

/-- `P_0` is the empty filling in the skein module. -/
theorem Skein.mk_torusPairs_zero [T2Space W] [CompactSpace W] {k : Type} [CommRing k]
    (A : LasagnaAlgebra k) (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) :
    Skein.mk (A := A) (Filling.torusPairs A.H o c hι hloc 0) =
      Skein.mk (Filling.empty A.H o c (by simp)) := by
  have hcar : (torusSurface (torusPairsChart ι) 0).carrier = ∅ := by
    simp [torusSurface, torusPoints_zero]
  refine Skein.mk_eq_of_isotopic (Φ := TauCeti.Diffeotopy.refl (𝓡 4) ∞ W) (e := Equiv.refl _)
    ⟨⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, fun i => i.elim0,
      fun i => i.elim0, ?_, ?_⟩ (fun _ _ h => h)
  · change (SurfaceData.empty W).carrier = _ '' (torusSurface (torusPairsChart ι) 0).carrier
    rw [hcar]
    simp [SurfaceData.empty]
  · change ∀ᶠ x in 𝓝ˢ (torusSurface (torusPairsChart ι) 0).carrier, _
    rw [hcar]
    simp

end Manifold

end ExoticS4
