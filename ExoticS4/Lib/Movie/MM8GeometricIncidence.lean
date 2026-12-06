module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.FlagSquaredSeparation
public import ExoticS4.Lib.Movie.MM8HeightExclusion
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# MM8 incidence from a projected branch germ

In the mixed Morse coordinates of S3-01b the first planar coordinate on the
branch is τ + e v² and the separate sheet is the zero plane of that coordinate.
The second planar coordinate Y is arbitrary. F l.587–601 use generic heights
and changes in a ball. Here s is outer time throughout the reduction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM8Germ

open Filter Set ProjectionDividedDifference
open scoped ContDiff Topology

/-- Arguments of the projected lateral coordinate are ((s, τ), v). -/
abbrev Coordinates := (ℝ × ℝ) × ℝ

/-- Arguments of the univariate implicit equation are ((s, ξ), τ). -/
abbrev Equation := (ℝ × ℝ) × ℝ → ℝ

/-- The coefficient obtained from opposite signed source points, including the
actual kernel derivative on the diagonal. -/
def IsOddEquation (Y : Coordinates → ℝ) (B : Equation) : Prop :=
  ∀ᶠ z : Coordinates in 𝓝 0,
    B ((z.1.1, z.2 ^ 2), z.1.2) = dividedDifference Y ((z.1, 0), z.2)

/-- Every smooth lateral coordinate gives a smooth odd equation across ξ = 0
by Hadamard division and even descent (F l.587–601, S3-01c). -/
theorem exists_oddEquation {Y : Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y) :
    ∃ B : Equation, ContDiff ℝ ∞ B ∧ IsOddEquation Y B :=
  let d (z : Coordinates) := dividedDifference Y ((z.1, 0), z.2)
  have hd : ContDiff ℝ ∞ d := (smooth_dividedDifference hY).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  let ⟨g, hg, he⟩ := exists_smooth_squareSeparation_of_even_germ
    (p := (0 : ℝ × ℝ)) isOpen_univ (mem_univ _) hd.contDiffOn
    (.of_forall fun z => dividedDifference_even hY z.1 0 z.2)
  ⟨fun z => g ((z.1.1, z.2), z.1.2),
    hg.comp ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd), he⟩

/-- A lateral coordinate defined only on the target of a local chart gives
the same input: the smooth representative agrees on a whole source germ. -/
theorem exists_oddEquation_of_germ {Y : Coordinates → ℝ} {U : Set Coordinates}
    (hU : U ∈ 𝓝 0) (hY : ContDiffOn ℝ ∞ Y U) :
    ∃ (G : Coordinates → ℝ) (B : Equation),
      G =ᶠ[𝓝 0] Y ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ B ∧ IsOddEquation G B :=
  let ⟨G, hG, _, hGY⟩ := hY.exists_contDiff_eventuallyEq_of_finiteDimensional hU
  let ⟨B, hB, h⟩ := exists_oddEquation hG
  ⟨G, B, hGY, hG, hB, h⟩

/-- Distinct sheets at signed depths ±v meet precisely at the zeros of the
constructed equation. At v = 0 its value is the actual lateral tangent. -/
theorem IsOddEquation.reads {Y : Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y)
    {B : Equation} (h : IsOddEquation Y B) :
    ∀ᶠ z : Coordinates in 𝓝 0,
      (z.2 ≠ 0 → (Y z = Y (z.1, -z.2) ↔ B ((z.1.1, z.2 ^ 2), z.1.2) = 0)) ∧
      (z.2 = 0 → B ((z.1.1, 0), z.1.2) = fderiv ℝ Y (z.1, 0) (0, 1)) :=
  h.mono fun z hz =>
    ⟨fun hn => by simpa [centeredDifference, hz, sub_eq_zero] using
        centeredDifference_eq_zero_iff hY z.1 0 z.2 hn,
      fun h0 => by simpa [h0, dividedDifference_diagonal] using hz⟩

private theorem scalar_invertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible :=
  have he (x : ℝ) : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
  (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).2 fun x y hxy =>
    mul_right_cancel₀ h ((he x).symm.trans (hxy.trans (he y)))

/-- Invert the common height coordinate from the mixed Morse lemma with
outer time fixed. The graph equivalence holds simultaneously on all sheets. -/
theorem exists_physicalHeight {τ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 0) (hτ : ContDiffOn ℝ ∞ τ U)
    (h0 : τ 0 = 0) (ht : fderiv ℝ τ 0 (0, 1) ≠ 0) :
    ∃ T : ℝ × ℝ → ℝ, T 0 = 0 ∧ (∃ V ∈ 𝓝 0, ContDiffOn ℝ ∞ T V) ∧
      ∀ᶠ z : Coordinates in 𝓝 0, τ (z.1.1, z.2) = z.1.2 ↔ T z.1 = z.2 :=
  let F (z : Coordinates) := τ (z.1.1, z.2) - z.1.2
  let read (z : Coordinates) := (z.1.1, z.2)
  let base := ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let R := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp base).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let level := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp base
  let W := read ⁻¹' interior U
  have hread : ContDiff ℝ ∞ read := contDiff_fst.fst.prodMk contDiff_snd
  have hW : IsOpen W := isOpen_interior.preimage hread.continuous
  have hmem : (0 : Coordinates) ∈ W := mem_interior_iff_mem_nhds.mpr hU
  have hFW : ContDiffOn ℝ ∞ F W := (hτ.comp hread.contDiffOn
    (fun _ hx => interior_subset hx)).sub contDiffOn_fst.snd
  have hF := hFW.contDiffAt (hW.mem_nhds hmem)
  have hs := hτ.contDiffAt hU
  have hD := ((hs.differentiableAt (by simp)).hasFDerivAt.comp (f := read) 0 R.hasFDerivAt).sub
    (level.hasFDerivAt (x := 0))
  have hv : fderiv ℝ F 0 (0, 1) = fderiv ℝ τ 0 (0, 1) := by
    simp [show fderiv ℝ F 0 = _ from hD.fderiv, R, level, base]
  have inv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    scalar_invertible (hv.trans_ne ht)
  let ⟨V, hV, hV0, hT⟩ := hFW.exists_isOpen_contDiffOn_implicitFunction hW hmem (by simp) inv
  ⟨_, hF.implicitFunction_apply_self (by simp) inv, ⟨V, hV.mem_nhds hV0, hT⟩,
    (hF.eventually_apply_eq_iff_implicitFunction (by simp) inv).mono fun z hz => by
      simpa [F, h0, Prod.mk_zero_zero, sub_eq_zero] using hz⟩

/-- Raw jet tests for a split mixed chart. The height root is constructed by
the IFT. The four minors are Bτ, Bₛ, Bξ and Bξ − e Bτ, all evaluated before
solving the equation. The conclusion identifies the entire local zero set. -/
theorem exists_heightChart {B : Equation} (hB : ContDiffAt ℝ ∞ B 0) (h0 : B 0 = 0)
    {e : ℝ} (he : e ≠ 0) (ht : fderiv ℝ B 0 (0, 1) ≠ 0)
    (hs : fderiv ℝ B 0 ((1, 0), 0) ≠ 0) (hx : fderiv ℝ B 0 ((0, 1), 0) ≠ 0)
    (hi : fderiv ℝ B 0 ((0, 1), 0) ≠ e * fderiv ℝ B 0 (0, 1)) :
    ∃ c : MM8HeightChart, c.e = e ∧
      ∀ᶠ z : Coordinates in 𝓝 0, B z = 0 ↔ c.incidence z.1 = z.2 + e * z.1.2 :=
  let D := fderiv ℝ B 0
  have inv : (D ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := scalar_invertible ht
  let H := hB.implicitFunction (by simp) inv
  have hH : ContDiffAt ℝ ∞ H 0 := hB.contDiffAt_implicitFunction (by simp) inv
  have hH0 : H 0 = 0 := hB.implicitFunction_apply_self (by simp) inv
  let L := fderiv ℝ H 0
  have root : (fun z => B (z, H z)) =ᶠ[𝓝 0] fun _ => 0 :=
    (hB.eventually_apply_implicitFunction (by simp) inv).mono fun _ hz => hz.trans h0
  have graph := (hasFDerivAt_id (0 : ℝ × ℝ)).prodMk (hH.differentiableAt (by simp)).hasFDerivAt
  have hBase : HasFDerivAt B D ((0 : ℝ × ℝ), H 0) := by
    simpa [hH0, Prod.mk_zero_zero] using (hB.differentiableAt (by simp)).hasFDerivAt
  have chain := hBase.comp 0 graph
  have zeroD (v : ℝ × ℝ) : D (v, L v) = 0 :=
    DFunLike.congr_fun (chain.unique
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ × ℝ)).congr_of_eventuallyEq root)) v
  have split (v : ℝ × ℝ) : D (v, 0) + L v * D (0, 1) = 0 := by
    simpa only [map_add, map_smul, smul_eq_mul] using
      (show D ((v, 0) + L v • (0, 1)) = 0 by simpa using zeroD v)
  let I (z : ℝ × ℝ) := H z + e * z.2
  have hI := (hH.differentiableAt (by simp)).hasFDerivAt.add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul e)
  have jet (v : ℝ × ℝ) : fderiv ℝ I 0 v = L v + e * v.2 := DFunLike.congr_fun hI.fderiv v
  have hboundary : fderiv ℝ I 0 (1, 0) ≠ 0 := fun h => hs (by grind [jet (1, 0), split (1, 0)])
  have hinward : fderiv ℝ I 0 (0, 1) ≠ 0 := fun h => hi (by grind [jet (0, 1), split (0, 1)])
  have hbranch : fderiv ℝ I 0 (0, 1) ≠ e := fun h => hx (by grind [jet (0, 1), split (0, 1)])
  let c : MM8HeightChart := ⟨I, e, hH.add (contDiffAt_const.mul contDiffAt_snd),
    by simp [I, hH0], he, hboundary, hinward, hbranch⟩
  ⟨c, rfl, (hB.eventually_apply_eq_iff_implicitFunction (by simp) inv).mono fun z hz =>
    (h0 ▸ hz).trans (add_left_inj (e * z.1.2)).symm⟩

/-- At actual sheet coincidences with Q = 0, the mixed R3 and R1 heights
are the readings of the same height chart. The R2 height is zero because
Q = τ + e v² has its unique stationary point at v = 0. -/
theorem exists_readings {Y : Coordinates → ℝ} (hY : ContDiff ℝ ∞ Y)
    {B : Equation} (hB : ContDiffAt ℝ ∞ B 0) (hOdd : IsOddEquation Y B)
    (h0 : B 0 = 0) {e : ℝ} (he : e ≠ 0) (ht : fderiv ℝ B 0 (0, 1) ≠ 0)
    (hs : fderiv ℝ B 0 ((1, 0), 0) ≠ 0) (hx : fderiv ℝ B 0 ((0, 1), 0) ≠ 0)
    (hi : fderiv ℝ B 0 ((0, 1), 0) ≠ e * fderiv ℝ B 0 (0, 1)) :
    ∃ c : MM8HeightChart, c.e = e ∧ ∀ᶠ z : Coordinates in 𝓝 0,
      (z.2 = 0 → (fderiv ℝ Y (z.1, 0) (0, 1) = 0 ↔ z.1.2 = c.r1 z.1.1)) ∧
      (z.2 ≠ 0 → (Y z = Y (z.1, -z.2) ∧ z.1.2 + e * z.2 ^ 2 = 0 ↔
        c.incidence (z.1.1, z.2 ^ 2) = 0 ∧ z.1.2 = c.r3 (z.2 ^ 2))) :=
  let ⟨c, hce, hgraph⟩ := exists_heightChart hB h0 he ht hs hx hi
  let read (z : Coordinates) := ((z.1.1, z.2 ^ 2), z.1.2)
  have hc : Continuous read := ((continuous_fst.fst.prodMk (continuous_snd.pow 2)).prodMk
    continuous_fst.snd)
  have hz : Tendsto read (𝓝 0) (𝓝 0) := by simpa [read, Prod.mk_zero_zero] using hc.tendsto 0
  ⟨c, hce, ((hOdd.reads hY).and (hz.eventually hgraph)).mono fun z ⟨h, hg⟩ =>
    have hroot : B (read z) = 0 ↔ c.incidence (z.1.1, z.2 ^ 2) = z.1.2 + e * z.2 ^ 2 := hg
    ⟨fun hzero => by simpa [read, hzero, h.2 hzero, MM8HeightChart.r1, eq_comm] using hroot,
      fun hn => by
        simpa only [h.1 hn, ← show B (read z) = B ((z.1.1, z.2 ^ 2), z.1.2) from rfl,
          hroot, MM8HeightChart.r3, hce, neg_mul] using
          (show (c.incidence (z.1.1, z.2 ^ 2) = z.1.2 + e * z.2 ^ 2 ∧ z.1.2 + e * z.2 ^ 2 = 0) ↔
              c.incidence (z.1.1, z.2 ^ 2) = 0 ∧ z.1.2 = -(e * z.2 ^ 2) by grind)⟩⟩

end ExoticS4.Movie.MM8Germ

namespace ExoticS4.Movie.FlagBranchChart

open Filter Set
open scoped ContDiff Topology

/-- At regular reduced flag rank, time and height determine both unordered
coordinates on the actual double chart, including the boundary (F l.599–601). -/
theorem exists_equal_squared_coordinates {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (hj : b.reduced.jacobian 0 ≠ 0) :
    ∃ U ∈ 𝓝 (0 : FlagSourcePlane), ∀ z ∈ U, ∀ w ∈ U, b.signed.time z = b.signed.time w →
      b.signed.height A 0 z = b.signed.height A 0 w → (z.1, z.2 ^ 2) = (w.1, w.2 ^ 2) :=
  let T := fderiv ℝ b.reduced.time 0
  let H := fderiv ℝ b.reduced.height 0
  have decomp (L : FlagSourcePlane →L[ℝ] ℝ) (x : FlagSourcePlane) :
      L x = x.1 * L (1, 0) + x.2 * L (0, 1) :=
    calc
      L x = L (x.1 • ((1, 0) : FlagSourcePlane) + x.2 • (0, 1)) := by simp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  have ker (x : FlagSourcePlane) (h : T.prod H x = 0) : x = 0 :=
    have ht : x.1 * T (1, 0) + x.2 * T (0, 1) = 0 := (decomp T x).symm.trans (congrArg Prod.fst h)
    have hh : x.1 * H (1, 0) + x.2 * H (0, 1) = 0 := (decomp H x).symm.trans (congrArg Prod.snd h)
    have det : T (1, 0) * H (0, 1) - T (0, 1) * H (1, 0) ≠ 0 := hj
    Prod.ext ((mul_eq_zero.mp (show x.1 * _ = 0 by
      linear_combination H (0, 1) * ht - T (0, 1) * hh)).resolve_right det)
      ((mul_eq_zero.mp (show x.2 * _ = 0 by
        linear_combination T (1, 0) * hh - H (1, 0) * ht)).resolve_right det)
  have hD := (b.reduced.smooth_time.differentiableAt (by simp)).hasFDerivAt.prodMk
    (b.reduced.smooth_height.differentiableAt (by simp)).hasFDerivAt
  have hi : (T.prod H).IsInvertible :=
    (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq rfl).mpr
      ((injective_iff_map_eq_zero _).mpr ker)
  let ⟨V, hV, inj⟩ := (b.reduced.smooth_time.prodMk b.reduced.smooth_height).exists_mem_nhds_injOn
    (by simp) (hD.fderiv ▸ hi)
  let sq (z : FlagSourcePlane) := (z.1, z.2 ^ 2)
  have hsq : Tendsto sq (𝓝 0) (𝓝 0) := by
    simpa [sq, Prod.mk_zero_zero] using (continuous_fst.prodMk (continuous_snd.pow 2)).tendsto
      (0 : FlagSourcePlane)
  let U := {z | sq z ∈ V ∧ b.signed.time z = b.reduced.time (sq z) ∧
    b.signed.height A 0 z = b.reduced.height (sq z)}
  ⟨U, (hsq.eventually hV).and b.realizes, fun _ hz _ hw ht hh => inj hz.1 hw.1 <| Prod.ext
    (hz.2.1.symm.trans (ht.trans hw.2.1)) (hz.2.2.symm.trans (hh.trans hw.2.2))⟩

/-- On the actual signed double chart, a boundary R1 and any distinct pair
(in particular the inward R3's paired sources) cannot have the same time and
physical height near an ordinary branch. This uses the intrinsic Jacobian in
the MM8 family predicate without choosing a separate-sheet equation. -/
theorem exists_boundary_interior_height_ne {M : Type*} [TopologicalSpace M]
    [ChartedSpace FlagSourcePlane M] {A : FlagFamily M} {s : ℝ} {p : M}
    (b : FlagBranchChart A s p) (hj : b.reduced.jacobian 0 ≠ 0) :
    ∃ U ∈ 𝓝 (0 : FlagSourcePlane), ∀ z ∈ U, ∀ w ∈ U, z.2 = 0 → w.2 ≠ 0 →
      b.signed.time z = b.signed.time w → b.signed.height A 0 z ≠ b.signed.height A 0 w :=
  let ⟨U, hU, eq⟩ := b.exists_equal_squared_coordinates hj
  ⟨U, hU, fun z hz w hw hzero hn ht hh =>
    have hsquares : z.2 ^ 2 = w.2 ^ 2 := congrArg Prod.snd (eq z hz w hw ht hh)
    hn (by simpa [hzero] using hsquares.symm)⟩

end ExoticS4.Movie.FlagBranchChart
