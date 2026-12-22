import ExoticS4.Paper.Manifold.SatelliteRoundedRimAngularCompression
import ExoticS4.Paper.Manifold.SatelliteRimRectangleHorizontalStraightening

/-!
# Straightening the end and wall branches along a regular outer rim interval

For the boundary marking and outer-cuff gluing in Paper X, §2.2, lines 649–656
and §2.4, lines 860–875, we straighten the end branch at nonpositive depth and
the wall branch at nonnegative depth on a common rectangle. Given a smooth
angular cutoff that is zero near the endpoints and one on the supplied inner
interval, the compressed branches agree with the original branches on the
rectangle boundary and share a linear signed-depth rescaling near the inner
interval.
-/

open Set Filter Topology

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

/-- Given a cutoff that vanishes near each outer endpoint, choose vertical sides
strictly between those endpoints and the inner interval. The sides have a common
positive margin within which the cutoff vanishes (Paper X, §2.4, lines 860–875). -/
theorem exists_rimPatch_sides_with_zero_cutoff {l L U u : ℝ} (hl : l < L)
    (hu : U < u) {η : ℝ → ℝ} (hzl : ∀ᶠ x in 𝓝 l, η x = 0)
    (hzu : ∀ᶠ x in 𝓝 u, η x = 0) :
    ∃ a b γ : ℝ, 0 < γ ∧ l + γ < a ∧ a + γ < L ∧ U + γ < b ∧ b + γ < u ∧
      (∀ x, |x - a| < γ → η x = 0) ∧ (∀ x, |x - b| < γ → η x = 0) := by
  obtain ⟨r, hr, hrl⟩ := Metric.mem_nhds_iff.mp hzl
  obtain ⟨s, hs, hsu⟩ := Metric.mem_nhds_iff.mp hzu
  let γ := min (min r s) (min (L - l) (u - U)) / 4
  have hg : 0 < γ := by dsimp [γ]; positivity
  have hb : 4 * γ ≤ min (min r s) (min (L - l) (u - U)) := by dsimp [γ]; linarith
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hb
  obtain ⟨hr', hs'⟩ := le_min_iff.mp h₁
  obtain ⟨hl', hu'⟩ := le_min_iff.mp h₂
  refine ⟨l + 2 * γ, u - 2 * γ, γ, hg, by linarith, by linarith, by linarith,
    by linarith, ?_, ?_⟩
  · intro x hx
    apply hrl
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨_, _⟩ := abs_lt.mp hx
    constructor <;> linarith
  · intro x hx
    apply hsu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨_, _⟩ := abs_lt.mp hx
    constructor <;> linarith

/-- Given a compact set of angles and a map that fixes the corresponding points
at depth zero and is continuous there, the angular displacement is uniformly
small on a sufficiently thin strip (Paper X, §2.4, lines 860–875). -/
theorem exists_rimPatch_uniform_angular_displacement_bound {C : Set ℝ} (hC : IsCompact C)
    {F : ℝ × ℝ → ℝ × ℝ} (hc : ∀ x ∈ C, ContinuousAt F (x, 0))
    (hf : ∀ x ∈ C, F (x, 0) = (x, 0)) {γ : ℝ} (hg : 0 < γ) :
    ∃ δ > 0, ∀ x ∈ C, ∀ t : ℝ, |t| ≤ δ → |(F (x, t)).1 - x| < γ := by
  let G := {v : ℝ × ℝ | |(F v).1 - v.1| < γ}
  have line : C ×ˢ ({0} : Set ℝ) ⊆ interior G := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    exact (((hc x hx).fst.sub continuousAt_fst).abs).eventually_lt continuousAt_const
      (by simpa [hf x hx] using hg)
  obtain ⟨U, V, _, hV, hCU, h₀V, hUV⟩ :=
    generalized_tube_lemma hC isCompact_singleton isOpen_interior line
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 (h₀V rfl)
  refine ⟨r / 2, half_pos hr, fun x hx t ht ↦ interior_subset (hUV ⟨hCU hx, hball ?_⟩)⟩
  simpa [Real.dist_eq] using ht.trans_lt (half_lt_self hr)

/-- Given nested angular intervals and a map fixing the outer interval at depth zero,
choose two vertical sides such that the cutoff vanishes on the preimages of uniform
neighborhoods of both sides under the original map and the identity
(Paper X, §2.4, lines 860–875). -/
private theorem exists_rimPatch_sides_with_cutoff_neighborhoods
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U)
    (hu : U < u) {η : ℝ → ℝ} (hzl : ∀ᶠ x in 𝓝 l, η x = 0)
    (hzu : ∀ᶠ x in 𝓝 u, η x = 0) {F : ℝ × ℝ → ℝ × ℝ}
    (hc : ∀ x ∈ Icc l u, ContinuousAt F (x, 0)) (hf : ∀ x ∈ Icc l u, F (x, 0) = (x, 0)) :
    ∃ a b δ ε : ℝ, l < a ∧ a < L ∧ U < b ∧ b < u ∧ 0 < δ ∧ 0 < ε ∧
      ∀ t : ℝ, |t| ≤ δ →
        (F (l, t)).1 < a ∧ b < (F (u, t)).1 ∧
        (∀ x ∈ Icc l u, ∀ T ∈ ({F, id} : Set _),
          |(T (x, t)).1 - a| < ε ∨ |(T (x, t)).1 - b| < ε → η x = 0) ∧
        (∀ x ∈ Icc L U, (F (x, t)).1 ∈ Ioo a b) := by
  obtain ⟨a, b, γ, hγ, hal, haL, hbU, hbu, hza, hzb⟩ :=
    exists_rimPatch_sides_with_zero_cutoff hl hu hzl hzu
  obtain ⟨δ, hδ, hm⟩ :=
    exists_rimPatch_uniform_angular_displacement_bound isCompact_Icc hc hf (half_pos hγ)
  have hlu : l ≤ u := by linarith
  refine ⟨a, b, δ, γ / 2, by linarith, by linarith, by linarith, by linarith,
    hδ, half_pos hγ, ?_⟩
  intro t ht
  have hleft := (abs_lt.mp (hm l ⟨le_rfl, hlu⟩ t ht)).2
  have hright := (abs_lt.mp (hm u ⟨hlu, le_rfl⟩ t ht)).1
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro x hx T hT h
    have hdisp : |x - (T (x, t)).1| < γ / 2 := by
      rcases hT with hT | hT
      · obtain rfl : T = F := hT
        rw [abs_sub_comm]
        exact hm x hx t ht
      · obtain rfl : T = id := hT
        simpa using half_pos hγ
    rcases h with h | h
    · apply hza x
      calc
        |x - a| = |(x - (T (x, t)).1) + ((T (x, t)).1 - a)| := by ring_nf
        _ ≤ |x - (T (x, t)).1| + |(T (x, t)).1 - a| := abs_add_le _ _
        _ < γ := by linarith
    · apply hzb x
      calc
        |x - b| = |(x - (T (x, t)).1) + ((T (x, t)).1 - b)| := by ring_nf
        _ ≤ |x - (T (x, t)).1| + |(T (x, t)).1 - b| := abs_add_le _ _
        _ < γ := by linarith
  · rintro x ⟨hx, hx'⟩
    obtain ⟨hd, hd'⟩ := abs_lt.mp (hm x ⟨hl.le.trans hx, hx'.trans hu.le⟩ t ht)
    constructor <;> linarith

/-- Given nested angular intervals, a cutoff vanishing near the outer endpoints,
and a map that is continuous at the points of the outer interval at depth zero
and fixes them, choose two straight sides of a thin strip. The endpoint images
lie strictly outside the sides, the cutoff vanishes on their preimages, and the
inner angles map strictly between them (Paper X, §2.4, lines 860–875). -/
theorem exists_rimPatch_sides_with_angular_bounds {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U)
    (hu : U < u) {η : ℝ → ℝ} (hzl : ∀ᶠ x in 𝓝 l, η x = 0)
    (hzu : ∀ᶠ x in 𝓝 u, η x = 0) {F : ℝ × ℝ → ℝ × ℝ}
    (hc : ∀ x ∈ Icc l u, ContinuousAt F (x, 0)) (hf : ∀ x ∈ Icc l u, F (x, 0) = (x, 0)) :
    ∃ a b δ : ℝ, l < a ∧ a < L ∧ U < b ∧ b < u ∧ 0 < δ ∧
      ∀ t : ℝ, |t| ≤ δ →
        (F (l, t)).1 < a ∧ b < (F (u, t)).1 ∧
        (∀ x ∈ Icc l u, (F (x, t)).1 = a ∨ (F (x, t)).1 = b → η x = 0) ∧
        (∀ x ∈ Icc L U, (F (x, t)).1 ∈ Ioo a b) := by
  obtain ⟨a, b, δ, ε, hla, haL, hUb, hbu, hδ, hε, h⟩ :=
    exists_rimPatch_sides_with_cutoff_neighborhoods hl hLU hu hzl hzu hc hf
  refine ⟨a, b, δ, hla, haL, hUb, hbu, hδ, fun t ht ↦ ?_⟩
  obtain ⟨hl', hu', hs, hi⟩ := h t ht
  refine ⟨hl', hu', fun x hx hside ↦ hs x hx F (by simp) ?_, hi⟩
  rcases hside with hside | hside
  · exact Or.inl (by simpa [hside] using hε)
  · exact Or.inr (by simpa [hside] using hε)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open TauCeti Manifold
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar.SignedDepth

open private compression_on_compact from
  ExoticS4.Paper.Manifold.SatelliteRoundedRimAngularCompression

/-- Given a smooth local diffeomorphism fixing the interval at depth zero, a
positive lower bound for its signed-depth derivative on a compact angular set,
and a smooth angular cutoff with values in `[0, 1]`, the original and compressed
maps have positive angular partial derivatives and positive Jacobian determinants
on a common open strip (Paper X, §2.4, lines 860–875). -/
theorem exists_rimPatch_common_derivative_bounds {C S : Set ℝ} (hC : IsCompact C)
    (hS : IsOpen S) (hCS : C ⊆ S) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {T : ℝ × ℝ → ℝ × ℝ}
    (hT : ∀ v ∈ S ×ˢ Ioo (-r) r,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ T v)
    (hfix : ∀ x ∈ S, T (x, 0) = (x, 0))
    (hgap : ∀ x ∈ C, c < deriv (fun d ↦ (T (x, d)).2) 0)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1) :
    ∃ (U : Set ℝ) (δ : ℝ), IsOpen U ∧ C ⊆ U ∧ U ⊆ S ∧ 0 < δ ∧ δ < r ∧
      ∀ a : ℝ, 0 < a → ∀ v ∈ U ×ˢ Ioo (-δ) δ,
        AngularCompressionOn a c η T v ∧ ContDiffAt ℝ ∞ T v ∧
        0 < angularPartial T v ∧ 0 < jacobian (fderiv ℝ T v) ∧
        (v.2 = 0 → T v = v) ∧ ((T v).2 < 0 ↔ v.2 < 0) ∧ (0 < (T v).2 ↔ 0 < v.2) := by
  obtain ⟨U, d, hU, hCU, hUS, hd, hdr, hnew⟩ :=
    compression_on_compact hC hS hCS hr hc hT hfix hgap hη hηv
  obtain ⟨V, l, hV, hCV, _, hl, _, hold⟩ :=
    compression_on_compact hC hS hCS hr hc hT hfix hgap (η := fun _ ↦ 0)
      contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  refine ⟨U ∩ V, min d l, hU.inter hV, subset_inter hCU hCV, inter_subset_left.trans hUS,
    lt_min hd hl, (min_le_left ..).trans_lt hdr, ?_⟩
  intro a ha v hv
  have ht := abs_lt.mpr hv.2
  have h := hold a ha v ⟨hv.1.2, abs_lt.mp (ht.trans_le (min_le_right ..))⟩
  have he : angularCompressLift c (angularCutoffDepth a (fun _ ↦ 0)) T = T :=
    funext fun p ↦ angularCompressLift_cutoff_zero a c _ T p rfl
  refine ⟨hnew a ha v ⟨hv.1.1, abs_lt.mp (ht.trans_le (min_le_left ..))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using h.smooth
  · simpa only [angularPartial, he] using h.angular_pos
  · simpa only [he] using h.jacobian_pos
  · simpa only [he] using h.fixed
  · simpa only [he] using h.depth_neg
  · simpa only [he] using h.depth_pos

end ExoticS4.KnotBar.SignedDepth

namespace ExoticS4.KnotBar.SignedDepth

open private local_of_jacobian from ExoticS4.Paper.Manifold.SatelliteNontriangularRectangleEmbedding

/-- Given smooth angular compression with positive Jacobian on an open strip,
the compressed parametrization is a local diffeomorphism, including in the region
where the cutoff varies (Paper X, §2.4, lines 860–875). -/
theorem AngularCompressionOn.localDiffeomorphAt {a c : ℝ} {η : ℝ → ℝ}
    {T : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {v : ℝ × ℝ}
    (h : ∀ w ∈ S, AngularCompressionOn a c η T w) (hS : IsOpen S) (hv : v ∈ S) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (angularCompressLift c (angularCutoffDepth a η) T) v :=
  local_of_jacobian hS (fun w hw ↦ (h w hw).smooth.contDiffWithinAt) hv (h v hv).jacobian_pos

/-- Given an original branch fixing the interval at depth zero, the derivative
bounds for it and its angular compression, and side fibers on which the cutoff
vanishes, straighten both maps with a common horizontal inverse. If the vertical
extent is at least twice the compression width, the resulting embeddings agree
on the entire rectangle boundary and fix the interval at depth zero
(Paper X, §2.4, lines 860–875). -/
theorem exists_rimPatch_straight_branch {l u A B d a c : ℝ} {S : Set (ℝ × ℝ)}
    {η : ℝ → ℝ} {O : ℝ × ℝ → ℝ × ℝ}
    (hlu : l < u) (hAB : A < B) (hd : 0 < d) (ha : 2 * a ≤ d)
    (hS : IsOpen S) (hR : Icc l u ×ˢ Icc (-d) d ⊆ S)
    (hold : ∀ p ∈ S, ContDiffAt ℝ ∞ O p ∧ 0 < angularPartial O p ∧
      0 < jacobian (fderiv ℝ O p) ∧ (p.2 = 0 → O p = p))
    (hnew : ∀ p ∈ S, AngularCompressionOn a c η O p)
    (hl : ∀ t ∈ Icc (-d) d, (O (l, t)).1 < A)
    (hu : ∀ t ∈ Icc (-d) d, B < (O (u, t)).1)
    (hs : ∀ p ∈ Icc l u ×ˢ Icc (-d) d, (O p).1 = A ∨ (O p).1 = B → η p.1 = 0) :
    let N := angularCompressLift c (angularCutoffDepth a η) O
    let Q := Icc A B ×ˢ Icc (-d) d
    ∃ P : ℝ × ℝ → ℝ × ℝ,
      MapsTo P Q (Ioo l u ×ˢ Icc (-d) d) ∧
      (∀ q ∈ Q, ((O (P q)).1, (P q).2) = q) ∧
      (∀ p ∈ Icc l u ×ˢ Icc (-d) d, (O p).1 ∈ Icc A B → P ((O p).1, p.2) = p) ∧
      (∀ T ∈ ({O, N} : Set ((ℝ × ℝ) → ℝ × ℝ)),
        Topology.IsClosedEmbedding (fun q : Q ↦ T (P q.val)) ∧
          ∀ q ∈ Q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (T ∘ P) q) ∧
      (∀ q ∈ Q, q.1 = A ∨ q.1 = B ∨ q.2 = -d ∨ q.2 = d → N (P q) = O (P q)) ∧
      (∀ q ∈ Q, q.2 = 0 → P q = q ∧ O (P q) = q ∧ N (P q) = q) := by
  intro N Q
  have hn : ContDiffOn ℝ ∞ N S := fun p hp ↦ (hnew p hp).smooth.contDiffWithinAt
  have ho : ContDiffOn ℝ ∞ O S := fun p hp ↦ (hold p hp).1.contDiffWithinAt
  obtain ⟨V, P, hV, hQV, hmap, hcoords, hinv, _, hemb⟩ :=
    exists_straightened_rectangle_embeddings hS ho hn hlu (neg_lt_self hd) hAB hR hl hu
      (fun p hp ↦ ⟨(hold p (hR hp)).2.1, (hnew p (hR hp)).angular_pos⟩)
      (fun p hp ↦ ⟨(hold p (hR hp)).2.2.1, (hnew p (hR hp)).jacobian_pos⟩)
      (fun p hp h ↦ congrArg Prod.fst ((hnew p (hR hp)).agrees (Or.inl (hs p hp h))))
  have hP (q) (hq : q ∈ Q) : P q ∈ Icc l u ×ˢ Icc (-d) d := by
    exact ⟨⟨(hmap hq).1.1.le, (hmap hq).1.2.le⟩, (hmap hq).2⟩
  refine ⟨P, hmap, fun q hq ↦ hcoords q (hQV hq), hinv, ?_, ?_, ?_⟩
  · intro T hT
    have H := hemb T hT
    exact ⟨H.2.2.1, fun q hq ↦ local_of_jacobian hV H.1 (hQV hq) (H.2.1 q hq).2⟩
  · intro q hq h
    have H := hcoords q (hQV hq)
    have hx := congrArg Prod.fst H
    have ht := congrArg Prod.snd H
    change (O (P q)).1 = q.1 at hx
    change (P q).2 = q.2 at ht
    apply (hnew _ (hR (hP q hq))).agrees
    rcases h with h | h | h | h
    · exact Or.inl (hs _ (hP q hq) (Or.inl (hx.trans h)))
    · exact Or.inl (hs _ (hP q hq) (Or.inr (hx.trans h)))
    · exact Or.inr (by simpa [ht, h, abs_of_pos hd] using ha)
    · exact Or.inr (by simpa [ht, h, abs_of_pos hd] using ha)
  · intro q hq ht
    have H := hcoords q (hQV hq)
    have hd₀ : (P q).2 = 0 := (congrArg Prod.snd H).trans ht
    have hO := (hold _ (hR (hP q hq))).2.2.2 hd₀
    rw [hO] at H
    exact ⟨H, hO.trans H, ((hnew _ (hR (hP q hq))).fixed hd₀).trans H⟩

end ExoticS4.KnotBar.SignedDepth

namespace ExoticS4.KnotBar.SignedDepth

/-- Existence of a horizontal inverse preserving signed depth for one branch,
with the original and compressed embeddings agreeing on all four sides and
fixing the interval at depth zero (Paper X, §2.4, lines 860–875). -/
def HasStraightRimBranch (l u A B d a c : ℝ) (η : ℝ → ℝ) (O : ℝ × ℝ → ℝ × ℝ) : Prop :=
    let N := angularCompressLift c (angularCutoffDepth a η) O
    let Q := Icc A B ×ˢ Icc (-d) d
    ∃ P : ℝ × ℝ → ℝ × ℝ,
      MapsTo P Q (Ioo l u ×ˢ Icc (-d) d) ∧
      (∀ q ∈ Q, ((O (P q)).1, (P q).2) = q) ∧
      (∀ p ∈ Icc l u ×ˢ Icc (-d) d, (O p).1 ∈ Icc A B → P ((O p).1, p.2) = p) ∧
      (∀ T ∈ ({O, N} : Set ((ℝ × ℝ) → ℝ × ℝ)),
        Topology.IsClosedEmbedding (fun q : Q ↦ T (P q.val)) ∧
          ∀ q ∈ Q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (T ∘ P) q) ∧
      (∀ q ∈ Q, q.1 = A ∨ q.1 = B ∨ q.2 = -d ∨ q.2 = d → N (P q) = O (P q)) ∧
      (∀ q ∈ Q, q.2 = 0 → P q = q ∧ O (P q) = q ∧ N (P q) = q)

end ExoticS4.KnotBar.SignedDepth

open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open SignedDepth StandardMarking BarAtlas

/-- Given a locally diffeomorphic wall parametrization injective on the angular
interval at depth zero and an end transition continuous there and fixing that
interval, there is an open partial homeomorphism agreeing with the wall
parametrization whose source contains a thin strip and its image under the end
transition (Paper X, §2.4, lines 860–875). -/
private theorem rimPatch_common_chart {l u r : ℝ} (hlu : l ≤ u) (hr : 0 < r)
    {S : Set ℝ} (hS : IsOpen S) (hCS : Icc l u ⊆ S)
    {B : ℝ × ℝ → planarPants} {F : ℝ × ℝ → ℝ × ℝ}
    (hB : ∀ v ∈ S ×ˢ Ioo (-r) r, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v)
    (hF : ∀ x ∈ Icc l u, ContinuousAt F (x, 0)) (hfix : ∀ x ∈ Icc l u, F (x, 0) = (x, 0))
    (hI : InjOn B (Icc l u ×ˢ ({0} : Set ℝ))) :
    ∃ (J : OpenPartialHomeomorph (ℝ × ℝ) planarPants) (g : ℝ), 0 < g ∧
      (∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v) ∧
      ∀ v ∈ Icc l u ×ˢ Icc (-g) g, v ∈ J.source ∧ F v ∈ J.source := by
  let C := Icc l u ×ˢ ({0} : Set ℝ)
  let D := S ×ˢ Ioo (-r) r
  have hCD : C ⊆ D := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 0 := ht
    exact ⟨hCS hx, neg_lt_zero.mpr hr, hr⟩
  have hloc (v) (hv : v ∈ C) := hB v (hCD hv)
  obtain ⟨U, hU, hCU, hIU⟩ := hI.exists_isOpen_superset (isCompact_Icc.prod isCompact_singleton)
    (fun v hv ↦ (hloc v hv).contMDiffAt.continuousAt) (fun v hv ↦ by
      let L := hloc v hv
      refine ⟨L.localInverse.target,
        L.localInverse.open_target.mem_nhds L.localInverse_mem_target, ?_⟩
      intro x hx y hy he
      exact (L.localInverse_left_inv hx).symm.trans
        ((congrArg L.localInverse he).trans (L.localInverse_left_inv hy)))
  let Ω : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U ∩ D, hU.inter (hS.prod isOpen_Ioo)⟩
  have hCΩ : C ⊆ Ω := subset_inter hCU hCD
  have : Nonempty Ω := ⟨⟨(l, 0), hCΩ ⟨⟨le_rfl, hlu⟩, rfl⟩⟩⟩
  let f (v : Ω) := B v.val
  have hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f := fun v ↦
    (isLocalDiffeomorph_subtype_val («I» := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) v).comp
      (hg := hB v.val v.property.2)
  have he := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hf.contMDiff.continuous
    (show Function.Injective f from fun v w h ↦ Subtype.ext (hIU v.property.1 w.property.1 h))
    hf.isOpenMap
  let ι := Ω.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : Ω → ℝ × ℝ)
  let E := he.toOpenPartialHomeomorph f
  let J := ι.symm.trans E
  have hi : ι.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hE : E.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hΩJ (v : Ω) : v.val ∈ J.source := by
    change v.val ∈ ι.symm.source ∧ ι.symm v.val ∈ E.source
    exact ⟨ι.map_source (hi ▸ mem_univ v), hE ▸ mem_univ _⟩
  have hline : C ⊆ interior (J.source ∩ F ⁻¹' J.source) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain rfl : t = 0 := ht
    have H := hΩJ ⟨(x, 0), hCΩ ⟨hx, rfl⟩⟩
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (J.open_source.mem_nhds H)
      ((hF x hx).preimage_mem_nhds (J.open_source.mem_nhds ((hfix x hx).symm ▸ H))))
  obtain ⟨_, V, _, hV, hCV, h₀V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton isOpen_interior hline
  obtain ⟨g, hg, hball⟩ := Metric.isOpen_iff.mp hV 0 (h₀V rfl)
  refine ⟨J, g / 2, half_pos hg, ?_, ?_⟩
  · intro v hv
    have hι : v ∈ ι.symm.source := hv.1
    have heq : (ι.symm v).val = v := ι.right_inv hι
    change f (ι.symm v) = B v ∧ _
    exact ⟨congrArg B heq, heq ▸ hB _ (ι.symm v).property.2⟩
  · intro v hv
    apply interior_subset (hUV ⟨hCV hv.1, hball ?_⟩)
    simpa [Real.dist_eq] using (abs_le.mpr hv.2).trans_lt (half_lt_self hg)

/-- Given a regular rim interval and an angular cutoff, the end face and wall admit
straightened embeddings of a common rectangle at every rounding time.
The branches, angular sides, depth rescaling coefficient, and open partial homeomorphism can be
chosen once for all sufficiently small positive widths.
The original and compressed maps have positive Jacobians on a neighborhood
of the closed strip. The angular cutoff vanishes on the preimages of uniform
neighborhoods of both angular sides, and the original signed formulas hold on
an open neighborhood of the closed strip. Both compressed maps agree with
the same linear depth rescaling on the inner rectangle. When the lifted angle
parametrizes the rim interval injectively, both original branches factor
through a single open partial homeomorphism
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_rimPatch_straight_branches_for_small_widths
    (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hreg : ∀ θ ∈ Icc l u,
      if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A Z D c : ℝ),
      l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < D ∧ D < R ∧ 0 < c ∧
      (InjOn Circle.exp (Icc l u) →
        ∃ J : OpenPartialHomeomorph (ℝ × ℝ) planarPants,
          (∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v) ∧
          ∀ v ∈ Icc l u ×ˢ Icc (-D) D, v ∈ J.source ∧ F v ∈ J.source) ∧
      ∀ d : ℝ, 0 < d → d ≤ D →
        (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)), HasStraightRimBranch l u A Z d (d / 4) c η T) ∧
        (∃ X : Set (ℝ × ℝ), IsOpen X ∧ Icc l u ×ˢ Icc (-d) d ⊆ X ∧
          ∀ v ∈ X, ∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
            ContDiffAt ℝ ∞ T v ∧ 0 < jacobian (fderiv ℝ T v) ∧
            AngularCompressionOn (d / 4) c η T v) ∧
        (∀ v ∈ Icc l u ×ˢ Icc (-d) d,
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v ∧
          (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
            AngularCompressionOn (d / 4) c η T v ∧ ((T v).2 < 0 ↔ v.2 < 0) ∧
            (0 < (T v).2 ↔ 0 < v.2) ∧ (v.1 ∈ Icc L U → (T v).1 ∈ Ioo A Z) ∧
            (v.1 ∈ Icc L U → |v.2| ≤ d / 4 →
              angularCompressLift c (angularCutoffDepth (d / 4) η) T v = (v.1, c * v.2))) ∧
          ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
            q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
            (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
            (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v)) ∧
        (∃ ε > 0, ∀ v ∈ Icc l u ×ˢ Icc (-d) d, ∀ T ∈ ({F, id} : Set _),
          |(T v).1 - A| < ε ∨ |(T v).1 - Z| < ε → η v.1 = 0) ∧
        ∃ Y : Set (ℝ × ℝ), IsOpen Y ∧ Icc l u ×ˢ Icc (-d) d ⊆ Y ∧
          ∀ v ∈ Y, ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
            q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
            (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
            (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) := by
  obtain ⟨B, F, S, r, m, hS, hCS, hr, hrR, hm, _, hdata⟩ :=
    exists_uniform_roundedRim_coordinates p hp e b n s E h₀ h₁ _ isCompact_Icc hreg hR
  let c := min m 1 / 2
  have hc : 0 < c := half_pos (lt_min hm zero_lt_one)
  have hc' : c < min m 1 := half_lt_self (lt_min hm zero_lt_one)
  have hzero (x : ℝ) (hx : x ∈ S) : (x, (0 : ℝ)) ∈ S ×ˢ Ioo (-r) r := ⟨hx, neg_lt_zero.mpr hr, hr⟩
  have hf (x : ℝ) (hx : x ∈ S) := (hdata _ (hzero x hx)).2.2.2.1 rfl
  obtain ⟨V, k, hV, hCV, hVS, hk, hkr, hF⟩ := exists_rimPatch_common_derivative_bounds
    isCompact_Icc hS hCS hr hc (T := F) (fun v hv ↦ (hdata v hv).2.1) hf
    (fun x hx ↦ (hc'.trans_le (min_le_left ..)).trans (hdata _ (hzero x (hCS hx))).2.2.1) hη hηv
  obtain ⟨W, j, hW, hCW, _, hj, _, hI⟩ := exists_rimPatch_common_derivative_bounds
    isCompact_Icc hS hCS hr hc (T := id)
    (fun v _ ↦ (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞).isLocalDiffeomorph v)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by
      change c < deriv (fun d : ℝ ↦ d) 0
      rw [deriv_id'']; exact hc'.trans_le (min_le_right ..)) hη hηv
  obtain ⟨A, Z, g, ε, hlA, hAL, hUZ, hZu, hg, hε, hgraph⟩ :=
    exists_rimPatch_sides_with_cutoff_neighborhoods hl hLU hu hzl hzu
      (F := F) (fun x hx ↦ (hdata _ (hzero x (hCS hx))).2.1.contMDiffAt.continuousAt)
      (fun x hx ↦ hf x (hCS hx))
  have hpartial : ∃ g' : ℝ, 0 < g' ∧ (InjOn Circle.exp (Icc l u) →
        ∃ J : OpenPartialHomeomorph (ℝ × ℝ) planarPants,
          (∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v) ∧
          ∀ v ∈ Icc l u ×ˢ Icc (-g') g', v ∈ J.source ∧ F v ∈ J.source) := by
    by_cases hInj : InjOn Circle.exp (Icc l u)
    · have hBI : InjOn B (Icc l u ×ˢ ({0} : Set ℝ)) := by
        rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, t'⟩ ⟨hy, ht'⟩ he
        obtain rfl : t = 0 := ht
        obtain rfl : t' = 0 := ht'
        obtain ⟨q, hq, hs, _, hqB⟩ := (hdata _ (hzero x (hCS hx))).2.2.2.2
        obtain ⟨w, hw, hwS, _, hwB⟩ := (hdata _ (hzero y (hCS hy))).2.2.2.2
        have hqw := (fullOuterSeamPantsReplacement p hp e b n s E).injOn hs hwS
          ((hqB le_rfl).trans (he.trans (hwB le_rfl).symm))
        have hxy := congrArg Prod.fst (hq.symm.trans ((congrArg Subtype.val hqw).trans hw))
        exact Prod.ext (hInj hx hy hxy) rfl
      obtain ⟨J, g', hg', hJ, himg⟩ := rimPatch_common_chart (hl.le.trans (hLU.trans hu.le))
        hr hS hCS (fun v hv ↦ (hdata v hv).1)
        (fun x hx ↦ (hdata _ (hzero x (hCS hx))).2.1.contMDiffAt.continuousAt)
        (fun x hx ↦ hf x (hCS hx)) hBI
      exact ⟨g', hg', fun _ ↦ ⟨J, hJ, himg⟩⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hInj h)⟩
  obtain ⟨g', hg', hJ⟩ := hpartial
  let D := min (min g g') (min k j) / 2
  have hmin : 0 < min (min g g') (min k j) := lt_min (lt_min hg hg') (lt_min hk hj)
  have hD : 0 < D := half_pos hmin
  have hDmin : D < min (min g g') (min k j) := half_lt_self hmin
  have hDR : D < R :=
    (hDmin.trans_le ((min_le_right ..).trans (min_le_left k j))).trans (hkr.trans hrR)
  refine ⟨B, F, A, Z, D, c, hlA, hAL, hUZ, hZu, hD, hDR, hc, ?_, ?_⟩
  · intro hInj
    obtain ⟨J, hJ, himg⟩ := hJ hInj
    have hDg' := hDmin.trans_le ((min_le_left ..).trans (min_le_right g g'))
    exact ⟨J, hJ, fun v hv ↦ himg v ⟨hv.1, abs_le.mp ((abs_le.mpr hv.2).trans hDg'.le)⟩⟩
  intro d hd hdD
  have hdg := hdD.trans_lt hDmin
  have hdk := hdg.trans_le ((min_le_right ..).trans (min_le_left k j))
  have hdj := hdg.trans_le ((min_le_right ..).trans (min_le_right k j))
  have hdd := hdg.trans_le ((min_le_left ..).trans (min_le_left g g'))
  have ha : 0 < d / 4 := by positivity
  let X := (V ∩ W) ×ˢ Ioo (-min k j) (min k j)
  have hX : IsOpen X := (hV.inter hW).prod isOpen_Ioo
  have hRX : Icc l u ×ˢ Icc (-d) d ⊆ X := fun v hv ↦
    ⟨⟨hCV hv.1, hCW hv.1⟩, abs_lt.mp ((abs_le.mpr hv.2).trans_lt (lt_min hdk hdj))⟩
  have hb (T : ℝ × ℝ → ℝ × ℝ) (hT : T ∈ ({F, id} : Set _)) (v) (hv : v ∈ X) :
      AngularCompressionOn (d / 4) c η T v ∧ ContDiffAt ℝ ∞ T v ∧ 0 < angularPartial T v ∧
      0 < jacobian (fderiv ℝ T v) ∧ (v.2 = 0 → T v = v) ∧
      ((T v).2 < 0 ↔ v.2 < 0) ∧ (0 < (T v).2 ↔ 0 < v.2) := by
    rcases hT with h | h
    · obtain rfl : T = F := h
      exact hF _ ha v ⟨hv.1.1, abs_lt.mp ((abs_lt.mpr hv.2).trans_le (min_le_left ..))⟩
    · obtain rfl : T = id := h
      exact hI _ ha v ⟨hv.1.2, abs_lt.mp ((abs_lt.mpr hv.2).trans_le (min_le_right ..))⟩
  have hG (t) (ht : t ∈ Icc (-d) d) := hgraph t ((abs_le.mpr ht).trans hdd.le)
  have hAZ : A < Z := hAL.trans (hLU.trans_lt hUZ)
  have hside (v) (hv : v ∈ Icc l u ×ˢ Icc (-d) d) (T)
      (hT : T ∈ ({F, id} : Set _)) (hvside : (T v).1 = A ∨ (T v).1 = Z) : η v.1 = 0 := by
    apply (hG v.2 hv.2).2.2.1 v.1 hv.1 T hT
    rcases hvside with h | h
    · exact Or.inl (by simpa [h] using hε)
    · exact Or.inr (by simpa [h] using hε)
  have hY : Icc l u ×ˢ Icc (-d) d ⊆ S ×ˢ Ioo (-r) r := fun v hv ↦
    ⟨hCS hv.1, abs_lt.mp ((abs_le.mpr hv.2).trans_lt (hdk.trans hkr))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    apply exists_rimPatch_straight_branch (hl.trans (hLU.trans_lt hu)) hAZ hd (by linarith) hX hRX
      (fun v hv ↦ ⟨(hb T hT v hv).2.1, (hb T hT v hv).2.2.1,
        (hb T hT v hv).2.2.2.1, (hb T hT v hv).2.2.2.2.1⟩) (fun v hv ↦ (hb T hT v hv).1)
    · intro t ht
      rcases hT with h | h
      · obtain rfl : T = F := h; exact (hG t ht).1
      · obtain rfl : T = id := h; exact hlA
    · intro t ht
      rcases hT with h | h
      · obtain rfl : T = F := h; exact (hG t ht).2.1
      · obtain rfl : T = id := h; exact hZu
    · exact fun v hv h ↦ hside v hv T hT h
  · refine ⟨X, hX, hRX, ?_⟩
    intro v hv T hT
    have H := hb T hT v hv
    exact ⟨H.2.1, H.2.2.2.1, H.1⟩
  · intro v hv
    have H := hdata v (hY hv)
    refine ⟨H.1, ?_, H.2.2.2.2⟩
    intro T hT
    have J := hb T hT v (hRX hv)
    refine ⟨J.1, J.2.2.2.2.2.1, J.2.2.2.2.2.2, ?_, fun hx ↦ J.1.affine (hcore _ hx)⟩
    intro hx
    rcases hT with h | h
    · obtain rfl : T = F := h; exact (hG _ hv.2).2.2.2 _ hx
    · obtain rfl : T = id := h; exact ⟨hAL.trans_le hx.1, hx.2.trans_lt hUZ⟩
  · exact ⟨ε, hε, fun v hv T hT ↦ (hG v.2 hv.2).2.2.1 v.1 hv.1 T hT⟩
  · exact ⟨S ×ˢ Ioo (-r) r, hS.prod isOpen_Ioo, hY, fun v hv ↦ (hdata v hv).2.2.2.2⟩

/-- Given a regular rim interval and an angular cutoff, the end face and wall admit
straightened embeddings of a common rectangle at every rounding time.
The original and compressed maps have positive Jacobians on a neighborhood
of the closed strip. The angular cutoff vanishes on the preimages of uniform
neighborhoods of both angular sides, and the original signed formulas hold on
an open neighborhood of the closed strip. Both compressed maps agree with
the same linear depth rescaling on the inner rectangle. When the lifted angle
parametrizes the rim interval injectively, both original branches factor
through a single open partial homeomorphism
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_actual_rimPatch_straight_branches_with_edge_neighborhoods
    (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hreg : ∀ θ ∈ Icc l u,
      if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A Z d c : ℝ),
      l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧ 0 < c ∧
      (InjOn Circle.exp (Icc l u) →
        ∃ J : OpenPartialHomeomorph (ℝ × ℝ) planarPants,
          (∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v) ∧
          ∀ v ∈ Icc l u ×ˢ Icc (-d) d, v ∈ J.source ∧ F v ∈ J.source) ∧
      (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)), HasStraightRimBranch l u A Z d (d / 4) c η T) ∧
      (∃ X : Set (ℝ × ℝ), IsOpen X ∧ Icc l u ×ˢ Icc (-d) d ⊆ X ∧
        ∀ v ∈ X, ∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
          ContDiffAt ℝ ∞ T v ∧ 0 < jacobian (fderiv ℝ T v) ∧
          AngularCompressionOn (d / 4) c η T v) ∧
      (∀ v ∈ Icc l u ×ˢ Icc (-d) d,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v ∧
        (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
          AngularCompressionOn (d / 4) c η T v ∧ ((T v).2 < 0 ↔ v.2 < 0) ∧
          (0 < (T v).2 ↔ 0 < v.2) ∧ (v.1 ∈ Icc L U → (T v).1 ∈ Ioo A Z) ∧
          (v.1 ∈ Icc L U → |v.2| ≤ d / 4 →
            angularCompressLift c (angularCutoffDepth (d / 4) η) T v = (v.1, c * v.2))) ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v)) ∧
      (∃ ε > 0, ∀ v ∈ Icc l u ×ˢ Icc (-d) d, ∀ T ∈ ({F, id} : Set _),
        |(T v).1 - A| < ε ∨ |(T v).1 - Z| < ε → η v.1 = 0) ∧
      ∃ Y : Set (ℝ × ℝ), IsOpen Y ∧ Icc l u ×ˢ Icc (-d) d ⊆ Y ∧
        ∀ v ∈ Y, ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) := by
  obtain ⟨B, F, A, Z, D, c, hlA, hAL, hUZ, hZu, hD, hDR, hc, hchart, hwidth⟩ :=
    exists_actual_rimPatch_straight_branches_for_small_widths
      p hp e b n s E h₀ h₁ hl hLU hu hreg hη hηv hzl hzu hcore hR
  exact ⟨B, F, A, Z, D, c, hlA, hAL, hUZ, hZu, hD, hDR, hc, hchart, hwidth D hD le_rfl⟩

/-- Given nested angular intervals in a regular outer rim arc, a smooth cutoff
with values in `[0, 1]` that is zero near the outer endpoints and one on the
inner interval, and a positive depth bound, the end face and wall admit
straightened embeddings of a common rectangle at the supplied rounding time.
On the inner rectangle both compressed maps equal the same linear signed-depth
rescaling. If `Circle.exp` is injective on the outer interval, both original
branches factor through a single open partial homeomorphism
(Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_actual_rimPatch_straight_branches_chart (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hreg : ∀ θ ∈ Icc l u,
      if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A Z d c : ℝ),
      l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧ 0 < c ∧
      (InjOn Circle.exp (Icc l u) →
        ∃ J : OpenPartialHomeomorph (ℝ × ℝ) planarPants,
          (∀ v ∈ J.source, J v = B v ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v) ∧
          ∀ v ∈ Icc l u ×ˢ Icc (-d) d, v ∈ J.source ∧ F v ∈ J.source) ∧
      (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)), HasStraightRimBranch l u A Z d (d / 4) c η T) ∧
      ∀ v ∈ Icc l u ×ˢ Icc (-d) d,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v ∧
        (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
          AngularCompressionOn (d / 4) c η T v ∧ ((T v).2 < 0 ↔ v.2 < 0) ∧
          (0 < (T v).2 ↔ 0 < v.2) ∧ (v.1 ∈ Icc L U → (T v).1 ∈ Ioo A Z) ∧
          (v.1 ∈ Icc L U → |v.2| ≤ d / 4 →
            angularCompressLift c (angularCutoffDepth (d / 4) η) T v = (v.1, c * v.2))) ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) := by
  obtain ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, hJ, hstraight, _, hdata, _, _⟩ :=
    exists_actual_rimPatch_straight_branches_with_edge_neighborhoods p hp e b n s E h₀ h₁
      hl hLU hu hreg hη hηv hzl hzu hcore hR
  exact ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, hJ, hstraight, hdata⟩

/-- Given nested angular intervals in a regular outer rim arc, a smooth cutoff
with values in `[0, 1]` that is zero near the outer endpoints and one on the
inner interval, and a positive depth bound, the end face and wall admit
straightened embeddings of a common rectangle at the supplied rounding time.
Both compressed maps equal the same linear signed-depth rescaling on the inner
rectangle (Paper X, §2.2, lines 649–656 and §2.4, lines 860–875). -/
theorem exists_actual_rimPatch_straight_branches (p : ℕ) (hp : Odd p) (e b : Bool) (n : ℤ)
    (s : I) (E : ℂ ≃ₘ[ℝ] ℂ) (h₀ : E 0 = 0) (h₁ : E 1 = 1)
    {l L U u : ℝ} (hl : l < L) (hLU : L ≤ U) (hu : U < u)
    (hreg : ∀ θ ∈ Icc l u,
      if b then 1 / 4 < (Circle.exp θ : ℂ).re else (Circle.exp θ : ℂ).re < 1 / 4)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηv : ∀ x, η x ∈ Icc 0 1)
    (hzl : ∀ᶠ x in 𝓝 l, η x = 0) (hzu : ∀ᶠ x in 𝓝 u, η x = 0)
    (hcore : ∀ x ∈ Icc L U, η x = 1) {R : ℝ} (hR : 0 < R) :
    ∃ (B : ℝ × ℝ → planarPants) (F : ℝ × ℝ → ℝ × ℝ) (A Z d c : ℝ),
      l < A ∧ A < L ∧ U < Z ∧ Z < u ∧ 0 < d ∧ d < R ∧ 0 < c ∧
      (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)), HasStraightRimBranch l u A Z d (d / 4) c η T) ∧
      ∀ v ∈ Icc l u ×ˢ Icc (-d) d,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B v ∧
        (∀ T ∈ ({F, id} : Set ((ℝ × ℝ) → ℝ × ℝ)),
          AngularCompressionOn (d / 4) c η T v ∧ ((T v).2 < 0 ↔ v.2 < 0) ∧
          (0 < (T v).2 ↔ 0 < v.2) ∧ (v.1 ∈ Icc L U → (T v).1 ∈ Ioo A Z) ∧
          (v.1 ∈ Icc L U → |v.2| ≤ d / 4 →
            angularCompressLift c (angularCutoffDepth (d / 4) η) T v = (v.1, c * v.2))) ∧
        ∃ q : fullOuterSeamDomain, q.val = (Circle.exp v.1, v.2) ∧
          q ∈ (fullOuterSeamPantsReplacement p hp e b n s E).source ∧
          (v.2 ≤ 0 → fullOuterSeamPantsReplacement p hp e b n s E q = B (F v)) ∧
          (0 ≤ v.2 → fullOuterSeamPantsReplacement p hp e b n s E q = B v) := by
  obtain ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, _, hb, hr⟩ :=
    exists_actual_rimPatch_straight_branches_chart p hp e b n s E h₀ h₁
      hl hLU hu hreg hη hηv hzl hzu hcore hR
  exact ⟨B, F, A, Z, d, c, hlA, hAL, hUZ, hZu, hd, hdR, hc, hb, hr⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
