/-
Paper X, Part I, Section 2: the knot-bar spheres `X(K₀, K₁)`.
-/
module

public import ExoticS4.Lib.Interfaces.HomotopySphere
public import ExoticS4.Lib.Gluing.Theory
public import ExoticS4.Lib.Algebra.Trace
public import ExoticS4.Paper.Manifold.BarHeegaard

/-!
# The knot-bar spheres (paper X, Section 2)

`X = O ∪_Y Z = W ∪ (four caps T² × D²)` (X l.457-462, 711-715). `O` is a filled bundle of
four-holed spheres over a pair of pants (l.467-523); `Y = ∂O` consists of eight Seifert seams
meeting in eleven slot tori; `Z` consists of four bars on the seam pairs `03, 12, 45, 67` and
four polygon caps (l.610-715).

`KnotBarSphere` is the structure parameter for this geometry. Blueprint nodes I.1-I.12.

**Interface warning.** The structure records the closed manifold, the cut along `Y`, the four
caps, the three marked handle bars on the positive side of the cut, and the conclusions of
Theorem 2.2 and Proposition 2.3. The seam, slot and satellite descriptions still require their
respective geometric comparisons. The group theory of Lemma 2.1, Theorem 2.2 and Proposition 2.3
is formalized in
`ExoticS4/Topology/` by another agent; the fields `exterior_free`, `simplyConnected`, `euler`
are where those results connect.
-/

@[expose] public section

namespace ExoticS4

open Set Topology
open scoped Manifold ContDiff

/-- Node I.2, Table 1 (X l.580-595): the relative Euler numbers `e_i` of the eight seams. -/
def seamEuler : Fin 8 → ℤ := ![3, 1, 1, 1, 2, 1, 1, 2]

/-- Node I.3 (X l.610-656): the seam pairs carrying the four bars `03, 12, 45, 67`. -/
def barSeams : Fin 4 → Fin 8 × Fin 8 := ![(0, 3), (1, 2), (4, 5), (6, 7)]

/-- Node I.3, Table 2 (X l.640-656): the sum of the two match twists on each bar. -/
def barTwistSum : Fin 4 → ℤ := ![4, 2, 3, 3]

/-- Nodes I.2/I.3 (blueprint 4.1 item 2): on each bar the twists add up to the sum of the
Euler numbers of its two seams. -/
theorem barTwistSum_eq (b : Fin 4) :
    barTwistSum b = seamEuler (barSeams b).1 + seamEuler (barSeams b).2 := by
  fin_cases b <;> rfl

/-- **Node I.10** (X l.857-888, formula (2.6)): the fundamental groups of the three handle bars
`S¹ × H` (index `0`: bar `03` with `H = H(K₀)`; `1`: bar `12` with `H = H(K₁)`; `2`: the
product bar `45`, `H = Σ_{1,1} × I`), with their two self circles, external circle and, on a
knot bar, the meridian `μ = a b` and longitude of the knot.

The fields `piece`, `incl` record the *constituents* of each bar (X l.1146-1152 and
l.1436-1441). For a knot bar, `π₁ H(K) = F(a, b) *_{ab = μ} π₁ E(K)` and `E(K(p))` is the union
of the link exterior `E(L)` and the companion exterior `E(T(2, p))` (X l.926-963), so there are
three vertex groups: `piece i 0` the free pair `F(a, b)`, `piece i 1` the link group and
`piece i 2` the companion group. For the product bar `45` the only constituent is the
handlebody itself: `incl 2 0` is surjective (the other two pieces are unused there). The
constituents generate `π₁ H`, the two self circles lie in the free pair, and the meridian and
preferred longitude of the knot lie in the link group ("Its meridian and preferred longitude
are represented by those of `D(0)` on the link side", X l.960-961).
The other gluing meridian is `gluingMeridian i = λ_J = μ_T` (X l.956-958, 1015-1027);
it lies in both the link and companion images and differs from the preferred longitude
`long i` of the satellite knot. -/
structure BarGroups where
  /-- `π₁ H` for the three handle bars. -/
  H : Fin 3 → Type
  [grp : ∀ i, Group (H i)]
  /-- The first self circle (on seams `0`, `1`, `4`). -/
  selfA : ∀ i, H i
  /-- The second self circle (on seams `3`, `2`, `5`). -/
  selfB : ∀ i, H i
  /-- The external circle. -/
  ext : ∀ i, H i
  /-- The longitude of the knot (for `i = 0, 1`). -/
  long : ∀ i, H i
  long_comm : ∀ i, Commute (long i) (selfA i * selfB i)
  /-- The constituent (vertex) groups of each bar: `0` the free pair, `1` the link group,
  `2` the companion group. -/
  piece : Fin 3 → Fin 3 → Type
  [pieceGrp : ∀ i j, Group (piece i j)]
  /-- The maps of the constituent groups to `π₁ H`. -/
  incl : ∀ i j, piece i j →* H i
  generated : ∀ i, ⨆ j, (incl i j).range = ⊤
  self_mem : ∀ i, selfA i ∈ (incl i 0).range ∧ selfB i ∈ (incl i 0).range
  meridian_mem : ∀ i, i ≠ 2 → selfA i * selfB i ∈ (incl i 1).range
  long_mem : ∀ i, i ≠ 2 → long i ∈ (incl i 1).range
  /-- The link-companion gluing meridian `W = λ_J = μ_T` on each knot bar
  (X l.956-958, 1015-1027). There is no such gluing on product bar `45`. -/
  gluingMeridian : ∀ i : Fin 2, H i.castSucc
  /-- The common peripheral word belongs to both constituent images. -/
  gluingMeridian_mem : ∀ i : Fin 2,
    gluingMeridian i ∈ (incl i.castSucc 1).range ∧
      gluingMeridian i ∈ (incl i.castSucc 2).range
  /-- On the product bar `45` the single constituent is the handlebody group itself. -/
  handle_surjective : Function.Surjective (incl 2 0)
  /-- "The self circles normally generate `π₁ H`" (hypothesis of Theorem 2.2, X l.816-818). -/
  normallyGenerated : ∀ i, Subgroup.normalClosure {selfA i, selfB i} = ⊤

attribute [instance] BarGroups.grp BarGroups.pieceGrp

/-- **Node I.10**, group theory (X l.880-888): in `F(a, b) *_{ab = μ} π₁ E(K)` the two free
generators normally generate, because the meridian normally generates the knot group.
`ExoticS4.Pi1.normalClosure_selfCircles` is the same statement with the two generators given by
a homomorphism from `FreeGroup (Fin 2)`. -/
theorem normalClosure_eq_top_of_amalgam {G P : Type} [Group G] [Group P] (μ : G)
    (hμ : Subgroup.normalClosure {μ} = ⊤) (a b : P) (ψ : G →* P) (hab : a * b = ψ μ)
    (hgen : Subgroup.closure ({a, b} ∪ Set.range ψ) = ⊤) :
    Subgroup.normalClosure {a, b} = ⊤ := by
  have ha : a ∈ Subgroup.normalClosure {a, b} := Subgroup.subset_normalClosure (by simp)
  have hb : b ∈ Subgroup.normalClosure {a, b} := Subgroup.subset_normalClosure (by simp)
  have hψ : Subgroup.normalClosure {μ} ≤ (Subgroup.normalClosure {a, b}).comap ψ := by
    refine Subgroup.normalClosure_le_normal fun x hx => ?_
    rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, Subgroup.mem_comap, ← hab]
    exact mul_mem ha hb
  rw [hμ] at hψ
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro x (hx | ⟨g, rfl⟩)
  · rcases hx with rfl | rfl
    exacts [ha, hb]
  · exact hψ (Subgroup.mem_top g)

/-- The three marked circles of the actual bar factor read in its presented group
(X l.649–656, 857–883). The basing paths and orientations belong to the marked factor. -/
structure MarkedBarSpace (B : BarGroups) (i : Fin 3) where
  /-- The actual open factor with its collared genus-two boundary. -/
  space : KnotBar.CollaredGenusTwoEnd
  /-- The based comparison with the presented bar group in path order. -/
  groupEquiv : KnotBar.PathGroup space.carrier space.basepoint ≃* B.H i
  selfA_eq : groupEquiv (space.cuffClass 0) = B.selfA i
  selfB_eq : groupEquiv (space.cuffClass 1) = B.selfB i
  external_eq : groupEquiv (space.cuffClass 2) = B.ext i

/-- The product of the marked three-dimensional factor with the actual bar circle, placed in
`X` with its compact part on the bar side of the cut (X l.624–656). -/
structure PlacedHandleBar {X : ClosedSmooth4} (cut : Cut X) (B : BarGroups) (i : Fin 3) where
  /-- The bar factor and its based peripheral marking. -/
  marked : MarkedBarSpace B i
  /-- The placement of the product into the four-manifold. -/
  place : C(Circle × marked.space.carrier, X)
  place_embedding : IsOpenEmbedding place
  place_smooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) ∞ place
  place_immersive : ∀ p,
    Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ × ℝ)) (𝓡 4) place p)
  closedPiece_nonneg : ∀ z p, p ∈ marked.space.closedPiece → 0 ≤ cut.f (place (z, p))
  interior_pos : ∀ z p, p ∈ interior marked.space.closedPiece → 0 < cut.f (place (z, p))

/-- **The knot-bar sphere** `X(K(p₁), K(p₂))` (nodes I.1-I.12; X Section 2 and l.926-963).

* `X`, `o`: the closed oriented smooth four-manifold (node I.5; X l.457-462, 711-715).
* `cutY`: the cut along `Y = ∂O`, with `O = {f ≤ 0}` and `Z = {f ≥ 0}` (nodes I.1, I.5).
* `cap j`: the cap `T² × D²` on polygon `j` (node I.4; X l.658-715), on the `Z` side.
* `bars`: the bar groups (node I.10) for the knots `K(p₁)`, `K(p₂)` (node I.12; X l.926-963).
* `placedBar`: the marked bar factors placed in `X` on the bar side of the cut (X l.624–656).
* `exterior_free`: **Theorem 2.2** (nodes I.6-I.9; X l.816-856): `π₁` of the exterior `W` of
  the caps is free of rank four (on the polygon meridians).
* `simplyConnected`, `euler`: **Proposition 2.3** (node I.11; X l.889-907) and node I.4
  (`χ(W) = χ(X) = 2`, X l.705-715). -/
structure KnotBarSphere (p₁ p₂ : ℕ) where
  /-- The closed four-manifold. -/
  X : ClosedSmooth4
  /-- Its orientation. -/
  o : X.Orientation
  /-- The cut along `Y`. -/
  cutY : Cut X
  /-- The four polygon caps. -/
  cap : Fin 4 → TorusCap X
  cap_pos : ∀ j p, 0 < cutY.f ((cap j).ι p)
  cap_disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (cap i).ι) (Set.range (cap j).ι)
  /-- The groups of the three handle bars. -/
  bars : BarGroups
  /-- The marked bar factors and the placement of their products with `S¹`. -/
  placedBar : ∀ i, PlacedHandleBar cutY bars i
  /-- The companion of `K(p)` is the torus knot `T(2, p)` (node I.12; X l.951-957: "replace a
  neighborhood of `J` by the exterior of `T = T(2, p)`"): the companion constituents of the two
  knot bars are the groups `⟨a, b | a² = b^p⟩` of `T(2, p₁)` and `T(2, p₂)`. This is where the
  parameters `p₁`, `p₂` enter the structure. -/
  companion₁ : Nonempty (bars.piece 0 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₁)⁻¹} : Set (FreeGroup (Fin 2))))
  companion₂ : Nonempty (bars.piece 1 2 ≃* PresentedGroup
    ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p₂)⁻¹} : Set (FreeGroup (Fin 2))))
  exterior_free : ∀ w : ↥(⋃ j, (cap j).ι '' {p | ‖p.2‖ ≤ 1})ᶜ,
    Nonempty (FundamentalGroup ↥(⋃ j, (cap j).ι '' {p | ‖p.2‖ ≤ 1})ᶜ w ≃* FreeGroup (Fin 4))
  simplyConnected : SimplyConnectedSpace X
  euler : eulerChar4 X = 2

attribute [instance] KnotBarSphere.simplyConnected

/-- **Proposition 2.3** (node I.11; X l.889-907): the knot-bar sphere is homotopy equivalent to
`S⁴`. -/
theorem KnotBarSphere.homotopyEquiv_sphere {p₁ p₂ : ℕ} (K : KnotBarSphere p₁ p₂) :
    Nonempty (ContinuousMap.HomotopyEquiv K.X S4) :=
  homotopyEquiv_sphere_of_simplyConnected_of_eulerChar K.X K.euler

end ExoticS4
