module

public import ExoticS4.Lib.Annular.MeridionalCut
public import ExoticS4.Lib.Annular.MeridionalSlabs
public import ExoticS4.Lib.Annular.MeridionalCoreLift
public import ExoticS4.Lib.Annular.MeridionalLiftSewing
public import ExoticS4.Lib.Annular.MeridionalLiftChains
public import ExoticS4.Lib.Annular.MeridionalExteriorPlacement
public import ExoticS4.Lib.Annular.MeridionalMovieGrid
public import ExoticS4.Lib.Annular.MeridionalFoamFamilies
public import ExoticS4.Lib.Annular.MeridionalBankFaces
public import ExoticS4.Lib.Annular.MeridionalCollarReduction
public import ExoticS4.Lib.Annular.MeridionalExteriorFamilies
public import ExoticS4.Lib.Annular.MeridionalLevels
public import ExoticS4.Lib.Annular.MeridionalRefinement

/-!
# Flagship assembly: meridional lift, foam-family, collar-reduction & refinement coherence

Pure-library unifying assembly bridging all 13 `Meridional*` leaf modules of Paper F
(l.203–266, 313–324, 354–438, 554–605, 1198–1231, 1272–1302, 1519–1528) and Paper X
(l.1742–1765, 3863–3866, 3982–3996, 4406–4408) across five cohesive sections:

1. **Meridional Cut, Slabs & Core-Lift Sewing Package**
   (`MeridionalCut`, `MeridionalSlabs`, `MeridionalCoreLift`, `MeridionalLiftSewing`,
   `MeridionalLiftChains`): cut/slab closed-support characterization, `ArcWalk` concatenation
   and opposite-core crossing algebra, two-slab sign-change obstruction, `CoreLiftPackage`
   slab-sewing and tube-disjointness theorems, 2×2 `sew_stack` uniqueness/naturality, and
   parameter-natural `liftHomeomorph` / singular-chain coherence.
2. **Exterior Placement, Movie Grid & Foam-Family Package**
   (`MeridionalExteriorPlacement`, `MeridionalMovieGrid`, `MeridionalFoamFamilies`):
   insertion uniqueness and stacking compatibility, transverse disk rescaling and aperture
   meridian invariance, 6-patch `movieGridToSlabsHomeomorph` and radius-recut groupoid
   `movieGridRecutHomeomorph`, strict bifunctoriality and vertical homotopy calculus of
   `placeFoamChains`, and `sewMovieGridFoamIso` transporting 6-patch foam families through
   the marked right/left graded mates.
3. **Bank Faces, Collar Reduction & Exterior-Family Reduction Package**
   (`MeridionalBankFaces`, `MeridionalCollarReduction`, `MeridionalExteriorFamilies`):
   matching-disk bank-face contraction, crossing annihilation, pentagon associativity, and
   direct bridge to `readCollar`/`sewCollar_faces`; full chain-homotopy equivalence and
   cohomology quasi-isomorphism of `readCollar`/`reopenCollar`; strict chain-map section
   `reopenSewCollar`, bend naturality, and Koszul `switchSlots` involution; varying-exterior
   `refineFamily` transitivity, chain-level coherence, `movingCore` reparametrization and
   meridian/collar properties, and varying-exterior collar/filling transport.
4. **Meridional Level Hierarchy & Refinement Coherence Package**
   (`MeridionalLevels`, `MeridionalRefinement`): level-nerve monotonicity and contractibility
   (including common multi-stage good-level fibers), local-diffeomorphism regularity at good
   levels, functoriality and transitivity of Čech–singular refinement maps `cechTotalMap`,
   multi-stage `commonGoodLevels` quasi-isomorphism roofs, radius-clearance vs.
   center-clearance dichotomy, and Čech–singular homeomorphism base-change along
   `sewMovieGrid` and `liftHomeomorph`.
5. **Master Meridional Lift & Collar Reduction Unifying Assembly**:
   top-level `MeridionalLiftCollarSystem` and end-to-end master coherence theorems unifying
   all 13 leaf modules.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.MeridionalLiftCollarAssembly

open Set Topology CategoryTheory TensorProduct TauCeti
open ExoticS4.Annular.MeridionalCut
open scoped unitInterval ComplexConjugate ExoticS4.FramedLift Simplicial ContDiff Manifold

/-! ## Section 1: Meridional Cut, Slabs & Core-Lift Sewing Package -/

section CutSlabsAndCoreLift

section CutAndSlabs

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The outgoing slab at longitudinal coordinate `0` lies on the marked meridian `1`. -/
theorem slab_false_zero (x : X) : slab false (0, x) = ((1 : Circle), x) := by
  change (unitToCircle (firstHalf 0), x) = (1, x)
  have h : firstHalf 0 = 0 := Subtype.ext (by dsimp [firstHalf]; norm_num)
  rw [h, unitToCircle_zero]

/-- The returning slab at longitudinal coordinate `1` lies on the marked meridian `1`. -/
theorem slab_true_one (x : X) : slab true (1, x) = ((1 : Circle), x) := by
  change (unitToCircle (secondHalf 1), x) = (1, x)
  have h : secondHalf 1 = 1 := Subtype.ext (by dsimp [secondHalf]; norm_num)
  rw [h, unitToCircle_one]

/-- The outgoing end `1` and returning start `0` agree at every transverse point. -/
theorem slab_inner_join (x : X) : slab false (1, x) = slab true (0, x) :=
  slab_overlap.mpr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The outgoing start `0` and returning end `1` agree at every transverse point. -/
theorem slab_outer_join (x : X) : slab false (0, x) = slab true (1, x) :=
  slab_overlap.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Pulling back a closed subset along `slab false` and `slab true` produces closed subsets
matching on both the outer (`0 ↔ 1`) and inner (`1 ↔ 0`) meridional disks. -/
theorem slab_preimage_closed_agree {L : Set (Circle × X)} (hL : IsClosed L) :
    IsClosed (slab false ⁻¹' L) ∧ IsClosed (slab true ⁻¹' L) ∧
      (∀ x, ((0 : I), x) ∈ slab false ⁻¹' L ↔ ((1 : I), x) ∈ slab true ⁻¹' L) ∧
      (∀ x, ((1 : I), x) ∈ slab false ⁻¹' L ↔ ((0 : I), x) ∈ slab true ⁻¹' L) := by
  refine ⟨hL.preimage (slab false).continuous, hL.preimage (slab true).continuous, ?_, ?_⟩
  · intro x
    simp only [mem_preimage, slab_outer_join]
  · intro x
    simp only [mem_preimage, slab_inner_join]

/-- Two slab subsets that agree on both meridional joins sew to a unique subset of the solid
torus whose slab preimages recover them exactly. -/
theorem slab_union_preimage {S₀ S₁ : Set (I × X)}
    (houter : ∀ x, ((0 : I), x) ∈ S₀ ↔ ((1 : I), x) ∈ S₁)
    (hinner : ∀ x, ((1 : I), x) ∈ S₀ ↔ ((0 : I), x) ∈ S₁) :
    slab false ⁻¹' (slab false '' S₀ ∪ slab true '' S₁) = S₀ ∧
      slab true ⁻¹' (slab false '' S₀ ∪ slab true '' S₁) = S₁ := by
  constructor
  · ext p
    constructor
    · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
      · exact (slab_injective false he) ▸ hq
      · obtain ⟨hx, ⟨hp₁, hq₀⟩ | ⟨hp₀, hq₁⟩⟩ := slab_overlap.mp he.symm
        · rcases p with ⟨pt, px⟩; rcases q with ⟨qt, qx⟩
          simp only at hx hp₁ hq₀; subst pt qt qx
          exact (hinner px).mpr hq
        · rcases p with ⟨pt, px⟩; rcases q with ⟨qt, qx⟩
          simp only at hx hp₀ hq₁; subst pt qt qx
          exact (houter px).mpr hq
    · intro hp
      exact Or.inl ⟨p, hp, rfl⟩
  · ext p
    constructor
    · rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
      · obtain ⟨hx, ⟨hq₁, hp₀⟩ | ⟨hq₀, hp₁⟩⟩ := slab_overlap.mp he
        · rcases p with ⟨pt, px⟩; rcases q with ⟨qt, qx⟩
          simp only at hx hq₁ hp₀; subst pt qt qx
          exact (hinner px).mp hq
        · rcases p with ⟨pt, px⟩; rcases q with ⟨qt, qx⟩
          simp only at hx hq₀ hp₁; subst pt qt qx
          exact (houter px).mp hq
      · exact (slab_injective true he) ▸ hq
    · intro hp
      exact Or.inr ⟨p, hp, rfl⟩

/-- Every subset of `Circle × X` is recovered as the union of the images of its two slab
preimages. -/
theorem slab_image_preimage_union (L : Set (Circle × X)) :
    slab false '' (slab false ⁻¹' L) ∪ slab true '' (slab true ⁻¹' L) = L := by
  ext p
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> exact hq
  · intro hp
    obtain ⟨b, q, rfl⟩ := slab_cover p
    cases b
    · exact Or.inl ⟨q, hp, rfl⟩
    · exact Or.inr ⟨q, hp, rfl⟩

/-- Closed supports on the solid torus are equivalently pairs of closed supports on the two
meridional slabs matching on both inner and outer boundary disks (bridging `MeridionalCut`
and `MeridionalSlabs`). -/
def closedSupportSlabEquiv [CompactSpace X] [T2Space X] :
    {L : Set (Circle × X) // IsClosed L} ≃
      {P : Set (I × X) × Set (I × X) //
        IsClosed P.1 ∧ IsClosed P.2 ∧
        (∀ x, ((0 : I), x) ∈ P.1 ↔ ((1 : I), x) ∈ P.2) ∧
        (∀ x, ((1 : I), x) ∈ P.1 ↔ ((0 : I), x) ∈ P.2)} where
  toFun L := ⟨(slab false ⁻¹' L.val, slab true ⁻¹' L.val), slab_preimage_closed_agree L.property⟩
  invFun P :=
    ⟨slab false '' P.val.1 ∪ slab true '' P.val.2,
      ((slab false).continuous.isClosedMap _ P.property.1).union
        ((slab true).continuous.isClosedMap _ P.property.2.1)⟩
  left_inv L := Subtype.ext (slab_image_preimage_union L.val)
  right_inv P := Subtype.ext (Prod.ext
    (slab_union_preimage P.property.2.2.1 P.property.2.2.2).1
    (slab_union_preimage P.property.2.2.1 P.property.2.2.2).2)

/-- Comparing `closedSupportEquiv` (`MeridionalCut`) with `closedSupportSlabEquiv`
(`MeridionalSlabs`): matched-bank closed cut supports correspond bijectively to two-slab
closed supports agreeing on both joins. -/
def matchedBanksSlabEquiv [CompactSpace X] [T2Space X] :
    {S : Set (I × X) // IsClosed S ∧ MatchedBanks S} ≃
      {P : Set (I × X) × Set (I × X) //
        IsClosed P.1 ∧ IsClosed P.2 ∧
        (∀ x, ((0 : I), x) ∈ P.1 ↔ ((1 : I), x) ∈ P.2) ∧
        (∀ x, ((1 : I), x) ∈ P.1 ↔ ((0 : I), x) ∈ P.2)} :=
  (closedSupportEquiv (X := X)).symm.trans (closedSupportSlabEquiv (X := X))

/-- Postcomposition naturality of `existsUnique_sew_slabs`: sewing two matching slab maps
and postcomposing with `ψ : C(Y, Z)` produces the unique sewn map of `ψ ∘ f` and `ψ ∘ g`. -/
theorem sew_slabs_comp [CompactSpace X] [T2Space X]
    (f g : C(I × X, Y)) (ψ : C(Y, Z))
    (houter : ∀ x, f (0, x) = g (1, x)) (hinner : ∀ x, f (1, x) = g (0, x))
    (h : C(Circle × X, Y)) (hf : h.comp (slab false) = f) (hg : h.comp (slab true) = g) :
    (existsUnique_sew_slabs (ψ.comp f) (ψ.comp g)
      (fun x => congrArg ψ (houter x)) (fun x => congrArg ψ (hinner x))).exists.choose =
      ψ.comp h := by
  refine (existsUnique_sew_slabs (ψ.comp f) (ψ.comp g)
    (fun x => congrArg ψ (houter x)) (fun x => congrArg ψ (hinner x))).unique
    (existsUnique_sew_slabs (ψ.comp f) (ψ.comp g)
      (fun x => congrArg ψ (houter x)) (fun x => congrArg ψ (hinner x))).exists.choose_spec ?_
  constructor
  · ext p; exact congrArg ψ (ContinuousMap.congr_fun hf p)
  · ext p; exact congrArg ψ (ContinuousMap.congr_fun hg p)

/-- Two-slab sign-change obstruction: if real height functions `f, g : C(I × X, ℝ)` sew
across the two meridional slabs and `0` lies between `f (s, x)` (in the interior of the
outgoing slab) and `g (t, x)` (in the interior of the returning slab), then the sewn height
on `Circle × X` must vanish at some longitude away from the marked meridian `1`. -/
theorem sew_slabs_second_zero [CompactSpace X] [T2Space X]
    (f g : C(I × X, ℝ)) (houter : ∀ x, f (0, x) = g (1, x))
    (hinner : ∀ x, f (1, x) = g (0, x)) (x : X)
    {s t : I} (hs : 0 < s) (ht : t < 1)
    (h0 : 0 ∈ uIcc (f (s, x)) (g (t, x))) :
    ∃ (H : C(Circle × X, ℝ)),
      H.comp (slab false) = f ∧ H.comp (slab true) = g ∧
      ∃ z : Circle, z ≠ 1 ∧ H (z, x) = 0 := by
  obtain ⟨H, ⟨hHf, hHg⟩, _⟩ := existsUnique_sew_slabs f g houter hinner
  have hs' : (0 : I) < firstHalf s := by
    change (0 : ℝ) < (s : ℝ) / 2
    have : (0 : ℝ) < s := hs
    linarith
  have hst' : firstHalf s ≤ secondHalf t := by
    change (s : ℝ) / 2 ≤ (1 + (t : ℝ)) / 2
    linarith [s.property.2, t.property.1]
  have ht' : secondHalf t < (1 : I) := by
    change (1 + (t : ℝ)) / 2 < 1
    have : (t : ℝ) < 1 := ht
    linarith
  have hf_val : H (close (firstHalf s, x)) = f (s, x) :=
    ContinuousMap.congr_fun hHf (s, x)
  have hg_val : H (close (secondHalf t, x)) = g (t, x) :=
    ContinuousMap.congr_fun hHg (t, x)
  obtain ⟨z, hz, hHz⟩ :=
    second_zero_of_opposite_signs H x hs' hst' ht' (by rwa [hf_val, hg_val])
  exact ⟨H, hHf, hHg, z, hz, hHz⟩

/-! ### `ArcWalk` concatenation and opposite-core crossing algebra -/

/-- Concatenate two composable meridional arc walks. -/
def arcWalkAppend {x y z : X} (w₁ : ArcWalk X x y) (w₂ : ArcWalk X y z) : ArcWalk X x z :=
  match w₁ with
  | .nil _ => w₂
  | .cons a rest => .cons a (arcWalkAppend rest w₂)

/-- Signed crossings are additive under meridional walk concatenation. -/
theorem arcWalkAppend_signedCrossing {x y z : X}
    (w₁ : ArcWalk X x y) (w₂ : ArcWalk X y z) :
    (arcWalkAppend w₁ w₂).signedCrossing = w₁.signedCrossing + w₂.signedCrossing := by
  induction w₁ with
  | nil _ => simp [arcWalkAppend, ArcWalk.signedCrossing]
  | cons a rest ih =>
    simp only [arcWalkAppend, ArcWalk.signedCrossing, ih, add_assoc]

/-- Transverse placement distributes over meridional walk concatenation. -/
theorem arcWalkAppend_place (e : C(X, Y)) {x y z : X}
    (w₁ : ArcWalk X x y) (w₂ : ArcWalk X y z) :
    (arcWalkAppend w₁ w₂).place e = arcWalkAppend (w₁.place e) (w₂.place e) := by
  induction w₁ with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [arcWalkAppend, ArcWalk.place, ih]

/-- Identity placement fixes every meridional arc walk. -/
theorem arcWalk_place_id {x y : X} (w : ArcWalk X x y) :
    w.place (ContinuousMap.id X) = w := by
  induction w with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [ArcWalk.place, ih]
    congr 1

/-- Placement of meridional arc walks respects composition of continuous transverse maps. -/
theorem arcWalk_place_comp (e₁ : C(X, Y)) (e₂ : C(Y, Z)) {x y : X} (w : ArcWalk X x y) :
    (w.place e₁).place e₂ = w.place (e₂.comp e₁) := by
  induction w with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [ArcWalk.place, ih]
    congr 1

/-- The longitudinal degree of a concatenated sewn walk equals the sum of the two walks'
signed crossings. -/
theorem degree_sew_arcWalkAppend {x y z : X} (w₁ : ArcWalk X x y) (w₂ : ArcWalk X y z) :
    Circle.degree ((arcWalkAppend w₁ w₂).sew.map continuous_fst) =
      w₁.signedCrossing + w₂.signedCrossing := by
  rw [ArcWalk.degree_sew, arcWalkAppend_signedCrossing]

/-- View a single oriented product core `coreInterval x positive` as a closed one-arc walk. -/
def coreWalk (x : X) (positive : Bool) : ArcWalk X x x :=
  ArcWalk.cons (coreInterval x positive) (ArcWalk.nil x)

/-- The signed crossing of a single oriented core walk is `+1` for positive orientation and
`-1` for negative orientation. -/
theorem signedCrossing_coreWalk (x : X) (positive : Bool) :
    (coreWalk x positive).signedCrossing = if positive then 1 else -1 := by
  cases positive <;> simp [coreWalk, ArcWalk.signedCrossing]

/-- A pair of oppositely oriented product cores (at feet `p` and `q`) have canceling signed
crossings summing to zero, invariant under any continuous transverse placement. -/
theorem opposite_cores_signedCrossing_cancel (e : C(X, Y)) (p q : X) :
    ((coreWalk p true).place e).signedCrossing +
      ((coreWalk q false).place e).signedCrossing = 0 := by
  rw [ArcWalk.signedCrossing_place, ArcWalk.signedCrossing_place,
    signedCrossing_coreWalk, signedCrossing_coreWalk]
  norm_num

/-- Repeating an oriented core `n` times produces longitudinal winding `±n`. -/
def repeatCoreWalk (x : X) (positive : Bool) (n : ℕ) : ArcWalk X x x :=
  match n with
  | 0 => ArcWalk.nil x
  | m + 1 => arcWalkAppend (coreWalk x positive) (repeatCoreWalk x positive m)

/-- The longitudinal degree of `n` consecutive traversals of a positive or negative product
core is `n` or `-n`. -/
theorem degree_repeatCoreWalk (x : X) (positive : Bool) (n : ℕ) :
    Circle.degree ((repeatCoreWalk x positive n).sew.map continuous_fst) =
      if positive then (n : ℤ) else -(n : ℤ) := by
  rw [ArcWalk.degree_sew]
  induction n with
  | zero => cases positive <;> simp [repeatCoreWalk, ArcWalk.signedCrossing]
  | succ n ih =>
    rw [repeatCoreWalk, arcWalkAppend_signedCrossing, signedCrossing_coreWalk, ih]
    cases positive
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

end CutAndSlabs

/-! ### `LiftedGerm` functoriality, 2×2 `sew_stack` uniqueness, and `liftHomeomorph` coherence -/

section LiftedGermAlgebra

variable {T : ThomModel} {W V U : Type}
  [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace U]

/-- Pulling back a `LiftedGerm` along the identity continuous map is the identity. -/
theorem liftedGerm_pullback_id (G : LiftedGerm T W) :
    G.pullback (ContinuousMap.id W) = G :=
  LiftedGerm.ext_reading fun _ => rfl

/-- Pulling back a `LiftedGerm` is strictly contravariantly functorial in continuous maps. -/
theorem liftedGerm_pullback_comp (G : LiftedGerm T W) (e : C(V, W)) (f : C(U, V)) :
    (G.pullback e).pullback f = G.pullback (e.comp f) :=
  LiftedGerm.ext_reading fun _ => rfl

/-- Parameter naturality of `MatchMeridians`: pulling back two matching slab movies along a
continuous parameter map `φ : C(A', A)` preserves meridional matching. -/
theorem matchMeridians_pullback_param {X A A' : Type}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace A']
    (L : Bool → LiftedGerm T (A × (I × X))) (h : MatchMeridians L)
    (φ : C(A', A)) :
    MatchMeridians (fun b => (L b).pullback (φ.prodMap (ContinuousMap.id (I × X)))) :=
  ⟨fun a' x => h.1 (φ a') x, fun a' x => h.2 (φ a') x⟩

/-- Parameter naturality of `sewLifts`: sewing two matched slab movies and pulling back the
parameter along `φ : C(A', A)` equals pulling back each slab and then sewing. -/
theorem sewLifts_pullback_param {X A A' : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace A'] [CompactSpace A'] [T2Space A']
    (L : Bool → LiftedGerm T (A × (I × X))) (h : MatchMeridians L)
    (φ : C(A', A)) :
    (sewLifts L h).pullback (φ.prodMap (ContinuousMap.id (Circle × X))) =
      sewLifts (fun b => (L b).pullback (φ.prodMap (ContinuousMap.id (I × X))))
        (matchMeridians_pullback_param L h φ) := by
  refine (existsUnique_sewLifts _ (matchMeridians_pullback_param L h φ)).unique ?_
    (sewLifts_restrict _ (matchMeridians_pullback_param L h φ))
  intro b
  rw [liftedGerm_pullback_comp]
  have hcomm : (φ.prodMap (ContinuousMap.id (Circle × X))).comp (familySlab b) =
      (familySlab b).comp (φ.prodMap (ContinuousMap.id (I × X))) :=
    ContinuousMap.ext fun _ => rfl
  rw [hcomm, ← liftedGerm_pullback_comp, sewLifts_restrict]

/-- Transverse spatial naturality of `MatchMeridians` under `f : C(X', X)`. -/
theorem matchMeridians_pullback_space {X X' A : Type}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace A]
    (L : Bool → LiftedGerm T (A × (I × X))) (h : MatchMeridians L)
    (f : C(X', X)) :
    MatchMeridians (fun b => (L b).pullback
      ((ContinuousMap.id A).prodMap ((ContinuousMap.id I).prodMap f))) :=
  ⟨fun a x' => h.1 a (f x'), fun a x' => h.2 a (f x')⟩

/-- Transverse spatial naturality of `sewLifts`: sewing two matched slab movies commutes
strictly with transverse pullback along any continuous map `f : C(X', X)`. -/
theorem sewLifts_pullback_space {X X' A : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (L : Bool → LiftedGerm T (A × (I × X))) (h : MatchMeridians L)
    (f : C(X', X)) :
    (sewLifts L h).pullback
        ((ContinuousMap.id A).prodMap ((ContinuousMap.id Circle).prodMap f)) =
      sewLifts (fun b => (L b).pullback
          ((ContinuousMap.id A).prodMap ((ContinuousMap.id I).prodMap f)))
        (matchMeridians_pullback_space L h f) := by
  refine (existsUnique_sewLifts _ (matchMeridians_pullback_space L h f)).unique ?_
    (sewLifts_restrict _ (matchMeridians_pullback_space L h f))
  intro b
  rw [liftedGerm_pullback_comp]
  have hcomm :
      ((ContinuousMap.id A).prodMap ((ContinuousMap.id Circle).prodMap f)).comp (familySlab b) =
        (familySlab b).comp ((ContinuousMap.id A).prodMap ((ContinuousMap.id I).prodMap f)) :=
    ContinuousMap.ext fun _ => rfl
  rw [hcomm, ← liftedGerm_pullback_comp, sewLifts_restrict]

/-- The 2×2 `sew_stack` interchange germ is the unique global lifted germ restricting to
`G i b` on all four `(timeHalf i, familySlab b)` blocks. -/
theorem sew_stack_unique_grid {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : Bool → Bool → LiftedGerm T (I × (I × X)))
    (meridians : ∀ i, MatchMeridians (G i)) (times : ∀ b, MatchTime (fun i => G i b)) :
    ∃! H : LiftedGerm T (I × (Circle × X)),
      ∀ i b, H.pullback ((familySlab b).comp (timeHalf i)) = G i b := by
  obtain ⟨htime, hseam, heq⟩ := sew_stack G meridians times
  refine ⟨sewLifts (fun b => stack (fun i => G i b) (times b)) hseam, ?_, ?_⟩
  · intro i b
    rw [← liftedGerm_pullback_comp, sewLifts_restrict, stack_restrict]
  · intro K hK
    refine (existsUnique_sewLifts _ hseam).unique ?_ (sewLifts_restrict _ hseam)
    intro b
    refine (existsUnique_stack (fun i => G i b) (times b)).unique ?_
      (stack_restrict (fun i => G i b) (times b))
    intro i
    rw [liftedGerm_pullback_comp]
    exact hK i b

/-- The inverse of `liftHomeomorph` recovers the unique `FramedLift` whose restriction to
each meridional slab is the prescribed local lift. -/
theorem liftHomeomorph_symm_restrict {A X : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X)))
    (L : MatchedLifts T S) (b : Bool) :
    ((liftHomeomorph T S).symm L).pullback (familySlab b) = L.val b :=
  (liftHomeomorph_apply T S ((liftHomeomorph T S).symm L) b).symm.trans
    (congrArg (fun v : MatchedLifts T S => v.val b) ((liftHomeomorph T S).apply_symm_apply L))

/-- Sewing matched lifts via `(liftHomeomorph T S).symm` produces the exact same
`LiftedGerm` as `sewLifts` from `MeridionalLiftSewing`. -/
theorem liftHomeomorph_symm_eq_sewLifts {A X : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X)))
    (L : MatchedLifts T S) :
    LiftedGerm.mk S ((liftHomeomorph T S).symm L) =
      sewLifts (fun b => LiftedGerm.mk _ (L.val b)) L.property := by
  refine (existsUnique_sewLifts (fun b => LiftedGerm.mk _ (L.val b)) L.property).unique ?_
    (sewLifts_restrict _ L.property)
  intro b
  exact congrArg (LiftedGerm.mk (S.pullback (familySlab b)))
    (liftHomeomorph_symm_restrict T S L b)

/-- Continuous pullback of `MatchedLifts` along a continuous parameter map `φ : C(A', A)`. -/
def matchedLiftsPullback {A A' X : Type}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X))) (φ : C(A', A)) :
    C(MatchedLifts T S,
      MatchedLifts T (S.pullback (φ.prodMap (ContinuousMap.id (Circle × X))))) where
  toFun L :=
    ⟨fun b => (L.val b).pullback (φ.prodMap (ContinuousMap.id (I × X))),
      matchMeridians_pullback_param (fun b => LiftedGerm.mk _ (L.val b)) L.property φ⟩
  continuous_toFun :=
    (continuous_pi fun b =>
      (FramedLift.continuous_pullback (S := S.pullback (familySlab b))
        (φ.prodMap (ContinuousMap.id (I × X)))).comp
        ((continuous_apply b).comp continuous_subtypeVal)).subtype_mk _

/-- `liftHomeomorph` commutes strictly with parameter pullback along `φ : C(A', A)`. -/
theorem liftHomeomorph_natural_param {A A' X : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace A'] [CompactSpace A'] [T2Space A']
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X))) (φ : C(A', A))
    (L : FramedLift T S) :
    liftHomeomorph T (S.pullback (φ.prodMap (ContinuousMap.id (Circle × X))))
      (L.pullback (φ.prodMap (ContinuousMap.id (Circle × X)))) =
      matchedLiftsPullback T S φ (liftHomeomorph T S L) := by
  apply Subtype.ext
  funext b
  rw [liftHomeomorph_apply]
  change (L.pullback (φ.prodMap (ContinuousMap.id (Circle × X)))).pullback (familySlab b) =
    ((liftHomeomorph T S L).val b).pullback (φ.prodMap (ContinuousMap.id (I × X)))
  rw [liftHomeomorph_apply]
  rfl

/-- Naturality of the singular chain isomorphism induced by `liftHomeomorph` under
continuous parameter pullback `φ : C(A', A)`. -/
theorem singularChains_liftHomeomorph_natural_param {A A' X : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace A'] [CompactSpace A'] [T2Space A']
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X))) (φ : C(A', A))
    (k : Type) [CommRing k] :
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    let S' := S.pullback (φ.prodMap (ContinuousMap.id (Circle × X)))
    let pullGlobal : TopCat.of (FramedLift T S) ⟶ TopCat.of (FramedLift T S') :=
      TopCat.ofHom ⟨fun L => L.pullback (φ.prodMap (ContinuousMap.id (Circle × X))),
        FramedLift.continuous_pullback _⟩
    let pullMatched : TopCat.of (MatchedLifts T S) ⟶ TopCat.of (MatchedLifts T S') :=
      TopCat.ofHom (matchedLiftsPullback T S φ)
    let isoS := chains.mapIso (TopCat.isoOfHomeo (X := TopCat.of (FramedLift T S))
      (Y := TopCat.of (MatchedLifts T S)) (liftHomeomorph T S))
    let isoS' := chains.mapIso (TopCat.isoOfHomeo (X := TopCat.of (FramedLift T S'))
      (Y := TopCat.of (MatchedLifts T S')) (liftHomeomorph T S'))
    chains.map pullGlobal ≫ isoS'.hom = isoS.hom ≫ chains.map pullMatched := by
  intro chains S' pullGlobal pullMatched isoS isoS'
  change chains.map pullGlobal ≫ chains.map _ = chains.map _ ≫ chains.map pullMatched
  rw [← chains.map_comp, ← chains.map_comp]
  congr 1
  apply TopCat.ext
  intro L
  exact liftHomeomorph_natural_param T S φ L

/-- The canonical `liftChainIso` from `MeridionalLiftChains` is an isomorphism in both
directions, certifying invertible chain transport between global and matched slab markings. -/
theorem liftChainIso_invertible {A X : Type}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : ThomModel) (S : SurfaceData (A × (Circle × X))) (k : Type) [CommRing k] :
    (liftChainIso T S k).hom ≫ (liftChainIso T S k).inv = 𝟙 _ ∧
      (liftChainIso T S k).inv ≫ (liftChainIso T S k).hom = 𝟙 _ :=
  ⟨(liftChainIso T S k).hom_inv_id, (liftChainIso T S k).inv_hom_id⟩

end LiftedGermAlgebra

/-! ### `CoreLiftPackage`: bundled opposite-core Thom cylinder over the two slabs -/

/-- The transverse disk projection from a slab movie `I × (I × Disk)` to `Disk`. -/
def slabDiskProj : C(I × (I × Disk), Disk) :=
  ⟨fun w => w.2.2, continuous_snd.comp continuous_snd⟩

/-- Bundled geometric and Thom-lift data for two distinct interior product cores
in the meridional solid torus (unifying `MeridionalCut`, `MeridionalSlabs`,
`MeridionalCoreLift`, `MeridionalLiftSewing`, and `MeridionalLiftChains`). -/
structure CoreLiftPackage where
  /-- The integral Thom cocycle model. -/
  thom : ThomModel
  /-- The positive transverse foot in the meridional disk. -/
  posFoot : Disk
  /-- The negative transverse foot in the meridional disk. -/
  negFoot : Disk
  /-- The radial cutoff for the compactly supported Thom trivialization. -/
  cutoff : ℝ
  /-- The positive foot lies strictly inside the cutoff radius. -/
  pos_lt : ‖(posFoot : ℂ)‖ < cutoff
  /-- The negative foot lies strictly inside the cutoff radius. -/
  neg_lt : ‖(negFoot : ℂ)‖ < cutoff
  /-- The cutoff lies strictly inside the unit disk so the outer collar is stationary. -/
  cutoff_lt_one : cutoff < 1
  /-- The two oriented cores are transversely distinct. -/
  distinct : posFoot ≠ negFoot

namespace CoreLiftPackage

/-- Construct a canonical `CoreLiftPackage` from any two distinct interior feet by choosing
the midpoint cutoff between `max ‖p‖ ‖q‖` and `1`. -/
def ofInteriorFeet (T : ThomModel) (p q : Disk) (hne : p ≠ q)
    (hp : ‖(p : ℂ)‖ < 1) (hq : ‖(q : ℂ)‖ < 1) : CoreLiftPackage where
  thom := T
  posFoot := p
  negFoot := q
  cutoff := (max ‖(p : ℂ)‖ ‖(q : ℂ)‖ + 1) / 2
  pos_lt := by
    have hm : max ‖(p : ℂ)‖ ‖(q : ℂ)‖ < 1 := max_lt hp hq
    linarith [le_max_left ‖(p : ℂ)‖ ‖(q : ℂ)‖]
  neg_lt := by
    have hm : max ‖(p : ℂ)‖ ‖(q : ℂ)‖ < 1 := max_lt hp hq
    linarith [le_max_right ‖(p : ℂ)‖ ‖(q : ℂ)‖]
  cutoff_lt_one := by
    have hm : max ‖(p : ℂ)‖ ‖(q : ℂ)‖ < 1 := max_lt hp hq
    linarith
  distinct := hne

variable (C : CoreLiftPackage)

/-- The global lifted four-foot product cylinder on `I × SolidTorus`. -/
def globalLift : FramedLift C.thom (coreCylinder C.posFoot C.negFoot) :=
  coreCylinderLift C.posFoot C.negFoot C.cutoff C.pos_lt C.neg_lt C.distinct C.thom

/-- The global lifted germ on `I × SolidTorus`. -/
def globalGerm : LiftedGerm C.thom (I × SolidTorus) :=
  ⟨coreCylinder C.posFoot C.negFoot, C.globalLift⟩

/-- The transverse disk lift `footLift` on `Disk`. -/
def diskLift : FramedLift C.thom (footSurface C.posFoot C.negFoot) :=
  footLift C.posFoot C.negFoot C.cutoff C.pos_lt C.neg_lt C.distinct C.thom

/-- The stationary slab lift on `I × (I × Disk)` pulled back from `diskLift`. -/
def slabLift : FramedLift C.thom ((footSurface C.posFoot C.negFoot).pullback slabDiskProj) :=
  C.diskLift.pullback slabDiskProj

/-- The stationary slab lifted germ on `I × (I × Disk)`. -/
def slabGerm : LiftedGerm C.thom (I × (I × Disk)) :=
  ⟨(footSurface C.posFoot C.negFoot).pullback slabDiskProj, C.slabLift⟩

/-- Restricting the global cylinder to either meridional slab equals `slabGerm`. -/
theorem globalGerm_pullback_familySlab (b : Bool) :
    C.globalGerm.pullback (familySlab b) = C.slabGerm :=
  LiftedGerm.ext_reading fun _ => rfl

/-- The constant pair of slab germs `(fun _ => C.slabGerm)` satisfies `MatchMeridians`. -/
theorem slabGerm_matchMeridians : MatchMeridians (fun _ : Bool => C.slabGerm) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Sewing the two independently marked `footLift` slabs via `sewLifts` recovers
`coreCylinderLift` on the nose (bridging `MeridionalCoreLift` and `MeridionalLiftSewing`). -/
theorem sewLifts_slabGerm_eq_globalGerm :
    sewLifts (fun _ : Bool => C.slabGerm) C.slabGerm_matchMeridians = C.globalGerm :=
  (existsUnique_sewLifts (fun _ : Bool => C.slabGerm) C.slabGerm_matchMeridians).unique
    (sewLifts_restrict _ C.slabGerm_matchMeridians)
    (fun b => C.globalGerm_pullback_familySlab b)

/-- The two open foot balls of radius `‖p - q‖ / 3` around the positive and negative feet
are strictly disjoint by the triangle inequality. -/
theorem foot_balls_disjoint (z : Disk) :
    ¬ (‖(z : ℂ) - C.posFoot‖ < ‖(C.posFoot : ℂ) - C.negFoot‖ / 3 ∧
       ‖(z : ℂ) - C.negFoot‖ < ‖(C.posFoot : ℂ) - C.negFoot‖ / 3) := by
  rintro ⟨hp, hq⟩
  have htri : ‖(C.posFoot : ℂ) - C.negFoot‖ ≤
      ‖(z : ℂ) - C.posFoot‖ + ‖(z : ℂ) - C.negFoot‖ := by
    have heq : (C.posFoot : ℂ) - C.negFoot = ((z : ℂ) - C.negFoot) - ((z : ℂ) - C.posFoot) := by
      ring
    calc ‖(C.posFoot : ℂ) - C.negFoot‖
        = ‖((z : ℂ) - C.negFoot) - ((z : ℂ) - C.posFoot)‖ := congrArg norm heq
      _ ≤ ‖(z : ℂ) - C.negFoot‖ + ‖(z : ℂ) - C.posFoot‖ := norm_sub_le _ _
      _ = ‖(z : ℂ) - C.posFoot‖ + ‖(z : ℂ) - C.negFoot‖ := add_comm _ _
  have hpos : 0 < ‖(C.posFoot : ℂ) - C.negFoot‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr C.distinct))
  linarith

/-- Every point in the normal tube of `diskLift` lies strictly inside the cutoff radius
`C.cutoff` and in one of the two open third-separation foot balls (bridging
`MeridionalCoreLift.movingFeet_value`, `CoreLift.mem_tube`, and
`MeridionalLiftSewing.FramedLift.mem_tube_iff_finite`). -/
theorem mem_diskLift_tube_iff (z : Disk) :
    z ∈ C.diskLift.tube ↔ ‖(z : ℂ)‖ < C.cutoff ∧
      (‖(z : ℂ) - C.posFoot‖ < ‖(C.posFoot : ℂ) - C.negFoot‖ / 3 ∨
       ‖(z : ℂ) - C.negFoot‖ < ‖(C.posFoot : ℂ) - C.negFoot‖ / 3) := by
  let d : C(Disk, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let u : C(Disk, Disk) := ContinuousMap.const Disk C.posFoot
  let v : C(Disk, Disk) := ContinuousMap.const Disk C.negFoot
  let idD : C(Disk, Disk) := ContinuousMap.id Disk
  let M := CoreLift.lift C.cutoff (d.comp u) (d.comp v) (d.comp idD)
    (fun _ => C.pos_lt) (fun _ => C.neg_lt)
    (fun _ => Subtype.coe_ne_coe.mpr C.distinct) C.thom
  have hval := movingFeet_value u v idD C.cutoff
    (fun _ => C.pos_lt) (fun _ => C.neg_lt) (fun _ => C.distinct) C.thom z
  have hcol : M.collapse z = C.diskLift.collapse z := hval.1
  rw [C.diskLift.mem_tube_iff_finite, ← hcol, ← M.mem_tube_iff_finite]
  exact CoreLift.mem_tube C.cutoff (d.comp u) (d.comp v) (d.comp idD)
    (fun _ => C.pos_lt) (fun _ => C.neg_lt)
    (fun _ => Subtype.coe_ne_coe.mpr C.distinct) C.thom z

/-- Outside the cutoff radius `C.cutoff ≤ ‖z‖`, the global cylinder lift has both
stationary Thom path `T.zero` and collapse `OnePoint.infty`. -/
theorem outer_collar_stationary (s t : I) (u : Circle) (z : Disk) (hz : C.cutoff ≤ ‖(z : ℂ)‖) :
    C.globalLift.path (s, t, u, z) = C.thom.zero ∧
      C.globalLift.collapse (t, u, z) = OnePoint.infty := by
  refine ⟨coreCylinderLift_off C.posFoot C.negFoot C.cutoff C.pos_lt C.neg_lt C.distinct
    C.thom s t u z hz, ?_⟩
  apply C.globalLift.outside
  intro hmem
  have hdisk : z ∈ C.diskLift.tube := hmem
  have hlt : ‖(z : ℂ)‖ < C.cutoff := ((C.mem_diskLift_tube_iff z).mp hdisk).1
  linarith

/-- Evaluating `liftHomeomorph` on `C.globalLift` gives the slab pullback on each side,
and `coreCylinderLift_slab` certifies `ProductCollar.Reads`. -/
theorem liftHomeomorph_and_reads_globalLift (b : Bool) :
    (liftHomeomorph C.thom (coreCylinder C.posFoot C.negFoot) C.globalLift).val b =
      C.globalLift.pullback (familySlab b) ∧
    Cut.Seam.ProductCollar.Reads (familySlab b) C.globalLift C.slabLift :=
  ⟨liftHomeomorph_apply C.thom (coreCylinder C.posFoot C.negFoot) C.globalLift b,
    coreCylinderLift_slab C.posFoot C.negFoot C.cutoff C.pos_lt C.neg_lt C.distinct C.thom b⟩

/-- In any transverse time slice, the zero locus of `coreCylinder` is the union of the
positive core at `posFoot` (degree `+1`) and the negative core at `negFoot` (degree `-1`),
with opposite transverse real Jacobian determinants. -/
theorem core_geometry_summary (t : I) :
    (fun z => (t, z)) ⁻¹' (coreCylinder C.posFoot C.negFoot).carrier =
      range (sewArc (coreInterval C.posFoot true)) ∪
        range (sewArc (coreInterval C.negFoot false)) ∧
    Circle.degree (longitude (coreInterval C.posFoot true)) = 1 ∧
    Circle.degree (longitude (coreInterval C.negFoot false)) = -1 ∧
    (fderiv ℝ (pairEquation C.posFoot C.negFoot) C.posFoot).toLinearMap.det =
      Complex.normSq ((C.posFoot : ℂ) - C.negFoot) ∧
    (fderiv ℝ (pairEquation C.posFoot C.negFoot) C.negFoot).toLinearMap.det =
      -Complex.normSq ((C.negFoot : ℂ) - C.posFoot) := by
  obtain ⟨hdetp, hdetq⟩ := pairEquation_determinants (Subtype.coe_ne_coe.mpr C.distinct)
  exact ⟨coreCylinder_slice C.posFoot C.negFoot t,
    by simp [coreInterval_degree],
    by simp [coreInterval_degree],
    hdetp, hdetq⟩

end CoreLiftPackage

end CutSlabsAndCoreLift

/-! ## Section 2: Exterior Placement, Movie Grid & Foam-Family Package -/

section ExteriorMovieGridAndFoam

section ExteriorPlacementAlgebra

variable {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y]
  [CompactSpace V] [CompactSpace Y] [T2Space Y] {T : ThomModel} (e : C(V, Y))

/-- Two global lifted germs on `I × Y` coincide whenever their restrictions to
`ExteriorPlacement.outside e` and `ExteriorPlacement.input e` agree with a matched pair. -/
theorem exteriorPlacement_insert_unique (hinj : Function.Injective e)
    (E : LiftedGerm T (I × ExteriorPlacement.exterior e)) (D : LiftedGerm T (I × V))
    (h : ExteriorPlacement.Matches e E D)
    {G : LiftedGerm T (I × Y)}
    (hout : G.pullback (ExteriorPlacement.outside e) = E)
    (hin : G.pullback (ExteriorPlacement.input e) = D) :
    G = ExteriorPlacement.insert e E D hinj h :=
  (ExteriorPlacement.existsUnique_insert e E D hinj h).unique ⟨hout, hin⟩
    (ExteriorPlacement.insert_restrict e E D hinj h)

/-- Stacking two inserted movies produces a global movie whose exterior and input
restrictions agree with any inserted germ formed from the stacked exterior and stacked
input movies. -/
theorem exteriorPlacement_insert_stack_unique [T2Space V] (hinj : Function.Injective e)
    (outer : Bool → LiftedGerm T (I × ExteriorPlacement.exterior e))
    (inner : Bool → LiftedGerm T (I × V))
    (h : ∀ i, ExteriorPlacement.Matches e (outer i) (inner i))
    (hout : MatchTime outer) (hin : MatchTime inner)
    (hm : ExteriorPlacement.Matches e (stack outer hout) (stack inner hin)) :
    let G := fun i => ExteriorPlacement.insert e (outer i) (inner i) hinj (h i)
    ∃ ht : MatchTime G,
      stack G ht =
        ExteriorPlacement.insert e (stack outer hout) (stack inner hin) hinj hm := by
  dsimp only
  obtain ⟨ht, hso, hsi⟩ := ExteriorPlacement.insert_stack e hinj outer inner h hout hin
  exact ⟨ht, exteriorPlacement_insert_unique e hinj _ _ hm hso hsi⟩

end ExteriorPlacementAlgebra

section ApertureGeometry

/-- Rescaling the transverse disk by `1` is the identity. -/
theorem scaleDisk_one (z : Disk) : scaleDisk 1 z = z := by
  ext
  simp [scaleDisk]

/-- Rescaling the transverse disk is multiplicative in the radius parameter. -/
theorem scaleDisk_comp (r₁ r₂ : I) (z : Disk) :
    scaleDisk r₁ (scaleDisk r₂ z) = scaleDisk (r₁ * r₂) z := by
  ext
  simp [scaleDisk, mul_smul]

/-- Every point of `scaleDisk r z` has norm at most `r`. -/
theorem norm_scaleDisk_le (r : I) (z : Disk) :
    ‖(scaleDisk r z : ℂ)‖ ≤ (r : ℝ) := by
  change ‖(r : ℝ) • (z : ℂ)‖ ≤ (r : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg r.property.1]
  exact mul_le_of_le_one_right r.property.1 (mem_closedBall_zero_iff.mp z.property)

/-- Both marked meridians `diskAt false` and `diskAt true` agree with the outgoing and
returning boundary evaluations at `0` and `1`. -/
theorem diskAt_values (z : Disk) :
    diskAt false z = ((1 : Circle), z) ∧ diskAt true z = slab true (0, z) := by
  constructor
  · change slab false (0, z) = (1, z)
    exact slab_false_zero z
  · change slab false (1, z) = slab true (0, z)
    exact slab_inner_join z

/-- For any `CoreLiftPackage` and positive radius `r`, the global cylinder's restrictions to
the exterior and both sectors uniquely reinsert to `C.globalGerm`, any replacement of the
input movies with the same exterior preserves `C.globalGerm` on both marked meridians,
and on either sector the normal frame is rescaled by `r²`. -/
theorem CoreLiftPackage.reinsert_frame_and_meridians (C : CoreLiftPackage)
    (r : I) (hr : 0 < (r : ℝ)) (H : LiftedGerm C.thom (I × SolidTorus))
    (hext : H.pullback (ExteriorPlacement.outside (coreInputs r)) =
      C.globalGerm.pullback (ExteriorPlacement.outside (coreInputs r))) :
    (∀ j : Bool,
      H.pullback ((ContinuousMap.id I).prodMap (diskAt j)) =
        C.globalGerm.pullback ((ContinuousMap.id I).prodMap (diskAt j))) ∧
    (∀ (b : Bool) (w : I × (I × Disk)),
      Movie.normalComplex ((coreCylinder C.posFoot C.negFoot).f (coreInput r b w)) =
        (r.val : ℂ) ^ 2 *
          pairEquation ((C.posFoot : ℂ) / r.val) ((C.negFoot : ℂ) / r.val) w.2.2) ∧
    ((∀ b : Bool,
        H.pullback (coreInput r b) =
          ⟨_, C.diskLift.pullback (⟨fun w : I × (I × Disk) => scaleDisk r w.2.2,
            by dsimp [scaleDisk]; fun_prop⟩ : C(I × (I × Disk), Disk))⟩) →
      H = C.globalGerm) :=
  ⟨fun j => same_on_meridian r j hext,
    fun b w => coreInput_frame r hr b C.posFoot C.negFoot w,
    fun hsec => reinsert_coreCylinder C.posFoot C.negFoot C.cutoff C.pos_lt C.neg_lt C.distinct
      C.thom r hr H hext hsec⟩

end ApertureGeometry

/-! ### Movie-grid 6-patch cover, slab homeomorphism & radius-recut groupoid -/

section MovieGridBridge

variable (T : ThomModel) (S : SurfaceData (I × SolidTorus))

/-- Direct homeomorphism comparing the 6-patch movie-grid lift space with the 2-slab
`MatchedLifts` space (bridging `MeridionalMovieGrid` and `MeridionalLiftChains`). -/
def movieGridToSlabsHomeomorph (r : I) :
    CoverLifts T S (moviePatch r) ≃ₜ MatchedLifts T S :=
  (sewMovieGrid T S r).trans (liftHomeomorph T S)

/-- Evaluating `movieGridToSlabsHomeomorph` on a 6-patch lift family sews the 6 patches and
restricts to each meridional slab. -/
theorem movieGridToSlabsHomeomorph_apply (r : I) (L : CoverLifts T S (moviePatch r)) (b : Bool) :
    (movieGridToSlabsHomeomorph T S r L).val b =
      (sewMovieGrid T S r L).pullback (familySlab b) :=
  liftHomeomorph_apply T S (sewMovieGrid T S r L) b

/-- Applying `movieGridToSlabsHomeomorph` to the inverse image of a matched slab lift pair
and restricting to patch `i` recovers its pullback along `moviePatch r i`. -/
theorem movieGridToSlabsHomeomorph_symm_restrict (r : I) (L : MatchedLifts T S)
    (i : Bool × Option Bool) :
    ((movieGridToSlabsHomeomorph T S r).symm L).val i =
      ((liftHomeomorph T S).symm L).pullback (moviePatch r i) := by
  have h := sewMovieGrid_restrict T S r ((movieGridToSlabsHomeomorph T S r).symm L) i
  have hsew : sewMovieGrid T S r ((movieGridToSlabsHomeomorph T S r).symm L) =
      (liftHomeomorph T S).symm L :=
    (sewMovieGrid T S r).apply_symm_apply ((liftHomeomorph T S).symm L)
  rw [hsew] at h
  exact h.symm

/-- Radius-recut homeomorphism transporting 6-patch movie lifts from aperture radius `r` to
aperture radius `r'` via global sewing and recutting. -/
def movieGridRecutHomeomorph (r r' : I) :
    CoverLifts T S (moviePatch r) ≃ₜ CoverLifts T S (moviePatch r') :=
  (sewMovieGrid T S r).trans (sewMovieGrid T S r').symm

/-- Recutting from `r` to `r` is the identity homeomorphism. -/
theorem movieGridRecutHomeomorph_refl (r : I) :
    movieGridRecutHomeomorph T S r r = Homeomorph.refl _ :=
  Homeomorph.ext fun L => (sewMovieGrid T S r).symm_apply_apply L

/-- Recutting from `r'` back to `r` is the inverse of recutting from `r` to `r'`. -/
theorem movieGridRecutHomeomorph_symm (r r' : I) :
    (movieGridRecutHomeomorph T S r r').symm = movieGridRecutHomeomorph T S r' r :=
  rfl

/-- Radius recutting satisfies the strict cocycle/transitivity law `r → r' → r''`. -/
theorem movieGridRecutHomeomorph_trans (r r' r'' : I) :
    (movieGridRecutHomeomorph T S r r').trans (movieGridRecutHomeomorph T S r' r'') =
      movieGridRecutHomeomorph T S r r'' :=
  Homeomorph.ext fun L => by
    change (sewMovieGrid T S r'').symm ((sewMovieGrid T S r') ((sewMovieGrid T S r').symm
      (sewMovieGrid T S r L))) = (sewMovieGrid T S r'').symm (sewMovieGrid T S r L)
    rw [(sewMovieGrid T S r').apply_symm_apply]

/-- Singular chain isomorphism between the 6-patch movie-grid lift space and the 2-slab
matched lift space over any coefficient ring `k`. -/
def movieGridToSlabsChainIso (r : I) (k : Type) [CommRing k] :
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    chains.obj (TopCat.of (CoverLifts T S (moviePatch r))) ≅
      chains.obj (TopCat.of (MatchedLifts T S)) :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (CoverLifts T S (moviePatch r)))
      (Y := TopCat.of (MatchedLifts T S)) (movieGridToSlabsHomeomorph T S r))

/-- `movieGridToSlabsChainIso` factors strictly as sewing the 6-patch grid followed by
the singular chain map of `liftHomeomorph`. -/
theorem movieGridToSlabsChainIso_eq (r : I) (k : Type) [CommRing k] :
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    (movieGridToSlabsChainIso T S r k).hom =
      chains.map (movieGridIso T S r).hom ≫
        chains.map (TopCat.isoOfHomeo (X := TopCat.of (FramedLift T S))
          (Y := TopCat.of (MatchedLifts T S)) (liftHomeomorph T S)).hom := by
  intro chains
  exact chains.map_comp (movieGridIso T S r).hom
    (TopCat.isoOfHomeo (X := TopCat.of (FramedLift T S))
      (Y := TopCat.of (MatchedLifts T S)) (liftHomeomorph T S)).hom

end MovieGridBridge

/-! ### Foam-family bicomplex calculus, vertical homotopy & 6-patch bent-slot sewing -/

section FoamFamilyCalculus

open Gl2.Tangle

variable {k : Type} [CommRing k]

/-- `GComplex.Hom.quantumCochains` preserves identity morphisms strictly. -/
theorem quantumCochains_id (A : GComplex k) (q : ℤ) :
    (GComplex.Hom.id A).quantumCochains q = 𝟙 (A.quantumCochains q) :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

/-- `GComplex.Hom.quantumCochains` respects composition of `GComplex.Hom` strictly. -/
theorem quantumCochains_comp {A B C : GComplex k}
    (g : GComplex.Hom B C) (f : GComplex.Hom A B) (q : ℤ) :
    (g.comp f).quantumCochains q = f.quantumCochains q ≫ g.quantumCochains q :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

/-- Symmetry of a `GComplex.ChainIso` inside the assembly namespace. -/
def chainIsoSymm {A B : GComplex k} (e : GComplex.ChainIso A B) : GComplex.ChainIso B A where
  hom := e.inv
  inv := e.hom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of two `GComplex.ChainIso`s inside the assembly namespace. -/
def chainIsoTrans {A B C : GComplex k}
    (e₁ : GComplex.ChainIso A B) (e₂ : GComplex.ChainIso B C) : GComplex.ChainIso A C where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  left_inv x := by
    change e₁.inv.f (e₂.inv.f (e₂.hom.f (e₁.hom.f x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    change e₂.hom.f (e₁.hom.f (e₁.inv.f (e₂.inv.f z))) = z
    rw [e₁.right_inv, e₂.right_inv]

/-- `ChainIso.quantumCochains` preserves identity isomorphisms. -/
theorem chainIso_quantumCochains_refl (A : GComplex k) (q : ℤ) :
    (GComplex.ChainIso.refl A).quantumCochains q = Iso.refl (A.quantumCochains q) :=
  Iso.ext (quantumCochains_id A q)

/-- `ChainIso.quantumCochains` preserves composition of chain isomorphisms. -/
theorem chainIso_quantumCochains_trans {A B C : GComplex k}
    (e₁ : GComplex.ChainIso A B) (e₂ : GComplex.ChainIso B C) (q : ℤ) :
    (chainIsoTrans e₁ e₂).quantumCochains q =
      e₁.quantumCochains q ≪≫ e₂.quantumCochains q :=
  Iso.ext (quantumCochains_comp e₂.hom e₁.hom q)

/-- `placeFoamChains` acts as the identity when both the space morphism and the foam chain
map are identities. -/
theorem placeFoamChains_id (W : TopCat.{0}) (A : GComplex k) (q : ℤ) :
    placeFoamChains (𝟙 W) (GComplex.Hom.id A) q = 𝟙 (foamChains W A q) := by
  unfold placeFoamChains
  rw [quantumCochains_id]
  simp

/-- Strict bifunctoriality (interchange law) of `placeFoamChains`: composing space
transports and foam chain maps in either order equals placing the composite. -/
theorem placeFoamChains_comp {W V U : TopCat.{0}} {A B C : GComplex k}
    (u : W ⟶ V) (v : V ⟶ U) (f : GComplex.Hom A B) (g : GComplex.Hom B C) (q : ℤ) :
    placeFoamChains u f q ≫ placeFoamChains v g q =
      placeFoamChains (u ≫ v) (g.comp f) q := by
  let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  change ((F.obj _).map u ≫ (F.map (f.quantumCochains q)).app V) ≫
      ((F.obj _).map v ≫ (F.map (g.quantumCochains q)).app U) =
    (F.obj _).map (u ≫ v) ≫ (F.map ((g.comp f).quantumCochains q)).app U
  rw [Category.assoc, ← Category.assoc ((F.map (f.quantumCochains q)).app V),
    ← (F.map (f.quantumCochains q)).naturality v, Category.assoc,
    ← Category.assoc ((F.obj _).map u), ← (F.obj _).map_comp u v,
    ← NatTrans.comp_app, ← F.map_comp, quantumCochains_comp]

/-- Upgrade a space isomorphism `u : W ≅ V` and a foam `ChainIso A B` to a strict
isomorphism of foam-coefficient singular chain complexes. -/
def foamChainsIso {W V : TopCat.{0}} {A B : GComplex k}
    (u : W ≅ V) (e : GComplex.ChainIso A B) (q : ℤ) :
    foamChains W A q ≅ foamChains V B q where
  hom := placeFoamChains u.hom e.hom q
  inv := placeFoamChains u.inv e.inv q
  hom_inv_id := by
    rw [placeFoamChains_comp, u.hom_inv_id]
    have he : e.inv.comp e.hom = GComplex.Hom.id A :=
      GComplex.Hom.ext (LinearMap.ext e.left_inv)
    rw [he, placeFoamChains_id]
  inv_hom_id := by
    rw [placeFoamChains_comp, u.inv_hom_id]
    have he : e.hom.comp e.inv = GComplex.Hom.id B :=
      GComplex.Hom.ext (LinearMap.ext e.right_inv)
    rw [he, placeFoamChains_id]

/-- Explicit vertical (foam) differential of a generator `foamSimplex s v`. -/
theorem foamSimplex_d_vertical {W : TopCat.{0}} {A : GComplex k}
    {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : A.deg h q) :
    (((foamChains W A q).X n).d h (h + 1)).hom (foamSimplex s v) =
      foamSimplex s (⟨A.d v, A.d_deg h q v v.property⟩ : A.deg (h + 1) q) := by
  let inc := (TopCat.toSSet.obj W).ιChainComplex (R := A.quantumCochains q) s
  have hd : (A.quantumCochains q).d h (h + 1) = ModuleCat.ofHom (A.d.restrict (A.d_deg h q)) := by
    simp only [GComplex.quantumCochains, CochainComplex.of_d]
  exact (congrArg (fun m => m.hom v) (inc.comm h (h + 1))).trans
    (congrArg (fun m => (inc.f (h + 1)).hom (m.hom v)) hd)

/-- `placeFoamChains` preserves vertically closed foam simplices. -/
theorem placeFoamChains_preserves_closed {W V : TopCat.{0}} {A B : GComplex k}
    (u : W ⟶ V) (f : GComplex.Hom A B) {n : ℕ} {h q : ℤ}
    (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : A.deg h q)
    (hv : (((foamChains W A q).X n).d h (h + 1)).hom (foamSimplex s v) = 0) :
    (((foamChains V B q).X n).d h (h + 1)).hom
      ((((placeFoamChains u f q).f n).f h).hom (foamSimplex s v)) = 0 := by
  rw [placeFoamChains_apply, foamSimplex_closed_iff]
  have hv' : A.d v = 0 := (foamSimplex_closed_iff s v).mp hv
  exact f.map_closed hv'

private theorem quantumCochains_d_val (B : GComplex k) {h₁ h₂ q : ℤ} (heq : h₁ + 1 = h₂)
    (x : B.deg h₁ q) :
    (((B.quantumCochains q).d h₁ h₂).hom x).val = B.d x.val := by
  subst heq
  simp only [GComplex.quantumCochains, CochainComplex.of_d]
  rfl

/-- Vertical homotopy formula on foam simplices: if two foam chain maps `f, g : Hom A B`
differ by `B.d ∘ H + H ∘ A.d` for a degree `(-1, 0)` linear homotopy `H`, then on every
generator `foamSimplex s v` the difference of `placeFoamChains u f q` and
`placeFoamChains u g q` is an explicit vertical coboundary plus vertical differential term. -/
theorem placeFoamChains_homotopy_apply {W V : TopCat.{0}} {A B : GComplex k}
    (u : W ⟶ V) (f g : GComplex.Hom A B)
    (H : A.V →ₗ[k] B.V)
    (hdeg : ∀ h q (x : A.V), x ∈ A.deg h q → H x ∈ B.deg (h - 1) q)
    (hhom : ∀ x : A.V, B.d (H x) + H (A.d x) = f.f x - g.f x)
    {n : ℕ} {h q : ℤ} (s : (TopCat.toSSet.obj W) _⦋n⦌) (v : A.deg h q) :
    let s' := (TopCat.toSSet.map u).app _ s
    (((placeFoamChains u f q).f n).f h).hom (foamSimplex s v) -
      (((placeFoamChains u g q).f n).f h).hom (foamSimplex s v) =
      (((foamChains V B q).X n).d (h - 1) h).hom
        (foamSimplex s' (⟨H v, hdeg h q v v.property⟩ : B.deg (h - 1) q)) +
      foamSimplex s' (⟨H (A.d v), by
        have := hdeg (h + 1) q (A.d v) (A.d_deg h q v v.property)
        simpa [add_sub_cancel_right] using this⟩ : B.deg h q) := by
  intro s'
  rw [placeFoamChains_apply, placeFoamChains_apply]
  let inc := (TopCat.toSSet.obj V).ιChainComplex (R := B.quantumCochains q) s'
  have hsub : foamSimplex s' (⟨f.f v, f.deg_le h q v.property⟩ : B.deg h q) -
      foamSimplex s' (⟨g.f v, g.deg_le h q v.property⟩ : B.deg h q) =
      foamSimplex s' (⟨f.f v - g.f v, Submodule.sub_mem _ (f.deg_le h q v.property)
        (g.deg_le h q v.property)⟩ : B.deg h q) :=
    ((inc.f h).hom.map_sub _ _).symm
  have hd_step : (((foamChains V B q).X n).d (h - 1) h).hom
      (foamSimplex s' (⟨H v, hdeg h q v v.property⟩ : B.deg (h - 1) q)) =
      foamSimplex s' (⟨B.d (H v), by
        have := B.d_deg (h - 1) q (H v) (hdeg h q v v.property)
        simpa [sub_add_cancel] using this⟩ : B.deg h q) := by
    have happly := congrArg
      (fun m => m.hom (⟨H v, hdeg h q v v.property⟩ : B.deg (h - 1) q))
      (inc.comm (h - 1) h)
    refine happly.trans ?_
    change (inc.f h).hom _ = (inc.f h).hom _
    congr 1
    apply Subtype.ext
    exact quantumCochains_d_val B (sub_add_cancel h 1) ⟨H v, hdeg h q v v.property⟩
  rw [hsub, hd_step]
  change (inc.f h).hom _ = (inc.f h).hom _ + (inc.f h).hom _
  rw [← (inc.f h).hom.map_add]
  congr 1
  apply Subtype.ext
  exact (hhom v).symm

/-- Explicit isomorphism transporting 6-patch movie-grid foam families (`CoverLifts`) to
global `FramedLift` foam families while simultaneously bending both independent disk slots
(bridging `MeridionalMovieGrid`, `MeridionalLiftChains`, and `MeridionalFoamFamilies`). -/
def sewMovieGridFoamIso {R U V : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Gl2.Pigments R}
    (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I)
    (K : Cx (FoamCat P k U)) (L : Cx (FoamCat P k (U ⊕ Unit)))
    (M : Cx (FoamCat P k (V ⊕ Unit))) (N : Cx (FoamCat P k V)) (q : ℤ) :
    foamChains (TopCat.of (CoverLifts T S (moviePatch r)))
        ((FoamCat.homComplex ((Cx.map RadialClosure.place).obj K) L).tensor
          (FoamCat.homComplex ((Cx.map RadialClosure.leftClose).obj M) N)) q ≅
      foamChains (TopCat.of (FramedLift T S))
        ((FoamCat.homComplex K ((Cx.map RadialClosure.close).obj L)).tensor
          (FoamCat.homComplex M ((Cx.map RadialClosure.place).obj N))) q :=
  let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  (F.obj _).mapIso (TopCat.isoOfHomeo (X := TopCat.of (CoverLifts T S (moviePatch r)))
    (Y := TopCat.of (MatchedLifts T S)) (movieGridToSlabsHomeomorph T S r)) ≪≫
    sewFoamFamilies T S K L M N q

/-- `sewMovieGridFoamIso` equals the direct `foamChainsIso` combining `movieGridIso` with the
tensor product of the right and left graded mates. -/
theorem sewMovieGridFoamIso_eq_foamChainsIso {R U V : Type}
    [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Gl2.Pigments R}
    (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I)
    (K : Cx (FoamCat P k U)) (L : Cx (FoamCat P k (U ⊕ Unit)))
    (M : Cx (FoamCat P k (V ⊕ Unit))) (N : Cx (FoamCat P k V)) (q : ℤ) :
    (sewMovieGridFoamIso T S r K L M N q).hom =
      (foamChainsIso (movieGridIso T S r)
        ((RadialClosure.gradedMate K L).tensor (RadialClosure.gradedLeftMate M N)) q).hom := by
  let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  let h1 := TopCat.isoOfHomeo (X := TopCat.of (CoverLifts T S (moviePatch r)))
    (Y := TopCat.of (MatchedLifts T S)) (movieGridToSlabsHomeomorph T S r)
  let h2 := TopCat.isoOfHomeo (X := TopCat.of (MatchedLifts T S))
    (Y := TopCat.of (FramedLift T S)) (liftHomeomorph T S).symm
  have hcomp : h1.hom ≫ h2.hom = (movieGridIso T S r).hom := by
    ext x
    exact (liftHomeomorph T S).symm_apply_apply (sewMovieGrid T S r x)
  change (F.obj _).map h1.hom ≫ ((F.obj _).map h2.hom ≫ _) = _
  rw [← Category.assoc, ← (F.obj _).map_comp, hcomp]
  rfl

/-- Explicit generator evaluation of `sewFoamFamilies` on a foam simplex. -/
theorem sewFoamFamilies_apply {R U V : Type} [CommRing R] [Algebra k R] [Invertible (2 : R)]
    {P : Gl2.Pigments R}
    (T : ThomModel) (S : SurfaceData (I × SolidTorus))
    (K : Cx (FoamCat P k U)) (L : Cx (FoamCat P k (U ⊕ Unit)))
    (M : Cx (FoamCat P k (V ⊕ Unit))) (N : Cx (FoamCat P k V))
    {n : ℕ} {h q : ℤ}
    (s : (TopCat.toSSet.obj (TopCat.of (MatchedLifts T S))) _⦋n⦌)
    (v : ((FoamCat.homComplex ((Cx.map RadialClosure.place).obj K) L).tensor
      (FoamCat.homComplex ((Cx.map RadialClosure.leftClose).obj M) N)).deg h q) :
    let e := (RadialClosure.gradedMate K L).tensor (RadialClosure.gradedLeftMate M N)
    let u := (TopCat.isoOfHomeo (X := TopCat.of (MatchedLifts T S))
      (Y := TopCat.of (FramedLift T S)) (liftHomeomorph T S).symm).hom
    (((sewFoamFamilies T S K L M N q).hom.f n).f h).hom (foamSimplex s v) =
      foamSimplex ((TopCat.toSSet.map u).app _ s)
        ⟨e.hom.f v, e.hom.deg_le h q v.property⟩ :=
  placeFoamChains_apply _ _ s v

end FoamFamilyCalculus

/-- Section 2 bundled package uniting exterior placement, the 6-patch movie grid,
and foam-family bicomplex transport over a `CoreLiftPackage`. -/
structure ExteriorFoamGridPackage where
  /-- Underlying opposite-core Thom cylinder data. -/
  core : CoreLiftPackage
  /-- Positive aperture radius strictly below `1`. -/
  radius : I
  /-- Positivity of the aperture radius. -/
  radius_pos : 0 < (radius : ℝ)
  /-- Upper bound ensuring both apertures lie strictly inside the transverse disk. -/
  radius_lt_one : (radius : ℝ) < 1

namespace ExteriorFoamGridPackage

variable (E : ExteriorFoamGridPackage)

/-- Both aperture inputs are closed-embedded and lie strictly inside the unit disk. -/
theorem inputs_closedEmbedding_and_interior :
    IsClosedEmbedding (coreInputs E.radius) ∧
      ∀ u, ‖((coreInputs E.radius u).2 : ℂ)‖ < 1 :=
  coreInputs_placement E.radius E.radius_pos E.radius_lt_one

/-- The 6-patch movie grid for `coreCylinder` is homeomorphic to the 2-slab matched lift
space. -/
def gridToSlabs :
    CoverLifts E.core.thom (coreCylinder E.core.posFoot E.core.negFoot) (moviePatch E.radius) ≃ₜ
      MatchedLifts E.core.thom (coreCylinder E.core.posFoot E.core.negFoot) :=
  movieGridToSlabsHomeomorph E.core.thom (coreCylinder E.core.posFoot E.core.negFoot) E.radius

end ExteriorFoamGridPackage

end ExteriorMovieGridAndFoam

/-! ## Section 3: Bank Faces, Collar Reduction & Exterior-Family Reduction Package -/

section BankCollarAndExteriorFamilies

/-! ### Matching-disk bank faces & bridge to `MeridionalCollarReduction` -/

section BankFacesBridge

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MatchingModel ExoticS4.DGCat
  ExoticS4.Strict ExoticS4.Gl2.Annular

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  (P : Pigments R) (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)

local notation "MD" => matchingDisk hT r
local notation "ΔD" => Bimodule.diagonal MD
local notation "BW" => MeridionalBank.bank (k := k) P r

/-- Decoding a reduced identity foam on a matching bank yields the matching-disk identity. -/
theorem bank_read_id (a : Matching m) (i : ℤ) :
    MeridionalBank.read P hT r (𝟙 (BW a i)) = (MD).id a :=
  reducedDecode_id P hT _ i

/-- Decoding a composition of reduced bank foams yields their reversed `matchingDisk`
composite `compL`. -/
theorem bank_read_comp {a b c : Matching m} {i j l : ℤ}
    (f : BW a i ⟶ BW b j) (g : BW b j ⟶ BW c l) :
    MeridionalBank.read P hT r (f ≫ g) =
      (MD).compL a b c (MeridionalBank.read P hT r g) (MeridionalBank.read P hT r f) :=
  reducedDecode_comp P hT _ _ _ i j l f g

/-- Contracting a bank pair whose left factor is the identity cylinder recovers `read g`. -/
theorem bank_contract_pair_id_left {a b : Matching m} {i j : ℤ}
    (g : BW a i ⟶ BW b j) :
    ((Bimodule.rightUnitHom ΔD).app a b).f (MeridionalBank.pair P hT r (𝟙 (BW a i)) g) =
      MeridionalBank.read P hT r g := by
  rw [MeridionalBank.contract_pair, Category.id_comp]

/-- Contracting a bank pair whose right factor is the identity cylinder recovers `read f`. -/
theorem bank_contract_pair_id_right {a b : Matching m} {i j : ℤ}
    (f : BW a i ⟶ BW b j) :
    ((Bimodule.rightUnitHom ΔD).app a b).f (MeridionalBank.pair P hT r f (𝟙 (BW b j))) =
      MeridionalBank.read P hT r f := by
  rw [MeridionalBank.contract_pair, Category.comp_id]

/-- Contracting the differential of the one-letter crossing word yields zero on the nose,
directly uniting `MeridionalBank.crossing_faces` and `MeridionalBank.contract_faces`. -/
theorem bank_contract_crossing_boundary {a b c d : Matching m} {i j l n : ℤ}
    (f : BW a i ⟶ BW b j) (g : BW b j ⟶ BW c l) (h : BW c l ⟶ BW d n) :
    ((Bimodule.rightUnitHom ΔD).app a d).f
        ((((ΔD).tensor ΔD).obj a d).d (crossingWord ((MD).coyoneda d) ((ΔD).left a)
          (MeridionalBank.read P hT r h) (MeridionalBank.read P hT r g)
          (MeridionalBank.read P hT r f))) = 0 := by
  rw [MeridionalBank.crossing_faces, map_sub]
  obtain ⟨h1, h2⟩ := MeridionalBank.contract_faces P hT r f g h
  rw [h1, h2, sub_self]

/-- All three length-two bank pairings of four composable reduced foams contract to the
same quadruple composite in `matchingDisk`. -/
theorem bank_contract_fourfold {a b c d e : Matching m} {i j l n o : ℤ}
    (f : BW a i ⟶ BW b j) (g : BW b j ⟶ BW c l)
    (h : BW c l ⟶ BW d n) (u : BW d n ⟶ BW e o) :
    let collapse := ((Bimodule.rightUnitHom ΔD).app a e).f
    collapse (MeridionalBank.pair P hT r (f ≫ g ≫ h) u) =
        MeridionalBank.read P hT r (f ≫ g ≫ h ≫ u) ∧
      collapse (MeridionalBank.pair P hT r (f ≫ g) (h ≫ u)) =
        MeridionalBank.read P hT r (f ≫ g ≫ h ≫ u) ∧
      collapse (MeridionalBank.pair P hT r f (g ≫ h ≫ u)) =
        MeridionalBank.read P hT r (f ≫ g ≫ h ≫ u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [MeridionalBank.contract_pair, Category.assoc, Category.assoc]
  · rw [MeridionalBank.contract_pair, Category.assoc]
  · rw [MeridionalBank.contract_pair]

/-- Every objectwise right-unit collar contraction on the matching-disk diagonal bimodule
is a quasi-isomorphism over any commutative ring `k`. -/
theorem bank_rightUnit_quasiIso (a b : Matching m) :
    ((Bimodule.rightUnitHom ΔD).app a b).QuasiIso :=
  Bimodule.rightUnitHom_quasiIso ΔD a b

/-- Direct bridge between `MeridionalBankFaces` and `MeridionalCollarReduction`: evaluating
`readCollar` on `J := matchingDisk hT r` with the identity bend agrees on every length-zero
bank pair with `MeridionalBank.contract_pair` (both compute `read P hT r (f ≫ g)`). -/
theorem readCollar_eq_bank_contract_pair {a b c : Matching m} {i j l : ℤ}
    (f : BW a i ⟶ BW b j) (g : BW b j ⟶ BW c l) :
    (readCollar (J := MD) (GComplex.ChainIso.refl ((MD).Hom a c))).f
        ((barPair ((MD).coyoneda c) ((MD).yoneda a) b).f
          (MeridionalBank.read P hT r g ⊗ₜ[k] MeridionalBank.read P hT r f)) =
      ((Bimodule.rightUnitHom ΔD).app a c).f (MeridionalBank.pair P hT r f g) := by
  rw [readCollar_pair, MeridionalBank.contract_pair, bank_read_comp]
  rfl

/-- Applying 6-patch `sewCollar` on `J := matchingDisk hT r` annihilates the signed
difference of the two bank-face pairings for any triple of composable reduced bank foams,
in every singular degree `n` and bidegree `(h, q)`. -/
theorem sewCollar_bank_faces_vanish (T : ThomModel) (S : SurfaceData (I × SolidTorus))
    (rad : I) {D : GComplex k} {a b c d : Matching m} {i j l u : ℤ}
    (e : GComplex.ChainIso ((MD).Hom a d) D)
    {n : ℕ} (hd q : ℤ)
    (s : (TopCat.toSSet.obj (TopCat.of (CoverLifts T S (moviePatch rad)))) _⦋n⦌)
    (f : BW a i ⟶ BW b j) (g : BW b j ⟶ BW c l) (h : BW c l ⟶ BW d u) :
    let A := barTensor ((MD).coyoneda d) ((MD).yoneda a)
    let place (w : A.V) := (((sewCollar e T S rad q).f n).f hd).hom
      (foamSimplex s ⟨A.proj (hd, q) w, A.proj_mem (hd, q) w⟩)
    let bp := barPair ((MD).coyoneda d) ((MD).yoneda a)
    place ((bp c).f (MeridionalBank.read P hT r h ⊗ₜ[k] MeridionalBank.read P hT r (f ≫ g))) -
      place ((bp b).f
        (MeridionalBank.read P hT r (g ≫ h) ⊗ₜ[k] MeridionalBank.read P hT r f)) = 0 := by
  dsimp only
  rw [bank_read_comp P hT r f g, bank_read_comp P hT r g h]
  exact sewCollar_faces e T S rad hd q s
    (MeridionalBank.read P hT r f) (MeridionalBank.read P hT r g) (MeridionalBank.read P hT r h)

end BankFacesBridge

/-! ### Collar-reduction chain homotopy equivalence, quasi-isomorphism & bend naturality -/

section CollarReductionTheory

open DGCat GComplex

variable {k : Type} [CommRing k] {J : DGCat k} {D D' : GComplex k}
  {x z : J.Obj} (e : ChainIso (J.Hom x z) D)

local notation "RM" => J.coyoneda z
local notation "BA" => barTensor RM (J.yoneda x)

/-- Composing `readCollar e` after `reopenCollar e` is strictly the identity chain map on `D`. -/
theorem readCollar_comp_reopenCollar :
    (readCollar e).comp (reopenCollar e) = GComplex.Hom.id D := by
  apply GComplex.Hom.ext
  apply LinearMap.ext
  intro v
  change e.hom.f ((yonedaAug RM x).f ((yonedaUnit RM x).f (e.inv.f v))) = v
  rw [yonedaAug_unit, e.right_inv]

/-- Explicit chain homotopy on the open collar bar: `d ∘ yonedaK + yonedaK ∘ d` equals
`id - reopenCollar e ∘ readCollar e` on every word `v ∈ BA.V`. -/
theorem reopenCollar_comp_readCollar_homotopy (v : (BA).V) :
    (BA).d (yonedaK RM x v) + yonedaK RM x ((BA).d v) =
      v - ((reopenCollar e).comp (readCollar e)).f v := by
  have hcomp : ((reopenCollar e).comp (readCollar e)).f v =
      (yonedaUnit RM x).f ((yonedaAug RM x).f v) := by
    change (yonedaUnit RM x).f (e.inv.f (e.hom.f ((yonedaAug RM x).f v))) = _
    rw [e.left_inv]
  rw [hcomp]
  exact yonedaK_spec RM x v

/-- On cohomology `H`, `(readCollar e).mapH` and `(reopenCollar e).mapH` are strict
two-sided inverses. -/
theorem readCollar_reopenCollar_mapH :
    (∀ ξ : D.H, (readCollar e).mapH ((reopenCollar e).mapH ξ) = ξ) ∧
      (∀ η : (BA).H, (reopenCollar e).mapH ((readCollar e).mapH η) = η) := by
  constructor
  · intro ξ
    rw [← GComplex.Hom.mapH_comp, readCollar_comp_reopenCollar, GComplex.Hom.mapH_id]
  · intro η
    obtain ⟨v, hv, rfl⟩ := GComplex.exists_cls η
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    refine (GComplex.cls_eq_of_sub_eq_d _ hv _ (yonedaK RM x v) ?_).symm
    have hspec := reopenCollar_comp_readCollar_homotopy e v
    rw [hv, map_zero, add_zero] at hspec
    exact hspec

/-- Both `readCollar e` and `reopenCollar e` are cohomology quasi-isomorphisms over any
commutative ring `k`. -/
theorem readCollar_and_reopenCollar_quasiIso :
    (readCollar e).QuasiIso ∧ (reopenCollar e).QuasiIso := by
  obtain ⟨hr, hl⟩ := readCollar_reopenCollar_mapH e
  exact ⟨Function.bijective_iff_has_inverse.mpr ⟨(reopenCollar e).mapH, hl, hr⟩,
    Function.bijective_iff_has_inverse.mpr ⟨(readCollar e).mapH, hr, hl⟩⟩

/-- Direct acyclicity of `cone (readCollar e)` from `collarRemainder`: every closed
element `(v, w)` in the mapping cone is the explicit boundary of `collarStep e (v, w)`. -/
theorem cone_readCollar_acyclic (v : (BA).V) (w : D.V)
    (hclosed : (cone (readCollar e)).d (v, w) = 0) :
    (cone (readCollar e)).d (collarStep e (v, w)) = (v, w) := by
  have hrem := collarRemainder e v w
  change (v, w) - ((cone (readCollar e)).d (collarStep e (v, w)) +
    collarStep e ((cone (readCollar e)).d (v, w))) = 0 at hrem
  rw [hclosed, map_zero, add_zero, sub_eq_zero] at hrem
  exact hrem.symm

/-- Bend naturality of `readCollar` and `reopenCollar` under postcomposing `e` with a
target chain isomorphism `b : ChainIso D D'`. -/
theorem readCollar_reopenCollar_bend (b : ChainIso D D') :
    readCollar (chainIsoTrans e b) = b.hom.comp (readCollar e) ∧
      reopenCollar (chainIsoTrans e b) = (reopenCollar e).comp b.inv :=
  ⟨GComplex.Hom.ext (LinearMap.ext fun _ => rfl),
    GComplex.Hom.ext (LinearMap.ext fun _ => rfl)⟩

/-- Chain-map section to `sewCollar`: recuts global singular lift chains back into the
6-patch cover while inserting the stationary collar unit via `reopenCollar e`. -/
def reopenSewCollar (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I) (q : ℤ) :
    foamChains (TopCat.of (FramedLift T S)) D q ⟶
      foamChains (TopCat.of (CoverLifts T S (moviePatch r))) (BA) q :=
  placeFoamChains (movieGridIso T S r).inv (reopenCollar e) q

/-- `reopenSewCollar` is a strict chain-map right inverse to `sewCollar` in the full
bicomplex of foam-coefficient singular chains (upgrading `sewCollar_reopen` from single
generators to the full chain morphism identity). -/
theorem reopenSewCollar_comp_sewCollar (T : ThomModel) (S : SurfaceData (I × SolidTorus))
    (r : I) (q : ℤ) :
    reopenSewCollar e T S r q ≫ sewCollar e T S r q =
      𝟙 (foamChains (TopCat.of (FramedLift T S)) D q) := by
  unfold reopenSewCollar sewCollar
  rw [placeFoamChains_comp, (movieGridIso T S r).inv_hom_id,
    readCollar_comp_reopenCollar, placeFoamChains_id]

/-- Bend naturality of `sewCollar`: postcomposing the target bend `e` by `b : ChainIso D D'`
factors strictly through `placeFoamChains (𝟙 _) b.hom q`. -/
theorem sewCollar_bend_natural (b : ChainIso D D') (T : ThomModel)
    (S : SurfaceData (I × SolidTorus)) (r : I) (q : ℤ) :
    sewCollar (chainIsoTrans e b) T S r q =
      sewCollar e T S r q ≫ placeFoamChains (𝟙 (TopCat.of (FramedLift T S))) b.hom q := by
  unfold sewCollar
  rw [placeFoamChains_comp, Category.comp_id, (readCollar_reopenCollar_bend e b).1]

/-- Radius-recut compatibility for the section `reopenSewCollar`: reopening at radius `r`
and transporting along the recut `r → r'` equals reopening directly at radius `r'`. -/
theorem reopenSewCollar_recut (T : ThomModel) (S : SurfaceData (I × SolidTorus))
    (r r' : I) (q : ℤ) :
    let recut := movieGridIso T S r ≪≫ (movieGridIso T S r').symm
    let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
    reopenSewCollar e T S r q ≫ (F.obj ((BA).quantumCochains q)).map recut.hom =
      reopenSewCollar e T S r' q := by
  intro recut F
  unfold reopenSewCollar placeFoamChains
  rw [Category.assoc, ← (F.map ((reopenCollar e).quantumCochains q)).naturality recut.hom,
    ← Category.assoc, ← (F.obj _).map_comp]
  have he : (movieGridIso T S r).inv ≫ recut.hom = (movieGridIso T S r').inv := by
    simp only [recut, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [he]

/-- Double Koszul slot-switching in `MeridionalCollarReduction.switchSlots` is involutive:
switching the two independent foam slots twice multiplies by `(-1)^(j*h) * (-1)^(h*j) = 1`. -/
theorem switchSlots_double_sign (h j : ℤ) :
    (Int.negOnePow (j * h) : ℤ) * (Int.negOnePow (h * j) : ℤ) = 1 := by
  rw [mul_comm h j, ← Units.val_mul, ← Int.negOnePow_add,
    show j * h + j * h = 2 * (j * h) by ring, Int.negOnePow_two_mul]
  rfl

/-- Lifting `switchSlots` to singular foam simplices via `sewCollar`: in every singular
degree `n` and bidegree `(hd, q)`, switching the time order of two independent homogeneous
foam arrows multiplies the sewn foam simplex by the Koszul sign `(-1)^(j * h)`. -/
theorem sewCollar_switchSlots (C E : DGCat k) {a b : C.Obj} {c d : E.Obj} {Z : GComplex k}
    (bend : ChainIso ((C.tensor E).Hom (a, c) (b, d)) Z)
    {f : (C.Hom a b).V} {g : (E.Hom c d).V}
    {hf_deg hg_deg qf qg : ℤ}
    (hf : f ∈ (C.Hom a b).deg hf_deg qf) (hg : g ∈ (E.Hom c d).deg hg_deg qg)
    (T : ThomModel) (S : SurfaceData (I × SolidTorus)) (r : I)
    {n : ℕ} (hd q : ℤ)
    (s : (TopCat.toSSet.obj (TopCat.of (CoverLifts T S (moviePatch r)))) _⦋n⦌) :
    let J₂ := C.tensor E
    let A := barTensor (J₂.coyoneda (b, d)) (J₂.yoneda (a, c))
    let bp := barPair (J₂.coyoneda (b, d)) (J₂.yoneda (a, c))
    let place (w : A.V) := (((sewCollar (J := J₂) bend T S r q).f n).f hd).hom
      (foamSimplex s ⟨A.proj (hd, q) w, A.proj_mem (hd, q) w⟩)
    place ((bp (b, c)).f ((C.id b ⊗ₜ g) ⊗ₜ[k] (f ⊗ₜ E.id c))) =
      (Int.negOnePow (hg_deg * hf_deg) : ℤ) •
        place ((bp (a, d)).f ((f ⊗ₜ E.id d) ⊗ₜ[k] (C.id a ⊗ₜ g))) := by
  intro J₂ A bp place
  dsimp only [place]
  rw [show sewCollar (J := J₂) bend T S r q = placeFoamChains _ (readCollar bend) q from rfl,
    placeFoamChains_apply, placeFoamChains_apply]
  let s' := (TopCat.toSSet.map (movieGridIso T S r).hom).app _ s
  let inc := (TopCat.toSSet.obj (TopCat.of (FramedLift T S))).ιChainComplex
    (R := Z.quantumCochains q) s'
  change (inc.f hd).hom _ = (Int.negOnePow (hg_deg * hf_deg) : ℤ) • (inc.f hd).hom _
  rw [← map_zsmul]
  congr 1
  apply Subtype.ext
  change (readCollar (J := J₂) bend).f (A.proj (hd, q) _) =
    (Int.negOnePow (hg_deg * hf_deg) : ℤ) • (readCollar (J := J₂) bend).f (A.proj (hd, q) _)
  rw [(readCollar (J := J₂) bend).proj_apply, (readCollar (J := J₂) bend).proj_apply,
    ← map_zsmul]
  congr 1
  exact switchSlots C E bend hf hg

end CollarReductionTheory

/-! ### Varying exterior families, cover refinements, `movingCore`, and filling/collar transport -/

section ExteriorFamiliesBridge

variable (T : ThomModel)

/-- Reparametrizing a parameterized `LiftedGerm` by the identity map is the identity. -/
theorem reparametrize_id {P V : Type} [TopologicalSpace P] [TopologicalSpace V]
    (G : LiftedGerm T (P × V)) :
    reparametrize T (ContinuousMap.id P) G = G :=
  LiftedGerm.ext_reading fun _ => rfl

/-- Reparametrization of parameterized `LiftedGerm`s is contravariantly functorial. -/
theorem reparametrize_comp {P Q R V : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace V]
    (f : C(P, Q)) (g : C(Q, R)) (G : LiftedGerm T (R × V)) :
    reparametrize T f (reparametrize T g G) = reparametrize T (g.comp f) G :=
  LiftedGerm.ext_reading fun _ => rfl

/-- The trivial self-refinement of a cover acts as the identity on `patchFamilies`. -/
theorem refineFamily_id {ι W : Type} {U : ι → Type}
    [TopologicalSpace W] [∀ i, TopologicalSpace (U i)]
    (e : ∀ i, C(U i, W)) :
    refineFamily T e e id (fun i => ContinuousMap.id (U i)) (fun _ _ => rfl) =
      𝟙 (patchFamilies T e) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => LiftedGerm.ext_reading fun _ => rfl))

/-- Cover refinement of `patchFamilies` is strictly transitive/functorial across three
nested covers `e → e' → e''`. -/
theorem refineFamily_comp {ι κ μ W : Type}
    {U : ι → Type} {V : κ → Type} {Z : μ → Type}
    [TopologicalSpace W] [∀ i, TopologicalSpace (U i)]
    [∀ j, TopologicalSpace (V j)] [∀ l, TopologicalSpace (Z l)]
    (e : ∀ i, C(U i, W)) (e' : ∀ j, C(V j, W)) (e'' : ∀ l, C(Z l, W))
    (idx₁ : κ → ι) (leg₁ : ∀ j, C(V j, U (idx₁ j)))
    (fac₁ : ∀ j x, e (idx₁ j) (leg₁ j x) = e' j x)
    (idx₂ : μ → κ) (leg₂ : ∀ l, C(Z l, V (idx₂ l)))
    (fac₂ : ∀ l x, e' (idx₂ l) (leg₂ l x) = e'' l x) :
    refineFamily T e e' idx₁ leg₁ fac₁ ≫ refineFamily T e' e'' idx₂ leg₂ fac₂ =
      refineFamily T e e'' (idx₁ ∘ idx₂) (fun l => (leg₁ (idx₂ l)).comp (leg₂ l))
        (fun l x => (fac₁ (idx₂ l) (leg₂ l x)).trans (fac₂ l x)) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (funext fun _ => LiftedGerm.ext_reading fun _ => rfl))

/-- Chain-level coherence of simplicial cover refinement with foam coefficients: refining
patch families before sewing induces the exact same chain map on `SSet.chainComplexFunctor`
with coefficients in `A.quantumCochains q`. -/
theorem refineFamily_chains_sew {k : Type} [CommRing k]
    {ι κ W : Type} {U : ι → Type} {V : κ → Type}
    [Finite ι] [Finite κ] [TopologicalSpace W] [T2Space W]
    [∀ i, TopologicalSpace (U i)] [∀ i, CompactSpace (U i)]
    [∀ j, TopologicalSpace (V j)] [∀ j, CompactSpace (V j)]
    (e : ∀ i, C(U i, W)) (e' : ∀ j, C(V j, W))
    (cover : ∀ w, ∃ i u, e i u = w) (cover' : ∀ w, ∃ j v, e' j v = w)
    (index : κ → ι) (leg : ∀ j, C(V j, U (index j)))
    (factor : ∀ j x, e (index j) (leg j x) = e' j x)
    (A : GComplex k) (q : ℤ) :
    let F := (SSet.chainComplexFunctor (CochainComplex (ModuleCat k) ℤ)).obj (A.quantumCochains q)
    F.map (refineFamily T e e' index leg factor) ≫ F.map (familySewing T e' cover').hom =
      F.map (familySewing T e cover).hom := by
  intro F
  rw [← F.map_comp, refineFamily_sew T e cover e' index leg factor cover']

/-- Pullback/simplicial face naturality of `movingCore`: applying any simplex morphism
`f : ⦋m⦌ ⟶ ⦋n⦌` to `movingCore T p q R` equals `movingCore` evaluated on the
reparametrized foot curves `p ∘ f` and `q ∘ f`. -/
theorem movingCore_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (p q : C(SimplexCategory.toTop₀.obj ⦋n⦌, Disk)) (R : ℝ)
    (hp : ∀ a, ‖(p a : ℂ)‖ < R) (hq : ∀ a, ‖(q a : ℂ)‖ < R) (hne : ∀ a, p a ≠ q a) :
    let fm := (SimplexCategory.toTop₀.map f).hom
    (germFamilies T (I × SolidTorus)).map f.op (movingCore T p q R hp hq hne) =
      movingCore T (p.comp fm) (q.comp fm) R
        (fun a => hp (fm a)) (fun a => hq (fm a)) (fun a => hne (fm a)) := by
  intro fm
  apply LiftedGerm.ext_reading
  rintro ⟨a, w⟩
  have h1 := congrArg (fun K => LiftedGerm.readingAt K w)
    (movingCore_slice T p q R hp hq hne (fm a))
  have h2 := congrArg (fun K => LiftedGerm.readingAt K w)
    (movingCore_slice T (p.comp fm) (q.comp fm) R
      (fun b => hp (fm b)) (fun b => hq (fm b)) (fun b => hne (fm b)) a)
  exact h1.trans h2.symm

/-- Every point of `movingCore` outside the cutoff radius `R ≤ ‖z‖` has stationary Thom
path `T.zero`. -/
theorem movingCore_off_collar {n : ℕ}
    (p q : C(SimplexCategory.toTop₀.obj ⦋n⦌, Disk)) (R : ℝ)
    (hp : ∀ a, ‖(p a : ℂ)‖ < R) (hq : ∀ a, ‖(q a : ℂ)‖ < R) (hne : ∀ a, p a ≠ q a)
    (a : SimplexCategory.toTop₀.obj ⦋n⦌) (s t : I) (u : Circle) (z : Disk)
    (hz : R ≤ ‖(z : ℂ)‖) :
    (movingCore T p q R hp hq hne).lift.path (s, a, t, u, z) = T.zero := by
  have hslice := congrArg (fun K => (K.readingAt (t, u, z)).2.2 s)
    (movingCore_slice T p q R hp hq hne a)
  exact hslice.trans (coreCylinderLift_off (p a) (q a) R (hp a) (hq a) (hne a) T s t u z hz)

/-- Cutting `movingCore` into the 6-patch `patchFamilies T (moviePatch r)` and sewing back
recovers `movingCore` identically. -/
theorem movingCore_cut_sew {n : ℕ} (r : I)
    (p q : C(SimplexCategory.toTop₀.obj ⦋n⦌, Disk)) (R : ℝ)
    (hp : ∀ a, ‖(p a : ℂ)‖ < R) (hq : ∀ a, ‖(q a : ℂ)‖ < R) (hne : ∀ a, p a ≠ q a) :
    let sew := familySewing T (moviePatch r) (movie_cover r)
    sew.hom.app _ (sew.inv.app _ (movingCore T p q R hp hq hne)) =
      movingCore T p q R hp hq hne :=
  ConcreteCategory.congr_hom ((familySewing T (moviePatch r) (movie_cover r)).inv_hom_id_app _) _

/-- Varying-exterior collar contraction: applies `familySewing` on the 6-patch simplicial
family `patchFamilies T (moviePatch r)` while contracting the represented collar via
`readCollar e` on foam cochain coefficients. -/
def placeFamilyCollar {k : Type} [CommRing k] {J : DGCat k} {D : GComplex k}
    {x z : J.Obj} (e : GComplex.ChainIso (J.Hom x z) D) (r : I) (q : ℤ) :
    (patchFamilies T (moviePatch r)).chainComplex
        ((DGCat.barTensor (J.coyoneda z) (J.yoneda x)).quantumCochains q) ⟶
      (germFamilies T (I × SolidTorus)).chainComplex (D.quantumCochains q) :=
  (exteriorFamilyChains T r (DGCat.barTensor (J.coyoneda z) (J.yoneda x)) q).hom ≫
    ((SSet.chainComplexFunctor (CochainComplex (ModuleCat k) ℤ)).map
      ((readCollar e).quantumCochains q)).app (germFamilies T (I × SolidTorus))

/-- Varying-exterior collar section: recuts global `germFamilies` back into the 6-patch
cover while reopening the represented collar via `reopenCollar e`. -/
def reopenFamilyCollar {k : Type} [CommRing k] {J : DGCat k} {D : GComplex k}
    {x z : J.Obj} (e : GComplex.ChainIso (J.Hom x z) D) (r : I) (q : ℤ) :
    (germFamilies T (I × SolidTorus)).chainComplex (D.quantumCochains q) ⟶
      (patchFamilies T (moviePatch r)).chainComplex
        ((DGCat.barTensor (J.coyoneda z) (J.yoneda x)).quantumCochains q) :=
  ((SSet.chainComplexFunctor (CochainComplex (ModuleCat k) ℤ)).map
      ((reopenCollar e).quantumCochains q)).app (germFamilies T (I × SolidTorus)) ≫
    (exteriorFamilyChains T r (DGCat.barTensor (J.coyoneda z) (J.yoneda x)) q).inv

/-- `reopenFamilyCollar` is a strict chain-map right inverse to `placeFamilyCollar` on the
entire varying-exterior simplicial chain bicomplex. -/
theorem reopenFamilyCollar_comp_placeFamilyCollar {k : Type} [CommRing k]
    {J : DGCat k} {D : GComplex k} {x z : J.Obj}
    (e : GComplex.ChainIso (J.Hom x z) D) (r : I) (q : ℤ) :
    reopenFamilyCollar T e r q ≫ placeFamilyCollar T e r q =
      𝟙 ((germFamilies T (I × SolidTorus)).chainComplex (D.quantumCochains q)) := by
  let F := SSet.chainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
  let A := DGCat.barTensor (J.coyoneda z) (J.yoneda x)
  unfold reopenFamilyCollar placeFamilyCollar
  rw [Category.assoc, ← Category.assoc (exteriorFamilyChains T r A q).inv,
    (exteriorFamilyChains T r A q).inv_hom_id, Category.id_comp,
    ← NatTrans.comp_app, ← F.map_comp, ← quantumCochains_comp,
    readCollar_comp_reopenCollar, quantumCochains_id, F.map_id, NatTrans.id_app]

/-- Varying-exterior signed filling action respects cover refinements: refining a 6-patch
family before applying `placeFamilyFilling` commutes strictly with `familySewing`. -/
theorem placeFamilyFilling_homotopy_simplex {k R U₀ : Type}
    [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)] {P : Gl2.Pigments R}
    (V : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k U₀))
    {K L : Gl2.Tangle.Cx (Gl2.Tangle.FoamCat P k U₀)}
    (j : ℤ) {f g : K ⟶ (Gl2.Tangle.FoamCat.shiftCx j).obj L}
    (H : Gl2.Tangle.Cx.Homotopy f g) (r : I) {n : ℕ} {hd q : ℤ}
    (s : (patchFamilies T (moviePatch r)) _⦋n⦌)
    (v : (Gl2.Tangle.FoamCat.Reduced.homComplex V K).deg hd q) :
    let grid := patchFamilies T (moviePatch r)
    let whole := germFamilies T (I × SolidTorus)
    let sew := familySewing T (moviePatch r) (movie_cover r)
    let A := Gl2.Tangle.FoamCat.Reduced.homComplex V K
    let B := (Gl2.Tangle.FoamCat.Reduced.homComplex V L).qshift (-j)
    let incG := grid.ιChainComplex (R := A.quantumCochains q) s
    let incW := whole.ιChainComplex (R := B.quantumCochains q) (sew.hom.app _ s)
    let p := (Gl2.Tangle.FoamCat.Reduced.reduceHom K L).f
      (Gl2.Tangle.FoamCat.homIncl K L j H.h)
    have hp : p ∈ (Gl2.Tangle.FoamCat.Reduced.homComplex K L).deg (-1) j :=
      (Gl2.Tangle.FoamCat.Reduced.reduceHom K L).map_mem_deg
        (Gl2.Tangle.FoamCat.homIncl_homog K L j (-1) H.h H.deg)
    have hdeg_p : ∀ h' q' (x : A.V), x ∈ A.deg h' q' →
        Gl2.Tangle.FoamCat.Reduced.homCompL V K L p x ∈ B.deg (h' - 1) q' := by
      intro h' q' x hx
      have hm := Gl2.Tangle.FoamCat.Reduced.homCompL_mem V K L (h' - 1) (q' + j) (-1) j p x hp
        (by simpa only [sub_neg_eq_add, sub_add_cancel, add_sub_cancel_right] using hx)
      change Gl2.Tangle.FoamCat.Reduced.homCompL V K L p x ∈
        (Gl2.Tangle.FoamCat.Reduced.homComplex V L).deg (h' - 1) (q' - -j)
      simpa only [sub_neg_eq_add] using hm
    (((placeFamilyFilling T V j f r q).f n).f hd).hom ((incG.f hd).hom v) -
      (((placeFamilyFilling T V j g r q).f n).f hd).hom ((incG.f hd).hom v) =
      ((whole.chainComplex (B.quantumCochains q)).X n |>.d (hd - 1) hd).hom
        ((incW.f (hd - 1)).hom ⟨Gl2.Tangle.FoamCat.Reduced.homCompL V K L p v,
          hdeg_p hd q v v.property⟩) +
      (incW.f hd).hom ⟨Gl2.Tangle.FoamCat.Reduced.homCompL V K L p (A.d v), by
        have := hdeg_p (hd + 1) q (A.d v) (A.d_deg hd q v v.property)
        simpa [add_sub_cancel_right] using this⟩ := by
  intro grid whole sew A B incG incW p hp hdeg_p
  have hf_app : (((placeFamilyFilling T V j f r q).f n).f hd).hom ((incG.f hd).hom v) =
      (incW.f hd).hom ⟨(Gl2.Tangle.FoamCat.Reduced.fillingAction V j f).f v,
        (Gl2.Tangle.FoamCat.Reduced.fillingAction V j f).deg_le hd q v.property⟩ :=
    congrArg (fun m => (m.f hd).hom v) (placeFamilyFilling_simplex T V j f r q s)
  have hg_app : (((placeFamilyFilling T V j g r q).f n).f hd).hom ((incG.f hd).hom v) =
      (incW.f hd).hom ⟨(Gl2.Tangle.FoamCat.Reduced.fillingAction V j g).f v,
        (Gl2.Tangle.FoamCat.Reduced.fillingAction V j g).deg_le hd q v.property⟩ :=
    congrArg (fun m => (m.f hd).hom v) (placeFamilyFilling_simplex T V j g r q s)
  rw [hf_app, hg_app, ← (incW.f hd).hom.map_sub]
  have hd_step :
      ((whole.chainComplex (B.quantumCochains q)).X n |>.d (hd - 1) hd).hom
        ((incW.f (hd - 1)).hom ⟨Gl2.Tangle.FoamCat.Reduced.homCompL V K L p v,
          hdeg_p hd q v v.property⟩) =
      (incW.f hd).hom ⟨B.d (Gl2.Tangle.FoamCat.Reduced.homCompL V K L p v), by
        have := B.d_deg (hd - 1) q _ (hdeg_p hd q v v.property)
        simpa [sub_add_cancel] using this⟩ := by
    have happly := congrArg (fun m => m.hom
      (⟨Gl2.Tangle.FoamCat.Reduced.homCompL V K L p v, hdeg_p hd q v v.property⟩ :
        B.deg (hd - 1) q)) (incW.comm (hd - 1) hd)
    refine happly.trans ?_
    change (incW.f hd).hom _ = (incW.f hd).hom _
    congr 1
    apply Subtype.ext
    exact quantumCochains_d_val B (sub_add_cancel hd 1)
      ⟨Gl2.Tangle.FoamCat.Reduced.homCompL V K L p v, hdeg_p hd q v v.property⟩
  rw [hd_step, ← (incW.f hd).hom.map_add]
  congr 1
  apply Subtype.ext
  exact (Gl2.Tangle.FoamCat.Reduced.fillingAction_homotopy V j f H v).symm

end ExteriorFamiliesBridge

/-- Section 3 bundled package uniting a matching-disk bank model, an abstract DG-category
represented collar bend, and the 6-patch exterior family sewing model. -/
structure CollarExteriorReductionPackage (k : Type) [CommRing k] where
  /-- Integral Thom model for varying lifted movie families. -/
  thom : ThomModel
  /-- Surface data for fixed-presentation collar evaluation. -/
  surface : SurfaceData (I × SolidTorus)
  /-- Aperture radius for the 6-patch movie grid. -/
  radius : I
  /-- DG category hosting the represented collar. -/
  dgCat : DGCat k
  /-- Source object of the represented collar. -/
  src : dgCat.Obj
  /-- Target object of the represented collar. -/
  tgt : dgCat.Obj
  /-- Independently routed target foam complex. -/
  targetComplex : GComplex k
  /-- Marked bend chain isomorphism identifying `dgCat.Hom src tgt` with `targetComplex`. -/
  bend : GComplex.ChainIso (dgCat.Hom src tgt) targetComplex

namespace CollarExteriorReductionPackage

variable {k : Type} [CommRing k] (P : CollarExteriorReductionPackage k)

/-- Both the fixed-presentation `sewCollar` and the varying-exterior `placeFamilyCollar`
have strict right inverses, while `readCollar` is a cohomology quasi-isomorphism with
acyclic cone. -/
theorem reduction_coherence (q : ℤ) :
    (readCollar P.bend).QuasiIso ∧
    reopenSewCollar P.bend P.thom P.surface P.radius q ≫
        sewCollar P.bend P.thom P.surface P.radius q = 𝟙 _ ∧
    reopenFamilyCollar P.thom P.bend P.radius q ≫
        placeFamilyCollar P.thom P.bend P.radius q = 𝟙 _ :=
  ⟨(readCollar_and_reopenCollar_quasiIso P.bend).1,
    reopenSewCollar_comp_sewCollar P.bend P.thom P.surface P.radius q,
    reopenFamilyCollar_comp_placeFamilyCollar P.thom P.bend P.radius q⟩

end CollarExteriorReductionPackage

end BankCollarAndExteriorFamilies

/-! ## Section 4: Meridional Level Hierarchy & Refinement Coherence Package -/

section LevelsAndRefinement

/-! ### Discrete level-nerve monotonicity & contractibility -/

section LevelNerveAlgebra

open SSet

/-- An inclusion `S₁ ⊆ S₂` of admissible level sets induces a simplicial morphism
`levelNerve S₁ ⟶ levelNerve S₂`. -/
def levelNerveMap {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂) : levelNerve S₁ ⟶ levelNerve S₂ :=
  nerveMap (Monotone.functor (f := Set.inclusion h) (fun _ _ hab => hab))

/-- The level-nerve map of the identity inclusion is the identity simplicial morphism. -/
theorem levelNerveMap_id (S : Set ℝ) :
    levelNerveMap (Subset.refl S) = 𝟙 (levelNerve S) := by
  unfold levelNerveMap levelNerve
  exact nerveFunctor.map_id (Cat.of S)

/-- Level-nerve inclusion maps respect composition of inclusions `S₁ ⊆ S₂ ⊆ S₃`. -/
theorem levelNerveMap_comp {S₁ S₂ S₃ : Set ℝ} (h₁ : S₁ ⊆ S₂) (h₂ : S₂ ⊆ S₃) :
    levelNerveMap (h₁.trans h₂) = levelNerveMap h₁ ≫ levelNerveMap h₂ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Inclusion of admissible levels preserves nondegenerate simplices (`StrictMono`). -/
theorem levelNerveMap_preserves_nondegenerate {S₁ S₂ : Set ℝ} (h : S₁ ⊆ S₂)
    {n : ℕ} (s : (levelNerve S₁) _⦋n⦌) (hs : s ∈ (levelNerve S₁).nonDegenerate n) :
    (levelNerveMap h).app _ s ∈ (levelNerve S₂).nonDegenerate n := by
  rw [levelNerve_nondegenerate_iff] at hs ⊢
  intro i j hij
  exact hs hij

/-- Any nonempty admissible level set has a contractible level-nerve realization. -/
theorem levelNerve_contractible_of_nonempty {allowed : Set ℝ} (hne : allowed.Nonempty) :
    ContractibleSpace |levelNerve allowed| :=
  let ⟨c, hc⟩ := hne
  levelNerve_contractible allowed ⟨c, hc⟩

/-- For any parameter `p` in a smooth compact-strand chart over a nonempty open collar
interval `J`, the fiber of good levels has a contractible level-nerve realization. -/
theorem goodLevels_fiber_contractible {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι ν : Type} [Finite ι] [Finite ν]
    {J : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ} {center : ν → P → ℝ}
    (hJ : IsOpen J) (hJne : J.Nonempty) (hK : ∀ i, IsCompact (K i))
    (hh : ∀ i, ContDiff ℝ ∞ (height i)) (p : P) :
    ContractibleSpace
      |levelNerve (Set.ofPred fun t : ℝ => (p, t) ∈ goodLevels J K height center)| :=
  levelNerve_contractible_of_nonempty (exists_goodLevel hJ hJne hK hh p)

/-- At any good level `(p, t) ∈ goodLevels J K height center` and any strand point `x ∈ K i`
lying on that level (`height i (p, x) = t`), the joint map `(p', x') ↦ (p', height i (p', x'))`
is a smooth local diffeomorphism at `(p, x)`. -/
theorem isLocalDiffeomorphAt_of_goodLevel {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι ν : Type}
    {J : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ} {center : ν → P → ℝ}
    (hh : ∀ i, ContDiff ℝ ∞ (height i))
    {p : P} {t : ℝ} (hgood : (p, t) ∈ goodLevels J K height center)
    (i : ι) {x : ℝ} (hx : x ∈ K i) (hval : height i (p, x) = t) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) ∞
      (fun w : P × ℝ => (w.1, height i w)) (p, x) :=
  isLocalDiffeomorphAt_strandHeight (height i) (hh i) (p, x) (hgood.2.1 i x hx hval)

end LevelNerveAlgebra

/-! ### Open-cover level refinement hierarchy, multi-stage common levels & Čech coherence -/

section CechRefinementHierarchy

variable {k : Type} [CommRing k]

/-- `fixedLevelOpen` is monotone in the admissibility relation `G ⊆ G'`. -/
theorem fixedLevelOpen_mono {B : TopCat} {G G' : Set (B × ℝ)}
    (hG : IsOpen G) (hG' : IsOpen G') (hsub : G ⊆ G') (t : ℝ) :
    fixedLevelOpen G hG t ≤ fixedLevelOpen G' hG' t :=
  fun _ h => hsub h

/-- The ordered Čech refinement chain map of the identity inclusion `G ⊆ G` is the identity. -/
theorem cechTotalMap_refine_id {B : TopCat} {G : Set (B × ℝ)} (hG : IsOpen G) :
    cechTotalMap (fixedLevelOpen G hG) (fixedLevelOpen G hG) (𝟙 B)
      (mapsTo_fixedLevelOpen hG hG (Subset.refl G)) (ModuleCat.of k k) = 𝟙 _ :=
  cechTotalMap_id (fixedLevelOpen G hG) (ModuleCat.of k k)

/-- The ordered Čech refinement chain map respects transitive inclusions `G₁ ⊆ G₂ ⊆ G₃`. -/
theorem cechTotalMap_refine_comp {B : TopCat} {G₁ G₂ G₃ : Set (B × ℝ)}
    (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂) (hG₃ : IsOpen G₃)
    (h₁₂ : G₁ ⊆ G₂) (h₂₃ : G₂ ⊆ G₃) :
    cechTotalMap (fixedLevelOpen G₁ hG₁) (fixedLevelOpen G₃ hG₃) (𝟙 B)
        (mapsTo_fixedLevelOpen hG₁ hG₃ (h₁₂.trans h₂₃)) (ModuleCat.of k k) =
      cechTotalMap (fixedLevelOpen G₁ hG₁) (fixedLevelOpen G₂ hG₂) (𝟙 B)
          (mapsTo_fixedLevelOpen hG₁ hG₂ h₁₂) (ModuleCat.of k k) ≫
        cechTotalMap (fixedLevelOpen G₂ hG₂) (fixedLevelOpen G₃ hG₃) (𝟙 B)
          (mapsTo_fixedLevelOpen hG₂ hG₃ h₂₃) (ModuleCat.of k k) := by
  simpa only [Category.comp_id] using
    cechTotalMap_comp (fixedLevelOpen G₁ hG₁) (fixedLevelOpen G₂ hG₂) (𝟙 B)
      (mapsTo_fixedLevelOpen hG₁ hG₂ h₁₂) (ModuleCat.of k k)
      (fixedLevelOpen G₃ hG₃) (𝟙 B) (mapsTo_fixedLevelOpen hG₂ hG₃ h₂₃)

/-- Shrinking the open collar interval `J₁ ⊆ J₂` restricts `goodLevels` and induces a
Čech–singular quasi-isomorphism whenever `J₁` is open and nonempty. -/
theorem goodLevels_mono_interval {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι ν : Type} [Finite ι] [Finite ν]
    {J₁ J₂ : Set ℝ} {K : ι → Set ℝ} {height : ι → P × ℝ → ℝ} {center : ν → P → ℝ}
    (hJ₁ : IsOpen J₁) (hJ₂ : IsOpen J₂) (hJ₁ne : J₁.Nonempty) (hsub : J₁ ⊆ J₂)
    (hK : ∀ i, IsCompact (K i)) (hh : ∀ i, ContDiff ℝ ∞ (height i))
    (hc : ∀ j, Continuous (center j)) :
    let h₁ := isOpen_goodLevels hJ₁ hK hh hc
    let h₂ := isOpen_goodLevels hJ₂ hK hh hc
    let hinc : goodLevels J₁ K height center ⊆ goodLevels J₂ K height center :=
      fun _ h => ⟨hsub h.1, h.2⟩
    QuasiIso (cechTotalMap (fixedLevelOpen (B := TopCat.of P) _ h₁)
      (fixedLevelOpen (B := TopCat.of P) _ h₂) (𝟙 (TopCat.of P))
      (mapsTo_fixedLevelOpen h₁ h₂ hinc) (ModuleCat.of k k)) := by
  intro h₁ h₂ hinc
  exact quasiIso_refineLevels (B := TopCat.of P) h₁ h₂ hinc (exists_goodLevel hJ₁ hJ₁ne hK hh)

/-- Enlarging the compact strand pieces `K₁ i ⊆ K₂ i` shrinks `goodLevels` and induces a
Čech–singular quasi-isomorphism between the two ordered level resolutions. -/
theorem goodLevels_anti_compact {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι ν : Type} [Finite ι] [Finite ν]
    {J : Set ℝ} {K₁ K₂ : ι → Set ℝ} {height : ι → P × ℝ → ℝ} {center : ν → P → ℝ}
    (hJ : IsOpen J) (hJne : J.Nonempty)
    (hK₁ : ∀ i, IsCompact (K₁ i)) (hK₂ : ∀ i, IsCompact (K₂ i))
    (hKsub : ∀ i, K₁ i ⊆ K₂ i)
    (hh : ∀ i, ContDiff ℝ ∞ (height i)) (hc : ∀ j, Continuous (center j)) :
    let h₂ := isOpen_goodLevels hJ hK₂ hh hc
    let h₁ := isOpen_goodLevels hJ hK₁ hh hc
    let hinc : goodLevels J K₂ height center ⊆ goodLevels J K₁ height center :=
      fun _ h => ⟨h.1, fun i x hx hval => h.2.1 i x (hKsub i hx) hval, h.2.2⟩
    QuasiIso (cechTotalMap (fixedLevelOpen (B := TopCat.of P) _ h₂)
      (fixedLevelOpen (B := TopCat.of P) _ h₁) (𝟙 (TopCat.of P))
      (mapsTo_fixedLevelOpen h₂ h₁ hinc) (ModuleCat.of k k)) := by
  intro h₂ h₁ hinc
  exact quasiIso_refineLevels (B := TopCat.of P) h₂ h₁ hinc (exists_goodLevel hJ hJne hK₂ hh)

/-- The common admissibility locus across finitely many smooth compact-strand chart stages
`s : τ` (bridging `MeridionalLevels` and `MeridionalRefinement`). -/
def commonGoodLevels {P : Type} {τ : Type} {ι ν : τ → Type}
    (J : Set ℝ) (K : ∀ s, ι s → Set ℝ)
    (height : ∀ s, ι s → P × ℝ → ℝ) (center : ∀ s, ν s → P → ℝ)
    [NormedAddCommGroup P] [NormedSpace ℝ P] : Set (P × ℝ) :=
  ⋂ s : τ, goodLevels J (K s) (height s) (center s)

/-- `commonGoodLevels` is jointly open in the exterior parameter and level coordinate. -/
theorem isOpen_commonGoodLevels {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : Type} [Finite τ] {ι ν : τ → Type} [∀ s, Finite (ι s)] [∀ s, Finite (ν s)]
    {J : Set ℝ} {K : ∀ s, ι s → Set ℝ}
    {height : ∀ s, ι s → P × ℝ → ℝ} {center : ∀ s, ν s → P → ℝ}
    (hJ : IsOpen J) (hK : ∀ s i, IsCompact (K s i))
    (hh : ∀ s i, ContDiff ℝ ∞ (height s i)) (hc : ∀ s j, Continuous (center s j)) :
    IsOpen (commonGoodLevels J K height center) :=
  isOpen_iInter_of_finite fun s => isOpen_goodLevels hJ (hK s) (hh s) (hc s)

/-- Every exterior parameter `p : P` admits a common good level across all finite stages `τ`,
so the common-good-level fiber has a contractible level-nerve realization. -/
theorem commonGoodLevels_cover_and_contractible {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : Type} [Finite τ] {ι ν : τ → Type} [∀ s, Finite (ι s)] [∀ s, Finite (ν s)]
    {J : Set ℝ} {K : ∀ s, ι s → Set ℝ}
    {height : ∀ s, ι s → P × ℝ → ℝ} {center : ∀ s, ν s → P → ℝ}
    (hJ : IsOpen J) (hJne : J.Nonempty)
    (hK : ∀ s i, IsCompact (K s i)) (hh : ∀ s i, ContDiff ℝ ∞ (height s i)) (p : P) :
    (∃ t : ℝ, (p, t) ∈ commonGoodLevels J K height center) ∧
      ContractibleSpace
        |levelNerve (Set.ofPred fun t : ℝ => (p, t) ∈ commonGoodLevels J K height center)| := by
  have hcov : ∃ t : ℝ, (p, t) ∈ commonGoodLevels J K height center := by
    obtain ⟨t, _, ht⟩ := exists_commonGoodLevel (center := center) hJ hJne hK hh p
    exact ⟨t, mem_iInter.mpr ht⟩
  exact ⟨hcov, levelNerve_contractible_of_nonempty hcov⟩

/-- Multi-stage level-refinement roof theorem: for any finite collection `τ` of smooth
compact-strand chart stages over `P`, the common-level resolution `commonGoodLevels`
projects to EVERY stage `s : τ` by a Čech–singular quasi-isomorphism commuting strictly
with the forget-levels augmentation to singular chains of `P`. -/
theorem commonGoodLevels_stage_quasiIso_roof {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {τ : Type} [Finite τ] {ι ν : τ → Type} [∀ s, Finite (ι s)] [∀ s, Finite (ν s)]
    {J : Set ℝ} {K : ∀ s, ι s → Set ℝ}
    {height : ∀ s, ι s → P × ℝ → ℝ} {center : ∀ s, ν s → P → ℝ}
    (hJ : IsOpen J) (hJne : J.Nonempty)
    (hK : ∀ s i, IsCompact (K s i)) (hh : ∀ s i, ContDiff ℝ ∞ (height s i))
    (hc : ∀ s j, Continuous (center s j)) (s : τ) :
    let hC := isOpen_commonGoodLevels hJ hK hh hc
    let hS := isOpen_goodLevels hJ (hK s) (hh s) (hc s)
    let hsub : commonGoodLevels J K height center ⊆ goodLevels J (K s) (height s) (center s) :=
      iInter_subset _ s
    let refMap := cechTotalMap (fixedLevelOpen (B := TopCat.of P) _ hC)
      (fixedLevelOpen (B := TopCat.of P) _ hS) (𝟙 (TopCat.of P))
      (mapsTo_fixedLevelOpen hC hS hsub) (ModuleCat.of k k)
    QuasiIso (cechTotalAugmentation (fixedLevelOpen (B := TopCat.of P) _ hC) (ModuleCat.of k k)) ∧
      QuasiIso refMap ∧
      refMap ≫ cechTotalAugmentation (fixedLevelOpen (B := TopCat.of P) _ hS) (ModuleCat.of k k) =
        cechTotalAugmentation (fixedLevelOpen (B := TopCat.of P) _ hC) (ModuleCat.of k k) := by
  intro hC hS hsub refMap
  have hcov : ∀ p : P, ∃ t : ℝ, (p, t) ∈ commonGoodLevels J K height center :=
    fun p => (commonGoodLevels_cover_and_contractible hJ hJne hK hh p).1
  refine ⟨quasiIso_forgetLevels hC hcov, quasiIso_refineLevels hC hS hsub hcov, ?_⟩
  have hnat := cechTotalMap_comp_cechTotalAugmentation
    (fixedLevelOpen (B := TopCat.of P) _ hC)
    (fixedLevelOpen (B := TopCat.of P) _ hS)
    (𝟙 (TopCat.of P)) (mapsTo_fixedLevelOpen hC hS hsub) (ModuleCat.of k k)
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using hnat

/-! ### Quantitative radius-clearance vs. center-clearance dichotomy -/

/-- General failure of point-center clearance under finite-radius insertion: for any
center `c`, positive radius `r > 0`, and interior child fraction `u ∈ (0, 1)`, the level
`t = c + r * u` avoids `c` yet collides with the inserted child center `c + r * u`. -/
theorem center_clearance_general_failure (c r u : ℝ) (hr : 0 < r) (hu : 0 < u) :
    let t := c + r * u
    c ≠ t ∧ c + r * u = t := by
  refine ⟨?_, rfl⟩
  have hpos : 0 < r * u := mul_pos hr hu
  linarith

/-- Positive radius-clearance theorem (the sharp converse to
`center_clearance_can_fail_under_insertion`): whenever a level `t` clears the full closed
ball `[c - r, c + r]` (i.e. `r < abs (t - c)`), EVERY child placed at `c + r * u` with
`abs u ≤ 1` strictly avoids `t`, with clearance margin at least `abs (t - c) - r > 0`. -/
theorem radius_clearance_preserved_under_insertion {c r t u : ℝ}
    (hr : 0 ≤ r) (hclear : r < abs (t - c)) (hu : abs u ≤ 1) :
    0 < abs (t - c) - r ∧ abs (t - c) - r ≤ abs (t - (c + r * u)) ∧ c + r * u ≠ t := by
  have hru : abs (r * u) ≤ r := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu
  have htri : abs (t - c) - abs (r * u) ≤ abs (t - (c + r * u)) := by
    have heq : t - c = (t - (c + r * u)) + r * u := by ring
    have habs : abs (t - c) ≤ abs (t - (c + r * u)) + abs (r * u) := by
      calc abs (t - c) = abs ((t - (c + r * u)) + r * u) := congrArg abs heq
        _ ≤ abs (t - (c + r * u)) + abs (r * u) := abs_add_le _ _
    linarith
  have hpos : 0 < abs (t - c) - r := sub_pos.mpr hclear
  have hbound : abs (t - c) - r ≤ abs (t - (c + r * u)) := by linarith
  have hne : c + r * u ≠ t := by
    intro h
    have h0 : abs (t - (c + r * u)) = 0 := by rw [h, sub_self, abs_zero]
    linarith
  exact ⟨hpos, hbound, hne⟩

/-- Quantitative slab clearance of the middle-third apertures: `firstHalf ((1 + s) / 3)` lies
in `[1/6, 1/3]` and `secondHalf ((1 + s) / 3)` lies in `[2/3, 5/6]`, so the meridional cuts
`0`, `1/2`, and `1` clear both aperture intervals by a strict margin of `1/6`. -/
theorem slab_aperture_longitudinal_clearance (s : I) :
    let m : I := ⟨(1 + (s : ℝ)) / 3, by constructor <;> linarith [s.property.1, s.property.2]⟩
    (1 / 6 : ℝ) ≤ (firstHalf m : ℝ) ∧ (firstHalf m : ℝ) ≤ 1 / 3 ∧
      (2 / 3 : ℝ) ≤ (secondHalf m : ℝ) ∧ (secondHalf m : ℝ) ≤ 5 / 6 ∧
      (1 / 6 : ℝ) ≤ abs ((firstHalf m : ℝ) - 0) ∧
      (1 / 6 : ℝ) ≤ abs ((firstHalf m : ℝ) - 1 / 2) ∧
      (1 / 6 : ℝ) ≤ abs ((secondHalf m : ℝ) - 1 / 2) ∧
      (1 / 6 : ℝ) ≤ abs ((secondHalf m : ℝ) - 1) := by
  intro m
  have hs0 : (0 : ℝ) ≤ s := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have hf : (firstHalf m : ℝ) = (1 + (s : ℝ)) / 6 := by
    change ((1 + (s : ℝ)) / 3) / 2 = _; ring
  have hg : (secondHalf m : ℝ) = (4 + (s : ℝ)) / 6 := by
    change (1 + (1 + (s : ℝ)) / 3) / 2 = _; ring
  rw [hf, hg]
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-! ### Čech–singular level-resolution transport along lift-space homeomorphisms -/

/-- Pull back an open level admissibility relation along a homeomorphism `h : X ≃ₜ Y`,
inducing a strict isomorphism of ordered Čech–singular total complexes that intertwines
`cechTotalAugmentation` with the singular-chain isomorphism of `h` (bridging
`MeridionalLevels`/`MeridionalRefinement` with `MeridionalLiftChains` and
`MeridionalMovieGrid`). -/
def cechTotalIsoOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {G : Set (Y × ℝ)} (hG : IsOpen G) (k : Type) [CommRing k] :
    let GX : Set (X × ℝ) := (Prod.map h id) ⁻¹' G
    have hGX : IsOpen GX := hG.preimage (h.continuous.prodMap continuous_id)
    (cechDoubleComplex (fixedLevelOpen (B := TopCat.of X) GX hGX) (ModuleCat.of k k)).total
        (ComplexShape.down ℕ) ≅
      (cechDoubleComplex (fixedLevelOpen (B := TopCat.of Y) G hG) (ModuleCat.of k k)).total
        (ComplexShape.down ℕ) :=
  let GX : Set (X × ℝ) := (Prod.map h id) ⁻¹' G
  have hGX : IsOpen GX := hG.preimage (h.continuous.prodMap continuous_id)
  let hIso := TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) h
  have hf : ∀ t, MapsTo hIso.hom
      (fixedLevelOpen (B := TopCat.of X) GX hGX t)
      (fixedLevelOpen (B := TopCat.of Y) G hG t) := fun _ _ hx => hx
  have hg : ∀ t, MapsTo hIso.inv
      (fixedLevelOpen (B := TopCat.of Y) G hG t)
      (fixedLevelOpen (B := TopCat.of X) GX hGX t) := fun t y hy => by
    have hy' : (y, t) ∈ G := hy
    change (h (h.symm y), t) ∈ G
    rwa [Homeomorph.apply_symm_apply]
  { hom := cechTotalMap (fixedLevelOpen (B := TopCat.of X) GX hGX)
      (fixedLevelOpen (B := TopCat.of Y) G hG) hIso.hom hf (ModuleCat.of k k)
    inv := cechTotalMap (fixedLevelOpen (B := TopCat.of Y) G hG)
      (fixedLevelOpen (B := TopCat.of X) GX hGX) hIso.inv hg (ModuleCat.of k k)
    hom_inv_id := by
      rw [← cechTotalMap_comp]
      have hid : hIso.hom ≫ hIso.inv = 𝟙 (TopCat.of X) := hIso.hom_inv_id
      have hcongr :
          cechTotalMap (fixedLevelOpen (B := TopCat.of X) GX hGX)
            (fixedLevelOpen (B := TopCat.of X) GX hGX) (hIso.hom ≫ hIso.inv)
            (fun i _ hx => hg i (hf i hx)) (ModuleCat.of k k) =
          cechTotalMap (fixedLevelOpen (B := TopCat.of X) GX hGX)
            (fixedLevelOpen (B := TopCat.of X) GX hGX) (𝟙 (TopCat.of X))
            (fun _ _ hx => hx) (ModuleCat.of k k) := by
        congr 1
      exact hcongr.trans (cechTotalMap_id _ _)
    inv_hom_id := by
      rw [← cechTotalMap_comp]
      have hid : hIso.inv ≫ hIso.hom = 𝟙 (TopCat.of Y) := hIso.inv_hom_id
      have hcongr :
          cechTotalMap (fixedLevelOpen (B := TopCat.of Y) G hG)
            (fixedLevelOpen (B := TopCat.of Y) G hG) (hIso.inv ≫ hIso.hom)
            (fun i _ hx => hf i (hg i hx)) (ModuleCat.of k k) =
          cechTotalMap (fixedLevelOpen (B := TopCat.of Y) G hG)
            (fixedLevelOpen (B := TopCat.of Y) G hG) (𝟙 (TopCat.of Y))
            (fun _ _ hx => hx) (ModuleCat.of k k) := by
        congr 1
      exact hcongr.trans (cechTotalMap_id _ _) }

/-- `cechTotalIsoOfHomeo` commutes strictly with `cechTotalAugmentation` and the singular
chain isomorphism induced by `h : X ≃ₜ Y`. -/
theorem cechTotalIsoOfHomeo_comm_augmentation {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {G : Set (Y × ℝ)} (hG : IsOpen G) (k : Type) [CommRing k] :
    let GX : Set (X × ℝ) := (Prod.map h id) ⁻¹' G
    have hGX : IsOpen GX := hG.preimage (h.continuous.prodMap continuous_id)
    let hIso := TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) h
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    (cechTotalIsoOfHomeo h hG k).hom ≫
        cechTotalAugmentation (fixedLevelOpen (B := TopCat.of Y) G hG) (ModuleCat.of k k) =
      cechTotalAugmentation (fixedLevelOpen (B := TopCat.of X) GX hGX) (ModuleCat.of k k) ≫
        chains.map hIso.hom := by
  intro GX hGX hIso chains
  exact cechTotalMap_comp_cechTotalAugmentation
    (fixedLevelOpen (B := TopCat.of X) GX hGX) (fixedLevelOpen (B := TopCat.of Y) G hG)
    hIso.hom (fun _ _ hx => hx) (ModuleCat.of k k)

/-- Applying `cechTotalIsoOfHomeo` to `sewMovieGrid T S r` yields a strict isomorphism of
ordered level resolutions between the 6-patch cover space `CoverLifts T S (moviePatch r)`
and the global lift space `FramedLift T S`, with quasi-isomorphic augmentations whenever
`G` covers `FramedLift T S`. -/
theorem movieGrid_levelResolution_coherence (T : ThomModel)
    (S : SurfaceData (I × SolidTorus)) (r : I)
    {G : Set (FramedLift T S × ℝ)} (hG : IsOpen G)
    (hcov : ∀ L : FramedLift T S, ∃ t : ℝ, (L, t) ∈ G) (k : Type) [CommRing k] :
    let h := sewMovieGrid T S r
    let Ggrid : Set (CoverLifts T S (moviePatch r) × ℝ) := (Prod.map h id) ⁻¹' G
    have hGgrid : IsOpen Ggrid := hG.preimage (h.continuous.prodMap continuous_id)
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    QuasiIso (cechTotalAugmentation
        (fixedLevelOpen (B := TopCat.of (CoverLifts T S (moviePatch r))) Ggrid hGgrid)
        (ModuleCat.of k k)) ∧
      QuasiIso (cechTotalAugmentation
        (fixedLevelOpen (B := TopCat.of (FramedLift T S)) G hG) (ModuleCat.of k k)) ∧
      (cechTotalIsoOfHomeo h hG k).hom ≫
          cechTotalAugmentation (fixedLevelOpen (B := TopCat.of (FramedLift T S)) G hG)
            (ModuleCat.of k k) =
        cechTotalAugmentation
            (fixedLevelOpen (B := TopCat.of (CoverLifts T S (moviePatch r))) Ggrid hGgrid)
            (ModuleCat.of k k) ≫
          chains.map (movieGridIso T S r).hom := by
  intro h Ggrid hGgrid chains
  refine ⟨quasiIso_forgetLevels hGgrid (fun L => hcov (h L)),
    quasiIso_forgetLevels hG hcov, ?_⟩
  exact cechTotalIsoOfHomeo_comm_augmentation h hG k

end CechRefinementHierarchy

/-- Section 4 bundled package for a finite multi-stage smooth compact-strand level
refinement hierarchy over a normed parameter space `P`. -/
structure LevelRefinementPackage where
  /-- Parameter space of smooth exterior strand families. -/
  Param : Type
  /-- Normed additive group structure on `Param`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Param]
  /-- Real normed space structure on `Param`. -/
  [instNormedSpace : NormedSpace ℝ Param]
  /-- Finite index type of substitution/refinement stages. -/
  Stage : Type
  /-- Finiteness of the stage index. -/
  [instFiniteStage : Finite Stage]
  /-- Per-stage finite strand index. -/
  Strand : Stage → Type
  /-- Finiteness of each stage's strand index. -/
  [instFiniteStrand : ∀ s, Finite (Strand s)]
  /-- Per-stage finite input-center index. -/
  Center : Stage → Type
  /-- Finiteness of each stage's center index. -/
  [instFiniteCenter : ∀ s, Finite (Center s)]
  /-- Open longitudinal collar interval. -/
  collar : Set ℝ
  /-- Openness of the collar interval. -/
  isOpen_collar : IsOpen collar
  /-- Nonemptiness of the collar interval. -/
  collar_nonempty : collar.Nonempty
  /-- Compact strand parameter domains. -/
  domain : ∀ s, Strand s → Set ℝ
  /-- Compactness of each strand domain. -/
  isCompact_domain : ∀ s i, IsCompact (domain s i)
  /-- Smooth longitudinal height functions. -/
  height : ∀ s, Strand s → Param × ℝ → ℝ
  /-- Smoothness of each height function. -/
  contDiff_height : ∀ s i, ContDiff ℝ ∞ (height s i)
  /-- Continuous infinitesimal input center trajectories. -/
  center : ∀ s, Center s → Param → ℝ
  /-- Continuity of each center trajectory. -/
  continuous_center : ∀ s j, Continuous (center s j)

attribute [instance] LevelRefinementPackage.instNormedAddCommGroup
  LevelRefinementPackage.instNormedSpace LevelRefinementPackage.instFiniteStage
  LevelRefinementPackage.instFiniteStrand LevelRefinementPackage.instFiniteCenter

namespace LevelRefinementPackage

variable (L : LevelRefinementPackage)

/-- Common good levels across all stages of `L`. -/
def commonLevels : Set (L.Param × ℝ) :=
  commonGoodLevels L.collar L.domain L.height L.center

/-- Openness of `L.commonLevels`. -/
theorem isOpen_commonLevels : IsOpen L.commonLevels :=
  isOpen_commonGoodLevels L.isOpen_collar L.isCompact_domain L.contDiff_height L.continuous_center

/-- Every parameter admits a common good level with contractible level nerve. -/
theorem cover_and_contractible (p : L.Param) :
    (∃ t : ℝ, (p, t) ∈ L.commonLevels) ∧
      ContractibleSpace |levelNerve (Set.ofPred fun t : ℝ => (p, t) ∈ L.commonLevels)| :=
  commonGoodLevels_cover_and_contractible L.isOpen_collar L.collar_nonempty
    L.isCompact_domain L.contDiff_height p

/-- Every stage `s : L.Stage` receives a Čech–singular quasi-isomorphism from
`L.commonLevels` commuting with the forget-levels augmentation. -/
theorem stage_quasiIso (k : Type) [CommRing k] (s : L.Stage) :
    let hC := L.isOpen_commonLevels
    let hS := isOpen_goodLevels L.isOpen_collar (L.isCompact_domain s)
      (L.contDiff_height s) (L.continuous_center s)
    let hsub : L.commonLevels ⊆ goodLevels L.collar (L.domain s) (L.height s) (L.center s) :=
      iInter_subset _ s
    let refMap := cechTotalMap (fixedLevelOpen (B := TopCat.of L.Param) _ hC)
      (fixedLevelOpen (B := TopCat.of L.Param) _ hS) (𝟙 (TopCat.of L.Param))
      (mapsTo_fixedLevelOpen hC hS hsub) (ModuleCat.of k k)
    QuasiIso (cechTotalAugmentation (fixedLevelOpen (B := TopCat.of L.Param) _ hC)
        (ModuleCat.of k k)) ∧
      QuasiIso refMap ∧
      refMap ≫ cechTotalAugmentation (fixedLevelOpen (B := TopCat.of L.Param) _ hS)
          (ModuleCat.of k k) =
        cechTotalAugmentation (fixedLevelOpen (B := TopCat.of L.Param) _ hC)
          (ModuleCat.of k k) :=
  commonGoodLevels_stage_quasiIso_roof L.isOpen_collar L.collar_nonempty
    L.isCompact_domain L.contDiff_height L.continuous_center s

end LevelRefinementPackage

end LevelsAndRefinement

/-! ## Section 5: Master Meridional Lift & Collar Reduction Unifying Assembly -/

section MasterAssembly

open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.MatchingModel ExoticS4.DGCat
  ExoticS4.Strict ExoticS4.Gl2.Annular

/-- Master bundled system unifying all 13 `Meridional*` leaf modules into a single
end-to-end meridional lift, movie-grid, foam-family, bank-face, collar-reduction,
varying-exterior, and level-refinement package. -/
structure MeridionalLiftCollarSystem (R₀ k : Type)
    [CommRing R₀] [Invertible (2 : R₀)] [CommRing k] [Algebra k R₀] where
  /-- Section 1–2 geometric core-lift & aperture-grid package (`MeridionalCut`,
  `MeridionalSlabs`, `MeridionalCoreLift`, `MeridionalLiftSewing`, `MeridionalLiftChains`,
  `MeridionalExteriorPlacement`, `MeridionalMovieGrid`). -/
  grid : ExteriorFoamGridPackage
  /-- Section 3 matching-disk bank parameters (`MeridionalBankFaces`). -/
  pigments : Pigments R₀
  /-- Transcendence of the pigment variable `T` over `k`. -/
  transcendental : Transcendental k pigments.teeVal
  /-- Half-strand count of the matching disk. -/
  halfStrands : ℕ
  /-- Reference matching for `matchingDisk`. -/
  matching : Matching halfStrands
  /-- Section 3 DG-category collar-reduction package (`MeridionalFoamFamilies`,
  `MeridionalCollarReduction`, `MeridionalExteriorFamilies`). -/
  collar : CollarExteriorReductionPackage k
  /-- Compatibility of the Thom model between the geometric grid and collar package. -/
  thom_eq : collar.thom = grid.core.thom
  /-- Compatibility of the aperture radius between the geometric grid and collar package. -/
  radius_eq : collar.radius = grid.radius
  /-- Section 4 multi-stage smooth strand level-refinement hierarchy (`MeridionalLevels`,
  `MeridionalRefinement`). -/
  levels : LevelRefinementPackage

namespace MeridionalLiftCollarSystem

variable {R₀ k : Type} [CommRing R₀] [Invertible (2 : R₀)] [CommRing k] [Algebra k R₀]
  (S : MeridionalLiftCollarSystem R₀ k)

/-- Master Theorem 1 (Geometry, Slabs, Core Lift & Movie Grid Coherence):
simultaneously certifies two-slab sewing of `footLift` into `coreCylinderLift`,
disjointness of the two third-separation foot balls, stationary outer collar,
closed-embedded interior apertures, 6-patch ↔ 2-slab homeomorphism, and invertibility
of `liftChainIso` on the four-foot cylinder. -/
theorem master_geometry_and_lift_coherence (t : I) :
    sewLifts (fun _ : Bool => S.grid.core.slabGerm) S.grid.core.slabGerm_matchMeridians =
        S.grid.core.globalGerm ∧
      (∀ z : Disk, ¬ (‖(z : ℂ) - S.grid.core.posFoot‖ <
          ‖(S.grid.core.posFoot : ℂ) - S.grid.core.negFoot‖ / 3 ∧
        ‖(z : ℂ) - S.grid.core.negFoot‖ <
          ‖(S.grid.core.posFoot : ℂ) - S.grid.core.negFoot‖ / 3)) ∧
      (∀ (s : I) (u : Circle) (z : Disk), S.grid.core.cutoff ≤ ‖(z : ℂ)‖ →
        S.grid.core.globalLift.path (s, t, u, z) = S.grid.core.thom.zero ∧
          S.grid.core.globalLift.collapse (t, u, z) = OnePoint.infty) ∧
      (IsClosedEmbedding (coreInputs S.grid.radius) ∧
        ∀ u, ‖((coreInputs S.grid.radius u).2 : ℂ)‖ < 1) ∧
      ((liftChainIso S.grid.core.thom
          (coreCylinder S.grid.core.posFoot S.grid.core.negFoot) k).hom ≫
        (liftChainIso S.grid.core.thom
          (coreCylinder S.grid.core.posFoot S.grid.core.negFoot) k).inv = 𝟙 _) ∧
      Circle.degree (longitude (coreInterval S.grid.core.posFoot true)) +
        Circle.degree (longitude (coreInterval S.grid.core.negFoot false)) = 0 := by
  refine ⟨S.grid.core.sewLifts_slabGerm_eq_globalGerm,
    S.grid.core.foot_balls_disjoint,
    fun s u z hz => S.grid.core.outer_collar_stationary s t u z hz,
    S.grid.inputs_closedEmbedding_and_interior,
    (liftChainIso_invertible S.grid.core.thom _ k).1,
    ?_⟩
  simp [coreInterval_degree]

/-- Master Theorem 2 (Bank Faces, Collar Reduction & Varying-Exterior Coherence):
simultaneously certifies matching-disk bank-face quasi-isomorphism and crossing
annihilation, `readCollar` quasi-isomorphism and cone acyclicity, strict chain-map right
inverses for both fixed-presentation `sewCollar` and varying-exterior `placeFamilyCollar`,
and radius-recut invariance of `sewCollar`. -/
theorem master_bank_collar_and_exterior_coherence (r' : I) (q : ℤ) :
    (∀ a b : Matching S.halfStrands,
      ((Bimodule.rightUnitHom (Bimodule.diagonal (matchingDisk S.transcendental S.matching))).app
        a b).QuasiIso) ∧
    (∀ (a b c d : Matching S.halfStrands) (i j l n : ℤ)
      (f : Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching a i ⟶
        Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching b j)
      (g : Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching b j ⟶
        Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching c l)
      (h : Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching c l ⟶
        Gl2.Annular.MeridionalBank.bank (k := k) S.pigments S.matching d n),
      let MD := matchingDisk S.transcendental S.matching
      let ΔD := Bimodule.diagonal MD
      ((Bimodule.rightUnitHom ΔD).app a d).f
        (((ΔD.tensor ΔD).obj a d).d (crossingWord (MD.coyoneda d) (ΔD.left a)
          (Gl2.Annular.MeridionalBank.read S.pigments S.transcendental S.matching h)
          (Gl2.Annular.MeridionalBank.read S.pigments S.transcendental S.matching g)
          (Gl2.Annular.MeridionalBank.read S.pigments S.transcendental S.matching f))) = 0) ∧
    (readCollar S.collar.bend).QuasiIso ∧
    (∀ v w, (GComplex.cone (readCollar S.collar.bend)).d (v, w) = 0 →
      (GComplex.cone (readCollar S.collar.bend)).d (collarStep S.collar.bend (v, w)) = (v, w)) ∧
    (reopenSewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q ≫
        sewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q = 𝟙 _) ∧
    (reopenFamilyCollar S.collar.thom S.collar.bend S.collar.radius q ≫
        placeFamilyCollar S.collar.thom S.collar.bend S.collar.radius q = 𝟙 _) ∧
    (let recut := movieGridIso S.collar.thom S.collar.surface S.collar.radius ≪≫
        (movieGridIso S.collar.thom S.collar.surface r').symm
      let F := AlgebraicTopology.singularChainComplexFunctor (CochainComplex (ModuleCat k) ℤ)
      (F.obj ((barTensor (S.collar.dgCat.coyoneda S.collar.tgt)
        (S.collar.dgCat.yoneda S.collar.src)).quantumCochains q)).map recut.hom ≫
        sewCollar S.collar.bend S.collar.thom S.collar.surface r' q =
      sewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q) := by
  refine ⟨fun a b => bank_rightUnit_quasiIso S.pigments S.transcendental S.matching a b,
    fun _ _ _ _ _ _ _ _ f g h =>
      bank_contract_crossing_boundary S.pigments S.transcendental S.matching f g h,
    (readCollar_and_reopenCollar_quasiIso S.collar.bend).1,
    fun v w h => cone_readCollar_acyclic S.collar.bend v w h,
    reopenSewCollar_comp_sewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q,
    reopenFamilyCollar_comp_placeFamilyCollar S.collar.thom S.collar.bend S.collar.radius q,
    ?_⟩
  exact sewCollar_recut S.collar.bend S.collar.thom S.collar.surface S.collar.radius r' q

/-- Master Theorem 3 (Level Hierarchy, Refinement Roofs & Clearance Coherence):
simultaneously certifies contractibility of every common-good-level fiber, Čech–singular
quasi-isomorphism roofs to every stage `s : S.levels.Stage`, longitudinal `1/6`-margin
clearance of the middle-third apertures, and the radius-clearance vs. center-clearance
dichotomy. -/
theorem master_level_refinement_and_clearance_coherence :
    (∀ p : S.levels.Param,
      (∃ t : ℝ, (p, t) ∈ S.levels.commonLevels) ∧
        ContractibleSpace |levelNerve (Set.ofPred fun t : ℝ => (p, t) ∈ S.levels.commonLevels)|) ∧
    (∀ s : S.levels.Stage,
      let hC := S.levels.isOpen_commonLevels
      let hS := isOpen_goodLevels S.levels.isOpen_collar (S.levels.isCompact_domain s)
        (S.levels.contDiff_height s) (S.levels.continuous_center s)
      let hsub : S.levels.commonLevels ⊆
          goodLevels S.levels.collar (S.levels.domain s) (S.levels.height s) (S.levels.center s) :=
        iInter_subset _ s
      let refMap := cechTotalMap (fixedLevelOpen (B := TopCat.of S.levels.Param) _ hC)
        (fixedLevelOpen (B := TopCat.of S.levels.Param) _ hS) (𝟙 (TopCat.of S.levels.Param))
        (mapsTo_fixedLevelOpen hC hS hsub) (ModuleCat.of k k)
      QuasiIso (cechTotalAugmentation
          (fixedLevelOpen (B := TopCat.of S.levels.Param) _ hC) (ModuleCat.of k k)) ∧
        QuasiIso refMap ∧
        refMap ≫ cechTotalAugmentation
            (fixedLevelOpen (B := TopCat.of S.levels.Param) _ hS) (ModuleCat.of k k) =
          cechTotalAugmentation
            (fixedLevelOpen (B := TopCat.of S.levels.Param) _ hC) (ModuleCat.of k k)) ∧
    (∃ (c r u t : ℝ), 0 < r ∧ 0 < c - r ∧ c + r < 1 ∧
      0 < u ∧ u < 1 ∧ 0 < t ∧ t < 1 ∧ c ≠ t ∧ c + r * u = t) ∧
    (∀ {c r t u : ℝ}, 0 ≤ r → r < abs (t - c) → abs u ≤ 1 → c + r * u ≠ t) :=
  ⟨fun p => S.levels.cover_and_contractible p,
    fun s => S.levels.stage_quasiIso k s,
    center_clearance_can_fail_under_insertion,
    fun hr hclear hu => (radius_clearance_preserved_under_insertion hr hclear hu).2.2⟩

/-- End-to-end flagship summary theorem uniting all 13 `Meridional*` leaf modules from a
single `MeridionalLiftCollarSystem` together with any open covering level relation `G` on
the global lift space `FramedLift S.collar.thom S.collar.surface`. -/
theorem master_end_to_end_assembly (t : I) (r' : I) (q : ℤ)
    {G : Set (FramedLift S.collar.thom S.collar.surface × ℝ)} (hG : IsOpen G)
    (hcov : ∀ L : FramedLift S.collar.thom S.collar.surface, ∃ lvl : ℝ, (L, lvl) ∈ G) :
    let h := sewMovieGrid S.collar.thom S.collar.surface S.collar.radius
    let Ggrid : Set (CoverLifts S.collar.thom S.collar.surface (moviePatch S.collar.radius) × ℝ) :=
      (Prod.map h id) ⁻¹' G
    have hGgrid : IsOpen Ggrid := hG.preimage (h.continuous.prodMap continuous_id)
    let chains :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj (ModuleCat.of k k)
    (sewLifts (fun _ : Bool => S.grid.core.slabGerm) S.grid.core.slabGerm_matchMeridians =
        S.grid.core.globalGerm) ∧
    (∀ (s : I) (u : Circle) (z : Disk), S.grid.core.cutoff ≤ ‖(z : ℂ)‖ →
      S.grid.core.globalLift.path (s, t, u, z) = S.grid.core.thom.zero ∧
        S.grid.core.globalLift.collapse (t, u, z) = OnePoint.infty) ∧
    (readCollar S.collar.bend).QuasiIso ∧
    (reopenSewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q ≫
        sewCollar S.collar.bend S.collar.thom S.collar.surface S.collar.radius q = 𝟙 _) ∧
    (reopenFamilyCollar S.collar.thom S.collar.bend S.collar.radius q ≫
        placeFamilyCollar S.collar.thom S.collar.bend S.collar.radius q = 𝟙 _) ∧
    (∀ p : S.levels.Param,
      ContractibleSpace
        |levelNerve (Set.ofPred fun lvl : ℝ => (p, lvl) ∈ S.levels.commonLevels)|) ∧
    ((cechTotalIsoOfHomeo h hG k).hom ≫
        cechTotalAugmentation
          (fixedLevelOpen (B := TopCat.of (FramedLift S.collar.thom S.collar.surface)) G hG)
          (ModuleCat.of k k) =
      cechTotalAugmentation
        (fixedLevelOpen
          (B := TopCat.of (CoverLifts S.collar.thom S.collar.surface (moviePatch S.collar.radius)))
          Ggrid hGgrid)
        (ModuleCat.of k k) ≫
      chains.map (movieGridIso S.collar.thom S.collar.surface S.collar.radius).hom) ∧
    ((movieGridRecutHomeomorph S.collar.thom S.collar.surface S.collar.radius r').trans
      (movieGridRecutHomeomorph S.collar.thom S.collar.surface r' S.collar.radius) =
        Homeomorph.refl _) := by
  intro h Ggrid hGgrid chains
  have h1 := S.master_geometry_and_lift_coherence t
  have h2 := S.master_bank_collar_and_exterior_coherence r' q
  have h3 := S.master_level_refinement_and_clearance_coherence
  have h4 := movieGrid_levelResolution_coherence S.collar.thom S.collar.surface
    S.collar.radius hG hcov k
  refine ⟨h1.1, h1.2.2.1, h2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    fun p => (h3.1 p).2, h4.2.2, ?_⟩
  rw [movieGridRecutHomeomorph_trans, movieGridRecutHomeomorph_refl]

end MeridionalLiftCollarSystem

end MasterAssembly

end ExoticS4.Annular.MeridionalLiftCollarAssembly
