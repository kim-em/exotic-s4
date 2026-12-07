import ExoticS4.Paper.Manifold.OpenGlueNativeQuotient

/-!
# Reading a crossing in the open gluing

A passage enters the right piece at one component, crosses to another, and
returns through the left piece. Once both vertex groups die, its image depends
only on the ordered pair of components (X l.844–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.OpenGlue

local notation "cl" => Path.Homotopic.Quotient.mk

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {e : OpenPartialHomeomorph M N} {κ : Type*} (C : OverlapComponents e κ)

private abbrev rightMap (e : OpenPartialHomeomorph M N) : C(N, OpenGlue e) := ⟨inr e, continuous_inr⟩

private abbrev alongLeft {x : M} {j : κ} (u : C.regions j) (l : Path x u.val) :
    Path (inl e x) (inr e (e u.val)) :=
  (l.map continuous_inl).cast rfl (inl_eq_inr (C.region_subset_source j u.property)).symm

/-- The actual based passage loop enters at `u`, traverses the given path in
the right piece, and returns along the reversed left tail from `v`. -/
def crossingLoop {x : M} {i j : κ} (u : C.regions i) (v : C.regions j)
    (l : Path x u.val) (d : Path (e u.val) (e v.val)) (r : Path x v.val) :
    Loops (OpenGlue e) (inl e x) :=
  toLoop (cl (alongLeft C u l) ▷ (cl d).map (rightMap e) ▷ (cl (alongLeft C v r)).symm)

private abbrev connectorAt {x : M} {y : N} {j : κ} (u : C.regions j)
    (l : Path x u.val) (r : Path y (e u.val)) : Arrow (inl e x) (inr e y) :=
  cl (alongLeft C u l) ▷ ((cl r).map (rightMap e)).symm

private theorem left_difference {x : M} {j : κ} (u : C.regions j) (l l' : Path x u.val) :
    toLoop (cl (alongLeft C u l) ▷ (cl (alongLeft C u l')).symm) =
      leftLoops e x (toLoop ((cl l) ▷ (cl l').symm)) := by
  apply toPathClass_injective
  simp only [leftLoops, mapLoops, toPathClass_mapBasedLoops, toPathClass_toLoop,
    map_trans, map_rev]
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  erw [rev_refl, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rfl

private theorem connector_difference {X : Type*} [TopologicalSpace X] {x y z : X}
    (l l' : Arrow x z) (r r' : Arrow y z) (k : Arrow x y) :
    toLoop (l ▷ r.symm ▷ k.symm) =
      toLoop (l ▷ l'.symm) * toLoop (l' ▷ r'.symm ▷ k.symm) * toLoop (k ▷ r' ▷ r.symm ▷ k.symm) := by
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

private abbrev regionRight (i : κ) : C(C.regions i, N) :=
  ⟨fun z ↦ e z.val, e.continuousOn.comp_continuous continuous_subtypeVal
    (fun z ↦ C.region_subset_source i z.property)⟩

private theorem along_component {x : M} {j : κ} {u v : C.regions j} (s : Path u v) (l : Path x u.val) :
    Path.Homotopic.Quotient.mk (alongLeft C v (l.trans (s.map continuous_subtypeVal))) =
      cl (alongLeft C u l) ▷ (cl (s.map (regionRight C j).continuous)).map (rightMap e) := by
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans]
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  simp only [alongLeft, Path.cast_coe, Path.map_coe, Path.trans_apply, Function.comp_apply]
  split_ifs
  · rfl
  · exact inl_eq_inr (C.region_subset_source j (s _).property)

private theorem connector_slide {x : M} {y : N} {j : κ} {u v : C.regions j} (s : Path u v)
    (l : Path x u.val) (r : Path y (e u.val)) :
    connectorAt C v (l.trans (s.map continuous_subtypeVal)) (r.trans (s.map (regionRight C j).continuous)) =
      connectorAt C u l r := by
  simp only [connectorAt, along_component, Path.Homotopic.Quotient.mk_trans, map_trans, rev_trans,
    Path.Homotopic.Quotient.trans_assoc, right_cancelled]

variable [PathConnectedSpace M] [PathConnectedSpace N]
  (x : M) (y : N) (p : ∀ j, C.regions j) (pref : κ)
  (a : ∀ j, Path x (p j)) (b : ∀ j, Path y (e (p j)))

local notation "P" => starCover C x y p pref a b
private abbrev preferredArrow : Arrow (inl e x) (inr e y) := (P).connectingPath () pref

local notation "K" => preferredArrow C x y p pref a b

private theorem connector_mark (j : κ) :
    connectorAt C (p j) (a j) (b j) = (P).connectingPath () j := by
  rw [starCover_connectingPath]
  unfold connectorAt
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans]
  rfl

variable {G : Type*} [Group G] (φ : Loops (OpenGlue e) (inl e x) →* G)
  (hleft : φ.comp (leftLoops e x) = 1) (hright : φ.comp (rightLoops e (x := x) (y := y) ((starCover C x y p pref a b).connectingPath () pref)) = 1)
include hleft hright

private theorem read_connector {j : κ} (u : C.regions j) (l : Path x u.val) (r : Path y (e u.val)) :
    φ (toLoop (connectorAt C u l r ▷ (K).symm)) = φ ((P).stableLetter () j) := by
  let : PathConnectedSpace (C.regions j) := isPathConnected_iff_pathConnectedSpace.mp (C.isPathConnected j)
  let s := PathConnectedSpace.somePath (p j) u
  let l' := (a j).trans (s.map continuous_subtypeVal)
  let r' := (b j).trans (s.map (regionRight C j).continuous)
  have hc : connectorAt C u l' r' = (P).connectingPath () j :=
    (connector_slide C s (a j) (b j)).trans (connector_mark C x y p pref a b j)
  have hl : φ (toLoop (cl (alongLeft C u l) ▷ (cl (alongLeft C u l')).symm)) = 1 := by
    rw [left_difference]
    exact DFunLike.congr_fun hleft _
  have hr : φ (toLoop (K ▷ (cl r').map (rightMap e) ▷ ((cl r).map (rightMap e)).symm ▷ (K).symm)) = 1 := by
    have h := DFunLike.congr_fun hright (toLoop (cl r' ▷ (cl r).symm))
    change φ (toLoop (K ▷ (cl r' ▷ (cl r).symm).map (rightMap e) ▷ (K).symm)) = 1 at h
    simpa only [map_trans, map_rev, Path.Homotopic.Quotient.trans_assoc] using h
  have hm := congrArg φ (connector_difference (cl (alongLeft C u l)) (cl (alongLeft C u l'))
    ((cl r).map (rightMap e)) ((cl r').map (rightMap e)) K)
  erw [map_mul, map_mul, hl, hr, one_mul, mul_one] at hm
  change φ (toLoop ((cl (alongLeft C u l) ▷ ((cl r).map (rightMap e)).symm) ▷ (K).symm)) = _
  erw [Path.Homotopic.Quotient.trans_assoc, hm]
  change φ (toLoop (cl (alongLeft C u l') ▷ ((cl r').map (rightMap e)).symm ▷ (K).symm)) = _
  erw [← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (fun z ↦ φ (toLoop (z ▷ (K).symm))) hc

/-- After both vertex groups die, crossing from component `i` to component `j`
reads the stable letter of `i` times the inverse stable letter of `j`.
The crossing points and all three paths are arbitrary. -/
theorem crossingLoop_read {i j : κ} (u : C.regions i) (v : C.regions j) (l : Path x u.val)
    (d : Path (e u.val) (e v.val)) (r : Path x v.val) :
    φ (crossingLoop C u v l d r) = φ ((P).stableLetter () i) * (φ ((P).stableLetter () j))⁻¹ := by
  let t := PathConnectedSpace.somePath y (e u.val)
  have hi := read_connector C x y p pref a b φ hleft hright u l t
  have hj := read_connector C x y p pref a b φ hleft hright v r (t.trans d)
  rw [← hi, ← hj, ← map_inv, ← map_mul]
  apply congrArg φ
  apply toPathClass_injective
  simp only [crossingLoop, connectorAt, toPathClass_mul, toPathClass_inv, toPathClass_toLoop,
    Path.Homotopic.Quotient.mk_trans, map_trans, rev_trans, rev_rev, Path.Homotopic.Quotient.trans_assoc,
    left_cancelled]

/-- From the preferred component to `j`, the passage reads the inverse letter. -/
theorem crossingLoop_from_preferred {j : κ} (u : C.regions pref) (v : C.regions j) (l : Path x u.val)
    (d : Path (e u.val) (e v.val)) (r : Path x v.val) :
    φ (crossingLoop C u v l d r) = (φ ((P).stableLetter () j))⁻¹ := by
  have hp : φ ((P).stableLetter () pref) = 1 := (congrArg φ ((P).stableLetter_preferred ())).trans φ.map_one
  simpa only [hp, one_mul] using crossingLoop_read C x y p pref a b φ hleft hright u v l d r

/-- Returning to the preferred component reads the stable letter positively. -/
theorem crossingLoop_to_preferred {i : κ} (u : C.regions i) (v : C.regions pref) (l : Path x u.val)
    (d : Path (e u.val) (e v.val)) (r : Path x v.val) :
    φ (crossingLoop C u v l d r) = φ ((P).stableLetter () i) := by
  have hp : φ ((P).stableLetter () pref) = 1 := (congrArg φ ((P).stableLetter_preferred ())).trans φ.map_one
  simpa only [hp, inv_one, mul_one] using crossingLoop_read C x y p pref a b φ hleft hright u v l d r

/-- A crossing returning to the same overlap component has trivial image. -/
theorem crossingLoop_same {j : κ} (u v : C.regions j) (l : Path x u.val)
    (d : Path (e u.val) (e v.val)) (r : Path x v.val) :
    φ (crossingLoop C u v l d r) = 1 := by
  simpa using crossingLoop_read C x y p pref a b φ hleft hright u v l d r

end ExoticS4.OpenGlue
