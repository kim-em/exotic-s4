import ExoticS4.Lib.HomotopySphere.VanKampen.ClosedHandles
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Category.TopCat.DisjointOpens
import TauCeti.AlgebraicTopology.Disk

/-! # An explicit ball with finitely many product handles

For the abstract handlebody in X 1489–1496, attach square-cross-section
one-handles to pairwise disjoint rectangles in the top face of a cube.
The construction is a topological pushout, with actual embedded closed
handles. No ambient manifold or regular-neighborhood theorem is used.
-/

open Set Topology CategoryTheory CategoryTheory.Limits
open scoped unitInterval ContinuousMap

namespace ExoticS4.KnotBar.ExplicitHandlebody

/-- A square transverse disk for the cubical handle construction (X 1489–1496). -/
abbrev Disk := unitInterval × unitInterval

/-- The interior centre of the transverse disk (X 1493–1495). -/
noncomputable def diskCenter : Disk := (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)

/-- The cubical zero-handle (X 1489–1496). -/
abbrev Cube := Disk × unitInterval

/-- The transverse square is a genuine topological two-disk (X 1489–1496). -/
noncomputable def diskHomeomorph : Disk ≃ₜ TopCat.disk 2 :=
  (Homeomorph.piFinTwo (fun _ => unitInterval)).symm.trans (TauCeti.diskHomeomorphCube 2).symm

/-- The three interval coordinates of the zero-handle (X 1489–1496). -/
def cubeCoordinates : Cube ≃ₜ (Fin 3 → unitInterval) where
  toFun q := ![q.1.1, q.1.2, q.2]
  invFun f := ((f 0,f 1),f 2)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by fin_cases i <;> fun_prop
  continuous_invFun := by fun_prop

/-- The cubical zero-handle is a genuine topological three-ball (X 1489–1496). -/
noncomputable def cubeHomeomorph : Cube ≃ₜ TopCat.disk 3 :=
  cubeCoordinates.trans (TauCeti.diskHomeomorphCube 3).symm

/-- The index of the two attaching feet of a handle (X 1489–1496). -/
def footIndex {g : ℕ} (i : Fin g) (b : Bool) : ℕ := 2 * i.val + b.toNat

/-- The disjoint attaching rectangles lie in the interior of the top face.
The second foot reverses the transverse coordinate for the orientable
attachment (X 1489–1496). -/
noncomputable def foot {g : ℕ} (i : Fin g) (b : Bool) (q : Disk) : Cube :=
  ((⟨(3 * (footIndex i b : ℝ) + 1 + q.1) / (6 * (g + 1)), by
      constructor
      · exact div_nonneg (by linarith [q.1.property.1,
          (show (0 : ℝ) ≤ (footIndex i b : ℝ) from Nat.cast_nonneg _)])
          (by positivity)
      · have hi := i.isLt
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq := q.1.property.2
        apply (div_le_one (by positivity : (0 : ℝ) < 6 * (g + 1))).mpr
        have hk : footIndex i b ≤ 2 * g := by dsimp [footIndex]; omega
        have hk' : (footIndex i b : ℝ) ≤ 2 * g := by exact_mod_cast hk
        linarith⟩,
    ⟨(((if b then unitInterval.symm q.2 else q.2 : unitInterval) : ℝ) + 1) / 3, by
      have ht := (if b then unitInterval.symm q.2 else q.2).property
      constructor <;> linarith [ht.1, ht.2]⟩), 1)

/-- The actual attaching feet lie on the boundary of the three-ball
(X 1489–1496). -/
theorem foot_mem_boundary {g : ℕ} (i : Fin g) (b : Bool) (q : Disk) :
    cubeHomeomorph (foot i b q) ∈ range (TopCat.diskBoundaryInclusion 3) := by
  apply (TauCeti.diskHomeomorphCube_mem_boundary_iff _).mp
  simpa [cubeHomeomorph] using
    (show cubeCoordinates (foot i b q) ∈ _root_.Cube.boundary (Fin 3) from ⟨2, Or.inr rfl⟩)

/-- All attaching feet are jointly injective, including their closed edges
(X 1489–1496). -/
theorem foot_injective (g : ℕ) :
    Function.Injective (fun p : (Fin g × Bool) × Disk => foot p.1.1 p.1.2 p.2) := by
  rintro ⟨⟨i,b⟩,q⟩ ⟨⟨j,c⟩,p⟩ h
  have hx := congrArg (fun w : Cube => (w.1.1 : ℝ)) h
  have hy := congrArg (fun w : Cube => (w.1.2 : ℝ)) h
  have hd : (6 * (g + 1) : ℝ) ≠ 0 := by positivity
  have hx' : 3 * (footIndex i b : ℝ) + 1 + q.1 =
      3 * (footIndex j c : ℝ) + 1 + p.1 := (div_left_inj₀ hd).mp hx
  have hk : footIndex i b = footIndex j c := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hstep : (footIndex i b : ℝ) + 1 ≤ footIndex j c := by exact_mod_cast hlt
      linarith [q.1.property.2, p.1.property.1]
    · have hstep : (footIndex j c : ℝ) + 1 ≤ footIndex i b := by exact_mod_cast hgt
      linarith [p.1.property.2, q.1.property.1]
  have hij : i = j := Fin.ext (by
    cases b <;> cases c <;> simp [footIndex] at hk <;> omega)
  have hbc : b = c := by
    cases b <;> cases c <;> simp_all [footIndex]
  apply Prod.ext (Prod.ext hij hbc)
  apply Prod.ext
  · exact Subtype.ext (by rw [hk] at hx'; linarith)
  · apply Subtype.ext
    subst c
    cases b
    · change ((q.2 : ℝ) + 1) / 3 = ((p.2 : ℝ) + 1) / 3 at hy
      linarith
    · change ((1 - (q.2 : ℝ)) + 1) / 3 = ((1 - (p.2 : ℝ)) + 1) / 3 at hy
      linarith

/-- All attaching feet as one continuous map (X 1489–1496). -/
noncomputable def attachingMap (g : ℕ) : C((Fin g × Bool) × Disk, Cube) :=
  ⟨fun p => foot p.1.1 p.1.2 p.2, continuous_prod_of_discrete_left.mpr fun ⟨i,b⟩ => by
    cases b <;> dsimp [foot] <;> fun_prop⟩

/-- The two ends of all closed product handles (X 1489–1496). -/
def endMap (g : ℕ) : C((Fin g × Bool) × Disk, Fin g × (Disk × unitInterval)) :=
  ⟨fun p => (p.1.1, (p.2, if p.1.2 then 1 else 0)), by
    have ht : Continuous (fun b : Bool => (if b then 1 else 0 : unitInterval)) :=
      continuous_of_discreteTopology
    exact continuous_fst.fst.prodMk (continuous_snd.prodMk (ht.comp continuous_fst.snd))⟩

/-- The distinct ends of the product handles are jointly embedded
(X 1489–1496). -/
theorem endMap_injective (g : ℕ) : Function.Injective (endMap g) := by
  rintro ⟨⟨i,b⟩,q⟩ ⟨⟨j,c⟩,p⟩ h
  have hi : i = j := congrArg Prod.fst h
  have hq : q = p := congrArg (fun z => z.2.1) h
  have hb : (if b then 1 else 0 : unitInterval) = (if c then 1 else 0) :=
    congrArg (fun z => z.2.2) h
  have hbc : b = c := by cases b <;> cases c <;> simp_all
  exact Prod.ext (Prod.ext hi hbc) hq

/-- The attaching rectangles form a closed embedding (X 1489–1496). -/
theorem attachingMap_isClosedEmbedding (g : ℕ) : IsClosedEmbedding (attachingMap g) :=
  (attachingMap g).continuous.isClosedEmbedding (foot_injective g)

/-- The end disks form a closed embedding in the disjoint handles (X 1489–1496). -/
theorem endMap_isClosedEmbedding (g : ℕ) : IsClosedEmbedding (endMap g) :=
  (endMap g).continuous.isClosedEmbedding (endMap_injective g)

/-- The abstract ball with `g` handles, defined by its explicit attaching maps
(X 1489–1496). No boundary parametrization is part of this definition. -/
noncomputable def space (g : ℕ) : TopCat :=
  pushout (TopCat.ofHom (attachingMap g)) (TopCat.ofHom (endMap g))

/-- The inclusion of the cubical zero-handle (X 1489–1496). -/
noncomputable def coreInclusion (g : ℕ) : TopCat.of Cube ⟶ space g :=
  pushout.inl _ _

/-- The inclusion of the disjoint closed one-handles (X 1489–1496). -/
noncomputable def handlesInclusion (g : ℕ) :
    TopCat.of (Fin g × (Disk × unitInterval)) ⟶ space g := pushout.inr _ _

private theorem pushoutSquare (g : ℕ) : IsPushout (TopCat.ofHom (attachingMap g))
    (TopCat.ofHom (endMap g)) (coreInclusion g) (handlesInclusion g) :=
  IsPushout.of_hasPushout _ _

/-- The quotient space is compact (X 1489–1496). -/
noncomputable instance (g : ℕ) : CompactSpace (space g) :=
  TauCeti.TopCat.compactSpace_of_isPushout (pushoutSquare g)

/-- The quotient space is Hausdorff (X 1489–1496). -/
noncomputable instance (g : ℕ) : T2Space (space g) :=
  TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding (pushoutSquare g)
    (attachingMap_isClosedEmbedding g) (endMap_isClosedEmbedding g)

/-- The zero-handle is embedded as a closed subset (X 1489–1496). -/
theorem coreInclusion_isClosedEmbedding (g : ℕ) : IsClosedEmbedding (coreInclusion g) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (pushoutSquare g)
    (endMap_isClosedEmbedding g)

/-- The closed one-handles are jointly embedded (X 1489–1496). -/
theorem handlesInclusion_isClosedEmbedding (g : ℕ) : IsClosedEmbedding (handlesInclusion g) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (pushoutSquare g).flip
    (attachingMap_isClosedEmbedding g)

/-- The actual closed product map of one handle (X 1489–1496). -/
noncomputable def handle (g : ℕ) (i : Fin g) : C(Disk × unitInterval, space g) :=
  ⟨fun p => handlesInclusion g (i,p), (handlesInclusion g).hom.continuous.comp
    (continuous_const.prodMk continuous_id)⟩

/-- Each product handle is embedded (X 1489–1496). -/
theorem handle_isEmbedding (g : ℕ) (i : Fin g) : IsEmbedding (handle g i) :=
  (handle g i).continuous.isClosedEmbedding
    (fun _ _ h => (Prod.mk.inj ((handlesInclusion_isClosedEmbedding g).injective h)).2)
    |>.isEmbedding

/-- Distinct closed handles have disjoint images, including their ends
(X 1489–1496). -/
theorem handle_disjoint (g : ℕ) :
    Pairwise fun i j => Disjoint (range (handle g i)) (range (handle g j)) := by
  intro i j hij
  exact disjoint_left.mpr fun _ ⟨p,hp⟩ ⟨q,hq⟩ =>
    hij (congrArg Prod.fst ((handlesInclusion_isClosedEmbedding g).injective
      (hp.trans hq.symm)))

/-- A handle meets the zero-handle exactly at its two end disks
(X 1489–1496). -/
theorem handle_mem_core_iff (g : ℕ) (i : Fin g) (p : Disk × unitInterval) :
    handle g i p ∈ range (coreInclusion g) ↔ p.2 = 0 ∨ p.2 = 1 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨⟨⟨j,b⟩,q⟩,_,he⟩ := (TauCeti.TopCat.inl_eq_inr_iff_of_isPushout
      (pushoutSquare g) (foot_injective g) x (i,p)).mp hx
    have ht : (if b then 1 else 0 : unitInterval) = p.2 := congrArg (fun z => z.2.2) he
    cases b <;> simp_all
  · rcases p with ⟨q,t⟩
    change t = 0 ∨ t = 1 → _
    rintro (rfl | rfl)
    · exact ⟨foot i false q, (pushoutSquare g).w_apply ((i,false),q)⟩
    · exact ⟨foot i true q, (pushoutSquare g).w_apply ((i,true),q)⟩

/-- The explicit closed decomposition consumed by the handle van Kampen theorem
(X 1489–1496). All fields are proved from the attaching maps. -/
noncomputable def decomposition (g : ℕ) :
    OAI.AlgebraicTopology.VanKampen.ClosedHandles (Fin g) Disk (space g) where
  core := range (coreInclusion g)
  isCompact_core := isCompact_range (coreInclusion g).hom.continuous
  handle := handle g
  embedding := handle_isEmbedding g
  disjoint := handle_disjoint g
  attaches := handle_mem_core_iff g
  covers x := by
    obtain hx | ⟨⟨i,p⟩,hp⟩ := (TauCeti.TopCat.range_union_range_of_isPushout
      (pushoutSquare g)).symm ▸ mem_univ x
    · exact Or.inl hx
    · exact Or.inr ⟨i,p,hp⟩

private instance : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The cut-open core is actually homeomorphic to the cubical zero-handle
(X 1489–1496). -/
noncomputable def coreHomeomorph (g : ℕ) : Cube ≃ₜ (decomposition g).core :=
  (coreInclusion_isClosedEmbedding g).isEmbedding.toHomeomorph

/-- The compact zero-handle is contractible (X 1489–1496). -/
instance (g : ℕ) : ContractibleSpace (decomposition g).core :=
  (coreHomeomorph g).symm.contractibleSpace

/-- The reference point lies in the actual zero-handle (X 1493–1495). -/
noncomputable def corePoint (g : ℕ) : (decomposition g).core :=
  coreHomeomorph g (diskCenter, ⟨1 / 2, by norm_num⟩)

/-- The actual based point of the handlebody (X 1493–1495). -/
noncomputable def basepoint (g : ℕ) : space g := (corePoint g).val

/-- An actual free basis dual to the product co-core disks, from the proved
closed-handle van Kampen theorem (X 1493–1495). -/
theorem exists_freeBasis (g : ℕ) :
    ∃ e : FreeGroup (Fin g) ≃*
        OAI.AlgebraicTopology.VanKampen.Loops (space g) (basepoint g),
      ∀ i, e (FreeGroup.of i) =
        ((decomposition g).starCover (corePoint g) diskCenter).stableLetter i false :=
  (decomposition g).exists_freeGroup_mulEquiv (corePoint g) diskCenter

/-- The actual embedded co-core disk of a closed handle (X 1489–1496). -/
noncomputable def coCore (g : ℕ) (i : Fin g) : C(Disk, space g) :=
  ⟨fun q => handle g i (q,⟨1 / 2, by norm_num⟩), (handle g i).continuous.comp
    (continuous_id.prodMk continuous_const)⟩

/-- Each co-core is an embedded topological disk (X 1489–1496). -/
theorem coCore_isEmbedding (g : ℕ) (i : Fin g) : IsEmbedding (coCore g i) :=
  ((coCore g i).continuous.isClosedEmbedding
    (fun _ _ h => congrArg Prod.fst ((handle_isEmbedding g i).injective h))).isEmbedding

/-- The specified handle arc crosses precisely its own co-core, once and
at parameter `1/2` (X 1493–1495). -/
theorem crossingPath_coCore_iff (g : ℕ) (i j : Fin g) (q : Disk) (s : unitInterval) :
    ((decomposition g).crossingPath diskCenter i s).val = coCore g j q ↔
      i = j ∧ diskCenter = q ∧ s = (⟨1 / 2, by norm_num⟩ : unitInterval) :=
  (decomposition g).crossingPath_middle_iff diskCenter q i j s

end ExoticS4.KnotBar.ExplicitHandlebody
