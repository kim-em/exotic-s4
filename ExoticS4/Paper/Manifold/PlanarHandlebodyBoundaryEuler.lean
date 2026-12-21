import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryCover
import ExoticS4.Paper.Manifold.PlanarHandlebodyEuler

/-!
# Singular Euler characteristic of the intrinsic boundary

For X 1489–1496 the upper and lower planar regions contribute `1-g` each.
Their intersection consists of the middle portions of all `g+1` circular
walls. Its Euler characteristic is zero.
-/

open TauCeti Set Topology Function
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

private abbrev MiddleHeight := Ioo (-(1 : ℝ) / 3) (1 / 3)

private theorem middleHeight_mem_wall (t : MiddleHeight) : t.val ∈ wallHeight := by
  constructor <;> linarith [t.property.1, t.property.2]

private def middleWallRange {g : ℕ} (i : WallLabel g) : Set (Boundary g) :=
  {x | x ∈ openWallRange i ∧ x.val.val.2 ∈ Ioo (-(1 : ℝ) / 3) (1 / 3)}

private def middleWallHomeomorph {g : ℕ} (i : WallLabel g) :
    (Circle × MiddleHeight) ≃ₜ middleWallRange i where
  toFun q := ⟨openWall i (q.1, ⟨q.2.val, middleHeight_mem_wall q.2⟩),
    ⟨_, rfl⟩, q.2.property⟩
  invFun x := (((openWallHomeomorph i).symm ⟨x.val, x.property.1⟩).1,
    ⟨x.val.val.val.2, x.property.2⟩)
  left_inv q := by
    apply Prod.ext
    · change ((openWallHomeomorph i).symm ((openWallHomeomorph i)
        (q.1, ⟨q.2.val, middleHeight_mem_wall q.2⟩))).1 = q.1
      exact congrArg Prod.fst ((openWallHomeomorph i).symm_apply_apply _)
    · rfl
  right_inv x := by
    apply Subtype.ext
    change openWall i _ = x.val
    let y := (openWallHomeomorph i).symm ⟨x.val, x.property.1⟩
    have hy : (y.1, (⟨x.val.val.val.2, middleHeight_mem_wall
        ⟨x.val.val.val.2, x.property.2⟩⟩ : wallHeight)) = y :=
      Prod.ext rfl (Subtype.ext (openWallHomeomorph_symm_height i
        ⟨x.val, x.property.1⟩).symm)
    exact (congrArg (openWall i) hy).trans
      (congrArg Subtype.val ((openWallHomeomorph i).apply_symm_apply
        ⟨x.val, x.property.1⟩))
  continuous_toFun := ((openWall_isOpenEmbedding i).continuous.comp (by fun_prop)).subtype_mk _
  continuous_invFun := by fun_prop

private theorem euler_middleWall {g : ℕ} (i : WallLabel g) :
    HasEulerCharacteristic ℚ (middleWallRange i) 0 := by
  let : ContractibleSpace MiddleHeight :=
    (convex_Ioo (-(1 : ℝ) / 3) (1 / 3)).contractibleSpace
      (nonempty_Ioo.mpr (by norm_num))
  exact HasEulerCharacteristic.homeomorph (middleWallHomeomorph i)
    (HasEulerCharacteristic.homotopyEquiv
      ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
        (Classical.choice (ContractibleSpace.hequiv ℝ MiddleHeight))) StandardMarking.euler_cuff)

private theorem middleWalls_exhaust (g : ℕ) :
    (⋃ i : WallLabel g, middleWallRange i) =
      {x : Boundary g | x.val.val.2 ∈ Ioo (-(1 : ℝ) / 3) (1 / 3)} := by
  ext x
  constructor
  · exact fun hx => (mem_iUnion.mp hx).elim (fun _ hi => hi.2)
  · intro ht
    obtain ⟨i, hi⟩ := (exists_mem_openWallRange_iff x).mpr
      (middleHeight_mem_wall ⟨x.val.val.2, ht⟩)
    exact mem_iUnion.mpr ⟨i, hi, ht⟩

private theorem euler_middleBoundary (g : ℕ) :
    HasEulerCharacteristic ℚ
      {x : Boundary g | x.val.val.2 ∈ Ioo (-(1 : ℝ) / 3) (1 / 3)} 0 := by
  have h := StandardMarking.euler_finite_union
    (fun i : WallLabel g => middleWallRange i) (fun _ => 0)
    (fun i => (openWallRange i).isOpen.inter (isOpen_Ioo.preimage (by fun_prop)))
    (fun _ _ hij => (openWalls_disjoint hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1))
    euler_middleWall
  exact HasEulerCharacteristic.homeomorph (Homeomorph.setCongr (middleWalls_exhaust g))
    (by simpa only [Finset.sum_const_zero] using h)

/-- The two planar open regions of the boundary overlap in a finite union
of genuine circular cylinders; its singular Euler characteristic is zero
(X 1489–1496). -/
theorem euler_sharpBoundary_overlap (g : ℕ) :
    HasEulerCharacteristic ℚ (sharpUpperRegion g ∩ sharpLowerRegion g :
      Set (SharpBoundary g)) 0 :=
  HasEulerCharacteristic.homeomorph
    ((sharpBoundaryHomeomorph g).subtype (sharpRegions_inter_iff g)).symm
      (euler_middleBoundary g)

/-- The whole intrinsic smooth boundary has singular Euler characteristic
`2-2g`, by its actual open cover (X 1489–1496). No marked pants identification
or classification theorem is used. -/
theorem euler_boundary (g : ℕ) :
    HasEulerCharacteristic ℚ (Boundary g) (2 - 2 * (g : ℤ)) := by
  apply HasEulerCharacteristic.homeomorph (sharpBoundaryHomeomorph g)
  have hc : univ ⊆ interior (sharpUpperRegion g) ∪ interior (sharpLowerRegion g) := by
    simpa only [(isOpen_sharpUpperRegion g).interior_eq,
      (isOpen_sharpLowerRegion g).interior_eq] using sharpRegions_cover g
  have he := HasEulerCharacteristic.open_cover hc
    (HasEulerCharacteristic.homotopyEquiv (sharpUpperHomotopyEquiv g).symm (euler_region g))
    (HasEulerCharacteristic.homotopyEquiv (sharpLowerHomotopyEquiv g).symm (euler_region g))
    (euler_sharpBoundary_overlap g)
  convert he using 1
  ring

end ExoticS4.KnotBar.PlanarHandlebody
