import ExoticS4.Paper.Manifold.PlanarHandlebodyBoundaryConnected

/-!
# The two planar faces with their circular collars

The sharp product boundary has an open cover whose members retract onto the
two planar faces and whose intersection consists of all circular walls
(X 1489–1496). These are topological deformations, not smooth C7 pants maps.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap

noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- The upper planar face together with more than half of every circular
wall (X 1489–1496). -/
def sharpUpperRegion (g : ℕ) : Set (SharpBoundary g) :=
  {q | (1 : ℝ) / 3 < (q.val.2 : ℝ)}

/-- The lower planar face with its circular collars (X 1489–1496). -/
def sharpLowerRegion (g : ℕ) : Set (SharpBoundary g) :=
  {q | (q.val.2 : ℝ) < (2 : ℝ) / 3}

theorem isOpen_sharpUpperRegion (g : ℕ) : IsOpen (sharpUpperRegion g) :=
  isOpen_lt continuous_const (by fun_prop)

theorem isOpen_sharpLowerRegion (g : ℕ) : IsOpen (sharpLowerRegion g) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Both planar faces and every point of every circular wall are in this
open cover (X 1489–1496). -/
theorem sharpRegions_cover (g : ℕ) :
    univ ⊆ sharpUpperRegion g ∪ sharpLowerRegion g := by
  intro q _
  change 1 / 3 < (q.val.2 : ℝ) ∨ (q.val.2 : ℝ) < 2 / 3
  exact (lt_or_ge (q.val.2 : ℝ) (2 / 3)).elim Or.inr
    (fun h => Or.inl (by linarith))

private def raise (t s : I) : I := unitInterval.symm (unitInterval.symm t * unitInterval.symm s)

private theorem le_raise (t s : I) : (s : ℝ) ≤ (raise t s : ℝ) := by
  change (s : ℝ) ≤ 1 - (1 - (t : ℝ)) * (1 - (s : ℝ))
  nlinarith [t.property.1, s.property.2]

private theorem raise_one (t : I) : raise t 1 = 1 := by simp [raise]

private theorem raise_zero_left (s : I) : raise 0 s = s := by simp [raise]

private theorem raise_one_left (s : I) : raise 1 s = 1 := by simp [raise]

private theorem raise_mem_boundary {g : ℕ} (t : I) (q : sharpUpperRegion g) :
    (q.val.val.1, raise t q.val.val.2) ∈ SharpBoundary g := by
  rcases q.val.property with (hs | hs) | hz
  · have hq : (1 : ℝ) / 3 < 0 := by simpa [sharpUpperRegion, hs] using q.property
    norm_num at hq
  · exact Or.inl (Or.inr (hs ▸ raise_one t))
  · exact Or.inr hz

private def upperProjection (g : ℕ) : C(sharpUpperRegion g, Region g) :=
  ⟨fun q => q.val.val.1, by fun_prop⟩

private def upperSection (g : ℕ) : C(Region g, sharpUpperRegion g) :=
  ⟨fun z => ⟨sharpUpperFace g z, by norm_num [sharpUpperRegion, sharpUpperFace]⟩,
    (sharpUpperFace g).continuous.subtype_mk _⟩

/-- Push every upper wall collar to the upper face, keeping its planar
coordinate fixed throughout (X 1489–1496). -/
def sharpUpperDeformation (g : ℕ) :
    (ContinuousMap.id (sharpUpperRegion g)).Homotopy
      ((upperSection g).comp (upperProjection g)) where
  toFun p := ⟨⟨(p.2.val.val.1, raise p.1 p.2.val.val.2), raise_mem_boundary p.1 p.2⟩,
    (show (1 : ℝ) / 3 < (p.2.val.val.2 : ℝ) from p.2.property).trans_le
      (le_raise p.1 p.2.val.val.2)⟩
  continuous_toFun := by unfold raise; fun_prop
  map_zero_left q := Subtype.ext (Subtype.ext (Prod.ext rfl (raise_zero_left _)))
  map_one_left q := Subtype.ext (Subtype.ext (Prod.ext rfl (raise_one_left _)))

/-- The upper open region is homotopy equivalent to the actual planar
region, by its specified projection and section (X 1489–1496). -/
def sharpUpperHomotopyEquiv (g : ℕ) : sharpUpperRegion g ≃ₕ Region g where
  toFun := upperProjection g
  invFun := upperSection g
  left_inv := ⟨(sharpUpperDeformation g).symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- Reflection exchanges the two planar faces and preserves every circular
wall (X 1489–1496). -/
def sharpBoundaryReflection (g : ℕ) : SharpBoundary g ≃ₜ SharpBoundary g :=
  ((Homeomorph.refl (Region g)).prodCongr unitInterval.symmHomeomorph).subtype
    (fun q => by simp [SharpBoundary, or_comm])

/-- Reflection identifies the lower open region with the upper one
(X 1489–1496). -/
def sharpLowerUpperHomeomorph (g : ℕ) : sharpLowerRegion g ≃ₜ sharpUpperRegion g :=
  (sharpBoundaryReflection g).subtype (fun q => by
    change (q.val.2 : ℝ) < 2 / 3 ↔ 1 / 3 < 1 - (q.val.2 : ℝ)
    constructor <;> intro h <;> linarith)

/-- The lower region retracts onto a copy of the same planar region
(X 1489–1496). -/
def sharpLowerHomotopyEquiv (g : ℕ) : sharpLowerRegion g ≃ₕ Region g :=
  (sharpLowerUpperHomeomorph g).toHomotopyEquiv.trans (sharpUpperHomotopyEquiv g)

/-- The two open regions intersect exactly in the middle portions of the
actual circular walls (X 1489–1496). -/
theorem sharpRegions_inter_iff (g : ℕ) (q : SharpBoundary g) :
    q ∈ sharpUpperRegion g ∩ sharpLowerRegion g ↔
      (sharpBoundaryHomeomorph g q).val.val.2 ∈ Ioo (-(1 : ℝ) / 3) (1 / 3) := by
  change (1 / 3 < (q.val.2 : ℝ) ∧ (q.val.2 : ℝ) < 2 / 3) ↔
    (-1 / 3 < (2 * (q.val.2 : ℝ) - 1) * height g q.val.1 ∧
      (2 * (q.val.2 : ℝ) - 1) * height g q.val.1 < 1 / 3)
  rcases q.property with (hs | hs) | hz
  · simp only [hs, Set.Icc.coe_zero, mul_zero, zero_sub, neg_one_mul]
    have hh := one_le_height g q.val.1
    constructor <;> rintro ⟨h, _⟩ <;> linarith
  · simp only [hs, Set.Icc.coe_one, mul_one]
    have hh := one_le_height g q.val.1
    constructor <;> rintro ⟨_, h⟩ <;> linarith
  · rw [(height_eq_one_iff g q.val.1).mpr hz, mul_one]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end ExoticS4.KnotBar.PlanarHandlebody
