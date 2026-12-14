module

public import ExoticS4.Lib.Annular.BlownUpShell

/-!
# Opening a shell with an exact product germ

In F l.388–393 one must transport the *germ*, including the parameter on
its ray. Start the transition beyond the marked wall to give a genuine
translation on a whole collar.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.BlownUpShell

open Set Filter
open scoped Manifold ContDiff Topology

/-- F l.388–393. Move the marked wall from a to d, translating throughout
the collar up to c and fixing the region from b outwards. -/
def productRadius {a c b d : ℝ} (hd : d ≤ a) (hcb : c < b) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  radiusDiffeomorph (d := c - (a - d)) (by linarith) hcb

theorem productRadius_inner {a c b d r : ℝ} (hd : d ≤ a) (hcb : c < b) (hr : r ≤ c) :
    productRadius hd hcb r = r - (a - d) := by
  rw [productRadius, radiusDiffeomorph_apply, moveRadius,
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hcb)).mpr (by linarith))]
  ring

theorem productRadius_outer {a c b d r : ℝ} (hd : d ≤ a) (hcb : c < b) (hr : b ≤ r) :
    productRadius hd hcb r = r := by
  rw [productRadius, radiusDiffeomorph_apply, moveRadius_outer hcb hr]

/-- The product-preserving radial deformation as a function of the moving wall.
Its translation region ends at `c`, strictly above the positive wall in the
collar application (F 388–393). -/
def productMoveRadius (a c b d r : ℝ) : ℝ := moveRadius c b (c - (a - d)) r

theorem productRadius_apply {a c b d : ℝ} (hd : d ≤ a) (hcb : c < b) (r : ℝ) :
    productRadius hd hcb r = productMoveRadius a c b d r :=
  radiusDiffeomorph_apply _ _ _

theorem productMoveRadius_inner {a c b d r : ℝ} (hcb : c < b) (hr : r ≤ c) :
    productMoveRadius a c b d r = r - (a - d) := by
  unfold productMoveRadius moveRadius
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hcb)).mpr (by linarith)),
    mul_one]
  ring

theorem productMoveRadius_outer {a c b d r : ℝ} (hcb : c < b) (hr : b ≤ r) :
    productMoveRadius a c b d r = r := moveRadius_outer hcb hr _

theorem strictMono_productMoveRadius {a c b d : ℝ} (hd : d ≤ a) (hcb : c < b) :
    StrictMono (productMoveRadius a c b d) := strictMono_moveRadius (by linarith) hcb

@[simp] theorem productMoveRadius_start (a c b r : ℝ) : productMoveRadius a c b a r = r := by
  simp [productMoveRadius]

/-- The inverse of the product-preserving shell transport varies continuously
with the remaining radius all the way to zero (F 388–398). -/
def productShellHomeomorph {a c b L : ℝ} (hac : a ≤ c) (hcb : c < b) (hbL : b ≤ L) :
    Icc 0 a × Icc a L ≃ₜ {p : ℝ × ℝ // p.1 ∈ Icc 0 a ∧ p.2 ∈ Icc p.1 L} :=
  shellHomeomorphOfProfile (productMoveRadius a c b)
    (by unfold productMoveRadius moveRadius; fun_prop)
    (fun _ hd => strictMono_productMoveRadius hd hcb)
    (fun d => (productMoveRadius_inner hcb hac).trans (by ring))
    (fun _ => productMoveRadius_outer hcb hbL)

/-- F l.388–393. In angular coordinates the sphere stays fixed and the
parametrized product ray becomes the ray with the new initial radius. -/
theorem productRadius_ray {a c b d : ℝ} (hd : d ≤ a) (hac : a < c) (hcb : c < b) :
    ∀ᶠ t : ℝ in 𝓝 0, productRadius hd hcb (a + t) = d + t := by
  filter_upwards [gt_mem_nhds (sub_pos.mpr hac)] with t ht
  rw [productRadius_inner hd hcb (by linarith)]
  ring

/-- F l.388–390. A change of centre coordinates with identity derivative
can still bend a straight radial ray. This polynomial shear is invertible
by subtracting the square from the second coordinate. -/
def jetShear : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun p := (p.1, p.2.1 + p.1 ^ 2, p.2.2)
  invFun p := (p.1, p.2.1 - p.1 ^ 2, p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + p.1 ^ 2, p.2.2))
    fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 - p.1 ^ 2, p.2.2))
    fun_prop

theorem jetShear_hasFDerivAt :
    HasFDerivAt jetShear (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) 0 := by
  let X := ℝ × ℝ × ℝ
  let x : X →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _
  let addY : ℝ →L[ℝ] X := (0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)
  have hsq : HasFDerivAt (fun p : X => (x p) ^ 2) (0 : X →L[ℝ] ℝ) (0 : X) := by
    simpa using ((x.hasFDerivAt (x := (0 : X))).pow 2)
  have h := (hasFDerivAt_id (0 : X)).add (addY.hasFDerivAt.comp 0 hsq)
  have he : (id + addY ∘ (fun p : X => (x p) ^ 2)) = ⇑jetShear := by
    funext p
    change (p.1 + 0, p.2.1 + p.1 ^ 2, p.2.2 + 0) = _
    simp only [add_zero]
    rfl
  simpa only [he, ContinuousLinearMap.comp_zero, add_zero] using h

/-- Even changing the representative radial ray to a graph in the two
transverse coordinates cannot make its image germ invariant under the shear.
The first coordinate is fixed and the second changes at each positive radius. -/
theorem jetShear_moves_graph (g : ℝ → ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    jetShear (r,g r) ∉ range (fun t : ℝ => (t,g t)) := by
  rintro ⟨t, ht⟩
  obtain rfl : t = r := congrArg Prod.fst ht
  have he := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ht
  change (g t).1 = (g t).1 + t ^ 2 at he
  linarith [sq_pos_of_pos hr]

theorem jetShear_moves_ray {r : ℝ} (hr : 0 < r) :
    jetShear (r,0,0) ∉ range (fun t : ℝ => (t,(0 : ℝ),(0 : ℝ))) :=
  jetShear_moves_graph (fun _ => (0,0)) hr

end ExoticS4.Annular.BlownUpShell
