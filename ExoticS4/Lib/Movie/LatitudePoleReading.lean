module

public import ExoticS4.Lib.Movie.PoleExteriorSeparation
public import ExoticS4.Lib.Movie.LinkPole
public import ExoticS4.Lib.Lasagna.Ball

/-!
# An actual framed circle with separated pole readings

The latitude link at fourth coordinate 3/5 supplies the two prescribed
endpoint charts in the exterior test of F l.590–598. Its normal map is
homogeneous of degree zero on the punctured cone.
-/

public noncomputable section

namespace ExoticS4.Movie.LatitudePoleReading

open Set Filter Metric TauCeti
open scoped EuclideanSpace ContDiff Topology Manifold

local notation "S3" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private def horizontal (z : E4) : E2 := !₂[z 0, z 1]
private def radius (z : E4) : ℝ := ‖horizontal z‖
private def equation (z : E4) : E2 := !₂[z 2 / radius z, z 3 / radius z - 3 / 4]
private def cone : Set E4 := {z | z 2 = 0 ∧ z 3 = radius z * (3 / 4) ∧ z ≠ 0}

private theorem smooth_horizontal : ContDiff ℝ ∞ horizontal :=
  contDiff_euclidean.mpr (fun i => by
    fin_cases i <;> exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) _).contDiff)

private theorem radius_smul {t : ℝ} (ht : 0 < t) (z : E4) : radius (t • z) = t * radius z :=
  have h : horizontal (t • z) = t • horizontal z :=
    PiLp.ext fun i => by fin_cases i <;> rfl
  (congrArg norm h).trans ((norm_smul t (horizontal z)).trans
    (congrArg (· * radius z) (Real.norm_of_nonneg ht.le)))

private theorem radius_ne {z : E4} (hz : z ∈ cone) : radius z ≠ 0 :=
  fun h =>
    have hxy : horizontal z = 0 := norm_eq_zero.mp h
    have h₀ := congrArg (fun y : E2 => y 0) hxy
    have h₁ := congrArg (fun y : E2 => y 1) hxy
    have h₃ : z 3 = 0 := hz.2.1.trans (by simp [h])
    hz.2.2 (PiLp.ext (fun i => by
      fin_cases i <;> first | exact h₀ | exact h₁ | exact hz.1 | exact h₃))

private theorem equation_smooth {z : E4} (hr : radius z ≠ 0) : ContDiffAt ℝ ∞ equation z :=
  have hs := smooth_horizontal.contDiffAt.norm ℝ (norm_ne_zero_iff.mp hr)
  have coord (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).contDiff.contDiffAt
    (x := z)
  contDiffAt_euclidean.mpr fun i => by
    fin_cases i <;> first | exact (coord 2).div hs hr |
      exact ((coord 3).div hs hr).sub contDiffAt_const

private theorem closed_circle : IsClosed (cone ∩ sphere (0 : E4) 1) :=
  let K : Set E4 := {z | z 2 = 0} ∩ {z | z 3 = radius z * (3 / 4)}
  have eq : cone ∩ sphere (0 : E4) 1 = K ∩ sphere 0 1 :=
    Set.ext fun z => ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2, ne_zero_of_mem_unit_sphere ⟨z, h.2⟩⟩, h.2⟩⟩
  have coord (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).continuous
  eq ▸ ((isClosed_eq (coord 2) continuous_const).inter
    (isClosed_eq (coord 3) (smooth_horizontal.continuous.norm.mul continuous_const))).inter
      isClosed_sphere

private theorem regular_equation {z : E4} (hz : z ∈ cone) :
    Function.Surjective (fderiv ℝ equation z) :=
  let sectionMap := fun w : E2 => (!₂[z 0, z 1, radius z * w 0, radius z * (w 1 + 3 / 4)] : E4)
  have hcoord (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff (n := ∞)
  have hs : ContDiff ℝ ∞ sectionMap := contDiff_euclidean.mpr fun i => by
    fin_cases i <;> first | exact contDiff_const | exact contDiff_const.mul (hcoord 0) |
      exact contDiff_const.mul ((hcoord 1).add contDiff_const)
  have hzero : sectionMap 0 = z := PiLp.ext fun i => by
    fin_cases i <;> simp [sectionMap, hz.1, hz.2.1]
  have heq (w : E2) : equation (sectionMap w) = w :=
    have hr : radius (sectionMap w) = radius z := rfl
    PiLp.ext fun i => by
      fin_cases i <;> simp [equation, hr, sectionMap, radius_ne hz, mul_div_cancel_left₀]
  have hd := (equation_smooth (hzero.symm ▸ radius_ne hz)).differentiableAt (by simp)
  have chain := fderiv_comp (𝕜 := ℝ) 0 hd (hs.differentiable (by simp) 0)
  have left : equation ∘ sectionMap = id := funext heq
  have ident : (fderiv ℝ equation z).comp (fderiv ℝ sectionMap 0) = ContinuousLinearMap.id ℝ E2 :=
    by simpa only [left, fderiv_id, hzero] using chain.symm
  fun w => ⟨fderiv ℝ sectionMap 0 w, DFunLike.congr_fun ident w⟩

/-- The framed link whose unit slice is the latitude circle; its full ordered
normal map is radially constant, as required at an input ball (F l.590–598). -/
def link : FramedLink where
  cone := cone
  f := equation
  smul_mem_cone t ht z :=
    have h₃ : t * z 3 = t * radius z * (3 / 4) ↔ z 3 = radius z * (3 / 4) := by
      rw [mul_assoc, mul_right_inj' ht.ne']
    by simp [cone, radius_smul ht, ht.ne', smul_eq_mul, h₃]
  f_smul t ht z := PiLp.ext fun i => by
    fin_cases i <;> simp [equation, radius_smul ht, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
  zero_notMem hz := hz.2.2 rfl
  isClosed := closed_circle
  f_eq_zero z hz := PiLp.ext fun i => by
    fin_cases i <;> simp [equation, hz.1, hz.2.1, radius_ne hz, mul_div_cancel_left₀]
  smooth := eventually_nhdsSet_iff_forall.mpr fun z hz =>
    have near : ∀ᶠ y in 𝓝 z, radius y ≠ 0 :=
      (isOpen_ne_fun smooth_horizontal.continuous.norm continuous_const).mem_nhds (radius_ne hz)
    near.mono (fun _ => equation_smooth)
  zeros := eventually_nhdsSet_iff_forall.mpr fun z hz =>
    have near : ∀ᶠ y in 𝓝 z, radius y ≠ 0 :=
      (isOpen_ne_fun smooth_horizontal.continuous.norm continuous_const).mem_nhds (radius_ne hz)
    near.mono fun y hr he =>
        have h₀ : y 2 / radius y = 0 := congrArg (fun w : E2 => w 0) he
        have h₁ : y 3 / radius y - 3 / 4 = 0 := congrArg (fun w : E2 => w 1) he
        ⟨(div_eq_zero_iff.mp h₀).resolve_right hr,
          ((div_eq_iff hr).mp (sub_eq_zero.mp h₁)).trans (mul_comm _ _),
          fun h => hr (h ▸ (show radius (0 : E4) = 0 by simp [radius, horizontal]))⟩
  submersion _ := regular_equation

private def north : S3 := ⟨EuclideanSpace.single 3 1, by simp⟩

private theorem latitude (q : S3) (hq : (q : E4) ∈ link.cone) : sphereHeight north q = 3 / 5 :=
  have hc : (q : E4) ∈ cone := hq
  have hr : radius q ^ 2 = q.val 0 ^ 2 + q.val 1 ^ 2 := by
    simpa [radius, horizontal, Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq (horizontal q)
  have hs : 1 = q.val 0 ^ 2 + q.val 1 ^ 2 + q.val 2 ^ 2 + q.val 3 ^ 2 := by
    simpa [Fin.sum_univ_succ, norm_eq_of_mem_sphere, add_assoc] using
      EuclideanSpace.real_norm_sq_eq q.val
  have h : radius q = 4 / 5 :=
    (sq_eq_sq₀ (show 0 ≤ radius q from norm_nonneg _) (by norm_num : 0 ≤ (4 / 5 : ℝ))).mp
    (by nlinarith only [hr, hs, congrArg (· ^ 2) hc.2.1, congrArg (· ^ 2) hc.1])
  have hh : q.val 3 = 3 / 5 := hc.2.1.trans (by norm_num [h])
  by simpa [north, sphereHeight_apply, EuclideanSpace.inner_single_right] using hh

/-- The two prescribed poles are admissible for the full framed latitude link
(F l.590–591). -/
def northPole : LinkPole link :=
  ⟨north, fun h => (by norm_num : (1 : ℝ) ≠ 3 / 5)
    ((sphereHeight_self north).symm.trans (latitude north h.1))⟩

/-- The opposite pole of the same labelled sphere (F l.590–591). -/
def southPole : LinkPole link :=
  ⟨-north, fun h => (by norm_num : (-1 : ℝ) ≠ 3 / 5)
    ((sphereHeight_neg_self north).symm.trans (latitude (-north) h.1))⟩

/-- One actual point of the unit link; this prevents a vacuous transport
obstruction (F l.590–598). -/
theorem support_nonempty : (linkSupport link).Nonempty :=
  let z : E4 := !₂[4 / 5, 0, 0, 3 / 5]
  have hr : radius z = 4 / 5 := by
    norm_num [z, radius, horizontal, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_eq_iff_mul_self_eq]
  have hs : z ∈ sphere 0 1 := by
    norm_num [z, mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  ⟨z, ⟨rfl, by norm_num [z, hr], ne_zero_of_mem_unit_sphere ⟨z, hs⟩⟩, hs⟩

/-- The entire two Euclidean link supports lie at radii one and four, so each
misses the common radius-two exterior independently (F l.590–598). -/
theorem pole_support_radii :
    (∀ x ∈ southPole.support, ‖x‖ = 1) ∧ ∀ y ∈ northPole.support, ‖y‖ = 4 :=
  have south (x : E3) (hx : x ∈ southPole.support) :=
    (antipodal_latitude_pole_radii north ((stereographic' 3 (-north)).symm x)
      (latitude _ hx.1)).2
  have northSide (x : E3) (hx : x ∈ northPole.support) :=
    (antipodal_latitude_pole_radii north ((stereographic' 3 north).symm x) (latitude _ hx.1)).1
  ⟨fun x hx => by simpa using south x hx, fun x hx => by simpa using northSide x hx⟩

/-- F l.590–601. Every possible reindexing or choice of in-plane axes at the
two ends still fails the required point transport in the same fixed exterior. -/
theorem no_fixed_exterior_comparison {C : Set E3} (hC : sphere (0 : E3) 2 ⊆ C)
    (l r : E3 ≃ₗᵢ[ℝ] E3) {x y : E3} (hx : x ∈ southPole.support)
    (hy : y ∈ northPole.support) :
    ¬ Relation.EqvGen (exteriorTransportStep C) (l x) (r y) :=
  have hin := (l.norm_map x).trans (pole_support_radii.1 x hx)
  have hout := (r.norm_map y).trans (pole_support_radii.2 y hy)
  fun chain => (by norm_num : ¬ (4 : ℝ) < 2)
    (hout ▸ (side_of_exteriorTransport_chain hC chain).mp (hin.symm ▸ (by norm_num : (1 : ℝ) < 2)))

/-- The closed protected annulus has open padding on both sides of its middle
sphere. Each prescribed endpoint is disjoint from the whole annulus (F l.590–598). -/
def paddedExterior : Set E3 := {z | ‖z‖ ∈ Icc (3 / 2 : ℝ) (5 / 2)}

private theorem separator_subset : sphere (0 : E3) 2 ⊆ paddedExterior :=
  fun z hz => show ‖z‖ ∈ Icc (3 / 2 : ℝ) (5 / 2) from
    (mem_sphere_zero_iff_norm.mp hz).symm ▸ (by norm_num : (2 : ℝ) ∈ Icc (3 / 2) (5 / 2))

/-- F l.590–601. An actual one-input radial filling with any chosen dependent
label. The canonical pole transition preserves the full ordered equation.
Both projected links clear the closed padded exterior, but even a single
material point cannot reach its prescribed image by exterior-fixed transports. -/
theorem radial_input_obstruction {H : FramedLink → Type} (v : H link) :
    ∃ (F : BallFilling H link) (i : Fin F.n) (p q : LinkPole (F.link i)),
      F.tag i = ⟨link, v⟩ ∧ p.support.Nonempty ∧ IsClosed paddedExterior ∧
      Disjoint p.support paddedExterior ∧ Disjoint q.support paddedExterior ∧
      (∀ z ∈ (p.transition q).source, q.equation (p.transition q z) = p.equation z) ∧
      ∀ z ∈ p.support, ¬ Relation.EqvGen (exteriorTransportStep paddedExterior)
        z (p.transition q z) :=
  let F := Filling.radial link (1 / 2) (by norm_num) v
  let ⟨z, hz⟩ := support_nonempty
  let x := southPole.homeomorphSupport.symm ⟨z, hz⟩
  have low : Disjoint southPole.support paddedExterior := Set.disjoint_left.mpr fun y hy he =>
    (by norm_num : ¬ (3 / 2 : ℝ) ≤ 1) ((pole_support_radii.1 y hy) ▸ he.1)
  have high : Disjoint northPole.support paddedExterior := Set.disjoint_left.mpr fun y hy he =>
    (by norm_num : ¬ (4 : ℝ) ≤ 5 / 2) ((pole_support_radii.2 y hy) ▸ he.2)
  ⟨F, (0 : Fin 1), southPole, northPole, rfl, ⟨x.val, x.property⟩,
    isClosed_Icc.preimage continuous_norm,
    low, high, fun _ hz => southPole.equation_transition northPole hz, fun _ hz =>
      no_fixed_exterior_comparison separator_subset (.refl ℝ E3) (.refl ℝ E3) hz
        (southPole.transition_mem_support northPole hz)⟩

end ExoticS4.Movie.LatitudePoleReading
