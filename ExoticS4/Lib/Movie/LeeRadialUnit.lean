module

public import ExoticS4.Lib.Movie.LeeRadial
public import ExoticS4.Lib.Movie.LeeIsotopy

/-!
# The radial identity on arbitrary Lee labels

On a radial filling the incoming and outgoing link read exactly the same
sheets. Every sheet contributes weight one. The finite orientation sum is
therefore the identity on the original label (MWW Example 5.6, HTML
l.3017–3022, Ren–Willis equations (11)–(12), HTML l.428–438, F l.199–210).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Metric Set Filter
open scoped Topology Manifold ContDiff

variable {L : FramedLink} (r : ℝ) (hr : 0 < r) (v : Label L)
local notation "B" => Filling.radial L r hr v

private def radialEnd : EndRadius B :=
  ⟨r, hr, fun _ hx => and_iff_left hx⟩

/-- The input circles of the radial filling correspond bijectively to its
actual sheets (F l.199–210). -/
def radialSheets : LinkComponent L ≃ Sheet B where
  toFun := inputSheet B (0 : Fin 1)
  invFun := (continuous_fst.comp (LeeRadial.polar L r hr).continuous).connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    apply congrArg ConnectedComponents.mk
    apply Subtype.ext
    change ‖r • x.val‖⁻¹ • (r • x.val) = x.val
    simp [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp x.property.2,
      smul_smul, hr.ne']
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    apply (LeeRadial.same_component L r hr _ x).mpr
    apply congrArg ConnectedComponents.mk
    apply Subtype.ext
    let z := (LeeRadial.polar L r hr x).1
    change ‖r • z.val‖⁻¹ • (r • z.val) = z.val
    simp [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp z.property.2,
      smul_smul, hr.ne']

/-- The outgoing incidence at any cutoff is the same equivalence as the
incoming incidence of the radial filling (Ren–Willis HTML l.428–438). -/
theorem radial_outputSheet_eq (endRadius : EndRadius B) :
    endRadius.outputSheet = radialSheets r hr v :=
  endRadius.outputSheet_eq (radialEnd r hr v)

private theorem radial_exponent (c : Sheet B) :
    exponent B (radialEnd r hr v).outputSheet c = 0 := by
  have betti (j : ℕ) :
      TauCeti.bettiNumber ℚ {x : (B).surface.carrier // ConnectedComponents.mk x = c} j =
        (if j = 1 then 1 else 0) + if j = 0 then 1 else 0 :=
    LeeRadial.sheet_betti L r hr c j
  have he : sheetEuler B c = 0 := by
    norm_num [sheetEuler, betti]
  have pair :
      {z : (i : Fin (B).n) × LinkComponent ((B).link i) // inputSheet B z.1 z.2 = c} ≃
      {z : LinkComponent L // (radialEnd r hr v).outputSheet z = c} :=
    { toFun := fun z => ⟨z.val.2, z.property⟩
      invFun := fun z => ⟨⟨(0 : Fin 1), z.val⟩, z.property⟩
      left_inv := fun z => Subtype.ext (by
        obtain ⟨⟨i, x⟩, h⟩ := z
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst i
        rfl)
      right_inv := fun _ => rfl }
  rw [exponent, he, Nat.card_congr pair]
  simp

/-- The orientation formula on the canonical radial ball is the identity on
every label of every framed link, in its given sphere coordinates. -/
theorem evaluate_radial : evaluate B = v := by
  classical
  let := finite_sheet B
  let := Fintype.ofFinite (Sheet B)
  let e := radialSheets r hr v
  have hw (s : Sheet B → Bool) : weight B (radialEnd r hr v).outputSheet s = 1 := by
    simp [weight, radial_exponent]
  funext o
  change operation B (B).label o = v o
  rw [operation_apply B (radialEnd r hr v)]
  have hiff (s : Sheet B → Bool) :
      s ∘ (radialEnd r hr v).outputSheet = o ↔ s = o ∘ e.symm := by
    change s ∘ e = o ↔ _
    constructor
    · intro h; funext c; simpa [Function.comp] using congrFun h (e.symm c)
    · rintro rfl; funext x; simp
  change (∑ s : Sheet B → Bool, (∏ i : Fin 1, v (s ∘ e)) *
    (if s ∘ (radialEnd r hr v).outputSheet = o then weight B (radialEnd r hr v).outputSheet s
      else 0)) = v o
  suffices v ((o ∘ e.symm) ∘ e) = v o by
    simpa [hw, hiff, mul_ite] using this
  exact congrArg v (funext fun x => congrArg o (e.symm_apply_apply x))

/-- The same unit law holds with the germ and the input enumeration allowed
by the lasagna definition of a radial filling (F l.199–210). -/
theorem evaluate_of_isRadial (G : BallFilling Label L) (label : Label L) (h : G.IsRadial label) :
    evaluate G = label := by
  obtain ⟨hn, ρ, hρ, tag, chart, carrier, frame⟩ := h
  let i₀ : Fin G.n := ⟨0, by omega⟩
  have hi (i : Fin G.n) : i = i₀ := Fin.ext (by have := i.isLt; dsimp [i₀]; omega)
  let e := finCongr hn
  have motion : G.IsotopicAlong (Filling.radial L ρ hρ label)
      (TauCeti.Diffeotopy.refl (𝓡 4) ∞ E4) e := by
    refine ⟨⟨∅, isCompact_empty, fun _ _ _ => TauCeti.Diffeotopy.refl_apply _⟩, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hi i]; exact tag.symm
    · intro i; rw [hi i]; filter_upwards [chart] with y hy
      simpa [Filling.radial] using hy.symm
    · simpa [Filling.radial] using carrier.symm
    · filter_upwards [frame] with y hy; simpa [Filling.radial] using hy.symm
  exact (evaluate_isotopic motion).trans (evaluate_radial ρ hρ label)

end ExoticS4.Movie.LeeFilling
