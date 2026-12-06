/-
Explicit curved-sheet model for three-cap pasting (F l.711-713).
-/
module

public import ExoticS4.Lib.Movie.CommonSurface

/-!
# A worked common-surface family

In `E2 × E2`, the common surface is `v = 0` and the framed sheet is
`u - g(p,v) = 0`. A single, explicitly invertible, jointly smooth shear straightens
that sheet and retains the parameter and every normal-sector cut. It fixes every
fibre on which `g` vanishes, including a protected exterior or the common surface.
This model does not assert a compactly supported extension of the shear to an
arbitrary four-manifold or construct corner roundings.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set
open scoped Manifold ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Explicit simultaneous straightening for a curved-sheet parameter family.
No size restriction on `g` is needed: the second spatial coordinate is unchanged. -/
def graphFamilyStraightening (g : P × E2 → E2) (hg : ContDiff ℝ ∞ g) :
    (P × (E2 × E2)) ≃ₘ^∞⟮𝓘(ℝ, P).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)),
      𝓘(ℝ, P).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))⟯ (P × (E2 × E2)) where
  toFun z := (z.1, (z.2.1 - g (z.1, z.2.2), z.2.2))
  invFun z := (z.1, (z.2.1 + g (z.1, z.2.2), z.2.2))
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun := contMDiff_fst.prodMk
    (((contMDiff_fst.comp contMDiff_snd).sub
      (hg.contMDiff.comp (contMDiff_fst.prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))).prodMk
          (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk
    (((contMDiff_fst.comp contMDiff_snd).add
      (hg.contMDiff.comp (contMDiff_fst.prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))).prodMk
          (contMDiff_snd.comp contMDiff_snd))

/-- The parameter and both defining coordinates are read exactly. -/
@[simp] theorem graphFamilyStraightening_apply (g : P × E2 → E2)
    (hg : ContDiff ℝ ∞ g) (z : P × (E2 × E2)) :
    graphFamilyStraightening g hg z =
      (z.1, (z.2.1 - g (z.1, z.2.2), z.2.2)) := rfl

/-- The inverse is smooth jointly in the parameter by construction, and adds
back the same displacement on every sector and common face. -/
@[simp] theorem graphFamilyStraightening_symm_apply (g : P × E2 → E2)
    (hg : ContDiff ℝ ∞ g) (z : P × (E2 × E2)) :
    (graphFamilyStraightening g hg).symm z =
      (z.1, (z.2.1 + g (z.1, z.2.2), z.2.2)) := rfl

/-- Every normal-sector membership is preserved, including all shared faces
and arbitrary refinements, with no separate choice of chart for each sector. -/
theorem graphFamilyStraightening_sector (g : P × E2 → E2)
    (hg : ContDiff ℝ ∞ g) (sector : Set E2) (z : P × (E2 × E2)) :
    (graphFamilyStraightening g hg z).2.2 ∈ sector ↔ z.2.2 ∈ sector := Iff.rfl

/-- Fixed fibres give exact relative collar conditions at every parameter. -/
theorem graphFamilyStraightening_fixed (g : P × E2 → E2)
    (hg : ContDiff ℝ ∞ g) {z : P × (E2 × E2)} (hz : g (z.1, z.2.2) = 0) :
    graphFamilyStraightening g hg z = z := by
  simp only [graphFamilyStraightening_apply, hz, sub_zero, Prod.eta]

/-- The original complete framing is the first straightened spatial coordinate. -/
theorem graphFamilyStraightening_framing (g : P × E2 → E2)
    (hg : ContDiff ℝ ∞ g) (z : P × (E2 × E2)) :
    (graphFamilyStraightening g hg z).2.1 = z.2.1 - g (z.1, z.2.2) := rfl

end ExoticS4.Movie
