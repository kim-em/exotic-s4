/-
The actual direct-sum bar-length filtration (X l.253–258, 8147–8151).
-/
module

public import ExoticS4.Lib.Homological.Subcomplex
public import ExoticS4.Lib.Homological.DGCat.BarLength
public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# Convergence of the actual bar-length filtration

The finite length spaces of `BarLength` are graded subcomplexes. Their
exhaustive union constructs the cohomological `Filtration` interface, including
separation; these are proved from chain support rather than assumed.
This does not construct the normalized relative resolution of III.1.
-/

@[expose] public section
namespace ExoticS4.DGCat

open GComplex
variable {k : Type} [CommRing k] {C : DGCat k}

/-- A bar layer includes as a chain map into the sum with only its internal
differential (X l.253–258). The target is the internal sum `barSum`. -/
noncomputable def barLayerToSum (M : C.RightModule) (L : C.LeftModule) (s : ℕ) :
    GComplex.Hom (barLayer M L s) (barSum M L) where
  f := barSumIncl M L s
  comm := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, barSum_d_incl]
  deg_le _ _ _ hx := GComplex.sumIncl_mem (barLayer M L) s hx

/-- Homogeneous projections preserve finite bar length (X l.253–258). -/
theorem barLength_proj (M : C.RightModule) (L : C.LeftModule) (n : ℕ) (p : ℤ × ℤ) :
    barLength M L n ≤ (barLength M L n).comap ((barTensor M L).proj p) := by
  refine barLength_le M L n _ fun s hs x => ?_
  change (barTensor M L).proj p (barLayerIncl M L s x) ∈ barLength M L n
  exact (show (barTensor M L).proj p (barLayerIncl M L s x) =
      barLayerIncl M L s ((barLayer M L s).proj p x) from
    (congrArg ((barTensor M L).proj p) (barLayerIncl_eq M L s x)).trans
      (((barLayerToSum M L s).proj_apply p x).symm.trans
        (barLayerIncl_eq M L s ((barLayer M L s).proj p x)).symm)).symm ▸
      barLayerIncl_mem_length M L hs ((barLayer M L s).proj p x)

/-- Parity preserves finite bar length (X l.253–258). -/
theorem barLength_sgn (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    barLength M L n ≤ (barLength M L n).comap (barTensor M L).sgn :=
  barLength_le M L n _ fun s hs x =>
    show (barTensor M L).sgn (barLayerIncl M L s x) ∈ barLength M L n from
      (BarEndpoint.barTensor_sgn_layerIncl M L s x).symm ▸
        barLayerIncl_mem_length M L hs ((barLayer M L s).sgn x)

/-- The actual graded subcomplex of chains of length at most `n` (X l.253–258). -/
noncomputable def barSubcomplex (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    GComplex.Subcomplex (barTensor M L) where
  carrier := barLength M L n
  sgn_mem _ hx := barLength_sgn M L n hx
  d_mem _ hx := barLength_d M L n hx
  proj_mem p _ hx := barLength_proj M L n p hx

section Field
variable {K : Type} [Field K] {D : DGCat K}

/-- The actual exhaustive bar-length filtration. Its cohomological exhaustivity
and separation follow from finite chain support (X l.253–258, 8147–8151). -/
noncomputable def barFiltration (M : D.RightModule) (L : D.LeftModule) :
    GComplex.Filtration (barTensor M L) :=
  GComplex.Subcomplex.filtration (barSubcomplex M L)
    (barLength_mono M L) (barLength_exhaustive M L)

end Field
end ExoticS4.DGCat
