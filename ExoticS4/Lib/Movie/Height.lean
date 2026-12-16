/-
Relative scalar heights and finite regular bands for GM.2 (F l.582-598).
-/
module

public import TauCeti.Geometry.Manifold.Morse.Generic.Relative
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# The scalar-height part of an adapted movie

TauCeti already supplies relative Morse approximation, finite critical points, and
regular critical-band cuts. This file packages their application to a compact
boundaryless surface (and, without additional work, any finite dimension).

A band contains at most one critical *value*. Distinct critical points need not
have distinct values. These bands are not asserted to contain single elementary
movie events, and changing the scalar function is not asserted to be realized by
a relative isotopy of the embedded framed surface. Projected double/triple/branch
strata, labelled coupons, and framing transport remain GM.2 obligations.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- F l.582-598: finitely many increasing regular cut levels bound the whole
height range, with compact bands containing at most one critical value each.
No product-surface or projected-movie assertion is part of these data. -/
structure HeightBands (I : ModelWithCorners ℝ E H) (f : M → ℝ) where
  count : ℕ
  level : Fin (count + 2) → ℝ
  strictMono : StrictMono level
  lower : ∀ x, level 0 < f x
  upper : ∀ x, f x ≤ level (Fin.last (count + 1))
  regular : ∀ i, IsRegularValue I 𝓘(ℝ) f (level i)
  band : ∀ i : Fin (count + 1), IsCriticalBand I f (level i.castSucc) (level i.succ)

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] in
/-- F l.582-598: a Morse height on a compact manifold admits finite regular
critical bands. Several critical points may still share one critical value. -/
theorem nonempty_heightBands_of_isMorse {f : M → ℝ} (hm : IsMorse I f) :
    Nonempty (HeightBands I f) := by
  obtain ⟨s, N, -, hlo, hhi, hband, hreg⟩ :=
    exists_monotone_isCriticalBand_of_finite_image_criticalPoints
      hm.contMDiff.continuous (hm.finite_criticalPoints.image f)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun j => (hband j).lt
  exact ⟨{
    count := N
    level := fun i => s i
    strictMono := fun _ _ hij => hs hij
    lower := hlo
    upper := hhi
    regular := fun i => hreg i
    band := fun i => hband i }⟩

/-- F l.582-598, scalar genericity leaf: any smooth height already Morse on a
closed protected set admits an arbitrarily small Morse perturbation stationary
on a neighbourhood of that set, with finitely many regular critical bands.
The neighbourhood is in the weak Whitney topology. This is not yet perturbation
of an embedded surface or relative projection genericity. -/
theorem exists_relativeMorseHeightBands (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {C : Set M} (hC : IsClosed C) (hfC : IsMorseOn I f C)
    {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ g ∈ 𝒰, IsMorse I g ∧ (g =ᶠ[𝓝ˢ C] f) ∧ Nonempty (HeightBands I g) := by
  obtain ⟨g, hg, hgm, -, hgs⟩ := f.exists_isMorseOn_hasCompactSupport_sub_compl
    isCompact_univ hC (by simpa only [univ_inter] using hfC) h𝒰
  have hm : IsMorse I g := isMorseOn_univ.mp hgm
  have hstat : g =ᶠ[𝓝ˢ C] f := eventually_nhdsSet_iff_exists.mpr
    ⟨(tsupport (fun y => g y - f y))ᶜ, (isClosed_tsupport _).isOpen_compl,
      fun _ hx hxt => hgs hxt hx,
      fun _ hx => sub_eq_zero.mp
        (image_eq_zero_of_notMem_tsupport (f := fun y => g y - f y) hx)⟩
  exact ⟨g, hg, hm, hstat, nonempty_heightBands_of_isMorse hm⟩

end ExoticS4.Movie
