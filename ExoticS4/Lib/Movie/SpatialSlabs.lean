/-
Spatial regular-slab transport for the adapted movie reader (F l.587-598, 698-713).
-/
module

public import ExoticS4.Lib.Movie.RegularSlabs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Height-preserving ambient regular slabs

A spatial transport is stronger than an E4 motion of individual levels. Its
suspension moves every height simultaneously and keeps that height fixed. The
construction below retains the entire family and its inverse, protected points,
and compact support. Existence of the spatial family following the sheet flow
remains a geometric obligation; it is not inferred from intrinsic regularity.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function TauCeti
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- F l.587-598: a real-height spatial family with uniform compact support.
The protected set is spatial: its cylinder is fixed at every height and time.
In four-dimensional movie applications `V` is Euclidean three-space. -/
structure SpatialTransport (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (base : ℝ) (collars : Set V) where
  /-- Actual spatial diffeomorphisms, including their inverses. -/
  motion : ℝ → V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V
  smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
    (fun p : ℝ × V => motion p.1 p.2)
  smooth_symm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
    (fun p : ℝ × V => (motion p.1).symm p.2)
  at_base : ∀ y, motion base y = y
  /-- A single compact spatial support for all heights. -/
  support : Set V
  compact : IsCompact support
  outside : ∀ s y, y ∉ support → motion s y = y
  fixed : ∀ s y, y ∈ collars → motion s y = y

/-- A smooth height clock equal to height on the slab and constant at the base
outside a compact window. This prevents the suspended isotopy escaping in height. -/
structure SlabClock (a b : ℝ) where
  /-- The height used by the spatial family during suspension. -/
  clock : ℝ → ℝ
  smooth : ContDiff ℝ ∞ clock
  on_band : ∀ s ∈ Icc a b, clock s = s
  /-- The compact height window outside which the clock returns to the base. -/
  window : Set ℝ
  compact : IsCompact window
  outside : ∀ s ∉ window, clock s = a

namespace SlabClock

/-- A compact cutoff constructs the height clock used by ambient suspension. -/
def ofCutoff {a b : ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hband : ∀ s ∈ Icc a b, ψ s = 1) : SlabClock a b where
  clock s := a + ψ s * (s - a)
  smooth := contDiff_const.add (hψ.mul (contDiff_id.sub contDiff_const))
  on_band s hs := by simp [hband s hs]
  window := tsupport ψ
  compact := hc
  outside s hs := by simp [image_eq_zero_of_notMem_tsupport hs]

/-- F l.587-598: the compact height clock is constructed for every ordered slab;
only the spatial transport and the extending framed germ remain to be supplied. -/
theorem nonempty (a b : ℝ) (hab : a ≤ b) : Nonempty (SlabClock a b) := by
  obtain ⟨ψ, hψ, hc, _, hlo, hhi, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
      (sub_lt_self a zero_lt_one) hab (lt_add_one b)
  exact ⟨ofCutoff hψ hc (fun s hs => le_antisymm
    (by
      simpa only [indicator_of_mem (show s ∈ Ioo (a - 1) (b + 1) from
        ⟨(sub_lt_self a zero_lt_one).trans_le hs.1, hs.2.trans_lt (lt_add_one b)⟩),
        Pi.one_apply] using hhi s)
    (by simpa only [indicator_of_mem hs, Pi.one_apply] using hlo s))⟩

end SlabClock

namespace SpatialTransport

variable {a b : ℝ} {C : Set V} (P : SpatialTransport V a C) (κ : SlabClock a b)

/-- The height used by the spatial family during the ambient isotopy. -/
def parameter (p : unitInterval × (ℝ × V)) : ℝ :=
  a + (p.1 : ℝ) * (κ.clock p.2.1 - a)

/-- The interpolation is jointly smooth in isotopy time, height and space. -/
theorem smooth_parameter :
    ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V))) 𝓘(ℝ) ∞ (parameter (V := V) κ) := by
  exact contMDiff_const.add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul
    ((κ.smooth.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).sub contMDiff_const))

/-- F l.587-598: simultaneously suspend the spatial family, with compact height
control. The resulting ambient motion preserves height at every isotopy time. -/
def ambientMotion : Diffeotopy (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (ℝ × V) where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p => (p.1, p.2.1, P.motion (parameter κ p) p.2.2)
          invFun := fun p => (p.1, p.2.1, (P.motion (parameter κ p)).symm p.2.2)
          left_inv := by intro p; simp [parameter]
          right_inv := by intro p; simp [parameter] }
      contMDiff_toFun := contMDiff_fst.prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          (P.smooth.comp ((smooth_parameter κ).prodMk
            (contMDiff_snd.comp contMDiff_snd))))
      contMDiff_invFun := contMDiff_fst.prodMk
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          (P.smooth_symm.comp ((smooth_parameter κ).prodMk
            (contMDiff_snd.comp contMDiff_snd)))) }
  fst_apply _ := rfl
  snd_apply_zero' p := by
    change (p.1, P.motion (a + (0 : ℝ) * (κ.clock p.1 - a)) p.2) = p
    simp [P.at_base]

/-- The exact ambient path, retained for regular-strip comparisons. -/
theorem ambientMotion_apply (t : unitInterval) (s : ℝ) (y : V) :
    P.ambientMotion κ (t, (s, y)) =
      (s, P.motion (a + (t : ℝ) * (κ.clock s - a)) y) := rfl

/-- The final ambient map uses the original spatial family at every slab height. -/
theorem final_on_band {s : ℝ} (hs : s ∈ Icc a b) (y : V) :
    (P.ambientMotion κ).final (s, y) = (s, P.motion s y) := by
  simp [Diffeotopy.final_apply, ambientMotion_apply, κ.on_band s hs]

/-- Height is preserved throughout, not just on the surface or at the endpoints. -/
theorem ambientMotion_height (t : unitInterval) (p : ℝ × V) :
    (P.ambientMotion κ (t, p)).1 = p.1 := rfl

/-- The entire cylinder over the protected spatial region stays fixed. -/
theorem ambientMotion_fixed (t : unitInterval) (s : ℝ) {y : V} (hy : y ∈ C) :
    P.ambientMotion κ (t, (s, y)) = (s, y) := by
  simp only [ambientMotion_apply, P.fixed _ _ hy]

/-- The suspended motion has one compact support for all times. -/
theorem ambientMotion_outside (t : unitInterval) (p : ℝ × V)
    (hp : p ∉ κ.window ×ˢ P.support) : P.ambientMotion κ (t, p) = p := by
  change (p.1, P.motion (a + (t : ℝ) * (κ.clock p.1 - a)) p.2) = p
  exact (not_and_or.mp hp).elim
    (fun hs => by simp [κ.outside _ hs, P.at_base])
    (fun hy => by simp [P.outside _ _ hy])

/-- A uniform compact-support certificate for the whole ambient isotopy. -/
theorem ambientMotion_compactSupport :
    ∃ K : Set (ℝ × V), IsCompact K ∧
      ∀ t, ∀ p ∉ K, P.ambientMotion κ (t, p) = p :=
  ⟨κ.window ×ˢ P.support, κ.compact.prod P.compact, P.ambientMotion_outside κ⟩

end SpatialTransport

end ExoticS4.Movie
