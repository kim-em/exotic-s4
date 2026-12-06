module

public import ExoticS4.Lib.Annular.MeridionalExteriorPlacement
public import ExoticS4.Lib.Annular.MeridionalBankFaces
public import ExoticS4.Spikes.AnnularSaddles
public import ExoticS4.Lib.Strict.TraceMap

/-!
# Reading the four feet of the product cylinder

On either marked meridian the movie-time tangle of the two product cores
has one interval over each disk point (X 1748–1760). Order the source feet
as positive, negative and the target feet in reverse boundary order.
Connectedness inside the actual cylinder slice determines its matching.
This fixes the object at which to insert the stationary foam in the disk trace.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MeridionalCylinderReading

open Set Annular.MeridionalCut AnnularSaddles
open scoped unitInterval

/-- Normalize the transverse plane so that the two distinct core points
project to 0 and 1 on the real axis. Both cut arcs are thus straight in
the same rectangle chart (X 1748–1756, 3982–3989). -/
def transverseCoordinate (p q : Disk) (w : Disk) : ℂ :=
  ((w : ℂ) - p) / ((q : ℂ) - p)

theorem transverseCoordinate_feet {p q : Disk} (hne : p ≠ q) :
    transverseCoordinate p q p = 0 ∧ transverseCoordinate p q q = 1 :=
  ⟨by simp [transverseCoordinate], div_self (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne.symm))⟩

/-- Boundary order after putting the source and target intervals on opposite
sides of the rectangle. The positive strand meets 0 and 3 (X 3982–3989). -/
def foot (p q : Disk) : Fin 4 → I × Disk := ![(0, p), (0, q), (1, q), (1, p)]

/-- The cross-section in movie time at the specified longitude (X 1752–1756). -/
def sectionAt (p q : Disk) (z : Circle) : Set (I × Disk) :=
  (fun v => (v.1, z, v.2)) ⁻¹' (coreCylinder p q).carrier

private theorem joined_iff {p q : Disk} (hne : p ≠ q) (z : Circle) (u v : I × Disk)
    (hu : u ∈ sectionAt p q z) : JoinedIn (sectionAt p q z) u v ↔ u.2 = v.2 := by
  constructor
  · rintro ⟨γ, hγ⟩
    let f : C(I, Disk) := ⟨fun t => (γ t).2, continuous_snd.comp γ.continuous⟩
    have cover : range f ⊆ {p} ∪ {q} := range_subset_iff.mpr hγ
    have hdis : range f ∩ ({p} ∩ {q}) = ∅ := by simp [hne]
    have sides := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isConnected_range f.continuous).isPreconnected {p} {q}
      isClosed_singleton isClosed_singleton cover hdis
    have constant {d : Disk} (h : range f ⊆ {d}) : f 0 = f 1 :=
      (show f 0 = d from h (mem_range_self 0)).trans (show f 1 = d from h (mem_range_self 1)).symm
    simpa [f] using sides.elim constant constant
  · intro h
    let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
    let γ : Path (u.1, u.2) (v.1, u.2) := (PathConnectedSpace.somePath u.1 v.1).prod (Path.refl u.2)
    exact ⟨γ.cast rfl (Prod.ext rfl h.symm), fun _ => hu⟩

/-- An interval in the geometric cross-section joins one of these feet to
exactly itself and its nested partner. This holds at every meridian of the
two-slab presentation (F 574–576, X 1752–1760). -/
theorem joined_foot {p q : Disk} (hne : p ≠ q) (z : Circle) (i j : Fin 4) :
    JoinedIn (sectionAt p q z) (foot p q i) (foot p q j) ↔ j = i ∨ j = nested.σ i := by
  have hi : foot p q i ∈ sectionAt p q z := by fin_cases i <;> simp [sectionAt, foot, coreCylinder]
  rw [joined_iff hne z _ _ hi]
  fin_cases i <;> fin_cases j <;> simp [foot, nested, Equiv.swap_apply_def, hne, Ne.symm hne]

/-- The straight cylinder's matching is uniquely determined by paths on the
two sheets. No identification of an unknown matching with the through matching
is required (X 1752–1760, 3982–3989). -/
theorem matching_iff {p q : Disk} (hne : p ≠ q) (z : Circle) (a : Matching 2) :
    (∀ i, JoinedIn (sectionAt p q z) (foot p q i) (foot p q (a.σ i))) ↔ a = nested := by
  constructor
  · intro h
    have inj : Function.Injective (fun m : Matching 2 => m.σ) := by
      rintro ⟨a, _, _, _⟩ ⟨b, _, _, _⟩ (h : a = b)
      cases h
      rfl
    apply inj
    exact Equiv.ext fun i => ((joined_foot hne z _ _).mp (h i)).resolve_left (a.noFix i)
  · rintro rfl i
    exact (joined_foot hne z _ _).mpr (Or.inr rfl)

/-- Replacements inside the two physical input blocks preserve the matching
read at either meridian. Only agreement with the fixed cylinder on its
retained exterior is needed (F 358–368, 427–435, X 1748–1760). -/
theorem matching_after_insertion {p q : Disk} (hne : p ≠ q) (R : ℝ)
    (hp : ‖(p : ℂ)‖ < R) (hq : ‖(q : ℂ)‖ < R) (T : ThomModel) (r : I) (j : Bool)
    (G : LiftedGerm T (I × SolidTorus)) (a : Matching 2)
    (he : G.pullback (ExteriorPlacement.outside (coreInputs r)) =
      (LiftedGerm.mk _ (coreCylinderLift p q R hp hq hne T)).pullback
        (ExteriorPlacement.outside (coreInputs r))) :
    (∀ i, JoinedIn (G.surface.pullback ((ContinuousMap.id I).prodMap (diskAt j))).carrier
      (foot p q i) (foot p q (a.σ i))) ↔ a = nested :=
  have hs := congrArg (fun M => M.surface.carrier) (same_on_meridian r j he)
  hs ▸ matching_iff hne (diskAt j p).1 a

open CategoryTheory Gl2 Gl2.Annular Strict

/-- Insert the two stationary foam readings in the matching identified by
the paths of the physical cylinder. The contracted open pair gives exactly
the length-zero identity at the nested matching in the normalized disk trace
(X 1752–1760, F 572–576). -/
theorem trace_cylinder {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k]
    [Algebra k R] (P : Pigments R) (hT : Transcendental k P.teeVal) (r : Matching 2)
    {p q : Disk} (hne : p ≠ q) (z : Circle) (a : Matching 2)
    (reading : ∀ i, JoinedIn (sectionAt p q z) (foot p q i) (foot p q (a.σ i))) :
    let D := matchingDisk hT r
    let Δ := Bimodule.diagonal D
    let idFoam := 𝟙 (MeridionalBank.bank (k := k) P r a 0)
    Trace.insertZero Δ a (((Bimodule.rightUnitHom Δ).app a a).f
      (MeridionalBank.pair P hT r idFoam idFoam)) = Trace.insertZero Δ nested (D.id nested) := by
  obtain rfl := (matching_iff hne z a).mp reading
  exact congrArg (Trace.insertZero _ _) (MeridionalBank.contract_cylinder P hT r _ 0)

end ExoticS4.Spikes.MeridionalCylinderReading
