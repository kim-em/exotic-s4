/- Rank-zero local Hom after Gaussian cancellation (F l.1272–1283; Bar-Natan §8.3). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction

/-!
# The zero case of the local Hom bound

When finite Gaussian/delooping programs leave single terms in different homological
degrees, every map is nullhomotopic, over any preadditive category and hence integrally.
This does not assume a foam normal form. Equal homological degrees still require the
integral homogeneous foam lattice calculation; neither a generic-fibre entry nor a
Gaussian program supplies that calculation.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]

/-- The actual zero chain map; the finite-complex category has no bundled
preadditive instance, so its representative is specified explicitly. -/
def zeroMap (K L : Cx A) : K ⟶ L where
  f := 0
  deg := IsHomog.zero
  comm := Limits.comp_zero.trans Limits.zero_comp.symm

/-- Different single-term homological degrees force the sole chain-map entry to vanish. -/
theorem single_entry_zero_of_ne {X Y : A} {n m : ℤ} (hne : n ≠ m)
    (φ : single X n ⟶ single Y m) : φ.f () () = 0 := by
  exact Classical.byContradiction fun h => hne ((φ.deg () () h).trans (add_zero n)).symm

/-- Thus the raw Hom module of different single-term degrees is zero. -/
theorem single_map_zero_of_ne {X Y : A} {n m : ℤ} (hne : n ≠ m)
    (φ : single X n ⟶ single Y m) : φ = zeroMap _ _ :=
  single_entry_ext (single_entry_zero_of_ne hne φ)

/-- Cancellation reflects the rank-zero bound, with no base foam-Hom hypothesis. -/
theorem ReductionToSingle.homotopic_of_ne {X Y : A} {n m : ℤ} {K L : Cx A}
    (r : ReductionToSingle X n K) (s : ReductionToSingle Y m L) (hne : n ≠ m)
    (φ ψ : K ⟶ L) : Homotopic φ ψ :=
  (LocalHomReduction.ofHEquivs r.equiv s.equiv).reflect
    (.of_eq ((single_map_zero_of_ne hne _).trans (single_map_zero_of_ne hne _).symm))

/-- All homotopy classes vanish when the computed surviving degrees differ. -/
theorem ReductionToSingle.nullhomotopic_of_ne {X Y : A} {n m : ℤ} {K L : Cx A}
    (r : ReductionToSingle X n K) (s : ReductionToSingle Y m L) (hne : n ≠ m)
    (φ : K ⟶ L) : Homotopic φ (zeroMap K L) :=
  r.homotopic_of_ne s hne φ (zeroMap K L)

end ExoticS4.Gl2.Tangle.Cx
