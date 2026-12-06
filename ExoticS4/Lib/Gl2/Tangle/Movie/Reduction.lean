/- Cancellation programs for local Hom tests (F l.1272–1283; Bar-Natan §8.3). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SingleHom
public import ExoticS4.Lib.Gl2.Tangle.CxExpand
public import ExoticS4.Lib.Gl2.Tangle.Local
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTerm

/-!
# Computing the cancellation maps

A reduction program records raw Gaussian pivots and explicit vertex decompositions,
including `FoamCat.delooping`. Its evaluator computes both corrected chain maps and
all homotopies using the merged Gaussian cancellation theorem. No chain maps or
contracting homotopies are fields of a pivot step. The final base-Hom equivalence
is still a separate theorem: cancellation alone cannot prove a foam lattice bound.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A]

/-- Additive realization of a single term has the same single-term presentation. -/
theorem map_single {B : Type*} [Category B] [Preadditive B]
    (F : A ⥤ B) [F.Additive] (X : A) (n : ℤ) :
    (Cx.map F).obj (single X n) = single (F.obj X) n := by
  dsimp [Cx.map, single, Functor.mapMat_]
  congr 1
  exact funext fun _ => funext fun _ => F.map_zero _ _

/-- A finite, checkable cancellation program ending at one specified object.
An expansion can use the actual cup/cap delooping isomorphisms. -/
inductive ReductionToSingle (X : A) (n : ℤ) : Cx A → Type _
  | stop : ReductionToSingle X n (single X n)
  | iso {K L : Cx A} (e : K ≅ L) (next : ReductionToSingle X n L) :
      ReductionToSingle X n K
  | pivot {K : Cx A} (D : SplitPivot K) (next : ReductionToSingle X n D.complex) :
      ReductionToSingle X n K
  | expand {K : Cx A} (Y : K.X.ι → Mat_ A)
      (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
      (next : ReductionToSingle X n (K.expand Y e)) : ReductionToSingle X n K

/-- Execute a program: every Gaussian correction and homotopy is computed by
`SplitPivot.homotopyEquiv`, rather than requested again from movie authors. -/
def ReductionToSingle.equiv {X : A} {n : ℤ} {K : Cx A}
    (r : ReductionToSingle X n K) : HEquiv K (single X n) :=
  match r with
  | .stop => HEquiv.refl _
  | .iso e next => (HEquiv.ofIso e).trans next.equiv
  | .pivot D next => D.homotopyEquiv.trans next.equiv
  | .expand Y e next => (HEquiv.ofIso (expandIso _ Y e)).trans next.equiv

variable {k : Type*} [CommRing k] [Linear k A]

/-- The local Hom reduction produced by two finite cancellation programs. -/
def ReductionToSingle.homReduction {X Y : A} {n : ℤ} {K L : Cx A}
    (r : ReductionToSingle X n K) (s : ReductionToSingle Y n L) :
    LocalHomReduction K L (single X n) (single Y n) :=
  LocalHomReduction.ofHEquivs r.equiv s.equiv

/-- A usable coefficient-one test with all cancellation maps computed from raw pivots.
The remaining input is precisely the base foam-Hom calculation, not hidden in the program. -/
theorem ReductionToSingle.compare_one {X Y : A} {n : ℤ} {K L : Cx A}
    (r : ReductionToSingle X n K) (s : ReductionToSingle Y n L)
    (e : (X ⟶ Y) ≃ₗ[k] k) {φ ψ : K ⟶ L}
    (hφ : e ((r.equiv.inv ≫ φ ≫ s.equiv.hom).f () ()) = 1)
    (hψ : e ((r.equiv.inv ≫ ψ ≫ s.equiv.hom).f () ()) = 1) : Homotopic φ ψ :=
  compare_single_reductions r.equiv s.equiv e hφ hψ

end ExoticS4.Gl2.Tangle.Cx
