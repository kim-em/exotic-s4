/- The empty-link unit needed by the several-ball operation (F l.1196–1206, 1294–1302). -/
module

public import ExoticS4.Lib.Interfaces.Gl2Movie

/-!
# The unit of the reduced vacuum

The one-dimensional empty-link unit follows from the disk comparison and the
matching rank formula. It represents the identity of the empty foam.
-/

@[expose] public noncomputable section

namespace ExoticS4

open CategoryTheory Gl2.Tangle

variable {k : Type} [Field k]

namespace Matching

/-- The empty matching that presents the zero-endpoint disk (F l.1201–1206). -/
def empty : Matching 0 where
  σ := Equiv.refl _
  invol i := i.elim0
  noFix i := i.elim0
  noncrossing i := i.elim0

end Matching

namespace Gl2DiskTheory

/-- The total Hom out of the empty matching has only the `(0,0)` summand.
The rank claim uses the finite-piece hypothesis of F:2.2 (F l.1201–1247). -/
theorem finrank_empty (D : Gl2DiskTheory k) :
    Module.finrank k ((D.disk 0).Hom (D.web Matching.empty) (D.web Matching.empty)).H = 1 := by
  let A := (D.disk 0).Hom (D.web Matching.empty) (D.web Matching.empty)
  have hzero {h q : ℤ} (hp : (h, q) ≠ (0, 0)) : A.Hdeg h q = ⊥ := by
    by_cases hh : h = 0
    · subst h
      have hq : q ≠ 0 := fun he => hp (by simp [he])
      have := D.hom_finite 0 Matching.empty Matching.empty q
      apply Submodule.finrank_eq_zero.mp
      rw [D.hom_rank, Matching.circleCount_self]
      simp [arcRank, hq]
    · exact D.hom_h 0 Matching.empty Matching.empty h q hh
  have hall : A.Hdeg 0 0 = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨s, hs⟩ := A.exists_sum_HProj x
    rw [hs]
    apply Submodule.sum_mem
    rintro ⟨h, q⟩ _
    by_cases hp : (h, q) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact A.HProj_mem (0, 0) x
    · have hx := A.HProj_mem (h, q) x
      change A.HProj (h, q) x ∈ A.Hdeg h q at hx
      rw [hzero hp, Submodule.mem_bot] at hx
      rw [hx]
      exact (A.Hdeg 0 0).zero_mem
  have hr := (D.end_web 0 Matching.empty).2
  change Module.finrank k (A.Hdeg 0 0) = 1 at hr
  change Module.finrank k A.H = 1
  calc
    _ = Module.finrank k (⊤ : Submodule k A.H) := (finrank_top k A.H).symm
    _ = Module.finrank k (A.Hdeg 0 0) :=
      congrArg (fun S : Submodule k A.H => Module.finrank k S) hall.symm
    _ = 1 := hr

end Gl2DiskTheory

namespace FunctorialGl2Theory

variable (T : FunctorialGl2Theory k)

/-- The empty foam, in the actual reduced foam disk. -/
abbrev vacuumComplex : GComplex k :=
  FoamCat.Reduced.homComplex (Diagram.vacuum (P := T.pigments)) (Diagram.vacuum (k := k))

/-- The matching disk comparison transports the one-dimensional calculation
to the empty foam (F l.1196–1206, 1294–1302). -/
theorem finrank_vacuum : Module.finrank k T.vacuumComplex.H = 1 :=
  let a := T.web Matching.empty
  (LinearEquiv.ofBijective (T.vacuumComparison.map a a).mapH
    (T.vacuum_fullyFaithful a a)).finrank_eq.symm.trans T.toGl2DiskTheory.finrank_empty

/-- The class of the empty foam identity. -/
def vacuumClass : T.vacuumComplex.H :=
  FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)

/-- The identity class of the empty foam is nonzero because it acts by identity on
the one-dimensional vacuum homology. -/
theorem vacuumClass_ne_zero : T.vacuumClass ≠ 0 := by
  intro hv
  have h (x : T.vacuumComplex.H) : x = 0 := by
    have hx := LinearMap.congr_fun (FoamCat.Reduced.mapFrom_id
      (Diagram.vacuum (P := T.pigments)) (Diagram.vacuum (k := k))) x
    change (FoamCat.Reduced.homComp Diagram.vacuum Diagram.vacuum Diagram.vacuum).mapH₂
      T.vacuumClass x = x at hx
    rw [hv, map_zero, LinearMap.zero_apply] at hx
    exact hx.symm
  have : Subsingleton T.vacuumComplex.H := ⟨fun x y => (h x).trans (h y).symm⟩
  exact one_ne_zero
    (T.finrank_vacuum.symm.trans (Module.finrank_eq_zero_of_subsingleton k T.vacuumComplex.H))

/-- The empty foam spans the vacuum homology (F l.1287–1302). -/
theorem vacuumClass_spans (x : T.vacuumComplex.H) : ∃ a : k, x = a • T.vacuumClass :=
  let ⟨a, ha⟩ :=
    (finrank_eq_one_iff_of_ne_zero' T.vacuumClass T.vacuumClass_ne_zero).mp T.finrank_vacuum x
  ⟨a, ha.symm⟩

/-- With the canonical empty diagram as the reference, the geometric empty link
has the vacuum homology (F l.1287–1302). -/
def emptyLinkEquivVacuum
    (normalization : (T.spherical.diagram FramedLink.empty).diagram.complex = Diagram.vacuum) :
    T.linkHomology FramedLink.empty ≃ₗ[k] T.vacuumComplex.H := by
  change (FoamCat.Reduced.homComplex Diagram.vacuum
    (T.spherical.diagram FramedLink.empty).diagram.complex).H ≃ₗ[k] T.vacuumComplex.H
  rw [normalization]

end FunctorialGl2Theory

end ExoticS4
