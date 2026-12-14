import ExoticS4.Paper.Manifold.FourPlatCrossingChartStar

/-!
# Five compatibility equations for the marked crossing cover

The outside component is preferred. The three outside generators give equality of
the vertex restrictions, and the two inside generators give equality after
conjugation by the one nonpreferred stable letter. See X, lines 947–955 and
1034–1039.
-/

open Set Metric MulOpposite
open OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

variable {G : Type*} [Group G]

private theorem op_freeBasis_hom_ext {A : Type*} [Group A] {ι : Type*}
    (e : A ≃* FreeGroup ι) {f g : Aᵐᵒᵖ →* G}
    (h : ∀ i, f (op (e.symm (FreeGroup.of i))) = g (op (e.symm (FreeGroup.of i)))) :
    f = g := by
  let m := (MulEquiv.opOp A).toMonoidHom.comp e.symm.toMonoidHom
  have he : (MonoidHom.op f).comp m = (MonoidHom.op g).comp m := by
    apply FreeGroup.ext_hom
    intro i
    exact congrArg op (h i)
  apply MonoidHom.ext
  intro a
  have hx := DFunLike.congr_fun he (e a.unop)
  change op (f (op (e.symm (e a.unop)))) = op (g (op (e.symm (e a.unop)))) at hx
  simpa only [e.symm_apply_apply, MulOpposite.op_unop] using op_injective hx

private def stableValues (s : G) : Unit → Bool → G := fun _ j ↦ Bool.rec 1 s j

private theorem crossingChartStar_preferred_letter :
    crossingChartStar.stableLetter () false = 1 :=
  crossingChartStar.stableLetter_preferred ()

variable
  (outsideBasis : FundamentalGroup (Side ((closedBall (-1 : ℂ) 1)ᶜ)) outsideMark ≃*
    FreeGroup (Fin 3))
  (insideBasis : FundamentalGroup (Side (ball (-1 : ℂ) 1)) insideMark ≃* FreeGroup (Fin 2))
  (f : crossingChartStar.CenterGroup →* G)
  (g : crossingChartStar.SideGroup () →* G) (s : G)

/-- Agreement on the three outside generators and conjugate agreement on the two inside
generators. The bases are supplied in Mathlib's fundamental groups and each generator is
passed to its traversal-order loop class (X l.947–955 and 1034–1039). -/
def crossingChartStarEdgeEquations : Prop :=
  (∀ i : Fin 3,
    let p : crossingChartStar.OverlapGroup () false := op (outsideBasis.symm (FreeGroup.of i))
    f (crossingChartStar.left () false p) = g (crossingChartStar.right () false p)) ∧
  (∀ i : Fin 2,
    let p : crossingChartStar.OverlapGroup () true := op (insideBasis.symm (FreeGroup.of i))
    f (crossingChartStar.left () true p) = s * g (crossingChartStar.right () true p) * s⁻¹)

/-- Given the overlap bases, the vertex maps and the image of the nonpreferred stable letter,
compatibility on both overlap groups is equivalent to the five equations on their generators
(X l.947–955 and 1034–1039). -/
theorem crossingChartStar_compatible_iff :
    crossingChartStar.Compatible f (fun _ ↦ g) (fun _ j ↦ Bool.rec 1 s j) ↔
      crossingChartStarEdgeEquations outsideBasis insideBasis f g s := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa only [stableValues, MulAut.conj_apply, one_mul, inv_one, mul_one] using
        h.2 () false (op (outsideBasis.symm (FreeGroup.of i)))
    · exact h.2 () true (op (insideBasis.symm (FreeGroup.of i)))
  · intro h
    refine ⟨fun _ ↦ rfl, ?_⟩
    rintro ⟨⟩ (_ | _) p
    · have he : f.comp (crossingChartStar.left () false) =
          g.comp (crossingChartStar.right () false) :=
        op_freeBasis_hom_ext outsideBasis h.1
      simpa only [MonoidHom.comp_apply, stableValues, MulAut.conj_apply, one_mul,
        inv_one, mul_one] using DFunLike.congr_fun he p
    · have he : f.comp (crossingChartStar.left () true) =
          (MulAut.conj s).toMonoidHom.comp (g.comp (crossingChartStar.right () true)) :=
        op_freeBasis_hom_ext insideBasis h.2
      exact DFunLike.congr_fun he p

/-- Given two homomorphisms from the chart-complement loop group with the same restrictions
to both vertex groups and the same value on the nonpreferred stable letter, the homomorphisms
are equal (X l.947–955 and 1034–1039). -/
theorem crossingChartStar_lift_unique
    {F L : Loops ChartLinkComplement crossingChartStar.basepoint →* G}
    (hU : F.comp crossingChartStar.fromU = L.comp crossingChartStar.fromU)
    (hV : F.comp (crossingChartStar.fromV ()) = L.comp (crossingChartStar.fromV ()))
    (hs : F (crossingChartStar.stableLetter () true) = L (crossingChartStar.stableLetter () true)) :
    F = L := by
  apply crossingChartStar.unique_lift hU
  · rintro ⟨⟩
    exact hV
  · rintro ⟨⟩ (_ | _)
    · rw [crossingChartStar_preferred_letter, map_one, map_one]
    · exact hs

private theorem crossingChartStar_compatible_of_lift
    {F : Loops ChartLinkComplement crossingChartStar.basepoint →* G}
    (hU : F.comp crossingChartStar.fromU = f)
    (hV : F.comp (crossingChartStar.fromV ()) = g)
    (hs : F (crossingChartStar.stableLetter () true) = s) :
    crossingChartStar.Compatible f (fun _ ↦ g) (stableValues s) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  rintro ⟨⟩ j p
  have hletter : F (crossingChartStar.stableLetter () j) = stableValues s () j := by
    cases j
    · rw [crossingChartStar_preferred_letter, map_one]
      rfl
    · exact hs
  have hright : F (crossingChartStar.fromV () (crossingChartStar.right () j p)) =
      g (crossingChartStar.right () j p) :=
    DFunLike.congr_fun hV _
  calc
    f (crossingChartStar.left () j p) =
      F (crossingChartStar.fromU (crossingChartStar.left () j p)) :=
        (DFunLike.congr_fun hU _).symm
    _ = F (MulAut.conj (crossingChartStar.stableLetter () j)
          (crossingChartStar.fromV () (crossingChartStar.right () j p))) :=
        congrArg F (crossingChartStar.compat () j p)
    _ = _ := by
      simp only [MulAut.conj_apply, map_mul, map_inv, hletter, hright]

/-- Given the overlap bases, the vertex maps and the image of the nonpreferred stable letter,
a unique homomorphism extends these data exactly when the five equations hold
(X l.947–955 and 1034–1039). -/
theorem crossingChartStar_mapping_iff :
    (∃! F : Loops ChartLinkComplement crossingChartStar.basepoint →* G,
      F.comp crossingChartStar.fromU = f ∧
        F.comp (crossingChartStar.fromV ()) = g ∧
        F (crossingChartStar.stableLetter () true) = s) ↔
      crossingChartStarEdgeEquations outsideBasis insideBasis f g s := by
  constructor
  · rintro ⟨F, ⟨hU, hV, hs⟩, _⟩
    exact (crossingChartStar_compatible_iff outsideBasis insideBasis f g s).mp
      (crossingChartStar_compatible_of_lift f g s hU hV hs)
  · intro h
    obtain ⟨F, ⟨hU, hV, hs⟩, _⟩ := crossingChartStar.mapping
      ((crossingChartStar_compatible_iff outsideBasis insideBasis f g s).mpr h)
    refine ⟨F, ⟨hU, hV (), hs () true⟩, ?_⟩
    rintro L ⟨hL, hL', hLs⟩
    exact crossingChartStar_lift_unique (hL.trans hU.symm) (hL'.trans (hV ()).symm)
      (hLs.trans (hs () true).symm)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
