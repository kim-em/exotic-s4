module

public import ExoticS4.Lib.ArcGroup.RationalFixedVectors
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
public import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.SmoothConnected
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Faithful flatness from finite-jet coverage

In X §7, lines 4796–4808, the moving-wire morphism on the central quotient
is `ν : P → J`, where `J` is the positive loop group of `PGL₂`. Surjectivity
onto the points of each finite jet scheme forces injectivity on coordinate
algebras, since every regular function on `J` comes from one jet. This makes
`ν` faithfully flat. The projective matrix version below takes the coordinate
morphism and its agreement with matrix-valued points as hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Matrix TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped MatrixGroups PowerSeries

namespace ExoticS4.ArcGroup

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.Smooth k H] {P : _root_.CommHopfAlgCat.{u} k}

/-- The loop induced by a point of the source of a morphism to a positive
loop group. Here `f` is the contravariant coordinate morphism. -/
def loopOfSourcePoint (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H) ⟶ P) :
    WithConv (P →ₐ[k] k) →* WithConv (H →ₐ[k] k⟦X⟧) :=
  (positiveLoopPointsMulEquiv k H k).toMonoidHom.comp (BialgHom.mapDomain f.hom)

/-- A morphism to the positive loop group of a smooth affine group is
faithfully flat if its field-valued points cover the jets of every positive
order. The order and jet point may both affect the chosen lift. -/
theorem faithfullyFlat_of_jet_surjective
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k H) ⟶ P)
    (hjets : ∀ N : ℕ, Function.Surjective
      ((jetProjection k H k (N + 1)).comp (loopOfSourcePoint f))) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have : IsReduced (positiveLoopHopfAlgebra k H) :=
    ⟨fun a ha ↦ positiveLoop_eq_zero_of_forall_point (K := k) a fun p ↦ (ha.map p).eq_zero⟩
  apply CommHopfAlgCat.faithfullyFlat_of_injective_of_isGeometricallyReduced
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  apply positiveLoop_eq_zero_of_forall_point (K := k) a
  intro q
  induction a using Quotient.inductionOn with
  | _ y =>
    obtain ⟨N, a⟩ := y
    let g := positiveLoopPointsMulEquiv k H k (toConv q)
    obtain ⟨p, hp⟩ := hjets N (jetProjection k H k (N + 1) g)
    have hN := congrArg (BialgHom.mapDomain (jetTruncation k H N)) hp
    simp only [MonoidHom.comp_apply, mapDomain_jetTruncation_jetProjection] at hN
    simp only [loopOfSourcePoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, g,
      jetProjection_positiveLoopPointsMulEquiv] at hN
    have he := congrArg (fun z ↦ z.ofConv a) hN
    simpa only [BialgHom.mapDomain_apply_apply, ofConv_toConv, DirectLimit.Bialgebra.of_apply,
      ha, map_zero] using he.symm

/-- For the paper's projective quotient `P → L⁺PGL₂`, a family of compatible
projective matrix representatives covering every positive jet suffices for
faithful flatness of the coordinate morphism. -/
theorem faithfullyFlat_of_projective_matrix_jets {Γ : Type*}
    (f : _root_.CommHopfAlgCat.of k (positiveLoopHopfAlgebra k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)) ⟶ P)
    (points : Γ → WithConv (P →ₐ[k] k)) (matrices : Γ → PGL(Fin 2, k⟦X⟧))
    (hpoints : ∀ z, loopOfSourcePoint f (points z) = projectiveMatrixPoint k _ (matrices z))
    (hjets : ∀ N : ℕ, Function.Surjective (fun z ↦ projectiveJet k (N + 1) (matrices z))) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  apply faithfullyFlat_of_jet_surjective
  intro N q
  let e := jetPointsMulEquiv k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k) k (N + 1)
  obtain ⟨g, hg⟩ := (projectiveMatrixPoint_bijective k _).surjective (e q)
  obtain ⟨z, hz⟩ := hjets N g
  refine ⟨points z, e.injective ?_⟩
  dsimp only [e]
  rw [MonoidHom.comp_apply, jetPointsMulEquiv_jetProjection, hpoints,
    mapValue_projectiveMatrixPoint]
  exact (congrArg (projectiveMatrixPoint k _) hz).trans hg

end ExoticS4.ArcGroup
