import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Contractibility of open vertex stars

For the faces of the dual graph in X 1489–1496, use the proved open-star
deformation onto the vertex. This needs no classification theorem for surfaces.
-/

namespace ExoticS4.FiniteSimplicial

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-- Every open vertex star contracts to its vertex (X 1489–1496). -/
theorem contractibleSpace_openStar {ι : Type*} (K : AbstractSimplicialComplex ι) (v : ι) :
    ContractibleSpace (K.openStarRealization v) := by
  classical
  let w : ({v} : Set ι) := ⟨v, rfl⟩
  have hcone : IsCone (K.restrict {v}).toPreAbstractSimplicialComplex w := by
    constructor
    · exact (K.restrict {v}).singleton_mem w
    · intro σ hσ
      obtain ⟨u, hu⟩ := ((K.restrict {v}).isRelLowerSet_faces hσ).1
      have hw : w ∈ σ := (Subsingleton.elim u w) ▸ hu
      simpa only [Finset.insert_eq_of_mem hw] using hσ
  let :=  contractibleSpace_realization_of_isCone hcone
  rw [← K.openStarRealizationSet_singleton v]
  exact (K.openStarHomotopyEquiv {v}).contractibleSpace

end ExoticS4.FiniteSimplicial
