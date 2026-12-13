import ExoticS4.Paper.Manifold.ExplicitHandlebody
import ExoticS4.Paper.Manifold.KnotBarPantsBasis

/-! # Explicit C7 handles indexed by the nonreference vertices

For X 1493–1495 this specializes the actual ball-with-handles quotient to
genus `27+n` and indexes its free basis by all vertices except vertex zero.
The boundary pants have not yet been identified with this quotient.
-/

namespace ExoticS4.KnotBar.Pants

/-- The actual explicit topological handle attachment in each C7 genus
(X 1489–1504). No smooth boundary structure is asserted here. -/
noncomputable abbrev ModelHandlebody (n : ℕ) := ExplicitHandlebody.space (genus n)

/-- The based point in the zero-handle (X 1493–1495). -/
noncomputable def modelHandlebodyPoint (n : ℕ) : ModelHandlebody n :=
  ExplicitHandlebody.basepoint (genus n)

/-- Index the handles by exactly the nonreference vertex labels
(X 1493–1495). -/
noncomputable def handleLabelEquiv (n : ℕ) : BasisLabel n ≃ Fin (genus n) :=
  Fintype.equivOfCardEq (by simp [BasisLabel, genus]; omega)

/-- The actual van Kampen free basis, with the C7 nonreference labels
(X 1493–1495). -/
noncomputable def modelHandlebodyBasis (n : ℕ) : FreeGroup (BasisLabel n) ≃*
    OAI.AlgebraicTopology.VanKampen.Loops (ModelHandlebody n) (modelHandlebodyPoint n) :=
  (FreeGroup.freeGroupCongr (handleLabelEquiv n)).trans
    (Classical.choose (ExplicitHandlebody.exists_freeBasis (genus n)))

/-- Each labeled generator follows the specified closed handle and crosses its
co-core once; no boundary cuff is being substituted for this loop (X 1493–1495). -/
theorem modelHandlebodyBasis_generator (n : ℕ) (j : BasisLabel n) :
    modelHandlebodyBasis n (FreeGroup.of j) =
      ((ExplicitHandlebody.decomposition (genus n)).starCover
        (ExplicitHandlebody.corePoint (genus n)) ExplicitHandlebody.diskCenter).stableLetter
          (handleLabelEquiv n j) false := by
  change (Classical.choose (ExplicitHandlebody.exists_freeBasis (genus n)))
    (FreeGroup.map (handleLabelEquiv n) (FreeGroup.of j)) = _
  rw [FreeGroup.map.of]
  exact Classical.choose_spec (ExplicitHandlebody.exists_freeBasis (genus n)) _

/-- The loop assigned to a vertex, with the reference vertex assigned the
constant class (X 1493–1495). -/
noncomputable def modelVertexLoop {n : ℕ} (v : Vertex n) :=
  modelHandlebodyBasis n (vertexWord v)

/-- The reference vertex gives the trivial based loop (X 1494–1495). -/
@[simp] theorem modelVertexLoop_zero (n : ℕ) : modelVertexLoop (n := n) (.inl 0) = 1 := by
  simp [modelVertexLoop]

/-- The other vertices give an actual free basis of the quotient's fundamental
group (X 1493–1495). -/
@[simp] theorem modelVertexLoop_basisVertex {n : ℕ} (j : BasisLabel n) :
    modelVertexLoop (basisVertex j) = modelHandlebodyBasis n (FreeGroup.of j) := by
  simp [modelVertexLoop]

end ExoticS4.KnotBar.Pants
