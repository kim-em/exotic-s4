module

public import ExoticS4.Lib.Annular.RadialClosure
public import ExoticS4.Lib.Gl2.Tangle.CxAdjunction

/-!
# Enriched adjunction in the routed radial disk

The marked birth and saddle of X l.4685–4695 give the normalized
adjunction of F l.1248–1255 on the quantum-preserving Hom complexes of
finite foam complexes. The ambient inputs on each side are free.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Strict

variable {R k B : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

instance placeAdditive : (place (P := P) (k := k) (B := B)).Additive where
  map_add := FoamCat.tensor.map_add_left _ _ (𝟙 FoamCat.curlCore)

instance placeLinear : (place (P := P) (k := k) (B := B)).Linear k where
  map_smul f r := FoamCat.hom_ext (Matrix.ext fun σ τ => by
    simp only [place_entry, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_mul_assoc])

instance closeAdditive : (close (P := P) (k := k) (B := B)).Additive :=
  inferInstanceAs
    (FoamCat.reindex Function.Embedding.inl ⋙ FoamCat.shiftFunctor P k B (-1)).Additive

instance closeLinear : (close (P := P) (k := k) (B := B)).Linear k where
  map_smul f r := FoamCat.hom_ext (Matrix.mul_smul _ r f.val)

variable {I J : Type} (K : I → Cx (FoamCat P k B)) (L : J → Cx (FoamCat P k (B ⊕ Unit)))

/-- The right adjunction on the routed disk, with strict triangles and
naturality on all homological chains in the quantum-preserving enrichment
(F l.1248–1255, X l.4685–4695). -/
def normalizedAdjunction₀ : NormalizedAdjunction
    (Cx.AdjunctionOn.leftFunctor (k := k) K L place close)
    (Cx.AdjunctionOn.rightFunctor K L place close) :=
  Cx.AdjunctionOn.normalizedAdjunction₀ K L adjunction

/-- The normalized unit has the marked undotted birth on the input summands. -/
theorem normalizedAdjunction₀_unit_entry (x : Cx.AdjunctionOn.LeftInput I J)
    (i : (Cx.AdjunctionOn.realizeLeft K L place close x).X.ι) :
    (normalizedAdjunction₀ K L).unit x i i =
      cup ((Cx.AdjunctionOn.realizeLeft K L place close x).X.X i) :=
  (Cx.AdjunctionOn.normalizedAdjunction₀_unit_entry K L adjunction x i).trans (adjunction_unit _)

/-- The normalized counit is the marked closing saddle with its subdivision
cylinder on each target summand (X l.4685–4692). -/
theorem normalizedAdjunction₀_counit_entry (y : Cx.AdjunctionOn.RightInput I J)
    (i : (Cx.AdjunctionOn.realizeRight K L place close y).X.ι) :
    (normalizedAdjunction₀ K L).counit y i i =
      cap ((Cx.AdjunctionOn.realizeRight K L place close y).X.X i) := by
  rw [normalizedAdjunction₀, Cx.AdjunctionOn.normalizedAdjunction₀_counit_entry]
  change place.map (𝟙 _) ≫ cap _ = _
  simp

/-- Each entry is bent using the undotted birth at that spectator web,
including on nonclosed Hom matrices (F l.812–826, 1539–1545). -/
theorem normalizedAdjunction₀_mate_entry (x : Cx.AdjunctionOn.LeftInput I J)
    (y : Cx.AdjunctionOn.RightInput I J)
    (f : ((Cx.map place).obj (Cx.AdjunctionOn.realizeLeft K L place close x)).X ⟶
      (Cx.AdjunctionOn.realizeRight K L place close y).X)
    (i : (Cx.AdjunctionOn.realizeLeft K L place close x).X.ι)
    (j : (Cx.AdjunctionOn.realizeRight K L place close y).X.ι) :
    ((normalizedAdjunction₀ K L).mate x y).f f i j = homEquiv _ _ (f i j) :=
  (Cx.AdjunctionOn.normalizedAdjunction₀_mate_entry K L adjunction x y f i j).trans
    (congrArg (· ≫ close.map (f i j)) (adjunction_unit _))

end ExoticS4.Annular.RadialClosure
