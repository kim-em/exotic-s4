module

public import ExoticS4.Lib.Lasagna.Skein

/-!
# Relabeling the signed lasagna relations

In the relations of F l.199–210, the ball charts, boundary links and exterior
surface stay fixed under a change of label coefficients. The permutation sign
on each homogeneous summand depends on the original homological degrees.
-/

@[expose] public section

namespace ExoticS4.Filling

open scoped Manifold ContDiff

variable {H H' : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- Apply one map to every input label of the same filling (X l.278–280, F l.199–206). -/
def mapLabels (f : ∀ ℓ, H ℓ → H' ℓ) (F : Filling H W o c) : Filling H' W o c :=
  { F with label := fun i => f (F.link i) (F.label i) }

/-- Relabeling commutes with replacing a single input label (F l.207–209). -/
theorem mapLabels_updateLabel (f : ∀ ℓ, H ℓ → H' ℓ) (F : Filling H W o c)
    (i : Fin F.n) (v : H (F.link i)) :
    (F.updateLabel i v).mapLabels f = (F.mapLabels f).updateLabel i (f (F.link i) v) := by
  simp only [mapLabels, updateLabel]
  congr 1
  exact Pi.map_update (f := fun j => f (F.link j)) F.label i v

/-- The original ball keeps its parametrization and support after relabeling
(F l.199–210). -/
theorem IsInUnitBall.mapLabels {ℓ : FramedLink} {G : BallFilling H ℓ}
    (h : G.IsInUnitBall) (f : ∀ ℓ, H ℓ → H' ℓ) : (G.mapLabels f).IsInUnitBall :=
  h

/-- Relabeling preserves the geometry and input identification of an isotopy
(F l.203–209). -/
theorem IsotopicAlong.mapLabels {F F' : Filling H W o c} {Φ e}
    (h : F.IsotopicAlong F' Φ e) (f : ∀ ℓ, H ℓ → H' ℓ) :
    (F.mapLabels f).IsotopicAlong (F'.mapLabels f) Φ e :=
  ⟨h.1, fun j => congrArg (Sigma.map id f) (h.2.1 j), h.2.2⟩

/-- The original graft identifies the relabeled inputs with the same target slots
(F l.207–210). -/
theorem IsSubstAlong.mapLabels {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} {e} (h : F.IsSubstAlong i G F' e)
    (f : ∀ ℓ, H ℓ → H' ℓ) :
    (F.mapLabels f).IsSubstAlong i (G.mapLabels f) (F'.mapLabels f) e :=
  ⟨fun j => ⟨congrArg (Sigma.map id f) (h.1 j).1, (h.1 j).2⟩,
    fun j => ⟨congrArg (Sigma.map id f) (h.2.1 j).1, (h.2.1 j).2⟩,
    h.2.2⟩

variable {k k' : Type} [CommRing k] [CommRing k']
  [∀ ℓ, AddCommGroup (H ℓ)] [∀ ℓ, Module k (H ℓ)]
  [∀ ℓ, AddCommGroup (H' ℓ)] [∀ ℓ, Module k' (H' ℓ)]
  {grade : ∀ ℓ, ℤ → Submodule k (H ℓ)} {grade' : ∀ ℓ, ℤ → Submodule k' (H' ℓ)}

/-- For each homogeneous degree tuple, relabeling preserves the Koszul sign of
the input permutation (F l.203–209). Ordered isotopies allow arbitrary labels. -/
theorem SignedIsotopy.mapLabels {F F' : Filling H W o c} {ε : ℤˣ}
    (h : F.SignedIsotopy grade F' ε) (f : ∀ ℓ, H ℓ → H' ℓ)
    (hf : ∀ ℓ d v, v ∈ grade ℓ d → f ℓ v ∈ grade' ℓ d) :
    (F.mapLabels f).SignedIsotopy grade' (F'.mapLabels f) ε :=
  match h with
  | .ordered hi he => .ordered (hi.mapLabels f) he
  | .homogeneous hi degree hd =>
    .homogeneous (hi.mapLabels f) degree (fun j => hf _ _ _ (hd j))

/-- For each homogeneous degree tuple, the relabeled graft has the same Koszul
sign on the flattened inputs (F l.207–210). Ordered grafts allow arbitrary labels. -/
theorem SignedSubst.mapLabels {F F' : Filling H W o c} {i : Fin F.n}
    {G : BallFilling H (F.link i)} {ε : ℤˣ}
    (h : F.SignedSubst grade i G F' ε) (f : ∀ ℓ, H ℓ → H' ℓ)
    (hf : ∀ ℓ d v, v ∈ grade ℓ d → f ℓ v ∈ grade' ℓ d) :
    (F.mapLabels f).SignedSubst grade' i (G.mapLabels f) (F'.mapLabels f) ε :=
  match h with
  | .ordered ⟨e, he, hs⟩ => .ordered ⟨e, he, hs.mapLabels f⟩
  | .homogeneous hs outer inner ho hi =>
    .homogeneous (hs.mapLabels f) outer inner (fun j => hf _ _ _ (ho j))
      (fun j => hf _ _ _ (hi j))

end ExoticS4.Filling
