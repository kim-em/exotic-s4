/-
The module-level Fubini maps used by simultaneous normalized bars, Route S K.9.
F l.267-268, 427-438, 549-576; blueprint-F 5.3.
-/
module

public import ExoticS4.Lib.Strict.TraceModules
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Fubini for sums and normalization quotients

The two independent algebraic rearrangements are explicit linear equivalences:
reindexing a direct sum of direct sums, and imposing two normalization submodules
in either order. Neither swaps tensor factors, so neither introduces a Koszul sign.

`TraceComplex` constructs the cyclic differential. `SeamSymmetry` exchanges
simultaneous product seams on the resulting chains, and `TraceShuffleSymmetry`
proves that this exchange respects the shuffle. `MixedTraceFubini` reassociates
relative bars inside a trace. Comparison with successive cyclic cuts remains open
(F l.427-438, 549-576).
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Strict.Trace

open DirectSum

variable {k : Type} [CommRing k]

/-- Exchange the two object/string labels, retaining both labels. -/
def swapLabels (I J : Type) : (Σ _ : I, J) ≃ (Σ _ : J, I) where
  toFun x := ⟨x.2, x.1⟩
  invFun x := ⟨x.2, x.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Fubini for the direct sums underlying two independent bar lengths or object indices.
This reindexes summands; it does not interchange their tensor factors. -/
def sumFubini {I J : Type} (M : I → J → ModuleCat k) :
    (⨁ i : I, ⨁ j : J, M i j) ≃ₗ[k] (⨁ j : J, ⨁ i : I, M i j) :=
  (DirectSum.sigmaLcurryEquiv k (δ := fun i j => M i j)).symm ≪≫ₗ
    DirectSum.lequivCongrLeft k (swapLabels I J) ≪≫ₗ
      DirectSum.sigmaLcurryEquiv k (δ := fun j i => M i j)

/-- The Fubini map has its specified effect on every component. -/
@[simp] theorem sumFubini_apply {I J : Type} (M : I → J → ModuleCat k)
    (x : ⨁ i : I, ⨁ j : J, M i j) (j : J) (i : I) :
    sumFubini M x j i = x i j := rfl

/-- Normalizing two families of degenerate slots in either order gives the same module.
The second submodule is its image in the first quotient, not the original submodule. -/
def normalizationOrder {V : Type} [AddCommGroup V] [Module k V]
    (S T : Submodule k V) :
    ((V ⧸ S) ⧸ T.map S.mkQ) ≃ₗ[k] ((V ⧸ T) ⧸ S.map T.mkQ) :=
  Submodule.quotientQuotientEquivQuotientSup S T ≪≫ₗ
    Submodule.quotEquivOfEq (S ⊔ T) (T ⊔ S) (sup_comm S T) ≪≫ₗ
      (Submodule.quotientQuotientEquivQuotientSup T S).symm

end ExoticS4.Strict.Trace
