import ExoticS4.Paper.PlanarHom.AnnularBound
import ExoticS4.Spikes.AnnularSaddles

/-!
# Maximal-length injectivity at four feet

The ordered matching basis at four feet has two possible starting identities. The
maximal-length cycles vanish on the positive presentation, and the relative normalization
comparison transfers this to the actual normalized matching complex (X 3982–4007).
-/


namespace ExoticS4.Spikes.AnnularSaddles

open Gl2

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- The Brundan–Stroppel bound at the four-foot cut in the actual relative normalized matching
complex (X 3982–4007). -/
theorem fourFoot_brundanStroppelBound :
    (Annular.normalizedComplex hT adjacent).BrundanStroppelBound := by
  let proj := Annular.normalizedProject hT adjacent
  let ins := Annular.normalizedInsert hT adjacent
  have leftInv : Function.LeftInverse ins.f proj.f := fun z =>
    LinearMap.congr_fun
      (Hochschild.Unreduced.relativeInsert_project (Annular.matchingDisk hT adjacent)) z
  refine GComplex.BrundanStroppelBound.of_injective (f := proj) leftInv.injective ?_
  exact fun _ _ hδ hi x hx hd => maximal_boundary_injective P hT hδ hi x hx hd

end ExoticS4.Spikes.AnnularSaddles
