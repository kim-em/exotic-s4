module

public import ExoticS4.Lib.Strict.BarComposeMap
public import ExoticS4.Lib.Homological.DGCat.RightBarCone

/-!
# Compression across a transverse band

This is the bar step of X l.3227–3242 and 3396–3403. Once the entire empty-ended
arc band is identified, the two Hom calculations have the same middle category.
Their comparison comes from the maps on the two coefficients, including their
actions at the outside boundaries.
-/

@[expose] public section

namespace ExoticS4.Strict.Bimodule

open DGCat

variable {k : Type} [Field k] {C B D : DGCat k}
  {P P' : Bimodule C B} {Q Q' : Bimodule B D}

/-- Putting the same full disk band between the two coefficient comparisons gives a
quasi-isomorphism on the attached cap. The comparison is the bimodule map
`Hom.tensor`, so it respects both outer actions (X l.3396–3403). -/
theorem Hom.tensor_quasiIso (φ : Hom P P') (ψ : Hom Q Q')
    (hφ : ∀ c b, (φ.app c b).QuasiIso) (hψ : ∀ b d, (ψ.app b d).QuasiIso)
    (c : C.Obj) (d : D.Obj) : ((φ.tensor ψ).app c d).QuasiIso := by
  rw [GComplex.Hom.QuasiIso, show ((φ.tensor ψ).app c d).mapH =
    (barMapRight (ψ.right d) (P'.left c)).mapH.comp (barMap (Q.right d) (φ.left c)).mapH
    from LinearMap.ext fun x => GComplex.Hom.mapH_comp _ _ x]
  exact (barMapRight_quasiIso (ψ.right d) (P'.left c) (fun b => hψ b d)).comp
    (barMap_quasiIso (Q.right d) (φ.left c) (hφ c))

end ExoticS4.Strict.Bimodule
