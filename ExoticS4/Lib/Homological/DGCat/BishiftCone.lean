/-
Bigraded shifts of maps, cones and suspensions of left dg modules (X l.6966-6968).
-/
module

public import ExoticS4.Lib.Homological.DGCat.Bishift
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension

/-!
# The bigraded shift is exact

"A shift `⟨b⟩`, `b = (h, q)`, raises perverse degree by `δ(b) = h + q`. The suspension `[1]`
lowers it by one." (X 6966–6968.) The shift `L ↦ L⟨a, b⟩` of left modules is a functor that
commutes with cones and suspensions and preserves objectwise quasi-isomorphisms. In the model
of `LeftModule.bishift` (same differential, same action) all the comparison maps are the
identity on the underlying modules.

* `LeftModule.Hom.bishift`: the shift `φ⟨a, b⟩ : L⟨a, b⟩ → L'⟨a, b⟩` of a map.
* `LeftModule.coneBishift`, `LeftModule.coneBishiftInv`: `cone(φ⟨a, b⟩) = cone(φ)⟨a, b⟩`.
* `LeftModule.suspendBishift`: `(M[1])⟨a, b⟩ = (M⟨a, b⟩)[1]`.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The shift `φ⟨a, b⟩ : L⟨a, b⟩ → L'⟨a, b⟩` of a map of left modules. -/
def LeftModule.Hom.bishift {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ) :
    (L.bishift a b).Hom (L'.bishift a b) where
  app c :=
    { f := (φ.app c).f
      comm := (φ.app c).comm
      deg_le := fun h q => (φ.app c).deg_le (h - a) (q - b) }
  natural := φ.natural

theorem LeftModule.Hom.bishift_quasiIso {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ)
    {c : C.Obj} (hφ : (φ.app c).QuasiIso) : ((φ.bishift a b).app c).QuasiIso := hφ

/-- **The shift commutes with cones**: the identity is a map of left modules
`cone(φ⟨a, b⟩) → cone(φ)⟨a, b⟩`. -/
def LeftModule.coneBishift {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ) :
    (LeftModule.cone (φ.bishift a b)).Hom ((LeftModule.cone φ).bishift a b) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        obtain ⟨h1, h2⟩ := hx
        refine ⟨?_, h2⟩
        have h1' : x.1 ∈ (L.obj c).deg (h + 1 - a) (q - b) := h1
        rwa [show h + 1 - a = h - a + 1 by ring] at h1' }
  natural _ _ _ _ := rfl

/-- The inverse of `LeftModule.coneBishift`. -/
def LeftModule.coneBishiftInv {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ) :
    ((LeftModule.cone φ).bishift a b).Hom (LeftModule.cone (φ.bishift a b)) where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        obtain ⟨h1, h2⟩ := hx
        refine ⟨?_, h2⟩
        change x.1 ∈ (L.obj c).deg (h + 1 - a) (q - b)
        rwa [show h + 1 - a = h - a + 1 by ring] }
  natural _ _ _ _ := rfl

theorem LeftModule.coneBishift_quasiIso {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ)
    (c : C.Obj) : ((LeftModule.coneBishift φ a b).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

theorem LeftModule.coneBishiftInv_quasiIso {L L' : C.LeftModule} (φ : L.Hom L') (a b : ℤ)
    (c : C.Obj) : ((LeftModule.coneBishiftInv φ a b).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

/-- **The shift commutes with the suspension**: the identity is a map of left modules
`(M[1])⟨a, b⟩ → (M⟨a, b⟩)[1]`. -/
def LeftModule.suspendBishift (M : C.LeftModule) (a b : ℤ) :
    (M.suspend.bishift a b).Hom (M.bishift a b).suspend where
  app c :=
    { f := LinearMap.id
      comm := rfl
      deg_le := fun h q x hx => by
        have hx' : x ∈ (M.obj c).deg (h - a + 1) (q - b) := hx
        change x ∈ (M.obj c).deg (h + 1 - a) (q - b)
        rwa [show h + 1 - a = h - a + 1 by ring] }
  natural _ _ _ _ := rfl

theorem LeftModule.suspendBishift_quasiIso (M : C.LeftModule) (a b : ℤ) (c : C.Obj) :
    ((M.suspendBishift a b).app c).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id

end ExoticS4.DGCat
