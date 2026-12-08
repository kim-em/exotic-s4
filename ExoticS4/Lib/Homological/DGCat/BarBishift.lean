/-
The two-sided bar construction of a bigraded shift (X l.211-217, 6968-6969).
-/
module

public import ExoticS4.Lib.Homological.DGCat.Bishift
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Homological.DGCat.ConeComposition
public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# The derived tensor product commutes with bigraded shifts

"A shift `⟨b⟩`, `b = (h, q)`, raises perverse degree by `δ(b) = h + q`" (X 6968), and
"The functor `D` takes exact triangles of links to exact triangles" (X 6874–6876). The functor
`D = N ⊗ᴸ -` also commutes with the bigraded shift of the left module.

* `GComplex.Hom.QuasiIso.Hdeg_eq_bot_iff`: a quasi-isomorphism preserves the bidegrees of
  nonzero cohomology.
* `DGCat.barTensorBishift`: the isomorphism `(M ⊗ᴸ L)⟨a, b⟩ → M ⊗ᴸ (L⟨a, b⟩)`. It is the
  identity on bar chains: the bar differential does not involve the parity of the last
  coefficient.
* `DGCat.barTensorBishiftH`: the induced isomorphism `H(M ⊗ᴸ L) → H(M ⊗ᴸ L⟨a, b⟩)` of
  bidegree `(a, b)`.
* `DGCat.barTensor_bishift_Hdeg_eq_bot_iff`:
  `H^{h,q}(M ⊗ᴸ L⟨a, b⟩) = 0` if and only if `H^{h-a,q-b}(M ⊗ᴸ L) = 0`.
* `Strict.Bimodule.tensorLeftBishift`: for a bimodule `P`, the isomorphism of left modules
  `(P ⊗ᴸ X)⟨a, b⟩ → P ⊗ᴸ (X⟨a, b⟩)`.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A quasi-isomorphism preserves the bidegrees in which cohomology vanishes. -/
theorem Hom.QuasiIso.Hdeg_eq_bot_iff {f : Hom A B} (hf : f.QuasiIso) (h q : ℤ) :
    A.Hdeg h q = ⊥ ↔ B.Hdeg h q = ⊥ := by
  constructor
  · intro hA
    rw [eq_bot_iff]
    intro ξ hξ
    obtain ⟨η, rfl⟩ := hf.2 ξ
    have hη : A.HProj (h, q) η = 0 := by
      have hm := A.HProj_mem (h, q) η
      rw [hA] at hm
      exact (Submodule.mem_bot k).1 hm
    have hfix : B.HProj (h, q) (f.mapH η) = f.mapH η := by
      obtain ⟨y, hy, hdeg, hcls⟩ := B.exists_cls_of_mem_Hdeg hξ
      rw [← hcls, HProj_cls]
      exact cls_congr _ _ _ (B.proj_of_mem (h, q) hdeg)
    rw [Submodule.mem_bot, ← hfix, ← f.mapH_HProj, hη, map_zero]
  · intro hB
    rw [eq_bot_iff]
    intro ξ hξ
    have hz := f.mapH_mem_Hdeg hξ
    rw [hB, Submodule.mem_bot] at hz
    exact (Submodule.mem_bot k).2 (hf.1 (hz.trans (map_zero f.mapH).symm))

/-- For a quasi-isomorphism `A⟨a, b⟩ → B`: `H^{h,q}(B)` vanishes if and only if
`H^{h-a,q-b}(A)` does. Stated for an arbitrary complex `A`, so that the comparison of
`A⟨a, b⟩` with `A` is not unfolded. -/
theorem Hom.QuasiIso.bishift_Hdeg_eq_bot_iff {a b : ℤ} {f : Hom (A.bishift a b) B}
    (hf : f.QuasiIso) (h q : ℤ) : B.Hdeg h q = ⊥ ↔ A.Hdeg (h - a) (q - b) = ⊥ :=
  (hf.Hdeg_eq_bot_iff h q).symm

/-- The identity `H(A) → H(A⟨a, b⟩)`. -/
def bishiftH (A : GComplex k) (a b : ℤ) : A.H →ₗ[k] (A.bishift a b).H := LinearMap.id

theorem bishiftH_injective (A : GComplex k) (a b : ℤ) : Function.Injective (A.bishiftH a b) :=
  fun _ _ h => h

theorem bishiftH_mem (A : GComplex k) (a b : ℤ) {h q : ℤ} {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) :
    A.bishiftH a b ξ ∈ (A.bishift a b).Hdeg (h + a) (q + b) := by
  change ξ ∈ A.Hdeg (h + a - a) (q + b - b)
  rwa [add_sub_cancel_right, add_sub_cancel_right]

/-- The map `H(A) → H(B)` of bidegree `(a, b)` induced by a chain map `A⟨a, b⟩ → B`. -/
def Hom.bishiftMapH {a b : ℤ} (f : Hom (A.bishift a b) B) : A.H →ₗ[k] B.H :=
  f.mapH ∘ₗ A.bishiftH a b

theorem Hom.bishiftMapH_injective {a b : ℤ} (f : Hom (A.bishift a b) B)
    (hf : Function.Injective f.mapH) : Function.Injective f.bishiftMapH :=
  hf.comp (A.bishiftH_injective a b)

theorem Hom.bishiftMapH_mem {a b : ℤ} (f : Hom (A.bishift a b) B) {h q : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg h q) : f.bishiftMapH ξ ∈ B.Hdeg (h + a) (q + b) :=
  f.mapH_mem_Hdeg (A.bishiftH_mem a b hξ)

end GComplex

namespace DGCat

open BarEndpoint

variable {k : Type} [CommRing k] {C : DGCat k}

/-- **The derived tensor product commutes with the bigraded shift of the left module**: the
identity on bar chains is a chain map `(M ⊗ᴸ L)⟨a, b⟩ → M ⊗ᴸ (L⟨a, b⟩)`. -/
noncomputable def barTensorBishift (M : C.RightModule) (L : C.LeftModule) (a b : ℤ) :
    GComplex.Hom ((barTensor M L).bishift a b) (barTensor M (L.bishift a b)) where
  f := barMapV false M (L := L) (L' := L.bishift a b) (fun _ => LinearMap.id)
  comm := by
    refine LinearMap.ext fun x => ?_
    have h := barMapV_d false M (L := L) (L' := L.bishift a b) (fun _ => LinearMap.id)
      (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun c z => by
        change (L.obj c).d z - sg false • (L.obj c).d z = 0
        rw [sg_false, one_smul, sub_self]) x
    rw [sg_false, one_smul, barMapV_zero, sub_eq_zero] at h
    exact h.symm
  deg_le h q x hx := by
    have hy := barMapV_bideg false a b M (L := L) (L' := L.bishift a b)
      (fun _ => LinearMap.id) (fun c h' q' z hz => (L.obj c).mem_bishift_deg hz)
      (h - a) (q - b) x hx
    rwa [sub_add_cancel, sub_add_cancel] at hy

theorem barTensorBishift_bijective (M : C.RightModule) (L : C.LeftModule) (a b : ℤ) :
    Function.Bijective (barTensorBishift M L a b).f := by
  let g := barMapV false M (L := L.bishift a b) (L' := L) (fun _ => LinearMap.id)
  have h : Function.LeftInverse g (barTensorBishift M L a b).f := fun x => by
    change barMapV false M (L := L.bishift a b) (L' := L) (fun _ => LinearMap.id)
      (barMapV false M (L := L) (L' := L.bishift a b) (fun _ => LinearMap.id) x) = x
    rw [barMapV_comp false false M]
    exact barMapV_id M (L := L) x
  have h' : Function.RightInverse g (barTensorBishift M L a b).f := fun x => by
    change barMapV false M (L := L) (L' := L.bishift a b) (fun _ => LinearMap.id)
      (barMapV false M (L := L.bishift a b) (L' := L) (fun _ => LinearMap.id) x) = x
    rw [barMapV_comp false false M]
    exact barMapV_id M (L := L.bishift a b) x
  exact ⟨h.injective, h'.surjective⟩

/-- `H^{h,q}(M ⊗ᴸ L⟨a, b⟩)` vanishes if and only if `H^{h-a,q-b}(M ⊗ᴸ L)` does. -/
theorem barTensor_bishift_Hdeg_eq_bot_iff (M : C.RightModule) (L : C.LeftModule)
    (a b h q : ℤ) :
    (barTensor M (L.bishift a b)).Hdeg h q = ⊥ ↔ (barTensor M L).Hdeg (h - a) (q - b) = ⊥ :=
  ((barTensorBishift M L a b).quasiIso_of_bijective
    (barTensorBishift_bijective M L a b)).bishift_Hdeg_eq_bot_iff h q

/-- The isomorphism `H(M ⊗ᴸ L) → H(M ⊗ᴸ L⟨a, b⟩)`, of bidegree `(a, b)`. -/
noncomputable def barTensorBishiftH (M : C.RightModule) (L : C.LeftModule) (a b : ℤ) :
    (barTensor M L).H →ₗ[k] (barTensor M (L.bishift a b)).H :=
  (barTensorBishift M L a b).bishiftMapH

theorem barTensorBishiftH_injective (M : C.RightModule) (L : C.LeftModule) (a b : ℤ) :
    Function.Injective (barTensorBishiftH M L a b) :=
  (barTensorBishift M L a b).bishiftMapH_injective
    ((barTensorBishift M L a b).quasiIso_of_bijective (barTensorBishift_bijective M L a b)).1

theorem barTensorBishiftH_mem (M : C.RightModule) (L : C.LeftModule) (a b : ℤ) {h q : ℤ}
    {ξ : (barTensor M L).H} (hξ : ξ ∈ (barTensor M L).Hdeg h q) :
    barTensorBishiftH M L a b ξ ∈ (barTensor M (L.bishift a b)).Hdeg (h + a) (q + b) :=
  (barTensorBishift M L a b).bishiftMapH_mem hξ

end DGCat

namespace Strict.Bimodule

open DGCat TensorProduct

variable {k : Type} [CommRing k] {C D : DGCat k} (P : Bimodule C D)

/-- **Derived induction commutes with the bigraded shift**: the isomorphism of left modules
`(P ⊗ᴸ X)⟨a, b⟩ → P ⊗ᴸ (X⟨a, b⟩)`, the identity on bar chains. -/
noncomputable def tensorLeftBishift (X : C.LeftModule) (a b : ℤ) :
    ((P.tensorLeft X).bishift a b).Hom (P.tensorLeft (X.bishift a b)) where
  app d := barTensorBishift (P.right d) X a b
  natural d e g x := by
    change (barTensorBishift (P.right e) X a b).f ((P.tensorLeft X).actL d e g x) =
      (P.tensorLeft (X.bishift a b)).actL d e g ((barTensorBishift (P.right d) X a b).f x)
    exact (congrArg (barTensorBishift (P.right e) X a b).f (P.tensorLeft_actL X d e g x)).trans
      ((LinearMap.congr_fun (barMapFirst_barMapV (M := P.right d) (M' := P.right e)
        (fun c => (P.left c).actL d e g) (L := X) (L' := X.bishift a b)
        (fun _ => LinearMap.id)) x).symm.trans
        (P.tensorLeft_actL (X.bishift a b) d e g
          ((barTensorBishift (P.right d) X a b).f x)).symm)

theorem tensorLeftBishift_quasiIso (X : C.LeftModule) (a b : ℤ) (d : D.Obj) :
    ((P.tensorLeftBishift X a b).app d).QuasiIso :=
  (barTensorBishift (P.right d) X a b).quasiIso_of_bijective
    (barTensorBishift_bijective (P.right d) X a b)

end Strict.Bimodule

end ExoticS4
