/-
Maps out of the cone of a map from a shifted representable, and the projection of a cone to
the suspension of the source.
-/
module

public import ExoticS4.Lib.Homological.DGCat.Bishift
public import ExoticS4.Lib.Homological.DGCat.LeftModuleSuspension

/-!
# Extending a map over a cone

Let `ψ : Hom(X, -)⟨a, b⟩ → N` and `φ : N → M` be maps of left dg modules. By the Yoneda lemma
`φ ∘ ψ` is `f ↦ f • u` for a closed element `u` of `M X` of bidegree `(a, b)`. If `u = d w`,
then `φ ∘ ψ` is null-homotopic and `φ` extends over the cone of `ψ`.

* `LeftModule.coneExtend`: the extension `cone ψ → M`, `(y, z) ↦ sgn(y) • w + φ z`.
* `LeftModule.coneExtend_coneIncl`: it restricts to `φ` on `N`.
* `LeftModule.coneProj`: the projection `cone φ → L[1]` of the cone of `φ : L → L'`, the third
  map of the triangle `L → L' → cone φ → L[1]`.
* `GComplex.Hom.exists_cone_of_mapH_eq_zero`: exactness of `H(cone f)[-1] → H(A) → H(B)` at
  `H(A)` in one bidegree, with the cocycle of the cone.
-/

@[expose] public section

namespace ExoticS4

namespace GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- Exactness of `H(cone f)[-1] → H(A) → H(B)` at `H(A)`, in one bidegree: a class of
bidegree `(h, q)` that dies in `B` is the class of the first component of a cocycle of the
cone of bidegree `(h - 1, q)`. -/
theorem Hom.exists_cone_of_mapH_eq_zero (f : Hom A B) {h q : ℤ} {ξ : A.H}
    (hξ : ξ ∈ A.Hdeg h q) (h0 : f.mapH ξ = 0) :
    ∃ (a : A.V) (b : B.V) (ha : A.d a = 0), (cone f).d ((a, b) : A.V × B.V) = 0 ∧
      ((a, b) : A.V × B.V) ∈ (cone f).deg (h - 1) q ∧ A.cls a ha = ξ := by
  obtain ⟨a, ha, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at h0
  obtain ⟨b, hb⟩ := h0
  obtain ⟨b', hb'deg, hb'⟩ := B.exists_primitive_of_mem_deg (f.deg_le h q hdeg) b hb
  refine ⟨a, -b', ha, ?_, (mem_cone_deg f).2 ⟨by rwa [sub_add_cancel], neg_mem hb'deg⟩, rfl⟩
  rw [cone_d_apply, ha, map_neg, hb', neg_zero, add_neg_cancel]
  rfl

end GComplex

namespace DGCat

open TensorProduct

variable {k : Type} [CommRing k] {C : DGCat k}

/-- **Extension over a cone.** If `φ ∘ ψ : Hom(X, -)⟨a, b⟩ → M` sends the identity to `d w`,
then `(y, z) ↦ sgn(y) • w + φ z` is a map of left modules `cone ψ → M`. -/
def LeftModule.coneExtend {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) (w : (M.obj X).V)
    (hw : (M.obj X).d w = (φ.comp ψ).unitImage) (hdeg : w ∈ (M.obj X).deg (a - 1) b) :
    (LeftModule.cone ψ).Hom M where
  app c :=
    { f := LinearMap.coprod ((M.actL X c).flip w ∘ₗ (C.Hom X c).sgn) (φ.app c).f
      comm := by
        refine LinearMap.ext fun (x : (C.Hom X c).V × (N.obj c).V) => ?_
        obtain ⟨y, z⟩ := x
        have e1 := GComplex.cone_d_apply (ψ.app c) y z
        have e3 := M.d_actL X c ((C.Hom X c).sgn y) w
        rw [GComplex.sgn_sgn, GComplex.d_sgn, hw, map_neg, LinearMap.neg_apply,
          ← (φ.comp ψ).app_shiftedYoneda, LeftModule.Hom.comp_app] at e3
        refine (congrArg (LinearMap.coprod ((M.actL X c).flip w ∘ₗ (C.Hom X c).sgn)
          (φ.app c).f) e1).trans ?_
        change M.actL X c ((C.Hom X c).sgn (-(C.Hom X c).d y)) w +
            (φ.app c).f ((ψ.app c).f y + (N.obj c).d z) =
          (M.obj c).d (M.actL X c ((C.Hom X c).sgn y) w + (φ.app c).f z)
        rw [map_add (φ.app c).f, map_add (M.obj c).d, e3, map_neg, map_neg, LinearMap.neg_apply,
          (φ.app c).comm_apply]
        abel
      deg_le := fun h q (x : (C.Hom X c).V × (N.obj c).V) hx => by
        obtain ⟨y, z⟩ := x
        obtain ⟨hy, hz⟩ := hx
        have hy' : y ∈ (C.Hom X c).deg (h + 1 - a) (q - b) := hy
        exact add_mem (M.actL_mem X c ((C.Hom X c).sgn_mem hy') hdeg (by ring) (by ring))
          ((φ.app c).deg_le h q hz) }
  natural c e r (x : (C.Hom X c).V × (N.obj c).V) := by
    obtain ⟨y, z⟩ := x
    change M.actL X e ((C.Hom X e).sgn (C.compL X c e ((C.Hom c e).sgn r) y)) w +
        (φ.app e).f (N.actL c e r z) =
      M.actL c e r (M.actL X c ((C.Hom X c).sgn y) w + (φ.app c).f z)
    rw [C.sgn_compL, GComplex.sgn_sgn, map_add, M.actL_actL, φ.app_actL]

/-- The extension restricts to `φ` on `N`. -/
theorem LeftModule.coneExtend_coneIncl {N M : C.LeftModule} {X : C.Obj} {a b : ℤ}
    (ψ : ((C.yoneda X).bishift a b).Hom N) (φ : N.Hom M) (w : (M.obj X).V)
    (hw : (M.obj X).d w = (φ.comp ψ).unitImage) (hdeg : w ∈ (M.obj X).deg (a - 1) b)
    (c : C.Obj) (z : (N.obj c).V) :
    ((LeftModule.coneExtend ψ φ w hw hdeg).app c).f (((LeftModule.coneIncl ψ).app c).f z) =
      (φ.app c).f z := by
  change M.actL X c ((C.Hom X c).sgn 0) w + (φ.app c).f z = (φ.app c).f z
  rw [map_zero, map_zero, LinearMap.zero_apply, zero_add]

/-- **The projection of a cone to the suspension of the source**: the third map
`cone φ → L[1]` of the triangle of `φ : L → L'`. -/
def LeftModule.coneProj {L L' : C.LeftModule} (φ : L.Hom L') :
    (LeftModule.cone φ).Hom L.suspend where
  app c :=
    { f := LinearMap.fst k (L.obj c).V (L'.obj c).V
      comm := by
        refine LinearMap.ext fun (x : (L.obj c).V × (L'.obj c).V) => ?_
        obtain ⟨y, z⟩ := x
        exact congrArg Prod.fst (GComplex.cone_d_apply (φ.app c) y z)
      deg_le := fun h q x hx => hx.1 }
  natural c e r (x : (L.obj c).V × (L'.obj c).V) := by
    obtain ⟨y, z⟩ := x
    change L.actL c e ((C.Hom c e).sgn r) y = L.suspend.actL c e r y
    rw [L.suspend_actL]

theorem LeftModule.coneProj_app {L L' : C.LeftModule} (φ : L.Hom L') (c : C.Obj)
    (y : (L.obj c).V) (z : (L'.obj c).V) :
    ((LeftModule.coneProj φ).app c).f ((y, z) : (L.obj c).V × (L'.obj c).V) = y := rfl

end DGCat

end ExoticS4
