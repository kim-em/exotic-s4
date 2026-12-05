/-
The quantum-graded rigidity lemma (node K.2q of `PLAN.md`; paper F, l.1336-1340: "All quantum
degrees are retained ... ordinary natural transformations of degree `(0,0)` on the generators,
including naturality for every quantum degree").
-/
module

public import ExoticS4.Lib.Strict.NatTrans

/-!
# Rigidity with the quantum grading

`rigidity_*` of `NatTrans.lean` take all quantum degrees together. Here the quantum grading is
kept, by the usual device: replace the source `C` by the category `C.grLin` of its objects with
formal quantum shifts,

* objects `(a, i)`, an object `a` of `C` and `i : ℤ`;
* arrows `(a, i) → (b, j)` the arrows `a → b` of bidegree `(0, j - i)`.

For dg functors `U V : C ⥤ C'` the bimodule is `B (a, i) (b, j) = C'(U a, V b)` graded by the
parts of bidegree `(t, j - i)`. A degree-zero cocycle of its tower is a derived natural
transformation `U → V` of bidegree `(0, 0)`: components `φ₀ (a, i) : U a → V a` of bidegree
`(0, 0)`, natural up to specified homotopy for homogeneous arrows of every quantum degree.

The hypothesis `NoNegHomQ` is the bigraded one, `H^{t,q} C'(U a, V b) = 0` for `t < 0`, and
projectivity is asked of each homogeneous part of the arrow modules of `C`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace Strict

open DGCat

variable {C C' : DGCat k}

/-- The linear category of objects of `C` with formal quantum shifts: arrows `(a, i) → (b, j)`
are the arrows `a → b` of bidegree `(0, j - i)`. -/
def _root_.ExoticS4.DGCat.grLin (C : DGCat k) : LinCat k where
  Obj := C.Obj × ℤ
  Hom x y := ↥((C.Hom x.1 y.1).deg 0 (y.2 - x.2))
  comp x y z := LinearMap.mk₂ k
    (fun g f => ⟨comp₂ C.toLin x.1 y.1 z.1 g.val f.val, by
      have := comp₂_mem_deg C g.property f.property
      rwa [zero_add, sub_add_sub_cancel] at this⟩)
    (fun g g' f => Subtype.ext (by simp))
    (fun c g f => Subtype.ext (by simp))
    (fun g f f' => Subtype.ext (by simp))
    (fun c g f => Subtype.ext (by simp))
  assoc f g h := Subtype.ext (C.assoc _ _ _ _ f.val g.val h.val)

/-- The input for the quantum-graded transformation complex of two dg functors. -/
def qData (hC : C.IsLinear) (U V : DGFunctor C C') : HomData C.grLin C' where
  u x := U.obj x.1
  v x := V.obj x.1
  U x y := (U.map x.1 y.1).f ∘ₗ Submodule.subtype _
  V x y := (V.map x.1 y.1).f ∘ₗ Submodule.subtype _
  U_comp f g := U.map_comp _ _ _ f.val g.val
  V_comp f g := V.map_comp _ _ _ f.val g.val
  U_closed f := map_closed hC U f.val
  V_closed f := map_closed hC V f.val
  V_sgn f := map_sgn hC V f.val
  deg x y t := (C'.Hom (U.obj x.1) (V.obj y.1)).deg t (y.2 - x.2)
  d_deg x y t z hz := (C'.Hom _ _).d_deg t _ z hz
  l_deg x y y' g t z hz := by
    have := comp₂_mem_deg C' ((V.map y.1 y'.1).deg_le 0 _ g.property) hz
    rwa [zero_add, sub_add_sub_cancel] at this
  r_deg {x x'} y f t z hz := by
    have := comp₂_mem_deg C' hz ((U.map x.1 x'.1).deg_le 0 _ f.property)
    rwa [add_zero, sub_add_sub_cancel] at this

/-- **The quantum-graded bimodule of two dg functors.** -/
def qCoeff (hC : C.IsLinear) (U V : DGFunctor C C') : Coeff C.grLin := (qData hC U V).coeff

variable (hC : C.IsLinear) (U V : DGFunctor C C')

/-- The bigraded hypothesis of the rigidity lemma: `H^{t,q} C'(U a, V b) = 0` for `t < 0`. -/
def NoNegHomQ : Prop :=
  ∀ (a b : C.Obj) (t q : ℤ), t < 0 → ∀ x ∈ (C'.Hom (U.obj a) (V.obj b)).deg t q,
    (C'.Hom (U.obj a) (V.obj b)).d x = 0 →
      ∃ y ∈ (C'.Hom (U.obj a) (V.obj b)).deg (t - 1) q, (C'.Hom (U.obj a) (V.obj b)).d y = x

variable {U V}

theorem qCoeff_negExact (h : NoNegHomQ U V) : (qCoeff hC U V).NegExact :=
  fun t ht a b x hx hd => h a.1 b.1 t _ ht x hx hd

variable [hP : ∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]

instance : ∀ a b : C.grLin.Obj, Module.Projective k (C.grLin.Hom a b) := fun a b => hP a.1 b.1 _

/-- **Quantum-graded rigidity, vanishing** (F l.1336-1340). -/
theorem qRigidity_neg (h : NoNegHomQ U V) {n : ℤ} (hn : n < 0) {φ : (qCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg n) (hD : (qCoeff hC U V).tower.D φ = 0) :
    ∃ ψ ∈ (qCoeff hC U V).tower.totDeg (n - 1), (qCoeff hC U V).tower.D ψ = φ :=
  (qCoeff hC U V).exists_primitive_of_neg (qCoeff_negExact hC h) hn hφ hD

/-- **Quantum-graded rigidity, uniqueness**: a derived natural transformation of bidegree
`(0, 0)` whose components are null-homotopic by homotopies of bidegree `(-1, 0)` is
null-homotopic. -/
theorem qRigidity_unique (h : NoNegHomQ U V) {φ : (qCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (qCoeff hC U V).tower.totDeg 0) (hD : (qCoeff hC U V).tower.D φ = 0)
    (h0 : ∀ a : C.Obj × ℤ, ∃ y ∈ (C'.Hom (U.obj a.1) (V.obj a.1)).deg (-1) 0,
      (C'.Hom (U.obj a.1) (V.obj a.1)).d y = φ 0 a) :
    ∃ ψ ∈ (qCoeff hC U V).tower.totDeg (-1), (qCoeff hC U V).tower.D ψ = φ :=
  (qCoeff hC U V).exists_primitive_of_zeroth (qCoeff_negExact hC h) hφ hD fun a => by
    obtain ⟨y, hy, e⟩ := h0 a
    exact ⟨y, by change y ∈ (C'.Hom _ _).deg (-1) (a.2 - a.2); rwa [sub_self], e⟩

/-- **Quantum-graded rigidity, existence**: a family of closed maps `x (a, i) : U a → V a` of
bidegree `(0, 0)` that is natural up to homotopy for every homogeneous arrow `f : a → a'` of
`C`, by a homotopy of the quantum degree of `f`, extends to a derived natural transformation of
bidegree `(0, 0)`. -/
theorem qRigidity_exists (h : NoNegHomQ U V)
    (x : ∀ a : C.Obj × ℤ, (C'.Hom (U.obj a.1) (V.obj a.1)).V)
    (hx : ∀ a, x a ∈ (C'.Hom (U.obj a.1) (V.obj a.1)).deg 0 0)
    (hdx : ∀ a, (C'.Hom (U.obj a.1) (V.obj a.1)).d (x a) = 0)
    (hnat : ∀ (a a' : C.Obj × ℤ) (f : (C.Hom a.1 a'.1).V),
      f ∈ (C.Hom a.1 a'.1).deg 0 (a'.2 - a.2) →
      ∃ y ∈ (C'.Hom (U.obj a.1) (V.obj a'.1)).deg (-1) (a'.2 - a.2),
        (C'.Hom (U.obj a.1) (V.obj a'.1)).d y =
          (C'.comp _ _ _).f (x a' ⊗ₜ (U.map a.1 a'.1).f f) -
            (C'.comp _ _ _).f ((V.map a.1 a'.1).f f ⊗ₜ x a)) :
    ∃ φ ∈ (qCoeff hC U V).tower.totDeg 0, (qCoeff hC U V).tower.D φ = 0 ∧ φ 0 = x :=
  (qCoeff hC U V).exists_cocycle_of_natural (qCoeff_negExact hC h) x
    (fun a => by change x a ∈ (C'.Hom _ _).deg 0 (a.2 - a.2); rw [sub_self]; exact hx a) hdx
    (fun a a' f => hnat a a' f.val f.property)

end Strict

end ExoticS4
