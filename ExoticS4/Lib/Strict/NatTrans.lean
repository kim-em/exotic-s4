/-
The transformation complex of two dg functors out of a linear category, as a Hochschild tower,
and the rigidity lemma for it (node K.2 of `blueprint/blueprint-F.md`; paper F, l.1330-1340).
-/
module

public import ExoticS4.Lib.Strict.Hochschild
public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Derived natural transformations between dg functors

For dg functors `U V : C ⥤ C'`, where the arrows of `C` are closed of homological degree zero
(`DGCat.IsLinear`), `natCoeff U V` is the bimodule `B a b = C'(U a, V b)` over `C`, and
`(natCoeff U V).tower` is the tower whose product totalization is the complex of derived
(A-infinity) natural transformations `U → V`: a degree-zero cocycle is a family
`φ₀ a : U a → V a` of closed maps, homotopies `φ₁ f` between `V f ∘ φ₀ a` and `φ₀ a' ∘ U f`,
and higher homotopies.

`rigidity_*` below are the three parts of the rigidity lemma of `blueprint-F.md`, Section 3.2:
if `H^t C'(U a, V b) = 0` for all `t < 0` and all `a, b`, then the transformation complex has
no cohomology in negative degrees, and its `H^0` is the group of families of classes in
`H^0 C'(U a, V a)` that are natural on cohomology.

Hypotheses are on the given pair of functors and the given objects of `C`, as the blueprint
requires: "Any formalization must keep the generator hypotheses explicit in every use of K.2".

The totalization is not packaged as an `ExoticS4.GComplex`: that structure asks for the total
module to be the direct sum of its bigraded parts, which fails for a product over infinitely
many strings.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace GComplex

/-- The part of homological degree `t`, all quantum degrees together. -/
def hPart (A : GComplex k) (t : ℤ) : Submodule k A.V := ⨆ q : ℤ, A.deg t q

theorem d_mem_hPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : x ∈ A.hPart t) :
    A.d x ∈ A.hPart (t + 1) := by
  refine Submodule.iSup_induction _ (motive := fun x => A.d x ∈ A.hPart (t + 1)) hx
    (fun q x hx => Submodule.mem_iSup_of_mem q (A.d_deg t q x hx)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem Hom.map_mem_hPart {A B : GComplex k} (φ : Hom A B) {t : ℤ} {x : A.V}
    (hx : x ∈ A.hPart t) : φ.f x ∈ B.hPart t := by
  refine Submodule.iSup_induction _ (motive := fun x => φ.f x ∈ B.hPart t) hx
    (fun q x hx => Submodule.mem_iSup_of_mem q (φ.deg_le t q hx)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem sgn_of_mem_hPart_zero (A : GComplex k) {x : A.V} (hx : x ∈ A.hPart 0) : A.sgn x = x := by
  refine Submodule.iSup_induction _ (motive := fun x => A.sgn x = x) hx
    (fun q x hx => by rw [A.sgn_deg 0 q x hx]; simp) ?_ ?_
  · rw [map_zero]
  · intro x y hx hy; rw [map_add, hx, hy]

theorem tmul_mem_deg {A B : GComplex k} {s t q q' : ℤ} {x : A.V} {y : B.V}
    (hx : x ∈ A.deg s q) (hy : y ∈ B.deg t q') :
    (x ⊗ₜ[k] y : A.V ⊗[k] B.V) ∈ (A.tensor B).deg (s + t) (q + q') := by
  change (x ⊗ₜ[k] y : A.V ⊗[k] B.V) ∈ ⨆ (a : ℤ) (b : ℤ),
    Submodule.map₂ (TensorProduct.mk k A.V B.V) (A.deg a b) (B.deg (s + t - a) (q + q' - b))
  refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem q ?_)
  refine Submodule.apply_mem_map₂ _ hx ?_
  rwa [add_sub_cancel_left, add_sub_cancel_left]

/-- A chain map out of a tensor product adds homological degrees. -/
theorem Hom.tmul_mem_hPart {A B E : GComplex k} (φ : Hom (A.tensor B) E) {s t : ℤ} {x : A.V}
    {y : B.V} (hx : x ∈ A.hPart s) (hy : y ∈ B.hPart t) :
    φ.f (x ⊗ₜ[k] y : A.V ⊗[k] B.V) ∈ E.hPart (s + t) := by
  let g : A.V ⊗[k] B.V →ₗ[k] E.V := φ.f
  change g (x ⊗ₜ y) ∈ E.hPart (s + t)
  refine Submodule.iSup_induction _ (motive := fun x => g (x ⊗ₜ y) ∈ E.hPart (s + t)) hx
    (fun q x hx => ?_) ?_ ?_
  · refine Submodule.iSup_induction _ (motive := fun y => g (x ⊗ₜ y) ∈ E.hPart (s + t)) hy
      (fun q' y hy => ?_) ?_ ?_
    · exact Submodule.mem_iSup_of_mem (q + q') (φ.deg_le (s + t) (q + q') (tmul_mem_deg hx hy))
    · rw [tmul_zero, map_zero]; exact zero_mem _
    · intro y y' hy hy'; rw [tmul_add, map_add]; exact add_mem hy hy'
  · rw [zero_tmul, map_zero]; exact zero_mem _
  · intro x x' hx hx'; rw [add_tmul, map_add]; exact add_mem hx hx'

/-- The Leibniz rule for a chain map out of a tensor product. -/
theorem Hom.d_tmul {A B E : GComplex k} (φ : Hom (A.tensor B) E) (x : A.V) (y : B.V) :
    E.d (φ.f (x ⊗ₜ[k] y : A.V ⊗[k] B.V)) =
      φ.f (A.d x ⊗ₜ[k] y : A.V ⊗[k] B.V) + φ.f (A.sgn x ⊗ₜ[k] B.d y : A.V ⊗[k] B.V) :=
  (LinearMap.congr_fun φ.comm (x ⊗ₜ[k] y : A.V ⊗[k] B.V)).symm.trans
    (map_add φ.f (A.d x ⊗ₜ[k] y : A.V ⊗[k] B.V) (A.sgn x ⊗ₜ[k] B.d y : A.V ⊗[k] B.V))

end GComplex

/-- The arrows of `C` are closed and of homological degree zero: `C` is a (quantum graded)
`k`-linear category regarded as a dg category. -/
structure DGCat.IsLinear (C : DGCat k) : Prop where
  d_eq_zero : ∀ a b (f : (C.Hom a b).V), (C.Hom a b).d f = 0
  mem_hPart : ∀ a b (f : (C.Hom a b).V), f ∈ (C.Hom a b).hPart 0

namespace Strict

open DGCat

variable {C C' : DGCat k}

/-- The underlying linear category of a dg category. -/
@[reducible] def _root_.ExoticS4.DGCat.toLin (C : DGCat k) : LinCat k where
  Obj := C.Obj
  Hom a b := (C.Hom a b).V
  comp a b c := TensorProduct.curry (C.comp a b c).f
  assoc f g h := C.assoc _ _ _ _ f g h

theorem comp₂_apply (C : DGCat k) (a b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    comp₂ C.toLin a b c g f = (C.comp a b c).f (g ⊗ₜ[k] f : (C.Hom b c).V ⊗[k] (C.Hom a b).V) :=
  rfl

/-- The Leibniz rule for composition. -/
theorem d_comp₂ (C : DGCat k) {a b c : C.Obj} (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.Hom a c).d (comp₂ C.toLin a b c g f) =
      comp₂ C.toLin a b c ((C.Hom b c).d g) f +
        comp₂ C.toLin a b c ((C.Hom b c).sgn g) ((C.Hom a b).d f) :=
  (C.comp a b c).d_tmul g f

/-- Composition adds bidegrees. -/
theorem comp₂_mem_deg (C : DGCat k) {a b c : C.Obj} {s t q q' : ℤ} {g : (C.Hom b c).V}
    {f : (C.Hom a b).V} (hg : g ∈ (C.Hom b c).deg s q) (hf : f ∈ (C.Hom a b).deg t q') :
    comp₂ C.toLin a b c g f ∈ (C.Hom a c).deg (s + t) (q + q') :=
  (C.comp a b c).deg_le (s + t) (q + q') (GComplex.tmul_mem_deg hg hf)

/-- Composition adds homological degrees. -/
theorem comp₂_mem_hPart (C : DGCat k) {a b c : C.Obj} {s t : ℤ} {g : (C.Hom b c).V}
    {f : (C.Hom a b).V} (hg : g ∈ (C.Hom b c).hPart s) (hf : f ∈ (C.Hom a b).hPart t) :
    comp₂ C.toLin a b c g f ∈ (C.Hom a c).hPart (s + t) :=
  (C.comp a b c).tmul_mem_hPart hg hf

/-- Two linear functors from a linear category `L` to a dg category `C'` whose values on arrows
are closed (and, for the second, fixed by the parity operator), with a grading of the complexes
`C'(u a, v b)` that the differential and the two actions respect. This is the common input of
the ungraded and the quantum-graded transformation complexes. -/
structure HomData (L : LinCat k) (C' : DGCat k) where
  /-- The first functor on objects. -/
  u : L.Obj → C'.Obj
  /-- The second functor on objects. -/
  v : L.Obj → C'.Obj
  /-- The first functor on arrows. -/
  U : ∀ a b, L.Hom a b →ₗ[k] (C'.Hom (u a) (u b)).V
  /-- The second functor on arrows. -/
  V : ∀ a b, L.Hom a b →ₗ[k] (C'.Hom (v a) (v b)).V
  U_comp : ∀ {a b c} (f : L.Hom a b) (g : L.Hom b c),
    U a c (L.comp a b c g f) = comp₂ C'.toLin _ _ _ (U b c g) (U a b f)
  V_comp : ∀ {a b c} (f : L.Hom a b) (g : L.Hom b c),
    V a c (L.comp a b c g f) = comp₂ C'.toLin _ _ _ (V b c g) (V a b f)
  U_closed : ∀ {a b} (f : L.Hom a b), (C'.Hom _ _).d (U a b f) = 0
  V_closed : ∀ {a b} (f : L.Hom a b), (C'.Hom _ _).d (V a b f) = 0
  V_sgn : ∀ {a b} (f : L.Hom a b), (C'.Hom _ _).sgn (V a b f) = V a b f
  /-- The grading of `C'(u a, v b)`. -/
  deg : ∀ a b, ℤ → Submodule k (C'.Hom (u a) (v b)).V
  d_deg : ∀ a b t, ∀ x ∈ deg a b t, (C'.Hom _ _).d x ∈ deg a b (t + 1)
  l_deg : ∀ a {b b'} (g : L.Hom b b') t, ∀ x ∈ deg a b t,
    comp₂ C'.toLin _ _ _ (V b b' g) x ∈ deg a b' t
  r_deg : ∀ {a a'} b (f : L.Hom a a') t, ∀ x ∈ deg a' b t,
    comp₂ C'.toLin _ _ _ x (U a a' f) ∈ deg a b t

/-- The bimodule `B a b = C'(u a, v b)` of a pair of linear functors, with `g · x = V g ∘ x`
and `x · f = x ∘ U f`. -/
def HomData.coeff {L : LinCat k} (H : HomData L C') : Coeff L where
  B a := { X := fun b => (C'.Hom (H.u a) (H.v b)).V }
  l a b b' := (comp₂ C'.toLin (H.u a) (H.v b) (H.v b')).comp (H.V b b')
  r {a a'} b := (comp₂ C'.toLin (H.u a) (H.u a') (H.v b)).flip.comp (H.U a a')
  d a b := (C'.Hom (H.u a) (H.v b)).d
  deg := H.deg
  l_l a b b' b'' g g' x := by
    change comp₂ C'.toLin _ _ _ (H.V b' b'' g') (comp₂ C'.toLin _ _ _ (H.V b b' g) x) =
      comp₂ C'.toLin _ _ _ (H.V b b'' (L.comp b b' b'' g' g)) x
    rw [H.V_comp, comp₂_assoc]
  r_r {a a' a''} b f f' x := by
    change comp₂ C'.toLin _ _ _ (comp₂ C'.toLin _ _ _ x (H.U a' a'' f')) (H.U a a' f) =
      comp₂ C'.toLin _ _ _ x (H.U a a'' (L.comp a a' a'' f' f))
    rw [H.U_comp, comp₂_assoc]
  l_r {a a' b b'} f g x := by
    change comp₂ C'.toLin _ _ _ (H.V b b' g) (comp₂ C'.toLin _ _ _ x (H.U a a' f)) =
      comp₂ C'.toLin _ _ _ (comp₂ C'.toLin _ _ _ (H.V b b' g) x) (H.U a a' f)
    rw [comp₂_assoc]
  d_d a b x := LinearMap.congr_fun (C'.Hom (H.u a) (H.v b)).d_sq x
  d_l a b b' g x := by
    change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ (H.V b b' g) x) =
      comp₂ C'.toLin _ _ _ (H.V b b' g) ((C'.Hom _ _).d x)
    rw [d_comp₂, H.V_closed, map_zero, LinearMap.zero_apply, zero_add, H.V_sgn]
  d_r {a a'} b f x := by
    change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ x (H.U a a' f)) =
      comp₂ C'.toLin _ _ _ ((C'.Hom _ _).d x) (H.U a a' f)
    rw [d_comp₂, H.U_closed, map_zero, add_zero]
  d_deg := H.d_deg
  l_deg a b b' g t x hx := H.l_deg a g t x hx
  r_deg {a a'} b f t x hx := H.r_deg b f t x hx

theorem map_closed (hC : C.IsLinear) (U : DGFunctor C C') {a b : C.Obj} (f : (C.Hom a b).V) :
    (C'.Hom (U.obj a) (U.obj b)).d ((U.map a b).f f) = 0 := by
  have h := LinearMap.congr_fun (U.map a b).comm f
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hC.d_eq_zero, map_zero] at h
  exact h.symm

theorem map_sgn (hC : C.IsLinear) (U : DGFunctor C C') {a b : C.Obj} (f : (C.Hom a b).V) :
    (C'.Hom (U.obj a) (U.obj b)).sgn ((U.map a b).f f) = (U.map a b).f f :=
  GComplex.sgn_of_mem_hPart_zero _ ((U.map a b).map_mem_hPart (hC.mem_hPart a b f))

/-- The input for the transformation complex of two dg functors out of a linear category,
graded by homological degree with all quantum degrees together. -/
def natData (hC : C.IsLinear) (U V : DGFunctor C C') : HomData C.toLin C' where
  u := U.obj
  v := V.obj
  U a b := (U.map a b).f
  V a b := (V.map a b).f
  U_comp f g := U.map_comp _ _ _ f g
  V_comp f g := V.map_comp _ _ _ f g
  U_closed f := map_closed hC U f
  V_closed f := map_closed hC V f
  V_sgn f := map_sgn hC V f
  deg a b t := (C'.Hom (U.obj a) (V.obj b)).hPart t
  d_deg a b t x hx := GComplex.d_mem_hPart _ hx
  l_deg a b b' g t x hx := by
    have := comp₂_mem_hPart C' ((V.map b b').map_mem_hPart (hC.mem_hPart b b' g)) hx
    rwa [zero_add] at this
  r_deg {a a'} b f t x hx := by
    have := comp₂_mem_hPart C' hx ((U.map a a').map_mem_hPart (hC.mem_hPart a a' f))
    rwa [add_zero] at this

/-- **The bimodule of two dg functors**: `B a b = C'(U a, V b)`, with `g · x = V g ∘ x` and
`x · f = x ∘ U f`. Its Hochschild tower computes the derived natural transformations `U → V`
(F l.1331-1332). -/
def natCoeff (hC : C.IsLinear) (U V : DGFunctor C C') : Coeff C.toLin :=
  (natData hC U V).coeff

variable (hC : C.IsLinear) (U V : DGFunctor C C')

/-- The hypothesis of the rigidity lemma: `H^t C'(U a, V b) = 0` for `t < 0`, all quantum
degrees together. -/
def NoNegHom : Prop :=
  ∀ (a b : C.Obj) (t : ℤ), t < 0 → ∀ x ∈ (C'.Hom (U.obj a) (V.obj b)).hPart t,
    (C'.Hom (U.obj a) (V.obj b)).d x = 0 →
      ∃ y ∈ (C'.Hom (U.obj a) (V.obj b)).hPart (t - 1), (C'.Hom (U.obj a) (V.obj b)).d y = x

variable {U V}

theorem natCoeff_negExact (h : NoNegHom U V) : (natCoeff hC U V).NegExact :=
  fun t ht a b x hx hd => h a b t ht x hx hd

variable [hP : ∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]

instance : ∀ a b : C.toLin.Obj, Module.Projective k (C.toLin.Hom a b) := hP

/-- **Rigidity lemma, vanishing** (`blueprint-F.md` K.2; F l.1337-1340): the complex of derived
natural transformations has no cohomology in negative degrees. -/
theorem rigidity_neg (h : NoNegHom U V) {n : ℤ} (hn : n < 0) {φ : (natCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (natCoeff hC U V).tower.totDeg n) (hD : (natCoeff hC U V).tower.D φ = 0) :
    ∃ ψ ∈ (natCoeff hC U V).tower.totDeg (n - 1), (natCoeff hC U V).tower.D ψ = φ :=
  (natCoeff hC U V).exists_primitive_of_neg (natCoeff_negExact hC h) hn hφ hD

/-- **Rigidity lemma, uniqueness**: a derived natural transformation of degree zero whose
components `U a → V a` are null-homotopic is null-homotopic. -/
theorem rigidity_unique (h : NoNegHom U V) {φ : (natCoeff hC U V).tower.Tot}
    (hφ : φ ∈ (natCoeff hC U V).tower.totDeg 0) (hD : (natCoeff hC U V).tower.D φ = 0)
    (h0 : ∀ a, ∃ y ∈ (C'.Hom (U.obj a) (V.obj a)).hPart (-1),
      (C'.Hom (U.obj a) (V.obj a)).d y = φ 0 a) :
    ∃ ψ ∈ (natCoeff hC U V).tower.totDeg (-1), (natCoeff hC U V).tower.D ψ = φ :=
  (natCoeff hC U V).exists_primitive_of_zeroth (natCoeff_negExact hC h) hφ hD h0

/-- **Rigidity lemma, existence**: a family of closed degree-zero maps `x a : U a → V a` that is
natural up to homotopy, `x a' ∘ U f ≃ V f ∘ x a` for every arrow `f : a → a'` of `C`, extends
to a derived natural transformation. -/
theorem rigidity_exists (h : NoNegHom U V) (x : ∀ a, (C'.Hom (U.obj a) (V.obj a)).V)
    (hx : ∀ a, x a ∈ (C'.Hom (U.obj a) (V.obj a)).hPart 0)
    (hdx : ∀ a, (C'.Hom (U.obj a) (V.obj a)).d (x a) = 0)
    (hnat : ∀ a a' (f : (C.Hom a a').V),
      ∃ y ∈ (C'.Hom (U.obj a) (V.obj a')).hPart (-1),
        (C'.Hom (U.obj a) (V.obj a')).d y =
          (C'.comp _ _ _).f (x a' ⊗ₜ (U.map a a').f f) -
            (C'.comp _ _ _).f ((V.map a a').f f ⊗ₜ x a)) :
    ∃ φ ∈ (natCoeff hC U V).tower.totDeg 0, (natCoeff hC U V).tower.D φ = 0 ∧ φ 0 = x :=
  (natCoeff hC U V).exists_cocycle_of_natural (natCoeff_negExact hC h) x hx hdx hnat

end Strict

end ExoticS4
