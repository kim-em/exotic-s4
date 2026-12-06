/-
Relative bounds and strict maps (paper X, Part III preamble, l.3800-3812), and the abstract
homological lemmas behind Theorem 11.1 (l.6753-6757) and Theorem 13.1 (l.8132-8155).
-/
module

public import ExoticS4.Lib.Homological.DGCat
public import ExoticS4.Lib.Homological.Cohomology
public import ExoticS4.Lib.Homological.DGCat.BarAcyclic
public import ExoticS4.Lib.Homological.DGCat.Yoneda

/-!
# Relative bounds and strict maps

"A left module `L` has relative bound `d` over `A` if `H_δ^{<d}(M ⊗^L_A L) = 0` for every right
module `M` with `H_δ^{<0}(M) = 0`. We call an algebra map `A → A'` strict when its cofiber has
bound one as a left and as a right `A`-module." (X l.3804-3806.)

The quantifier over all test modules `M` is essential and must not be weakened to a bound on
the underlying complex of `L`: two complexes with nonnegative cohomology can have a derived
tensor product with negative cohomology.

Blueprint nodes: III.1 (definitions and the bar-shift lemma), the abstract parts of IV.8, IV.12.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

/-- The tensor product of two chain maps. -/
def GComplex.Hom.tensorMap {A A' B B' : GComplex k} (φ : GComplex.Hom A A')
    (ψ : GComplex.Hom B B') : GComplex.Hom (A.tensor B) (A'.tensor B') where
  f := TensorProduct.map φ.f ψ.f
  comm := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.map φ.f ψ.f (A.d x ⊗ₜ[k] y + A.sgn x ⊗ₜ[k] B.d y) =
      A'.d (φ.f x) ⊗ₜ[k] ψ.f y + A'.sgn (φ.f x) ⊗ₜ[k] B'.d (ψ.f y)
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, φ.comm_apply, ψ.comm_apply,
      φ.sgn_apply]
  deg_le h q := by
    refine GComplex.tensorDeg_le A B fun a b x y hx hy => ?_
    exact GComplex.tmul_mem_tensorDeg A' B' (φ.deg_le a b hx) (ψ.deg_le _ _ hy) (by ring)
      (by ring)

@[simp] theorem GComplex.Hom.tensorMap_tmul {A A' B B' : GComplex k} (φ : GComplex.Hom A A')
    (ψ : GComplex.Hom B B') (x : A.V) (y : B.V) :
    (φ.tensorMap ψ).f (x ⊗ₜ[k] y) = φ.f x ⊗ₜ[k] ψ.f y :=
  rfl

namespace DGCat

variable {C D : DGCat k}

/-- A right module is supported in `δ ≥ n`. -/
def RightModule.CohGE (M : C.RightModule) (n : ℤ) : Prop := ∀ c, (M.obj c).CohGE n

/-- A left module is supported in `δ ≥ n`. -/
def LeftModule.CohGE (L : C.LeftModule) (n : ℤ) : Prop := ∀ c, (L.obj c).CohGE n

/-- **Relative bound** (X l.3804-3805). A left module `L` has relative bound `d` over `C` if
`H_δ^{<d}(M ⊗^L_C L) = 0` for every right module `M` with `H_δ^{<0}(M) = 0`. -/
def LeftModule.HasRelativeBound (L : C.LeftModule) (d : ℤ) : Prop :=
  ∀ M : C.RightModule, M.CohGE 0 → (barTensor M L).CohGE d

/-- The relative bound of a right module, tested against all left modules in `δ ≥ 0`. -/
def RightModule.HasRelativeBound (M : C.RightModule) (d : ℤ) : Prop :=
  ∀ L : C.LeftModule, L.CohGE 0 → (barTensor M L).CohGE d

/-- A dg functor. -/
structure DGFunctor (C D : DGCat k) where
  /-- On objects. -/
  obj : C.Obj → D.Obj
  /-- On morphism complexes. -/
  map : ∀ a b, GComplex.Hom (C.Hom a b) (D.Hom (obj a) (obj b))
  map_id : ∀ a, (map a a).f (C.id a) = D.id (obj a)
  map_comp : ∀ a b c (f : (C.Hom a b).V) (g : (C.Hom b c).V),
    (map a c).f ((C.comp a b c).f (g ⊗ₜ f)) =
      (D.comp (obj a) (obj b) (obj c)).f ((map b c).f g ⊗ₜ (map a b).f f)

namespace DGFunctor

/-- The identity dg functor. -/
def id (C : DGCat k) : DGFunctor C C where
  obj a := a
  map a b := GComplex.Hom.id (C.Hom a b)
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

variable {E : DGCat k} in
/-- Composition of dg functors, in diagrammatic order: `F.comp G` is `F` followed by `G`. -/
def comp (F : DGFunctor C D) (G : DGFunctor D E) : DGFunctor C E where
  obj a := G.obj (F.obj a)
  map a b := (G.map (F.obj a) (F.obj b)).comp (F.map a b)
  map_id a := by
    simp only [GComplex.Hom.comp, LinearMap.comp_apply, F.map_id, G.map_id]
  map_comp a b c f g := by
    simp only [GComplex.Hom.comp, LinearMap.comp_apply, F.map_comp, G.map_comp]

/-- Restriction of a left module along a dg functor. -/
def restrictLeft (F : DGFunctor C D) (L : D.LeftModule) : C.LeftModule where
  obj a := L.obj (F.obj a)
  act a b :=
    { f := (L.act (F.obj a) (F.obj b)).f ∘ₗ TensorProduct.map (F.map a b).f LinearMap.id
      comm := ((L.act (F.obj a) (F.obj b)).comp
        ((F.map a b).tensorMap (GComplex.Hom.id _))).comm
      deg_le := ((L.act (F.obj a) (F.obj b)).comp
        ((F.map a b).tensorMap (GComplex.Hom.id _))).deg_le }
  id_act a x := by
    change (L.act (F.obj a) (F.obj a)).f ((F.map a a).f (C.id a) ⊗ₜ[k] x) = x
    rw [F.map_id, L.id_act]
  act_act a b c f g x := by
    change (L.act (F.obj b) (F.obj c)).f ((F.map b c).f g ⊗ₜ[k]
        (L.act (F.obj a) (F.obj b)).f ((F.map a b).f f ⊗ₜ[k] x)) =
      (L.act (F.obj a) (F.obj c)).f ((F.map a c).f ((C.comp a b c).f (g ⊗ₜ[k] f)) ⊗ₜ[k] x)
    rw [F.map_comp, L.act_act]

/-- Restriction of a right module along a dg functor. -/
def restrictRight (F : DGFunctor C D) (M : D.RightModule) : C.RightModule where
  obj a := M.obj (F.obj a)
  act a b :=
    { f := (M.act (F.obj a) (F.obj b)).f ∘ₗ TensorProduct.map LinearMap.id (F.map a b).f
      comm := ((M.act (F.obj a) (F.obj b)).comp
        ((GComplex.Hom.id _).tensorMap (F.map a b))).comm
      deg_le := ((M.act (F.obj a) (F.obj b)).comp
        ((GComplex.Hom.id _).tensorMap (F.map a b))).deg_le }
  act_id a x := by
    change (M.act (F.obj a) (F.obj a)).f (x ⊗ₜ[k] (F.map a a).f (C.id a)) = x
    rw [F.map_id, M.act_id]
  act_act a b c f g x := by
    change (M.act (F.obj a) (F.obj b)).f
        ((M.act (F.obj b) (F.obj c)).f (x ⊗ₜ[k] (F.map b c).f g) ⊗ₜ[k] (F.map a b).f f) =
      (M.act (F.obj a) (F.obj c)).f (x ⊗ₜ[k] (F.map a c).f ((C.comp a b c).f (g ⊗ₜ[k] f)))
    rw [F.map_comp, M.act_act]

/-- The map of left `C`-modules `Hom_C(a, -) → Hom_D(F a, F -)`. -/
def yonedaMap (F : DGFunctor C D) (a : C.Obj) :
    (C.yoneda a).Hom (F.restrictLeft (D.yoneda (F.obj a))) where
  app b := F.map a b
  natural b c f x := F.map_comp a b c x f

/-- The map of right `C`-modules `Hom_C(-, a) → Hom_D(F -, F a)`. -/
def coyonedaMap (F : DGFunctor C D) (a : C.Obj) :
    (C.coyoneda a).Hom (F.restrictRight (D.coyoneda (F.obj a))) where
  app b := F.map b a
  natural b c f x := F.map_comp b c a f x

/-- The cofibre of `C → D` as a left `C`-module, at the object `a`. -/
def leftCofiber (F : DGFunctor C D) (a : C.Obj) : C.LeftModule :=
  LeftModule.cone (F.yonedaMap a)

/-- The cofibre of `C → D` as a right `C`-module, at the object `a`. -/
def rightCofiber (F : DGFunctor C D) (a : C.Obj) : C.RightModule :=
  RightModule.cone (F.coyonedaMap a)

/-- **Strict map** (X l.3805-3806): the cofibre has bound one as a left and as a right
module. For algebras (one object) this is the definition of the paper. -/
def IsStrict (F : DGFunctor C D) : Prop :=
  ∀ a, (F.leftCofiber a).HasRelativeBound 1 ∧ (F.rightCofiber a).HasRelativeBound 1

/-- `F` is a quasi-equivalence on morphism complexes. -/
def IsQuasiFullyFaithful (F : DGFunctor C D) : Prop := ∀ a b, (F.map a b).QuasiIso

end DGFunctor

/-! ### Statements that need field coefficients

`barTensor` uses the plain tensor product over `k`, which is the derived one only when `k` is a
field. Over a general commutative ring the two statements below are false or unsupported. For
`k = ℤ`, the one-object category `ℤ` and the acyclic complex `L = (ℤ → ℤ → ℤ/2)` in degrees
`-2, -1, 0` (multiplication by `2`, then the quotient map), the map `L → 0` is a
quasi-isomorphism, the zero module has relative bound zero, and `L` does not: tensoring with the
module `ℤ/2` in degree zero gives cohomology in degree `-2`. (Astra's review of the skeleton,
item 12.) Both statements are therefore over a field. The paper works over a field of
characteristic zero (X l.267, l.307), so nothing is lost. -/

section Field

variable {K : Type} [Field K] {C D : DGCat K}

/-- **Bar-shift lemma** (node III.1; X l.3806-3810). "For a strict map, suppose `M, L` are right
and left `A'`-modules, `M` is supported in `δ ≥ 0`, and `L` has relative bound `d` over `A`.
In the relative bar for `M ⊗^L_{A'} L`, tensoring `M` over `A` with `s` copies of the cofiber
raises the lower bound to `s`. Tensoring next with `L` raises it to `s + d`. Thus even after
the bar shift the bound is `d`."

Stated over a field, for a dg functor that is surjective on objects. Surjectivity cannot be
dropped: a `D`-module can be nonzero only at objects outside the image of `F`, and then its
restriction to `C` is zero and has every relative bound. -/
theorem LeftModule.hasRelativeBound_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (L : D.LeftModule) (d : ℤ)
    (hL : (F.restrictLeft L).HasRelativeBound d) : L.HasRelativeBound d := by
  sorry

/-- Relative bounds are invariant under quasi-isomorphism of left modules. Stated over a
field: over `ℤ` it is false, see the section comment. -/
theorem LeftModule.HasRelativeBound.of_quasiIso {L L' : C.LeftModule} (φ : L.Hom L')
    (hφ : ∀ c, (φ.app c).QuasiIso) (d : ℤ) :
    L.HasRelativeBound d ↔ L'.HasRelativeBound d :=
  ⟨fun hL M hM => GComplex.CohGE.of_surjective (barMap M φ)
      (barMap_quasiIso M φ hφ).2 (hL M hM),
    fun hL M hM => GComplex.CohGE.of_injective (barMap M φ)
      (barMap_quasiIso M φ hφ).1 (hL M hM)⟩

end Field

/-- A representable left module has relative bound zero: `M ⊗^L_C Hom(a, -) ≃ M a`. -/
theorem yoneda_hasRelativeBound (C : DGCat k) (a : C.Obj) :
    (C.yoneda a).HasRelativeBound 0 := fun M hM =>
  GComplex.CohGE.of_injective (yonedaAug M a) (yonedaAug_quasiIso M a).1 (hM a)

/-- The comparison `M a → M ⊗^L_C Hom(a, -)`, `m ↦ m ⊗ id_a`, is a quasi-isomorphism
(extra degeneracy of the bar construction). -/
theorem barTensor_yoneda_quasiIso (M : C.RightModule) (a : C.Obj) :
    ∃ φ : GComplex.Hom (M.obj a) (barTensor M (C.yoneda a)),
      φ.QuasiIso ∧ ∀ m, φ.f m = (barPair M (C.yoneda a) a).f (m ⊗ₜ C.id a) :=
  ⟨yonedaUnit M a, yonedaUnit_quasiIso M a, fun _ => rfl⟩

/-- **Injection from a cofibre bound** (X l.6753-6757). "For `N` with `H_δ^{<0}(N) = 0`, the
cofiber estimate gives an injection `H_δ^0(N) → H_δ^0(N ⊗ K)` by vanishing of `H_δ^{-1}` of the
tested cofiber. This is the map induced by the empty filling."

Here `x` is a closed element of `L a` of bidegree `(0, 0)` and the hypothesis is that the cofibre
of `Hom(a, -) → L`, `f ↦ f • x`, has relative bound zero. -/
theorem LeftModule.pair_injective_of_cofiber_bound (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hcof : (LeftModule.cone (L.ofElement a x hx hdeg)).HasRelativeBound 0)
    (N : C.RightModule) (hN : N.CohGE 0)
    (ξ : (N.obj a).H) (hξ : ξ ∈ (N.obj a).Hδ 0)
    (h0 : (barPairWith N L a x hx hdeg).mapH ξ = 0) : ξ = 0 := by
  refine GComplex.eq_zero_of_HProj_eq_zero _ hξ fun p hp => ?_
  have hp0 : (barPairWith N L a x hx hdeg).mapH ((N.obj a).HProj p ξ) = 0 := by
    rw [GComplex.Hom.mapH_HProj, h0, map_zero]
  obtain ⟨m, hm, hmdeg, hcls⟩ := (N.obj a).exists_cls_of_mem_Hdeg ((N.obj a).HProj_mem p ξ)
  rw [← hcls] at hp0 ⊢
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hp0
  obtain ⟨w, hw⟩ := hp0
  have key : (barMap N (L.ofElement a x hx hdeg)).f ((yonedaUnit N a).f m) =
      (barPairWith N L a x hx hdeg).f m := by
    rw [yonedaUnit_f, barMap_pair, LeftModule.ofElement_app, L.id_actL]
    rfl
  have hcone : (barTensor N (LeftModule.cone (L.ofElement a x hx hdeg))).Hdeg (p.1 - 1) p.2 =
      ⊥ := by
    rw [eq_bot_iff, ← hcof N hN (-1) (by norm_num)]
    exact GComplex.Hdeg_le_Hδ _ (by omega)
  obtain ⟨v, hv⟩ := barCone_exact N (L.ofElement a x hx hdeg) hcone ((yonedaUnit N a).f m)
    ((yonedaUnit N a).map_closed hm) ((yonedaUnit N a).deg_le _ _ hmdeg) w (hw.trans key.symm)
  rw [GComplex.cls_eq_zero_iff_exists]
  refine ⟨(yonedaAug N a).f v, ?_⟩
  rw [← (yonedaAug N a).comm_apply, hv, yonedaAug_unit]

/-- A module with relative bound zero, tested against a module in `δ ≥ 0`, gives a complex in
`δ ≥ 0`. (Restatement of the definition, for use in Theorem 13.1.) -/
theorem LeftModule.HasRelativeBound.cohGE {L : C.LeftModule} {d : ℤ}
    (hL : L.HasRelativeBound d) (M : C.RightModule) (hM : M.CohGE 0) :
    (barTensor M L).CohGE d :=
  hL M hM

end DGCat

end ExoticS4
