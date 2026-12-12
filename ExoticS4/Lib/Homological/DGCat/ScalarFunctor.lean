/- Dg functors out of a dg category whose morphism complexes are scalar (F l.1196–1200). -/
module

public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Homological.Cohomology

/-!
# Scalar dg categories

A dg category is *scalar* when it has at most one object and every endomorphism is a multiple
of the nonzero identity, with zero differential. The zero-endpoint disk category is of this
kind (Lemma F:2.2 at `m = 0`, F l.1201–1206: the empty matching has `c = 0` circles). Such a
category maps to any object `d` of any dg category by `f ↦ c(f) • id_d`, and the functor is a
quasi-equivalence on morphisms as soon as the cohomology of `End(d)` is the line spanned by
the nonzero class of the identity.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open TensorProduct

variable {k : Type} [Field k]

/-- A dg category with at most one object whose endomorphisms are the scalars. -/
structure IsScalar (C : DGCat k) : Prop where
  subsingleton : Subsingleton C.Obj
  span : ∀ a (f : (C.Hom a a).V), ∃ c : k, f = c • C.id a
  id_ne : ∀ a, C.id a ≠ 0
  d_zero : ∀ a, (C.Hom a a).d = 0

namespace IsScalar

variable {C : DGCat k} (h : C.IsScalar)

/-- The identity, read between two names of the only object. -/
def idTo (a b : C.Obj) : (C.Hom a b).V := h.subsingleton.elim a b ▸ C.id a

theorem idTo_self (a : C.Obj) : h.idTo a a = C.id a := rfl

theorem exists_smul (a b : C.Obj) (f : (C.Hom a b).V) : ∃ c : k, f = c • h.idTo a b := by
  obtain rfl := h.subsingleton.elim a b
  exact h.span a f

theorem idTo_ne (a b : C.Obj) : h.idTo a b ≠ 0 := by
  obtain rfl := h.subsingleton.elim a b
  exact h.id_ne a

theorem idTo_mem (a b : C.Obj) : h.idTo a b ∈ (C.Hom a b).deg 0 0 := by
  obtain rfl := h.subsingleton.elim a b
  exact C.id_deg a

include h in
theorem d_eq_zero (a b : C.Obj) : (C.Hom a b).d = 0 := by
  obtain rfl := h.subsingleton.elim a b
  exact h.d_zero a

theorem comp_idTo (a b c : C.Obj) :
    (C.comp a b c).f (h.idTo b c ⊗ₜ h.idTo a b) = h.idTo a c := by
  obtain rfl := h.subsingleton.elim a b
  obtain rfl := h.subsingleton.elim a c
  exact C.id_comp a a (C.id a)

/-- The scalar of a morphism. -/
def coord (a b : C.Obj) (f : (C.Hom a b).V) : k := (h.exists_smul a b f).choose

theorem coord_spec (a b : C.Obj) (f : (C.Hom a b).V) : f = h.coord a b f • h.idTo a b :=
  (h.exists_smul a b f).choose_spec

theorem coord_unique {a b : C.Obj} {f : (C.Hom a b).V} {c : k} (hc : f = c • h.idTo a b) :
    h.coord a b f = c :=
  smul_left_injective k (h.idTo_ne a b) ((h.coord_spec a b f).symm.trans hc)

theorem coord_id (a : C.Obj) : h.coord a a (C.id a) = 1 :=
  h.coord_unique (one_smul k _).symm

theorem coord_comp (a b c : C.Obj) (f : (C.Hom a b).V) (g : (C.Hom b c).V) :
    h.coord a c ((C.comp a b c).f (g ⊗ₜ f)) = h.coord b c g * h.coord a b f := by
  apply h.coord_unique
  have e : (g ⊗ₜ[k] f : (C.Hom b c).V ⊗[k] (C.Hom a b).V) =
      (h.coord b c g * h.coord a b f) • (h.idTo b c ⊗ₜ[k] h.idTo a b) := by
    conv_lhs => rw [h.coord_spec b c g, h.coord_spec a b f]
    exact TensorProduct.smul_tmul_smul _ _ _ _
  exact (congrArg (C.comp a b c).f e).trans (((C.comp a b c).f.map_smul _ _).trans
    (congrArg _ (h.comp_idTo a b c)))

theorem coord_eq_zero_of_mem_deg {a b : C.Obj} {f : (C.Hom a b).V} {p q : ℤ}
    (hne : (p, q) ≠ ((0 : ℤ), (0 : ℤ))) (hf : f ∈ (C.Hom a b).deg p q) : h.coord a b f = 0 := by
  apply h.coord_unique
  rw [zero_smul]
  have hdisj := (C.Hom a b).isInternal.submodule_iSupIndep.pairwiseDisjoint hne
  refine Submodule.disjoint_def.mp hdisj f hf ?_
  rw [h.coord_spec a b f]
  exact Submodule.smul_mem _ _ (h.idTo_mem a b)

/-- The scalar as a linear functional. -/
def coordₗ (a b : C.Obj) : (C.Hom a b).V →ₗ[k] k where
  toFun := h.coord a b
  map_add' f g := h.coord_unique (by
    conv_lhs => rw [h.coord_spec a b f, h.coord_spec a b g]
    rw [add_smul])
  map_smul' c f := h.coord_unique (by
    conv_lhs => rw [h.coord_spec a b f]
    rw [RingHom.id_apply, smul_eq_mul, mul_smul])

/-- **The scalar functor** to a chosen object: `f ↦ c(f) • id_d`. -/
def functor (D : DGCat k) (d : D.Obj) : DGFunctor C D where
  obj _ := d
  map a b :=
    { f := (h.coordₗ a b).smulRight (D.id d)
      comm := by
        refine LinearMap.ext fun f => ?_
        change h.coordₗ a b ((C.Hom a b).d f) • D.id d =
          (D.Hom d d).d (h.coordₗ a b f • D.id d)
        rw [h.d_eq_zero a b, LinearMap.zero_apply, map_zero, zero_smul, map_smul, D.id_closed,
          smul_zero]
      deg_le := fun p q f hf => by
        change h.coord a b f • D.id d ∈ (D.Hom d d).deg p q
        by_cases hpq : (p, q) = ((0 : ℤ), (0 : ℤ))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
          exact Submodule.smul_mem _ _ (D.id_deg d)
        · rw [h.coord_eq_zero_of_mem_deg hpq hf, zero_smul]
          exact zero_mem _ }
  map_id a := by
    change h.coord a a (C.id a) • D.id d = D.id d
    rw [h.coord_id, one_smul]
  map_comp a b c f g := by
    change h.coord a c ((C.comp a b c).f (g ⊗ₜ f)) • D.id d =
      (D.comp d d d).f ((h.coord b c g • D.id d) ⊗ₜ (h.coord a b f • D.id d))
    rw [h.coord_comp]
    exact ((congrArg (D.comp d d d).f (TensorProduct.smul_tmul_smul (h.coord b c g)
      (h.coord a b f) (D.id d) (D.id d))).trans (((D.comp d d d).f.map_smul _ _).trans
        (congrArg _ (D.id_comp d d (D.id d))))).symm

/-- The scalar functor is a quasi-equivalence on morphisms when the endomorphism cohomology of
its value is the line spanned by the nonzero class of the identity. -/
theorem functor_isQuasiFullyFaithful (D : DGCat k) (d : D.Obj)
    (hspan : ∀ ξ : (D.Hom d d).H, ∃ c : k, ξ = c • (D.Hom d d).cls (D.id d) (D.id_closed d))
    (hne : (D.Hom d d).cls (D.id d) (D.id_closed d) ≠ 0) :
    (h.functor D d).IsQuasiFullyFaithful := by
  intro a b
  have hd : ∀ f : (C.Hom a b).V, (C.Hom a b).d f = 0 := fun f => by
    rw [h.d_eq_zero a b, LinearMap.zero_apply]
  have key : ∀ f : (C.Hom a b).V, ((h.functor D d).map a b).mapH ((C.Hom a b).cls f (hd f)) =
      h.coord a b f • (D.Hom d d).cls (D.id d) (D.id_closed d) := fun f => rfl
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
    rw [key f] at hξ
    have hc : h.coord a b f = 0 := (smul_eq_zero.mp hξ).resolve_right hne
    have hf0 : f = 0 := by rw [h.coord_spec a b f, hc, zero_smul]
    subst hf0
    rfl
  · intro ξ
    obtain ⟨c, rfl⟩ := hspan ξ
    refine ⟨(C.Hom a b).cls (c • h.idTo a b) (hd _), ?_⟩
    rw [key, h.coord_unique rfl]

end IsScalar

end ExoticS4.DGCat
