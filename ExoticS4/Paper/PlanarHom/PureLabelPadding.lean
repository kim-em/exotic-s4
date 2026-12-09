import ExoticS4.Paper.PlanarHom.Simplex
import ExoticS4.Paper.PlanarHom.AnnularBound
import ExoticS4.Lib.Homological.Acyclic
import ExoticS4.Lib.Homological.Quotient
import ExoticS4.Lib.Homological.UpperBound
import Mathlib.Order.PiLex

/-!
# From powers to pure labels: simplex contraction and padding transfer (paper X, lines 4137–4201)

This file formalizes the two-stage augmented-simplex contraction argument ("From powers to pure
labels", paper X, lines 4137–4201) building on `ExoticS4.Paper.PlanarHom.Simplex`:

1. **Finite-filtration acyclicity for `GComplex`**: exactness of `0 → S → A → A/S → 0`
   (`Subcomplex.incl_quasiIso_iff`, `Subcomplex.quotientMap_quasiIso_iff`), finite subcomplex
   filtrations (`FiniteSubcomplexFiltration.acyclic_of_layers`), relative finite filtrations
   (`RelativeFiniteFiltration.incl_quasiIso`, `.quotient_acyclic`), and transitivity of
   `GComplex.QuasiIsomorphic` over a field.
2. **Augmented simplices with unit incidences**: lifting `Incidence` to bigraded complexes
   (`Incidence.simplexComplex`) and direct sums of unit-incidence simplices (`incidenceSumD`,
   `incidenceSumH`, `UnitIncidenceSimplexLayer`), contracted via `Incidence.d_comp_h_add`.
3. **Stage 1 — Adjacent-pair `10`-occurrence resolution and lexicographic filtration**
   (X l.4140–4155): binary words `w : Fin n → Bool`, non-overlapping `10`-occurrences `occ10 w`
   via `not_overlap_occurrence`, pure words `IsPureWord w ↔ occ10 w = ∅`, strict lexicographic and
   inversion-count drop under `10 ↦ 01` (`toLex_swapAt_lt`, `invCount_swapAt`), the explicit
   adjacent-pair complex `adjPairComplex`, and acyclicity of its non-pure quotient
   (`pureWordSubcomplex_incl_quasiIso`, `pureWordSubcomplex_quotient_acyclic`).
4. **Stage 2 — Short-arc padding simplices and Proposition 7.2(1) transfer** (X l.4160–4201):
   pairwise disjointness of short arcs in an involution via `eq_of_overlap_arcs` (`shortArcs`),
   the general triangular-differential padding system (`TriangularPaddingSystem`), and the
   two-stage `PureLabelPaddingModel` transferring `CohHLE 0`, `CohGE 0`, concentration on `δ = 0`
   (`Hdeg_eq_bot`), `finrank_Hdeg_zero`, and `AnnularCutModel` from powers to pure labels.
-/

namespace ExoticS4

/-! ### Part 1: Finite-filtration acyclicity and subcomplex quasi-isomorphisms -/

namespace GComplex

section CommRing

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- A complex admitting a linear contracting homotopy is acyclic. -/
theorem acyclic_of_contraction {h : A.V →ₗ[k] A.V}
    (hh : A.d ∘ₗ h + h ∘ₗ A.d = LinearMap.id) : A.Acyclic := by
  refine acyclic_of_cycles_bound fun x hx => ⟨h x, ?_⟩
  have h1 := LinearMap.congr_fun hh x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
    add_zero] at h1
  exact h1

/-- Acyclicity transfers along any linear equivalence intertwining the differentials. -/
theorem acyclic_of_linearEquiv (e : A.V ≃ₗ[k] B.V) (hd : ∀ x, B.d (e x) = e (A.d x))
    (hA : A.Acyclic) : B.Acyclic := by
  refine acyclic_of_cycles_bound fun y hy => ?_
  have hx : A.d (e.symm y) = 0 := e.injective (by rw [← hd, e.apply_symm_apply, hy, map_zero])
  obtain ⟨z, hz⟩ := hA.cycle_bounds (e.symm y) hx
  exact ⟨e z, by rw [hd, hz, e.apply_symm_apply]⟩

/-- A chain map whose underlying map is bijective is a quasi-isomorphism. -/
theorem Hom.quasiIso_of_bijective_map {φ : Hom A B} (hφ : Function.Bijective φ.f) :
    φ.QuasiIso := by
  let e : A.V ≃ₗ[k] B.V := LinearEquiv.ofBijective φ.f hφ
  have hcomm : ∀ y, A.d (e.symm y) = e.symm (B.d y) := fun y =>
    e.injective (by
      have h1 : e (A.d (e.symm y)) = B.d (e (e.symm y)) := φ.comm_apply (e.symm y)
      rw [e.apply_symm_apply] at h1 ⊢
      exact h1)
  constructor
  · intro ξ η hξη
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := exists_cls η
    rw [Hom.mapH_cls, Hom.mapH_cls] at hξη
    have hxy : A.d (x - y) = 0 := by rw [map_sub, hx, hy, sub_self]
    have hdiff : B.cls (φ.f (x - y)) (φ.map_closed hxy) = 0 := by
      have : B.cls (φ.f (x - y)) (φ.map_closed hxy) =
          B.cls (φ.f x) (φ.map_closed hx) - B.cls (φ.f y) (φ.map_closed hy) := by
        simp only [map_sub]; rfl
      rw [this, hξη, sub_self]
    obtain ⟨b, hb⟩ := (cls_eq_zero_iff_exists B _ _).1 hdiff
    refine cls_eq_of_sub_eq_d A hx hy (e.symm b) ?_
    rw [hcomm, hb]
    exact e.symm_apply_apply (x - y)
  · intro η
    obtain ⟨b, hb, rfl⟩ := exists_cls η
    have ha : A.d (e.symm b) = 0 := by rw [hcomm, hb, map_zero]
    refine ⟨A.cls (e.symm b) ha, ?_⟩
    rw [Hom.mapH_cls]
    exact B.cls_congr _ _ (e.apply_symm_apply b)

/-- Composition of quasi-isomorphisms is a quasi-isomorphism. -/
theorem Hom.QuasiIso.comp {C : GComplex k} {g : Hom B C} {f : Hom A B}
    (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso := by
  have heq : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext fun ξ => Hom.mapH_comp g f ξ
  change Function.Bijective (g.comp f).mapH
  rw [heq, LinearMap.coe_comp]
  exact Function.Bijective.comp hg hf

/-- If `S` is a graded subcomplex with acyclic quotient `A / S`, then `S ↪ A` is a
quasi-isomorphism. -/
theorem Subcomplex.incl_quasiIso_of_acyclic_quotient (S : A.Subcomplex)
    (hQ : S.quotient.Acyclic) : S.incl.QuasiIso := by
  constructor
  · intro ξ η hξη
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := exists_cls η
    have hsub : S.incl.mapH (S.complex.cls (x - y) (by rw [map_sub, hx, hy, sub_self])) = 0 := by
      rw [show S.complex.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) =
        S.complex.cls x hx - S.complex.cls y hy from rfl, map_sub, hξη, sub_self]
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hsub
    obtain ⟨a, ha⟩ := hsub
    have hqa : S.quotient.d (S.carrier.mkQ a) = 0 := by
      change S.carrier.mkQ (A.d a) = 0
      rw [ha]
      exact (Submodule.Quotient.mk_eq_zero S.carrier).2 (x - y).property
    obtain ⟨q, hq⟩ := hQ.cycle_bounds (S.carrier.mkQ a) hqa
    obtain ⟨b, rfl⟩ := S.carrier.mkQ_surjective q
    have hmem : a - A.d b ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 (by
      change S.carrier.mkQ (a - A.d b) = 0
      rw [map_sub]
      exact sub_eq_zero.2 hq.symm)
    refine cls_eq_of_sub_eq_d S.complex hx hy (⟨a - A.d b, hmem⟩ : ↥S.carrier) ?_
    apply Subtype.ext
    change A.d (a - A.d b) = S.incl.f (x - y)
    rw [map_sub, A.d_d, sub_zero, ha]
  · intro η
    obtain ⟨a, ha, rfl⟩ := exists_cls η
    have hqa : S.quotient.d (S.carrier.mkQ a) = 0 := by
      change S.carrier.mkQ (A.d a) = 0
      rw [ha, map_zero]
    obtain ⟨q, hq⟩ := hQ.cycle_bounds (S.carrier.mkQ a) hqa
    obtain ⟨b, rfl⟩ := S.carrier.mkQ_surjective q
    have hmem : a - A.d b ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 (by
      change S.carrier.mkQ (a - A.d b) = 0
      rw [map_sub]
      exact sub_eq_zero.2 hq.symm)
    let s : S.complex.V := ⟨a - A.d b, hmem⟩
    have hda : S.complex.d s = 0 := by
      apply Subtype.ext
      change A.d (a - A.d b) = 0
      rw [map_sub, ha, A.d_d, sub_zero]
    refine ⟨S.complex.cls s hda, ?_⟩
    rw [Hom.mapH_cls]
    exact cls_eq_of_sub_eq_d A _ ha (-b) (by change A.d (-b) = (a - A.d b) - a; simp)

/-- Conversely, if `S ↪ A` is a quasi-isomorphism then the quotient `A / S` is acyclic. -/
theorem Subcomplex.quotient_acyclic_of_incl_quasiIso (S : A.Subcomplex)
    (hS : S.incl.QuasiIso) : S.quotient.Acyclic := by
  refine acyclic_of_cycles_bound fun q hq => ?_
  obtain ⟨a, rfl⟩ := S.carrier.mkQ_surjective q
  have hdaMem : A.d a ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hq
  let da : S.complex.V := ⟨A.d a, hdaMem⟩
  have hdaZero : S.complex.d da = 0 := Subtype.ext (A.d_d a)
  have hincl0 : S.incl.mapH (S.complex.cls da hdaZero) = 0 := by
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists]
    exact ⟨a, rfl⟩
  have hcls0 : S.complex.cls da hdaZero = 0 :=
    hS.1 (hincl0.trans (map_zero _).symm)
  obtain ⟨s, hs⟩ := (cls_eq_zero_iff_exists S.complex _ _).1 hcls0
  have hds : A.d (S.incl.f s) = A.d a := congrArg S.incl.f hs
  have hcyc : A.d (a - S.incl.f s) = 0 := by rw [map_sub, hds, sub_self]
  obtain ⟨ξ, hξ⟩ := hS.2 (A.cls (a - S.incl.f s) hcyc)
  obtain ⟨t, ht, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls] at hξ
  have hdt : A.d (S.incl.f t) = 0 := S.incl.map_closed ht
  have hdiff : A.cls (a - S.incl.f s - S.incl.f t)
      (by rw [map_sub, hcyc, hdt, sub_zero]) = 0 := by
    have : A.cls (a - S.incl.f s - S.incl.f t)
        (by rw [map_sub, hcyc, hdt, sub_zero]) =
        A.cls (a - S.incl.f s) hcyc - A.cls (S.incl.f t) hdt := by
      simp only [sub_eq_add_neg]; rfl
    rw [this, ← hξ, sub_self]
  obtain ⟨y, hy⟩ := (cls_eq_zero_iff_exists A _ _).1 hdiff
  refine ⟨S.carrier.mkQ y, ?_⟩
  have hms : S.carrier.mkQ (S.incl.f s) = 0 :=
    (Submodule.Quotient.mk_eq_zero S.carrier).2 (Subtype.property (s : ↥S.carrier))
  have hmt : S.carrier.mkQ (S.incl.f t) = 0 :=
    (Submodule.Quotient.mk_eq_zero S.carrier).2 (Subtype.property (t : ↥S.carrier))
  change S.carrier.mkQ (A.d y) = S.carrier.mkQ a
  rw [hy, map_sub, map_sub, hms, hmt, sub_zero, sub_zero]

/-- `S ↪ A` is a quasi-isomorphism if and only if `A / S` is acyclic. -/
theorem Subcomplex.incl_quasiIso_iff (S : A.Subcomplex) :
    S.incl.QuasiIso ↔ S.quotient.Acyclic :=
  ⟨S.quotient_acyclic_of_incl_quasiIso, S.incl_quasiIso_of_acyclic_quotient⟩

/-- If `S` is an acyclic graded subcomplex of `A`, then `A → A / S` is a quasi-isomorphism. -/
theorem Subcomplex.quotientMap_quasiIso_of_acyclic (S : A.Subcomplex)
    (hS : S.complex.Acyclic) : S.quotientMap.QuasiIso := by
  constructor
  · intro ξ η hξη
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := exists_cls η
    have hsub : S.quotientMap.mapH (A.cls (x - y) (by rw [map_sub, hx, hy, sub_self])) = 0 := by
      rw [show A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) =
        A.cls x hx - A.cls y hy from rfl, map_sub, hξη, sub_self]
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hsub
    obtain ⟨q, hq⟩ := hsub
    obtain ⟨b, rfl⟩ := S.carrier.mkQ_surjective q
    have hmem : x - y - A.d b ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 (by
      change S.carrier.mkQ (x - y - A.d b) = 0
      rw [map_sub]
      exact sub_eq_zero.2 hq.symm)
    let w : S.complex.V := ⟨x - y - A.d b, hmem⟩
    have hcyc : S.complex.d w = 0 := by
      apply Subtype.ext
      change A.d (x - y - A.d b) = 0
      rw [map_sub, map_sub, hx, hy, A.d_d, sub_self, sub_zero]
    obtain ⟨s, hs⟩ := hS.cycle_bounds w hcyc
    refine cls_eq_of_sub_eq_d A hx hy (b + S.incl.f s) ?_
    have hds : A.d (S.incl.f s) = x - y - A.d b := congrArg S.incl.f hs
    rw [map_add, hds]
    abel
  · intro η
    obtain ⟨q, hq, rfl⟩ := exists_cls η
    obtain ⟨a, rfl⟩ := S.carrier.mkQ_surjective q
    have hdaMem : A.d a ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 hq
    let da : S.complex.V := ⟨A.d a, hdaMem⟩
    have hdaZero : S.complex.d da = 0 := Subtype.ext (A.d_d a)
    obtain ⟨s, hs⟩ := hS.cycle_bounds da hdaZero
    have hds : A.d (S.incl.f s) = A.d a := congrArg S.incl.f hs
    have hcyc : A.d (a - S.incl.f s) = 0 := by rw [map_sub, hds, sub_self]
    refine ⟨A.cls (a - S.incl.f s) hcyc, ?_⟩
    rw [Hom.mapH_cls]
    refine S.quotient.cls_congr _ _ ?_
    have hms : S.carrier.mkQ (S.incl.f s) = 0 :=
      (Submodule.Quotient.mk_eq_zero S.carrier).2 (Subtype.property (s : ↥S.carrier))
    change S.carrier.mkQ (a - S.incl.f s) = S.carrier.mkQ a
    rw [map_sub, hms, sub_zero]

/-- Conversely, if `A → A / S` is a quasi-isomorphism then `S` is acyclic. -/
theorem Subcomplex.acyclic_of_quotientMap_quasiIso (S : A.Subcomplex)
    (hQ : S.quotientMap.QuasiIso) : S.complex.Acyclic := by
  refine acyclic_of_cycles_bound fun s hs => ?_
  have hs0 : A.d (S.incl.f s) = 0 := S.incl.map_closed hs
  have hsMem : S.incl.f s ∈ S.carrier := Subtype.property (s : ↥S.carrier)
  have hq0 : S.quotientMap.mapH (A.cls (S.incl.f s) hs0) = 0 := by
    rw [Hom.mapH_cls]
    exact (S.quotient.cls_eq_zero_iff_exists _ _).2 ⟨0, by
      rw [map_zero]
      exact ((Submodule.Quotient.mk_eq_zero S.carrier).2 hsMem).symm⟩
  obtain ⟨y, hy⟩ := (cls_eq_zero_iff_exists A _ hs0).1 (hQ.1 (hq0.trans (map_zero _).symm))
  have hqy : S.quotient.d (S.quotientMap.f y) = 0 := by
    change S.carrier.mkQ (A.d y) = 0
    rw [hy]
    exact (Submodule.Quotient.mk_eq_zero S.carrier).2 hsMem
  obtain ⟨ξ, hξ⟩ := hQ.2 (S.quotient.cls (S.quotientMap.f y) hqy)
  obtain ⟨a, ha, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls] at hξ
  have hdiff : S.quotient.cls (S.quotientMap.f (y - a)) (by
      change S.carrier.mkQ (A.d (y - a)) = 0
      rw [map_sub, ha, sub_zero]; exact hqy) = 0 := by
    have : S.quotient.cls (S.quotientMap.f (y - a)) (by
        change S.carrier.mkQ (A.d (y - a)) = 0
        rw [map_sub, ha, sub_zero]; exact hqy) =
        S.quotient.cls (S.quotientMap.f y) hqy -
          S.quotient.cls (S.quotientMap.f a) (S.quotientMap.map_closed ha) := by
      simp only [map_sub]; rfl
    rw [this, ← hξ, sub_self]
  obtain ⟨q, hq⟩ := (cls_eq_zero_iff_exists S.quotient _ _).1 hdiff
  obtain ⟨z, rfl⟩ := S.carrier.mkQ_surjective q
  have hmem : y - a - A.d z ∈ S.carrier := (Submodule.Quotient.mk_eq_zero S.carrier).1 (by
    change S.carrier.mkQ (y - a - A.d z) = 0
    rw [map_sub]
    exact sub_eq_zero.2 hq.symm)
  refine ⟨(⟨y - a - A.d z, hmem⟩ : ↥S.carrier), Subtype.ext ?_⟩
  change A.d (y - a - A.d z) = S.incl.f s
  rw [map_sub, map_sub, hy, ha, A.d_d, sub_zero, sub_zero]

/-- `A → A / S` is a quasi-isomorphism if and only if `S` is acyclic. -/
theorem Subcomplex.quotientMap_quasiIso_iff (S : A.Subcomplex) :
    S.quotientMap.QuasiIso ↔ S.complex.Acyclic :=
  ⟨S.acyclic_of_quotientMap_quasiIso, S.quotientMap_quasiIso_of_acyclic⟩

/-- Two-out-of-three acyclicity: if `S` and `A / S` are acyclic, then `A` is acyclic. -/
theorem Subcomplex.acyclic_of_sub_and_quotient (S : A.Subcomplex)
    (hS : S.complex.Acyclic) (hQ : S.quotient.Acyclic) : A.Acyclic := fun ξ =>
  (S.quotientMap_quasiIso_of_acyclic hS).1 ((hQ (S.quotientMap.mapH ξ)).trans (map_zero _).symm)

/-- A graded subcomplex `S ≤ T` viewed as a graded subcomplex of `T.complex`. -/
noncomputable def Subcomplex.restrictLe (S T : A.Subcomplex) (_ : S.carrier ≤ T.carrier) :
    T.complex.Subcomplex where
  carrier := S.carrier.comap T.carrier.subtype
  sgn_mem x hx := S.sgn_mem x.val hx
  d_mem x hx := S.d_mem x.val hx
  proj_mem p x hx := by
    have hp : (T.complex.proj p x).val = A.proj p x.val := T.incl.proj_apply p x
    change (T.complex.proj p x).val ∈ S.carrier
    rw [hp]
    exact S.proj_mem p x.val hx

/-- Equivalence between `S.complex` and `(S.restrictLe T h).complex`. -/
def Subcomplex.restrictLeEquiv (S T : A.Subcomplex) (h : S.carrier ≤ T.carrier) :
    Hom S.complex (S.restrictLe T h).complex where
  f :=
    { toFun := fun x => ⟨⟨x.val, h x.property⟩, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm := rfl
  deg_le _ _ _ hx := hx

theorem Subcomplex.restrictLeEquiv_bijective (S T : A.Subcomplex) (h : S.carrier ≤ T.carrier) :
    Function.Bijective (S.restrictLeEquiv T h).f := by
  constructor
  · intro x y hxy
    exact Subtype.ext (congrArg (fun z => z.val.val) hxy)
  · rintro ⟨⟨x, hxT⟩, hxS⟩
    exact ⟨⟨x, hxS⟩, rfl⟩

/-- If `T / S` is acyclic, then the inclusion `S ↪ T` is a quasi-isomorphism. -/
theorem Subcomplex.mapTo_quasiIso_of_acyclic_quotient (S T : A.Subcomplex)
    (h : S.carrier ≤ T.carrier) (hQ : (S.restrictLe T h).quotient.Acyclic) :
    (S.mapTo T h).QuasiIso := by
  have hcomp : S.mapTo T h = (S.restrictLe T h).incl.comp (S.restrictLeEquiv T h) := rfl
  rw [hcomp]
  exact ((S.restrictLe T h).incl_quasiIso_of_acyclic_quotient hQ).comp
    (Hom.quasiIso_of_bijective_map (S.restrictLeEquiv_bijective T h))

/-- If `S` is acyclic and `T / S` is acyclic, then `T` is acyclic. -/
theorem Subcomplex.acyclic_of_le_of_acyclic_quotient (S T : A.Subcomplex)
    (h : S.carrier ≤ T.carrier) (hS : S.complex.Acyclic)
    (hQ : (S.restrictLe T h).quotient.Acyclic) : T.complex.Acyclic := by
  refine (S.restrictLe T h).acyclic_of_sub_and_quotient ?_ hQ
  exact acyclic_of_linearEquiv
    (LinearEquiv.ofBijective (S.restrictLeEquiv T h).f (S.restrictLeEquiv_bijective T h))
    (fun _ => rfl) hS

/-- A `d`-invariant submodule spanned by homogeneous elements is automatically a
`GComplex.Subcomplex` (invariance under homogeneous projections and parity follows from
homogeneity of the generators). -/
def Subcomplex.ofHomogeneousSpan (A : GComplex k) {ι : Type*} (v : ι → A.V)
    (hDeg qDeg : ι → ℤ) (hv : ∀ i, v i ∈ A.deg (hDeg i) (qDeg i))
    (hd : ∀ i, A.d (v i) ∈ Submodule.span k (Set.range v)) : A.Subcomplex where
  carrier := Submodule.span k (Set.range v)
  sgn_mem x hx := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨i, rfl⟩
    rw [A.sgn_deg (hDeg i) (qDeg i) (v i) (hv i)]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  d_mem x hx := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨i, rfl⟩
    exact hd i
  proj_mem p x hx := by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨i, rfl⟩
    by_cases hp : (hDeg i, qDeg i) = p
    · rw [← hp, A.proj_of_mem (hDeg i, qDeg i) (hv i)]
      exact Submodule.subset_span ⟨i, rfl⟩
    · rw [A.proj_of_mem_ne hp (hv i)]
      exact zero_mem _

/-- A finite exhaustive increasing filtration `0 = F₀ ≤ F₁ ≤ ... ≤ Fₘ = A` of a bigraded complex
by graded subcomplexes. -/
structure FiniteSubcomplexFiltration (A : GComplex k) (m : ℕ) where
  /-- The filtration stages `F₀, F₁, ..., Fₘ`. -/
  stage : Fin (m + 1) → A.Subcomplex
  mono : ∀ i : Fin m, (stage i.castSucc).carrier ≤ (stage i.succ).carrier
  bot_eq : (stage 0).carrier = ⊥
  top_eq : (stage (Fin.last m)).carrier = ⊤

namespace FiniteSubcomplexFiltration

/-- The `i`-th associated graded layer `F_{i+1} / F_i`. -/
noncomputable def layer {m : ℕ} (F : FiniteSubcomplexFiltration A m) (i : Fin m) : GComplex k :=
  ((F.stage i.castSucc).restrictLe (F.stage i.succ) (F.mono i)).quotient

/-- **Finite-filtration acyclicity**: if every associated graded layer `F_{i+1} / F_i` is acyclic,
then the total complex `A` is acyclic. -/
theorem acyclic_of_layers {m : ℕ} (F : FiniteSubcomplexFiltration A m)
    (hL : ∀ i : Fin m, (F.layer i).Acyclic) : A.Acyclic := by
  have hstage : ∀ (n : ℕ) (hn : n < m + 1), (F.stage ⟨n, hn⟩).complex.Acyclic := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine acyclic_of_cycles_bound fun x _ => ⟨0, ?_⟩
      apply Subtype.ext
      have hx : x.val ∈ (⊥ : Submodule k A.V) := F.bot_eq ▸ x.property
      rw [Submodule.mem_bot] at hx
      rw [map_zero, hx]; rfl
    | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      exact (F.stage i.castSucc).acyclic_of_le_of_acyclic_quotient (F.stage i.succ)
        (F.mono i) (ih (Nat.lt_of_succ_lt hn)) (hL i)
  have htop : Function.Bijective (F.stage (Fin.last m)).incl.f := by
    constructor
    · exact Subtype.val_injective
    · intro x
      have hx : x ∈ (F.stage (Fin.last m)).carrier := F.top_eq.symm ▸ Submodule.mem_top
      exact ⟨⟨x, hx⟩, rfl⟩
  exact acyclic_of_linearEquiv
    (LinearEquiv.ofBijective (F.stage (Fin.last m)).incl.f htop)
    (fun _ => rfl) (hstage m (Nat.lt_succ_self m))

end FiniteSubcomplexFiltration

/-- A finite exhaustive increasing filtration `S = F₀ ≤ F₁ ≤ ... ≤ Fₘ = A` starting from a graded
subcomplex `S` of `A`. -/
structure RelativeFiniteFiltration (A : GComplex k) (S : A.Subcomplex) (m : ℕ) where
  /-- The filtration stages `F₀, F₁, ..., Fₘ`. -/
  stage : Fin (m + 1) → A.Subcomplex
  mono : ∀ i : Fin m, (stage i.castSucc).carrier ≤ (stage i.succ).carrier
  base_eq : (stage 0).carrier = S.carrier
  top_eq : (stage (Fin.last m)).carrier = ⊤

namespace RelativeFiniteFiltration

/-- The `i`-th associated graded layer `F_{i+1} / F_i`. -/
noncomputable def layer {S : A.Subcomplex} {m : ℕ} (F : RelativeFiniteFiltration A S m)
    (i : Fin m) : GComplex k :=
  ((F.stage i.castSucc).restrictLe (F.stage i.succ) (F.mono i)).quotient

/-- Monotonicity of the filtration stages for arbitrary indices. -/
theorem stage_le {S : A.Subcomplex} {m : ℕ} (F : RelativeFiniteFiltration A S m)
    {i j : Fin (m + 1)} (hij : i ≤ j) : (F.stage i).carrier ≤ (F.stage j).carrier := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  have hab : a ≤ b := hij
  clear hij
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.1 hab
    subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt)).trans
        (F.mono ⟨b, Nat.lt_of_succ_lt_succ hb⟩)

/-- **Relative finite-filtration quasi-isomorphism**: if every associated graded layer
`F_{i+1} / F_i` above `S` is acyclic, then `S ↪ A` is a quasi-isomorphism. -/
theorem incl_quasiIso {S : A.Subcomplex} {m : ℕ} (F : RelativeFiniteFiltration A S m)
    (hL : ∀ i : Fin m, (F.layer i).Acyclic) : S.incl.QuasiIso := by
  have hbase : S.carrier ≤ (F.stage 0).carrier := F.base_eq.symm.le
  have hstage : ∀ (n : ℕ) (hn : n < m + 1),
      (S.mapTo (F.stage ⟨n, hn⟩) (hbase.trans (F.stage_le (Fin.zero_le _)))).QuasiIso := by
    intro n
    induction n with
    | zero =>
      intro hn
      apply Hom.quasiIso_of_bijective_map
      constructor
      · intro x y hxy
        exact Subtype.ext (congrArg (F.stage ⟨0, hn⟩).incl.f hxy)
      · intro y
        exact ⟨⟨y.val, F.base_eq ▸ y.property⟩, rfl⟩
    | succ n ih =>
      intro hn
      let i : Fin m := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      have hcomp : S.mapTo (F.stage i.succ) (hbase.trans (F.stage_le (Fin.zero_le _))) =
          ((F.stage i.castSucc).mapTo (F.stage i.succ) (F.mono i)).comp
            (S.mapTo (F.stage i.castSucc) (hbase.trans (F.stage_le (Fin.zero_le _)))) := rfl
      rw [show (⟨n + 1, hn⟩ : Fin (m + 1)) = i.succ from rfl, hcomp]
      exact ((F.stage i.castSucc).mapTo_quasiIso_of_acyclic_quotient (F.stage i.succ)
        (F.mono i) (hL i)).comp (ih (Nat.lt_of_succ_lt hn))
  have htop : (F.stage (Fin.last m)).incl.QuasiIso := by
    apply Hom.quasiIso_of_bijective_map
    constructor
    · exact Subtype.val_injective
    · intro x
      exact ⟨⟨x, F.top_eq.symm ▸ Submodule.mem_top⟩, rfl⟩
  have hcomp : S.incl = (F.stage (Fin.last m)).incl.comp
      (S.mapTo (F.stage (Fin.last m)) (hbase.trans (F.stage_le (Fin.zero_le _)))) := rfl
  rw [hcomp]
  exact htop.comp (hstage m (Nat.lt_succ_self m))

/-- Under the same hypotheses, the quotient `A / S` is acyclic. -/
theorem quotient_acyclic {S : A.Subcomplex} {m : ℕ} (F : RelativeFiniteFiltration A S m)
    (hL : ∀ i : Fin m, (F.layer i).Acyclic) : S.quotient.Acyclic :=
  S.quotient_acyclic_of_incl_quasiIso (F.incl_quasiIso hL)

end RelativeFiniteFiltration

/-- A single quasi-isomorphism witnesses `QuasiIsomorphic`. -/
theorem QuasiIsomorphic.of_hom {φ : Hom A B} (hφ : φ.QuasiIso) : A.QuasiIsomorphic B :=
  ⟨A, Hom.id A, φ, Hom.quasiIso_of_bijective_map Function.bijective_id, hφ⟩

theorem QuasiIsomorphic.refl (A : GComplex k) : A.QuasiIsomorphic A :=
  QuasiIsomorphic.of_hom (φ := Hom.id A) (Hom.quasiIso_of_bijective_map Function.bijective_id)

theorem QuasiIsomorphic.symm (h : A.QuasiIsomorphic B) : B.QuasiIsomorphic A :=
  let ⟨Z, f, g, hf, hg⟩ := h
  ⟨Z, g, f, hg, hf⟩

end CommRing

section Field

variable {k : Type} [Field k] {A B C : GComplex k}

/-- Over a field, any chain map induces a chain map between the zero-differential cohomology
complexes `quotientCohomologyComplex`. -/
noncomputable def Hom.mapCohomologyComplex (φ : Hom A B) :
    Hom A.quotientCohomologyComplex B.quotientCohomologyComplex where
  f := (φ.mapH : A.quotientCohomologyComplex.V →ₗ[k] B.quotientCohomologyComplex.V)
  comm := LinearMap.ext fun x => by
    change φ.mapH (A.quotientCohomologyComplex.d x) =
      B.quotientCohomologyComplex.d (φ.mapH x)
    rw [quotientCohomologyComplex_d, quotientCohomologyComplex_d]
    exact map_zero φ.mapH
  deg_le h q _ hx := φ.mapH_mem_Hdeg hx

private theorem cohomologyComplex_bijective_of_quasiIsomorphic (hAB : A.QuasiIsomorphic B) :
    ∃ ψ : Hom A.quotientCohomologyComplex B.quotientCohomologyComplex,
      Function.Bijective ψ.f := by
  obtain ⟨Z, f, g, hf, hg⟩ := hAB
  let ef : Hom A.quotientCohomologyComplex Z.quotientCohomologyComplex :=
    Hom.inverse f.mapCohomologyComplex hf
  refine ⟨g.mapCohomologyComplex.comp ef, ?_⟩
  have hef : Function.Bijective ef.f :=
    (LinearEquiv.ofBijective f.mapCohomologyComplex.f hf).symm.bijective
  change Function.Bijective (g.mapCohomologyComplex.f ∘ ef.f)
  exact Function.Bijective.comp hg hef

private theorem DeformationRetract.embed_quasiIso {X Y : GComplex k} (r : DeformationRetract X Y) :
    r.embed.QuasiIso := by
  have hpi : ∀ ξ, r.project.mapH (r.embed.mapH ξ) = ξ := fun ξ => by
    rw [← Hom.mapH_comp, Hom.mapH_congr (ψ := Hom.id Y) r.project_include ξ, Hom.mapH_id]
  refine ⟨Function.LeftInverse.injective hpi, fun η => ⟨r.project.mapH η, ?_⟩⟩
  exact r.project_quasiIso.1 (hpi (r.project.mapH η))

/-- Over a field, `QuasiIsomorphic` is transitive. -/
theorem QuasiIsomorphic.trans (hAB : A.QuasiIsomorphic B) (hBC : B.QuasiIsomorphic C) :
    A.QuasiIsomorphic C := by
  obtain ⟨ψ₁, hψ₁⟩ := cohomologyComplex_bijective_of_quasiIsomorphic hAB
  obtain ⟨ψ₂, hψ₂⟩ := cohomologyComplex_bijective_of_quasiIsomorphic hBC
  refine ⟨A.quotientCohomologyComplex, A.cohomologyRetract.embed,
    C.cohomologyRetract.embed.comp (ψ₂.comp ψ₁), A.cohomologyRetract.embed_quasiIso, ?_⟩
  exact C.cohomologyRetract.embed_quasiIso.comp
    (Hom.quasiIso_of_bijective_map (hψ₂.comp hψ₁))

end Field

end GComplex

/-! ### Part 2: Augmented simplices and unit-incidence simplex layers -/

namespace PlanarHom

section SimplexGComplex

variable {k : Type} [CommRing k]

/-- Construct a `GComplex k` on a free module `ι →₀ k` where each basis element `i : ι` is
homogeneous of bidegree `(hDeg i, qDeg i)` and `d` has bidegree `(1, 0)`. -/
noncomputable def freeGComplex {ι : Type} (hDeg qDeg : ι → ℤ)
    (d : (ι →₀ k) →ₗ[k] (ι →₀ k)) (hdSq : d ∘ₗ d = 0)
    (hdDeg : ∀ i, ∀ j ∈ (d (Finsupp.single i 1)).support,
      hDeg j = hDeg i + 1 ∧ qDeg j = qDeg i) : GComplex k where
  V := ι →₀ k
  deg h q := Finsupp.supported k k {i : ι | hDeg i = h ∧ qDeg i = q}
  d := d
  sgn := Finsupp.lsum k fun i => (Int.negOnePow (hDeg i) : ℤ) • Finsupp.lsingle i
  isInternal := by
    refine GComplex.isInternal_of_proj
      (fun p : ℤ × ℤ => Finsupp.supported k k {i : ι | hDeg i = p.1 ∧ qDeg i = p.2})
      (fun _ : ι => k) (fun i => (hDeg i, qDeg i)) (fun i => Finsupp.lapply i) ?_ ?_ ?_
    · rw [eq_top_iff]
      intro x _
      rw [← Finsupp.sum_single x, Finsupp.sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact Submodule.mem_iSup_of_mem (hDeg i, qDeg i)
        (Finsupp.single_mem_supported k _ ⟨rfl, rfl⟩)
    · intro p i hne x hx
      simp only [LinearMap.mem_ker, Finsupp.lapply_apply]
      by_contra h0
      have hmem := hx (Finsupp.mem_support_iff.2 h0)
      exact hne (Prod.ext hmem.1 hmem.2)
    · intro x hx
      exact Finsupp.ext hx
  d_sq := hdSq
  d_deg h q x hx := by
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hbi := hx hi
    have hsingle : Finsupp.single i (x i) = x i • Finsupp.single i (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul]
    refine Submodule.smul_mem _ _ fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := hdDeg i j hj
    exact ⟨by rw [hj1, hbi.1], by rw [hj2, hbi.2]⟩
  sgn_deg h q x hx := by
    rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi := hx hi
    simp only [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply, hbi.1,
      Finsupp.smul_single]

private theorem mem_support_add_or {α R : Type*} [AddCommMonoid R]
    {f g : α →₀ R} {a : α} (ha : a ∈ (f + g).support) :
    a ∈ f.support ∨ a ∈ g.support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply] at ha
  by_contra h
  push Not at h
  rw [Finsupp.notMem_support_iff.1 h.1, Finsupp.notMem_support_iff.1 h.2, add_zero] at ha
  exact ha rfl

private theorem exists_mem_of_mem_support_sum {ι α R : Type*} [AddCommMonoid R]
    {s : Finset ι} {f : ι → α →₀ R} {a : α} (ha : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at ha
    rcases mem_support_add_or ha with h1 | h2
    · exact ⟨i, Finset.mem_insert_self i s, h1⟩
    · obtain ⟨j, hj, hja⟩ := ih h2
      exact ⟨j, Finset.mem_insert_of_mem hj, hja⟩

/-- The augmented simplex complex of `I : Incidence T k` as a `GComplex k`, placing `J : Finset T`
in bidegree `(-|J| + h₀, q₀)` so that deleting an element increases homological degree by `+1`. -/
noncomputable def Incidence.simplexComplex {T : Type} [DecidableEq T]
    (I : Incidence T k) (h₀ q₀ : ℤ) : GComplex k :=
  freeGComplex (fun J : Finset T => -(J.card : ℤ) + h₀) (fun _ => q₀) I.d I.d_comp_d
    (by
      intro J K hK
      rw [I.d_single] at hK
      obtain ⟨t, htJ, hKt⟩ := exists_mem_of_mem_support_sum hK
      have hKe : K = J.erase t := by
        by_contra hne
        exact Finsupp.mem_support_iff.1 hKt (by simp [hne])
      subst hKe
      have hcard : (J.erase t).card + 1 = J.card := Finset.card_erase_add_one htJ
      exact ⟨by omega, rfl⟩)

/-- A nonempty augmented simplex complex is acyclic. -/
theorem Incidence.simplexComplex_acyclic {T : Type} [DecidableEq T] [Nonempty T]
    (I : Incidence T k) (h₀ q₀ : ℤ) : (I.simplexComplex h₀ q₀).Acyclic := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact GComplex.acyclic_of_contraction (I.d_comp_h_add t₀)

/-- Direct-sum differential of a family of unit-incidence augmented simplices. -/
noncomputable def incidenceSumD {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) :
    ((Σ w : W, Finset (α w)) →₀ k) →ₗ[k] ((Σ w : W, Finset (α w)) →₀ k) :=
  Finsupp.lsum k fun p =>
    ∑ t ∈ p.2, ((I p.1).u p.2 t : k) • Finsupp.lsingle (⟨p.1, p.2.erase t⟩ : Σ w, Finset (α w))

/-- Direct-sum contracting homotopy of a family of unit-incidence augmented simplices with chosen
basepoints `t₀ : ∀ w, α w`. -/
noncomputable def incidenceSumH {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) (t₀ : ∀ w, α w) :
    ((Σ w : W, Finset (α w)) →₀ k) →ₗ[k] ((Σ w : W, Finset (α w)) →₀ k) :=
  Finsupp.lsum k fun p =>
    if t₀ p.1 ∈ p.2 then 0
    else ((((I p.1).u (insert (t₀ p.1) p.2) (t₀ p.1))⁻¹ : kˣ) : k) •
      Finsupp.lsingle (⟨p.1, insert (t₀ p.1) p.2⟩ : Σ w, Finset (α w))

theorem incidenceSumD_single {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) (w : W) (J : Finset (α w)) (r : k) :
    incidenceSumD I (Finsupp.single ⟨w, J⟩ r) =
      ∑ t ∈ J, Finsupp.single (⟨w, J.erase t⟩ : Σ w, Finset (α w)) (((I w).u J t : k) * r) := by
  simp [incidenceSumD, Finsupp.smul_single]

private theorem incidenceSumD_mapDomain {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) (w : W) (x : Finset (α w) →₀ k) :
    incidenceSumD I (Finsupp.lmapDomain k k (Sigma.mk w) x) =
      Finsupp.lmapDomain k k (Sigma.mk w) ((I w).d x) := by
  suffices h : incidenceSumD I ∘ₗ Finsupp.lmapDomain k k (Sigma.mk w) =
      Finsupp.lmapDomain k k (Sigma.mk w) ∘ₗ (I w).d from LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro J r
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    incidenceSumD_single, Incidence.d_single, map_sum]

private theorem incidenceSumH_mapDomain {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) (t₀ : ∀ w, α w) (w : W) (x : Finset (α w) →₀ k) :
    incidenceSumH I t₀ (Finsupp.lmapDomain k k (Sigma.mk w) x) =
      Finsupp.lmapDomain k k (Sigma.mk w) ((I w).h (t₀ w) x) := by
  suffices h : incidenceSumH I t₀ ∘ₗ Finsupp.lmapDomain k k (Sigma.mk w) =
      Finsupp.lmapDomain k k (Sigma.mk w) ∘ₗ (I w).h (t₀ w) from LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro J r
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  by_cases ht : t₀ w ∈ J
  · simp [incidenceSumH, Incidence.h_single_of_mem, ht]
  · rw [Incidence.h_single_of_notMem (I w) ht, Finsupp.mapDomain_single]
    simp [incidenceSumH, ht, Finsupp.smul_single]

/-- **Contraction of a direct sum of unit-incidence simplices**, directly from
`Incidence.d_comp_h_add`. -/
theorem incidenceSumD_comp_h_add {W : Type*} {α : W → Type*} [∀ w, DecidableEq (α w)]
    (I : ∀ w, Incidence (α w) k) (t₀ : ∀ w, α w) :
    incidenceSumD I ∘ₗ incidenceSumH I t₀ + incidenceSumH I t₀ ∘ₗ incidenceSumD I =
      LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨w, J⟩ r
  have hsingle : (Finsupp.single (⟨w, J⟩ : Σ w, Finset (α w)) r) =
      Finsupp.lmapDomain k k (Sigma.mk w) (Finsupp.single J r) := by
    simp [Finsupp.lmapDomain_apply]
  rw [hsingle]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [incidenceSumH_mapDomain, incidenceSumD_mapDomain, incidenceSumD_mapDomain,
    incidenceSumH_mapDomain, ← map_add]
  have h1 := LinearMap.congr_fun ((I w).d_comp_h_add (t₀ w)) (Finsupp.single J r)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [h1]

/-- A bigraded complex layer whose differential is linearly equivalent to a direct sum of
nonempty unit-incidence augmented simplices. -/
structure UnitIncidenceSimplexLayer (L : GComplex k) where
  /-- The indexing family of leading words in the layer. -/
  W : Type
  /-- The ambient type of available simplex indices (e.g. `10`-positions or short arcs). -/
  T : Type
  [decT : DecidableEq T]
  /-- The nonempty finite set of available indices for each leading word. -/
  avail : W → Finset T
  avail_nonempty : ∀ w, (avail w).Nonempty
  /-- Unit incidence coefficients on each available set. -/
  inc : ∀ w, Incidence ↥(avail w) k
  /-- Linear identification with the direct sum of augmented simplices. -/
  equiv : ((Σ w : W, Finset ↥(avail w)) →₀ k) ≃ₗ[k] L.V
  equiv_d : ∀ x, L.d (equiv x) = equiv (incidenceSumD inc x)

attribute [instance] UnitIncidenceSimplexLayer.decT

/-- Every `UnitIncidenceSimplexLayer` is contractible and therefore acyclic. -/
theorem UnitIncidenceSimplexLayer.acyclic {L : GComplex k} (U : UnitIncidenceSimplexLayer L) :
    L.Acyclic := by
  let t₀ : ∀ w : U.W, ↥(U.avail w) := fun w => ⟨(U.avail_nonempty w).choose,
    (U.avail_nonempty w).choose_spec⟩
  let h : L.V →ₗ[k] L.V := U.equiv.toLinearMap ∘ₗ incidenceSumH U.inc t₀ ∘ₗ
    U.equiv.symm.toLinearMap
  refine GComplex.acyclic_of_contraction (h := h) (LinearMap.ext fun y => ?_)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, h,
    LinearEquiv.coe_toLinearMap]
  have hdSymm : U.equiv.symm (L.d y) = incidenceSumD U.inc (U.equiv.symm y) :=
    U.equiv.injective (by rw [U.equiv.apply_symm_apply, ← U.equiv_d, U.equiv.apply_symm_apply])
  rw [U.equiv_d, hdSymm, ← map_add]
  have hc := LinearMap.congr_fun (incidenceSumD_comp_h_add U.inc t₀) (U.equiv.symm y)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hc
  rw [hc, U.equiv.apply_symm_apply]

end SimplexGComplex

/-! ### Part 3: General triangular-differential padding systems -/

section TriangularPadding

variable {k : Type} [CommRing k]

/-- A bigraded complex `P` equipped with a homogeneous basis indexed by `(w, J)` (`J ⊆ avail w`)
and a finite rank `rk : W → Fin (m + 1)` such that:
* `rk w = 0 ↔ avail w = ∅` (the unpadded/pure words sit at rank `0` and form a subcomplex),
* on padded words (`rk w > 0`), the differential equals a unit-incidence simplex differential on
  `avail w` modulo strictly lower rank terms.

Both Stage 1 (adjacent-pair `10`-occurrences) and Stage 2 (short-arc padding of cut words) are
instances of this triangular simplex-contraction mechanism. -/
structure TriangularPaddingSystem (P : GComplex k) (m : ℕ) where
  /-- Leading basis words. -/
  W : Type
  /-- Ambient type of available simplex indices. -/
  T : Type
  [decT : DecidableEq T]
  /-- Available indices at each word `w`. -/
  avail : W → Finset T
  /-- Unit incidence coefficients on `avail w`. -/
  inc : ∀ w, Incidence ↥(avail w) k
  /-- Finite filtration rank on words. -/
  rk : W → Fin (m + 1)
  rk_eq_zero_iff : ∀ w, rk w = 0 ↔ avail w = ∅
  /-- Identification of `P.V` with the free module on pairs `(w, J)`. -/
  basis : ((Σ w : W, Finset ↥(avail w)) →₀ k) ≃ₗ[k] P.V
  /-- Homological degrees of the basis elements. -/
  hDeg : ∀ w, Finset ↥(avail w) → ℤ
  /-- Quantum degrees of the basis elements. -/
  qDeg : ∀ w, Finset ↥(avail w) → ℤ
  basis_mem_deg : ∀ w J, basis (Finsupp.single ⟨w, J⟩ 1) ∈ P.deg (hDeg w J) (qDeg w J)
  /-- The rank-0 (unpadded/pure) words span a subcomplex. -/
  d_base : ∀ w J, rk w = 0 →
    ∀ p ∈ (basis.symm (P.d (basis (Finsupp.single ⟨w, J⟩ 1)))).support, rk p.1 = 0
  /-- On positive-rank words, `d` agrees with `incidenceSumD inc` modulo strictly lower rank. -/
  d_triangular : ∀ w J, 0 < rk w →
    ∀ p ∈ (basis.symm (P.d (basis (Finsupp.single ⟨w, J⟩ 1))) -
      incidenceSumD inc (Finsupp.single ⟨w, J⟩ 1)).support, rk p.1 < rk w

attribute [instance] TriangularPaddingSystem.decT

namespace TriangularPaddingSystem

variable {P : GComplex k} {m : ℕ} (S : TriangularPaddingSystem P m)

/-- The filtration stage `F_r` spanned by basis elements with `rk w ≤ r`. -/
noncomputable def stageCarrier (r : Fin (m + 1)) : Submodule k P.V :=
  (Finsupp.supported k k
    {p : Σ w : S.W, Finset ↥(S.avail w) | S.rk p.1 ≤ r}).map S.basis.toLinearMap

theorem mem_stageCarrier_iff (r : Fin (m + 1)) (x : P.V) :
    x ∈ S.stageCarrier r ↔ ∀ p ∈ (S.basis.symm x).support, S.rk p.1 ≤ r := by
  constructor
  · rintro ⟨z, hz, rfl⟩ p hp
    have hsymm : S.basis.symm (S.basis z) = z := S.basis.symm_apply_apply z
    rw [LinearEquiv.coe_toLinearMap, hsymm] at hp
    exact hz hp
  · intro hx
    refine ⟨S.basis.symm x, fun p hp => hx p hp, S.basis.apply_symm_apply x⟩

theorem basis_single_mem_stageCarrier {r : Fin (m + 1)} {w : S.W}
    (J : Finset ↥(S.avail w)) (hr : S.rk w ≤ r) :
    S.basis (Finsupp.single ⟨w, J⟩ 1) ∈ S.stageCarrier r := by
  rw [S.mem_stageCarrier_iff, S.basis.symm_apply_apply]
  intro p hp
  have hp' := Finsupp.support_single_subset hp
  rw [Finset.mem_singleton] at hp'
  subst hp'
  exact hr

theorem stageCarrier_eq_span (r : Fin (m + 1)) :
    S.stageCarrier r =
      Submodule.span k (Set.range fun p : {p : Σ w : S.W, Finset ↥(S.avail w) // S.rk p.1 ≤ r} =>
        S.basis (Finsupp.single p.val 1)) := by
  apply le_antisymm
  · intro x hx
    rw [S.mem_stageCarrier_iff] at hx
    have hsum : x = ∑ p ∈ (S.basis.symm x).support,
        (S.basis.symm x) p • S.basis (Finsupp.single p 1) := by
      conv_lhs => rw [← S.basis.apply_symm_apply x, ← Finsupp.sum_single (S.basis.symm x)]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨p, hx p hp⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨⟨w, J⟩, hr⟩, rfl⟩
    exact S.basis_single_mem_stageCarrier J hr

/-- The `r`-th stage as a `GComplex.Subcomplex` of `P`. -/
noncomputable def stage (r : Fin (m + 1)) : P.Subcomplex :=
  let hsub := GComplex.Subcomplex.ofHomogeneousSpan P
    (fun p : {p : Σ w : S.W, Finset ↥(S.avail w) // S.rk p.1 ≤ r} =>
      S.basis (Finsupp.single p.val 1))
    (fun p => S.hDeg p.val.1 p.val.2) (fun p => S.qDeg p.val.1 p.val.2)
    (fun p => S.basis_mem_deg p.val.1 p.val.2)
    (by
      rintro ⟨⟨w, J⟩, hr⟩
      rw [← S.stageCarrier_eq_span r, S.mem_stageCarrier_iff]
      by_cases hw : S.rk w = 0
      · intro p hp
        rw [S.d_base w J hw p hp]
        exact Fin.zero_le r
      · have hpos : 0 < S.rk w := Fin.pos_of_ne_zero hw
        intro p hp
        have hdecomp : S.basis.symm (P.d (S.basis (Finsupp.single ⟨w, J⟩ 1))) =
            (S.basis.symm (P.d (S.basis (Finsupp.single ⟨w, J⟩ 1))) -
              incidenceSumD S.inc (Finsupp.single ⟨w, J⟩ 1)) +
            incidenceSumD S.inc (Finsupp.single ⟨w, J⟩ 1) := by abel
        rw [hdecomp] at hp
        rcases mem_support_add_or hp with hlow | hlead
        · exact le_trans (le_of_lt (S.d_triangular w J hpos p hlow)) hr
        · rw [incidenceSumD_single] at hlead
          obtain ⟨t, _, ht⟩ := exists_mem_of_mem_support_sum hlead
          have hpe : p = ⟨w, J.erase t⟩ := by
            by_contra hne
            exact Finsupp.mem_support_iff.1 ht (by simp [hne])
          rw [hpe]
          exact hr)
  { carrier := S.stageCarrier r
    sgn_mem := S.stageCarrier_eq_span r ▸ hsub.sgn_mem
    d_mem := S.stageCarrier_eq_span r ▸ hsub.d_mem
    proj_mem := S.stageCarrier_eq_span r ▸ hsub.proj_mem }

theorem stage_carrier (r : Fin (m + 1)) : (S.stage r).carrier = S.stageCarrier r := rfl

theorem basis_single_mem_stage {r : Fin (m + 1)} (p : Σ w : S.W, Finset ↥(S.avail w))
    (hr : S.rk p.1 ≤ r) :
    S.basis (Finsupp.single p 1) ∈ (S.stage r).carrier :=
  S.basis_single_mem_stageCarrier p.2 hr

/-- The unpadded/pure rank-0 subcomplex `F₀ ≤ P`. -/
noncomputable def baseSubcomplex : P.Subcomplex := S.stage 0

/-- The relative finite filtration `F₀ ≤ F₁ ≤ ... ≤ Fₘ = P`. -/
noncomputable def filtration : GComplex.RelativeFiniteFiltration P S.baseSubcomplex m where
  stage := S.stage
  mono i x hx := by
    rw [stage, S.mem_stageCarrier_iff] at hx ⊢
    exact fun p hp => le_trans (hx p hp) (Fin.castSucc_le_succ i)
  base_eq := rfl
  top_eq := by
    rw [eq_top_iff]
    intro x _
    change x ∈ S.stageCarrier (Fin.last m)
    rw [S.mem_stageCarrier_iff]
    exact fun p _ => Fin.le_last (S.rk p.1)

/-- Each associated graded layer `F_{i+1} / F_i` is a `UnitIncidenceSimplexLayer`. -/
noncomputable def layerUnitIncidence (i : Fin m) :
    UnitIncidenceSimplexLayer (S.filtration.layer i) := by
  let L := S.filtration.layer i
  let Ssub := (S.stage i.castSucc).restrictLe (S.stage i.succ) (S.filtration.mono i)
  let Q := (S.stage i.succ).complex.V ⧸ Ssub.carrier
  let mkV : ∀ (p : Σ w : S.W, Finset ↥(S.avail w)), S.rk p.1 ≤ i.succ →
      (S.stage i.succ).complex.V :=
    fun p hr => (⟨S.basis (Finsupp.single p 1), S.basis_single_mem_stage p hr⟩ :
      ↥(S.stage i.succ).carrier)
  let Wᵢ := {w : S.W // S.rk w = i.succ}
  let availᵢ : Wᵢ → Finset S.T := fun w => S.avail w.val
  let incᵢ : ∀ w : Wᵢ, Incidence ↥(availᵢ w) k := fun w => S.inc w.val
  have havail : ∀ w : Wᵢ, (availᵢ w).Nonempty := fun w => by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have h0 : S.rk w.val = 0 := (S.rk_eq_zero_iff w.val).2 hemp
    rw [w.property] at h0
    exact Fin.succ_ne_zero i h0
  let toLayer : ((Σ w : Wᵢ, Finset ↥(availᵢ w)) →₀ k) →ₗ[k] Q :=
    Finsupp.lsum k fun p =>
      LinearMap.toSpanSingleton k Q (Ssub.carrier.mkQ (mkV ⟨p.1.val, p.2⟩ p.1.property.le))
  let projRaw : (S.stage i.succ).complex.V →ₗ[k] ((Σ w : Wᵢ, Finset ↥(availᵢ w)) →₀ k) :=
    (Finsupp.lsum k fun p : Σ w : S.W, Finset ↥(S.avail w) =>
      if h : S.rk p.1 = i.succ then
        Finsupp.lsingle (⟨⟨p.1, h⟩, p.2⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w))
      else 0) ∘ₗ S.basis.symm.toLinearMap ∘ₗ (S.stage i.succ).carrier.subtype
  have hprojKer : Ssub.carrier ≤ LinearMap.ker projRaw := by
    intro x hx
    rw [LinearMap.mem_ker]
    change (Finsupp.lsum k _) (S.basis.symm x.val) = 0
    have hx' : ∀ p ∈ (S.basis.symm x.val).support, S.rk p.1 ≤ i.castSucc :=
      (S.mem_stageCarrier_iff i.castSucc x.val).1 hx
    rw [← Finsupp.sum_single (S.basis.symm x.val), Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : S.rk p.1 ≠ i.succ := ne_of_lt (lt_of_le_of_lt (hx' p hp) Fin.castSucc_lt_succ)
    simp [hne]
  let fromLayer : Q →ₗ[k] ((Σ w : Wᵢ, Finset ↥(availᵢ w)) →₀ k) :=
    Ssub.carrier.liftQ projRaw hprojKer
  have hleft : fromLayer ∘ₗ toLayer = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p r
    change fromLayer (toLayer (Finsupp.single p r)) = Finsupp.single p r
    have h1 : toLayer (Finsupp.single p r) =
        r • Ssub.carrier.mkQ (mkV ⟨p.1.val, p.2⟩ p.1.property.le) := by
      simp [toLayer]
    rw [h1, map_smul]
    change r • projRaw (mkV ⟨p.1.val, p.2⟩ p.1.property.le) = _
    have h2 : projRaw (mkV ⟨p.1.val, p.2⟩ p.1.property.le) = Finsupp.single p 1 := by
      change (Finsupp.lsum k fun p : Σ w : S.W, Finset ↥(S.avail w) =>
          if h : S.rk p.1 = i.succ then
            Finsupp.lsingle (⟨⟨p.1, h⟩, p.2⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w))
          else 0)
        (S.basis.symm (S.basis (Finsupp.single ⟨p.1.val, p.2⟩ 1))) = Finsupp.single p 1
      rw [S.basis.symm_apply_apply]
      simp [p.1.property]
      rfl
    rw [h2, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hright : toLayer ∘ₗ fromLayer = LinearMap.id := by
    refine LinearMap.ext (Ssub.carrier.mkQ_surjective.forall.2 fun x => ?_)
    let x' : ↥(S.stage i.succ).carrier := x
    have hx : ∀ p ∈ (S.basis.symm x'.val).support, S.rk p.1 ≤ i.succ :=
      (S.mem_stageCarrier_iff i.succ x'.val).1 x'.property
    change toLayer (projRaw x) = Ssub.carrier.mkQ x
    have hxEq : x = ∑ p ∈ (S.basis.symm x'.val).support.attach,
        (S.basis.symm x'.val) p.val • mkV p.val (hx p.val p.property) := by
      have hinj : Function.Injective (S.stage i.succ).incl.f := Subtype.val_injective
      apply hinj
      rw [map_sum]
      change x'.val = _
      conv_lhs =>
        rw [← S.basis.apply_symm_apply x'.val, ← Finsupp.sum_single (S.basis.symm x'.val)]
      rw [Finsupp.sum, map_sum, ← Finset.sum_attach (S.basis.symm x'.val).support]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul]
      change _ = (S.basis.symm x'.val) p.val • S.basis (Finsupp.single p.val 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hprojSum : projRaw x =
        ∑ p ∈ (S.basis.symm x'.val).support.attach,
          if h : S.rk p.val.1 = i.succ then
            Finsupp.single (⟨⟨p.val.1, h⟩, p.val.2⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w))
              ((S.basis.symm x'.val) p.val)
          else 0 := by
      change (Finsupp.lsum k _) (S.basis.symm x'.val) = _
      conv_lhs => rw [← Finsupp.sum_single (S.basis.symm x'.val), Finsupp.sum]
      rw [map_sum, ← Finset.sum_attach (S.basis.symm x'.val).support]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finsupp.lsum_single]
      split_ifs <;> simp
    rw [hprojSum, map_sum]
    conv_rhs => rw [hxEq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · simp [toLayer, map_smul]
    · have hlt : S.rk p.val.1 ≤ i.castSucc :=
        Fin.le_castSucc_iff.2 (lt_of_le_of_ne (hx p.val p.property) h)
      have hmem : mkV p.val (hx p.val p.property) ∈ Ssub.carrier :=
        S.basis_single_mem_stage p.val hlt
      rw [map_zero, map_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero Ssub.carrier).2 hmem, smul_zero]
  let equivQ : ((Σ w : Wᵢ, Finset ↥(availᵢ w)) →₀ k) ≃ₗ[k] Q :=
    LinearEquiv.ofLinearMap toLayer fromLayer hright hleft
  let equiv : ((Σ w : Wᵢ, Finset ↥(availᵢ w)) →₀ k) ≃ₗ[k] L.V := equivQ
  refine
    { W := Wᵢ
      T := S.T
      avail := availᵢ
      avail_nonempty := havail
      inc := incᵢ
      equiv := equiv
      equiv_d := ?_ }
  intro x
  suffices h : L.d ∘ₗ equiv.toLinearMap = equiv.toLinearMap ∘ₗ incidenceSumD incᵢ from
    LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  rintro ⟨⟨w, hw⟩, J⟩ r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hsingle : Finsupp.single (⟨⟨w, hw⟩, J⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w)) r =
      r • Finsupp.single (⟨⟨w, hw⟩, J⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w)) (1 : k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, map_smul, map_smul, map_smul]
  congr 1
  change L.d (toLayer (Finsupp.single ⟨⟨w, hw⟩, J⟩ 1)) =
    toLayer (incidenceSumD incᵢ (Finsupp.single ⟨⟨w, hw⟩, J⟩ 1))
  have heq1 : toLayer (Finsupp.single (⟨⟨w, hw⟩, J⟩ : Σ w : Wᵢ, Finset ↥(availᵢ w)) 1) =
      Ssub.carrier.mkQ (mkV ⟨w, J⟩ hw.le) := by
    simp [toLayer]
  rw [heq1]
  have hdEq : L.d (Ssub.carrier.mkQ (mkV ⟨w, J⟩ hw.le)) =
      Ssub.carrier.mkQ ((S.stage i.succ).complex.d (mkV ⟨w, J⟩ hw.le)) := rfl
  rw [hdEq, incidenceSumD_single, map_sum]
  let wInc : (S.stage i.succ).complex.V :=
    (⟨S.basis (incidenceSumD S.inc (Finsupp.single ⟨w, J⟩ 1)), by
      rw [S.stage_carrier, S.mem_stageCarrier_iff, S.basis.symm_apply_apply]
      intro q hq
      rw [incidenceSumD_single] at hq
      obtain ⟨t, _, ht⟩ := exists_mem_of_mem_support_sum hq
      have hqe : q = ⟨w, J.erase t⟩ := by
        by_contra hne
        exact Finsupp.mem_support_iff.1 ht (by simp [hne])
      rw [hqe, hw]⟩ : ↥(S.stage i.succ).carrier)
  have hsum : ∑ t ∈ J, toLayer (Finsupp.single (⟨⟨w, hw⟩, J.erase t⟩ :
        Σ w : Wᵢ, Finset ↥(availᵢ w)) (((S.inc w).u J t : k) * 1)) =
      Ssub.carrier.mkQ wInc := by
    have hsubEq : wInc =
        ∑ t ∈ J, ((S.inc w).u J t : k) • mkV ⟨w, J.erase t⟩ hw.le := by
      have hinj : Function.Injective (S.stage i.succ).incl.f := Subtype.val_injective
      apply hinj
      rw [map_sum]
      change S.basis (incidenceSumD S.inc (Finsupp.single ⟨w, J⟩ 1)) = _
      rw [incidenceSumD_single, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul]
      change S.basis (Finsupp.single ⟨w, J.erase t⟩ (((S.inc w).u J t : k) * 1)) =
        ((S.inc w).u J t : k) • S.basis (Finsupp.single ⟨w, J.erase t⟩ 1)
      rw [mul_one, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsubEq, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [toLayer, map_smul]
  rw [hsum]
  change (Ssub.carrier.mkQ ((S.stage i.succ).complex.d (mkV ⟨w, J⟩ hw.le)) : Q) =
    Ssub.carrier.mkQ wInc
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change P.d (S.basis (Finsupp.single ⟨w, J⟩ 1)) -
      S.basis (incidenceSumD S.inc (Finsupp.single ⟨w, J⟩ 1)) ∈ S.stageCarrier i.castSucc
  rw [S.mem_stageCarrier_iff, map_sub, S.basis.symm_apply_apply]
  intro q hq
  have hpos : 0 < S.rk w := by rw [hw]; exact Fin.succ_pos i
  have hlt : S.rk q.1 < i.succ := hw ▸ S.d_triangular w J hpos q hq
  exact Fin.le_castSucc_iff.2 hlt

/-- The inclusion of the unpadded/pure rank-0 subcomplex is a quasi-isomorphism. -/
theorem incl_quasiIso : S.baseSubcomplex.incl.QuasiIso :=
  S.filtration.incl_quasiIso fun i => (S.layerUnitIncidence i).acyclic

/-- The quotient by the unpadded/pure rank-0 subcomplex is acyclic. -/
theorem quotient_acyclic : S.baseSubcomplex.quotient.Acyclic :=
  S.filtration.quotient_acyclic fun i => (S.layerUnitIncidence i).acyclic

end TriangularPaddingSystem

end TriangularPadding

/-! ### Part 4: Stage 1 — Adjacent-pair `10`-occurrence resolution complex (X l.4140–4155) -/

section Stage1

/-- The set of `10`-occurrences in a binary word `w : Fin n → Bool`: positions `i` with
`i + 1 < n`, `w i = true` (`1`), and `w (i + 1) = false` (`0`). -/
def occ10 {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    if h : i.val + 1 < n then w i = true ∧ w ⟨i.val + 1, h⟩ = false else False

theorem mem_occ10 {n : ℕ} {w : Fin n → Bool} {i : Fin n} :
    i ∈ occ10 w ↔ ∃ h : i.val + 1 < n, w i = true ∧ w ⟨i.val + 1, h⟩ = false := by
  simp only [occ10, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ => h h'⟩

/-- Extension of `w : Fin n → Bool` to `ℕ → Bool` (by `false` outside `n`). -/
def extWord {n : ℕ} (w : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then w ⟨k, h⟩ else false

/-- Occurrences of `10` cannot be adjacent: `i ∈ occ10 w` and `j ∈ occ10 w` imply `j ≠ i + 1`
(paper X, line 4149, via `not_overlap_occurrence`). -/
theorem not_adj_of_mem_occ10 {n : ℕ} {w : Fin n → Bool} {i j : Fin n}
    (hi : i ∈ occ10 w) (hj : j ∈ occ10 w) : j.val ≠ i.val + 1 := by
  intro heq
  obtain ⟨hi1, hiT, hiF⟩ := mem_occ10.1 hi
  obtain ⟨hj1, hjT, hjF⟩ := mem_occ10.1 hj
  have h1 : extWord w i.val = true := by simp [extWord, i.isLt, hiT]
  have h2 : extWord w (i.val + 1) = false := by simp [extWord, hi1, hiF]
  have h3 : extWord w (i.val + 1) = true := by
    have hjEq : (⟨i.val + 1, hi1⟩ : Fin n) = j := Fin.ext heq.symm
    simp [extWord, hi1, hjEq, hjT]
  have h4 : extWord w (i.val + 2) = false := by
    have hi2 : i.val + 2 < n := by omega
    have hjEq : (⟨i.val + 2, hi2⟩ : Fin n) = ⟨j.val + 1, hj1⟩ := Fin.ext (by dsimp; omega)
    simp [extWord, hi2, hjEq, hjF]
  exact not_overlap_occurrence (extWord w) i.val ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Distinct `10`-occurrences occupy disjoint adjacent pairs `{i, i + 1}` and `{j, j + 1}`. -/
theorem disjoint_pairs_of_mem_occ10 {n : ℕ} {w : Fin n → Bool} {i j : Fin n}
    (hi : i ∈ occ10 w) (hj : j ∈ occ10 w) (hne : i ≠ j) :
    Disjoint ({i.val, i.val + 1} : Finset ℕ) {j.val, j.val + 1} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have hij : j.val ≠ i.val + 1 := not_adj_of_mem_occ10 hi hj
  have hji : i.val ≠ j.val + 1 := not_adj_of_mem_occ10 hj hi
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

/-- A binary word is **pure** (`0* 1*`) if it is weakly increasing (`false ≤ true`). -/
def IsPureWord {n : ℕ} (w : Fin n → Bool) : Prop := Monotone w

/-- A binary word is pure if and only if it has no `10`-occurrences. -/
theorem isPureWord_iff_occ10_empty {n : ℕ} (w : Fin n → Bool) :
    IsPureWord w ↔ occ10 w = ∅ := by
  constructor
  · intro hpure
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨h1, hT, hF⟩ := mem_occ10.1 hi
    have hle : w i ≤ w ⟨i.val + 1, h1⟩ := hpure (show i ≤ ⟨i.val + 1, h1⟩ from Nat.le_succ i.val)
    rw [hT, hF] at hle
    exact absurd hle (by decide)
  · intro hemp a b hab
    have hstep : ∀ k (hk : k + 1 < n), w ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ w ⟨k + 1, hk⟩ := by
      intro k hk
      cases h1 : w ⟨k, Nat.lt_of_succ_lt hk⟩ <;> cases h2 : w ⟨k + 1, hk⟩
      · exact le_rfl
      · decide
      · exfalso
        have hmem : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ∈ occ10 w :=
          mem_occ10.2 ⟨hk, h1, h2⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      · exact le_rfl
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab' : a ≤ b := hab
    clear hab
    induction b with
    | zero =>
      have : a = 0 := Nat.le_zero.1 hab'
      subst this; exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab' with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt)) (hstep b hb)

theorem occ10_nonempty_of_not_pure {n : ℕ} {w : Fin n → Bool} (h : ¬ IsPureWord w) :
    (occ10 w).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro hemp
  exact h ((isPureWord_iff_occ10_empty w).2 hemp)

/-- Replace an adjacent pair at `(i, i + 1)` by swapping its two entries (`10 ↦ 01`). -/
def swapAt {n : ℕ} (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  if h : i.val + 1 < n then w ∘ Equiv.swap i ⟨i.val + 1, h⟩ else w

theorem swapAt_apply_of_lt {n : ℕ} {w : Fin n → Bool} {i : Fin n} (h : i.val + 1 < n) (k : Fin n) :
    swapAt w i k = w (Equiv.swap i ⟨i.val + 1, h⟩ k) := by
  simp [swapAt, h]

/-- Replacing `10` by `01` strictly decreases the word in the lexicographic order
(paper X, line 4147). -/
theorem toLex_swapAt_lt {n : ℕ} {w : Fin n → Bool} {i : Fin n} (hi : i ∈ occ10 w) :
    toLex (swapAt w i) < toLex w := by
  obtain ⟨h1, hT, hF⟩ := mem_occ10.1 hi
  refine ⟨i, fun l hl => ?_, ?_⟩
  · have hli : l ≠ i := ne_of_lt hl
    have hli' : l ≠ ⟨i.val + 1, h1⟩ := fun heq => by
      have : l.val = i.val + 1 := congrArg Fin.val heq
      have : l.val < i.val := hl
      omega
    simp [swapAt, h1, Equiv.swap_apply_of_ne_of_ne hli hli']
  · change swapAt w i i < w i
    rw [swapAt_apply_of_lt h1, Equiv.swap_apply_left, hF, hT]
    decide

/-- Inversion count of a binary word: pairs `a < b` with `w a = true` and `w b = false`. -/
def invCount {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 = true ∧ w p.2 = false).card

theorem invCount_le {n : ℕ} (w : Fin n → Bool) : invCount w ≤ n * n := by
  calc invCount w ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp [Fintype.card_prod]

/-- A binary word is pure if and only if its inversion count is zero. -/
theorem invCount_eq_zero_iff {n : ℕ} (w : Fin n → Bool) : invCount w = 0 ↔ IsPureWord w := by
  rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · cases ha : w a <;> cases hb : w b
      · exact le_rfl
      · decide
      · exfalso; exact h (Finset.mem_univ (a, b)) ⟨hlt, ha, hb⟩
      · exact le_rfl
  · intro hpure p _ ⟨hlt, h1, h2⟩
    have hle := hpure (le_of_lt hlt)
    rw [h1, h2] at hle
    exact absurd hle (by decide)

/-- Swapping a `10`-occurrence decreases the inversion count by exactly `1`. -/
theorem invCount_swapAt {n : ℕ} {w : Fin n → Bool} {i : Fin n} (hi : i ∈ occ10 w) :
    invCount (swapAt w i) + 1 = invCount w := by
  obtain ⟨h1, hT, hF⟩ := mem_occ10.1 hi
  let i' : Fin n := ⟨i.val + 1, h1⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i i'
  have hσ_lt : ∀ {a b : Fin n}, a < b → (a, b) ≠ (i, i') → σ a < σ b := by
    intro a b hab hne
    by_cases ha1 : a = i
    · have hb : b ≠ i' := fun hb => hne (Prod.ext ha1 hb)
      have hbi : b ≠ i := fun h => by rw [ha1, h] at hab; exact lt_irrefl _ hab
      rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hb]
      have habv : i.val < b.val := ha1 ▸ hab
      have hbv : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
      change i.val + 1 < b.val
      omega
    · by_cases ha2 : a = i'
      · have habv : i'.val < b.val := ha2 ▸ hab
        have hb1 : b ≠ i := fun h => by
          have : b.val = i.val := congrArg Fin.val h
          change i.val + 1 < b.val at habv
          omega
        have hb2 : b ≠ i' := fun h => by rw [ha2, h] at hab; exact lt_irrefl _ hab
        rw [ha2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
        change i.val + 1 < b.val at habv
        change i.val < b.val
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
        by_cases hb1 : b = i
        · rw [hb1, Equiv.swap_apply_left]
          have : a.val < i.val := hb1 ▸ hab
          change a.val < i.val + 1
          omega
        · by_cases hb2 : b = i'
          · rw [hb2, Equiv.swap_apply_right]
            have habv : a.val < i'.val := hb2 ▸ hab
            have : a.val ≠ i.val := fun h => ha1 (Fin.ext h)
            change a.val < i.val + 1 at habv
            change a.val < i.val
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
            exact hab
  let S₁ : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ swapAt w i p.1 = true ∧ swapAt w i p.2 = false
  let S₂ : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.1 = true ∧ w p.2 = false
  have hmem : (i, i') ∈ S₂ := by
    simp only [S₂, i', Finset.mem_filter, Finset.mem_univ, true_and, hT, hF, and_true]
    exact Nat.lt_succ_self i.val
  have hbij : S₁.card = (S₂.erase (i, i')).card := by
    refine Finset.card_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        swapAt_apply_of_lt h1] at hp
      obtain ⟨hlt, hp1, hp2⟩ := hp
      have hpne : p ≠ (i, i') := by
        rintro rfl
        have : w i' = true := by simpa [i'] using hp1
        rw [hF] at this
        exact Bool.false_ne_true this
      have hlt' : σ p.1 < σ p.2 := hσ_lt hlt hpne
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · intro heq
        have h1' : σ p.1 = i := congrArg Prod.fst heq
        have h2' : σ p.2 = i' := congrArg Prod.snd heq
        have hp1' : p.1 = i' := by
          have := congrArg σ h1'; simpa [σ] using this
        have hp2' : p.2 = i := by
          have := congrArg σ h2'; simpa [σ] using this
        have : p.1.val < p.2.val := hlt
        rw [hp1', hp2'] at this
        change i.val + 1 < i.val at this
        omega
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt', hp1, hp2⟩
    · intro p₁ _ p₂ _ heq
      have h1' := σ.injective (congrArg Prod.fst heq)
      have h2' := σ.injective (congrArg Prod.snd heq)
      exact Prod.ext h1' h2'
    · intro q hq
      obtain ⟨hne, hqS⟩ := Finset.mem_erase.1 hq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hqS
      obtain ⟨hlt, hq1, hq2⟩ := hqS
      refine ⟨(σ q.1, σ q.2), ?_, Prod.ext (Equiv.swap_apply_self _ _ _)
        (Equiv.swap_apply_self _ _ _)⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, swapAt_apply_of_lt h1]
      refine ⟨hσ_lt hlt hne, ?_, ?_⟩
      · simpa [σ, i'] using hq1
      · simpa [σ, i'] using hq2
  change S₁.card + 1 = S₂.card
  rw [hbij, Finset.card_erase_add_one hmem]

/-- Non-overlapping `10`-occurrences survive `swapAt`. -/
theorem mem_occ10_swapAt_of_ne {n : ℕ} {w : Fin n → Bool} {i j : Fin n}
    (hi : i ∈ occ10 w) (hj : j ∈ occ10 w) (hne : j ≠ i) : j ∈ occ10 (swapAt w i) := by
  obtain ⟨hi1, -, -⟩ := mem_occ10.1 hi
  obtain ⟨hj1, hjT, hjF⟩ := mem_occ10.1 hj
  have hdisj := disjoint_pairs_of_mem_occ10 hi hj hne.symm
  rw [Finset.disjoint_left] at hdisj
  have hjne1 : j ≠ i := hne
  have hjne2 : j ≠ ⟨i.val + 1, hi1⟩ := fun h => by
    have hv : j.val = i.val + 1 := congrArg Fin.val h
    exact hdisj (by simp : i.val + 1 ∈ ({i.val, i.val + 1} : Finset ℕ)) (by simp [hv])
  have hj'ne1 : (⟨j.val + 1, hj1⟩ : Fin n) ≠ i := fun h => by
    have hv : j.val + 1 = i.val := congrArg Fin.val h
    exact hdisj (by simp : i.val ∈ ({i.val, i.val + 1} : Finset ℕ)) (by simp [hv])
  have hj'ne2 : (⟨j.val + 1, hj1⟩ : Fin n) ≠ ⟨i.val + 1, hi1⟩ := fun h =>
    hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  refine mem_occ10.2 ⟨hj1, ?_, ?_⟩
  · rw [swapAt_apply_of_lt hi1, Equiv.swap_apply_of_ne_of_ne hjne1 hjne2, hjT]
  · rw [swapAt_apply_of_lt hi1, Equiv.swap_apply_of_ne_of_ne hj'ne1 hj'ne2, hjF]

/-- Swapping two distinct `10`-occurrences commutes. -/
theorem swapAt_comm {n : ℕ} {w : Fin n → Bool} {i j : Fin n}
    (hi : i ∈ occ10 w) (hj : j ∈ occ10 w) (hne : i ≠ j) :
    swapAt (swapAt w i) j = swapAt (swapAt w j) i := by
  obtain ⟨hi1, -, -⟩ := mem_occ10.1 hi
  obtain ⟨hj1, -, -⟩ := mem_occ10.1 hj
  have hdisj := disjoint_pairs_of_mem_occ10 hi hj hne
  rw [Finset.disjoint_left] at hdisj
  funext k
  rw [swapAt_apply_of_lt hj1, swapAt_apply_of_lt hi1,
    swapAt_apply_of_lt hi1, swapAt_apply_of_lt hj1]
  congr 1
  have hij : i ≠ j := hne
  have hij' : i ≠ ⟨j.val + 1, hj1⟩ := fun h => by
    have hv : i.val = j.val + 1 := congrArg Fin.val h
    exact hdisj (by simp : i.val ∈ ({i.val, i.val + 1} : Finset ℕ)) (by simp [hv])
  have hi'j : (⟨i.val + 1, hi1⟩ : Fin n) ≠ j := fun h => by
    have hv : i.val + 1 = j.val := congrArg Fin.val h
    exact hdisj (by simp : i.val + 1 ∈ ({i.val, i.val + 1} : Finset ℕ)) (by simp [hv])
  have hi'j' : (⟨i.val + 1, hi1⟩ : Fin n) ≠ ⟨j.val + 1, hj1⟩ := fun h =>
    hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
  by_cases h1 : k = i
  · subst h1
    simp [Equiv.swap_apply_of_ne_of_ne hij hij', Equiv.swap_apply_of_ne_of_ne hi'j hi'j']
  · by_cases h2 : k = ⟨i.val + 1, hi1⟩
    · subst h2
      simp [Equiv.swap_apply_of_ne_of_ne hi'j hi'j', Equiv.swap_apply_of_ne_of_ne hij hij']
    · by_cases h3 : k = j
      · subst h3
        simp [Equiv.swap_apply_of_ne_of_ne hij.symm hi'j.symm,
          Equiv.swap_apply_of_ne_of_ne hij'.symm hi'j'.symm]
      · by_cases h4 : k = ⟨j.val + 1, hj1⟩
        · subst h4
          simp [Equiv.swap_apply_of_ne_of_ne hij'.symm hi'j'.symm,
            Equiv.swap_apply_of_ne_of_ne hij.symm hi'j.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

section AdjPairComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- Basis index of the adjacent-pair `10`-occurrence resolution complex: a binary word `w`
together with a subset `J` of its `10`-occurrences. -/
abbrev AdjPairState (n : ℕ) := Σ w : Fin n → Bool, Finset ↥(occ10 w)

/-- Standard simplex sign for deleting `t` from `J : Finset ↥(occ10 w)`. -/
def adjPairSign {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w)) (t : ↥(occ10 w)) : kˣ :=
  (Incidence.std ↥(occ10 w) k).u J t

/-- Image of `J.erase t` inside `occ10 (swapAt w t.val)`. -/
def transportErase {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w)) (t : ↥(occ10 w)) :
    Finset ↥(occ10 (swapAt w t.val)) :=
  (J.erase t).attach.map
    ⟨fun s => ⟨s.val.val, mem_occ10_swapAt_of_ne t.property s.val.property
      (fun h => (Finset.mem_erase.1 s.property).1 (Subtype.ext h))⟩,
      fun _ _ hab => Subtype.ext (Subtype.ext (Subtype.mk.inj hab))⟩

theorem card_transportErase {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w)) (t : ↥(occ10 w)) :
    (transportErase J t).card = (J.erase t).card := by
  simp [transportErase]

theorem mem_transportErase {n : ℕ} {w : Fin n → Bool} {J : Finset ↥(occ10 w)} {t : ↥(occ10 w)}
    {s : ↥(occ10 (swapAt w t.val))} :
    s ∈ transportErase J t ↔ ∃ h : s.val ∈ occ10 w, (⟨s.val, h⟩ : ↥(occ10 w)) ∈ J.erase t := by
  simp only [transportErase, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨⟨u, hu⟩, hmem⟩, heq⟩
    have hsu : u = s.val := Subtype.mk.inj heq
    subst hsu
    exact ⟨hu, hmem⟩
  · rintro ⟨hu, hmem⟩
    exact ⟨⟨⟨s.val, hu⟩, hmem⟩, Subtype.ext rfl⟩

theorem adjPairSign_eq_card_val {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w))
    (t : ↥(occ10 w)) :
    adjPairSign k J t = (-1 : kˣ) ^ (J.filter fun s => s.val < t.val).card := rfl

theorem adjPairSign_transportErase {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w))
    (t s : ↥(occ10 w)) (hne : s ≠ t) :
    adjPairSign k (transportErase J t)
        ⟨s.val, mem_occ10_swapAt_of_ne t.property s.property (fun h => hne (Subtype.ext h))⟩ =
      adjPairSign k (J.erase t) s := by
  simp only [adjPairSign_eq_card_val]
  congr 1
  refine Finset.card_bij
    (fun a ha => ⟨a.val, (mem_transportErase.1 (Finset.mem_filter.1 ha).1).1⟩)
    ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨(mem_transportErase.1 ha1).2, ha2⟩
  · intro _ _ _ _ heq
    exact Subtype.ext (Subtype.mk.inj heq)
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    have hne' : b.val ≠ t.val := fun h => (Finset.mem_erase.1 hb1).1 (Subtype.ext h)
    refine ⟨⟨b.val, mem_occ10_swapAt_of_ne t.property b.property hne'⟩, ?_, Subtype.ext rfl⟩
    exact Finset.mem_filter.2 ⟨mem_transportErase.2 ⟨b.property, hb1⟩, hb2⟩

/-- Leading differential `d₀`: delete one element of `J`, keeping `w` fixed (standard simplex). -/
noncomputable def adjPairD0 : (AdjPairState n →₀ k) →ₗ[k] (AdjPairState n →₀ k) :=
  incidenceSumD (fun w => Incidence.std ↥(occ10 w) k)

/-- Lower-order differential `d₁`: delete `t ∈ J` and replace `10` by `01` at `t` with opposite
sign. -/
noncomputable def adjPairD1 : (AdjPairState n →₀ k) →ₗ[k] (AdjPairState n →₀ k) :=
  Finsupp.lsum k fun p =>
    ∑ t ∈ p.2, (-(adjPairSign k p.2 t : k)) •
      Finsupp.lsingle (⟨swapAt p.1 t.val, transportErase p.2 t⟩ : AdjPairState n)

/-- Full differential `d = d₀ + d₁` of the adjacent-pair resolution complex. -/
noncomputable def adjPairD : (AdjPairState n →₀ k) →ₗ[k] (AdjPairState n →₀ k) :=
  adjPairD0 k n + adjPairD1 k n

theorem adjPairD0_single (w : Fin n → Bool) (J : Finset ↥(occ10 w)) (r : k) :
    adjPairD0 k n (Finsupp.single ⟨w, J⟩ r) =
      ∑ t ∈ J, Finsupp.single (⟨w, J.erase t⟩ : AdjPairState n)
        ((adjPairSign k J t : k) * r) := by
  unfold adjPairD0 adjPairSign
  exact incidenceSumD_single (fun w => Incidence.std ↥(occ10 w) k) w J r

theorem adjPairD1_single (w : Fin n → Bool) (J : Finset ↥(occ10 w)) (r : k) :
    adjPairD1 k n (Finsupp.single ⟨w, J⟩ r) =
      ∑ t ∈ J, Finsupp.single (⟨swapAt w t.val, transportErase J t⟩ : AdjPairState n)
        (-(adjPairSign k J t : k) * r) := by
  simp [adjPairD1, Finsupp.smul_single]

private theorem adjPairD0_comp_d0 : adjPairD0 k n ∘ₗ adjPairD0 k n = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨w, J⟩ r
  have hsingle : (Finsupp.single (⟨w, J⟩ : AdjPairState n) r) =
      Finsupp.lmapDomain k k (Sigma.mk w) (Finsupp.single J r) := by
    simp [Finsupp.lmapDomain_apply]
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hsingle, adjPairD0,
    incidenceSumD_mapDomain, incidenceSumD_mapDomain]
  have hsq := LinearMap.congr_fun (Incidence.std ↥(occ10 w) k).d_comp_d (Finsupp.single J r)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
  rw [hsq, map_zero]

private theorem transportErase_erase_eq {n : ℕ} {w : Fin n → Bool} (J : Finset ↥(occ10 w))
    (t s : ↥(occ10 w)) (hne : s ≠ t) :
    (transportErase J t).erase
        ⟨s.val, mem_occ10_swapAt_of_ne t.property s.property (fun h => hne (Subtype.ext h))⟩ =
      transportErase (J.erase s) t := by
  ext u
  simp only [Finset.mem_erase, mem_transportErase]
  constructor
  · rintro ⟨hu, hmem, hneT, huJ⟩
    exact ⟨hmem, hneT, fun h => hu (Subtype.ext (congrArg (fun x : ↥(occ10 w) => x.val) h)), huJ⟩
  · rintro ⟨hmem, hneT, hneS, huJ⟩
    exact ⟨fun h => hneS (Subtype.ext (congrArg (fun x : ↥(occ10 (swapAt w t.val)) => x.val) h)),
      hmem, hneT, huJ⟩

private theorem adjPairD0_comp_d1_add :
    adjPairD0 k n ∘ₗ adjPairD1 k n + adjPairD1 k n ∘ₗ adjPairD0 k n = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨w, J⟩ r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    adjPairD0_single, adjPairD1_single, map_sum]
  have h1 : ∀ t ∈ J,
      ∑ u ∈ transportErase J t,
          Finsupp.single (⟨swapAt w t.val, (transportErase J t).erase u⟩ : AdjPairState n)
            ((adjPairSign k (transportErase J t) u : k) * (-(adjPairSign k J t : k) * r)) =
      ∑ s ∈ J.erase t,
          Finsupp.single (⟨swapAt w t.val, transportErase (J.erase s) t⟩ : AdjPairState n)
            ((adjPairSign k (J.erase t) s : k) * (-(adjPairSign k J t : k) * r)) := by
    intro t _
    refine Finset.sum_bij (fun u hu => ⟨u.val, (mem_transportErase.1 hu).1⟩) ?_ ?_ ?_ ?_
    · intro u hu; exact (mem_transportErase.1 hu).2
    · intro _ _ _ _ heq; exact Subtype.ext (Subtype.mk.inj heq)
    · intro s hs
      have hne : s ≠ t := (Finset.mem_erase.1 hs).1
      refine ⟨⟨s.val, mem_occ10_swapAt_of_ne t.property s.property (fun h => hne (Subtype.ext h))⟩,
        mem_transportErase.2 ⟨s.property, hs⟩, Subtype.ext rfl⟩
    · intro u hu
      have hmem : (⟨u.val, (mem_transportErase.1 hu).1⟩ : ↥(occ10 w)) ∈ J.erase t :=
        (mem_transportErase.1 hu).2
      have hne : (⟨u.val, (mem_transportErase.1 hu).1⟩ : ↥(occ10 w)) ≠ t :=
        (Finset.mem_erase.1 hmem).1
      have huEq : u = ⟨u.val, mem_occ10_swapAt_of_ne t.property (mem_transportErase.1 hu).1
          (fun h => hne (Subtype.ext h))⟩ := Subtype.ext rfl
      conv_lhs => rw [huEq]
      rw [transportErase_erase_eq J t ⟨u.val, (mem_transportErase.1 hu).1⟩ hne,
        adjPairSign_transportErase k J t ⟨u.val, (mem_transportErase.1 hu).1⟩ hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  rw [show (∑ x ∈ J.sigma fun s => J.erase s,
      Finsupp.single (⟨swapAt w x.2.val, transportErase (J.erase x.1) x.2⟩ : AdjPairState n)
        (-(adjPairSign k (J.erase x.1) x.2 : k) * ((adjPairSign k J x.1 : k) * r))) =
      ∑ x ∈ J.sigma fun t => J.erase t,
        Finsupp.single (⟨swapAt w x.1.val, transportErase (J.erase x.2) x.1⟩ : AdjPairState n)
          (-(adjPairSign k (J.erase x.2) x.1 : k) * ((adjPairSign k J x.2 : k) * r)) by
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨s, t⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
      exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
    · rintro ⟨s₁, t₁⟩ _ ⟨s₂, t₂⟩ _ heq
      simp only [Sigma.mk.injEq, heq_eq_eq] at heq
      exact Sigma.ext heq.2 (heq_of_eq heq.1)
    · rintro ⟨t, s⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
      exact ⟨⟨s, t⟩, ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩, rfl⟩]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨t, s⟩ := x
  simp only [Finset.mem_sigma, Finset.mem_erase] at hx
  rw [← Finsupp.single_add]
  have hanti := (Incidence.std ↥(occ10 w) k).anti J s t hx.2.2 hx.1 hx.2.1
  have hcoeff :
      (adjPairSign k (J.erase t) s : k) * (-(adjPairSign k J t : k) * r) +
        -(adjPairSign k (J.erase s) t : k) * ((adjPairSign k J s : k) * r) =
      -((adjPairSign k J t : k) * (adjPairSign k (J.erase t) s : k) +
        (adjPairSign k J s : k) * (adjPairSign k (J.erase s) t : k)) * r := by ring
  rw [hcoeff, adjPairSign, adjPairSign, adjPairSign, adjPairSign, hanti, neg_zero, zero_mul,
    Finsupp.single_zero]

private theorem adjPairD1_comp_d1 : adjPairD1 k n ∘ₗ adjPairD1 k n = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨w, J⟩ r
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, adjPairD1_single, map_sum]
  rw [Finset.sum_sigma']
  have hbij :
      ∑ x ∈ J.sigma (fun t => transportErase J t),
          Finsupp.single (⟨swapAt (swapAt w x.1.val) x.2.val,
            transportErase (transportErase J x.1) x.2⟩ : AdjPairState n)
            (-(adjPairSign k (transportErase J x.1) x.2 : k) *
              (-(adjPairSign k J x.1 : k) * r)) =
      ∑ y ∈ (J.sigma fun t => J.erase t).attach,
          Finsupp.single (⟨swapAt (swapAt w y.val.1.val) y.val.2.val,
            transportErase (transportErase J y.val.1)
              ⟨y.val.2.val, mem_occ10_swapAt_of_ne y.val.1.property y.val.2.property
                (fun h => (Finset.mem_erase.1 (Finset.mem_sigma.1 y.property).2).1
                  (Subtype.ext h))⟩⟩ : AdjPairState n)
            ((adjPairSign k (J.erase y.val.1) y.val.2 : k) *
              ((adjPairSign k J y.val.1 : k) * r)) := by
    refine Finset.sum_bij
      (fun x hx => ⟨⟨x.1, ⟨x.2.val, (mem_transportErase.1 (Finset.mem_sigma.1 hx).2).1⟩⟩,
        Finset.mem_sigma.2 ⟨(Finset.mem_sigma.1 hx).1,
          (mem_transportErase.1 (Finset.mem_sigma.1 hx).2).2⟩⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · rintro ⟨t₁, u₁⟩ _ ⟨t₂, u₂⟩ _ heq
      have hsig := Subtype.mk.inj heq
      have ht : t₁ = t₂ := congrArg Sigma.fst hsig
      subst ht
      have hu : u₁.val = u₂.val :=
        congrArg (fun p : ↥(occ10 w) => p.val) (eq_of_heq (Sigma.mk.inj hsig).2)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu))
    · rintro ⟨⟨t, s⟩, hy⟩ _
      have hmem := Finset.mem_sigma.1 hy
      have hne : s ≠ t := (Finset.mem_erase.1 hmem.2).1
      refine ⟨⟨t, ⟨s.val, mem_occ10_swapAt_of_ne t.property s.property
          (fun h => hne (Subtype.ext h))⟩⟩,
        Finset.mem_sigma.2 ⟨hmem.1, mem_transportErase.2 ⟨s.property, hmem.2⟩⟩, ?_⟩
      apply Subtype.ext
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl))
    · rintro ⟨t, u⟩ hx
      have hmem := Finset.mem_sigma.1 hx
      have hu1 := (mem_transportErase.1 hmem.2).1
      have hu2 := (mem_transportErase.1 hmem.2).2
      have hne : (⟨u.val, hu1⟩ : ↥(occ10 w)) ≠ t := (Finset.mem_erase.1 hu2).1
      have huEq : u = ⟨u.val, mem_occ10_swapAt_of_ne t.property hu1
          (fun h => hne (Subtype.ext h))⟩ := Subtype.ext rfl
      conv_lhs => rw [huEq]
      rw [adjPairSign_transportErase k J t ⟨u.val, hu1⟩ hne]
      congr 1
      ring
  rw [hbij]
  let inv : (y : {p // p ∈ J.sigma fun t => J.erase t}) →
      y ∈ (J.sigma fun t => J.erase t).attach →
      {p // p ∈ J.sigma fun t => J.erase t} :=
    fun y _ => ⟨⟨y.val.2, y.val.1⟩, by
      have h := Finset.mem_sigma.1 y.property
      have he := Finset.mem_erase.1 h.2
      exact Finset.mem_sigma.2 ⟨he.2, Finset.mem_erase.2 ⟨Ne.symm he.1, h.1⟩⟩⟩
  apply Finset.sum_involution inv
  · rintro ⟨⟨t, s⟩, hy⟩ _
    have hx := Finset.mem_sigma.1 hy
    have hse := Finset.mem_erase.1 hx.2
    have hst : s.val ≠ t.val := fun h => hse.1 (Subtype.ext h)
    have hswap : swapAt (swapAt w t.val) s.val = swapAt (swapAt w s.val) t.val :=
      swapAt_comm t.property s.property hst.symm
    have hstateEq :
        (⟨swapAt (swapAt w s.val) t.val,
          transportErase (transportErase J s)
            ⟨t.val, mem_occ10_swapAt_of_ne s.property t.property hst.symm⟩⟩ : AdjPairState n) =
        ⟨swapAt (swapAt w t.val) s.val,
          transportErase (transportErase J t)
            ⟨s.val, mem_occ10_swapAt_of_ne t.property s.property hst⟩⟩ := by
      refine Sigma.ext hswap.symm ?_
      have hrec : ∀ {w₁ w₂ : Fin n → Bool} (heq : w₁ = w₂)
          (A : Finset ↥(occ10 w₁)) (B : Finset ↥(occ10 w₂)),
          (∀ u (hu₁ : u ∈ occ10 w₁) (hu₂ : u ∈ occ10 w₂),
            (⟨u, hu₁⟩ : ↥(occ10 w₁)) ∈ A ↔ (⟨u, hu₂⟩ : ↥(occ10 w₂)) ∈ B) →
          HEq A B := by
        intro w₁ w₂ heq A B hiff
        subst heq
        exact heq_of_eq (by ext ⟨u, hu⟩; exact hiff u hu hu)
      refine hrec hswap.symm _ _ fun u hu₁ hu₂ => ?_
      simp only [mem_transportErase, Finset.mem_erase]
      constructor
      · rintro ⟨_, hneT, hu2, hneS, huJ⟩
        refine ⟨mem_occ10_swapAt_of_ne t.property hu2 (fun h => hneT (Subtype.ext h)),
          fun h => hneS (Subtype.ext (congrArg (fun x : ↥(occ10 (swapAt w t.val)) => x.val) h)),
          hu2, fun h => hneT (Subtype.ext (congrArg (fun x : ↥(occ10 w) => x.val) h)), huJ⟩
      · rintro ⟨_, hneS, hu2, hneT, huJ⟩
        refine ⟨mem_occ10_swapAt_of_ne s.property hu2 (fun h => hneS (Subtype.ext h)),
          fun h => hneT (Subtype.ext (congrArg (fun x : ↥(occ10 (swapAt w s.val)) => x.val) h)),
          hu2, fun h => hneS (Subtype.ext (congrArg (fun x : ↥(occ10 w) => x.val) h)), huJ⟩
    dsimp only [inv]
    rw [hstateEq, ← Finsupp.single_add]
    have hanti := (Incidence.std ↥(occ10 w) k).anti J s t hse.2 hx.1 hse.1
    have hcoeff :
        (adjPairSign k (J.erase t) s : k) * ((adjPairSign k J t : k) * r) +
          (adjPairSign k (J.erase s) t : k) * ((adjPairSign k J s : k) * r) =
        ((adjPairSign k J t : k) * (adjPairSign k (J.erase t) s : k) +
          (adjPairSign k J s : k) * (adjPairSign k (J.erase s) t : k)) * r := by ring
    rw [hcoeff, adjPairSign, adjPairSign, adjPairSign, adjPairSign, hanti, zero_mul,
      Finsupp.single_zero]
  · rintro ⟨⟨t, s⟩, hy⟩ _ _ heq
    have hx := Finset.mem_sigma.1 hy
    have hse := Finset.mem_erase.1 hx.2
    dsimp only [inv] at heq
    have hsig := Subtype.mk.inj heq
    exact hse.1 (congrArg Sigma.fst hsig)
  · rintro ⟨⟨t, s⟩, hy⟩ _
    rfl
  · rintro ⟨⟨t, s⟩, hy⟩ _
    exact Finset.mem_attach _ _

/-- The full adjacent-pair differential squares to zero: `(d₀ + d₁)² = 0`. -/
theorem adjPairD_comp_d : adjPairD k n ∘ₗ adjPairD k n = 0 := by
  have h1 : adjPairD k n ∘ₗ adjPairD k n =
      (adjPairD0 k n ∘ₗ adjPairD0 k n) +
      (adjPairD0 k n ∘ₗ adjPairD1 k n + adjPairD1 k n ∘ₗ adjPairD0 k n) +
      (adjPairD1 k n ∘ₗ adjPairD1 k n) := by
    ext x
    simp [adjPairD, add_assoc, add_left_comm, add_comm]
  rw [h1, adjPairD0_comp_d0, adjPairD0_comp_d1_add, adjPairD1_comp_d1, add_zero, add_zero]

/-- **The adjacent-pair `10`-occurrence resolution complex** (paper X, lines 4140–4155),
with `(w, J)` in homological degree `-|J|` and differential `d = d₀ + d₁`. -/
noncomputable def adjPairComplex : GComplex k :=
  freeGComplex (fun p : AdjPairState n => -(p.2.card : ℤ)) (fun _ => 0)
    (adjPairD k n) (adjPairD_comp_d k n)
    (by
      intro ⟨w, J⟩ q hq
      have hsum : adjPairD k n (Finsupp.single ⟨w, J⟩ 1) =
          adjPairD0 k n (Finsupp.single ⟨w, J⟩ 1) + adjPairD1 k n (Finsupp.single ⟨w, J⟩ 1) := rfl
      rw [hsum] at hq
      rcases mem_support_add_or hq with h0 | h1
      · rw [adjPairD0_single] at h0
        obtain ⟨t, htJ, ht⟩ := exists_mem_of_mem_support_sum h0
        have hqe : q = ⟨w, J.erase t⟩ := by
          by_contra hne
          exact Finsupp.mem_support_iff.1 ht (by simp [hne])
        subst hqe
        have hcard : (J.erase t).card + 1 = J.card := Finset.card_erase_add_one htJ
        dsimp only
        exact ⟨by omega, rfl⟩
      · rw [adjPairD1_single] at h1
        obtain ⟨t, htJ, ht⟩ := exists_mem_of_mem_support_sum h1
        have hqe : q = ⟨swapAt w t.val, transportErase J t⟩ := by
          by_contra hne
          exact Finsupp.mem_support_iff.1 ht (by simp [hne])
        subst hqe
        have hcard : (transportErase J t).card + 1 = J.card := by
          rw [card_transportErase]
          exact Finset.card_erase_add_one htJ
        dsimp only
        exact ⟨by omega, rfl⟩)

/-- The inversion-count triangular padding system on `adjPairComplex k n`. -/
noncomputable def adjPairPaddingSystem :
    TriangularPaddingSystem (adjPairComplex k n) (n * n) where
  W := Fin n → Bool
  T := Fin n
  avail := occ10
  inc w := Incidence.std ↥(occ10 w) k
  rk w := ⟨invCount w, Nat.lt_succ_of_le (invCount_le w)⟩
  rk_eq_zero_iff w := by
    rw [Fin.ext_iff, Fin.val_zero, invCount_eq_zero_iff, isPureWord_iff_occ10_empty]
  basis := LinearEquiv.refl k _
  hDeg _ J := -(J.card : ℤ)
  qDeg _ _ := 0
  basis_mem_deg w J := Finsupp.single_mem_supported k _ ⟨rfl, rfl⟩
  d_base w J hw p hp := by
    have hemp : occ10 w = ∅ := by
      rw [← isPureWord_iff_occ10_empty, ← invCount_eq_zero_iff]
      exact congrArg Fin.val hw
    have hJ : J = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t _
      exact Finset.notMem_empty t.val (hemp ▸ t.property)
    subst hJ
    have hd0 : adjPairD k n (Finsupp.single ⟨w, ∅⟩ 1) = 0 := by
      change adjPairD0 k n (Finsupp.single ⟨w, ∅⟩ 1) + adjPairD1 k n (Finsupp.single ⟨w, ∅⟩ 1) = 0
      rw [adjPairD0_single, adjPairD1_single, Finset.sum_empty, Finset.sum_empty, add_zero]
    change p ∈ (adjPairD k n (Finsupp.single ⟨w, ∅⟩ 1)).support at hp
    rw [hd0, Finsupp.support_zero] at hp
    exact absurd hp (Finset.notMem_empty p)
  d_triangular w J _ p hp := by
    have hsub : adjPairD k n (Finsupp.single ⟨w, J⟩ 1) -
        incidenceSumD (fun w => Incidence.std ↥(occ10 w) k) (Finsupp.single ⟨w, J⟩ 1) =
        adjPairD1 k n (Finsupp.single ⟨w, J⟩ 1) := by
      change (adjPairD0 k n (Finsupp.single ⟨w, J⟩ 1) + adjPairD1 k n (Finsupp.single ⟨w, J⟩ 1)) -
        adjPairD0 k n (Finsupp.single ⟨w, J⟩ 1) = adjPairD1 k n (Finsupp.single ⟨w, J⟩ 1)
      abel
    change p ∈ (adjPairD k n (Finsupp.single ⟨w, J⟩ 1) -
      incidenceSumD (fun w => Incidence.std ↥(occ10 w) k) (Finsupp.single ⟨w, J⟩ 1)).support at hp
    rw [hsub, adjPairD1_single] at hp
    obtain ⟨t, _, ht⟩ := exists_mem_of_mem_support_sum hp
    have hpe : p = ⟨swapAt w t.val, transportErase J t⟩ := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 ht (by simp [hne])
    subst hpe
    change invCount (swapAt w t.val) < invCount w
    have := invCount_swapAt t.property
    omega

/-- The pure-word (`0* 1*`) subcomplex of `adjPairComplex k n`. -/
noncomputable def pureWordSubcomplex : (adjPairComplex k n).Subcomplex :=
  (adjPairPaddingSystem k n).baseSubcomplex

/-- **Stage 1 acyclicity (X l.4148–4155)**: the non-pure quotient of the adjacent-pair complex is
acyclic. -/
theorem pureWordSubcomplex_quotient_acyclic :
    (pureWordSubcomplex k n).quotient.Acyclic :=
  (adjPairPaddingSystem k n).quotient_acyclic

/-- **Stage 1 quasi-isomorphism (X l.4148–4155)**: the inclusion of the pure-word subcomplex into
the adjacent-pair complex is a quasi-isomorphism. -/
theorem pureWordSubcomplex_incl_quasiIso :
    (pureWordSubcomplex k n).incl.QuasiIso :=
  (adjPairPaddingSystem k n).incl_quasiIso

end AdjPairComplex

end Stage1

/-! ### Part 5: Stage 2 — Short-arc padding and Proposition 7.2(1) transfer (X l.4160–4201) -/

section Stage2

/-- Short arcs in a matching (involution) `m : Fin n → Fin n`: positions `i` with `i + 1 < n`
such that `m` pairs `i` with `i + 1`. -/
def shortArcs {n : ℕ} (m : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => if h : i.val + 1 < n then m i = ⟨i.val + 1, h⟩ else False

theorem mem_shortArcs {n : ℕ} {m : Fin n → Fin n} {i : Fin n} :
    i ∈ shortArcs m ↔ ∃ h : i.val + 1 < n, m i = ⟨i.val + 1, h⟩ := by
  simp only [shortArcs, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · exact ⟨False.elim, fun ⟨h', _⟩ => h h'⟩

/-- Overlapping adjacent pairs cannot both be short arcs in an involution matching
(paper X, lines 4188–4189, via `eq_of_overlap_arcs`). -/
theorem not_adj_of_mem_shortArcs {n : ℕ} {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x)
    {i j : Fin n} (hi : i ∈ shortArcs m) (hj : j ∈ shortArcs m) : j.val ≠ i.val + 1 := by
  intro heq
  obtain ⟨hi1, hmi⟩ := mem_shortArcs.1 hi
  obtain ⟨hj1, hmj⟩ := mem_shortArcs.1 hj
  have hjEq : (⟨i.val + 1, hi1⟩ : Fin n) = j := Fin.ext heq.symm
  rw [hjEq] at hmi
  have hli : (⟨j.val + 1, hj1⟩ : Fin n) = i := eq_of_overlap_arcs m hm hmi hmj
  have : j.val + 1 = i.val := congrArg Fin.val hli
  omega

/-- Distinct short arcs of a matching occupy pairwise disjoint adjacent pairs `{i, i + 1}` and
`{j, j + 1}`, so any subset of them can be erased simultaneously. -/
theorem disjoint_pairs_of_mem_shortArcs {n : ℕ} {m : Fin n → Fin n} (hm : ∀ x, m (m x) = x)
    {i j : Fin n} (hi : i ∈ shortArcs m) (hj : j ∈ shortArcs m) (hne : i ≠ j) :
    Disjoint ({i.val, i.val + 1} : Finset ℕ) {j.val, j.val + 1} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have hij : j.val ≠ i.val + 1 := not_adj_of_mem_shortArcs hm hi hj
  have hji : i.val ≠ j.val + 1 := not_adj_of_mem_shortArcs hm hj hi
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

/-- **Two-stage padding model from powers to pure labels** (paper X, lines 4137–4201).

A complex `X` (a Hom complex between pure labels) is compared via an intermediate padded complex
`P` to a power-level cut complex `C` satisfying the degree support bounds `h ≤ 0` and `δ ≥ 0`:
* `P` carries a relative finite filtration over a subcomplex `S` whose associated graded layers are
  nonempty unit-incidence augmented simplices (`UnitIncidenceSimplexLayer`), contracting the
  padding/adjacent-pair part to yield `S.complex ≃_qi P`;
* `pureCompare : X.QuasiIsomorphic S.complex` and `powerCompare : P.QuasiIsomorphic C` connect the
  two endpoints (e.g. from Stage 1 adjacent-pair contraction and Stage 2 padding contraction). -/
structure PureLabelPaddingModel {k : Type} [Field k] (X : GComplex k) where
  /-- The intermediate padded/resolved complex. -/
  P : GComplex k
  /-- The unpadded/pure subcomplex of `P`. -/
  S : P.Subcomplex
  /-- Number of padding filtration steps above `S`. -/
  steps : ℕ
  /-- Finite filtration of `P` over `S`. -/
  filt : GComplex.RelativeFiniteFiltration P S steps
  /-- Each filtration quotient is a direct sum of nonempty unit-incidence augmented simplices. -/
  layers : ∀ i : Fin steps, UnitIncidenceSimplexLayer (filt.layer i)
  /-- Comparison between `X` and the unpadded/pure subcomplex `S`. -/
  pureCompare : X.QuasiIsomorphic S.complex
  /-- The power-level cut complex. -/
  C : GComplex k
  /-- Comparison between `P` and the power-level cut complex `C`. -/
  powerCompare : P.QuasiIsomorphic C
  /-- Power-level homological support bound `h ≤ 0`. -/
  deg_h : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥
  /-- Power-level diagonal support bound `δ = h + q ≥ 0`. -/
  deg_delta : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥

namespace PureLabelPaddingModel

variable {k : Type} [Field k] {X : GComplex k} (M : PureLabelPaddingModel X)

/-- The padding quotient `P / S` is acyclic. -/
theorem quotient_acyclic : M.S.quotient.Acyclic :=
  M.filt.quotient_acyclic fun i => (M.layers i).acyclic

/-- The inclusion `S ↪ P` is a quasi-isomorphism. -/
theorem incl_quasiIso : M.S.incl.QuasiIso :=
  M.filt.incl_quasiIso fun i => (M.layers i).acyclic

/-- Combining the filtration contraction with the endpoint comparisons gives `X ≃_qi C`. -/
theorem quasiIsomorphic : X.QuasiIsomorphic M.C :=
  M.pureCompare.trans ((GComplex.QuasiIsomorphic.of_hom M.incl_quasiIso).trans M.powerCompare)

/-- Package a `PureLabelPaddingModel` directly as an `AnnularCutModel X`. -/
def toAnnularCutModel : AnnularCutModel X where
  C := M.C
  quasiIso := M.quasiIsomorphic
  deg_h := M.deg_h
  deg_delta := M.deg_delta

include M in
/-- **Proposition 7.2(1) transfer**: Hom between pure labels is supported in `h ≤ 0`. -/
theorem cohHLE : X.CohHLE 0 :=
  M.toAnnularCutModel.cohHLE

include M in
/-- **Proposition 7.2(1) transfer**: Hom between pure labels is supported in `δ ≥ 0`. -/
theorem cohGE : X.CohGE 0 :=
  M.toAnnularCutModel.cohGE

/-- **Proposition 7.2(1) transfer**: on `δ = 0`, cohomology is concentrated at `(0, 0)`, given
the Brundan–Stroppel bound on the power-level cut complex `C`. -/
theorem Hdeg_eq_bot (hBS : M.C.BrundanStroppelBound) {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    X.Hdeg h q = ⊥ :=
  M.toAnnularCutModel.Hdeg_eq_bot hBS hq hh

/-- **Proposition 7.2(1) transfer**: the bidegree `(0, 0)` cohomology has the same rank as the
`(0, 0)` chain space of the power-level cut complex `C`. -/
theorem finrank_Hdeg_zero :
    Module.finrank k ↥(X.Hdeg 0 0) = Module.finrank k ↥(M.C.deg 0 0) :=
  M.toAnnularCutModel.finrank_Hdeg_zero

/-- Build a `PureLabelPaddingModel` directly from a `TriangularPaddingSystem` on `P`. -/
noncomputable def ofTriangular {P C : GComplex k} {m : ℕ} (T : TriangularPaddingSystem P m)
    (hPure : X.QuasiIsomorphic T.baseSubcomplex.complex)
    (hPow : P.QuasiIsomorphic C)
    (degH : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (degDelta : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) : PureLabelPaddingModel X where
  P := P
  S := T.baseSubcomplex
  steps := m
  filt := T.filtration
  layers := T.layerUnitIncidence
  pureCompare := hPure
  C := C
  powerCompare := hPow
  deg_h := degH
  deg_delta := degDelta

end PureLabelPaddingModel

/-- Dual quotient-padding transfer: if a padded subcomplex `K ≤ P` admits a finite subcomplex
filtration with nonempty `UnitIncidenceSimplexLayer`s, then `K` is acyclic and `P → P / K` is a
quasi-isomorphism, yielding an `AnnularCutModel X` whenever `X ≃_qi P` and `P / K ≃_qi C`. -/
def annularCutModelOfQuotientPadding {k : Type} [Field k] {X P C : GComplex k}
    (K : P.Subcomplex) {m : ℕ} (F : GComplex.FiniteSubcomplexFiltration K.complex m)
    (hL : ∀ i : Fin m, UnitIncidenceSimplexLayer (F.layer i))
    (hXP : X.QuasiIsomorphic P) (hKC : K.quotient.QuasiIsomorphic C)
    (degH : ∀ h q : ℤ, 0 < h → C.deg h q = ⊥)
    (degDelta : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥) : AnnularCutModel X where
  C := C
  quasiIso :=
    have hK : K.complex.Acyclic := F.acyclic_of_layers fun i => (hL i).acyclic
    have hq : P.QuasiIsomorphic K.quotient :=
      GComplex.QuasiIsomorphic.of_hom (K.quotientMap_quasiIso_of_acyclic hK)
    hXP.trans (hq.trans hKC)
  deg_h := degH
  deg_delta := degDelta

end Stage2

end PlanarHom

end ExoticS4
