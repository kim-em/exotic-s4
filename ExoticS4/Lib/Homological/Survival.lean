/-
The abstract survival lemma behind Theorem 13.1 of paper X (l.8132-8155): strict changes of
algebra, sign sectors, and injectivity of the length-zero pairing.
-/
module

public import ExoticS4.Lib.Homological.DGCat.RelativeBarEdge
public import ExoticS4.Lib.Homological.DGCat.ConeComposition

/-!
# Survival under a strict change of algebra, sector by sector

This file isolates the homological algebra of the proof of Theorem 13.1 of paper X
(X l.8137-8155) from the geometry.

* `DGCat.survival_of_strict` is the argument of the "upper path in sector `χ`"
  (X l.8145-8152): along a strict functor `F : C → D`, if a left `D`-module `L` and the cofibre
  of its unit have relative bound zero over `C`, then `L` has relative bound zero over `D` and
  pairing with the unit is injective on `H_δ^0` of every nonnegative right `D`-module.
* `DGCat.SectorSplitting` records a splitting of an algebra and of a pair of modules into two
  sign sectors (X l.8039-8094, "Splitting off the signs").
* `DGCat.sector_survival` is the whole proof of Theorem 13.1 after the lower path: strictness
  is required only sector by sector, the conclusion is nonnegativity of `M ⊗^L L` and
  injectivity of the pairing on the positive sector.

The review `blueprint/astra-skeleton-review.md` (items 2, 3) shows that the earlier form of the
interface was unsound: it allowed several objects without coverage, and it asked for strictness
of the unprojected map. Here every functor along which a bound is transported is surjective on
objects, and strictness is a hypothesis on the sector projections only.

## Status of the proofs

The survival theorems use the proved relative bound transfer (III.1),
the relative edge injection (H.6), and the pairing lemma (H.5).
Restriction of bounds and pointed cones (H.7) and strict composition (H.8) use the
tested cofiber bounds. Sector splitting (H.9) and sector restriction (H.11)
remain admitted.

All statements are over a field: over a general commutative ring the bar construction with
underived tensor products over `k` is not invariant under quasi-isomorphism (review item 12).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct GComplex

namespace DGCat

variable {k : Type} [Field k] {C D E : DGCat k}

/-- Transport of an element of a left module along an equality of objects. -/
def LeftModule.elemAt (L : C.LeftModule) {c c' : C.Obj} (h : c' = c) (x : (L.obj c).V) :
    (L.obj c').V :=
  h ▸ x

theorem LeftModule.elemAt_closed (L : C.LeftModule) {c c' : C.Obj} (h : c' = c)
    {x : (L.obj c).V} (hx : (L.obj c).d x = 0) : (L.obj c').d (L.elemAt h x) = 0 := by
  subst h
  exact hx

theorem LeftModule.elemAt_deg (L : C.LeftModule) {c c' : C.Obj} (h : c' = c)
    {x : (L.obj c).V} {p q : ℤ} (hx : x ∈ (L.obj c).deg p q) :
    L.elemAt h x ∈ (L.obj c').deg p q := by
  subst h
  exact hx

/-! ### Restriction and composition (H.7–H.8) -/

/-- **Node H.7: restriction along a strict functor preserves relative bounds** (X l.8138-8139:
"Induction along the strict map to `R̂₃` preserves the bound"). Stated for a module that is
itself restricted along a second functor `G`, so that no equation between restrictions is
needed; `G` is arbitrary.

Proof: for a right `C`-module `T` in `δ ≥ 0`, `T ⊗^L_C F^*L' ≃ (T ⊗^L_C D) ⊗^L_D L'`. The
induced module `T ⊗^L_C D` at `F a` is an extension of `T ⊗^L_C leftCofiber F a`, in `δ ≥ 1`,
by `T a`; so it is in `δ ≥ 0` at every object, since `F` is surjective on objects. -/
theorem LeftModule.HasRelativeBound.restrict_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (G : DGFunctor D E)
    {L : E.LeftModule} {d : ℤ} (hL : (G.restrictLeft L).HasRelativeBound d) :
    ((F.comp G).restrictLeft L).HasRelativeBound d :=
  hL.restrictCompositeAlongStrict F hsurj hF G

/-- **Node H.7, cofibre of the unit** (X l.8138-8141: induction "is an isomorphism on `H_δ^0`
(both `H_δ^{-1}`, `H_δ^0` vanish on the tested cofiber)").

Proof: `Hom_C(a, -) → F^* Hom_D(F a, -) → F^* L'` gives a triangle
`leftCofiber F a → cone_C → F^* cone_D`; the first has relative bound one and the last has
relative bound zero by `HasRelativeBound.restrict_of_strict`. -/
theorem LeftModule.cone_ofElement_restrict_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) (G : DGFunctor D E)
    (L : E.LeftModule) (a : C.Obj)
    (x : ((G.restrictLeft L).obj (F.obj a)).V) (hx : ((G.restrictLeft L).obj (F.obj a)).d x = 0)
    (hdeg : x ∈ ((G.restrictLeft L).obj (F.obj a)).deg 0 0)
    (h : (LeftModule.cone
      ((G.restrictLeft L).ofElement (F.obj a) x hx hdeg)).HasRelativeBound 0) :
    (LeftModule.cone
      (((F.comp G).restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0 := by
  let g := (G.restrictLeft L).ofElement (F.obj a) x hx hdeg
  let u := (F.restrictLeft (G.restrictLeft L)).ofElement a x hx hdeg
  have hf : (F.leftCofiber a).HasRelativeBound 0 :=
    fun T hT n hn => (hF a).1 T hT n (by omega)
  have hg := LeftModule.HasRelativeBound.restrictCone F g (h.restrictAlongStrict F hsurj hF)
  have hu := LeftModule.HasRelativeBound.cone_comp (F.yonedaMap a) (F.restrictLeftMap g) u
    (fun _ _ => rfl) hf hg
  let v : (LeftModule.cone u).Hom
      (LeftModule.cone (((F.comp G).restrictLeft L).ofElement a x hx hdeg)) :=
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
  exact (LeftModule.HasRelativeBound.of_quasiIso v
    (fun c => (v.app c).quasiIso_of_bijective Function.bijective_id) 0).mp hu

/-- **Node H.8: strict functors compose** (X l.8017-8018: "The arrows `F₁ → F₂ → R` are
composites of the following strict changes").

Proof: `cofib(C → E)` is an extension of `cofib(D → E)` restricted to `C` by `cofib(C → D)`,
and restriction along the strict `F` preserves the bound one (as in `restrict_of_strict`). -/
theorem DGFunctor.IsStrict.comp {F : DGFunctor C D} {G : DGFunctor D E} (hF : F.IsStrict)
    (hsurj : Function.Surjective F.obj) (hG : G.IsStrict) : (F.comp G).IsStrict := by
  intro a
  constructor
  · let g := G.yonedaMap (F.obj a)
    let u : (C.yoneda a).Hom (F.restrictLeft (G.restrictLeft (E.yoneda (G.obj (F.obj a))))) :=
      ⟨fun b => (F.comp G).map a b, fun b c f x => ((F.comp G).yonedaMap a).natural b c f x⟩
    have hg := LeftModule.HasRelativeBound.restrictCone F g
      ((hG (F.obj a)).1.restrictAlongStrict F hsurj hF)
    have hu := LeftModule.HasRelativeBound.cone_comp (F.yonedaMap a) (F.restrictLeftMap g) u
      (fun _ _ => rfl) (hF a).1 hg
    let v : (LeftModule.cone u).Hom ((F.comp G).leftCofiber a) :=
      ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
    exact (LeftModule.HasRelativeBound.of_quasiIso v
      (fun c => (v.app c).quasiIso_of_bijective Function.bijective_id) 1).mp hu
  · let g := G.coyonedaMap (F.obj a)
    let u : (C.coyoneda a).Hom (F.restrictRight (G.restrictRight (E.coyoneda (G.obj (F.obj a))))) :=
      ⟨fun b => (F.comp G).map b a, fun c b f x => ((F.comp G).coyonedaMap a).natural c b f x⟩
    have hg := RightModule.HasRelativeBound.restrictCone F g
      ((hG (F.obj a)).2.restrict_of_strict F hsurj hF)
    have hu := RightModule.HasRelativeBound.cone_comp (F.coyonedaMap a) (F.restrictRightMap g) u
      (fun _ _ => rfl) (hF a).2 hg
    let v : (RightModule.cone u).Hom ((F.comp G).rightCofiber a) :=
      ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
    exact fun T hT => CohGE.of_surjective _ (barMapRight_quasiIso v T
      (fun c => (v.app c).quasiIso_of_bijective Function.bijective_id)).2 (hu T hT)

/-- **Node H.8: a quasi-equivalence is strict.** Its cofibres are objectwise acyclic, and over
a field the bar construction with an objectwise acyclic module on either side is acyclic. -/
theorem DGFunctor.IsStrict.of_isQuasiFullyFaithful {F : DGFunctor C D}
    (hF : F.IsQuasiFullyFaithful) : F.IsStrict := fun a =>
  ⟨fun M _ => (barTensor_acyclic M _ fun b => (F.map a b).acyclic_cone (hF a b)).cohGE 1,
    fun L _ => (barTensor_acyclic_right _ L fun b => (F.map b a).acyclic_cone (hF b a)).cohGE 1⟩

/-! ### The survival lemma in one sector -/

/-- The pairing with a fixed element is the length-zero pairing. -/
theorem barPairWith_f (M : C.RightModule) (L : C.LeftModule) (c : C.Obj) (x : (L.obj c).V)
    (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0) (m : (M.obj c).V) :
    (barPairWith M L c x hx hdeg).f m = (barPair M L c).f (m ⊗ₜ x) :=
  rfl

/-- **The survival lemma** (X l.8145-8152, the upper path in one sector). Let `F : C → D` be
strict and surjective on objects. Let `L` be a left `D`-module with a closed element `x` of
bidegree `(0, 0)` at `F a`, such that over `C` both `L` and the cofibre of
`Hom_C(a, -) → L`, `f ↦ f • x`, have relative bound zero. Then `L` has relative bound zero over
`D`, and for every right `D`-module `M` in `δ ≥ 0` the pairing `ξ ↦ ξ ⊗ x` is injective on
`H_δ^0 M(F a)`. -/
theorem survival_of_strict (F : DGFunctor C D) (hsurj : Function.Surjective F.obj)
    (hF : F.IsStrict) (L : D.LeftModule) (a : C.Obj) (x : (L.obj (F.obj a)).V)
    (hx : (L.obj (F.obj a)).d x = 0) (hdeg : x ∈ (L.obj (F.obj a)).deg 0 0)
    (hL : (F.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((F.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0) :
    L.HasRelativeBound 0 ∧
      ∀ M : D.RightModule, M.CohGE 0 → ∀ ξ ∈ (M.obj (F.obj a)).Hδ 0,
        (barPairWith M L (F.obj a) x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  refine ⟨LeftModule.hasRelativeBound_of_strict F hsurj hF L 0 hL, fun M hM ξ hξ h0 => ?_⟩
  obtain ⟨Φ, hΦ, hinj⟩ := barTensor_restrict_injective_of_strict F hsurj hF M hM L hL
  have hres : (F.restrictRight M).CohGE 0 := fun c => hM (F.obj c)
  have key : ∀ ξ : (M.obj (F.obj a)).H,
      Φ.mapH ((barPairWith (F.restrictRight M) (F.restrictLeft L) a x hx hdeg).mapH ξ) =
      (barPairWith M L (F.obj a) x hx hdeg).mapH ξ := by
    intro ξ
    obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls ξ
    exact GComplex.cls_congr _ _ _ (hΦ a m x)
  have h1 : (barPairWith (F.restrictRight M) (F.restrictLeft L) a x hx hdeg).mapH ξ = 0 :=
    hinj _ (GComplex.Hom.mapH_mem_Hδ _ hξ) ((key ξ).trans h0)
  exact LeftModule.pair_injective_of_cofiber_bound (F.restrictLeft L) a x hx hdeg hcone
    (F.restrictRight M) hres ξ hξ h1

/-! ### Sign sectors -/

/-- **A splitting into two sign sectors** (X l.8039-8094). The sectors are indexed by `Bool`,
with `true` the positive sector.

"Splitting the regular module by the `p_χ` splits its endomorphism algebra. Indeed the
cohomology of every off-diagonal Hom is zero by centrality. Consequently each algebra from `F₁`
through `F₂` to `R` splits into these factors ... The projection to the `χ` factor agrees with
localization at `p_χ`" (X l.8080–8086).

* `alg χ`, `proj χ`: the factor `R^χ` and the projection `R → R^χ`.
* `alg_split`: `R → R^+ × R^-` is a quasi-isomorphism on morphism complexes.
* `right χ`, `left χ`: the summands `N^χ`, `K^χ` as modules over `R^χ`.
* `toRight χ`, `toLeft χ`: the projections of the modules, maps of `R`-modules.
* `right_split`, `left_split`: `N ≃ N^+ ⊕ N^-` and `K ≃ K^+ ⊕ K^-` objectwise.

For the geometric application these data are taken on compatible dg models of the sewn
diagram. On cohomology the three projections must realize the action of the same sheet
projector `pχ` on the Hom complexes and the two modules. X l.8086–8087 uses translation on
the scalar extension of this diagram to the dual numbers, reducing to the identity.
The base-extended projectors already exist there and translation preserves them by uniqueness
of central lifts. The abstract data below require the sector projections directly. -/
structure SectorSplitting (R : DGCat k) (M : R.RightModule) (L : R.LeftModule) where
  /-- The factor `R^χ`. -/
  alg : Bool → DGCat k
  /-- The projection `R → R^χ`. -/
  proj : ∀ χ, DGFunctor R (alg χ)
  proj_surj : ∀ χ, Function.Surjective (proj χ).obj
  alg_split : ∀ a b, GComplex.JointlyQuasiIso ((proj true).map a b) ((proj false).map a b)
  /-- The summand `N^χ`. -/
  right : ∀ χ, (alg χ).RightModule
  /-- The summand `K^χ`. -/
  left : ∀ χ, (alg χ).LeftModule
  /-- The projection `N → N^χ`. -/
  toRight : ∀ χ, M.Hom ((proj χ).restrictRight (right χ))
  /-- The projection `K → K^χ`. -/
  toLeft : ∀ χ, L.Hom ((proj χ).restrictLeft (left χ))
  right_split : ∀ c, GComplex.JointlyQuasiIso ((toRight true).app c) ((toRight false).app c)
  left_split : ∀ c, GComplex.JointlyQuasiIso ((toLeft true).app c) ((toLeft false).app c)

namespace SectorSplitting

variable {R : DGCat k} {M : R.RightModule} {L : R.LeftModule} (S : SectorSplitting R M L)

/-- **Node H.9: the sewing splits into sectors** (X l.8153: "Summing over the sectors").
`M ⊗^L_R L ≃ (M^+ ⊗^L_{R^+} L^+) ⊕ (M^- ⊗^L_{R^-} L^-)`, compatibly with the length-zero
pairings.

Proof: `R` is quasi-isomorphic to the full subcategory of `R^+ × R^-` on the objects
`(proj a, proj a)`, which generates the product under sums and retracts because the
projections are surjective on objects; the bar construction is invariant under
quasi-equivalence and Morita equivalence, and over a product it is the sum of the bar
constructions of the factors. -/
theorem barTensor_split :
    ∃ Φ : ∀ χ, GComplex.Hom (barTensor M L) (barTensor (S.right χ) (S.left χ)),
      (∀ χ (c : R.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        (Φ χ).f ((barPair M L c).f (m ⊗ₜ x)) =
          (barPair (S.right χ) (S.left χ) ((S.proj χ).obj c)).f
            (((S.toRight χ).app c).f m ⊗ₜ ((S.toLeft χ).app c).f x)) ∧
      GComplex.JointlyQuasiIso (Φ true) (Φ false) := by
  sorry

/-- **Node H.10.** A lower bound on `M` gives the same bound on each sector
("Take `M = N_f^χ`, nonnegative by Theorem 10.6", X l.8145).

Proof: `H M(c) → H M^χ(proj c)` is surjective and preserves each `H_δ^m`, cohomology is the
direct sum of the `H_δ^m`, and `proj χ` is surjective on objects. -/
theorem right_cohGE {n : ℤ} (hM : M.CohGE n) (χ : Bool) : (S.right χ).CohGE n := by
  intro c
  obtain ⟨c, rfl⟩ := S.proj_surj χ c
  have hsurj : ∀ χ, Function.Surjective ((S.toRight χ).app c).mapH := by
    intro χ η
    cases χ
    · obtain ⟨ξ, hξ⟩ := (S.right_split c).2 (0, η)
      exact ⟨ξ, congrArg Prod.snd hξ⟩
    · obtain ⟨ξ, hξ⟩ := (S.right_split c).2 (η, 0)
      exact ⟨ξ, congrArg Prod.fst hξ⟩
  exact GComplex.CohGE.of_surjective _ (hsurj χ) (hM c)

/-- **Node H.11.** A relative bound on `L` over a third category `C` gives the same bound on
each sector ("each summand `K^χ` has relative bound zero over `F'`", X l.8141-8142).

Proof: `G^* L ≃ G^* L^+ ⊕ G^* L^-` objectwise as left `C`-modules, the bar construction is
additive and invariant under objectwise quasi-isomorphism over a field. -/
theorem restrict_hasRelativeBound (G : DGFunctor C R) {d : ℤ}
    (h : (G.restrictLeft L).HasRelativeBound d) (χ : Bool) :
    ((G.comp (S.proj χ)).restrictLeft (S.left χ)).HasRelativeBound d := by
  sorry

/-- **Node H.11, cofibre of the unit** ("the injection lands already in
`H_δ^0(T ⊗_{F'} K^+)`. Indeed the `F'`-linear map from the regular module given by the unit
factors there (before testing) since `k_O` belongs to `K^+`", X l.8142-8144).

If the class of `x` vanishes in the other sector, the cofibre of the unit of the sector `χ` is a
summand of the cofibre of the unit of `L`.

Proof: the component `Hom(a, -) → G^* L^{¬χ}` is `f ↦ f • x'` with `x' = d y` for some `y` of
bidegree `(-1, 0)`, so it is null-homotopic by `f ↦ ± f • y`; hence
`cone(Hom(a, -) → G^* L) ≃ cone(Hom(a, -) → G^* L^χ) ⊕ G^* L^{¬χ}`. -/
theorem cone_ofElement_restrict (G : DGFunctor C R) (a : C.Obj)
    (x : (L.obj (G.obj a)).V) (hx : (L.obj (G.obj a)).d x = 0)
    (hdeg : x ∈ (L.obj (G.obj a)).deg 0 0) (χ : Bool)
    (hx0 : ((S.toLeft (!χ)).app (G.obj a)).mapH ((L.obj (G.obj a)).cls x hx) = 0)
    (h : (LeftModule.cone ((G.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0) :
    (LeftModule.cone (((G.comp (S.proj χ)).restrictLeft (S.left χ)).ofElement a
      (((S.toLeft χ).app (G.obj a)).f x) (((S.toLeft χ).app (G.obj a)).map_closed hx)
      (((S.toLeft χ).app (G.obj a)).map_mem_deg hdeg))).HasRelativeBound 0 := by
  sorry

end SectorSplitting

/-- `sector_survival` at the object `G a` itself. -/
theorem sector_survival_aux {F' R : DGCat k} (G : DGFunctor F' R) (M : R.RightModule)
    (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj)
    (x : (L.obj (G.obj a)).V) (hx : (L.obj (G.obj a)).d x = 0)
    (hdeg : x ∈ (L.obj (G.obj a)).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a x hx hdeg)).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app (G.obj a)).mapH ((L.obj (G.obj a)).cls x hx) = 0)
    (hM : M.CohGE 0) :
    (barTensor M L).CohGE 0 ∧
      ∀ ξ ∈ (M.obj (G.obj a)).Hδ 0, ((S.toRight false).app (G.obj a)).mapH ξ = 0 →
        (barPairWith M L (G.obj a) x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  obtain ⟨Φ, hΦ, hsplit⟩ := S.barTensor_split
  have hbound : ∀ χ, (S.left χ).HasRelativeBound 0 := fun χ =>
    LeftModule.hasRelativeBound_of_strict (G.comp (S.proj χ)) (hsurj χ) (hstrict χ) (S.left χ) 0
      (S.restrict_hasRelativeBound G hL χ)
  refine ⟨GComplex.CohGE.of_jointlyQuasiIso hsplit
    (hbound true (S.right true) (S.right_cohGE hM true))
    (hbound false (S.right false) (S.right_cohGE hM false)), fun ξ hξ hneg h0 => ?_⟩
  have hsurv := (survival_of_strict (G.comp (S.proj true)) (hsurj true) (hstrict true)
    (S.left true) a (((S.toLeft true).app (G.obj a)).f x)
    (((S.toLeft true).app (G.obj a)).map_closed hx)
    (((S.toLeft true).app (G.obj a)).map_mem_deg hdeg)
    (S.restrict_hasRelativeBound G hL true)
    (S.cone_ofElement_restrict G a x hx hdeg true hplus hcone)).2
    (S.right true) (S.right_cohGE hM true)
  have key : ∀ ξ : (M.obj (G.obj a)).H,
      (Φ true).mapH ((barPairWith M L (G.obj a) x hx hdeg).mapH ξ) =
      (barPairWith (S.right true) (S.left true) ((S.proj true).obj (G.obj a))
        (((S.toLeft true).app (G.obj a)).f x) (((S.toLeft true).app (G.obj a)).map_closed hx)
        (((S.toLeft true).app (G.obj a)).map_mem_deg hdeg)).mapH
          (((S.toRight true).app (G.obj a)).mapH ξ) := by
    intro ξ
    obtain ⟨m, hm, rfl⟩ := GComplex.exists_cls ξ
    exact GComplex.cls_congr _ _ _ (hΦ true (G.obj a) m x)
  have hpos : ((S.toRight true).app (G.obj a)).mapH ξ = 0 :=
    hsurv _ (GComplex.Hom.mapH_mem_Hδ _ hξ) ((key ξ).symm.trans (by rw [h0, map_zero]))
  refine (S.right_split (G.obj a)).1 ?_
  simp only [map_zero]
  exact Prod.ext hpos hneg

/-- **Survival under sewing, sector by sector** (the proof of Theorem 13.1, X l.8137-8155,
after the lower path).

Let `G : F' → R` be a dg functor, `M`, `L` a right and a left `R`-module split into sign
sectors, and `x` a closed element of `L` of bidegree `(0, 0)` at an object `c = G a` whose
class lies in the positive sector. Suppose

* each sector projection `F' → R → R^χ` is strict and surjective on objects;
* over `F'`, the module `L` and the cofibre of its unit `x` have relative bound zero;
* `M` is in `δ ≥ 0`.

Then `M ⊗^L_R L` is in `δ ≥ 0`, and the pairing with `x` is injective on the classes of
`H_δ^0 M(c)` in the positive sector. -/
theorem sector_survival {F' R : DGCat k} (G : DGFunctor F' R) (M : R.RightModule)
    (L : R.LeftModule) (S : SectorSplitting R M L) (a : F'.Obj) (c : R.Obj) (hc : G.obj a = c)
    (x : (L.obj c).V) (hx : (L.obj c).d x = 0) (hdeg : x ∈ (L.obj c).deg 0 0)
    (hstrict : ∀ χ, (G.comp (S.proj χ)).IsStrict)
    (hsurj : ∀ χ, Function.Surjective (G.comp (S.proj χ)).obj)
    (hL : (G.restrictLeft L).HasRelativeBound 0)
    (hcone : (LeftModule.cone ((G.restrictLeft L).ofElement a (L.elemAt hc x)
      (L.elemAt_closed hc hx) (L.elemAt_deg hc hdeg))).HasRelativeBound 0)
    (hplus : ((S.toLeft false).app c).mapH ((L.obj c).cls x hx) = 0)
    (hM : M.CohGE 0) :
    (barTensor M L).CohGE 0 ∧
      ∀ ξ ∈ (M.obj c).Hδ 0, ((S.toRight false).app c).mapH ξ = 0 →
        (barPairWith M L c x hx hdeg).mapH ξ = 0 → ξ = 0 := by
  subst hc
  exact sector_survival_aux G M L S a x hx hdeg hstrict hsurj hL hcone hplus hM

end DGCat

end ExoticS4
