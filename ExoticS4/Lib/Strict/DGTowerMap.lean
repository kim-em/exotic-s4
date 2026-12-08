/-
Strict-to-tower functoriality and objectwise quasi-isomorphism invariance on the transformation
tower (node K.0 of `PLAN.md`, `blueprint/notes-routeS-k0.md` l.44-52; paper F, l.299-311,
1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGBimodule
public import ExoticS4.Lib.Strict.DGGeneratorsMorita
public import ExoticS4.Lib.Homological.FieldFormality

/-!
# Functoriality and quasi-isomorphism invariance of the dg transformation tower

This file supplies the functoriality of the Hochschild transformation tower `DGCoeff.tower`
(`Lib/Strict/DGTower.lean`) in strict maps of dg bimodules (`Lib/Strict/Bimodule.lean`), the
canonical map from strict natural transformations into `H^0` of the tower, and objectwise
quasi-isomorphism invariance on `Tower.Cohomology`:

* `Tower.cone`, `Tower.Map.cohomology_bijective_of_cone_colExact`: the cone of a map of towers is
  a tower; if every column of the cone is exact in every degree, the map is bijective on
  `Tower.Cohomology n` for every `n : ℤ` (from `Tower.exists_primitive`).
* `DGCoeff.Hom`, `DGCoeff.Hom.toTowerMap`: morphisms of dg bimodule coefficients induce functorial
  maps of towers (`toTowerMap_id`, `toTowerMap_comp`), compatible with restriction to full
  subcategories (`restrictMap_comp_toTowerMap`).
* `Bimodule.Hom.toTowerMap`: strict maps `P → Q` of `C`-`C`-bimodules induce functorial maps
  `P.toDGCoeff.tower → Q.toDGCoeff.tower` preserving identities, composition, and restriction.
* `Bimodule.Hom.toTowerMap_cohomology_bijective_of_quasiIso`: over a field `K`, an objectwise
  quasi-isomorphism `Φ : Bimodule.Hom P Q` over an arbitrary dg category `C` induces a bijection
  on `Tower.Cohomology n` in every degree `n`, via homogeneous contractions of the objectwise cones
  propagated through `DGLinCat.dIter`.
* `Bimodule.Hom.toTowerMap_cohomology_bijective_of_quasiIso_linear`: over any commutative ring `k`,
  the same holds over a linear source `C.IsLinear` with projective arrow modules.
* `DGCat.full`, `DGFunctor.restrict`, `StrictNatTrans`, `StrictNatTrans.toTowerH0`: a strict
  degree-`0` natural transformation `U ⇒ V` defines a column-`0` cocycle of `(natDGCoeff U V).tower`
  and hence a canonical class in `(natDGCoeff U V).tower.H0`, compatible with restriction to
  generators. Similarly `Bimodule.Hom.diagonalToTowerH0` sends strict bimodule maps out of the
  diagonal `C(-, -) → P` into `P.toDGCoeff.tower.H0`, naturally in `P`.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace GComplex

/-! ### Homological-degree primitives and homogeneous contractions -/

/-- A coboundary lying in `A.hPart t` has a primitive in `A.hPart (t - 1)`. -/
theorem exists_primitive_of_mem_hPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : x ∈ A.hPart t)
    (y : A.V) (hy : A.d y = x) : ∃ y' ∈ A.hPart (t - 1), A.d y' = x := by
  classical
  obtain ⟨s, hs⟩ := A.exists_sum_proj y
  let y' : A.V := ∑ p ∈ s with p.1 = t - 1, A.proj p y
  have hy' : y' ∈ A.hPart (t - 1) := Submodule.sum_mem _ fun p hp => by
    have hp1 : p.1 = t - 1 := (Finset.mem_filter.mp hp).2
    exact Submodule.mem_iSup_of_mem p.2 (hp1 ▸ A.proj_mem p y)
  refine ⟨y', hy', ?_⟩
  have hdy : A.d y' ∈ A.hPart t := by
    have := A.d_mem_hPart hy'
    rwa [sub_add_cancel] at this
  refine sub_eq_zero.mp (A.eq_zero_of_proj (A.d y' - x) fun p => ?_)
  rw [map_sub]
  by_cases hp : p.1 = t
  · rw [← hy, hs]
    simp only [y', map_sum, Finset.sum_filter]
    have hterm : ∀ r ∈ s,
        A.proj p (A.d (if r.1 = t - 1 then A.proj r y else 0)) =
          A.proj p (A.d (A.proj r y)) := by
      intro r _
      split_ifs with hr
      · rfl
      · rw [map_zero, map_zero, A.d_proj_shift]
        have hne : (r.1 + 1, r.2) ≠ p := fun e => hr (by
          have := congrArg Prod.fst e
          omega)
        exact (A.proj_of_mem_ne hne (A.proj_mem (r.1 + 1, r.2) (A.d y))).symm
    rw [Finset.sum_congr rfl hterm, sub_self]
  · rw [A.proj_of_mem_hPart hdy hp, A.proj_of_mem_hPart hx hp, sub_self]

/-- The homological-degree-`t` part of `GComplex.cone φ` is `A.hPart (t + 1) × B.hPart t`. -/
theorem cone_hPart {A B : GComplex k} (φ : Hom A B) (t : ℤ) :
    (cone φ).hPart t = (A.hPart (t + 1)).prod (B.hPart t) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun q => ?_
    exact Submodule.prod_mono (le_iSup (fun q => A.deg (t + 1) q) q)
      (le_iSup (fun q => B.deg t q) q)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h1 : ((a, (0 : B.V)) : (cone φ).V) ∈ (cone φ).hPart t := by
      refine Submodule.iSup_induction _
        (motive := fun x => ((x, (0 : B.V)) : (cone φ).V) ∈ (cone φ).hPart t) ha
        (fun q x hx => Submodule.mem_iSup_of_mem q ⟨hx, zero_mem _⟩) (zero_mem _) ?_
      intro x y hx hy
      simpa only [Prod.mk_add_mk, add_zero] using add_mem hx hy
    have h2 : (((0 : A.V), b) : (cone φ).V) ∈ (cone φ).hPart t := by
      refine Submodule.iSup_induction _
        (motive := fun y => (((0 : A.V), y) : (cone φ).V) ∈ (cone φ).hPart t) hb
        (fun q y hy => Submodule.mem_iSup_of_mem q ⟨zero_mem _, hy⟩) (zero_mem _) ?_
      intro x y hx hy
      simpa only [Prod.mk_add_mk, add_zero] using add_mem hx hy
    have heq : ((a, b) : (cone φ).V) = (a, 0) + (0, b) := by simp
    rw [heq]
    exact add_mem h1 h2

section FieldContraction

variable {K : Type} [Field K]

/-- Over a field, an acyclic bigraded complex admits a linear contraction of bidegree `(-1, 0)`. -/
theorem Acyclic.exists_homogeneous_contraction {A : GComplex K} (hA : A.Acyclic) :
    ∃ h : A.V →ₗ[K] A.V, (∀ x, A.d (h x) + h (A.d x) = x) ∧
      (∀ t q, ∀ x ∈ A.deg t q, h x ∈ A.deg (t - 1) q) := by
  obtain ⟨g, hg⟩ := hA.exists_contraction
  let h : A.V →ₗ[K] A.V := homogeneousPart g (-1) 0
  refine ⟨h, ?_, fun t q x hx => ?_⟩
  · suffices he : A.d ∘ₗ h + h ∘ₗ A.d = LinearMap.id from LinearMap.congr_fun he
    refine A.hom_ext fun t q x hx => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, h]
    rw [homogeneousPart_apply g (-1) 0 hx, homogeneousPart_apply g (-1) 0 (A.d_deg t q x hx),
      A.d_proj_shift]
    simp only [add_zero]
    rw [show t + -1 + 1 = t by omega, show t + 1 + -1 = t by omega, ← map_add, hg]
    exact A.proj_of_mem (t, q) hx
  · have hm := homogeneousPart_mem g (-1) 0 hx
    simpa only [add_zero, sub_eq_add_neg] using hm

/-- Over a field, an acyclic bigraded complex admits a linear contraction lowering homological
degree by `1`. -/
theorem Acyclic.exists_hPart_contraction {A : GComplex K} (hA : A.Acyclic) :
    ∃ h : A.V →ₗ[K] A.V, (∀ x, A.d (h x) + h (A.d x) = x) ∧
      (∀ t, ∀ x ∈ A.hPart t, h x ∈ A.hPart (t - 1)) := by
  obtain ⟨h, hc, hdeg⟩ := hA.exists_homogeneous_contraction
  refine ⟨h, hc, fun t x hx => ?_⟩
  refine Submodule.iSup_induction _ (motive := fun x => h x ∈ A.hPart (t - 1)) hx
    (fun q x hx => Submodule.mem_iSup_of_mem q (hdeg t q x hx)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

end FieldContraction

end GComplex

namespace Strict

open DGCat GComplex Fam Fam DGLinCat

/-! ### Mapping cone of a map of towers -/

namespace Tower

variable {T T' : Tower k}

/-- The mapping cone of a map of towers: columns `(T.E s) × (T'.E s)`, vertical differential
`(x, y) ↦ (-d x, F x + d' y)`, horizontal differential `(x, y) ↦ (δ x, δ' y)`. -/
def cone (F : Map T T') : Tower k where
  E s := T.E s × T'.E s
  deg s t := (T.deg s (t + 1)).prod (T'.deg s t)
  d s :=
    { toFun := fun p => (-T.d s p.1, F.f s p.1 + T'.d s p.2)
      map_add' := fun p q => by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, map_add, neg_add_rev]; abel
        · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c p => by
        refine Prod.ext ?_ ?_
        · simp [smul_neg]
        · simp [smul_add] }
  δ s :=
    { toFun := fun p => (T.δ s p.1, T'.δ s p.2)
      map_add' := fun p q => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun c p => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  d_sq s p := Prod.ext (by simp [T.d_sq])
    (by simp [F.f_d, T'.d_sq])
  δ_sq s p := Prod.ext (T.δ_sq s p.1) (T'.δ_sq s p.2)
  d_δ s p := Prod.ext (by simp [T.d_δ]) (by simp [F.f_δ, T'.d_δ])
  d_deg s t p hp :=
    ⟨neg_mem (by
        have := T.d_deg s (t + 1) p.1 hp.1
        rwa [add_right_comm] at this),
      add_mem (F.f_deg s (t + 1) p.1 hp.1) (T'.d_deg s t p.2 hp.2)⟩
  δ_deg s t p hp := ⟨T.δ_deg s (t + 1) p.1 hp.1, T'.δ_deg s t p.2 hp.2⟩

/-- Embed a pair `(x, y)` of total cochains into the cone totalization, with the column sign
`(-1)^s` on the first coordinate so that
`D_cone (conePair x y) s = (-(-1)^s D x s, F x s + D' y s)`. -/
def conePair (F : Map T T') (x : T.Tot) (y : T'.Tot) : (cone F).Tot :=
  fun s => ((sign s : k) • x s, y s)

theorem conePair_mem_totDeg (F : Map T T') {n : ℤ} {x : T.Tot} {y : T'.Tot}
    (hx : x ∈ T.totDeg (n + 1)) (hy : y ∈ T'.totDeg n) :
    conePair F x y ∈ (cone F).totDeg n := fun s => by
  refine ⟨Submodule.smul_mem _ _ ?_, hy s⟩
  have := hx s
  rwa [add_sub_right_comm] at this

theorem cone_D_conePair_fst (F : Map T T') (x : T.Tot) (y : T'.Tot) (s : ℕ) :
    ((cone F).D (conePair F x y) s).1 = -((sign s : k) • T.D x s) := by
  rcases s with _ | s
  · rw [D_zero, D_zero]
    change -T.d 0 ((sign 0 : k) • x 0) = -((sign 0 : k) • T.d 0 (x 0))
    simp [sign]
  · rw [D_succ, D_succ]
    change (sign (s + 1) : k) • (-T.d (s + 1) ((sign (s + 1) : k) • x (s + 1))) +
        T.δ s ((sign s : k) • x s) =
      -((sign (s + 1) : k) • ((sign (s + 1) : k) • T.d (s + 1) (x (s + 1)) + T.δ s (x s)))
    rw [map_smul, smul_neg, smul_smul, sign_mul_self, one_smul, map_smul, smul_add, smul_smul,
      sign_mul_self, one_smul, neg_add, sign_succ, neg_smul, neg_neg]

theorem cone_D_conePair_snd (F : Map T T') (x : T.Tot) (y : T'.Tot) (s : ℕ) :
    ((cone F).D (conePair F x y) s).2 = F.tot x s + T'.D y s := by
  rcases s with _ | s
  · rw [D_zero, D_zero]
    change F.f 0 ((sign 0 : k) • x 0) + T'.d 0 (y 0) = F.f 0 (x 0) + T'.d 0 (y 0)
    simp [sign]
  · rw [D_succ, D_succ]
    change (sign (s + 1) : k) •
        (F.f (s + 1) ((sign (s + 1) : k) • x (s + 1)) + T'.d (s + 1) (y (s + 1))) +
        T'.δ s (y s) =
      F.f (s + 1) (x (s + 1)) + ((sign (s + 1) : k) • T'.d (s + 1) (y (s + 1)) + T'.δ s (y s))
    rw [smul_add, map_smul, smul_smul, sign_mul_self, one_smul, add_assoc]

theorem conePair_eta (F : Map T T') (z : (cone F).Tot) :
    conePair F (fun s => (sign s : k) • (z s).1) (fun s => (z s).2) = z := by
  funext s
  exact Prod.ext (by simp [conePair, smul_smul]) rfl

/-- **Columnwise quasi-isomorphism criterion for towers**: if every column of `Tower.cone F` is
exact in every degree, then `F` induces a bijection on `Tower.Cohomology n` for every `n : ℤ`. -/
theorem Map.cohomology_bijective_of_cone_colExact (F : Map T T')
    (hex : ∀ s t, (cone F).ColExact s t) (n : ℤ) :
    Function.Bijective (F.cohomology n) := by
  refine ⟨F.cohomology_injective n fun φ hφ hD ψ hψ hF => ?_,
    F.cohomology_surjective n fun ψ hψ hD => ?_⟩
  · let c : (cone F).Tot := conePair F φ (-ψ)
    have hcdeg : c ∈ (cone F).totDeg (n - 1) :=
      conePair_mem_totDeg F (by rwa [sub_add_cancel]) (neg_mem hψ)
    have hcD : (cone F).D c = 0 := funext fun s => Prod.ext
      (by rw [cone_D_conePair_fst, hD]; simp; rfl)
      (by rw [cone_D_conePair_snd, map_neg, Pi.neg_apply, hF, add_neg_cancel]; rfl)
    obtain ⟨z, hzdeg, hzD⟩ := (cone F).exists_primitive hcdeg hcD (fun s => hex s _)
    let u : T.Tot := fun s => (sign s : k) • (z s).1
    refine ⟨-u, fun s => neg_mem (Submodule.smul_mem _ _ ?_), funext fun s => ?_⟩
    · have hzs := (hzdeg s).1
      rwa [show n - 1 - 1 - (s : ℤ) + 1 = n - 1 - s by ring] at hzs
    · have h1 := congrArg Prod.fst (congrFun hzD s)
      rw [← conePair_eta F z, cone_D_conePair_fst] at h1
      have h2 : -((sign s : k) • T.D u s) = (sign s : k) • φ s := h1
      have h3 := congrArg (fun w => (sign s : k) • w) h2
      simp only [smul_neg, smul_smul, sign_mul_self, one_smul] at h3
      rw [map_neg, Pi.neg_apply]
      exact h3
  · let c : (cone F).Tot := conePair F 0 ψ
    have hcdeg : c ∈ (cone F).totDeg n := conePair_mem_totDeg F (zero_mem _) hψ
    have hcD : (cone F).D c = 0 := funext fun s => Prod.ext
      (by rw [cone_D_conePair_fst, map_zero]; simp; rfl)
      (by rw [cone_D_conePair_snd, map_zero, hD]; simp; rfl)
    obtain ⟨z, hzdeg, hzD⟩ := (cone F).exists_primitive hcdeg hcD (fun s => hex s _)
    let u : T.Tot := fun s => (sign s : k) • (z s).1
    let v : T'.Tot := fun s => (z s).2
    have hu : u ∈ T.totDeg n := fun s => Submodule.smul_mem _ _ (by
      have hzs := (hzdeg s).1
      rwa [show n - 1 - (s : ℤ) + 1 = n - s by ring] at hzs)
    have hv : -v ∈ T'.totDeg (n - 1) := neg_mem fun s => (hzdeg s).2
    have hDu : T.D u = 0 := funext fun s => by
      have h1 := congrArg Prod.fst (congrFun hzD s)
      rw [← conePair_eta F z, cone_D_conePair_fst] at h1
      have h2 := congrArg (fun w => -((sign s : k) • w)) h1
      simpa [c, conePair, smul_smul] using h2
    refine ⟨u, hu, hDu, -v, hv, funext fun s => ?_⟩
    have h2 := congrArg Prod.snd (congrFun hzD s)
    rw [← conePair_eta F z, cone_D_conePair_snd] at h2
    have h2' : F.tot u s + T'.D v s = ψ s := h2
    change F.tot u s = ψ s + T'.D (-v) s
    rw [map_neg, Pi.neg_apply, ← h2', add_neg_cancel_right]

/-- Extensionality for maps of towers: determined by their columnwise linear maps. -/
theorem Map.ext {F G : Map T T'} (h : ∀ s, F.f s = G.f s) : F = G := by
  cases F; cases G; congr; exact funext h

/-- The linear equivalence on cohomology induced by a map of towers with exact cone columns. -/
noncomputable def Map.cohomologyEquivOfConeColExact (F : Map T T')
    (hex : ∀ s t, (cone F).ColExact s t) (n : ℤ) :
    T.Cohomology n ≃ₗ[k] T'.Cohomology n :=
  LinearEquiv.ofBijective (F.cohomology n) (F.cohomology_bijective_of_cone_colExact hex n)

end Tower

/-! ### Morphisms of `DGCoeff` and induced maps of towers -/

namespace DGCoeff

variable {C : DGLinCat k}

/-- A strict morphism of dg bimodule coefficients over a dg linear category `C`. -/
structure Hom (M N : DGCoeff C) where
  /-- The underlying maps of families. -/
  app : ∀ a, Fam.Hom (M.B a) (N.B a)
  app_l : ∀ a {b b'} (g : C.Hom b b') (x : (M.B a).X b),
    app a b' (M.l a g x) = N.l a g (app a b x)
  app_r : ∀ {a a'} b (f : C.Hom a a') (x : (M.B a').X b),
    app a b (M.r b f x) = N.r b f (app a' b x)
  app_d : ∀ a b (x : (M.B a).X b), app a b (M.d a b x) = N.d a b (app a b x)
  app_sgn : ∀ a b (x : (M.B a).X b), app a b (M.sgn a b x) = N.sgn a b (app a b x)
  app_deg : ∀ a b t, ∀ x ∈ M.deg a b t, app a b x ∈ N.deg a b t

namespace Hom

/-- The identity morphism of dg bimodule coefficients. -/
def id (M : DGCoeff C) : Hom M M where
  app _ _ := LinearMap.id
  app_l _ _ _ _ _ := rfl
  app_r _ _ _ := rfl
  app_d _ _ _ := rfl
  app_sgn _ _ _ := rfl
  app_deg _ _ _ _ hx := hx

/-- Composition of morphisms of dg bimodule coefficients. -/
def comp {M N P : DGCoeff C} (G : Hom N P) (F : Hom M N) : Hom M P where
  app a b := G.app a b ∘ₗ F.app a b
  app_l a _ _ g x := by simp only [LinearMap.comp_apply, F.app_l, G.app_l]
  app_r b f x := by simp only [LinearMap.comp_apply, F.app_r, G.app_r]
  app_d a b x := by simp only [LinearMap.comp_apply, F.app_d, G.app_d]
  app_sgn a b x := by simp only [LinearMap.comp_apply, F.app_sgn, G.app_sgn]
  app_deg a b t x hx := G.app_deg a b t _ (F.app_deg a b t x hx)

/-- Restriction of a morphism of dg bimodule coefficients to a full dg subcategory. -/
def restrict {I : Type} {M N : DGCoeff C} (F : Hom M N) (ι : I → C.Obj) :
    Hom (M.restrict ι) (N.restrict ι) where
  app i i' := F.app (ι i) (ι i')
  app_l i _ _ g x := F.app_l (ι i) g x
  app_r i' f x := F.app_r (ι i') f x
  app_d i i' x := F.app_d (ι i) (ι i') x
  app_sgn i i' x := F.app_sgn (ι i) (ι i') x
  app_deg i i' t x hx := F.app_deg (ι i) (ι i') t x hx

variable {M N : DGCoeff C}

theorem iterMap_dIter (F : Hom M N) (a : C.Obj) (s : ℕ) (b : C.Obj)
    (x : ((M.B a).iter s).X b) :
    iterMap (F.app a) s b (dIter (M.d a) s b x) =
      dIter (N.d a) s b (iterMap (F.app a) s b x) := by
  have h := dIter_iterMap (M.d a) (M.sgn a) (N.d a) (F.app a) 0
    (fun b' y => by rw [F.app_d]; simp) s b x
  rw [iterMap_zero, Pi.zero_apply, LinearMap.zero_apply, add_zero] at h
  exact h.symm

theorem iterMap_sgnIter (F : Hom M N) (a : C.Obj) (s : ℕ) (b : C.Obj)
    (x : ((M.B a).iter s).X b) :
    iterMap (F.app a) s b (sgnIter (M.sgn a) s b x) =
      sgnIter (N.sgn a) s b (iterMap (F.app a) s b x) :=
  (sgnIter_iterMap (M.sgn a) (N.sgn a) (F.app a) (F.app a)
    (fun b' y => (F.app_sgn a b' y).symm) s b x).symm

theorem iterMap_rho (F : Hom M N) {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    iterMap (F.app a) s b (iterMap (M.rho f) s b x) =
      iterMap (N.rho f) s b (iterMap (F.app a') s b x) := by
  rw [iterMap_comp_apply, iterMap_comp_apply]
  congr 2
  funext b'; ext y
  exact F.app_r b' f y

theorem iterMap_kos (F : Hom M N) {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    iterMap (F.app a) s b (M.kos f s b x) =
      N.kos f s b (iterMap (F.app a') s b x) := by
  rw [kos_apply, kos_apply, map_add, F.iterMap_rho, F.iterMap_rho, F.iterMap_sgnIter]

theorem iterMap_D0 (F : Hom M N) (a b : C.Obj) (x : (M.B a).X b) :
    cofreeMap (F.app a) b (M.D0 a b x) = N.D0 a b (F.app a b x) := by
  funext b'; ext g
  change F.app a b' (-M.l a g x) = -N.l a g (F.app a b x)
  rw [map_neg, F.app_l]

theorem iterMap_Ds (F : Hom M N) (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    iterMap (F.app a) (s + 1) b (M.Ds a s b x) = N.Ds a s b (iterMap (F.app a) s b x)
  | 0 => F.iterMap_D0 a
  | s + 1 => fun b x =>
    (next_cofreeMap (M.Ds a s) (N.Ds a s) (iterMap (F.app a) s)
      (fun b' y => (iterMap_Ds F a s b' y).symm) b x).symm

/-- **The map of transformation towers** induced by a morphism of dg bimodule coefficients. -/
def toTowerMap (F : Hom M N) : Tower.Map M.tower N.tower where
  f s :=
    { toFun := fun φ a => iterMap (F.app a) s a (φ a)
      map_add' := fun φ ψ => by funext a; exact map_add (iterMap (F.app a) s a) _ _
      map_smul' := fun c φ => by funext a; exact map_smul (iterMap (F.app a) s a) c _ }
  f_d s φ := funext fun a => F.iterMap_dIter a s a (φ a)
  f_δ s φ := funext fun a => by
    change iterMap (F.app a) (s + 1) a (M.δ0 s φ a + M.δ1 s φ a) =
      N.δ0 s _ a + N.δ1 s _ a
    rw [map_add]
    congr 1
    · funext a'; ext f
      exact F.iterMap_kos f s a' (φ a')
    · exact F.iterMap_Ds a s a (φ a)
  f_deg s t φ hφ a := by
    have := iterMap_deg (F.app a) 0 (fun b t' y hy => by
      rw [zero_add]; exact F.app_deg a b t' y hy) s a t (φ a) (hφ a)
    rwa [zero_add] at this

theorem toTowerMap_id (M : DGCoeff C) : (id M).toTowerMap = Tower.Map.id M.tower := by
  refine Tower.Map.ext fun s => LinearMap.ext fun φ => funext fun a => ?_
  exact Coeff.iterMap_id (M.B a) s a (φ a)

theorem toTowerMap_comp {P : DGCoeff C} (G : Hom N P) (F : Hom M N) :
    (G.comp F).toTowerMap = G.toTowerMap.comp F.toTowerMap := by
  refine Tower.Map.ext fun s => LinearMap.ext fun φ => funext fun a => ?_
  exact (iterMap_comp_apply (G.app a) (F.app a) s a (φ a)).symm

theorem toTowerMap_cohomology_id (M : DGCoeff C) (n : ℤ) :
    (id M).toTowerMap.cohomology n = LinearMap.id := by
  rw [toTowerMap_id, Tower.Map.cohomology_id]

theorem toTowerMap_cohomology_comp {P : DGCoeff C} (G : Hom N P) (F : Hom M N) (n : ℤ) :
    (G.comp F).toTowerMap.cohomology n =
      G.toTowerMap.cohomology n ∘ₗ F.toTowerMap.cohomology n := by
  rw [toTowerMap_comp, Tower.Map.cohomology_comp]

theorem restrictMap_comp_toTowerMap {I : Type} (F : Hom M N) (ι : I → C.Obj) :
    (F.restrict ι).toTowerMap.comp (M.restrictMap ι) =
      (N.restrictMap ι).comp F.toTowerMap := by
  refine Tower.Map.ext fun s => LinearMap.ext fun φ => funext fun i => ?_
  exact (resIter_iterMap (ι := ι) (F.app (ι i)) s i (φ (ι i))).symm

theorem restrictMap_comp_toTowerMap_cohomology {I : Type} (F : Hom M N) (ι : I → C.Obj) (n : ℤ) :
    (F.restrict ι).toTowerMap.cohomology n ∘ₗ (M.restrictMap ι).cohomology n =
      (N.restrictMap ι).cohomology n ∘ₗ F.toTowerMap.cohomology n := by
  rw [← Tower.Map.cohomology_comp, F.restrictMap_comp_toTowerMap ι, Tower.Map.cohomology_comp]

end Hom

end DGCoeff

/-! ### Strict bimodule functoriality -/

namespace Bimodule.Hom

variable {C : DGCat k} {P Q R : Bimodule C C}

/-- A strict bimodule morphism induces a morphism of dg bimodule coefficients. -/
noncomputable def toDGCoeffHom (Φ : Bimodule.Hom P Q) :
    DGCoeff.Hom P.toDGCoeff Q.toDGCoeff where
  app a b := (Φ.app a b).f
  app_l a _ _ g x := Φ.natural_left a _ _ g x
  app_r b f x := Φ.natural_right _ _ b x f
  app_d a b x := (Φ.app a b).comm_apply x
  app_sgn a b x := (Φ.app a b).sgn_apply x
  app_deg a b _ _ hx := (Φ.app a b).map_mem_hPart hx

theorem toDGCoeffHom_id (P : Bimodule C C) :
    (Bimodule.Hom.id P).toDGCoeffHom = DGCoeff.Hom.id P.toDGCoeff := rfl

theorem toDGCoeffHom_comp (Ψ : Bimodule.Hom Q R) (Φ : Bimodule.Hom P Q) :
    (Ψ.comp Φ).toDGCoeffHom = Ψ.toDGCoeffHom.comp Φ.toDGCoeffHom := rfl

/-- **Functorial tower map** induced by a strict dg bimodule morphism. -/
noncomputable def toTowerMap (Φ : Bimodule.Hom P Q) :
    Tower.Map P.toDGCoeff.tower Q.toDGCoeff.tower :=
  Φ.toDGCoeffHom.toTowerMap

theorem toTowerMap_id (P : Bimodule C C) :
    (Bimodule.Hom.id P).toTowerMap = Tower.Map.id P.toDGCoeff.tower :=
  DGCoeff.Hom.toTowerMap_id P.toDGCoeff

theorem toTowerMap_comp (Ψ : Bimodule.Hom Q R) (Φ : Bimodule.Hom P Q) :
    (Ψ.comp Φ).toTowerMap = Ψ.toTowerMap.comp Φ.toTowerMap := by
  rw [toTowerMap, toDGCoeffHom_comp, DGCoeff.Hom.toTowerMap_comp]
  rfl

theorem toTowerMap_cohomology_id (P : Bimodule C C) (n : ℤ) :
    (Bimodule.Hom.id P).toTowerMap.cohomology n = LinearMap.id :=
  DGCoeff.Hom.toTowerMap_cohomology_id P.toDGCoeff n

theorem toTowerMap_cohomology_comp (Ψ : Bimodule.Hom Q R) (Φ : Bimodule.Hom P Q) (n : ℤ) :
    (Ψ.comp Φ).toTowerMap.cohomology n =
      Ψ.toTowerMap.cohomology n ∘ₗ Φ.toTowerMap.cohomology n := by
  rw [toTowerMap_comp, Tower.Map.cohomology_comp]

theorem toTowerMap_cohomology_restrict {I : Type} (Φ : Bimodule.Hom P Q) (ι : I → C.Obj) (n : ℤ) :
    (Φ.toDGCoeffHom.restrict ι).toTowerMap.cohomology n ∘ₗ
        (P.toDGCoeff.restrictMap ι).cohomology n =
      (Q.toDGCoeff.restrictMap ι).cohomology n ∘ₗ Φ.toTowerMap.cohomology n :=
  Φ.toDGCoeffHom.restrictMap_comp_toTowerMap_cohomology ι n

end Bimodule.Hom

/-! ### Contractions on `dIter` and objectwise quasi-isomorphism invariance -/

namespace DGLinCat

variable {C : DGLinCat k} {W W₁ W₂ : Fam C.toLinCat}

/-- One-step contraction on cochains: `(H φ)(f) = h (φ (ε f))`. The `C.dH` terms cancel in
`cofreeD d ∘ cofreeH h + cofreeH h ∘ cofreeD d` by `sgn_dH_sgn`. -/
def cofreeH (h : Fam.Hom W W) : Fam.Hom W.cofree W.cofree := fun a =>
  { toFun := fun φ a' => (h a') ∘ₗ (φ a') ∘ₗ (C.sgn a a')
    map_add' := fun φ ψ => by funext a'; ext f; exact map_add (h a') _ _
    map_smul' := fun c φ => by funext a'; ext f; exact map_smul (h a') c _ }

@[simp] theorem cofreeH_apply (h : Fam.Hom W W) {a a' : C.Obj} (φ : W.cofree.X a)
    (f : C.Hom a a') : cofreeH h a φ a' f = h a' (φ a' (C.sgn a a' f)) := rfl

theorem cofreeD_cofreeH_add (d h : Fam.Hom W W) (hh : ∀ a x, d a (h a x) + h a (d a x) = x)
    (a : C.Obj) (φ : W.cofree.X a) :
    cofreeD d a (cofreeH h a φ) + cofreeH h a (cofreeD d a φ) = φ := by
  funext a'; ext f
  simp only [cofree_add_apply, LinearMap.add_apply, cofreeD_apply, cofreeH_apply, sgn_sgn,
    sgn_dH_sgn, map_add, map_neg]
  have e := hh a' (φ a' f)
  calc
    d a' (h a' (φ a' f)) + h a' (φ a' (C.dH a a' f)) +
        (h a' (d a' (φ a' f)) + -h a' (φ a' (C.dH a a' f)))
      = (d a' (h a' (φ a' f)) + h a' (d a' (φ a' f))) +
          (h a' (φ a' (C.dH a a' f)) + -h a' (φ a' (C.dH a a' f))) := by abel
    _ = φ a' f := by rw [e, add_neg_cancel, add_zero]

/-- Iterated contraction on `s`-step cochains. -/
def hIter (h : Fam.Hom W W) : ∀ s, Fam.Hom (W.iter s) (W.iter s)
  | 0 => h
  | s + 1 => cofreeH (hIter h s)

theorem dIter_hIter_add (d h : Fam.Hom W W) (hh : ∀ a x, d a (h a x) + h a (d a x) = x) :
    ∀ s a x, dIter d s a (hIter h s a x) + hIter h s a (dIter d s a x) = x
  | 0 => hh
  | s + 1 => fun a φ => cofreeD_cofreeH_add (dIter d s) (hIter h s)
      (dIter_hIter_add d h hh s) a φ

theorem hIter_deg {D : ∀ a, ℤ → Submodule k (W.X a)} (h : Fam.Hom W W)
    (hh : ∀ a t, ∀ x ∈ D a t, h a x ∈ D a (t - 1)) :
    ∀ s a t, ∀ x ∈ iterDeg D s a t, hIter h s a x ∈ iterDeg D s a (t - 1)
  | 0 => hh
  | s + 1 => fun a t φ hφ a' p f hf => by
    have := hIter_deg h hh s a' (p + t) _ (hφ a' p _ (sgn_deg hf))
    rwa [add_sub_assoc] at this

/-- Product of two families of modules over `C`. -/
abbrev famProd (W₁ W₂ : Fam C.toLinCat) : Fam C.toLinCat where
  X a := W₁.X a × W₂.X a

/-- Linear equivalence identifying pairs of `s`-step cochains with `s`-step cochains valued in the
product family, applying `C.sgn` to every argument of the first component so that `dIter` matches
the mapping-cone vertical differential. -/
def pairIter (W₁ W₂ : Fam C.toLinCat) :
    ∀ s (a : C.Obj), ((W₁.iter s).X a × (W₂.iter s).X a) ≃ₗ[k] ((famProd W₁ W₂).iter s).X a
  | 0, _ => LinearEquiv.refl k _
  | s + 1, a =>
    { toFun := fun p a' =>
        { toFun := fun f => pairIter W₁ W₂ s a' (p.1 a' (C.sgn a a' f), p.2 a' f)
          map_add' := fun f g => by
            simp only [map_add, ← Prod.mk_add_mk]
          map_smul' := fun c f => by
            simp only [map_smul, ← Prod.smul_mk, RingHom.id_apply] }
      invFun := fun θ =>
        (fun a' =>
          { toFun := fun f => ((pairIter W₁ W₂ s a').symm (θ a' (C.sgn a a' f))).1
            map_add' := fun f g => by simp [map_add]
            map_smul' := fun c f => by simp [map_smul] },
         fun a' =>
          { toFun := fun f => ((pairIter W₁ W₂ s a').symm (θ a' f)).2
            map_add' := fun f g => by simp [map_add]
            map_smul' := fun c f => by simp [map_smul] })
      map_add' := fun p q => by
        funext a'; ext f
        change pairIter W₁ W₂ s a' ((p.1 a' (C.sgn a a' f), p.2 a' f) +
            (q.1 a' (C.sgn a a' f), q.2 a' f)) = _
        exact map_add (pairIter W₁ W₂ s a') _ _
      map_smul' := fun c p => by
        funext a'; ext f
        change pairIter W₁ W₂ s a' (c • (p.1 a' (C.sgn a a' f), p.2 a' f)) = _
        exact map_smul (pairIter W₁ W₂ s a') c _
      left_inv := fun p => Prod.ext
        (funext fun a' => LinearMap.ext fun f => by
          change ((pairIter W₁ W₂ s a').symm
            (pairIter W₁ W₂ s a' (p.1 a' (C.sgn a a' (C.sgn a a' f)), p.2 a' (C.sgn a a' f)))).1 =
            p.1 a' f
          rw [(pairIter W₁ W₂ s a').symm_apply_apply, sgn_sgn])
        (funext fun a' => LinearMap.ext fun f => by
          change ((pairIter W₁ W₂ s a').symm
            (pairIter W₁ W₂ s a' (p.1 a' (C.sgn a a' f), p.2 a' f))).2 = p.2 a' f
          rw [(pairIter W₁ W₂ s a').symm_apply_apply])
      right_inv := fun θ => funext fun a' => LinearMap.ext fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, sgn_sgn, Prod.mk.eta,
          LinearEquiv.apply_symm_apply] }

theorem pairIter_succ_apply (s : ℕ) {a a' : C.Obj}
    (p : (W₁.iter (s + 1)).X a × (W₂.iter (s + 1)).X a) (f : C.Hom a a') :
    pairIter W₁ W₂ (s + 1) a p a' f =
      pairIter W₁ W₂ s a' (p.1 a' (C.sgn a a' f), p.2 a' f) := rfl

/-- The cone differential on a product family. -/
def famConeD (d₁ : Fam.Hom W₁ W₁) (d₂ : Fam.Hom W₂ W₂) (r : Fam.Hom W₁ W₂) :
    Fam.Hom (famProd W₁ W₂) (famProd W₁ W₂) := fun a =>
  { toFun := fun p => (-d₁ a p.1, r a p.1 + d₂ a p.2)
    map_add' := fun p q => Prod.ext
      (by simp only [Prod.fst_add, map_add, neg_add_rev]; abel)
      (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    map_smul' := fun c p => Prod.ext (by simp [smul_neg]) (by simp [smul_add]) }

theorem pairIter_dIter (d₁ : Fam.Hom W₁ W₁) (d₂ : Fam.Hom W₂ W₂) (r : Fam.Hom W₁ W₂) :
    ∀ s a (φ : (W₁.iter s).X a) (ψ : (W₂.iter s).X a),
      dIter (famConeD d₁ d₂ r) s a (pairIter W₁ W₂ s a (φ, ψ)) =
        pairIter W₁ W₂ s a (-dIter d₁ s a φ, iterMap r s a φ + dIter d₂ s a ψ)
  | 0, _, _, _ => rfl
  | s + 1, a, φ, ψ => funext fun a' => LinearMap.ext fun f => by
    rw [dIter_succ_apply, pairIter_succ_apply, pairIter_succ_apply, pairIter_succ_apply,
      sgn_sgn, sgn_sgn, pairIter_dIter d₁ d₂ r s a', ← map_add]
    congr 1
    refine Prod.ext ?_ ?_
    · change -dIter d₁ s a' (φ a' f) + φ a' (C.dH a a' f) =
        -(dIter d₁ s a' (φ a' (C.sgn a a' (C.sgn a a' f))) +
          φ a' (C.sgn a a' (C.dH a a' (C.sgn a a' f))))
      rw [sgn_sgn, sgn_dH_sgn, map_neg, neg_add, neg_neg]
    · change (iterMap r s a' (φ a' f) + dIter d₂ s a' (ψ a' (C.sgn a a' f))) +
          ψ a' (C.sgn a a' (C.dH a a' f)) =
        iterMap r s a' (φ a' f) +
          (dIter d₂ s a' (ψ a' (C.sgn a a' f)) + ψ a' (C.sgn a a' (C.dH a a' f)))
      abel

theorem pairIter_mem_iterDeg {D₁ : ∀ a, ℤ → Submodule k (W₁.X a)}
    {D₂ : ∀ a, ℤ → Submodule k (W₂.X a)} :
    ∀ s a t (φ : (W₁.iter s).X a) (ψ : (W₂.iter s).X a),
      pairIter W₁ W₂ s a (φ, ψ) ∈
          iterDeg (C := C) (W := famProd W₁ W₂)
            (fun b u => (D₁ b (u + 1)).prod (D₂ b u)) s a t ↔
        φ ∈ iterDeg D₁ s a (t + 1) ∧ ψ ∈ iterDeg D₂ s a t
  | 0, _, _, _, _ => Iff.rfl
  | s + 1, a, t, φ, ψ => by
    constructor
    · intro h
      refine ⟨fun a' p f hf => ?_, fun a' p f hf => ?_⟩
      · have := ((pairIter_mem_iterDeg s a' (p + t) _ _).mp (h a' p _ (sgn_deg hf))).1
        rw [sgn_sgn] at this
        rwa [add_assoc] at this
      · exact ((pairIter_mem_iterDeg s a' (p + t) _ _).mp (h a' p f hf)).2
    · rintro ⟨hφ, hψ⟩ a' p f hf
      refine (pairIter_mem_iterDeg s a' (p + t) _ _).mpr ⟨?_, hψ a' p f hf⟩
      have := hφ a' p _ (sgn_deg hf)
      rwa [← add_assoc] at this

end DGLinCat

namespace DGCoeff.Hom

variable {C : DGLinCat k} {M N : DGCoeff C}

/-- If every objectwise cone of `F : DGCoeff.Hom M N` admits a degree-`-1` linear contraction, then
`F.toTowerMap` induces a bijection on `Tower.Cohomology n` in every degree `n`. -/
theorem toTowerMap_cohomology_bijective_of_contraction (F : Hom M N)
    (h : ∀ a b, ∃ hc : ((M.B a).X b × (N.B a).X b) →ₗ[k] ((M.B a).X b × (N.B a).X b),
      (∀ p, famConeD (M.d a) (N.d a) (F.app a) b (hc p) +
          hc (famConeD (M.d a) (N.d a) (F.app a) b p) = p) ∧
      (∀ t, ∀ p ∈ (M.deg a b (t + 1)).prod (N.deg a b t),
        hc p ∈ (M.deg a b t).prod (N.deg a b (t - 1)))) (n : ℤ) :
    Function.Bijective (F.toTowerMap.cohomology n) := by
  classical
  choose hc hct hcdeg using h
  refine Tower.Map.cohomology_bijective_of_cone_colExact F.toTowerMap (fun s t p hp hd => ?_) n
  obtain ⟨φ, ψ⟩ := p
  have hsol : ∀ a, ∃ q : ((M.B a).iter s).X a × ((N.B a).iter s).X a,
      (q.1 ∈ iterDeg (M.deg a) s a t ∧ q.2 ∈ iterDeg (N.deg a) s a (t - 1)) ∧
      -dIter (M.d a) s a q.1 = φ a ∧ iterMap (F.app a) s a q.1 + dIter (N.d a) s a q.2 = ψ a := by
    intro a
    let dC := famConeD (M.d a) (N.d a) (F.app a)
    let e := pairIter (M.B a) (N.B a) s a
    let x := e (φ a, ψ a)
    have hxdeg : x ∈ iterDeg (C := C) (W := famProd (M.B a) (N.B a))
        (fun b u => (M.deg a b (u + 1)).prod (N.deg a b u)) s a t :=
      (pairIter_mem_iterDeg s a t (φ a) (ψ a)).mpr ⟨hp.1 a, hp.2 a⟩
    have hxd : dIter dC s a x = 0 := by
      rw [pairIter_dIter]
      have h1 : -dIter (M.d a) s a (φ a) = 0 := congrFun (congrArg Prod.fst hd) a
      have h2 : iterMap (F.app a) s a (φ a) + dIter (N.d a) s a (ψ a) = 0 :=
        congrFun (congrArg Prod.snd hd) a
      rw [h1, h2]
      exact map_zero e
    let y := hIter (hc a) s a x
    have hydeg : y ∈ iterDeg (C := C) (W := famProd (M.B a) (N.B a))
        (fun b u => (M.deg a b (u + 1)).prod (N.deg a b u)) s a (t - 1) :=
      hIter_deg (hc a) (fun b u z hz => by
        simpa only [sub_add_cancel] using hcdeg a b u z hz) s a t x hxdeg
    have hyd : dIter dC s a y = x := by
      have := dIter_hIter_add dC (hc a) (hct a) s a x
      rwa [hxd, map_zero, add_zero] at this
    let q := e.symm y
    have hqdeg : q.1 ∈ iterDeg (M.deg a) s a t ∧ q.2 ∈ iterDeg (N.deg a) s a (t - 1) := by
      have h1 := (pairIter_mem_iterDeg (D₁ := M.deg a) (D₂ := N.deg a) s a (t - 1) q.1 q.2).mp
        (by rw [show pairIter (M.B a) (N.B a) s a (q.1, q.2) = y from e.apply_symm_apply y]
            exact hydeg)
      exact ⟨by simpa only [sub_add_cancel] using h1.1, h1.2⟩
    have hqd : (-dIter (M.d a) s a q.1, iterMap (F.app a) s a q.1 + dIter (N.d a) s a q.2) =
        (φ a, ψ a) := e.injective (by
      rw [← pairIter_dIter,
        show pairIter (M.B a) (N.B a) s a (q.1, q.2) = y from e.apply_symm_apply y]
      exact hyd)
    exact ⟨q, hqdeg, congrArg Prod.fst hqd, congrArg Prod.snd hqd⟩
  choose q hqdeg hqd1 hqd2 using hsol
  refine ⟨(fun a => (q a).1, fun a => (q a).2),
    ⟨fun a => by simpa only [sub_add_cancel] using (hqdeg a).1, fun a => (hqdeg a).2⟩,
    Prod.ext (funext hqd1) (funext hqd2)⟩

/-- Over a degree-`0` source with projective arrow modules, if every objectwise cone of
`F : DGCoeff.Hom M N` is exact in every degree, then `F.toTowerMap` induces a bijection on
`Tower.Cohomology n` in every degree `n`. -/
theorem toTowerMap_cohomology_bijective_of_degree0_exact (F : Hom M N) (h0 : C.Degree0)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (hex : ∀ a b t, ∀ z ∈ (M.deg a b (t + 1)).prod (N.deg a b t),
      famConeD (M.d a) (N.d a) (F.app a) b z = 0 →
      ∃ w ∈ (M.deg a b t).prod (N.deg a b (t - 1)),
        famConeD (M.d a) (N.d a) (F.app a) b w = z) (n : ℤ) :
    Function.Bijective (F.toTowerMap.cohomology n) := by
  refine Tower.Map.cohomology_bijective_of_cone_colExact F.toTowerMap (fun s t p hp hd => ?_) n
  obtain ⟨φ, ψ⟩ := p
  have hsol : ∀ a, ∃ q : ((M.B a).iter s).X a × ((N.B a).iter s).X a,
      (q.1 ∈ iterDeg (M.deg a) s a t ∧ q.2 ∈ iterDeg (N.deg a) s a (t - 1)) ∧
      -dIter (M.d a) s a q.1 = φ a ∧ iterMap (F.app a) s a q.1 + dIter (N.d a) s a q.2 = ψ a := by
    intro a
    let dC := famConeD (M.d a) (N.d a) (F.app a)
    let e := pairIter (M.B a) (N.B a) s a
    let x := e (φ a, ψ a)
    have hxdeg : x ∈ iterSub (W := famProd (M.B a) (N.B a))
        (fun b => (M.deg a b (t + 1)).prod (N.deg a b t)) s a :=
      h0.mem_iterSub s a t x ((pairIter_mem_iterDeg s a t (φ a) (ψ a)).mpr ⟨hp.1 a, hp.2 a⟩)
    have hxd : iterMap dC s a x = 0 := by
      rw [← h0.dIter_eq dC s, pairIter_dIter]
      have h1 : -dIter (M.d a) s a (φ a) = 0 := congrFun (congrArg Prod.fst hd) a
      have h2 : iterMap (F.app a) s a (φ a) + dIter (N.d a) s a (ψ a) = 0 :=
        congrFun (congrArg Prod.snd hd) a
      rw [h1, h2]
      exact map_zero e
    obtain ⟨y, hydeg, hyd⟩ := Fam.iter_exact dC _ _ (fun b z hz hdz => hex a b t z hz hdz)
      s a x hxdeg hxd
    have hydeg' : y ∈ iterDeg (C := C) (W := famProd (M.B a) (N.B a))
        (fun b u => (M.deg a b (u + 1)).prod (N.deg a b u)) s a (t - 1) :=
      h0.mem_iterDeg s a (t - 1) y (by simpa only [sub_add_cancel] using hydeg)
    let q := e.symm y
    have hqdeg : q.1 ∈ iterDeg (M.deg a) s a t ∧ q.2 ∈ iterDeg (N.deg a) s a (t - 1) := by
      have h1 := (pairIter_mem_iterDeg (D₁ := M.deg a) (D₂ := N.deg a) s a (t - 1) q.1 q.2).mp
        (by rw [show pairIter (M.B a) (N.B a) s a (q.1, q.2) = y from e.apply_symm_apply y]
            exact hydeg')
      exact ⟨by simpa only [sub_add_cancel] using h1.1, h1.2⟩
    have hqd : (-dIter (M.d a) s a q.1, iterMap (F.app a) s a q.1 + dIter (N.d a) s a q.2) =
        (φ a, ψ a) := e.injective (by
      rw [← pairIter_dIter, h0.dIter_eq dC s,
        show pairIter (M.B a) (N.B a) s a (q.1, q.2) = y from e.apply_symm_apply y]
      exact hyd)
    exact ⟨q, hqdeg, congrArg Prod.fst hqd, congrArg Prod.snd hqd⟩
  choose q hqdeg hqd1 hqd2 using hsol
  refine ⟨(fun a => (q a).1, fun a => (q a).2),
    ⟨fun a => by simpa only [sub_add_cancel] using (hqdeg a).1, fun a => (hqdeg a).2⟩,
    Prod.ext (funext hqd1) (funext hqd2)⟩

end DGCoeff.Hom

namespace Bimodule.Hom

section FieldQuasiIso

variable {K : Type} [Field K] {C : DGCat K} {P Q : Bimodule C C}

/-- **Objectwise quasi-isomorphism invariance over a field** (arbitrary dg source `C`): a strict
bimodule map `Φ : Bimodule.Hom P Q` whose components `Φ.app a b` are quasi-isomorphisms induces a
bijection on `Tower.Cohomology n` in every degree `n`. -/
theorem toTowerMap_cohomology_bijective_of_quasiIso (Φ : Bimodule.Hom P Q)
    (hΦ : ∀ a b, (Φ.app a b).QuasiIso) (n : ℤ) :
    Function.Bijective (Φ.toTowerMap.cohomology n) := by
  refine Φ.toDGCoeffHom.toTowerMap_cohomology_bijective_of_contraction (fun a b => ?_) n
  obtain ⟨hc, hct, hcdeg⟩ := ((Φ.app a b).acyclic_cone (hΦ a b)).exists_hPart_contraction
  let hc' : ((P.toDGCoeff.B a).X b × (Q.toDGCoeff.B a).X b) →ₗ[K]
      ((P.toDGCoeff.B a).X b × (Q.toDGCoeff.B a).X b) := hc
  refine ⟨hc', fun p => ?_, fun t p hp => ?_⟩
  · have hd : ∀ q : (P.obj a b).V × (Q.obj a b).V,
        famConeD (P.toDGCoeff.d a) (Q.toDGCoeff.d a) (Φ.toDGCoeffHom.app a) b q =
          (GComplex.cone (Φ.app a b)).d q :=
      fun ⟨x, y⟩ => (GComplex.cone_d_apply (Φ.app a b) x y).symm
    exact (congrArg₂ (· + ·) (hd (hc' p)) (congrArg hc' (hd p))).trans (hct p)
  · change p ∈ ((P.obj a b).hPart (t + 1)).prod ((Q.obj a b).hPart t) at hp
    rw [← GComplex.cone_hPart (Φ.app a b) t] at hp
    have := hcdeg t p hp
    rw [GComplex.cone_hPart (Φ.app a b) (t - 1), sub_add_cancel] at this
    exact this

/-- Linear equivalence on `Tower.Cohomology n` induced by an objectwise quasi-isomorphism over a
field. -/
noncomputable def toTowerMapCohomologyEquivOfQuasiIso (Φ : Bimodule.Hom P Q)
    (hΦ : ∀ a b, (Φ.app a b).QuasiIso) (n : ℤ) :
    P.toDGCoeff.tower.Cohomology n ≃ₗ[K] Q.toDGCoeff.tower.Cohomology n :=
  LinearEquiv.ofBijective _ (Φ.toTowerMap_cohomology_bijective_of_quasiIso hΦ n)

end FieldQuasiIso

section LinearQuasiIso

variable {C : DGCat k} {P Q : Bimodule C C}

/-- **Objectwise quasi-isomorphism invariance over a linear source** (any commutative ring `k`):
if `C` is linear with projective arrow modules and `Φ : Bimodule.Hom P Q` is an objectwise
quasi-isomorphism, then `Φ.toTowerMap` induces a bijection on `Tower.Cohomology n` in every
degree `n`. -/
theorem toTowerMap_cohomology_bijective_of_quasiIso_linear (hC : C.IsLinear)
    [hP : ∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    (Φ : Bimodule.Hom P Q) (hΦ : ∀ a b, (Φ.app a b).QuasiIso) (n : ℤ) :
    Function.Bijective (Φ.toTowerMap.cohomology n) := by
  have : ∀ a b : C.toDGLin.Obj, Module.Projective k (C.toDGLin.Hom a b) := hP
  refine Φ.toDGCoeffHom.toTowerMap_cohomology_bijective_of_degree0_exact hC.degree0
    (fun a b t z hz hdz => ?_) n
  have hconeD : ∀ u : (P.obj a b).V × (Q.obj a b).V,
      famConeD (P.toDGCoeff.d a) (Q.toDGCoeff.d a) (Φ.toDGCoeffHom.app a) b u =
        (GComplex.cone (Φ.app a b)).d u :=
    fun ⟨x, y⟩ => (GComplex.cone_d_apply (Φ.app a b) x y).symm
  have hdz' : (GComplex.cone (Φ.app a b)).d z = 0 := (hconeD z).symm.trans hdz
  obtain ⟨w₀, hw₀⟩ := ((Φ.app a b).acyclic_cone (hΦ a b)).cycle_bounds z hdz'
  change z ∈ ((P.obj a b).hPart (t + 1)).prod ((Q.obj a b).hPart t) at hz
  rw [← GComplex.cone_hPart (Φ.app a b) t] at hz
  obtain ⟨w, hw, hdw⟩ := (GComplex.cone (Φ.app a b)).exists_primitive_of_mem_hPart hz w₀ hw₀
  rw [GComplex.cone_hPart (Φ.app a b) (t - 1), sub_add_cancel] at hw
  exact ⟨w, hw, (hconeD w).trans hdw⟩

end LinearQuasiIso

end Bimodule.Hom

/-! ### Column-0 cocycles of a `DGCoeff` -/

namespace DGCoeff

variable {C : DGLinCat k} (M : DGCoeff C)

/-- A family `x a ∈ M.B a a` placed in column `0` of `M.tower.Tot`. -/
def col0Tot (x : ∀ a, (M.B a).X a) : M.tower.Tot
  | 0 => x
  | _ + 1 => 0

theorem col0Tot_mem {x : ∀ a, (M.B a).X a} (hdeg : ∀ a, x a ∈ M.deg a a 0) :
    M.col0Tot x ∈ M.tower.totDeg 0
  | 0 => fun a => by rw [Nat.cast_zero, sub_zero]; exact hdeg a
  | _ + 1 => zero_mem _

theorem col0Tot_D {x : ∀ a, (M.B a).X a} (hd : ∀ a, M.d a a (x a) = 0)
    (hsgn : ∀ a, M.sgn a a (x a) = x a)
    (hnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a)) :
    M.tower.D (M.col0Tot x) = 0 := by
  funext s
  rcases s with _ | _ | s
  · rw [Tower.D_zero]
    exact funext hd
  · rw [Tower.D_succ]
    simp only [col0Tot, map_zero, smul_zero, zero_add]
    funext a a'; ext f
    change (M.r a' (C.even a a' f) (x a') + M.r a' (C.odd a a' f) (M.sgn a' a' (x a'))) +
      (-M.l a f (x a)) = 0
    rw [hsgn, ← LinearMap.add_apply, ← map_add,
      show C.even a a' f + C.odd a a' f = f from sub_add_cancel _ _, hnat, add_neg_cancel]
  · simp [Tower.D_succ, col0Tot]

/-- The cohomology class in `M.tower.H0` of a strictly natural closed degree-`0` family. -/
def col0H0 (x : ∀ a, (M.B a).X a) (hdeg : ∀ a, x a ∈ M.deg a a 0)
    (hd : ∀ a, M.d a a (x a) = 0) (hsgn : ∀ a, M.sgn a a (x a) = x a)
    (hnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a)) : M.tower.H0 :=
  M.tower.classOf ⟨M.col0Tot x,
    Submodule.mem_inf.mpr ⟨M.col0Tot_mem hdeg, LinearMap.mem_ker.mpr (M.col0Tot_D hd hsgn hnat)⟩⟩

theorem col0H0_add {x y : ∀ a, (M.B a).X a}
    (hxdeg : ∀ a, x a ∈ M.deg a a 0) (hxd : ∀ a, M.d a a (x a) = 0)
    (hxsgn : ∀ a, M.sgn a a (x a) = x a)
    (hxnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a))
    (hydeg : ∀ a, y a ∈ M.deg a a 0) (hyd : ∀ a, M.d a a (y a) = 0)
    (hysgn : ∀ a, M.sgn a a (y a) = y a)
    (hynat : ∀ a a' (f : C.Hom a a'), M.r a' f (y a') = M.l a f (y a)) :
    M.col0H0 (fun a => x a + y a) (fun a => add_mem (hxdeg a) (hydeg a))
      (fun a => by rw [map_add, hxd, hyd, add_zero])
      (fun a => by rw [map_add, hxsgn, hysgn])
      (fun a a' f => by rw [map_add, map_add, hxnat, hynat]) =
      M.col0H0 x hxdeg hxd hxsgn hxnat + M.col0H0 y hydeg hyd hysgn hynat := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_add]
  congr 1; apply Subtype.ext; funext s
  cases s with
  | zero => rfl
  | succ s => exact (add_zero _).symm

theorem col0H0_smul (c : k) {x : ∀ a, (M.B a).X a}
    (hxdeg : ∀ a, x a ∈ M.deg a a 0) (hxd : ∀ a, M.d a a (x a) = 0)
    (hxsgn : ∀ a, M.sgn a a (x a) = x a)
    (hxnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a)) :
    M.col0H0 (fun a => c • x a) (fun a => Submodule.smul_mem _ c (hxdeg a))
      (fun a => by rw [map_smul, hxd, smul_zero])
      (fun a => by rw [map_smul, hxsgn])
      (fun a a' f => by rw [map_smul, map_smul, hxnat]) =
      c • M.col0H0 x hxdeg hxd hxsgn hxnat := by
  change Submodule.Quotient.mk _ = c • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul]
  congr 1; apply Subtype.ext; funext s
  cases s with
  | zero => rfl
  | succ s => exact (smul_zero c).symm

theorem restrictMap_col0H0 {I : Type} (ι : I → C.Obj) {x : ∀ a, (M.B a).X a}
    (hxdeg : ∀ a, x a ∈ M.deg a a 0) (hxd : ∀ a, M.d a a (x a) = 0)
    (hxsgn : ∀ a, M.sgn a a (x a) = x a)
    (hxnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a)) :
    (M.restrictMap ι).cohomology 0 (M.col0H0 x hxdeg hxd hxsgn hxnat) =
      (M.restrict ι).col0H0 (fun i => x (ι i)) (fun i => hxdeg (ι i)) (fun i => hxd (ι i))
        (fun i => hxsgn (ι i)) (fun i i' f => hxnat (ι i) (ι i') f) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; funext s
  cases s with
  | zero => rfl
  | succ s =>
    funext i
    exact map_zero (resIter (M.B (ι i)) ι (s + 1) i)

theorem toTowerMap_col0H0 {N : DGCoeff C} (F : Hom M N) {x : ∀ a, (M.B a).X a}
    (hxdeg : ∀ a, x a ∈ M.deg a a 0) (hxd : ∀ a, M.d a a (x a) = 0)
    (hxsgn : ∀ a, M.sgn a a (x a) = x a)
    (hxnat : ∀ a a' (f : C.Hom a a'), M.r a' f (x a') = M.l a f (x a)) :
    F.toTowerMap.cohomology 0 (M.col0H0 x hxdeg hxd hxsgn hxnat) =
      N.col0H0 (fun a => F.app a a (x a))
        (fun a => F.app_deg a a 0 _ (hxdeg a))
        (fun a => by rw [← F.app_d, hxd, map_zero])
        (fun a => by rw [← F.app_sgn, hxsgn])
        (fun a a' f => by rw [← F.app_r, ← F.app_l, hxnat]) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext; funext s
  cases s with
  | zero => rfl
  | succ s =>
    funext a
    exact map_zero (iterMap (F.app a) (s + 1) a)

end DGCoeff

/-! ### Full dg subcategories, strict natural transformations, and canonical maps to `Tower.H0` -/

end Strict

namespace DGCat

variable {I : Type}

/-- The full dg subcategory of `C` on a family of objects `ι : I → C.Obj`. -/
abbrev full (C : DGCat k) (ι : I → C.Obj) : DGCat k where
  Obj := I
  Hom i i' := C.Hom (ι i) (ι i')
  comp i i' i'' := C.comp (ι i) (ι i') (ι i'')
  id i := C.id (ι i)
  id_deg i := C.id_deg (ι i)
  id_closed i := C.id_closed (ι i)
  id_comp i i' := C.id_comp (ι i) (ι i')
  comp_id i i' := C.comp_id (ι i) (ι i')
  assoc i i' i'' i''' := C.assoc (ι i) (ι i') (ι i'') (ι i''')

/-- The dg linear category of a full dg subcategory is the full dg linear subcategory. -/
theorem toDGLin_full (C : DGCat k) (ι : I → C.Obj) :
    (C.full ι).toDGLin = C.toDGLin.full ι := rfl

/-- Restrict a dg functor to a full dg subcategory. -/
abbrev DGFunctor.restrict {C C' : DGCat k} (F : DGFunctor C C') (ι : I → C.Obj) :
    DGFunctor (C.full ι) C' where
  obj i := F.obj (ι i)
  map i i' := F.map (ι i) (ι i')
  map_id i := F.map_id (ι i)
  map_comp i i' i'' f g := F.map_comp (ι i) (ι i') (ι i'') f g

end DGCat

namespace Strict

open DGCat GComplex Fam

/-- Restricting `natDGCoeff U V` to `ι` is `natDGCoeff (U.restrict ι) (V.restrict ι)`. -/
theorem natDGCoeff_restrict {C C' : DGCat k} {I : Type} (U V : DGFunctor C C') (ι : I → C.Obj) :
    (natDGCoeff U V).restrict ι = natDGCoeff (U.restrict ι) (V.restrict ι) := rfl

/-- A strict degree-`0` natural transformation between two dg functors `U V : C → C'` (over an
arbitrary dg category `C`): closed components `app a : U a → V a` of homological degree `0`
commuting strictly with all arrows of `C`. -/
structure StrictNatTrans {C C' : DGCat k} (U V : DGFunctor C C') where
  /-- The components. -/
  app : ∀ a, (C'.Hom (U.obj a) (V.obj a)).V
  closed : ∀ a, (C'.Hom (U.obj a) (V.obj a)).d (app a) = 0
  mem_hPart : ∀ a, app a ∈ (C'.Hom (U.obj a) (V.obj a)).hPart 0
  natural : ∀ a b (f : (C.Hom a b).V),
    (C'.comp (U.obj a) (U.obj b) (V.obj b)).f (app b ⊗ₜ (U.map a b).f f) =
      (C'.comp (U.obj a) (V.obj a) (V.obj b)).f ((V.map a b).f f ⊗ₜ app a)

namespace StrictNatTrans

variable {C C' : DGCat k} {U V : DGFunctor C C'}

@[ext] theorem ext {η θ : StrictNatTrans U V} (h : ∀ a, η.app a = θ.app a) : η = θ := by
  cases η; cases θ; congr; exact funext h

instance : Zero (StrictNatTrans U V) where
  zero :=
    { app := fun _ => 0
      closed := fun _ => map_zero _
      mem_hPart := fun _ => zero_mem _
      natural := fun a b f => by
        change C'.compL _ _ _ 0 ((U.map a b).f f) = C'.compL _ _ _ ((V.map a b).f f) 0
        rw [map_zero, LinearMap.zero_apply, map_zero] }

instance : Add (StrictNatTrans U V) where
  add η θ :=
    { app := fun a => η.app a + θ.app a
      closed := fun a => by rw [map_add, η.closed, θ.closed, add_zero]
      mem_hPart := fun a => add_mem (η.mem_hPart a) (θ.mem_hPart a)
      natural := fun a b f => by
        change C'.compL _ _ _ (η.app b + θ.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (η.app a + θ.app a)
        rw [map_add, LinearMap.add_apply, map_add]
        exact congrArg₂ (· + ·) (η.natural a b f) (θ.natural a b f) }

instance : Neg (StrictNatTrans U V) where
  neg η :=
    { app := fun a => -η.app a
      closed := fun a => by rw [map_neg, η.closed, neg_zero]
      mem_hPart := fun a => neg_mem (η.mem_hPart a)
      natural := fun a b f => by
        change C'.compL _ _ _ (-η.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (-η.app a)
        rw [map_neg, LinearMap.neg_apply, map_neg]
        exact congrArg Neg.neg (η.natural a b f) }

instance : Sub (StrictNatTrans U V) where
  sub η θ :=
    { app := fun a => η.app a - θ.app a
      closed := fun a => by rw [map_sub, η.closed, θ.closed, sub_self]
      mem_hPart := fun a => sub_mem (η.mem_hPart a) (θ.mem_hPart a)
      natural := fun a b f => by
        change C'.compL _ _ _ (η.app b - θ.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (η.app a - θ.app a)
        rw [map_sub, LinearMap.sub_apply, map_sub]
        exact congrArg₂ (· - ·) (η.natural a b f) (θ.natural a b f) }

instance : SMul k (StrictNatTrans U V) where
  smul c η :=
    { app := fun a => c • η.app a
      closed := fun a => by rw [map_smul, η.closed, smul_zero]
      mem_hPart := fun a => Submodule.smul_mem _ c (η.mem_hPart a)
      natural := fun a b f => by
        change C'.compL _ _ _ (c • η.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (c • η.app a)
        rw [map_smul, LinearMap.smul_apply, map_smul]
        exact congrArg (c • ·) (η.natural a b f) }

instance : SMul ℕ (StrictNatTrans U V) where
  smul n η :=
    { app := fun a => n • η.app a
      closed := fun a => by rw [map_nsmul, η.closed, smul_zero]
      mem_hPart := fun a => nsmul_mem (η.mem_hPart a) n
      natural := fun a b f => by
        change C'.compL _ _ _ (n • η.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (n • η.app a)
        rw [map_nsmul, LinearMap.smul_apply, map_nsmul]
        exact congrArg (n • ·) (η.natural a b f) }

instance : SMul ℤ (StrictNatTrans U V) where
  smul n η :=
    { app := fun a => n • η.app a
      closed := fun a => by rw [map_zsmul, η.closed, smul_zero]
      mem_hPart := fun a => zsmul_mem (η.mem_hPart a) n
      natural := fun a b f => by
        change C'.compL _ _ _ (n • η.app b) ((U.map a b).f f) =
          C'.compL _ _ _ ((V.map a b).f f) (n • η.app a)
        rw [map_zsmul, LinearMap.smul_apply, map_zsmul]
        exact congrArg (n • ·) (η.natural a b f) }

theorem app_injective :
    Function.Injective (StrictNatTrans.app (U := U) (V := V)) :=
  fun _ _ h => ext (congrFun h)

instance : AddCommGroup (StrictNatTrans U V) :=
  app_injective.addCommGroup StrictNatTrans.app rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module k (StrictNatTrans U V) :=
  app_injective.module k
    { toFun := StrictNatTrans.app, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ => rfl)

/-- Restrict a strict natural transformation to a full dg subcategory. -/
def restrict {I : Type} (η : StrictNatTrans U V) (ι : I → C.Obj) :
    StrictNatTrans (U.restrict ι) (V.restrict ι) where
  app i := η.app (ι i)
  closed i := η.closed (ι i)
  mem_hPart i := η.mem_hPart (ι i)
  natural i i' f := η.natural (ι i) (ι i') f

/-- The column-`0` cochain in `(natDGCoeff U V).tower.Tot` associated to a strict natural
transformation. -/
noncomputable def toTot (η : StrictNatTrans U V) : (natDGCoeff U V).tower.Tot :=
  (natDGCoeff U V).col0Tot η.app

theorem toTot_mem (η : StrictNatTrans U V) : η.toTot ∈ (natDGCoeff U V).tower.totDeg 0 :=
  (natDGCoeff U V).col0Tot_mem η.mem_hPart

theorem toTot_D (η : StrictNatTrans U V) : (natDGCoeff U V).tower.D η.toTot = 0 :=
  (natDGCoeff U V).col0Tot_D η.closed (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a))
    η.natural

/-- **Canonical map from strict natural transformations into `Tower.H0`** of `natDGCoeff U V`. -/
noncomputable def toTowerH0 : StrictNatTrans U V →ₗ[k] (natDGCoeff U V).tower.H0 where
  toFun η := (natDGCoeff U V).col0H0 η.app η.mem_hPart η.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)) η.natural
  map_add' η θ := (natDGCoeff U V).col0H0_add η.mem_hPart η.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)) η.natural
    θ.mem_hPart θ.closed (fun a => GComplex.sgn_of_mem_hPart_zero _ (θ.mem_hPart a)) θ.natural
  map_smul' c η := (natDGCoeff U V).col0H0_smul c η.mem_hPart η.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)) η.natural

/-- `StrictNatTrans.toTowerH0` is compatible with restriction to any full subcategory of
generators `ι`. -/
theorem restrictMap_toTowerH0 {I : Type} (η : StrictNatTrans U V) (ι : I → C.Obj) :
    ((natDGCoeff U V).restrictMap ι).cohomology 0 (toTowerH0 η) =
      toTowerH0 (η.restrict ι) :=
  (natDGCoeff U V).restrictMap_col0H0 ι η.mem_hPart η.closed
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (η.mem_hPart a)) η.natural

end StrictNatTrans

namespace Bimodule.Hom

variable {C : DGCat k} {P Q : Bimodule C C}

/-- The column-`0` cochain in `P.toDGCoeff.tower.Tot` associated to a strict bimodule map
`C(-, -) → P` out of the diagonal bimodule, given by evaluating at `C.id a`. -/
noncomputable def diagonalToTot (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    P.toDGCoeff.tower.Tot :=
  P.toDGCoeff.col0Tot fun a => (Φ.app a a).f (C.id a)

theorem diagonal_mem (Φ : Bimodule.Hom (Bimodule.diagonal C) P) (a : C.Obj) :
    (Φ.app a a).f (C.id a) ∈ (P.obj a a).hPart 0 :=
  Submodule.mem_iSup_of_mem 0 ((Φ.app a a).deg_le 0 0 (C.id_deg a))

theorem diagonal_d (Φ : Bimodule.Hom (Bimodule.diagonal C) P) (a : C.Obj) :
    (P.obj a a).d ((Φ.app a a).f (C.id a)) = 0 :=
  ((Φ.app a a).comm_apply (C.id a)).symm.trans
    ((congrArg (Φ.app a a).f (C.id_closed a)).trans (map_zero _))

theorem diagonal_nat (Φ : Bimodule.Hom (Bimodule.diagonal C) P) (a a' : C.Obj)
    (f : (C.Hom a a').V) :
    P.toDGCoeff.r a' f ((Φ.app a' a').f (C.id a')) =
      P.toDGCoeff.l a f ((Φ.app a a).f (C.id a)) :=
  calc
    ((P.right a').act a a').f ((Φ.app a' a').f (C.id a') ⊗ₜ f)
      = (Φ.app a a').f ((C.comp a a' a').f (C.id a' ⊗ₜ f)) :=
        (Φ.natural_right a a' a' (C.id a') f).symm
    _ = (Φ.app a a').f ((C.comp a a a').f (f ⊗ₜ C.id a)) :=
        congrArg (Φ.app a a').f ((C.id_comp a a' f).trans (C.comp_id a a' f).symm)
    _ = (P.act a a a').f (f ⊗ₜ (Φ.app a a).f (C.id a)) :=
        Φ.natural_left a a a' f (C.id a)

theorem diagonalToTot_mem (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    Φ.diagonalToTot ∈ P.toDGCoeff.tower.totDeg 0 :=
  P.toDGCoeff.col0Tot_mem (diagonal_mem Φ)

theorem diagonalToTot_D (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    P.toDGCoeff.tower.D Φ.diagonalToTot = 0 :=
  P.toDGCoeff.col0Tot_D (diagonal_d Φ)
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (diagonal_mem Φ a)) (diagonal_nat Φ)

/-- **Canonical class in `P.toDGCoeff.tower.H0`** of a strict bimodule map `C(-, -) → P`. -/
noncomputable def diagonalToTowerH0 (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    P.toDGCoeff.tower.H0 :=
  P.toDGCoeff.col0H0 (fun a => (Φ.app a a).f (C.id a)) (diagonal_mem Φ) (diagonal_d Φ)
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (diagonal_mem Φ a)) (diagonal_nat Φ)

/-- Naturality of `diagonalToTowerH0` under postcomposition with a strict bimodule map `P → Q`. -/
theorem toTowerMap_diagonalToTowerH0 (Ψ : Bimodule.Hom P Q)
    (Φ : Bimodule.Hom (Bimodule.diagonal C) P) :
    Ψ.toTowerMap.cohomology 0 Φ.diagonalToTowerH0 = (Ψ.comp Φ).diagonalToTowerH0 :=
  P.toDGCoeff.toTowerMap_col0H0 Ψ.toDGCoeffHom (diagonal_mem Φ) (diagonal_d Φ)
    (fun a => GComplex.sgn_of_mem_hPart_zero _ (diagonal_mem Φ a)) (diagonal_nat Φ)

end Bimodule.Hom

end Strict

end ExoticS4
