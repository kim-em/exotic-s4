/-
Risk spike R19, Part A (node II.19, Lemma 6.6): the chain-level diagonal bimodule cofiber
`cofib(Δ_A → Δ_a)`, its 4-term total-cohomology exact sequence, and the two adjacent symbol-ring
actions on `H^* cofib(Δ_A → Δ_a)(x, y)` (X l.3274-3282, 3468-3476; F l.2995-3000, 3180-3184).
-/
module

public import Mathlib
public import ExoticS4.Lib.Strict.Bimodule

/-!
# R19 (Part A): Inserted diagonal cofiber and its adjacent symbol-ring actions

1. `pullbackDiagonal`, `diagonalMap`, `diagonalCofiber`: constructs the pullback diagonal
   `Δ_a(x, y) = A^a(j x, j y)`, the strict bimodule map `Δ_A → Δ_a`, and the inserted cofiber
   `cofib(Δ_A → Δ_a)` as a `Strict.Bimodule A A` with objectwise values `GComplex.cone (j.map x y)`.
2. `coneConnecting`, `exact_mapH_coneIncl`, `exact_coneIncl_coneConnecting`,
   `exact_coneConnecting_mapH`: the 4-term exact sequence on total cohomology `GComplex.H`.
3. `EvenSymbolData`, `adjacentPairActionM0`, `adjacentPairActionMa`, `adjacentPairActionCone`,
   `cone_exact_sequence_intertwines`: chain-homotopy invariance of closed bidegree-`(0, 0)`
   endomorphism actions on `GComplex.cone (j.map x y)` and `(S ⊗[k] S)`-linearity of the cone
   exact sequence under the two adjacent symbol-ring maps.
-/

@[expose] public section

namespace ExoticS4.Spikes.R19

open TensorProduct DGCat

/-! ## 1. Chain-level diagonal bimodule map and inserted cofiber (`X l.3468-3472`) -/

section BimoduleCofiber

variable {k : Type} [CommRing k] {A Aa : DGCat k}

/-- The pullback diagonal bimodule `Δ_a(x, y) = A^a(j x, j y)` along a dg functor `j : A → A^a`
(X l.3471-3472; F l.3180-3182). -/
def pullbackDiagonal (j : DGFunctor A Aa) : Strict.Bimodule A A where
  right y := j.restrictRight (Aa.coyoneda (j.obj y))
  act x y z :=
    { f := (Aa.comp (j.obj x) (j.obj y) (j.obj z)).f ∘ₗ
        TensorProduct.map (j.map y z).f LinearMap.id
      comm := ((Aa.comp (j.obj x) (j.obj y) (j.obj z)).comp
        ((j.map y z).tensorMap (GComplex.Hom.id _))).comm
      deg_le := ((Aa.comp (j.obj x) (j.obj y) (j.obj z)).comp
        ((j.map y z).tensorMap (GComplex.Hom.id _))).deg_le }
  id_act x y u := by
    let u' : (Aa.Hom (j.obj x) (j.obj y)).V := u
    change (Aa.comp (j.obj x) (j.obj y) (j.obj y)).f ((j.map y y).f (A.id y) ⊗ₜ[k] u') = u'
    rw [j.map_id, Aa.id_comp]
  act_act x y z w g h u := by
    let u' : (Aa.Hom (j.obj x) (j.obj y)).V := u
    change (Aa.comp (j.obj x) (j.obj z) (j.obj w)).f
        ((j.map z w).f h ⊗ₜ[k]
          (Aa.comp (j.obj x) (j.obj y) (j.obj z)).f ((j.map y z).f g ⊗ₜ[k] u')) =
      (Aa.comp (j.obj x) (j.obj y) (j.obj w)).f
        ((j.map y w).f ((A.comp y z w).f (h ⊗ₜ[k] g)) ⊗ₜ[k] u')
    rw [j.map_comp, Aa.assoc]
  commute x' x y z g u f := by
    let u' : (Aa.Hom (j.obj x) (j.obj y)).V := u
    change (Aa.comp (j.obj x') (j.obj y) (j.obj z)).f
        ((j.map y z).f g ⊗ₜ[k]
          (Aa.comp (j.obj x') (j.obj x) (j.obj y)).f (u' ⊗ₜ[k] (j.map x' x).f f)) =
      (Aa.comp (j.obj x') (j.obj x) (j.obj z)).f
        ((Aa.comp (j.obj x) (j.obj y) (j.obj z)).f ((j.map y z).f g ⊗ₜ[k] u') ⊗ₜ[k]
          (j.map x' x).f f)
    exact (Aa.assoc (j.obj x') (j.obj x) (j.obj y) (j.obj z)
      ((j.map x' x).f f) u' ((j.map y z).f g)).symm

/-- The canonical strict bimodule map `δ : Δ_A → Δ_a` induced by `j : A → A^a` (X l.3470-3472). -/
def diagonalMap (j : DGFunctor A Aa) :
    Strict.Bimodule.Hom (Strict.Bimodule.diagonal A) (pullbackDiagonal j) where
  app x y :=
    show GComplex.Hom ((Strict.Bimodule.diagonal A).obj x y) ((pullbackDiagonal j).obj x y) from
      j.map x y
  natural_right x' x y u f := j.map_comp x' x y f u
  natural_left x y z g u := j.map_comp x y z u g

/-- **The inserted diagonal cofiber** `cofib(Δ_A → Δ_a)` as a strict `A`-`A` bimodule
(X l.3470-3472). At `(x, y)` its value is `GComplex.cone (j.map x y)`; its right slice at `y`
is `j.rightCofiber y` and its left slice at `x` is `j.leftCofiber x`. -/
def diagonalCofiber (j : DGFunctor A Aa) : Strict.Bimodule A A where
  right y := j.rightCofiber y
  act x y z := (j.leftCofiber x).act y z
  id_act x y u := (j.leftCofiber x).id_act y u
  act_act x y z w g h u := (j.leftCofiber x).act_act y z w g h u
  commute x' x y z g u f := by
    obtain ⟨u₀, u₁⟩ := u
    let u₀' : (A.Hom x y).V := u₀
    let u₁' : (Aa.Hom (j.obj x) (j.obj y)).V := u₁
    have hL :
        (((j.leftCofiber x').act y z).f
          (g ⊗ₜ[k] (((j.rightCofiber y).act x' x).f ((u₀, u₁) ⊗ₜ[k] f)))) =
        (A.compL x' y z ((A.Hom y z).sgn g) (A.compL x' x y u₀' f),
          Aa.compL (j.obj x') (j.obj y) (j.obj z) ((j.map y z).f g)
            (Aa.compL (j.obj x') (j.obj x) (j.obj y) u₁' ((j.map x' x).f f))) := rfl
    have hR :
        (((j.rightCofiber z).act x' x).f
          ((((j.leftCofiber x).act y z).f (g ⊗ₜ[k] (u₀, u₁))) ⊗ₜ[k] f)) =
        (A.compL x' x z (A.compL x y z ((A.Hom y z).sgn g) u₀') f,
          Aa.compL (j.obj x') (j.obj x) (j.obj z)
            (Aa.compL (j.obj x) (j.obj y) (j.obj z) ((j.map y z).f g) u₁')
            ((j.map x' x).f f)) := rfl
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine Prod.ext ?_ ?_
    · exact (A.assoc x' x y z f u₀' ((A.Hom y z).sgn g)).symm
    · exact (Aa.assoc (j.obj x') (j.obj x) (j.obj y) (j.obj z)
        ((j.map x' x).f f) u₁' ((j.map y z).f g)).symm

theorem diagonalCofiber_obj (j : DGFunctor A Aa) (x y : A.Obj) :
    (diagonalCofiber j).obj x y = GComplex.cone (j.map x y) := rfl

end BimoduleCofiber

/-! ## 2. Total-cohomology exact sequence of a cone and the two adjacent symbol-ring actions -/

section ConeExactAndSymbols

variable {k : Type} [CommRing k]

theorem cone_d_eq_zero_iff {X Y : GComplex k} (φ : GComplex.Hom X Y) (x : X.V) (y : Y.V) :
    (GComplex.cone φ).d (x, y) = 0 ↔ X.d x = 0 ∧ φ.f x + Y.d y = 0 := by
  rw [GComplex.cone_d_apply, Prod.mk_eq_zero, neg_eq_zero]

/-- The connecting map `(cone φ).H →ₗ[k] X.H` on total cohomology (`[(x, y)] ↦ [x]`), shifting
homological degree by `+1`. Total cohomology carries the ungraded symbol action (F l.2999-3000). -/
def coneConnecting {X Y : GComplex k} (φ : GComplex.Hom X Y) : (GComplex.cone φ).H →ₗ[k] X.H :=
  Submodule.mapQ _ _
    ((LinearMap.fst k X.V Y.V).restrict (p := (GComplex.cone φ).cocycles) (q := X.cocycles)
      (fun p hp => by
        obtain ⟨x, y⟩ := p
        have hp' : (GComplex.cone φ).d (x, y) = 0 := hp
        exact ((cone_d_eq_zero_iff φ x y).mp hp').1))
    (by
      rintro ⟨⟨x, y⟩, hxy⟩ ⟨⟨x', y'⟩, heq⟩
      refine ⟨-x', ?_⟩
      have heq' : (GComplex.cone φ).d (x', y') = (x, y) := heq
      rw [GComplex.cone_d_apply] at heq'
      have hx : -X.d x' = x := congrArg Prod.fst heq'
      simpa [map_neg] using hx)

@[simp] theorem coneConnecting_cls {X Y : GComplex k} (φ : GComplex.Hom X Y)
    (x : X.V) (y : Y.V) (hxy : (GComplex.cone φ).d (x, y) = 0) :
    coneConnecting φ ((GComplex.cone φ).cls (x, y) hxy) =
      X.cls x ((cone_d_eq_zero_iff φ x y).mp hxy).1 := rfl

/-- Exactness of `X.H →^{φ.mapH} Y.H →^{(coneIncl φ).mapH} (cone φ).H` over any `CommRing k`. -/
theorem exact_mapH_coneIncl {X Y : GComplex k} (φ : GComplex.Hom X Y) :
    Function.Exact φ.mapH (GComplex.coneIncl φ).mapH := by
  intro η
  obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls η
  constructor
  · intro h0
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at h0
    obtain ⟨⟨x', y'⟩, he⟩ := h0
    rw [GComplex.cone_d_apply] at he
    have hx' : X.d x' = 0 := by simpa [GComplex.coneIncl] using congrArg Prod.fst he
    have hy' : φ.f x' + Y.d y' = y := by simpa [GComplex.coneIncl] using congrArg Prod.snd he
    refine ⟨X.cls x' hx', ?_⟩
    rw [GComplex.Hom.mapH_cls]
    exact Y.cls_eq_of_sub_eq_d (φ.map_closed hx') hy (-y') (by rw [map_neg, ← hy']; abel)
  · rintro ⟨ξ, hξ⟩
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [← hξ, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
    refine ⟨(x, 0), ?_⟩
    rw [GComplex.cone_d_apply]
    simp [GComplex.coneIncl, hx]

/-- Exactness of `Y.H →^{(coneIncl φ).mapH} (cone φ).H →^{coneConnecting φ} X.H`. -/
theorem exact_coneIncl_coneConnecting {X Y : GComplex k} (φ : GComplex.Hom X Y) :
    Function.Exact (GComplex.coneIncl φ).mapH (coneConnecting φ) := by
  intro ζ
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := GComplex.exists_cls ζ
  have hxy' := (cone_d_eq_zero_iff φ x y).mp hxy
  constructor
  · intro h0
    rw [coneConnecting_cls, GComplex.cls_eq_zero_iff_exists] at h0
    obtain ⟨x', hx'⟩ := h0
    have hy_closed : Y.d (y + φ.f x') = 0 := by
      rw [map_add, ← φ.comm_apply, hx', add_comm, hxy'.2]
    refine ⟨Y.cls (y + φ.f x') hy_closed, ?_⟩
    rw [GComplex.Hom.mapH_cls]
    refine (GComplex.cone φ).cls_eq_of_sub_eq_d _ hxy (x', 0) ?_
    rw [GComplex.cone_d_apply]
    simp [GComplex.coneIncl, hx']
  · rintro ⟨η, hη⟩
    obtain ⟨y₀, hy₀, rfl⟩ := GComplex.exists_cls η
    rw [← hη, GComplex.Hom.mapH_cls, coneConnecting_cls]
    exact (GComplex.cls_eq_zero_iff_exists X 0 (map_zero _)).mpr ⟨0, map_zero _⟩

/-- Exactness of `(cone φ).H →^{coneConnecting φ} X.H →^{φ.mapH} Y.H`. -/
theorem exact_coneConnecting_mapH {X Y : GComplex k} (φ : GComplex.Hom X Y) :
    Function.Exact (coneConnecting φ) φ.mapH := by
  intro ξ
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  constructor
  · intro h0
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at h0
    obtain ⟨y, hy⟩ := h0
    have hc : (GComplex.cone φ).d (x, -y) = 0 := by
      rw [GComplex.cone_d_apply, hx, map_neg, hy]
      simp
    exact ⟨(GComplex.cone φ).cls (x, -y) hc, rfl⟩
  · rintro ⟨ζ, hζ⟩
    obtain ⟨⟨x₀, y₀⟩, hxy₀, rfl⟩ := GComplex.exists_cls ζ
    have hxy₀' := (cone_d_eq_zero_iff φ x₀ y₀).mp hxy₀
    rw [← hζ, coneConnecting_cls, GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
    refine ⟨-y₀, ?_⟩
    rw [map_neg]
    calc
      -Y.d y₀ = φ.f x₀ - (φ.f x₀ + Y.d y₀) := by abel
      _ = φ.f x₀ := by rw [hxy₀'.2, sub_zero]

/-- Commutative symbol data in bidegree `(0, 0)` on a single object `x` of a dg category. -/
structure EvenObjSymbol (k : Type) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (C : DGCat k) (x : C.Obj) where
  /-- Chosen linear representatives of the word readings at the object (F 2995–2997). -/
  rep : S →ₗ[k] (C.Hom x x).V
  rep_deg : ∀ s, rep s ∈ (C.Hom x x).deg 0 0
  rep_closed : ∀ s, (C.Hom x x).d (rep s) = 0
  rep_one : ∃ h, (C.Hom x x).d h = rep 1 - C.id x
  rep_mul : ∀ s₁ s₂, ∃ h, (C.Hom x x).d h = rep (s₁ * s₂) - C.compL x x x (rep s₁) (rep s₂)

/-- Pushforward of bidegree-`(0, 0)` symbol data at `x` along a dg functor `j : A → A^a`. -/
def EvenObjSymbol.map {S : Type*} [CommRing S] [Algebra k S] {A Aa : DGCat k} {x : A.Obj}
    (sx : EvenObjSymbol k S A x) (j : DGFunctor A Aa) : EvenObjSymbol k S Aa (j.obj x) where
  rep := (j.map x x).f ∘ₗ sx.rep
  rep_deg s := (j.map x x).deg_le 0 0 (sx.rep_deg s)
  rep_closed s := (j.map x x).map_closed (sx.rep_closed s)
  rep_one := by
    obtain ⟨h, hh⟩ := sx.rep_one
    refine ⟨(j.map x x).f h, ?_⟩
    rw [← (j.map x x).comm_apply, hh, map_sub, j.map_id]
    rfl
  rep_mul s₁ s₂ := by
    obtain ⟨h, hh⟩ := sx.rep_mul s₁ s₂
    refine ⟨(j.map x x).f h, ?_⟩
    rw [← (j.map x x).comm_apply, hh, map_sub, A.compL_apply, j.map_comp, ← Aa.compL_apply]
    rfl

/-- Commutative symbol data in bidegree `(0, 0)` on the objects of a dg category `A`, representing
the regular paired-sweep operators on `V(Σ)` (X l.3274-3282; F l.2995-2999). The ring laws hold up
to coboundary, matching `SweepTheory` (`ExoticS4/Lib/Gluing/Sweep.lean`). -/
structure EvenSymbolData (k : Type) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (A : DGCat k) where
  /-- Chosen closed bidegree-`(0, 0)` representative of each symbol on each object. -/
  rep : ∀ x : A.Obj, S →ₗ[k] (A.Hom x x).V
  rep_deg : ∀ x s, rep x s ∈ (A.Hom x x).deg 0 0
  rep_closed : ∀ x s, (A.Hom x x).d (rep x s) = 0
  rep_one : ∀ x, ∃ h, (A.Hom x x).d h = rep x 1 - A.id x
  rep_mul : ∀ x s₁ s₂,
    ∃ h, (A.Hom x x).d h = rep x (s₁ * s₂) - A.compL x x x (rep x s₁) (rep x s₂)

/-- Restriction of `EvenSymbolData` to a single object `x : A.Obj`. -/
def EvenSymbolData.atObj {S : Type*} [CommRing S] [Algebra k S] {A : DGCat k}
    (sym : EvenSymbolData k S A) (x : A.Obj) : EvenObjSymbol k S A x where
  rep := sym.rep x
  rep_deg := sym.rep_deg x
  rep_closed := sym.rep_closed x
  rep_one := sym.rep_one x
  rep_mul := sym.rep_mul x

section DGBimoduleActions

variable {S : Type*} [CommRing S] [Algebra k S] {A Aa : DGCat k}

/-- Right (source) chain map on `A(x, y)` by a closed bidegree-`(0, 0)` endomorphism of `x`. -/
def sourceHomM0 (x y : A.Obj) (α : (A.Hom x x).V) (hα : (A.Hom x x).d α = 0)
    (hdeg : α ∈ (A.Hom x x).deg 0 0) : GComplex.Hom (A.Hom x y) (A.Hom x y) where
  f := (A.compL x x y).flip α
  comm := LinearMap.ext fun u => by
    change A.compL x x y ((A.Hom x y).d u) α = (A.Hom x y).d (A.compL x x y u α)
    rw [A.d_compL, hα, map_zero, add_zero]
  deg_le h q u hu := A.compL_mem x x y hu hdeg (add_zero h) (add_zero q)

/-- Left (target) chain map on `A(x, y)` by a closed bidegree-`(0, 0)` endomorphism of `y`. -/
def targetHomM0 (x y : A.Obj) (β : (A.Hom y y).V) (hβ : (A.Hom y y).d β = 0)
    (hdeg : β ∈ (A.Hom y y).deg 0 0) : GComplex.Hom (A.Hom x y) (A.Hom x y) where
  f := A.compL x y y β
  comm := LinearMap.ext fun u => by
    change A.compL x y y β ((A.Hom x y).d u) = (A.Hom x y).d (A.compL x y y β u)
    have hsgn : (A.Hom y y).sgn β = β := by
      rw [(A.Hom y y).sgn_deg 0 0 _ hdeg]; simp
    rw [A.d_compL, hβ, LinearMap.map_zero, LinearMap.zero_apply, zero_add, hsgn]
  deg_le h q u hu := A.compL_mem x y y hdeg hu (zero_add h) (zero_add q)

/-- Right (source) chain map on `A^a(j x, j y)` via `j.map x x`. -/
def sourceHomMa (j : DGFunctor A Aa) (x y : A.Obj) (α : (A.Hom x x).V)
    (hα : (A.Hom x x).d α = 0) (hdeg : α ∈ (A.Hom x x).deg 0 0) :
    GComplex.Hom (Aa.Hom (j.obj x) (j.obj y)) (Aa.Hom (j.obj x) (j.obj y)) :=
  sourceHomM0 (j.obj x) (j.obj y) ((j.map x x).f α)
    ((j.map x x).map_closed hα) ((j.map x x).deg_le 0 0 hdeg)

/-- Left (target) chain map on `A^a(j x, j y)` via `j.map y y`. -/
def targetHomMa (j : DGFunctor A Aa) (x y : A.Obj) (β : (A.Hom y y).V)
    (hβ : (A.Hom y y).d β = 0) (hdeg : β ∈ (A.Hom y y).deg 0 0) :
    GComplex.Hom (Aa.Hom (j.obj x) (j.obj y)) (Aa.Hom (j.obj x) (j.obj y)) :=
  targetHomM0 (j.obj x) (j.obj y) ((j.map y y).f β)
    ((j.map y y).map_closed hβ) ((j.map y y).deg_le 0 0 hdeg)

/-- Right (source) chain map on the inserted diagonal cofiber `cone (j.map x y)` (`X l.3470`). -/
def sourceHomCone (j : DGFunctor A Aa) (x y : A.Obj) (α : (A.Hom x x).V)
    (hα : (A.Hom x x).d α = 0) (hdeg : α ∈ (A.Hom x x).deg 0 0) :
    GComplex.Hom (GComplex.cone (j.map x y)) (GComplex.cone (j.map x y)) where
  f := LinearMap.prodMap (sourceHomM0 x y α hα hdeg).f (sourceHomMa j x y α hα hdeg).f
  comm := LinearMap.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GComplex.cone_d_apply,
      LinearMap.prodMap_apply, LinearMap.prodMap_apply, GComplex.cone_d_apply]
    refine Prod.ext ?_ ?_
    · rw [map_neg, (sourceHomM0 x y α hα hdeg).comm_apply]
    · rw [map_add, ← (sourceHomMa j x y α hα hdeg).comm_apply]
      have hcomp : (j.map x y).f (A.compL x x y u α) =
          Aa.compL (j.obj x) (j.obj x) (j.obj y) ((j.map x y).f u) ((j.map x x).f α) := by
        rw [A.compL_apply, j.map_comp, ← Aa.compL_apply]
      exact congrArg (· + _) hcomp.symm
  deg_le h q p hp := by
    obtain ⟨u, v⟩ := p
    exact ⟨(sourceHomM0 x y α hα hdeg).deg_le (h + 1) q hp.1,
      (sourceHomMa j x y α hα hdeg).deg_le h q hp.2⟩

/-- Left (target) chain map on the inserted diagonal cofiber `cone (j.map x y)` (`X l.3470`).
Because `β` has even homological degree `0`, `sgn β = β`, so no sign enters on the shifted term. -/
def targetHomCone (j : DGFunctor A Aa) (x y : A.Obj) (β : (A.Hom y y).V)
    (hβ : (A.Hom y y).d β = 0) (hdeg : β ∈ (A.Hom y y).deg 0 0) :
    GComplex.Hom (GComplex.cone (j.map x y)) (GComplex.cone (j.map x y)) where
  f := LinearMap.prodMap (targetHomM0 x y β hβ hdeg).f (targetHomMa j x y β hβ hdeg).f
  comm := LinearMap.ext fun p => by
    obtain ⟨u, v⟩ := p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, GComplex.cone_d_apply,
      LinearMap.prodMap_apply, LinearMap.prodMap_apply, GComplex.cone_d_apply]
    refine Prod.ext ?_ ?_
    · rw [map_neg, (targetHomM0 x y β hβ hdeg).comm_apply]
    · rw [map_add, ← (targetHomMa j x y β hβ hdeg).comm_apply]
      have hcomp : (j.map x y).f (A.compL x y y β u) =
          Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f β) ((j.map x y).f u) := by
        rw [A.compL_apply, j.map_comp, ← Aa.compL_apply]
      exact congrArg (· + _) hcomp.symm
  deg_le h q p hp := by
    obtain ⟨u, v⟩ := p
    exact ⟨(targetHomM0 x y β hβ hdeg).deg_le (h + 1) q hp.1,
      (targetHomMa j x y β hβ hdeg).deg_le h q hp.2⟩

/-- Coboundary invariance of the source action on `(A.Hom x y).H`. -/
theorem sourceHomM0_coboundary (x y : A.Obj) {α : (A.Hom x x).V} (hα : (A.Hom x x).d α = 0)
    (hdeg : α ∈ (A.Hom x x).deg 0 0) (h : (A.Hom x x).V) (hh : (A.Hom x x).d h = α)
    (ξ : (A.Hom x y).H) : (sourceHomM0 x y α hα hdeg).mapH ξ = 0 := by
  obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  refine ⟨A.compL x x y ((A.Hom x y).sgn u) h, ?_⟩
  rw [A.d_compL, GComplex.d_sgn, hu, map_zero, neg_zero, LinearMap.map_zero,
    LinearMap.zero_apply, zero_add, GComplex.sgn_sgn, hh]
  rfl

/-- Coboundary invariance of the target action on `(A.Hom x y).H`. -/
theorem targetHomM0_coboundary (x y : A.Obj) {β : (A.Hom y y).V} (hβ : (A.Hom y y).d β = 0)
    (hdeg : β ∈ (A.Hom y y).deg 0 0) (h : (A.Hom y y).V) (hh : (A.Hom y y).d h = β)
    (ξ : (A.Hom x y).H) : (targetHomM0 x y β hβ hdeg).mapH ξ = 0 := by
  obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  refine ⟨A.compL x y y h u, ?_⟩
  rw [A.d_compL, hh, hu, map_zero, add_zero]
  rfl

/-- Coboundary invariance of the source action on `(cone (j.map x y)).H`. -/
theorem sourceHomCone_coboundary (j : DGFunctor A Aa) (x y : A.Obj) {α : (A.Hom x x).V}
    (hα : (A.Hom x x).d α = 0) (hdeg : α ∈ (A.Hom x x).deg 0 0)
    (h : (A.Hom x x).V) (hh : (A.Hom x x).d h = α) (ζ : (GComplex.cone (j.map x y)).H) :
    (sourceHomCone j x y α hα hdeg).mapH ζ = 0 := by
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
  obtain ⟨h₀, _, hh₀⟩ := (A.Hom x x).exists_primitive_of_mem_deg hdeg h hh
  have huv' := (cone_d_eq_zero_iff (j.map x y) u v).mp huv
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  refine ⟨(-A.compL x x y ((A.Hom x y).sgn u) h₀,
      Aa.compL (j.obj x) (j.obj x) (j.obj y)
        ((Aa.Hom (j.obj x) (j.obj y)).sgn v) ((j.map x x).f h₀)), ?_⟩
  rw [GComplex.cone_d_apply]
  refine Prod.ext ?_ ?_
  · change -((A.Hom x y).d (-A.compL x x y ((A.Hom x y).sgn u) h₀)) = A.compL x x y u α
    rw [map_neg, neg_neg, A.d_compL, GComplex.d_sgn, huv'.1, map_zero, neg_zero,
      LinearMap.map_zero, LinearMap.zero_apply, zero_add, GComplex.sgn_sgn, hh₀]
  · change (j.map x y).f (-A.compL x x y ((A.Hom x y).sgn u) h₀) +
        (Aa.Hom (j.obj x) (j.obj y)).d
          (Aa.compL (j.obj x) (j.obj x) (j.obj y)
            ((Aa.Hom (j.obj x) (j.obj y)).sgn v) ((j.map x x).f h₀)) =
      Aa.compL (j.obj x) (j.obj x) (j.obj y) v ((j.map x x).f α)
    have hjh : (Aa.Hom (j.obj x) (j.obj x)).d ((j.map x x).f h₀) = (j.map x x).f α := by
      rw [← (j.map x x).comm_apply, hh₀]
    have hmap : (j.map x y).f (A.compL x x y ((A.Hom x y).sgn u) h₀) =
        Aa.compL (j.obj x) (j.obj x) (j.obj y)
          ((Aa.Hom (j.obj x) (j.obj y)).sgn ((j.map x y).f u)) ((j.map x x).f h₀) := by
      exact (j.map_comp x x y h₀ ((A.Hom x y).sgn u)).trans
        (congrArg (fun z => Aa.compL _ _ _ z ((j.map x x).f h₀)) ((j.map x y).sgn_apply u))
    rw [map_neg, hmap, Aa.d_compL, GComplex.d_sgn, GComplex.sgn_sgn, hjh]
    have hsum : Aa.compL (j.obj x) (j.obj x) (j.obj y)
          (-(Aa.Hom (j.obj x) (j.obj y)).sgn ((j.map x y).f u) -
            (Aa.Hom (j.obj x) (j.obj y)).sgn ((Aa.Hom (j.obj x) (j.obj y)).d v))
          ((j.map x x).f h₀) = 0 := by
      have : -(Aa.Hom (j.obj x) (j.obj y)).sgn ((j.map x y).f u) -
          (Aa.Hom (j.obj x) (j.obj y)).sgn ((Aa.Hom (j.obj x) (j.obj y)).d v) =
          -(Aa.Hom (j.obj x) (j.obj y)).sgn
            ((j.map x y).f u + (Aa.Hom (j.obj x) (j.obj y)).d v) := by
        rw [map_add]; abel
      rw [this, huv'.2, map_zero, neg_zero, LinearMap.map_zero, LinearMap.zero_apply]
    calc
      -Aa.compL _ _ _ ((Aa.Hom _ _).sgn ((j.map x y).f u)) ((j.map x x).f h₀) +
          (Aa.compL _ _ _ (-(Aa.Hom _ _).sgn ((Aa.Hom _ _).d v)) ((j.map x x).f h₀) +
            Aa.compL _ _ _ v ((j.map x x).f α)) =
        Aa.compL _ _ _
          (-(Aa.Hom _ _).sgn ((j.map x y).f u) - (Aa.Hom _ _).sgn ((Aa.Hom _ _).d v))
          ((j.map x x).f h₀) + Aa.compL _ _ _ v ((j.map x x).f α) := by
          simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]; abel
      _ = Aa.compL _ _ _ v ((j.map x x).f α) := by rw [hsum, zero_add]

/-- Coboundary invariance of the target action on `(cone (j.map x y)).H`. -/
theorem targetHomCone_coboundary (j : DGFunctor A Aa) (x y : A.Obj) {β : (A.Hom y y).V}
    (hβ : (A.Hom y y).d β = 0) (hdeg : β ∈ (A.Hom y y).deg 0 0)
    (h : (A.Hom y y).V) (hh : (A.Hom y y).d h = β) (ζ : (GComplex.cone (j.map x y)).H) :
    (targetHomCone j x y β hβ hdeg).mapH ζ = 0 := by
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
  obtain ⟨k₀, hkdeg, hk₀⟩ := (A.Hom y y).exists_primitive_of_mem_deg hdeg h hh
  have hsgn_k₀ : (A.Hom y y).sgn k₀ = -k₀ := by
    rw [(A.Hom y y).sgn_deg (0 - 1) 0 k₀ hkdeg]
    have : Int.negOnePow (0 - 1) = -1 := rfl
    rw [this, Units.val_neg, Units.val_one, neg_one_smul]
  have hsgn_jk₀ : (Aa.Hom (j.obj y) (j.obj y)).sgn ((j.map y y).f k₀) = -(j.map y y).f k₀ := by
    rw [← (j.map y y).sgn_apply, hsgn_k₀, map_neg]
  have huv' := (cone_d_eq_zero_iff (j.map x y) u v).mp huv
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists]
  refine ⟨(-A.compL x y y k₀ u, Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f k₀) v), ?_⟩
  rw [GComplex.cone_d_apply]
  refine Prod.ext ?_ ?_
  · change -((A.Hom x y).d (-A.compL x y y k₀ u)) = A.compL x y y β u
    rw [map_neg, neg_neg, A.d_compL, hk₀, huv'.1, map_zero, add_zero]
  · change (j.map x y).f (-A.compL x y y k₀ u) +
        (Aa.Hom (j.obj x) (j.obj y)).d
          (Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f k₀) v) =
      Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f β) v
    have hjk : (Aa.Hom (j.obj y) (j.obj y)).d ((j.map y y).f k₀) = (j.map y y).f β := by
      rw [← (j.map y y).comm_apply, hk₀]
    have hmap : (j.map x y).f (A.compL x y y k₀ u) =
        Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f k₀) ((j.map x y).f u) :=
      j.map_comp x y y u k₀
    rw [map_neg, hmap, Aa.d_compL, hjk, hsgn_jk₀]
    have hsum : Aa.compL (j.obj x) (j.obj y) (j.obj y) ((j.map y y).f k₀)
        ((j.map x y).f u + (Aa.Hom (j.obj x) (j.obj y)).d v) = 0 := by
      rw [huv'.2, map_zero]
    calc
      -Aa.compL _ _ _ ((j.map y y).f k₀) ((j.map x y).f u) +
          (Aa.compL _ _ _ ((j.map y y).f β) v +
            Aa.compL _ _ _ (-(j.map y y).f k₀) ((Aa.Hom _ _).d v)) =
        Aa.compL _ _ _ ((j.map y y).f β) v -
          Aa.compL _ _ _ ((j.map y y).f k₀) ((j.map x y).f u + (Aa.Hom _ _).d v) := by
          simp only [map_add, map_neg, LinearMap.neg_apply]; abel
      _ = Aa.compL _ _ _ ((j.map y y).f β) v := by rw [hsum, sub_zero]

theorem cls_add {X : GComplex k} (a b : X.V) (ha : X.d a = 0) (hb : X.d b = 0) :
    X.cls a ha + X.cls b hb = X.cls (a + b) (by rw [map_add, ha, hb, add_zero]) := rfl

theorem cls_sub {X : GComplex k} (a b : X.V) (ha : X.d a = 0) (hb : X.d b = 0) :
    X.cls a ha - X.cls b hb = X.cls (a - b) (by rw [map_sub, ha, hb, sub_zero]) := rfl

theorem cls_smul {X : GComplex k} (c : k) (a : X.V) (ha : X.d a = 0) :
    c • X.cls a ha = X.cls (c • a) (by rw [map_smul, ha, smul_zero]) := rfl

/-- Generic source symbol-ring action `S →ₐ[k] End_k((C.Hom x y).H)` from `EvenObjSymbol`. -/
def EvenObjSymbol.sourceAction {C : DGCat k} {x : C.Obj} (sx : EvenObjSymbol k S C x) (y : C.Obj) :
    S →ₐ[k] Module.End k (C.Hom x y).H :=
  let f : S →ₗ[k] Module.End k (C.Hom x y).H :=
    { toFun s := (sourceHomM0 x y (sx.rep s) (sx.rep_closed s) (sx.rep_deg s)).mapH
      map_add' s₁ s₂ := LinearMap.ext fun ξ => by
        obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
        rw [LinearMap.add_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          GComplex.Hom.mapH_cls, cls_add]
        exact (C.Hom x y).cls_congr _ _ (by
          change C.compL x x y u (sx.rep (s₁ + s₂)) =
            C.compL x x y u (sx.rep s₁) + C.compL x x y u (sx.rep s₂)
          rw [map_add, map_add])
      map_smul' c s := LinearMap.ext fun ξ => by
        obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
        rw [RingHom.id_apply, LinearMap.smul_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          cls_smul]
        exact (C.Hom x y).cls_congr _ _ (by
          change C.compL x x y u (sx.rep (c • s)) = c • C.compL x x y u (sx.rep s)
          rw [map_smul, map_smul]) }
  have h_one : f 1 = 1 := LinearMap.ext fun ξ => by
    obtain ⟨h, hh⟩ := sx.rep_one
    have hclosed : (C.Hom x x).d (sx.rep 1 - C.id x) = 0 := by
      rw [map_sub, sx.rep_closed, C.id_closed, sub_self]
    have hdeg : sx.rep 1 - C.id x ∈ (C.Hom x x).deg 0 0 :=
      sub_mem (sx.rep_deg 1) (C.id_deg x)
    have h0 := sourceHomM0_coboundary x y hclosed hdeg h hh ξ
    obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
    have heq : (sourceHomM0 x y (sx.rep 1 - C.id x) hclosed hdeg).mapH ((C.Hom x y).cls u hu) =
        f 1 ((C.Hom x y).cls u hu) - (C.Hom x y).cls u hu := by
      change (sourceHomM0 x y _ _ _).mapH _ = (sourceHomM0 x y _ _ _).mapH _ - _
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, cls_sub]
      exact (C.Hom x y).cls_congr _ _ (by
        change C.compL x x y u (sx.rep 1 - C.id x) = C.compL x x y u (sx.rep 1) - u
        rw [map_sub, C.compL_id])
    rw [heq] at h0
    exact sub_eq_zero.mp h0
  AlgHom.ofLinearMap f h_one fun s₁ s₂ => LinearMap.ext fun ξ => by
    obtain ⟨h, hh⟩ := sx.rep_mul s₂ s₁
    have hclosed : (C.Hom x x).d
        (sx.rep (s₂ * s₁) - C.compL x x x (sx.rep s₂) (sx.rep s₁)) = 0 := by
      rw [map_sub, sx.rep_closed, C.d_compL, sx.rep_closed, sx.rep_closed, map_zero,
        LinearMap.map_zero, LinearMap.zero_apply, add_zero, sub_self]
    have hdeg : sx.rep (s₂ * s₁) - C.compL x x x (sx.rep s₂) (sx.rep s₁) ∈
        (C.Hom x x).deg 0 0 :=
      sub_mem (sx.rep_deg _) (C.compL_mem x x x (sx.rep_deg s₂) (sx.rep_deg s₁)
        (add_zero 0) (add_zero 0))
    have h0 := sourceHomM0_coboundary x y hclosed hdeg h hh ξ
    obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
    have heq : (sourceHomM0 x y _ hclosed hdeg).mapH ((C.Hom x y).cls u hu) =
        f (s₂ * s₁) ((C.Hom x y).cls u hu) - f s₁ (f s₂ ((C.Hom x y).cls u hu)) := by
      change (sourceHomM0 x y _ _ _).mapH _ =
        (sourceHomM0 x y _ _ _).mapH _ -
          (sourceHomM0 x y _ _ _).mapH ((sourceHomM0 x y _ _ _).mapH _)
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, cls_sub]
      exact (C.Hom x y).cls_congr _ _ (by
        change C.compL x x y u (sx.rep (s₂ * s₁) - C.compL x x x (sx.rep s₂) (sx.rep s₁)) =
          C.compL x x y u (sx.rep (s₂ * s₁)) -
            C.compL x x y (C.compL x x y u (sx.rep s₂)) (sx.rep s₁)
        rw [map_sub, C.compL_assoc])
    rw [heq] at h0
    simpa only [mul_comm s₁ s₂, mul_apply_eq_comp] using sub_eq_zero.mp h0

/-- Generic target symbol-ring action `S →ₐ[k] End_k((C.Hom x y).H)` from `EvenObjSymbol`. -/
def EvenObjSymbol.targetAction {C : DGCat k} {y : C.Obj} (sy : EvenObjSymbol k S C y) (x : C.Obj) :
    S →ₐ[k] Module.End k (C.Hom x y).H :=
  let f : S →ₗ[k] Module.End k (C.Hom x y).H :=
    { toFun t := (targetHomM0 x y (sy.rep t) (sy.rep_closed t) (sy.rep_deg t)).mapH
      map_add' t₁ t₂ := LinearMap.ext fun ξ => by
        obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
        rw [LinearMap.add_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          GComplex.Hom.mapH_cls, cls_add]
        exact (C.Hom x y).cls_congr _ _ (by
          change C.compL x y y (sy.rep (t₁ + t₂)) u =
            C.compL x y y (sy.rep t₁) u + C.compL x y y (sy.rep t₂) u
          rw [map_add, map_add, LinearMap.add_apply])
      map_smul' c t := LinearMap.ext fun ξ => by
        obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
        rw [RingHom.id_apply, LinearMap.smul_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          cls_smul]
        exact (C.Hom x y).cls_congr _ _ (by
          change C.compL x y y (sy.rep (c • t)) u = c • C.compL x y y (sy.rep t) u
          rw [map_smul, map_smul, LinearMap.smul_apply]) }
  have h_one : f 1 = 1 := LinearMap.ext fun ξ => by
    obtain ⟨h, hh⟩ := sy.rep_one
    have hclosed : (C.Hom y y).d (sy.rep 1 - C.id y) = 0 := by
      rw [map_sub, sy.rep_closed, C.id_closed, sub_self]
    have hdeg : sy.rep 1 - C.id y ∈ (C.Hom y y).deg 0 0 :=
      sub_mem (sy.rep_deg 1) (C.id_deg y)
    have h0 := targetHomM0_coboundary x y hclosed hdeg h hh ξ
    obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
    have heq : (targetHomM0 x y (sy.rep 1 - C.id y) hclosed hdeg).mapH ((C.Hom x y).cls u hu) =
        f 1 ((C.Hom x y).cls u hu) - (C.Hom x y).cls u hu := by
      change (targetHomM0 x y _ _ _).mapH _ = (targetHomM0 x y _ _ _).mapH _ - _
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, cls_sub]
      exact (C.Hom x y).cls_congr _ _ (by
        change C.compL x y y (sy.rep 1 - C.id y) u = C.compL x y y (sy.rep 1) u - u
        rw [map_sub, LinearMap.sub_apply, C.id_compL])
    rw [heq] at h0
    exact sub_eq_zero.mp h0
  AlgHom.ofLinearMap f h_one fun t₁ t₂ => LinearMap.ext fun ξ => by
    obtain ⟨h, hh⟩ := sy.rep_mul t₁ t₂
    have hclosed : (C.Hom y y).d
        (sy.rep (t₁ * t₂) - C.compL y y y (sy.rep t₁) (sy.rep t₂)) = 0 := by
      rw [map_sub, sy.rep_closed, C.d_compL, sy.rep_closed, sy.rep_closed, map_zero,
        LinearMap.map_zero, LinearMap.zero_apply, add_zero, sub_self]
    have hdeg : sy.rep (t₁ * t₂) - C.compL y y y (sy.rep t₁) (sy.rep t₂) ∈
        (C.Hom y y).deg 0 0 :=
      sub_mem (sy.rep_deg _) (C.compL_mem y y y (sy.rep_deg t₁) (sy.rep_deg t₂)
        (add_zero 0) (add_zero 0))
    have h0 := targetHomM0_coboundary x y hclosed hdeg h hh ξ
    obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
    have heq : (targetHomM0 x y _ hclosed hdeg).mapH ((C.Hom x y).cls u hu) =
        f (t₁ * t₂) ((C.Hom x y).cls u hu) - f t₁ (f t₂ ((C.Hom x y).cls u hu)) := by
      change (targetHomM0 x y _ _ _).mapH _ =
        (targetHomM0 x y _ _ _).mapH _ -
          (targetHomM0 x y _ _ _).mapH ((targetHomM0 x y _ _ _).mapH _)
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, cls_sub]
      exact (C.Hom x y).cls_congr _ _ (by
        change C.compL x y y (sy.rep (t₁ * t₂) - C.compL y y y (sy.rep t₁) (sy.rep t₂)) u =
          C.compL x y y (sy.rep (t₁ * t₂)) u -
            C.compL x y y (sy.rep t₁) (C.compL x y y (sy.rep t₂) u)
        rw [map_sub, LinearMap.sub_apply, C.compL_assoc])
    rw [heq] at h0
    simpa only [mul_apply_eq_comp] using sub_eq_zero.mp h0

/-- Source symbol-ring action `S →ₐ[k] End_k((A.Hom x y).H)` at vertex `x`. -/
def sourceActionM0 (sym : EvenSymbolData k S A) (x y : A.Obj) :
    S →ₐ[k] Module.End k (A.Hom x y).H :=
  (sym.atObj x).sourceAction y

/-- Target symbol-ring action `S →ₐ[k] End_k((A.Hom x y).H)` at vertex `y`. -/
def targetActionM0 (sym : EvenSymbolData k S A) (x y : A.Obj) :
    S →ₐ[k] Module.End k (A.Hom x y).H :=
  (sym.atObj y).targetAction x

/-- Source symbol-ring action `S →ₐ[k] End_k((Aa.Hom (j x) (j y)).H)` at vertex `x`. -/
def sourceActionMa (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    S →ₐ[k] Module.End k (Aa.Hom (j.obj x) (j.obj y)).H :=
  ((sym.atObj x).map j).sourceAction (j.obj y)

/-- Target symbol-ring action `S →ₐ[k] End_k((Aa.Hom (j x) (j y)).H)` at vertex `y`. -/
def targetActionMa (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    S →ₐ[k] Module.End k (Aa.Hom (j.obj x) (j.obj y)).H :=
  ((sym.atObj y).map j).targetAction (j.obj x)

/-- Source symbol-ring action `S →ₐ[k] End_k((cone (j.map x y)).H)` at vertex `x`. -/
def sourceActionCone (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    S →ₐ[k] Module.End k (GComplex.cone (j.map x y)).H :=
  let f : S →ₗ[k] Module.End k (GComplex.cone (j.map x y)).H :=
    { toFun s := (sourceHomCone j x y (sym.rep x s) (sym.rep_closed x s) (sym.rep_deg x s)).mapH
      map_add' s₁ s₂ := LinearMap.ext fun ζ => by
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
        rw [LinearMap.add_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          GComplex.Hom.mapH_cls, cls_add]
        refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
        · change A.compL x x y u (sym.rep x (s₁ + s₂)) =
            A.compL x x y u (sym.rep x s₁) + A.compL x x y u (sym.rep x s₂)
          rw [map_add, map_add]
        · change Aa.compL _ _ _ v ((j.map x x).f (sym.rep x (s₁ + s₂))) =
            Aa.compL _ _ _ v ((j.map x x).f (sym.rep x s₁)) +
              Aa.compL _ _ _ v ((j.map x x).f (sym.rep x s₂))
          rw [map_add, map_add, map_add]
      map_smul' c s := LinearMap.ext fun ζ => by
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
        rw [RingHom.id_apply, LinearMap.smul_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          cls_smul]
        refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
        · change A.compL x x y u (sym.rep x (c • s)) = c • A.compL x x y u (sym.rep x s)
          rw [map_smul, map_smul]
        · change Aa.compL _ _ _ v ((j.map x x).f (sym.rep x (c • s))) =
            c • Aa.compL _ _ _ v ((j.map x x).f (sym.rep x s))
          rw [map_smul, map_smul, map_smul] }
  have h_one : f 1 = 1 := LinearMap.ext fun ζ => by
    obtain ⟨h, hh⟩ := sym.rep_one x
    have hclosed : (A.Hom x x).d (sym.rep x 1 - A.id x) = 0 := by
      rw [map_sub, sym.rep_closed, A.id_closed, sub_self]
    have hdeg : sym.rep x 1 - A.id x ∈ (A.Hom x x).deg 0 0 :=
      sub_mem (sym.rep_deg x 1) (A.id_deg x)
    have h0 := sourceHomCone_coboundary j x y hclosed hdeg h hh ζ
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
    have heq : (sourceHomCone j x y (sym.rep x 1 - A.id x) hclosed hdeg).mapH
          ((GComplex.cone (j.map x y)).cls (u, v) huv) =
        f 1 ((GComplex.cone (j.map x y)).cls (u, v) huv) -
          (GComplex.cone (j.map x y)).cls (u, v) huv := by
      change (sourceHomCone _ _ _ _ _ _).mapH _ = (sourceHomCone _ _ _ _ _ _).mapH _ - _
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, cls_sub]
      refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
      · change A.compL x x y u (sym.rep x 1 - A.id x) = A.compL x x y u (sym.rep x 1) - u
        rw [map_sub, A.compL_id]
      · change Aa.compL _ _ _ v ((j.map x x).f (sym.rep x 1 - A.id x)) =
          Aa.compL _ _ _ v ((j.map x x).f (sym.rep x 1)) - v
        rw [map_sub, map_sub, j.map_id, Aa.compL_id]
    rw [heq] at h0
    exact sub_eq_zero.mp h0
  AlgHom.ofLinearMap f h_one fun s₁ s₂ => LinearMap.ext fun ζ => by
    obtain ⟨h, hh⟩ := sym.rep_mul x s₂ s₁
    have hclosed : (A.Hom x x).d
        (sym.rep x (s₂ * s₁) - A.compL x x x (sym.rep x s₂) (sym.rep x s₁)) = 0 := by
      rw [map_sub, sym.rep_closed, A.d_compL, sym.rep_closed, sym.rep_closed, map_zero,
        LinearMap.map_zero, LinearMap.zero_apply, add_zero, sub_self]
    have hdeg : sym.rep x (s₂ * s₁) - A.compL x x x (sym.rep x s₂) (sym.rep x s₁) ∈
        (A.Hom x x).deg 0 0 :=
      sub_mem (sym.rep_deg x _) (A.compL_mem x x x (sym.rep_deg x s₂) (sym.rep_deg x s₁)
        (add_zero 0) (add_zero 0))
    have h0 := sourceHomCone_coboundary j x y hclosed hdeg h hh ζ
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
    have heq : (sourceHomCone j x y _ hclosed hdeg).mapH
          ((GComplex.cone (j.map x y)).cls (u, v) huv) =
        f (s₂ * s₁) ((GComplex.cone (j.map x y)).cls (u, v) huv) -
          f s₁ (f s₂ ((GComplex.cone (j.map x y)).cls (u, v) huv)) := by
      change (sourceHomCone _ _ _ _ _ _).mapH _ =
        (sourceHomCone _ _ _ _ _ _).mapH _ -
          (sourceHomCone _ _ _ _ _ _).mapH ((sourceHomCone _ _ _ _ _ _).mapH _)
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, cls_sub]
      refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
      · change A.compL x x y u
            (sym.rep x (s₂ * s₁) - A.compL x x x (sym.rep x s₂) (sym.rep x s₁)) =
          A.compL x x y u (sym.rep x (s₂ * s₁)) -
            A.compL x x y (A.compL x x y u (sym.rep x s₂)) (sym.rep x s₁)
        rw [map_sub, A.compL_assoc]
      · change Aa.compL _ _ _ v
            ((j.map x x).f (sym.rep x (s₂ * s₁) - A.compL x x x (sym.rep x s₂) (sym.rep x s₁))) =
          Aa.compL _ _ _ v ((j.map x x).f (sym.rep x (s₂ * s₁))) -
            Aa.compL _ _ _ (Aa.compL _ _ _ v ((j.map x x).f (sym.rep x s₂)))
              ((j.map x x).f (sym.rep x s₁))
        rw [map_sub, map_sub, A.compL_apply, j.map_comp, ← Aa.compL_apply, Aa.compL_assoc]
    rw [heq] at h0
    simpa only [mul_comm s₁ s₂, mul_apply_eq_comp] using sub_eq_zero.mp h0

/-- Target symbol-ring action `S →ₐ[k] End_k((cone (j.map x y)).H)` at vertex `y`. -/
def targetActionCone (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    S →ₐ[k] Module.End k (GComplex.cone (j.map x y)).H :=
  let f : S →ₗ[k] Module.End k (GComplex.cone (j.map x y)).H :=
    { toFun t := (targetHomCone j x y (sym.rep y t) (sym.rep_closed y t) (sym.rep_deg y t)).mapH
      map_add' t₁ t₂ := LinearMap.ext fun ζ => by
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
        rw [LinearMap.add_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          GComplex.Hom.mapH_cls, cls_add]
        refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
        · change A.compL x y y (sym.rep y (t₁ + t₂)) u =
            A.compL x y y (sym.rep y t₁) u + A.compL x y y (sym.rep y t₂) u
          rw [map_add, map_add, LinearMap.add_apply]
        · change Aa.compL _ _ _ ((j.map y y).f (sym.rep y (t₁ + t₂))) v =
            Aa.compL _ _ _ ((j.map y y).f (sym.rep y t₁)) v +
              Aa.compL _ _ _ ((j.map y y).f (sym.rep y t₂)) v
          rw [map_add, map_add, map_add, LinearMap.add_apply]
      map_smul' c t := LinearMap.ext fun ζ => by
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
        rw [RingHom.id_apply, LinearMap.smul_apply, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
          cls_smul]
        refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
        · change A.compL x y y (sym.rep y (c • t)) u = c • A.compL x y y (sym.rep y t) u
          rw [map_smul, map_smul, LinearMap.smul_apply]
        · change Aa.compL _ _ _ ((j.map y y).f (sym.rep y (c • t))) v =
            c • Aa.compL _ _ _ ((j.map y y).f (sym.rep y t)) v
          rw [map_smul, map_smul, map_smul, LinearMap.smul_apply] }
  have h_one : f 1 = 1 := LinearMap.ext fun ζ => by
    obtain ⟨h, hh⟩ := sym.rep_one y
    have hclosed : (A.Hom y y).d (sym.rep y 1 - A.id y) = 0 := by
      rw [map_sub, sym.rep_closed, A.id_closed, sub_self]
    have hdeg : sym.rep y 1 - A.id y ∈ (A.Hom y y).deg 0 0 :=
      sub_mem (sym.rep_deg y 1) (A.id_deg y)
    have h0 := targetHomCone_coboundary j x y hclosed hdeg h hh ζ
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
    have heq : (targetHomCone j x y (sym.rep y 1 - A.id y) hclosed hdeg).mapH
          ((GComplex.cone (j.map x y)).cls (u, v) huv) =
        f 1 ((GComplex.cone (j.map x y)).cls (u, v) huv) -
          (GComplex.cone (j.map x y)).cls (u, v) huv := by
      change (targetHomCone _ _ _ _ _ _).mapH _ = (targetHomCone _ _ _ _ _ _).mapH _ - _
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, cls_sub]
      refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
      · change A.compL x y y (sym.rep y 1 - A.id y) u = A.compL x y y (sym.rep y 1) u - u
        rw [map_sub, LinearMap.sub_apply, A.id_compL]
      · change Aa.compL _ _ _ ((j.map y y).f (sym.rep y 1 - A.id y)) v =
          Aa.compL _ _ _ ((j.map y y).f (sym.rep y 1)) v - v
        rw [map_sub, map_sub, LinearMap.sub_apply, j.map_id, Aa.id_compL]
    rw [heq] at h0
    exact sub_eq_zero.mp h0
  AlgHom.ofLinearMap f h_one fun t₁ t₂ => LinearMap.ext fun ζ => by
    obtain ⟨h, hh⟩ := sym.rep_mul y t₁ t₂
    have hclosed : (A.Hom y y).d
        (sym.rep y (t₁ * t₂) - A.compL y y y (sym.rep y t₁) (sym.rep y t₂)) = 0 := by
      rw [map_sub, sym.rep_closed, A.d_compL, sym.rep_closed, sym.rep_closed, map_zero,
        LinearMap.map_zero, LinearMap.zero_apply, add_zero, sub_self]
    have hdeg : sym.rep y (t₁ * t₂) - A.compL y y y (sym.rep y t₁) (sym.rep y t₂) ∈
        (A.Hom y y).deg 0 0 :=
      sub_mem (sym.rep_deg y _) (A.compL_mem y y y (sym.rep_deg y t₁) (sym.rep_deg y t₂)
        (add_zero 0) (add_zero 0))
    have h0 := targetHomCone_coboundary j x y hclosed hdeg h hh ζ
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
    have heq : (targetHomCone j x y _ hclosed hdeg).mapH
          ((GComplex.cone (j.map x y)).cls (u, v) huv) =
        f (t₁ * t₂) ((GComplex.cone (j.map x y)).cls (u, v) huv) -
          f t₁ (f t₂ ((GComplex.cone (j.map x y)).cls (u, v) huv)) := by
      change (targetHomCone _ _ _ _ _ _).mapH _ =
        (targetHomCone _ _ _ _ _ _).mapH _ -
          (targetHomCone _ _ _ _ _ _).mapH ((targetHomCone _ _ _ _ _ _).mapH _)
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, cls_sub]
      refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
      · change A.compL x y y
            (sym.rep y (t₁ * t₂) - A.compL y y y (sym.rep y t₁) (sym.rep y t₂)) u =
          A.compL x y y (sym.rep y (t₁ * t₂)) u -
            A.compL x y y (sym.rep y t₁) (A.compL x y y (sym.rep y t₂) u)
        rw [map_sub, LinearMap.sub_apply, A.compL_assoc]
      · change Aa.compL _ _ _
            ((j.map y y).f (sym.rep y (t₁ * t₂) - A.compL y y y (sym.rep y t₁) (sym.rep y t₂))) v =
          Aa.compL _ _ _ ((j.map y y).f (sym.rep y (t₁ * t₂))) v -
            Aa.compL _ _ _ ((j.map y y).f (sym.rep y t₁))
              (Aa.compL _ _ _ ((j.map y y).f (sym.rep y t₂)) v)
        rw [map_sub, map_sub, LinearMap.sub_apply, A.compL_apply, j.map_comp, ← Aa.compL_apply,
          Aa.compL_assoc]
    rw [heq] at h0
    simpa only [mul_apply_eq_comp] using sub_eq_zero.mp h0

theorem EvenObjSymbol.sourceAction_commute_targetAction {C : DGCat k} {x y : C.Obj}
    (sx : EvenObjSymbol k S C x) (sy : EvenObjSymbol k S C y) (s t : S) :
    Commute (sx.sourceAction y s) (sy.targetAction x t) := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change (sourceHomM0 x y _ _ _).mapH ((targetHomM0 x y _ _ _).mapH _) =
    (targetHomM0 x y _ _ _).mapH ((sourceHomM0 x y _ _ _).mapH _)
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine (C.Hom x y).cls_congr _ _ ?_
  change C.compL x x y (C.compL x y y (sy.rep t) u) (sx.rep s) =
    C.compL x y y (sy.rep t) (C.compL x x y u (sx.rep s))
  exact C.compL_assoc x x y y (sx.rep s) u (sy.rep t)

theorem sourceActionM0_commute_targetActionM0 (sym : EvenSymbolData k S A) (x y : A.Obj)
    (s t : S) : Commute (sourceActionM0 sym x y s) (targetActionM0 sym x y t) :=
  EvenObjSymbol.sourceAction_commute_targetAction (sym.atObj x) (sym.atObj y) s t

theorem sourceActionMa_commute_targetActionMa (sym : EvenSymbolData k S A) (j : DGFunctor A Aa)
    (x y : A.Obj) (s t : S) :
    Commute (sourceActionMa sym j x y s) (targetActionMa sym j x y t) :=
  EvenObjSymbol.sourceAction_commute_targetAction ((sym.atObj x).map j) ((sym.atObj y).map j) s t

theorem sourceActionCone_commute_targetActionCone (sym : EvenSymbolData k S A)
    (j : DGFunctor A Aa) (x y : A.Obj) (s t : S) :
    Commute (sourceActionCone sym j x y s) (targetActionCone sym j x y t) := by
  refine LinearMap.ext fun ζ => ?_
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change (sourceHomCone j x y _ _ _).mapH ((targetHomCone j x y _ _ _).mapH _) =
    (targetHomCone j x y _ _ _).mapH ((sourceHomCone j x y _ _ _).mapH _)
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ ?_)
  · change A.compL x x y (A.compL x y y (sym.rep y t) u) (sym.rep x s) =
      A.compL x y y (sym.rep y t) (A.compL x x y u (sym.rep x s))
    exact A.compL_assoc x x y y (sym.rep x s) u (sym.rep y t)
  · change Aa.compL _ _ _ (Aa.compL _ _ _ ((j.map y y).f (sym.rep y t)) v)
        ((j.map x x).f (sym.rep x s)) =
      Aa.compL _ _ _ ((j.map y y).f (sym.rep y t))
        (Aa.compL _ _ _ v ((j.map x x).f (sym.rep x s)))
    exact Aa.compL_assoc (j.obj x) (j.obj x) (j.obj y) (j.obj y)
      ((j.map x x).f (sym.rep x s)) v ((j.map y y).f (sym.rep y t))

/-- Combined `(S ⊗[k] S)`-action on `M₀ = (A.Hom x y).H`. -/
def adjacentPairActionM0 (sym : EvenSymbolData k S A) (x y : A.Obj) :
    (S ⊗[k] S) →ₐ[k] Module.End k (A.Hom x y).H :=
  Algebra.TensorProduct.lift (sourceActionM0 sym x y) (targetActionM0 sym x y)
    (sourceActionM0_commute_targetActionM0 sym x y)

/-- Combined `(S ⊗[k] S)`-action on `Mₐ = (Aa.Hom (j x) (j y)).H`. -/
def adjacentPairActionMa (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    (S ⊗[k] S) →ₐ[k] Module.End k (Aa.Hom (j.obj x) (j.obj y)).H :=
  Algebra.TensorProduct.lift (sourceActionMa sym j x y) (targetActionMa sym j x y)
    (sourceActionMa_commute_targetActionMa sym j x y)

/-- **Combined `(S ⊗[k] S)`-action on `C = H^* cofib(Δ_A → Δ_a)(x, y)`** induced by the two
adjacent symbol-ring maps `includeLeft` (source slot `x`) and `includeRight` (target slot `y`). -/
def adjacentPairActionCone (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    (S ⊗[k] S) →ₐ[k] Module.End k (GComplex.cone (j.map x y)).H :=
  Algebra.TensorProduct.lift (sourceActionCone sym j x y) (targetActionCone sym j x y)
    (sourceActionCone_commute_targetActionCone sym j x y)

/-- Every morphism in the total-cohomology exact sequence
`M₀ →^{(j.map x y).mapH} Mₐ →^{coneIncl.mapH} C →^{coneConnecting} M₀`
intertwines the `(S ⊗[k] S)`-actions from the two adjacent vertices `x` and `y`. -/
theorem cone_exact_sequence_intertwines (sym : EvenSymbolData k S A) (j : DGFunctor A Aa)
    (x y : A.Obj) (r : S ⊗[k] S) :
    (∀ ξ, (j.map x y).mapH (adjacentPairActionM0 sym x y r ξ) =
      adjacentPairActionMa sym j x y r ((j.map x y).mapH ξ)) ∧
    (∀ η, (GComplex.coneIncl (j.map x y)).mapH (adjacentPairActionMa sym j x y r η) =
      adjacentPairActionCone sym j x y r ((GComplex.coneIncl (j.map x y)).mapH η)) ∧
    (∀ ζ, coneConnecting (j.map x y) (adjacentPairActionCone sym j x y r ζ) =
      adjacentPairActionM0 sym x y r (coneConnecting (j.map x y) ζ)) := by
  refine TensorProduct.inductionOn r (fun s t => ?_) (fun r₁ r₂ ih₁ ih₂ => ?_)
  · simp only [adjacentPairActionM0, adjacentPairActionMa, adjacentPairActionCone,
      Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp]
    refine ⟨fun ξ => ?_, fun η => ?_, fun ζ => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls ξ
      change (j.map x y).mapH ((sourceHomM0 x y _ _ _).mapH ((targetHomM0 x y _ _ _).mapH _)) =
        (sourceHomM0 (j.obj x) (j.obj y) _ _ _).mapH
          ((targetHomM0 (j.obj x) (j.obj y) _ _ _).mapH ((j.map x y).mapH _))
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      refine (Aa.Hom _ _).cls_congr _ _ ?_
      change (j.map x y).f (A.compL x x y (A.compL x y y (sym.rep y t) u) (sym.rep x s)) =
        Aa.compL _ _ _ (Aa.compL _ _ _ ((j.map y y).f (sym.rep y t)) ((j.map x y).f u))
          ((j.map x x).f (sym.rep x s))
      rw [A.compL_apply, j.map_comp, ← Aa.compL_apply, A.compL_apply, j.map_comp, ← Aa.compL_apply]
    · obtain ⟨v, hv, rfl⟩ := GComplex.exists_cls η
      change (GComplex.coneIncl (j.map x y)).mapH
          ((sourceHomM0 (j.obj x) (j.obj y) _ _ _).mapH
            ((targetHomM0 (j.obj x) (j.obj y) _ _ _).mapH _)) =
        (sourceHomCone j x y _ _ _).mapH
          ((targetHomCone j x y _ _ _).mapH ((GComplex.coneIncl (j.map x y)).mapH _))
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
        GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      refine (GComplex.cone (j.map x y)).cls_congr _ _ (Prod.ext ?_ rfl)
      change (0 : (A.Hom x y).V) = A.compL x x y (A.compL x y y (sym.rep y t) 0) (sym.rep x s)
      rw [map_zero, LinearMap.map_zero, LinearMap.zero_apply]
    · obtain ⟨⟨u, v⟩, huv, rfl⟩ := GComplex.exists_cls ζ
      change coneConnecting (j.map x y)
          ((sourceHomCone j x y _ _ _).mapH ((targetHomCone j x y _ _ _).mapH _)) =
        (sourceHomM0 x y _ _ _).mapH ((targetHomM0 x y _ _ _).mapH (coneConnecting (j.map x y) _))
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, coneConnecting_cls,
        coneConnecting_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      rfl
  · simp only [map_add, LinearMap.add_apply]
    exact ⟨fun ξ => by rw [ih₁.1, ih₂.1],
      fun η => by rw [ih₁.2.1, ih₂.2.1],
      fun ζ => by rw [ih₁.2.2, ih₂.2.2]⟩

end DGBimoduleActions

end ConeExactAndSymbols

end ExoticS4.Spikes.R19
