/-
Paper X, Lemma 11.3(2) (lines 6923–6958) and Paper F, Theorem 4.4 (lines 2456–2496):
construction of the paired leading sweep maps `s : L⟨2m, -2m⟩ → L`, local nilpotence from
vacuum regularity, skeletal end-insertion agreement, and vacuum localization, collar-cone
placement into `UpperSeries`, and exterior-torus lift-translation invariance feeding
`GeometricUpperInputs`.
-/
module

public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Paper.PageEstimate.ModuleSeries
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Lemma X:11.3(2): sweep maps, local nilpotence, and smaller-width cones

This module reduces `GeometricUpperInputs G` (`PageEstimate/ModuleSeries.lean`, which yields
Lemma X:11.3(2) uniformly over all lifts for every bounded-above right test module `T`) to the
geometric ingredients stated in Paper X lines 6923–6954 and Paper F Theorem 4.4:

1. **Balanced transverse intersections and Laurent-series convolution (X 6931–6945)**:
   * `balanced_width_even`, `balanced_width_pos_half`: a balanced finite set of signed transverse
     intersections has even cardinality `2k`, with `k > 0` whenever the intersection set is
     nonempty.
   * `laurentConv`, `laurentConv_eq_zero_of_lt`, `laurentConv_vacuum_regular`,
     `laurentConv_leading`, `laurentConv_paired_leading`: for two lower-bounded Laurent series
     `f, g`, regularity at the vacuum (`a = 0, b = 0`) forces the `w^{-m}` coefficient of the
     product to vanish for every `m > 0`, while pole bounds `m/2` on each factor identify the
     `w^{-m}` coefficient with the product of the two leading coefficients.

2. **Sweep maps on `vacuumHom` from closed endomorphisms and `SignedSweepReading`s (X 6933–6938)**:
   * `vacuumHomPreCompSweep`: a closed bidegree-`(a, b)` endomorphism `u : C.Hom X X` induces a
     strict left `R`-module morphism `Sweep (vacuumHom vacuum X) a b` by precomposition, whose
     cohomology action is right composition with the cohomology class of `u`.
   * `vacuumHomSweepOfReading`: specializes this to the `w^{-m}` chain coefficient of a
     `SignedSweepReading (C.Hom X X)` (of bidegree `(2m, -2m)`).

3. **Local nilpotence from filtration agreement, regularity, and localization (X 6936–6946)**:
   * `locallyNilpotent_of_filtration_agreement`,
     `locallyNilpotent_of_power_filtration_agreement`: if target-end and source-end operators agree
     on the associated graded of an exhaustive `ℕ`-filtration and the source-end operator vanishes
     (regularity at the vacuum), then the target-end operator is locally nilpotent.
   * `locallyNilpotent_localizedModule`, `locallyNilpotent_of_localized_fractions`: local
     nilpotence passes to `LocalizedModule S M` and to any fraction module where denominators
     commute with the operator ("Vacuum fractions preserve this conclusion", X 6945–6946).
   * `Sweep.locallyNilpotent_of_quasiIso`, `Sweep.locallyNilpotent_of_chain_intertwine`: local
     nilpotence transfers across any objectwise quasi-isomorphism intertwining two `Sweep`
     morphisms.

4. **Exterior boundary torus translations and collar-cone placement (X 6923–6930, 6950–6954)**:
   * `quasiIso_of_comp_both_quasiIso`, `UpperFreeRetract.of_opposite_insertions`: if two opposite
     exterior boundary torus insertions compose in either order to an objectwise quasi-isomorphism
     (acting by the invertible ordinary slot class `t`, X 6925–6929), then both insertions are
     objectwise quasi-isomorphisms and `UpperFreeRetract` transfers with the same shift bound `i₀`.
   * `UpperSeries.of_transfer_cone`, `UpperSeries.transfer`, `UpperSeries.cone_yoneda_sweep`:
     placing a finite smaller-width collar cone along a dg functor `place : K → G.C` produces
     `UpperSeries` of the cone of the placed sweep map in `G.C` ("Place the resulting finite
     smaller-width construction of the collar cone back into `l`", X 6952–6953).
   * `Sweep.cone_upperSeries_of_chain_intertwine`: exterior torus translations intertwining the
     reference sweep with the sweep at every relift preserve the `UpperSeries` bound `i₀` and
     finite list `terms` uniformly over all lifts.

5. **Assembly (`ZeroWidthSweepData`, `CollarSweepData`, `SweepUpperInputs`)**:
   * `SweepUpperInputs.toGeometricUpperInputs`: constructs `GeometricUpperInputs G` from
     single-lift width-zero free retracts, single-lift positive-width collar sweep data, and
     exterior boundary torus lift translations.
   * `SweepUpperInputs.exists_upper`: direct corollary yielding Lemma X:11.3(2) uniformly
     over all lifts for every bounded-above right test module `T`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open GComplex DGCat Strict

namespace PageCalculation

/-! ### 1. Balanced transverse intersections and Laurent convolution (X 6931–6945) -/

section BalancedAndLaurent

/-- A balanced finite set of signed transverse intersections (`#{+} = #{-}`) has even
cardinality (X 6931–6933: "Its signed intersection count vanishes by separation, hence `m` is
even"). -/
theorem balanced_width_even {α : Type*} [Fintype α] (sign : α → Bool)
    (hbal : (Finset.univ.filter fun x => sign x = true).card =
      (Finset.univ.filter fun x => sign x = false).card) :
    Even (Fintype.card α) := by
  classical
  have hunion : (Finset.univ.filter fun x : α => sign x = true) ∪
      (Finset.univ.filter fun x : α => sign x = false) = Finset.univ := by
    ext x
    cases sign x <;> simp
  have hdisj : Disjoint (Finset.univ.filter fun x : α => sign x = true)
      (Finset.univ.filter fun x : α => sign x = false) := by
    rw [Finset.disjoint_left]
    intro x ht hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hf
    rw [ht] at hf
    exact Bool.noConfusion hf
  have hcard : (Finset.univ.filter fun x : α => sign x = true).card +
      (Finset.univ.filter fun x : α => sign x = false).card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  exact ⟨(Finset.univ.filter fun x => sign x = true).card, by omega⟩

/-- A nonempty balanced finite set of signed transverse intersections has cardinality `2 * k`
with `0 < k` (X 6931–6933). -/
theorem balanced_width_pos_half {α : Type*} [Fintype α] (sign : α → Bool)
    (hbal : (Finset.univ.filter fun x => sign x = true).card =
      (Finset.univ.filter fun x => sign x = false).card)
    (hpos : 0 < Fintype.card α) :
    ∃ k : ℕ, 0 < k ∧ Fintype.card α = 2 * k := by
  obtain ⟨k, hk⟩ := balanced_width_even sign hbal
  exact ⟨k, by omega, by omega⟩

/-- Finite Cauchy convolution of two `ℤ`-indexed coefficient families supported on `≥ a` and
`≥ b` respectively, valued in any ring `A`. -/
def laurentConv {A : Type*} [Ring A] (f g : ℤ → A) (a b n : ℤ) : A :=
  if a + b ≤ n then
    ∑ j ∈ Finset.range ((n - (a + b)).toNat + 1), f (a + j) * g (n - (a + j))
  else 0

/-- Below order `a + b`, the Cauchy convolution vanishes identically. -/
theorem laurentConv_eq_zero_of_lt {A : Type*} [Ring A] (f g : ℤ → A) {a b n : ℤ}
    (hn : n < a + b) : laurentConv f g a b n = 0 := by
  simp [laurentConv, not_le.mpr hn]

/-- Vacuum regularity of the paired sweep product (X 6940–6941): if both oriented sweeps are
regular at the vacuum (`a = 0, b = 0`), then the `w^{-m}` coefficient of their product vanishes
for every `m > 0`. -/
theorem laurentConv_vacuum_regular {A : Type*} [Ring A] (f g : ℤ → A) {m : ℤ} (hm : 0 < m) :
    laurentConv f g 0 0 (-m) = 0 :=
  laurentConv_eq_zero_of_lt f g (by omega)

/-- At the leading pole order `n = a + b`, the Cauchy convolution is exactly `f a * g b`. -/
theorem laurentConv_leading {A : Type*} [Ring A] (f g : ℤ → A) (a b : ℤ) :
    laurentConv f g a b (a + b) = f a * g b := by
  simp [laurentConv]

/-- Leading coefficient of the paired sweep at order `-m` when `m = 2k` and each oriented sweep
has pole order at most `k = m / 2` (X 6944–6945): the `w^{-2k}` coefficient of the product is
precisely `f (-k) * g (-k)`. -/
theorem laurentConv_paired_leading {A : Type*} [Ring A] (f g : ℤ → A) (k : ℤ) :
    laurentConv f g (-k) (-k) (-(2 * k)) = f (-k) * g (-k) := by
  have heq : -(2 * k) = (-k) + (-k) := by ring
  rw [heq]
  exact laurentConv_leading f g (-k) (-k)

end BalancedAndLaurent

/-! ### 2. Sweep morphisms on `vacuumHom` from closed endomorphisms (X 6933–6938) -/

section SweepOnVacuumHom

variable {k : Type} [Field k] {R C : DGCat k}

/-- Precomposition by a closed endomorphism `u ∈ (C.Hom X X).deg a b` defines a strict left
`R`-module morphism `Sweep (vacuumHom vacuum X) a b` (`(vacuumHom vacuum X)⟨a, b⟩ →
vacuumHom vacuum X`, X 6933–6938). -/
def vacuumHomPreCompSweep (vacuum : R.DGFunctor C) {X : C.Obj} {a b : ℤ}
    (u : (C.Hom X X).V) (hu : (C.Hom X X).d u = 0) (hdeg : u ∈ (C.Hom X X).deg a b) :
    Sweep (vacuumHom vacuum X) a b where
  app c :=
    { f := (C.compL X X (vacuum.obj c)).flip u
      comm := by
        refine LinearMap.ext fun (x : (C.Hom X (vacuum.obj c)).V) => ?_
        have h := C.d_compL X X (vacuum.obj c) x u
        rw [hu, map_zero, add_zero] at h
        exact h.symm
      deg_le := fun h q x hx => by
        have hx' : x ∈ (C.Hom X (vacuum.obj c)).deg (h - a) (q - b) := hx
        exact C.compL_mem X X (vacuum.obj c) hx' hdeg (by ring) (by ring) }
  natural c₁ c₂ f x := C.compL_assoc X X (vacuum.obj c₁) (vacuum.obj c₂) u x
    ((vacuum.map c₁ c₂).f f)

theorem vacuumHomPreCompSweep_app (vacuum : R.DGFunctor C) {X : C.Obj} {a b : ℤ}
    (u : (C.Hom X X).V) (hu : (C.Hom X X).d u = 0) (hdeg : u ∈ (C.Hom X X).deg a b)
    (c : R.Obj) (x : (C.Hom X (vacuum.obj c)).V) :
    ((vacuumHomPreCompSweep vacuum u hu hdeg).app c).f x = C.compL X X (vacuum.obj c) x u := rfl

/-- On cohomology at `c : R.Obj`, `vacuumHomPreCompSweep vacuum u` acts by right composition
with the cohomology class of `u`. -/
theorem vacuumHomPreCompSweep_bishiftMapH (vacuum : R.DGFunctor C) {X : C.Obj} {a b : ℤ}
    (u : (C.Hom X X).V) (hu : (C.Hom X X).d u = 0) (hdeg : u ∈ (C.Hom X X).deg a b)
    (c : R.Obj) (ξ : (C.Hom X (vacuum.obj c)).H) :
    GComplex.Hom.bishiftMapH (A := (vacuumHom vacuum X).obj c)
        ((vacuumHomPreCompSweep vacuum u hu hdeg).app c) ξ =
      (C.comp X X (vacuum.obj c)).mapH₂ ξ ((C.Hom X X).cls u hu) := by
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ rfl

/-- The `w^{-m}` chain coefficient of a `SignedSweepReading (C.Hom X X)` induces a
`Sweep (vacuumHom vacuum X) (2 * m) (-(2 * m))` (Paper F Theorem 4.4, X 6933–6938). -/
def vacuumHomSweepOfReading (vacuum : R.DGFunctor C) {X : C.Obj}
    (sw : SignedSweepReading (C.Hom X X)) (m : ℤ) :
    Sweep (vacuumHom vacuum X) (2 * m) (-(2 * m)) :=
  vacuumHomPreCompSweep vacuum (sw.place.f (sw.cycle (-m)).val)
    (sw.place.map_closed (sw.cycle (-m)).property) (by
      have h := sw.place.map_mem_deg (sw.cycle_deg (-m))
      have h1 : -2 * (-m) = 2 * m := by ring
      have h2 : 2 * (-m) = -(2 * m) := by ring
      rwa [h1, h2] at h)

/-- On cohomology at `c : R.Obj`, `vacuumHomSweepOfReading` acts by right composition with the
Laurent coefficient `sw.coeff (-m)`. -/
theorem vacuumHomSweepOfReading_bishiftMapH (vacuum : R.DGFunctor C) {X : C.Obj}
    (sw : SignedSweepReading (C.Hom X X)) (m : ℤ) (c : R.Obj)
    (ξ : (C.Hom X (vacuum.obj c)).H) :
    GComplex.Hom.bishiftMapH (A := (vacuumHom vacuum X).obj c)
        ((vacuumHomSweepOfReading vacuum sw m).app c) ξ =
      (C.comp X X (vacuum.obj c)).mapH₂ ξ (sw.coeff (-m)) := by
  rw [vacuumHomSweepOfReading, vacuumHomPreCompSweep_bishiftMapH]
  have hcls : (C.Hom X X).cls (sw.place.f (sw.cycle (-m)).val)
      (sw.place.map_closed (sw.cycle (-m)).property) = sw.coeff (-m) :=
    (sw.place.mapH_cls (sw.cycle (-m)).val (sw.cycle (-m)).property).symm
  rw [hcls]

end SweepOnVacuumHom

/-! ### 3. Local nilpotence from filtration agreement and localization (X 6936–6946) -/

section LocalNilpotence

variable {k : Type} [Field k]

/-- **Skeletal-filtration local nilpotence from end-insertion agreement and vacuum regularity**
(X 6938–6945): if `sTarget` and `sSource` agree on the associated graded of an exhaustive
`ℕ`-filtration `F` (so `sTarget - sSource` kills stage `0` and maps stage `n + 1` into stage
`n`), and `sSource = 0` (vacuum regularity at order `-m` for `m > 0`), then `sTarget` is
pointwise locally nilpotent. -/
theorem locallyNilpotent_of_filtration_agreement {H : Type*} [AddCommGroup H] [Module k H]
    (F : ℕ → Submodule k H) (hexh : ∀ ξ : H, ∃ n : ℕ, ξ ∈ F n)
    (sTarget sSource : Module.End k H)
    (hzero : ∀ ξ ∈ F 0, (sTarget - sSource) ξ = 0)
    (hlower : ∀ n ξ, ξ ∈ F (n + 1) → (sTarget - sSource) ξ ∈ F n)
    (hvac : sSource = 0) :
    ∀ ξ : H, ∃ N : ℕ, sTarget^[N] ξ = 0 := by
  have hdiff : sTarget - sSource = sTarget := by rw [hvac, sub_zero]
  rw [hdiff] at hzero hlower
  have hstage : ∀ n : ℕ, ∀ ξ ∈ F n, ∃ N : ℕ, sTarget^[N] ξ = 0 := by
    intro n
    induction n with
    | zero =>
      intro ξ hξ
      exact ⟨1, by simpa using hzero ξ hξ⟩
    | succ n ih =>
      intro ξ hξ
      obtain ⟨N, hN⟩ := ih (sTarget ξ) (hlower n ξ hξ)
      exact ⟨N + 1, by rw [Function.iterate_succ_apply]; exact hN⟩
  intro ξ
  obtain ⟨n, hn⟩ := hexh ξ
  exact hstage n ξ hn

/-- Power-lowering variant of `locallyNilpotent_of_filtration_agreement` when powers of
`sTarget - sSource` lower each filtration stage (for example, on an `E_1`/bar-length page). -/
theorem locallyNilpotent_of_power_filtration_agreement {H : Type*} [AddCommGroup H] [Module k H]
    (F : ℕ → Submodule k H) (hexh : ∀ ξ : H, ∃ n : ℕ, ξ ∈ F n)
    (sTarget sSource : Module.End k H)
    (hzero : ∀ ξ ∈ F 0, ∃ j : ℕ, (sTarget - sSource)^[j] ξ = 0)
    (hlower : ∀ n ξ, ξ ∈ F (n + 1) → ∃ j : ℕ, (sTarget - sSource)^[j] ξ ∈ F n)
    (hvac : sSource = 0) :
    ∀ ξ : H, ∃ N : ℕ, sTarget^[N] ξ = 0 := by
  have hdiff : sTarget - sSource = sTarget := by rw [hvac, sub_zero]
  rw [hdiff] at hzero hlower
  have hstage : ∀ n : ℕ, ∀ ξ ∈ F n, ∃ N : ℕ, sTarget^[N] ξ = 0 := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      intro ξ hξ
      obtain ⟨j, hj⟩ := hlower n ξ hξ
      obtain ⟨N, hN⟩ := ih (sTarget^[j] ξ) hj
      exact ⟨N + j, by rw [Function.iterate_add_apply]; exact hN⟩
  intro ξ
  obtain ⟨n, hn⟩ := hexh ξ
  exact hstage n ξ hn

/-- **Vacuum fractions preserve local nilpotence on a `LocalizedModule`** (X 6945–6946):
if an `A`-linear endomorphism `f` is locally nilpotent on `M`, then `LocalizedModule.map S f`
is locally nilpotent on `LocalizedModule S M`. -/
theorem locallyNilpotent_localizedModule {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) (f : Module.End A M) (h : ∀ m : M, ∃ N : ℕ, f^[N] m = 0) :
    ∀ x : LocalizedModule S M, ∃ N : ℕ, (LocalizedModule.map S f)^[N] x = 0 := by
  have hiter : ∀ (N : ℕ) (m : M) (s : S),
      (LocalizedModule.map S f)^[N] (LocalizedModule.mk m s) =
        LocalizedModule.mk (f^[N] m) s := by
    intro N m s
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact LocalizedModule.map_mk S f (f^[N] m) s
  intro x
  refine LocalizedModule.induction_on (fun m s => ?_) x
  obtain ⟨N, hN⟩ := h m
  exact ⟨N, by rw [hiter N m s, hN, LocalizedModule.zero_mk]⟩

/-- **Vacuum fractions preserve local nilpotence for arbitrary commuting denominator actions**
(X 6945–6946): if `ι : H →ₗ[k] Hloc` intertwines `f` with `floc`, and every class `y : Hloc`
can be cleared into the image of `ι` by an injective endomorphism `t` commuting with `floc`
(such as multiplication by a product of invertible ordinary slot classes), then local
nilpotence of `f` on `H` implies local nilpotence of `floc` on `Hloc`. -/
theorem locallyNilpotent_of_localized_fractions {H Hloc : Type*} [AddCommGroup H] [Module k H]
    [AddCommGroup Hloc] [Module k Hloc]
    (ι : H →ₗ[k] Hloc) (f : Module.End k H) (floc : Module.End k Hloc)
    (hinter : ∀ x : H, floc (ι x) = ι (f x))
    (hclear : ∀ y : Hloc, ∃ (t : Module.End k Hloc),
      Function.Injective t ∧ (∀ z, t (floc z) = floc (t z)) ∧ ∃ x : H, t y = ι x)
    (hnil : ∀ x : H, ∃ N : ℕ, f^[N] x = 0) :
    ∀ y : Hloc, ∃ N : ℕ, floc^[N] y = 0 := by
  have hinter_iter : ∀ (N : ℕ) (x : H), floc^[N] (ι x) = ι (f^[N] x) := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hinter]
  intro y
  obtain ⟨t, htinj, htcomm, x, htx⟩ := hclear y
  have htcomm_iter : ∀ (N : ℕ) (z : Hloc), t (floc^[N] z) = floc^[N] (t z) := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', htcomm, ih]
  obtain ⟨N, hN⟩ := hnil x
  refine ⟨N, htinj ?_⟩
  rw [htcomm_iter N y, htx, hinter_iter N x, hN, map_zero, map_zero]

/-- Local nilpotence of a `Sweep` morphism on objectwise cohomology transfers across any
objectwise quasi-isomorphism intertwining the two sweeps (X 6928–6930, 6953). -/
theorem Sweep.locallyNilpotent_of_quasiIso {R : DGCat k} {M M' : R.LeftModule} {a b : ℤ}
    (s : Sweep M a b) (s' : Sweep M' a b) (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (hcomm : ∀ (c : R.Obj) (ξ : (M.obj c).H),
      (φ.app c).mapH (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c) ξ) =
        GComplex.Hom.bishiftMapH (A := M'.obj c) (s'.app c) ((φ.app c).mapH ξ))
    (hnil : ∀ (c : R.Obj) (ξ : (M.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c))^[N] ξ = 0) :
    ∀ (c : R.Obj) (η : (M'.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := M'.obj c) (s'.app c))^[N] η = 0 := by
  intro c η
  obtain ⟨ξ, rfl⟩ := (hφ c).2 η
  have hiter : ∀ (N : ℕ) (ζ : (M.obj c).H),
      (GComplex.Hom.bishiftMapH (A := M'.obj c) (s'.app c))^[N] ((φ.app c).mapH ζ) =
        (φ.app c).mapH ((GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c))^[N] ζ) := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih =>
      intro ζ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm]
  obtain ⟨N, hN⟩ := hnil c ξ
  exact ⟨N, by rw [hiter N ξ, hN, map_zero]⟩

/-- Chain-level intertwiner version of `Sweep.locallyNilpotent_of_quasiIso`. -/
theorem Sweep.locallyNilpotent_of_chain_intertwine {R : DGCat k} {M M' : R.LeftModule} {a b : ℤ}
    (s : Sweep M a b) (s' : Sweep M' a b) (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (hcomm : ∀ (c : R.Obj) (x : (M.obj c).V),
      (φ.app c).f ((s.app c).f x) = (s'.app c).f ((φ.app c).f x))
    (hnil : ∀ (c : R.Obj) (ξ : (M.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c))^[N] ξ = 0) :
    ∀ (c : R.Obj) (η : (M'.obj c).H),
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := M'.obj c) (s'.app c))^[N] η = 0 := by
  refine Sweep.locallyNilpotent_of_quasiIso s s' φ hφ (fun c ξ => ?_) hnil
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  exact GComplex.cls_congr _ _ _ (hcomm c x)

end LocalNilpotence

/-! ### 4. Exterior torus lift translations and collar-cone placement (X 6923–6930, 6950–6954) -/

section LiftTranslationsAndCones

variable {k : Type} [Field k] {R : DGCat k}

/-- If two morphisms of left modules compose in either order to an objectwise quasi-isomorphism
(X 6925–6929: opposite exterior boundary torus insertions compose in either order to the
invertible ordinary slot class `t`), then both morphisms are objectwise quasi-isomorphisms. -/
theorem quasiIso_of_comp_both_quasiIso {M M' : R.LeftModule}
    (fwd : M.Hom M') (bwd : M'.Hom M)
    (hbf : ∀ c, ((bwd.comp fwd).app c).QuasiIso)
    (hfb : ∀ c, ((fwd.comp bwd).app c).QuasiIso) :
    (∀ c, (fwd.app c).QuasiIso) ∧ (∀ c, (bwd.app c).QuasiIso) := by
  have hcomp_bf : ∀ c, ((bwd.comp fwd).app c).mapH = (bwd.app c).mapH ∘ₗ (fwd.app c).mapH :=
    fun c => LinearMap.ext fun ξ => GComplex.Hom.mapH_comp (bwd.app c) (fwd.app c) ξ
  have hcomp_fb : ∀ c, ((fwd.comp bwd).app c).mapH = (fwd.app c).mapH ∘ₗ (bwd.app c).mapH :=
    fun c => LinearMap.ext fun ξ => GComplex.Hom.mapH_comp (fwd.app c) (bwd.app c) ξ
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have h1 : Function.Bijective ((bwd.app c).mapH ∘ (fwd.app c).mapH) := by
      have hb : Function.Bijective ((bwd.comp fwd).app c).mapH := hbf c
      rwa [hcomp_bf c] at hb
    have h2 : Function.Bijective ((fwd.app c).mapH ∘ (bwd.app c).mapH) := by
      have hb : Function.Bijective ((fwd.comp bwd).app c).mapH := hfb c
      rwa [hcomp_fb c] at hb
    exact ⟨Function.Injective.of_comp h1.1, Function.Surjective.of_comp h2.2⟩
  · have h1 : Function.Bijective ((bwd.app c).mapH ∘ (fwd.app c).mapH) := by
      have hb : Function.Bijective ((bwd.comp fwd).app c).mapH := hbf c
      rwa [hcomp_bf c] at hb
    have h2 : Function.Bijective ((fwd.app c).mapH ∘ (bwd.app c).mapH) := by
      have hb : Function.Bijective ((fwd.comp bwd).app c).mapH := hfb c
      rwa [hcomp_fb c] at hb
    exact ⟨Function.Injective.of_comp h2.1, Function.Surjective.of_comp h1.2⟩

/-- **Width-zero exterior torus lift invariance** (X 6925–6930): if opposite exterior boundary
torus insertions `fwd : M → M'` and `bwd : M' → M` compose in either order to an objectwise
quasi-isomorphism, then `UpperFreeRetract pt i₀ M'` implies `UpperFreeRetract pt i₀ M` with the
exact same shift bound `i₀`. -/
theorem UpperFreeRetract.of_opposite_insertions {pt : R.Obj} {i₀ : ℤ} {M M' : R.LeftModule}
    (fwd : M.Hom M') (bwd : M'.Hom M)
    (hbf : ∀ c, ((bwd.comp fwd).app c).QuasiIso)
    (hfb : ∀ c, ((fwd.comp bwd).app c).QuasiIso)
    (h : UpperFreeRetract pt i₀ M') : UpperFreeRetract pt i₀ M := by
  obtain ⟨hfwd, hbwd⟩ := quasiIso_of_comp_both_quasiIso fwd bwd hbf hfb
  obtain ⟨F, ι, r, hri, hF⟩ := h
  refine ⟨F, ι.comp fwd, bwd.comp r, fun c => ?_, hF⟩
  have h1 : (((bwd.comp r).comp (ι.comp fwd)).app c) =
      (bwd.app c).comp (((r.comp ι).app c).comp (fwd.app c)) := rfl
  rw [h1]
  exact GComplex.Hom.quasiIso_comp (GComplex.Hom.quasiIso_comp (hfwd c) (hri c)) (hbwd c)

/-- **Exterior torus translations preserve `Sweep` cones** (X 6953): if `φ : M → M'` is an
objectwise quasi-isomorphism intertwining `s : Sweep M a b` with `s' : Sweep M' a b` on chains,
then `UpperSeries base i₀ (LeftModule.cone s)` implies
`UpperSeries base i₀ (LeftModule.cone s')` with the exact same `i₀` and `base`. -/
theorem Sweep.cone_upperSeries_of_chain_intertwine {base : ℤ → R.LeftModule → Prop} {i₀ a b : ℤ}
    {M M' : R.LeftModule} (s : Sweep M a b) (s' : Sweep M' a b) (φ : M.Hom M')
    (hφ : ∀ c, (φ.app c).QuasiIso)
    (hcomm : ∀ (c : R.Obj) (x : (M.obj c).V),
      (φ.app c).f ((s.app c).f x) = (s'.app c).f ((φ.app c).f x))
    (hser : UpperSeries base i₀ (LeftModule.cone s)) :
    UpperSeries base i₀ (LeftModule.cone s') := by
  let u := φ.bishift a b
  let coneIso : (LeftModule.cone s).Hom (LeftModule.cone s') :=
    LeftModule.coneComparison s s' u φ hcomm
  have hconeIso : ∀ c, (coneIso.app c).QuasiIso := fun c =>
    GComplex.coneComparison_quasiIso (s.app c) (s'.app c) (u.app c) (φ.app c) (hcomm c)
      (LeftModule.Hom.bishift_quasiIso φ a b (hφ c)) (hφ c)
  exact .quasiIso coneIso hconeIso hser

/-- **Transfer commutes with cones for `UpperSeries`** (X 6952–6953): for any dg functors
`vacuum : R → C` and `place : K → C`, `UpperSeries` of `vacuum.transfer place (LeftModule.cone ψ)`
agrees with `UpperSeries` of `LeftModule.cone (vacuum.transferMap place ψ)`. -/
theorem UpperSeries.of_transfer_cone {C K : DGCat k} (vacuum : R.DGFunctor C)
    (place : K.DGFunctor C) {base : ℤ → R.LeftModule → Prop} {i : ℤ}
    {N N' : K.LeftModule} (ψ : N.Hom N')
    (h : UpperSeries base i (vacuum.transfer place (LeftModule.cone ψ))) :
    UpperSeries base i (LeftModule.cone (vacuum.transferMap place ψ)) := by
  let B := Bimodule.ofFunctor place
  refine .quasiIso (vacuum.restrictLeftCone (B.mapTensorLeft ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id) ?_
  exact .quasiIso' (vacuum.restrictLeftMap (B.tensorLeftModuleCone ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _
      (B.tensorLeftModuleCone_bijective ψ (vacuum.obj c))) h

/-- Converse of `UpperSeries.of_transfer_cone`. -/
theorem UpperSeries.transfer_cone_of {C K : DGCat k} (vacuum : R.DGFunctor C)
    (place : K.DGFunctor C) {base : ℤ → R.LeftModule → Prop} {i : ℤ}
    {N N' : K.LeftModule} (ψ : N.Hom N')
    (h : UpperSeries base i (LeftModule.cone (vacuum.transferMap place ψ))) :
    UpperSeries base i (vacuum.transfer place (LeftModule.cone ψ)) := by
  let B := Bimodule.ofFunctor place
  refine .quasiIso (vacuum.restrictLeftMap (B.tensorLeftModuleCone ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _
      (B.tensorLeftModuleCone_bijective ψ (vacuum.obj c))) ?_
  exact .quasiIso' (vacuum.restrictLeftCone (B.mapTensorLeft ψ))
    (fun c => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id) h

/-- **Exact placement of a finite `UpperSeries` collar construction** (X 6952–6953):
if a left `K`-module `N` is built by `UpperSeries collarBase i₀ N` and every generator in
`collarBase` transfers under `vacuum.transfer place` into `UpperSeries base`, then
`vacuum.transfer place N` belongs to `UpperSeries base i₀`. -/
theorem UpperSeries.transfer {C K : DGCat k} (vacuum : R.DGFunctor C)
    (place : K.DGFunctor C) {collarBase : ℤ → K.LeftModule → Prop}
    {base : ℤ → R.LeftModule → Prop}
    (hbase : ∀ j M, collarBase j M → UpperSeries base j (vacuum.transfer place M))
    {i₀ : ℤ} {N : K.LeftModule} (h : UpperSeries collarBase i₀ N) :
    UpperSeries base i₀ (vacuum.transfer place N) := by
  induction h with
  | base h => exact hbase _ _ h
  | zero h => exact .zero fun c => barTensor_acyclic _ _ h
  | mono hij _ ih => exact .mono hij ih
  | cone φ _ _ ihL ihL' =>
    exact UpperSeries.transfer_cone_of vacuum place φ (.cone (vacuum.transferMap place φ) ihL ihL')
  | ext φ _ _ ihL ihc =>
    exact .ext (vacuum.transferMap place φ) ihL (UpperSeries.of_transfer_cone vacuum place φ ihc)
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (vacuum.transferMap place φ) (vacuum.transferMap_quasiIso place φ hφ) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (vacuum.transferMap place φ) (vacuum.transferMap_quasiIso place φ hφ) ih

/-- **Placing a collar sweep cone into `G.C`** (X 6952–6953): given a closed bidegree-`(a, b)`
endomorphism `u : (K.Hom X X).V` in a collar dg category `K`, if the cone of the Yoneda sweep
`((K.yoneda X).ofShiftedElement X a b u hu hdeg)` belongs to `UpperSeries collarBase i₀`, and
every `collarBase` generator transfers under `vacuum.transfer place` into `UpperSeries base`,
then the cone of `vacuumHomPreCompSweep vacuum ((place.map X X).f u) ...` belongs to
`UpperSeries base i₀`. -/
theorem UpperSeries.cone_yoneda_sweep {C K : DGCat k} (vacuum : R.DGFunctor C)
    (place : K.DGFunctor C) {collarBase : ℤ → K.LeftModule → Prop}
    {base : ℤ → R.LeftModule → Prop}
    (hbase : ∀ j M, collarBase j M → UpperSeries base j (vacuum.transfer place M))
    {X : K.Obj} {a b i₀ : ℤ} (u : (K.Hom X X).V)
    (hu : (K.Hom X X).d u = 0) (hdeg : u ∈ (K.Hom X X).deg a b)
    (hcone : UpperSeries collarBase i₀
      (LeftModule.cone ((K.yoneda X).ofShiftedElement X a b u hu hdeg))) :
    UpperSeries base i₀
      (LeftModule.cone (vacuumHomPreCompSweep vacuum ((place.map X X).f u)
        ((place.map X X).map_closed hu) ((place.map X X).map_mem_deg hdeg))) := by
  let B := Bimodule.ofFunctor place
  let η : ((K.yoneda X).bishift a b).Hom (K.yoneda X) :=
    (K.yoneda X).ofShiftedElement X a b u hu hdeg
  let sPlace := vacuumHomPreCompSweep vacuum ((place.map X X).f u)
    ((place.map X X).map_closed hu) ((place.map X X).map_mem_deg hdeg)
  let eX : (vacuum.transfer place (K.yoneda X)).Hom (vacuumHom vacuum (place.obj X)) :=
    vacuum.restrictLeftMap (place.induceRepresentable X)
  have heX : ∀ c, (eX.app c).QuasiIso := fun c =>
    Bimodule.leftUnitHom_quasiIso B X (vacuum.obj c)
  let tb : ((vacuum.transfer place (K.yoneda X)).bishift a b).Hom
      (vacuum.transfer place ((K.yoneda X).bishift a b)) :=
    vacuum.transferBishift place (K.yoneda X) a b
  have htb : ∀ c, (tb.app c).QuasiIso := vacuum.transferBishift_quasiIso place (K.yoneda X) a b
  let η' : ((vacuum.transfer place (K.yoneda X)).bishift a b).Hom
      (vacuum.transfer place (K.yoneda X)) :=
    (vacuum.transferMap place η).comp tb
  have hcomm1 : ∀ c x,
      ((LeftModule.Hom.id _).app c).f ((η'.app c).f x) =
        ((vacuum.transferMap place η).app c).f ((tb.app c).f x) :=
    fun _ _ => rfl
  let coneIso1 : (LeftModule.cone η').Hom (LeftModule.cone (vacuum.transferMap place η)) :=
    LeftModule.coneComparison η' (vacuum.transferMap place η) tb (LeftModule.Hom.id _) hcomm1
  have hconeIso1 : ∀ c, (coneIso1.app c).QuasiIso := fun c =>
    GComplex.coneComparison_quasiIso (η'.app c) ((vacuum.transferMap place η).app c)
      (tb.app c) (GComplex.Hom.id _) (hcomm1 c) (htb c)
      (GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id)
  have hcomm2 : ∀ c x, (eX.app c).f ((η'.app c).f x) =
      (sPlace.app c).f (((eX.bishift a b).app c).f x) := by
    intro c x
    have hcomp : (η'.app c).f x =
        barMapV false (B.right (vacuum.obj c)) (L := K.yoneda X) (L' := K.yoneda X)
          (fun d => (η.app d).f) x := by
      change barMapV false (B.right (vacuum.obj c)) (L := (K.yoneda X).bishift a b)
          (L' := K.yoneda X) (fun d => (η.app d).f)
          (barMapV false (B.right (vacuum.obj c)) (L := K.yoneda X)
            (L' := (K.yoneda X).bishift a b) (fun _ => LinearMap.id) x) = _
      exact (barMapV_comp false false (B.right (vacuum.obj c))
        (L := K.yoneda X) (L' := (K.yoneda X).bishift a b) (L'' := K.yoneda X)
        (fun d => (η.app d).f) (fun _ => LinearMap.id) x).trans
        (barMapV_congr false (B.right (vacuum.obj c)) (L := K.yoneda X) (L' := K.yoneda X)
          (fun _ _ => rfl) x)
    rw [hcomp]
    exact yonedaAug_precomp (B.right (vacuum.obj c)) X X u x
  let coneIso2 : (LeftModule.cone η').Hom (LeftModule.cone sPlace) :=
    LeftModule.coneComparison η' sPlace (eX.bishift a b) eX hcomm2
  have hconeIso2 : ∀ c, (coneIso2.app c).QuasiIso := fun c =>
    GComplex.coneComparison_quasiIso (η'.app c) (sPlace.app c)
      ((eX.bishift a b).app c) (eX.app c) (hcomm2 c)
      (LeftModule.Hom.bishift_quasiIso eX a b (heX c)) (heX c)
  exact .quasiIso coneIso2 hconeIso2 (.quasiIso' coneIso1 hconeIso1
    (UpperSeries.of_transfer_cone vacuum place η
      (UpperSeries.transfer vacuum place hbase hcone)))

end LiftTranslationsAndCones

/-! ### 5. Assembly of `GeometricUpperInputs` (Lemma X:11.3(2), X 6923–6958) -/

section Assembly

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj} (G : PageTestGeometry R pt)

/-- **Width-zero geometric data for Lemma X:11.3(2)** (X 6923–6930) on a label `l` with
`G.totalWidth l = 0`: an `UpperFreeRetract` at the reference lift `l` together with opposite
exterior boundary torus lift translations for every relift `a : l.Relift`. -/
structure ZeroWidthSweepData (l : G.Label) where
  /-- Uniform `h`-shift upper bound of the free-module resolution at the reference lift. -/
  i₀ : ℤ
  /-- The width-zero test at the reference lift is a retract of shifted free modules. -/
  refRetract : UpperFreeRetract pt i₀ (G.test l)
  /-- Exterior boundary torus insertion from `a` to the reference lift `l`. -/
  fwd : ∀ a : l.Relift, (G.test a.val).Hom (G.test l)
  /-- Opposite exterior boundary torus insertion from the reference lift `l` to `a`. -/
  bwd : ∀ a : l.Relift, (G.test l).Hom (G.test a.val)
  /-- Opposite insertions compose to a quasi-isomorphism in the first order (slot unit `t`). -/
  bwd_fwd_quasiIso : ∀ (a : l.Relift) (c : R.Obj), (((bwd a).comp (fwd a)).app c).QuasiIso
  /-- Opposite insertions compose to a quasi-isomorphism in the opposite order. -/
  fwd_bwd_quasiIso : ∀ (a : l.Relift) (c : R.Obj), (((fwd a).comp (bwd a)).app c).QuasiIso

/-- Every relift of a width-zero label with `ZeroWidthSweepData` admits an `UpperFreeRetract`
with the same shift bound `i₀` (X 6923–6930). -/
theorem ZeroWidthSweepData.all_relifts {G : PageTestGeometry R pt} {l : G.Label}
    (D : ZeroWidthSweepData G l) :
    ∀ a : l.Relift, UpperFreeRetract pt D.i₀ (G.test a.val) :=
  fun a => D.refRetract.of_opposite_insertions (D.fwd a) (D.bwd a)
    (D.bwd_fwd_quasiIso a) (D.fwd_bwd_quasiIso a)

/-- **Skeletal-filtration and vacuum-fraction local-nilpotence witness** at an object `c : R.Obj`
for a sweep `s : Sweep M (2 * m) (-(2 * m))` (X 6936–6946): pre-localized marked Hom cohomology
`Hpre` carrying an exhaustive `ℕ`-filtration `filt` on which target-end and source-end paired
sweep insertions agree on associated graded while the source-end insertion vanishes at `w^{-m}`
(vacuum regularity), together with a fraction-clearing map `ι : Hpre →ₗ[k] (M.obj c).H`. -/
structure SweepNilpotenceWitness {M : R.LeftModule} {m : ℤ}
    (s : Sweep M (2 * m) (-(2 * m))) (c : R.Obj) where
  /-- Pre-localized marked Hom cohomology module before vacuum fractions. -/
  Hpre : Type
  [addCommGroup : AddCommGroup Hpre]
  [module : Module k Hpre]
  /-- Exhaustive finite skeletal filtration on `Hpre`. -/
  filt : ℕ → Submodule k Hpre
  filt_exhaustive : ∀ x : Hpre, ∃ n : ℕ, x ∈ filt n
  /-- Target-end insertion of the `w^{-m}` paired sweep coefficient on `Hpre`. -/
  sTarget : Module.End k Hpre
  /-- Source-end (vacuum) insertion of the `w^{-m}` paired sweep coefficient on `Hpre`. -/
  sSource : Module.End k Hpre
  /-- End-insertion agreement on stage `0` of the skeletal filtration (Theorem F:4.4). -/
  agree_zero : ∀ x ∈ filt 0, (sTarget - sSource) x = 0
  /-- End-insertion agreement lowers every higher stage of the skeletal filtration. -/
  agree_step : ∀ n x, x ∈ filt (n + 1) → (sTarget - sSource) x ∈ filt n
  /-- Vacuum regularity forces the source-end `w^{-m}` coefficient to vanish (X 6940–6941). -/
  vacuum_zero : sSource = 0
  /-- Localization map from pre-localized marked Hom cohomology to `(M.obj c).H`. -/
  toLoc : Hpre →ₗ[k] (M.obj c).H
  /-- `toLoc` intertwines `sTarget` with the cohomology action of `s` at `c`. -/
  intertwine : ∀ x : Hpre,
    GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c) (toLoc x) = toLoc (sTarget x)
  /-- Every localized class is cleared into the image of `toLoc` by an injective commuting
  denominator action (vacuum slot fractions, X 6945–6946). -/
  clear : ∀ ξ : (M.obj c).H, ∃ (t : Module.End k (M.obj c).H),
    Function.Injective t ∧
    (∀ ζ, t (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c) ζ) =
      GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c) (t ζ)) ∧
    ∃ x : Hpre, t ξ = toLoc x

attribute [instance] SweepNilpotenceWitness.addCommGroup SweepNilpotenceWitness.module

/-- A `SweepNilpotenceWitness` implies pointwise local nilpotence of `s` on `H(M(c))`
(X 6936–6946). -/
theorem SweepNilpotenceWitness.locallyNilpotent {M : R.LeftModule} {m : ℤ}
    {s : Sweep M (2 * m) (-(2 * m))} {c : R.Obj} (W : SweepNilpotenceWitness s c) :
    ∀ ξ : (M.obj c).H,
      ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c))^[N] ξ = 0 :=
  locallyNilpotent_of_localized_fractions W.toLoc W.sTarget
    (GComplex.Hom.bishiftMapH (A := M.obj c) (s.app c)) W.intertwine W.clear
    (locallyNilpotent_of_filtration_agreement W.filt W.filt_exhaustive W.sTarget W.sSource
      W.agree_zero W.agree_step W.vacuum_zero)

/-- **Positive-width geometric sweep data for Lemma X:11.3(2)** (X 6931–6954) on a label `l`
with `0 < G.totalWidth l`:
* a positive node width `m > 0`, a finite list `terms` of strictly smaller total width, and an
  upper `h`-shift bound `i₀`;
* a collar dg category `collar`, placement functor `place : collar → G.C`, collar object `obj`,
  and closed bidegree-`(2m, -2m)` paired leading sweep endomorphism `collarSweep` whose collar
  Yoneda cone has a finite smaller-width construction placing into `ModuleWidthTerm G terms`;
* skeletal-filtration + vacuum-fraction local-nilpotence witnesses at the reference lift;
* exterior torus lift translations intertwining the reference sweep with the sweep at every
  relift `a : l.Relift`. -/
structure CollarSweepData (l : G.Label) where
  /-- Positive transverse width `m > 0` at the active node cut (X 6931–6934). -/
  m : ℤ
  hm : 0 < m
  /-- Uniform upper `h`-shift bound of the smaller-width collar-cone construction. -/
  i₀ : ℤ
  /-- Finite list of smaller-total-width labels appearing in the collar cone. -/
  terms : List G.Label
  hterms : ∀ l' ∈ terms, G.totalWidth l' < G.totalWidth l
  /-- The collar dg category in which the sweep cone is constructed (Theorem F:4.4). -/
  collar : DGCat k
  /-- Placement functor placing the collar construction back into `l` (X 6952–6953). -/
  place : collar.DGFunctor G.C
  /-- The collar object whose placement is `l.simple`. -/
  obj : collar.Obj
  /-- Comparison quasi-isomorphism identifying `vacuumHom G.vacuum (place.obj obj)` with
  `G.test l` (for example, the identity when `place.obj obj = l.simple`). -/
  placeIso : (vacuumHom G.vacuum (place.obj obj)).Hom (G.test l)
  placeIso_quasiIso : ∀ c, (placeIso.app c).QuasiIso
  /-- The paired leading sweep endomorphism `s` of bidegree `(2m, -2m)` in `collar`. -/
  collarSweep : (collar.Hom obj obj).V
  collarSweep_closed : (collar.Hom obj obj).d collarSweep = 0
  collarSweep_deg : collarSweep ∈ (collar.Hom obj obj).deg (2 * m) (-(2 * m))
  /-- Base predicate of smaller-width collar factorizations in `collar`. -/
  collarBase : ℤ → collar.LeftModule → Prop
  /-- Finite smaller-width construction of the collar sweep cone (Theorem F:4.4, X 6951–6952). -/
  collarCone : UpperSeries collarBase i₀
    (LeftModule.cone ((collar.yoneda obj).ofShiftedElement obj (2 * m) (-(2 * m))
      collarSweep collarSweep_closed collarSweep_deg))
  /-- Every collar factorization places into `UpperSeries (ModuleWidthTerm G terms)`. -/
  place_base : ∀ j N, collarBase j N →
    UpperSeries (ModuleWidthTerm G terms) j (G.vacuum.transfer place N)
  /-- Local-nilpotence witness at the placed collar sweep for every object `c : R.Obj`. -/
  nilWitness : ∀ c : R.Obj,
    SweepNilpotenceWitness
      (vacuumHomPreCompSweep G.vacuum ((place.map obj obj).f collarSweep)
        ((place.map obj obj).map_closed collarSweep_closed)
        ((place.map obj obj).map_mem_deg collarSweep_deg)) c
  /-- The reference sweep on `G.test l`, intertwined with the placed collar sweep. -/
  refSweep : Sweep (G.test l) (2 * m) (-(2 * m))
  refSweep_intertwine : ∀ (c : R.Obj) (x : ((vacuumHom G.vacuum (place.obj obj)).obj c).V),
    (placeIso.app c).f
      (((vacuumHomPreCompSweep G.vacuum ((place.map obj obj).f collarSweep)
        ((place.map obj obj).map_closed collarSweep_closed)
        ((place.map obj obj).map_mem_deg collarSweep_deg)).app c).f x) =
      (refSweep.app c).f ((placeIso.app c).f x)
  /-- Sweep at each relift `a : l.Relift`, intertwined with `refSweep` by exterior boundary
  torus lift translation (X 6953). -/
  reliftSweep : ∀ a : l.Relift, Sweep (G.test a.val) (2 * m) (-(2 * m))
  /-- Exterior boundary torus translation from the reference lift `l` to `a`. -/
  translate : ∀ a : l.Relift, (G.test l).Hom (G.test a.val)
  translate_quasiIso : ∀ (a : l.Relift) (c : R.Obj), ((translate a).app c).QuasiIso
  translate_intertwine : ∀ (a : l.Relift) (c : R.Obj) (x : ((G.test l).obj c).V),
    ((translate a).app c).f ((refSweep.app c).f x) =
      ((reliftSweep a).app c).f (((translate a).app c).f x)

/-- **Master geometric sweep package for Lemma X:11.3(2)** (X 6923–6958): combines
`ZeroWidthSweepData` at total width zero and `CollarSweepData` at positive total width. -/
structure SweepUpperInputs (G : PageTestGeometry R pt) where
  /-- Width-zero free-retract and exterior-torus translation data (X 6923–6930). -/
  zero : ∀ l : G.Label, G.totalWidth l = 0 → ZeroWidthSweepData G l
  /-- Positive-width collar sweep, local-nilpotence, and translation data (X 6931–6954). -/
  pos : ∀ l : G.Label, 0 < G.totalWidth l → CollarSweepData G l

variable {G}

/-- **Construct `GeometricUpperInputs G` from `SweepUpperInputs G`** (X 6923–6954). -/
theorem SweepUpperInputs.toGeometricUpperInputs (I : SweepUpperInputs G) :
    GeometricUpperInputs G where
  zero l h0 := ⟨(I.zero l h0).i₀, (I.zero l h0).all_relifts⟩
  sweep l hpos := by
    let D := I.pos l hpos
    let sCollar := vacuumHomPreCompSweep G.vacuum ((D.place.map D.obj D.obj).f D.collarSweep)
      ((D.place.map D.obj D.obj).map_closed D.collarSweep_closed)
      ((D.place.map D.obj D.obj).map_mem_deg D.collarSweep_deg)
    have hCollarCone : UpperSeries (ModuleWidthTerm G D.terms) D.i₀ (LeftModule.cone sCollar) :=
      UpperSeries.cone_yoneda_sweep G.vacuum D.place D.place_base D.collarSweep
        D.collarSweep_closed D.collarSweep_deg D.collarCone
    have hCollarNil : ∀ (c : R.Obj) (ξ : ((vacuumHom G.vacuum (D.place.obj D.obj)).obj c).H),
        ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := (vacuumHom G.vacuum (D.place.obj D.obj)).obj c)
          (sCollar.app c))^[N] ξ = 0 :=
      fun c => (D.nilWitness c).locallyNilpotent
    have hRefCone : UpperSeries (ModuleWidthTerm G D.terms) D.i₀ (LeftModule.cone D.refSweep) :=
      Sweep.cone_upperSeries_of_chain_intertwine sCollar D.refSweep D.placeIso D.placeIso_quasiIso
        D.refSweep_intertwine hCollarCone
    have hRefNil : ∀ (c : R.Obj) (ξ : ((G.test l).obj c).H),
        ∃ N : ℕ, (GComplex.Hom.bishiftMapH (A := (G.test l).obj c) (D.refSweep.app c))^[N] ξ = 0 :=
      Sweep.locallyNilpotent_of_chain_intertwine sCollar D.refSweep D.placeIso D.placeIso_quasiIso
        D.refSweep_intertwine hCollarNil
    refine ⟨D.m, D.i₀, D.terms, D.hm, D.hterms, fun a =>
      ⟨D.reliftSweep a,
        Sweep.locallyNilpotent_of_chain_intertwine D.refSweep (D.reliftSweep a) (D.translate a)
          (D.translate_quasiIso a) (D.translate_intertwine a) hRefNil,
        Sweep.cone_upperSeries_of_chain_intertwine D.refSweep (D.reliftSweep a) (D.translate a)
          (D.translate_quasiIso a) (D.translate_intertwine a) hRefCone⟩⟩

/-- **Lemma X:11.3(2) uniformly over all lifts** (X 6909–6911, 6923–6958) directly from
`SweepUpperInputs G`, for every bounded-above right test module `T`. -/
theorem SweepUpperInputs.exists_upper (I : SweepUpperInputs G) {T : R.RightModule}
    {n₀ : ℤ} (hT : (T.obj pt).CohHLE n₀) (l : G.Label) :
    ∃ B : ℤ, ∀ a : l.Relift, (barTensor T (G.test a.val)).CohHLE B :=
  (I.toGeometricUpperInputs.toUpperInputs T).exists_upper hT l

end Assembly

end PageCalculation

end ExoticS4
