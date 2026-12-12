/-
Paper X, Sections 11.5–11.6 (X 7075–7586): test-module-independent tube reduction, pass tables,
twist-parameterized crossing steps, and full `GeometricSupportInputs` over a cohomologically
nonpositive dg category `R'_o`.
-/
module

public import ExoticS4.Paper.PageEstimate.ModuleSeries

/-!
# Test-module-independent Sections 11.5–11.6 and `GeometricSupportInputs`

Building on `PageEstimate/ModuleSeries.lean` (module-level shift retracts, nonpositive-model
restriction, `GeometricUpperInputs`, and `UniformSweepBound`), this file formalizes the
remaining test-module-independent algebraic inputs of Paper X Sections 11.5–11.6:

1. **Section 11.5 (`ModuleShiftedBase`, `GeometricTubeReduction`, `GeometricTubeClosure`,
   `GeometricPassTable`, `GeometricPassFamily`)**: module-level tube reduction, two-pass table,
   and nonpositive-model restriction, proving `PassFamily.cohGE` for every bounded-above right
   test module `T` (X 7075–7468).
2. **Section 11.6 (`exists_large_twist`, `ModuleSmallerFactor`, `GeometricStackFactors`,
   `GeometricCrossingData`, `TwistCrossingFamily`)**: proves the arithmetic growth of the
   twist-coordinate crossing counts `d(b₁) = |m b₁ - m₁ b|` and
   `d'(b₁) = |m b₁ - m₁ b + m₂ c|` for `|b₁| ≥ B₀` (X 7501–7534), and lifts a twist family
   to `CrossingStep` for every right test module `T`.
3. **Full assembly (`GeometricSupportInputs`, `GeometricSupportInputs.relative_bound`)**: a
   single `T`- and `n`-independent package fixing `page`, `simple`, `stack`, and `heart` once
   outside `∀ T hT n`, yielding `∀ l, (G.test l).HasRelativeBound 0` from cohomological
   nonpositivity `∀ a b, (R.Hom a b).CohHLE 0` alone (X 6877–6885, 7469–7586).
-/

@[expose] public section

namespace ExoticS4

open DGCat

namespace PageCalculation

variable {k : Type} [Field k] {R : DGCat k}

/-! ### 4. Test-module-independent Section 11.5 (X 7075–7468) -/

section GeometricPass

variable {pt : R.Obj} (G : PageTestGeometry R pt)

/-- Module-level analogue of `ShiftedBase T base`: `M` is a retract (up to objectwise
quasi-isomorphism) of a shift `M₀⟨a, b⟩` of a base module `M₀` of level `m`, with
`n ≤ m + a + b`. -/
def ModuleShiftedBase (base : ℤ → R.LeftModule → Prop) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (M₀ : R.LeftModule) (m a b : ℤ), base m M₀ ∧ n ≤ m + a + b ∧
    ModuleShiftRetract M M₀ (-a) (-b)

theorem ModuleShiftedBase.toShiftedBase {base : ℤ → R.LeftModule → Prop} {n : ℤ}
    {M : R.LeftModule} (h : ModuleShiftedBase base n M) (T : R.RightModule) :
    ShiftedBase T base n M := by
  obtain ⟨M₀, m, a, b, hm, hn, hsh⟩ := h
  exact ⟨M₀, m, a, b, hm, hn, hsh.testedShift T⟩

theorem ModuleShiftedBase.restrictLeft {R₀ : DGCat k} (F : R₀.DGFunctor R)
    {base : ℤ → R.LeftModule → Prop} {base₀ : ℤ → R₀.LeftModule → Prop}
    (hb : ∀ m M, base m M → base₀ m (F.restrictLeft M)) {n : ℤ} {M : R.LeftModule}
    (h : ModuleShiftedBase base n M) : ModuleShiftedBase base₀ n (F.restrictLeft M) := by
  obtain ⟨M₀, m, a, b, hm, hn, hsh⟩ := h
  exact ⟨F.restrictLeft M₀, m, a, b, hb m M₀ hm, hn, hsh.restrictLeft F⟩

/-- Test-module-independent version of `TubeReduction` (Lemma X:11.5, X 7121–7135). -/
structure GeometricTubeReduction {A : DGCat k} (place : A.DGFunctor G.C) {ι : Type}
    (L : ι → A.Obj) (base : ℤ → R.LeftModule → Prop) where
  /-- Sequence of annular simple labels indexed by width. -/
  simple : ℕ → ι
  /-- Exceptional-tube tensor power `X(V^{⊗ n})` in `A`. -/
  power : ℕ → A.Obj
  power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0
  /-- Closed bidegree-`(0, 0)` projection `power n → L (simple (n + 2))`. -/
  proj : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).V
  proj_closed : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).d (proj n) = 0
  proj_deg : ∀ n, proj n ∈ (A.Hom (power n) (L (simple (n + 2)))).deg 0 0
  proj_ne : ∀ n, (A.Hom (power n) (L (simple (n + 2)))).cls (proj n) (proj_closed n) ≠ 0
  start_zero : Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj (L (simple 0))))
  start_one : Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj (L (simple 1))))
  power_series : ∀ n,
    (∀ m ≤ n, Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj (L (simple m))))) →
      Series (ModuleShiftedBase base) 1 (vacuumHom G.vacuum (place.obj (power n)))
  /-- Remaining lower-width simple factors of `power n` alongside `simple (n + 2)`. -/
  powerFactors : ℕ → Multiset (ShiftLabel ι)
  power_filtration : ∀ n, ∃ e, SimpleFiltration L false
    ((simple (n + 2), 0, 0) ::ₘ powerFactors n) e (A.yoneda (power n))
  factor_small : ∀ n, ∀ x ∈ powerFactors n, x.1 ≠ simple (n + 2) ∧ ∃ m ≤ n, x.1 = simple m

/-- Test-module-independent version of `TubeClosure` (Section X:11.5, X 7075–7082, 7401–7420). -/
structure GeometricTubeClosure (base : ℤ → R.LeftModule → Prop) (s : ℤ) (cored : Bool) where
  /-- The annular dg category of the tube. -/
  A : DGCat k
  /-- Index type for simple objects in `A`. -/
  ι : Type
  /-- Simple objects of `A`. -/
  L : ι → A.Obj
  simples : A.SimpleLabels L
  /-- Placement functor from the tube category `A` into the ambient category `G.C`. -/
  place : A.DGFunctor G.C
  /-- Width-induction tube reduction data in `A`. -/
  reduction : GeometricTubeReduction G place L
    (fun n M => (cored = true → ∀ m, base m M) ∧ (cored = false → base (n + s) M))
  /-- Width of the simple object being evaluated. -/
  width : ℕ

variable {G}

/-- The left `R`-module obtained by placing the `width`-th simple of `c` into `G.C`. -/
def GeometricTubeClosure.term {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : GeometricTubeClosure G base s cored) : R.LeftModule :=
  vacuumHom G.vacuum (c.place.obj (c.L (c.reduction.simple c.width)))

/-- Module-level shift exactness for `ModuleShiftedBase`. -/
private theorem ModuleShiftedBase.bishift {base : ℤ → R.LeftModule → Prop} {n : ℤ}
    {M : R.LeftModule} (a b : ℤ) (h : ModuleShiftedBase base n M) :
    ModuleShiftedBase base (n + (a + b)) (M.bishift a b) := by
  obtain ⟨M₀, m, a₀, b₀, hm, hn, Z, q, i, hq, hi⟩ := h
  let i' : (Z.bishift a b).Hom (M₀.bishift (- -(a₀ + a)) (- -(b₀ + b))) :=
    { app := fun c =>
        { f := (i.app c).f
          comm := (i.app c).comm
          deg_le := fun h' q' x hx => by
            have hx' : x ∈ (Z.obj c).deg (h' - a) (q' - b) := hx
            have hy : (i.app c).f x ∈ (M₀.obj c).deg (h' - a - - -a₀) (q' - b - - -b₀) :=
              (i.app c).map_mem_deg hx'
            change (i.app c).f x ∈ (M₀.obj c).deg (h' - - -(a₀ + a)) (q' - - -(b₀ + b))
            have e1 : h' - a - - -a₀ = h' - - -(a₀ + a) := by omega
            have e2 : q' - b - - -b₀ = q' - - -(b₀ + b) := by omega
            rwa [e1, e2] at hy }
      natural := fun a' b' f x => i.natural a' b' f x }
  refine ⟨M₀, m, a₀ + a, b₀ + b, hm, by omega, Z.bishift a b, q.bishift a b, i',
    fun c => LeftModule.Hom.bishift_quasiIso q a b (hq c), ?_⟩
  rcases hi with hqi | ⟨r, hri⟩
  · exact Or.inl fun c => hqi c
  · let r' : (M₀.bishift (- -(a₀ + a)) (- -(b₀ + b))).Hom (Z.bishift a b) :=
      { app := fun c =>
          { f := (r.app c).f
            comm := (r.app c).comm
            deg_le := fun h' q' x hx => by
              have hx' : x ∈ (M₀.obj c).deg (h' - - -(a₀ + a)) (q' - - -(b₀ + b)) := hx
              have e1 : h' - - -(a₀ + a) = h' - a - - -a₀ := by omega
              have e2 : q' - - -(b₀ + b) = q' - b - - -b₀ := by omega
              rw [e1, e2] at hx'
              exact (r.app c).map_mem_deg hx' }
        natural := fun a' b' f x => r.natural a' b' f x }
    exact Or.inr ⟨r', fun c => hri c⟩

/-- Module-level `Series.bishift` for `ModuleShiftedBase`. -/
theorem Series.moduleBishift {base : ℤ → R.LeftModule → Prop} {n : ℤ} {M : R.LeftModule}
    (a b : ℤ) (h : Series (ModuleShiftedBase base) n M) :
    Series (ModuleShiftedBase base) (n + (a + b)) (M.bishift a b) := by
  induction h with
  | base h => exact .base (h.bishift a b)
  | zero h => exact .zero h
  | mono hm _ ih => exact .mono (by omega) ih
  | cone φ _ _ ihL ihL' =>
    refine .quasiIso (LeftModule.coneBishift φ a b) (LeftModule.coneBishift_quasiIso φ a b)
      (.cone (φ.bishift a b) ?_ ihL')
    rwa [add_right_comm] at ihL
  | ext φ _ _ ihL ihc =>
    exact .ext (φ.bishift a b) ihL (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ihc)
  | @suspend n N _ ih =>
    refine .quasiIso' (N.suspendBishift a b) (N.suspendBishift_quasiIso a b) ?_
    rw [sub_add_eq_add_sub]
    exact .suspend ih
  | fiber φ _ _ ihL' ihc =>
    refine .fiber (φ.bishift a b) ihL' (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ?_)
    rwa [sub_add_eq_add_sub] at ihc
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih

/-- Module-level `Series.transfer_bishift_yoneda` for `ModuleShiftedBase`. -/
theorem Series.module_transfer_bishift_yoneda {P : DGCat k} (place : P.DGFunctor G.C)
    {base : ℤ → R.LeftModule → Prop} (X : P.Obj) (a b : ℤ)
    (h : Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj X))) :
    Series (ModuleShiftedBase base) (a + b)
      (G.vacuum.transfer place ((P.yoneda X).bishift a b)) := by
  have h' := Series.moduleBishift a b h
  rw [zero_add] at h'
  exact .quasiIso (G.vacuum.transferBishift place (P.yoneda X) a b)
    (G.vacuum.transferBishift_quasiIso place (P.yoneda X) a b)
    (.quasiIso' ((G.vacuum.restrictLeftMap (place.induceRepresentable X)).bishift a b)
      (fun c => LeftModule.Hom.bishift_quasiIso _ a b
        (Strict.Bimodule.leftUnitHom_quasiIso (Strict.Bimodule.ofFunctor place) X
          (G.vacuum.obj c))) h')

/-- **Test-module-independent Lemma X:11.5 induction**: produces
`Series (ModuleShiftedBase base) 0` for every tube simple `L (simple n)`. -/
theorem GeometricTubeReduction.series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop} (S : A.SimpleLabels L)
    (D : GeometricTubeReduction G place L base) (n : ℕ) :
    Series (ModuleShiftedBase base) 0 (vacuumHom G.vacuum (place.obj (L (D.simple n)))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact D.start_zero
    | 1, _ => exact D.start_one
    | n + 2, ih =>
      have hm : ∀ m ≤ n, Series (ModuleShiftedBase base) 0
          (vacuumHom G.vacuum (place.obj (L (D.simple m)))) := fun m hm => ih m (by omega)
      have hPF : PlacedFiltration G place L (ModuleShiftedBase base)
          (D.proj n) (D.proj_closed n) (D.proj_deg n) := by
        obtain ⟨e, F⟩ := D.power_filtration n
        refine PlacedFiltration.of_stackFiltration S F
          (fun x hx => ⟨(D.factor_small n x hx).1, ?_⟩)
          (S.cone_to_simple_cohGE (D.power_bound n) (D.proj n) (D.proj_closed n) (D.proj_deg n)
            (D.proj_ne n))
        obtain ⟨-, m, hmn, hxm⟩ := D.factor_small n x hx
        have h := hm m hmn
        rw [← hxm] at h
        exact Series.module_transfer_bishift_yoneda place (L x.1) x.2.1 x.2.2 h
      exact Series.fiber (placedMap G place (D.proj n) (D.proj_closed n) (D.proj_deg n))
        (Series.mono (show (0 : ℤ) ≤ 1 by omega) (D.power_series n hm))
        (Series.mono (show (0 : ℤ) - 1 ≤ 0 by omega) (hPF.series S
          (S.cone_to_simple_cohGE (D.power_bound n) (D.proj n) (D.proj_closed n) (D.proj_deg n)
            (D.proj_ne n))))

/-- Convert `GeometricTubeClosure` to a `Series (ModuleShiftedBase base) n c.term` directly. -/
theorem GeometricTubeClosure.series {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : GeometricTubeClosure G base s cored) {n : ℤ} (hn : cored = true ∨ n ≤ s) :
    Series (ModuleShiftedBase base) n c.term := by
  have h := c.reduction.series c.simples c.width
  have hcored : cored = true → Series (ModuleShiftedBase base) n c.term := fun hc => by
    have h' := h.translate (b' := ModuleShiftedBase base) n fun j M hM => by
      obtain ⟨M₀, m, a, b, hm, hj, hsh⟩ := hM
      exact Series.base ⟨M₀, j + n - a - b, a, b, hm.1 hc _, by omega, hsh⟩
    rwa [zero_add] at h'
  rcases hn with hc | hn
  · exact hcored hc
  · by_cases hc : cored = true
    · exact hcored hc
    · have h' := h.translate (b' := ModuleShiftedBase base) s fun j M hM => by
        obtain ⟨M₀, m, a, b, hm, hj, hsh⟩ := hM
        exact Series.base ⟨M₀, m + s, a, b, hm.2 (by simpa using hc), by omega, hsh⟩
      rw [zero_add] at h'
      exact h'.mono hn

variable (G)

/-- Test-module-independent version of `tableBase` (Section X:11.5, X 7279–7455). -/
def geometricTableBase (base : ℤ → R.LeftModule → Prop) (s n : ℤ) (M : R.LeftModule) : Prop :=
  base n M ∨ ∃ (r : Closures) (c : GeometricTubeClosure G base (s + r.outside) r.cored),
    c.term = M ∧ (r.cored = true ∨ n ≤ s + r.outside)

/-- Test-module-independent version of `PassTable` (X 7448–7455). -/
def GeometricPassTable (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M M' : R.LeftModule) : Prop :=
  ∃ f : (M.bishift 2 (-2)).Hom M',
    Series (geometricTableBase G base s) (s - 1) (LeftModule.cone f)

/-- Test-module-independent version of `PassFamily` (X 7456–7468), replacing the `T`-dependent
upper bound by `UniformSweepBound G test`. -/
def GeometricPassFamily (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (X : Type) (test : X → R.LeftModule) (x₀ : X), test x₀ = M ∧
    UniformSweepBound G test ∧ ∀ x, ∃ x', GeometricPassTable G base s (test x) (test x')

/-- Test-module-independent `twoPassBase` (X 7456–7468). -/
def geometricTwoPassBase (elementary : ℤ → R.LeftModule → Prop) (n : ℤ) (M : R.LeftModule) :
    Prop :=
  elementary n M ∨ GeometricPassFamily G elementary n M

variable {G}

/-- Every `GeometricPassTable` produces a `PassStep (ShiftedBase T base)` for any right test
module `T`. -/
theorem GeometricPassTable.passStep {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (P : GeometricPassTable G base s M M') (T : R.RightModule) :
    PassStep (ShiftedBase T base) s M M' := by
  obtain ⟨f, hser⟩ := P
  refine ⟨f, hser.bind fun n M hM => ?_⟩
  rcases hM with hM | ⟨r, c, rfl, hn⟩
  · exact .base (.of_base hM)
  · exact (c.series hn).bind fun _ _ h => .base (h.toShiftedBase T)

/-- Every `GeometricPassFamily` gives `CohGE s` for any bounded-above right test module `T`. -/
theorem GeometricPassFamily.cohGE (I : GeometricUpperInputs G) {T : R.RightModule} {n₀ : ℤ}
    (hT : (T.obj pt).CohHLE n₀) {base : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) {s : ℤ} {M : R.LeftModule}
    (F : GeometricPassFamily G base s M) : (barTensor T M).CohGE s := by
  obtain ⟨X, test, x₀, rfl, hbound, hstep⟩ := F
  obtain ⟨upper, hup⟩ := hbound.exists_upper I hT
  have key : ∀ N : ℕ, ∀ (x : X) (h q : ℤ), h + q < s → upper - h < 2 * N →
      (barTensor T (test x)).Hdeg h q = ⊥ := by
    intro N
    induction N with
    | zero => intro x h q _ hN; exact hup x h q (by omega)
    | succ N ih =>
      intro x h q hn hN
      by_contra hne
      obtain ⟨x', hx'⟩ := hstep x
      exact (hx'.passStep T).raise (ShiftedBase.cohGE hb) hne hn
        (ih x' (h + 2) (q - 2) (by omega) (by omega))
  exact fun m hm => iSup_eq_bot.mpr fun h =>
    key ((upper - h).toNat + 1) x₀ h (m - h) (by omega) (by omega)

/-- Every `GeometricPassTable` over `geometricTwoPassBase G (FreeRetract pt)` raises nonzero
negative-`δ` cohomology by `(2, -2)` for any connective bounded-above right test module `T`. -/
theorem GeometricPassTable.raise_twoPass (I : GeometricUpperInputs G) {T : R.RightModule}
    (hT0 : T.CohGE 0) {n₀ : ℤ} (hTup : (T.obj pt).CohHLE n₀) {M M' : R.LeftModule}
    (P : GeometricPassTable G (geometricTwoPassBase G (FreeRetract pt)) 0 M M')
    {h q : ℤ} (hne : (barTensor T M).Hdeg h q ≠ ⊥) (hn : h + q < 0) :
    (barTensor T M').Hdeg (h + 2) (q - 2) ≠ ⊥ := by
  refine (P.passStep T).raise (ShiftedBase.cohGE fun n N hN => ?_) hne hn
  rcases hN with hfree | hfam
  · exact FreeRetract.cohGE hT0 n N hfree
  · exact hfam.cohGE I hTup (fun m K => FreeRetract.cohGE hT0 m K)

/-- Restrict `GeometricPassTable` to `R.nonpositiveModel` under cohomological nonpositivity. -/
theorem GeometricPassTable.toNonpositive
    {base : ℤ → R.LeftModule → Prop} {base₀ : ℤ → R.nonpositiveModel.LeftModule → Prop}
    (hb : ∀ n M, base n M → base₀ n (R.nonpositiveModelIncl.restrictLeft M))
    {s : ℤ} {M M' : R.LeftModule} (P : GeometricPassTable G base s M M') :
    GeometricPassTable G.toNonpositive base₀ s
      (R.nonpositiveModelIncl.restrictLeft M) (R.nonpositiveModelIncl.restrictLeft M') := by
  let J := R.nonpositiveModelIncl
  obtain ⟨f, hser⟩ := P
  let f₀ : ((J.restrictLeft M).bishift 2 (-2)).Hom (J.restrictLeft M') :=
    (J.restrictLeftMap f).comp (restrictLeftBishiftHomInv J M 2 (-2))
  let u := restrictLeftBishiftHom J M 2 (-2)
  let v := LeftModule.Hom.id (J.restrictLeft M')
  let coneIso : (J.restrictLeft (LeftModule.cone f)).Hom (LeftModule.cone f₀) :=
    (LeftModule.coneComparison (J.restrictLeftMap f) f₀ u v (fun _ _ => rfl)).comp
      (restrictLeftConeHom J f)
  have hconeIso : ∀ c, (coneIso.app c).QuasiIso := fun c =>
    GComplex.Hom.quasiIso_comp (restrictLeftConeHom_quasiIso J f c)
      (GComplex.coneComparison_quasiIso
        ((J.restrictLeftMap f).app c) (f₀.app c) (u.app c) (v.app c) (fun _ => rfl)
        (restrictLeftBishiftHom_quasiIso J M 2 (-2) c)
        ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id))
  refine ⟨f₀, .quasiIso coneIso hconeIso (hser.restrictLeft J fun n N hN => ?_)⟩
  rcases hN with hM | ⟨r, c, rfl, hn⟩
  · exact .base (Or.inl (hb n N hM))
  · let c₀ : GeometricTubeClosure G.toNonpositive base₀ (s + r.outside) r.cored :=
      { A := c.A
        ι := c.ι
        L := c.L
        simples := c.simples
        place := c.place
        width := c.width
        reduction :=
          { simple := c.reduction.simple
            power := c.reduction.power
            power_bound := c.reduction.power_bound
            proj := c.reduction.proj
            proj_closed := c.reduction.proj_closed
            proj_deg := c.reduction.proj_deg
            proj_ne := c.reduction.proj_ne
            start_zero := .quasiIso'
              (restrictLeftCompHom J G.vacuum (G.C.yoneda _))
              (restrictLeftCompHom_quasiIso J G.vacuum (G.C.yoneda _))
              (c.reduction.start_zero.restrictLeft J fun _ _ h =>
                .base (h.restrictLeft J fun m K hm => ⟨fun hc k => hb k K (hm.1 hc k),
                  fun hc => hb _ K (hm.2 hc)⟩))
            start_one := .quasiIso'
              (restrictLeftCompHom J G.vacuum (G.C.yoneda _))
              (restrictLeftCompHom_quasiIso J G.vacuum (G.C.yoneda _))
              (c.reduction.start_one.restrictLeft J fun _ _ h =>
                .base (h.restrictLeft J fun m K hm => ⟨fun hc k => hb k K (hm.1 hc k),
                  fun hc => hb _ K (hm.2 hc)⟩))
            power_series := fun m _ => .quasiIso'
              (restrictLeftCompHom J G.vacuum (G.C.yoneda _))
              (restrictLeftCompHom_quasiIso J G.vacuum (G.C.yoneda _))
              ((c.reduction.power_series m (fun k _ =>
                c.reduction.series c.simples k)).restrictLeft J fun _ _ h =>
                .base (h.restrictLeft J fun m' K hm => ⟨fun hc k => hb k K (hm.1 hc k),
                  fun hc => hb _ K (hm.2 hc)⟩))
            powerFactors := c.reduction.powerFactors
            power_filtration := c.reduction.power_filtration
            factor_small := c.reduction.factor_small } }
    exact .quasiIso
      (restrictLeftCompHom J G.vacuum (G.C.yoneda (c.place.obj (c.L (c.reduction.simple c.width)))))
      (restrictLeftCompHom_quasiIso J G.vacuum _)
      (.base (Or.inr ⟨r, c₀, rfl, hn⟩))

/-- Restrict `geometricTwoPassBase G (FreeRetract pt)` to `R.nonpositiveModel`. -/
theorem geometricTwoPassBase_toNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    {n : ℤ} {M : R.LeftModule} (h : geometricTwoPassBase G (FreeRetract pt) n M) :
    geometricTwoPassBase G.toNonpositive (FreeRetract (R := R.nonpositiveModel) pt) n
      (R.nonpositiveModelIncl.restrictLeft M) := by
  rcases h with hfree | ⟨X, test, x₀, rfl, hbound, hstep⟩
  · exact Or.inl (hfree.restrictNonpositive hR)
  · refine Or.inr ⟨X, fun x => R.nonpositiveModelIncl.restrictLeft (test x), x₀, rfl,
      hbound.toNonpositive hR, fun x => ?_⟩
    obtain ⟨x', hx'⟩ := hstep x
    exact ⟨x', hx'.toNonpositive fun _ _ hf => hf.restrictNonpositive hR⟩

end GeometricPass

/-! ### 5. Twist-parameterized Section 11.6 (`exists_large_twist`, `GeometricCrossingData`) -/

section GeometricCrossing

variable {pt : R.Obj}

/-- **Twist-coordinate crossing growth** (Section X:11.6, X 7501–7534):
for any split `m = m₁ + m₂` with `m > 0`, twist offset `b`, monodromy shift `c`, slope
separation threshold `B₀`, and target shift `N`, there exists an integer twist parameter `b₁`
with `|b₁| ≥ B₀` such that the positive and negative crossing half-counts
`d = |m b₁ - m₁ b|` and `d' = |m b₁ - m₁ b + m₂ c|` satisfy `N < d + d'`. -/
theorem exists_large_twist (m m₁ m₂ : ℕ) (b c : ℤ) (B₀ : ℕ) (N : ℤ) (hm : 0 < m) :
    ∃ b₁ : ℤ, (B₀ : ℤ) ≤ |b₁| ∧
      N < |((m : ℤ) * b₁ - (m₁ : ℤ) * b)| + |((m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c)| := by
  let K : ℤ := max (B₀ : ℤ) (|N| + |(m₁ : ℤ) * b| + 1)
  refine ⟨K, ?_, ?_⟩
  · have hK0 : 0 ≤ K := le_trans (Nat.cast_nonneg B₀) (le_max_left _ _)
    rw [abs_of_nonneg hK0]
    exact le_max_left _ _
  · have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hK_ge : |N| + |(m₁ : ℤ) * b| + 1 ≤ K := le_max_right _ _
    have hK_nonneg : 0 ≤ K := le_trans (Nat.cast_nonneg B₀) (le_max_left _ _)
    have hmK : K ≤ (m : ℤ) * K := by nlinarith
    have hpos : N < (m : ℤ) * K - (m₁ : ℤ) * b := by
      linarith [le_abs_self N, le_abs_self ((m₁ : ℤ) * b), neg_abs_le ((m₁ : ℤ) * b)]
    have h1 : (m : ℤ) * K - (m₁ : ℤ) * b ≤ |(m : ℤ) * K - (m₁ : ℤ) * b| := le_abs_self _
    have h2 : 0 ≤ |(m : ℤ) * K - (m₁ : ℤ) * b + (m₂ : ℤ) * c| := abs_nonneg _
    linarith

/-- Module-level analogue of `SmallerFactor`: `M` is a retract (up to objectwise
quasi-isomorphism) of a shift `(G.test a'.val)⟨a, b⟩` with `n ≤ a + b` and
`G.totalWidth l' < G.totalWidth l`, independent of any right test module `T` (X 7565–7575). -/
def ModuleSmallerFactor (G : PageTestGeometry R pt) (l : G.Label) (n : ℤ) (M : R.LeftModule) :
    Prop :=
  ∃ l' : G.Label, G.totalWidth l' < G.totalWidth l ∧
    ∃ (a' : l'.Relift) (a b : ℤ), n ≤ a + b ∧ ModuleShiftRetract M (G.test a'.val) (-a) (-b)

theorem ModuleSmallerFactor.toSmallerFactor {G : PageTestGeometry R pt} {l : G.Label} {n : ℤ}
    {M : R.LeftModule} (h : ModuleSmallerFactor G l n M) (T : R.RightModule) :
    SmallerFactor G T l n M := by
  obtain ⟨l', hlt, a', a, b, hn, hsh⟩ := h
  refine ⟨l', hlt, fun h₁ q₁ hne => ?_⟩
  exact ⟨h₁ - a, q₁ - b, by omega, a', by
    simpa only [sub_eq_add_neg] using hsh.testedShift T h₁ q₁ hne⟩

theorem ModuleSmallerFactor.toNonpositive {G : PageTestGeometry R pt} {l : G.Label} {n : ℤ}
    {M : R.LeftModule} (h : ModuleSmallerFactor G l n M) :
    ModuleSmallerFactor G.toNonpositive (G.toNonpositiveLabel l) n
      (R.nonpositiveModelIncl.restrictLeft M) := by
  obtain ⟨l', hlt, a', a, b, hn, hsh⟩ := h
  exact ⟨G.toNonpositiveLabel l', hlt, G.toNonpositiveRelift l' a', a, b, hn,
    (hsh.restrictLeft R.nonpositiveModelIncl).map_target_iso
      (G.toNonpositiveTestHomInv a'.val) (G.toNonpositiveTestHomInv_quasiIso a'.val)
      (G.toNonpositiveTestHom a'.val) (fun _ _ => rfl)⟩

/-- Test-module-independent version of `StackFactors` (Lemma X:11.4, X 6983–6984, 7061–7063). -/
def GeometricStackFactors (G : PageTestGeometry R pt) {P : DGCat k} (place : P.DGFunctor G.C)
    {ι : Type} (L : ι → P.Obj) (l : G.Label) (t : Multiset (ShiftLabel ι)) (X : P.Obj) : Prop :=
  ∃ (others : Multiset (ShiftLabel ι)) (e : ℤ),
    SimpleFiltration L false (t + others) e (P.yoneda X) ∧
      ∀ x ∈ others, (∀ y ∈ t, x.1 ≠ y.1) ∧
        Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L x.1)))

/-- **Test-module-independent crossing comparison** (Section X:11.6, X 7544–7586), for a single
choice of crossing half-counts `d, d'` (with no dependence on `T` or on any threshold `N`). -/
structure GeometricCrossingData (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (stack : γ → ι → P.Obj) (l target : G.Label) (a : l.Relift)
    (d d' : ℤ) where
  /-- Placement functor from the four-holed page category `P` into `G.C`. -/
  place : P.DGFunctor G.C
  /-- Source tangle object `g` in `P`. -/
  g : P.Obj
  /-- Shifted tangle object representing `g⟨d, -d⟩`. -/
  gShift : P.Obj
  /-- Quasi-isomorphism `P.yoneda g⟨d, -d⟩ → P.yoneda gShift`. -/
  shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift)
  shift_quasiIso : ∀ c, (shift.app c).QuasiIso
  /-- Simple factors of `gShift` before internal shift by `d`. -/
  gFactors : Multiset ι
  g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
    (P.yoneda gShift)
  /-- Planar generator for the positive crossing resolution stack. -/
  gPos : γ
  /-- Bottom simple label of the positive crossing resolution stack. -/
  μPos : ι
  /-- Bottom-layer comparison map from `gShift` to `stack gPos μPos` at shift `-d`. -/
  bottom : BottomLayer L gShift (stack gPos μPos) (-d)
  source : ModuleShiftRetract (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0
  pos : GeometricStackFactors G place L l (gFactors.map (internalShift d)) (stack gPos μPos)
  /-- Planar generator for the negative crossing resolution stack. -/
  gNeg : γ
  /-- Bottom simple label of the negative crossing resolution stack. -/
  μNeg : ι
  isotopy : ModuleShiftRetract (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
    (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0
  /-- Planar generator for the through-resolved target stack. -/
  gThr : γ
  /-- Bottom simple label of the through-resolved target stack. -/
  μThr : ι
  /-- Target tangle object `g'` in `P`. -/
  g' : P.Obj
  /-- Quasi-isomorphism `P.yoneda g'⟨-d', d'⟩ → P.yoneda (stack gThr μThr)`. -/
  shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr))
  shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso
  /-- Closed bidegree-`(0, 0)` inclusion `stack gThr μThr → stack gNeg μNeg`. -/
  incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V
  incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0
  incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0
  /-- Simple factors of the cone of `incl` (all of strictly smaller intersection count). -/
  negFactors : Multiset (ShiftLabel ι)
  neg_filtration : ∃ e, SimpleFiltration L false negFactors e
    (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg) incl incl_closed
      incl_deg))
  neg_small : ∀ x ∈ negFactors,
    Series (ModuleSmallerFactor G l) 0 (vacuumHom G.vacuum (place.obj (L x.1)))
  /-- Target relift of the fixed target label. -/
  tgt : target.Relift
  through : ModuleShiftRetract (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0

/-- Instantiate a `CrossingStep G T` from `GeometricCrossingData` and `N < d + d'`. -/
def GeometricCrossingData.toCrossingStep {G : PageTestGeometry R pt} {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift} {d d' N : ℤ}
    (c : GeometricCrossingData G L stack l target a d d') (hlarge : N < d + d')
    (T : R.RightModule) : CrossingStep G T L stack l target a N where
  place := c.place
  d := d
  d' := d'
  large := hlarge
  g := c.g
  gShift := c.gShift
  shift := c.shift
  shift_quasiIso := c.shift_quasiIso
  gFactors := c.gFactors
  g_filtration := c.g_filtration
  gPos := c.gPos
  μPos := c.μPos
  bottom := c.bottom
  source := c.source.testedShift T
  pos := by
    obtain ⟨others, e, F, hsmall⟩ := c.pos
    exact ⟨others, e, F, fun x hx => ⟨(hsmall x hx).1,
      (hsmall x hx).2.bind fun _ _ hm => .base (hm.toSmallerFactor T)⟩⟩
  gNeg := c.gNeg
  μNeg := c.μNeg
  isotopy := c.isotopy.testedShift T
  gThr := c.gThr
  μThr := c.μThr
  g' := c.g'
  shift' := c.shift'
  shift'_quasiIso := c.shift'_quasiIso
  incl := c.incl
  incl_closed := c.incl_closed
  incl_deg := c.incl_deg
  negFactors := c.negFactors
  neg_filtration := c.neg_filtration
  neg_small := fun x hx => (c.neg_small x hx).bind fun _ _ hm => .base (hm.toSmallerFactor T)
  tgt := c.tgt
  through := c.through.testedShift T

/-- Restrict `GeometricCrossingData` to `R.nonpositiveModel`. -/
def GeometricCrossingData.toNonpositive {G : PageTestGeometry R pt} {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift} {d d' : ℤ}
    (c : GeometricCrossingData G L stack l target a d d') :
    GeometricCrossingData G.toNonpositive L stack (G.toNonpositiveLabel l)
      (G.toNonpositiveLabel target) (G.toNonpositiveRelift l a) d d' where
  place := c.place
  g := c.g
  gShift := c.gShift
  shift := c.shift
  shift_quasiIso := c.shift_quasiIso
  gFactors := c.gFactors
  g_filtration := c.g_filtration
  gPos := c.gPos
  μPos := c.μPos
  bottom := c.bottom
  source := ((c.source.restrictLeft R.nonpositiveModelIncl).map_source
    (G.toNonpositiveTestHomInv a.val) (G.toNonpositiveTestHomInv_quasiIso a.val)).map_target_iso
    (restrictLeftCompHomInv R.nonpositiveModelIncl G.vacuum (G.C.yoneda (c.place.obj c.g)))
    (restrictLeftCompHomInv_quasiIso R.nonpositiveModelIncl G.vacuum _)
    (restrictLeftCompHom R.nonpositiveModelIncl G.vacuum (G.C.yoneda (c.place.obj c.g)))
    (fun _ _ => rfl)
  pos := by
    obtain ⟨others, e, F, hsmall⟩ := c.pos
    exact ⟨others, e, F, fun x hx => ⟨(hsmall x hx).1,
      .quasiIso'
        (restrictLeftCompHom R.nonpositiveModelIncl G.vacuum (G.C.yoneda (c.place.obj (L x.1))))
        (restrictLeftCompHom_quasiIso R.nonpositiveModelIncl G.vacuum _)
        ((hsmall x hx).2.restrictLeft R.nonpositiveModelIncl fun _ _ hm =>
          .base hm.toNonpositive)⟩⟩
  gNeg := c.gNeg
  μNeg := c.μNeg
  isotopy := ((c.isotopy.restrictLeft R.nonpositiveModelIncl).map_source
    (restrictLeftCompHomInv R.nonpositiveModelIncl G.vacuum
      (G.C.yoneda (c.place.obj (stack c.gPos c.μPos))))
    (restrictLeftCompHomInv_quasiIso R.nonpositiveModelIncl G.vacuum _)).map_target_iso
    (restrictLeftCompHomInv R.nonpositiveModelIncl G.vacuum
      (G.C.yoneda (c.place.obj (stack c.gNeg c.μNeg))))
    (restrictLeftCompHomInv_quasiIso R.nonpositiveModelIncl G.vacuum _)
    (restrictLeftCompHom R.nonpositiveModelIncl G.vacuum
      (G.C.yoneda (c.place.obj (stack c.gNeg c.μNeg))))
    (fun _ _ => rfl)
  gThr := c.gThr
  μThr := c.μThr
  g' := c.g'
  shift' := c.shift'
  shift'_quasiIso := c.shift'_quasiIso
  incl := c.incl
  incl_closed := c.incl_closed
  incl_deg := c.incl_deg
  negFactors := c.negFactors
  neg_filtration := c.neg_filtration
  neg_small := fun x hx =>
    .quasiIso'
      (restrictLeftCompHom R.nonpositiveModelIncl G.vacuum (G.C.yoneda (c.place.obj (L x.1))))
      (restrictLeftCompHom_quasiIso R.nonpositiveModelIncl G.vacuum _)
      ((c.neg_small x hx).restrictLeft R.nonpositiveModelIncl fun _ _ hm => .base hm.toNonpositive)
  tgt := G.toNonpositiveRelift target c.tgt
  through := ((c.through.restrictLeft R.nonpositiveModelIncl).map_source
    (restrictLeftCompHomInv R.nonpositiveModelIncl G.vacuum (G.C.yoneda (c.place.obj c.g')))
    (restrictLeftCompHomInv_quasiIso R.nonpositiveModelIncl G.vacuum _)).map_target_iso
    (G.toNonpositiveTestHomInv c.tgt.val) (G.toNonpositiveTestHomInv_quasiIso c.tgt.val)
    (G.toNonpositiveTestHom c.tgt.val) (fun _ _ => rfl)

/-- **Twist-parameterized crossing family of Section X:11.6** (X 7501–7542):
for a label `l` with `2m ≥ 4` intersections split as `m = m₁ + m₂` (`m > 0`), twist offset `b`,
monodromy shift `c`, and slope-separation threshold `B₀`, supplies `GeometricCrossingData` for
every `b₁ : ℤ` with `B₀ ≤ |b₁|` at crossing half-counts `d = |m b₁ - m₁ b|` and
`d' = |m b₁ - m₁ b + m₂ c|`. -/
structure TwistCrossingFamily (G : PageTestGeometry R pt) {P : DGCat k} {ι γ : Type}
    (L : ι → P.Obj) (stack : γ → ι → P.Obj) (l target : G.Label) (a : l.Relift) where
  /-- Total intersection multiplicity `m = m₁ + m₂ > 0`. -/
  m : ℕ
  /-- Multiplicity of the first slope component. -/
  m₁ : ℕ
  /-- Multiplicity of the second slope component. -/
  m₂ : ℕ
  hm : 0 < m
  /-- Twist offset `b` of the source tangle. -/
  b : ℤ
  /-- Monodromy shift `c` between the two crossing resolutions. -/
  c : ℤ
  /-- Slope-separation threshold `B₀` above which the crossing presentation applies. -/
  B₀ : ℕ
  /-- Crossing comparison data for every twist parameter `b₁` with `|b₁| ≥ B₀`. -/
  data : ∀ b₁ : ℤ, (B₀ : ℤ) ≤ |b₁| →
    GeometricCrossingData G L stack l target a
      |((m : ℤ) * b₁ - (m₁ : ℤ) * b)|
      |((m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c)|

/-- A `TwistCrossingFamily` produces a `CrossingStep G T` for every right test module `T` and
every threshold `N : ℤ`, discharging `large : N < d + d'` via `exists_large_twist`. -/
noncomputable def TwistCrossingFamily.toCrossingStep {G : PageTestGeometry R pt} {P : DGCat k}
    {ι γ : Type}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift}
    (F : TwistCrossingFamily G L stack l target a) (T : R.RightModule) (N : ℤ) :
    CrossingStep G T L stack l target a N :=
  let h := exists_large_twist F.m F.m₁ F.m₂ F.b F.c F.B₀ N F.hm
  let b₁ := Classical.choose h
  let hb₁ := Classical.choose_spec h
  (F.data b₁ hb₁.1).toCrossingStep hb₁.2 T

/-- Restrict a `TwistCrossingFamily` to `G.toNonpositive`. -/
def TwistCrossingFamily.toNonpositive {G : PageTestGeometry R pt} {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj} {l target : G.Label} {a : l.Relift}
    (F : TwistCrossingFamily G L stack l target a) :
    TwistCrossingFamily G.toNonpositive L stack (G.toNonpositiveLabel l)
      (G.toNonpositiveLabel target) (G.toNonpositiveRelift l a) where
  m := F.m
  m₁ := F.m₁
  m₂ := F.m₂
  hm := F.hm
  b := F.b
  c := F.c
  B₀ := F.B₀
  data b₁ hb₁ := (F.data b₁ hb₁).toNonpositive

end GeometricCrossing

/-! ### 6. Master test-module-independent Section 11 inputs (X 6877–7586) -/

/-- **Test-module-independent geometric inputs of Sections X:11.2–11.6** (X 6877–7586):
states the page category `page`, its simples `simple`, `ExactStacking`, Lemma 11.3(2) sweep
inputs, Section 11.5 pass tables, and Section 11.6 twist crossing families ONCE, with no
quantification over right test modules `T` or truncation levels `n`, and over any
cohomologically nonpositive source dg category `R`. -/
structure GeometricSupportInputs {pt : R.Obj} (G : PageTestGeometry R pt) where
  /-- Lemma X:11.3(2): width-zero free retracts and positive-width locally nilpotent sweeps. -/
  upper : GeometricUpperInputs G
  /-- Section X:11.5: four-half-twist pass tables over elementary terms and second-pass
  families. -/
  pass : ∀ l : G.Label, (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 → ∀ a : l.Relift,
    ∃ a' : l.Relift,
      GeometricPassTable G (geometricTwoPassBase G (FreeRetract pt)) 0
        (G.test a.val) (G.test a'.val)
  /-- The category of the four-holed page, reflected. -/
  page : DGCat k
  /-- The index of the simples of the page. -/
  ι : Type
  /-- The index of the planar generators. -/
  γ : Type
  /-- The simple objects of the page. -/
  simple : ι → page.Obj
  /-- Stacking a simple by a planar generator. -/
  stack : γ → ι → page.Obj
  /-- Propositions X:7.2(2) and X:7.3 for the page. -/
  heart : page.ExactStacking simple stack
  /-- Fixed target label of Section X:11.6 (X 7581–7582). -/
  target : ∀ l : G.Label, (2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) → G.Label
  /-- Section X:11.6: twist-parameterized crossing families with `d + d'` unbounded. -/
  crossing : ∀ (l : G.Label) (hl : 2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) (a : l.Relift),
    TwistCrossingFamily G simple stack l (target l hl) a

namespace GeometricSupportInputs

variable {pt : R.Obj} {G : PageTestGeometry R pt}

/-- **Intersection induction from test-module-independent geometric inputs**, for any connective
bounded-above right test module `T`. -/
noncomputable def intersectionSupport (I : GeometricSupportInputs G) (T : R.RightModule)
    (hT0 : T.CohGE 0)
    {n₀ : ℤ} (hTup : (T.obj pt).CohHLE n₀) :
    IntersectionSupport G.nodeInt (G.testedSupport T) where
  upper l := Classical.choose ((I.upper.toUpperInputs T).exists_upper hTup l)
  bounded l h q hs := by
    obtain ⟨a, ha⟩ := hs
    by_contra hlt
    exact ha (Classical.choose_spec ((I.upper.toUpperInputs T).exists_upper hTup l) a h q
      (by omega))
  small l h1 h2 _ _ hs hn := by
    obtain ⟨a, ha⟩ := hs
    obtain ⟨a', hP⟩ := I.pass l h1 h2 a
    exact ⟨a', hP.raise_twoPass I.upper hT0 hTup ha hn⟩
  large l hl ih := ⟨I.target l hl, fun h q hs hn n => by
    obtain ⟨a, ha⟩ := hs
    let c := (I.crossing l hl a).toCrossingStep T (n - h)
    exact ⟨h + c.d + c.d', q - c.d - c.d', by have := c.large; omega, c.tgt,
      c.transfer I.heart (SmallerFactor.cohGE ih) hn ha⟩⟩

/-- Restrict `GeometricSupportInputs G` to `R.nonpositiveModel` under cohomological
nonpositivity `∀ a b, (R.Hom a b).CohHLE 0` (X 6877–6885). -/
def toNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0) (I : GeometricSupportInputs G) :
    GeometricSupportInputs G.toNonpositive where
  upper := I.upper.toNonpositive hR
  pass l h1 h2 a := by
    let l₀ := G.toNonpositiveLabel.symm l
    let a₀ := (G.toNonpositiveRelift l₀).symm a
    obtain ⟨a', hP⟩ := I.pass l₀ h1 h2 a₀
    let hP' := hP.toNonpositive fun _ _ h => geometricTwoPassBase_toNonpositive hR h
    obtain ⟨f, hser⟩ := hP'
    let f' : ((G.toNonpositive.test a.val).bishift 2 (-2)).Hom
        (G.toNonpositive.test (G.toNonpositiveRelift l₀ a').val) :=
      (G.toNonpositiveTestHomInv a'.val).comp
        (f.comp ((G.toNonpositiveTestHom a₀.val).bishift 2 (-2)))
    let u := (G.toNonpositiveTestHomInv a₀.val).bishift 2 (-2)
    let v := G.toNonpositiveTestHomInv a'.val
    let coneIso : (LeftModule.cone f).Hom (LeftModule.cone f') :=
      LeftModule.coneComparison f f' u v (fun _ _ => rfl)
    have hconeIso : ∀ c, (coneIso.app c).QuasiIso := fun c =>
      GComplex.coneComparison_quasiIso (f.app c) (f'.app c) (u.app c) (v.app c) (fun _ => rfl)
        (LeftModule.Hom.bishift_quasiIso _ 2 (-2) (G.toNonpositiveTestHomInv_quasiIso a₀.val c))
        (G.toNonpositiveTestHomInv_quasiIso a'.val c)
    exact ⟨G.toNonpositiveRelift l₀ a', f', .quasiIso coneIso hconeIso hser⟩
  page := I.page
  ι := I.ι
  γ := I.γ
  simple := I.simple
  stack := I.stack
  heart := I.heart
  target l hl := G.toNonpositiveLabel (I.target (G.toNonpositiveLabel.symm l) hl)
  crossing l hl a := (I.crossing (G.toNonpositiveLabel.symm l) hl
    ((G.toNonpositiveRelift _).symm a)).toNonpositive

/-- Build `PageTestModel G` directly when `R.NonpositiveHomological` holds. -/
noncomputable def toPageTestModel (hR : R.NonpositiveHomological) (I : GeometricSupportInputs G) :
    PageTestModel G :=
  PageTestModel.ofNonpositive hR fun T hT n =>
    I.intersectionSupport (T.upperTruncation hR n) (T.upperTruncation_cohGE hR n 0 hT)
      ((T.obj pt).upperTruncation_cohHLE n)

/-- **Sections X:11.2–11.6 (`TestBound`) from cohomological nonpositivity alone**
(X 6877–6885, 7469–7586): requires only `∀ a b, (R.Hom a b).CohHLE 0` (no chain-level
`R.NonpositiveHomological`) and the single `T`-independent `GeometricSupportInputs G`. -/
theorem relative_bound (hR : ∀ a b, (R.Hom a b).CohHLE 0) (I : GeometricSupportInputs G) :
    ∀ l, (G.test l).HasRelativeBound 0 := by
  let I₀ := I.toNonpositive hR
  refine PageTestModel.relative_bound_of_hom_upper hR fun T hT n => ?_
  let T₀ := (R.nonpositiveModelIncl.restrictRight T).upperTruncation
    R.nonpositiveModel_nonpositive n
  have hT₀0 : T₀.CohGE 0 :=
    (R.nonpositiveModelIncl.restrictRight T).upperTruncation_cohGE
      R.nonpositiveModel_nonpositive n 0 (fun c => hT c)
  have hT₀up : (T₀.obj pt).CohHLE n :=
    ((R.nonpositiveModelIncl.restrictRight T).obj pt).upperTruncation_cohHLE n
  let S₀ := I₀.intersectionSupport T₀ hT₀0 hT₀up
  have htest_iff : ∀ (l : G.Label) (h q : ℤ),
      (barTensor T₀ (R.nonpositiveModelIncl.restrictLeft (G.test l))).Hdeg h q ≠ ⊥ ↔
      (barTensor T₀ (G.toNonpositive.test (G.toNonpositiveLabel l))).Hdeg h q ≠ ⊥ := by
    intro l h q
    exact not_congr
      ((barMap_quasiIso T₀ (G.toNonpositiveTestHomInv l)
        (G.toNonpositiveTestHomInv_quasiIso l)).Hdeg_eq_bot_iff h q)
  refine
    { upper := fun l => S₀.upper (G.toNonpositiveLabel l)
      bounded := fun l h q ⟨a, ha⟩ =>
        S₀.bounded (G.toNonpositiveLabel l) h q
          ⟨G.toNonpositiveRelift l a, (htest_iff a.val h q).1 ha⟩
      small := fun l h1 h2 h q ⟨a, ha⟩ hn => by
        obtain ⟨a', ha'⟩ := S₀.small (G.toNonpositiveLabel l) h1 h2 h q
          ⟨G.toNonpositiveRelift l a, (htest_iff a.val h q).1 ha⟩ hn
        exact ⟨(G.toNonpositiveRelift l).symm a',
          (htest_iff ((G.toNonpositiveRelift l).symm a').val (h + 2) (q - 2)).2 ha'⟩
      large := fun l hl ih => by
        obtain ⟨tgt₀, hcmp⟩ := S₀.large (G.toNonpositiveLabel l) hl fun l' hlt h q ⟨a', ha'⟩ => by
          let a₁ := (G.toNonpositiveRelift (G.toNonpositiveLabel.symm l')).symm a'
          exact ih (G.toNonpositiveLabel.symm l') hlt h q ⟨a₁, (htest_iff a₁.val h q).2 ha'⟩
        refine ⟨G.toNonpositiveLabel.symm tgt₀, fun h q ⟨a, ha⟩ hn m => ?_⟩
        obtain ⟨h', q', hm, a', ha'⟩ :=
          hcmp h q ⟨G.toNonpositiveRelift l a, (htest_iff a.val h q).1 ha⟩ hn m
        let a₁ := (G.toNonpositiveRelift (G.toNonpositiveLabel.symm tgt₀)).symm a'
        exact ⟨h', q', hm, a₁, (htest_iff a₁.val h' q').2 ha'⟩ }

end GeometricSupportInputs

end PageCalculation

end ExoticS4
