/-
Paper X, Sections 11.2–11.3 (X 6871–6958): module-level series restriction, shift retracts,
nonpositive-model transfer, and test-module-independent upper-bound inputs (`GeometricUpperInputs`).
-/
module

public import ExoticS4.Paper.PageEstimate.SupportDerivation

/-!
# Module-level series, shift retracts, and Section 11.3 upper-bound inputs

In `PageEstimate/SupportDerivation.lean`, `SupportInputs G T` and `PageTestModel.ofSupportInputs`
are parameterized by a fixed right test module `T` (each bounded-above truncation
`T.upperTruncation hR n`) and require chain-level `R.NonpositiveHomological`. In Paper X
(lines 6877–6885, 7469–7586), however:
1. `R'_o` is only cohomologically nonpositive (`∀ a b, (R.Hom a b).CohHLE 0`), and the upper
   truncations are formed over its canonical nonpositive model `R.nonpositiveModel`
   (`PageTestModel.relative_bound_of_hom_upper`).
2. None of the geometric or categorical inputs of Sections 11.2–11.6 depend on the right test
   module `T` or the truncation cutoff `n`: all shifts, retractions, isotopies, sweep cones,
   tube reductions, pass tables, page category `P`, simple objects `L`, `ExactStacking`, and
   crossing stacks live at the level of left `R`-modules and the page category `P`.
3. In Section 11.6 (X 7501–7542), the positive and negative crossing half-counts are given by
   a twist-parameterized family `b₁ : ℤ` with `d(b₁) = |m b₁ - m₁ b|` and
   `d'(b₁) = |m b₁ - m₁ b + m₂ c|`, valid once `|b₁| ≥ B₀` separates the slopes.

This file formalizes these reductions:

1. **Module-level shift retracts and restriction (`ModuleShiftRetract`, `Series.restrictLeft`,
   `UpperSeries.restrictLeft`, `FreeRetract.restrictNonpositive`,
   `UpperFreeRetract.restrictNonpositive`)**:
   * `ModuleShiftRetract M M' a b`: `M` is a left-module retract (up to objectwise
     quasi-isomorphism) of `M'⟨-a, -b⟩`. It implies `TestedShift T M M' a b` for every right
     module `T` and is preserved by restriction along any dg functor `F : R₀ → R`.
   * Under `hR : ∀ a b, (R.Hom a b).CohHLE 0`, `R.nonpositiveModelIncl.restrictLeft` preserves
     `FreeRetract` and `UpperFreeRetract`.
2. **Test-module-independent Lemma 11.3(2) (`GeometricUpperInputs`, `UniformSweepBound`,
   X 6909–6958)**:
   * Produces `UpperInputs G T` for every right module `T` and transfers across
     `R.nonpositiveModelIncl`.
   * `UniformSweepBound` discharges the uniform `h`-upper bound in `PassFamily` (X 7457–7468)
     for any bounded-above right test module `T`.
3. **Test-module-independent Section 11.5 (`GeometricTubeReduction`, `GeometricTubeClosure`,
   `GeometricPassTable`, `GeometricPassFamily`, X 7075–7468)**:
   * Discharges `TubeReduction`, `TubeClosure`, `PassTable`, and `PassFamily` for every
     bounded-above right test module `T`, and transfers to `R.nonpositiveModel`.
4. **Twist-parameterized Section 11.6 (`exists_large_twist`, `GeometricCrossingData`,
   `TwistCrossingFamily`, X 7469–7586)**:
   * Proves `exists_large_twist`: for any `m > 0`, `m₁, m₂, b, c, B₀, N`, there exists `b₁ : ℤ`
     with `B₀ ≤ |b₁|` and `N < |m b₁ - m₁ b| + |m b₁ - m₁ b + m₂ c|`.
   * Produces `CrossingStep G T` for every right module `T` and every threshold `N` from a
     single `T`-independent twist family.
5. **Master assembly (`GeometricSupportInputs`, X 6877–7586)**:
   * `GeometricSupportInputs.intersectionSupport`: runs the intersection induction for any
     connective bounded-above right test module `T`.
   * `GeometricSupportInputs.toPageTestModel`: builds `PageTestModel G` when
     `R.NonpositiveHomological` holds.
   * `GeometricSupportInputs.relative_bound`: proves `∀ l, (G.test l).HasRelativeBound 0`
     using only cohomological nonpositivity `∀ a b, (R.Hom a b).CohHLE 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4

open GComplex DGCat

/-! ### 1. Restriction of cones, suspensions, `Series`, and `UpperSeries` -/

namespace DGCat

variable {k : Type} [Field k] {R₀ R : DGCat k} (F : R₀.DGFunctor R)

/-- Natural isomorphism `F.restrictLeft (LeftModule.cone φ) → LeftModule.cone (F.restrictLeftMap φ)`
given by the identity on underlying graded complexes. -/
def restrictLeftConeHom {L M : R.LeftModule} (φ : L.Hom M) :
    (F.restrictLeft (LeftModule.cone φ)).Hom (LeftModule.cone (F.restrictLeftMap φ)) where
  app _ := GComplex.Hom.id _
  natural a b f z := by
    obtain ⟨x, y⟩ := z
    change (L.actL (F.obj a) (F.obj b) ((R.Hom (F.obj a) (F.obj b)).sgn ((F.map a b).f f)) x,
        M.actL (F.obj a) (F.obj b) ((F.map a b).f f) y) =
      (L.actL (F.obj a) (F.obj b) ((F.map a b).f ((R₀.Hom a b).sgn f)) x,
        M.actL (F.obj a) (F.obj b) ((F.map a b).f f) y)
    rw [(F.map a b).sgn_apply f]

theorem restrictLeftConeHom_quasiIso {L M : R.LeftModule} (φ : L.Hom M) (c : R₀.Obj) :
    ((restrictLeftConeHom F φ).app c).QuasiIso :=
  (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- Natural isomorphism `F.restrictLeft M.suspend → (F.restrictLeft M).suspend` given by the
identity on underlying graded complexes. -/
def restrictLeftSuspendHom (M : R.LeftModule) :
    (F.restrictLeft M.suspend).Hom (F.restrictLeft M).suspend where
  app _ := GComplex.Hom.id _
  natural a b f x := by
    change M.actL (F.obj a) (F.obj b) ((R.Hom (F.obj a) (F.obj b)).sgn ((F.map a b).f f)) x =
      M.actL (F.obj a) (F.obj b) ((F.map a b).f ((R₀.Hom a b).sgn f)) x
    rw [(F.map a b).sgn_apply f]

theorem restrictLeftSuspendHom_quasiIso (M : R.LeftModule) (c : R₀.Obj) :
    ((restrictLeftSuspendHom F M).app c).QuasiIso :=
  (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- Natural isomorphism `F.restrictLeft (M.bishift a b) → (F.restrictLeft M).bishift a b`. -/
def restrictLeftBishiftHom (M : R.LeftModule) (a b : ℤ) :
    (F.restrictLeft (M.bishift a b)).Hom ((F.restrictLeft M).bishift a b) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Natural inverse `((F.restrictLeft M).bishift a b) → F.restrictLeft (M.bishift a b)`. -/
def restrictLeftBishiftHomInv (M : R.LeftModule) (a b : ℤ) :
    ((F.restrictLeft M).bishift a b).Hom (F.restrictLeft (M.bishift a b)) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

theorem restrictLeftBishiftHom_quasiIso (M : R.LeftModule) (a b : ℤ) (c : R₀.Obj) :
    ((restrictLeftBishiftHom F M a b).app c).QuasiIso :=
  (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- Natural isomorphism `((F.comp G).restrictLeft M) → F.restrictLeft (G.restrictLeft M)`. -/
def restrictLeftCompHom {R₂ : DGCat k} (G : R.DGFunctor R₂) (M : R₂.LeftModule) :
    ((F.comp G).restrictLeft M).Hom (F.restrictLeft (G.restrictLeft M)) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

/-- Natural inverse `F.restrictLeft (G.restrictLeft M) → ((F.comp G).restrictLeft M)`. -/
def restrictLeftCompHomInv {R₂ : DGCat k} (G : R.DGFunctor R₂) (M : R₂.LeftModule) :
    (F.restrictLeft (G.restrictLeft M)).Hom ((F.comp G).restrictLeft M) where
  app _ := GComplex.Hom.id _
  natural _ _ _ _ := rfl

theorem restrictLeftCompHom_quasiIso {R₂ : DGCat k} (G : R.DGFunctor R₂) (M : R₂.LeftModule)
    (c : R₀.Obj) : ((restrictLeftCompHom F G M).app c).QuasiIso :=
  (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

theorem restrictLeftCompHomInv_quasiIso {R₂ : DGCat k} (G : R.DGFunctor R₂) (M : R₂.LeftModule)
    (c : R₀.Obj) : ((restrictLeftCompHomInv F G M).app c).QuasiIso :=
  (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id

/-- Restricting a `Series` along a dg functor `F : R₀ → R`. -/
theorem Series.restrictLeft {base : ℤ → R.LeftModule → Prop} {base₀ : ℤ → R₀.LeftModule → Prop}
    (hb : ∀ n M, base n M → Series base₀ n (F.restrictLeft M)) {n : ℤ} {M : R.LeftModule}
    (h : Series base n M) : Series base₀ n (F.restrictLeft M) := by
  induction h with
  | base h => exact hb _ _ h
  | zero h => exact .zero fun c => h (F.obj c)
  | mono hm _ ih => exact .mono hm ih
  | cone φ _ _ ihL ihL' =>
    exact .quasiIso' (restrictLeftConeHom F φ) (restrictLeftConeHom_quasiIso F φ)
      (.cone (F.restrictLeftMap φ) ihL ihL')
  | ext φ _ _ ihL ihc =>
    exact .ext (F.restrictLeftMap φ) ihL
      (.quasiIso (restrictLeftConeHom F φ) (restrictLeftConeHom_quasiIso F φ) ihc)
  | suspend _ ih =>
    exact .quasiIso' (restrictLeftSuspendHom F _) (restrictLeftSuspendHom_quasiIso F _)
      (.suspend ih)
  | fiber φ _ _ ihL' ihc =>
    exact .fiber (F.restrictLeftMap φ) ihL'
      (.quasiIso (restrictLeftConeHom F φ) (restrictLeftConeHom_quasiIso F φ) ihc)
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (F.restrictLeftMap φ) (fun c => hφ (F.obj c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (F.restrictLeftMap φ) (fun c => hφ (F.obj c)) ih

/-- Restricting an `UpperSeries` along a dg functor `F : R₀ → R`. -/
theorem UpperSeries.restrictLeft {base : ℤ → R.LeftModule → Prop}
    {base₀ : ℤ → R₀.LeftModule → Prop}
    (hb : ∀ i M, base i M → UpperSeries base₀ i (F.restrictLeft M)) {i : ℤ} {M : R.LeftModule}
    (h : UpperSeries base i M) : UpperSeries base₀ i (F.restrictLeft M) := by
  induction h with
  | base h => exact hb _ _ h
  | zero h => exact .zero fun c => h (F.obj c)
  | mono hij _ ih => exact .mono hij ih
  | cone φ _ _ ihL ihL' =>
    exact .quasiIso' (restrictLeftConeHom F φ) (restrictLeftConeHom_quasiIso F φ)
      (.cone (F.restrictLeftMap φ) ihL ihL')
  | ext φ _ _ ihL ihc =>
    exact .ext (F.restrictLeftMap φ) ihL
      (.quasiIso (restrictLeftConeHom F φ) (restrictLeftConeHom_quasiIso F φ) ihc)
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (F.restrictLeftMap φ) (fun c => hφ (F.obj c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (F.restrictLeftMap φ) (fun c => hφ (F.obj c)) ih

/-- Monotonicity of `UpperSeries` in its base predicate. -/
theorem UpperSeries.mono_base {C : DGCat k} {b₁ b₂ : ℤ → C.LeftModule → Prop}
    (hb : ∀ i M, b₁ i M → b₂ i M) {i : ℤ} {M : C.LeftModule} (h : UpperSeries b₁ i M) :
    UpperSeries b₂ i M := by
  induction h with
  | base h => exact .base (hb _ _ h)
  | zero h => exact .zero h
  | mono hij _ ih => exact .mono hij ih
  | cone φ _ _ ihL ihL' => exact .cone φ ihL ihL'
  | ext φ _ _ ihL ihc => exact .ext φ ihL ihc
  | quasiIso φ hφ _ ih => exact .quasiIso φ hφ ih
  | quasiIso' φ hφ _ ih => exact .quasiIso' φ hφ ih

theorem DGFunctor.yonedaMap_quasiIso (hF : F.IsQuasiFullyFaithful) (pt c : R₀.Obj) :
    ((F.yonedaMap pt).app c).QuasiIso :=
  hF pt c

end DGCat

/-! ### 2. Module-level shift retracts and nonpositive-model restriction -/

namespace PageCalculation

variable {k : Type} [Field k] {R : DGCat k}

/-- A test-module-independent witness that `M` is a retract (up to objectwise
quasi-isomorphism) of `M'⟨-a, -b⟩`. This covers objectwise quasi-isomorphisms in either
direction, roofs `M ← Z → M'⟨-a, -b⟩`, and direct module retracts, implies
`TestedShift T M M' a b` for every right module `T`, and is preserved by restriction along any
dg functor. -/
def ModuleShiftRetract (M M' : R.LeftModule) (a b : ℤ) : Prop :=
  ∃ (Z : R.LeftModule) (q : Z.Hom M) (i : Z.Hom (M'.bishift (-a) (-b))),
    (∀ c, (q.app c).QuasiIso) ∧
    ((∀ c, (i.app c).QuasiIso) ∨
      ∃ r : (M'.bishift (-a) (-b)).Hom Z, ∀ c, ((r.comp i).app c).QuasiIso)

namespace ModuleShiftRetract

/-- Reflexivity at shift `(0, 0)`. -/
theorem refl (M : R.LeftModule) : ModuleShiftRetract M M 0 0 :=
  ⟨M, LeftModule.Hom.id M,
    { app := fun c =>
        { f := LinearMap.id
          comm := rfl
          deg_le := fun h q x hx => by
            change x ∈ (M.obj c).deg (h - -0) (q - -0)
            simpa only [neg_zero, sub_zero] using hx }
      natural := fun _ _ _ _ => rfl },
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id,
    Or.inl fun _ => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id⟩

/-- From an objectwise quasi-isomorphism `φ : M → M'` at shift `(0, 0)`. -/
theorem of_quasiIso {M M' : R.LeftModule} (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso) :
    ModuleShiftRetract M M' 0 0 :=
  ⟨M, LeftModule.Hom.id M,
    { app := fun c =>
        { f := (φ.app c).f
          comm := (φ.app c).comm
          deg_le := fun h q x hx => by
            change (φ.app c).f x ∈ (M'.obj c).deg (h - -0) (q - -0)
            simpa only [neg_zero, sub_zero] using (φ.app c).map_mem_deg hx }
      natural := fun a b f x => φ.natural a b f x },
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id,
    Or.inl fun c => hφ c⟩

/-- From a module-level retract `i : M → M'`, `r : M' → M` at shift `(0, 0)`. -/
theorem of_retract {M M' : R.LeftModule} (i : M.Hom M') (r : M'.Hom M)
    (hri : ∀ c, ((r.comp i).app c).QuasiIso) : ModuleShiftRetract M M' 0 0 := by
  let i' : M.Hom (M'.bishift (-0) (-0)) :=
    { app := fun c =>
        { f := (i.app c).f
          comm := (i.app c).comm
          deg_le := fun h q x hx => by
            change (i.app c).f x ∈ (M'.obj c).deg (h - -0) (q - -0)
            simpa only [neg_zero, sub_zero] using (i.app c).map_mem_deg hx }
      natural := fun a b f x => i.natural a b f x }
  let r' : (M'.bishift (-0) (-0)).Hom M :=
    { app := fun c =>
        { f := (r.app c).f
          comm := (r.app c).comm
          deg_le := fun h q x hx => by
            change x ∈ (M'.obj c).deg (h - -0) (q - -0) at hx
            rw [neg_zero, sub_zero, sub_zero] at hx
            exact (r.app c).map_mem_deg hx }
      natural := fun a b f x => r.natural a b f x }
  exact ⟨M, LeftModule.Hom.id M, i',
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id,
    Or.inr ⟨r', hri⟩⟩

/-- Transport the source along an objectwise quasi-isomorphism `φ : M → M₁`. -/
theorem map_source {M M₁ M' : R.LeftModule} {a b : ℤ} (h : ModuleShiftRetract M M' a b)
    (φ : M.Hom M₁) (hφ : ∀ c, (φ.app c).QuasiIso) : ModuleShiftRetract M₁ M' a b := by
  obtain ⟨Z, q, i, hq, hi⟩ := h
  exact ⟨Z, φ.comp q, i, fun c => GComplex.Hom.quasiIso_comp (hq c) (hφ c), hi⟩

/-- Transport the target along a chain-level isomorphism `ψ : M' → M'₁` with left inverse `ψinv`. -/
theorem map_target_iso {M M' M'₁ : R.LeftModule} {a b : ℤ} (h : ModuleShiftRetract M M' a b)
    (ψ : M'.Hom M'₁) (hψ : ∀ c, (ψ.app c).QuasiIso) (ψinv : M'₁.Hom M')
    (hinv : ∀ c x, (ψinv.app c).f ((ψ.app c).f x) = x) :
    ModuleShiftRetract M M'₁ a b := by
  obtain ⟨Z, q, i, hq, hi⟩ := h
  refine ⟨Z, q, (ψ.bishift (-a) (-b)).comp i, hq, ?_⟩
  rcases hi with hqi | ⟨r, hri⟩
  · exact Or.inl fun c =>
      GComplex.Hom.quasiIso_comp (hqi c) (LeftModule.Hom.bishift_quasiIso ψ (-a) (-b) (hψ c))
  · refine Or.inr ⟨r.comp (ψinv.bishift (-a) (-b)), fun c => ?_⟩
    have heq : (((r.comp (ψinv.bishift (-a) (-b))).comp
          ((ψ.bishift (-a) (-b)).comp i)).app c).mapH = ((r.comp i).app c).mapH :=
      LinearMap.ext fun ξ => GComplex.Hom.mapH_congr
        (fun (x : (Z.obj c).V) => congrArg (r.app c).f (hinv c ((i.app c).f x))) ξ
    change Function.Bijective
      (((r.comp (ψinv.bishift (-a) (-b))).comp ((ψ.bishift (-a) (-b)).comp i)).app c).mapH
    rw [heq]
    exact hri c

/-- Every `ModuleShiftRetract M M' a b` induces `TestedShift T M M' a b` for every right test
module `T`. -/
theorem testedShift {M M' : R.LeftModule} {a b : ℤ} (h : ModuleShiftRetract M M' a b)
    (T : R.RightModule) : TestedShift T M M' a b := by
  obtain ⟨Z, q, i, hq, hi⟩ := h
  intro h₁ q₁ hne
  have hZ : (barTensor T Z).Hdeg h₁ q₁ ≠ ⊥ :=
    mt ((barMap_quasiIso T q hq).Hdeg_eq_bot_iff h₁ q₁).1 hne
  have hi_inj : Function.Injective (barMap T i).mapH := by
    rcases hi with hqi | ⟨r, hri⟩
    · exact (barMap_quasiIso T i hqi).1
    · exact barMap_mapH_injective_of_retract T i r hri
  have hsh : (barTensor T (M'.bishift (-a) (-b))).Hdeg h₁ q₁ ≠ ⊥ := by
    intro hbot
    apply hZ
    rw [eq_bot_iff]
    intro ξ hξ
    have hm := (barMap T i).mapH_mem_Hdeg hξ
    rw [hbot, Submodule.mem_bot] at hm
    exact (Submodule.mem_bot k).2 (hi_inj (hm.trans (map_zero _).symm))
  have hres := TestedShift.unbishift T M' (-a) (-b) h₁ q₁ hsh
  rwa [neg_neg, neg_neg] at hres

/-- `ModuleShiftRetract` is preserved by restriction along any dg functor `F : R₀ → R`. -/
theorem restrictLeft {R₀ : DGCat k} (F : R₀.DGFunctor R) {M M' : R.LeftModule} {a b : ℤ}
    (h : ModuleShiftRetract M M' a b) :
    ModuleShiftRetract (F.restrictLeft M) (F.restrictLeft M') a b := by
  obtain ⟨Z, q, i, hq, hi⟩ := h
  let i' : (F.restrictLeft Z).Hom ((F.restrictLeft M').bishift (-a) (-b)) :=
    (restrictLeftBishiftHom F M' (-a) (-b)).comp (F.restrictLeftMap i)
  refine ⟨F.restrictLeft Z, F.restrictLeftMap q, i', fun c => hq (F.obj c), ?_⟩
  rcases hi with hqi | ⟨r, hri⟩
  · exact Or.inl fun c =>
      GComplex.Hom.quasiIso_comp (hqi (F.obj c))
        (restrictLeftBishiftHom_quasiIso F M' (-a) (-b) c)
  · let r' : ((F.restrictLeft M').bishift (-a) (-b)).Hom (F.restrictLeft Z) :=
      (F.restrictLeftMap r).comp (restrictLeftBishiftHomInv F M' (-a) (-b))
    refine Or.inr ⟨r', fun c => ?_⟩
    have heq : ((r'.comp i').app c).mapH = ((r.comp i).app (F.obj c)).mapH :=
      LinearMap.ext fun ξ => GComplex.Hom.mapH_congr (fun _ => rfl) ξ
    change Function.Bijective ((r'.comp i').app c).mapH
    rw [heq]
    exact hri (F.obj c)

end ModuleShiftRetract

/-- Transport `UpperFreeRetract` along an objectwise quasi-isomorphism `φ : M → M'` with
inverse `ψ : M' → M`. -/
theorem UpperFreeRetract.of_iso {pt : R.Obj} {i₀ : ℤ} {M M' : R.LeftModule}
    (h : UpperFreeRetract pt i₀ M) (φ : M.Hom M') (ψ : M'.Hom M)
    (hinv : ∀ c x, (ψ.app c).f ((φ.app c).f x) = x)
    (hinv' : ∀ c x, (φ.app c).f ((ψ.app c).f x) = x) :
    UpperFreeRetract pt i₀ M' := by
  obtain ⟨F, ι, r, hri, hF⟩ := h
  refine ⟨F, ι.comp ψ, φ.comp r, fun c => ?_, hF⟩
  have h1 : ((r.comp ι).app c).QuasiIso := hri c
  have hφ : (φ.app c).QuasiIso :=
    (φ.app c).quasiIso_of_bijective
      ⟨(Function.LeftInverse.injective (hinv c)), (Function.RightInverse.surjective (hinv' c))⟩
  have hψ : (ψ.app c).QuasiIso :=
    (ψ.app c).quasiIso_of_bijective
      ⟨(Function.LeftInverse.injective (hinv' c)), (Function.RightInverse.surjective (hinv c))⟩
  have heq : (((φ.comp r).comp (ι.comp ψ)).app c).mapH =
      ((φ.app c).comp (((r.comp ι).app c).comp (ψ.app c))).mapH :=
    LinearMap.ext fun ξ => GComplex.Hom.mapH_congr (fun _ => rfl) ξ
  change Function.Bijective (((φ.comp r).comp (ι.comp ψ)).app c).mapH
  rw [heq]
  exact GComplex.Hom.quasiIso_comp (GComplex.Hom.quasiIso_comp hψ h1) hφ

/-- Restricting a `FreeRetract` along `R.nonpositiveModelIncl` when `R` is cohomologically
nonpositive (`∀ a b, (R.Hom a b).CohHLE 0`, X 6877–6885). -/
theorem FreeRetract.restrictNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0) {pt : R.Obj}
    {n : ℤ} {M : R.LeftModule} (h : FreeRetract pt n M) :
    FreeRetract (R := R.nonpositiveModel) pt n (R.nonpositiveModelIncl.restrictLeft M) := by
  let J := R.nonpositiveModelIncl
  have hJ : J.IsQuasiFullyFaithful := R.nonpositiveModelIncl_quasiFullyFaithful hR
  obtain ⟨F, i, r, hri, hF⟩ := h
  refine ⟨J.restrictLeft F, J.restrictLeftMap i, J.restrictLeftMap r,
    fun c => hri c, hF.restrictLeft J fun m N hN => ?_⟩
  obtain ⟨a, b, hm, rfl⟩ := hN
  exact .quasiIso' (restrictLeftBishiftHom J (R.yoneda pt) a b)
    (restrictLeftBishiftHom_quasiIso J (R.yoneda pt) a b)
    (.quasiIso ((J.yonedaMap pt).bishift a b)
      (fun c => LeftModule.Hom.bishift_quasiIso _ a b (hJ pt c))
      (.base ⟨a, b, hm, rfl⟩))

/-- Restricting an `UpperFreeRetract` along `R.nonpositiveModelIncl` when `R` is cohomologically
nonpositive (`∀ a b, (R.Hom a b).CohHLE 0`, X 6877–6885). -/
theorem UpperFreeRetract.restrictNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0) {pt : R.Obj}
    {i₀ : ℤ} {M : R.LeftModule} (h : UpperFreeRetract pt i₀ M) :
    UpperFreeRetract (R := R.nonpositiveModel) pt i₀ (R.nonpositiveModelIncl.restrictLeft M) := by
  let J := R.nonpositiveModelIncl
  have hJ : J.IsQuasiFullyFaithful := R.nonpositiveModelIncl_quasiFullyFaithful hR
  obtain ⟨F, ι, r, hri, hF⟩ := h
  refine ⟨J.restrictLeft F, J.restrictLeftMap ι, J.restrictLeftMap r,
    fun c => hri c, hF.restrictLeft J fun j N hN => ?_⟩
  obtain ⟨a, b, hj, rfl⟩ := hN
  exact .quasiIso' (restrictLeftBishiftHom J (R.yoneda pt) a b)
    (restrictLeftBishiftHom_quasiIso J (R.yoneda pt) a b)
    (.quasiIso ((J.yonedaMap pt).bishift a b)
      (fun c => LeftModule.Hom.bishift_quasiIso _ a b (hJ pt c))
      (.base ⟨a, b, hj, rfl⟩))

/-- Restrict `PageTestGeometry R pt` to the canonical nonpositive model `R.nonpositiveModel`
without altering the exterior, pages, node cuts, or link readings (X 6877–6885). -/
def PageTestGeometry.toNonpositive {pt : R.Obj} (G : PageTestGeometry R pt) :
    PageTestGeometry R.nonpositiveModel pt where
  Exterior := G.Exterior
  inside := G.inside
  inside_open := G.inside_open
  thom := G.thom
  pages := G.pages
  C := G.C
  read := G.read
  vacuum := R.nonpositiveModelIncl.comp G.vacuum
  vacuum_mark := G.vacuum_mark

/-- Equivalence between labels of `G` and `G.toNonpositive`. -/
def PageTestGeometry.toNonpositiveLabel {pt : R.Obj} (G : PageTestGeometry R pt) :
    G.Label ≃ G.toNonpositive.Label where
  toFun l :=
    { presentation := l.presentation
      minimal := l.minimal
      link := l.link
      link_inside := l.link_inside
      link_surface := l.link_surface
      lift := l.lift
      lift_inside := l.lift_inside
      simple := l.simple
      incl := l.incl
      proj := l.proj
      incl_closed := l.incl_closed
      proj_closed := l.proj_closed
      incl_deg := l.incl_deg
      proj_deg := l.proj_deg
      split := l.split }
  invFun l :=
    { presentation := l.presentation
      minimal := l.minimal
      link := l.link
      link_inside := l.link_inside
      link_surface := l.link_surface
      lift := l.lift
      lift_inside := l.lift_inside
      simple := l.simple
      incl := l.incl
      proj := l.proj
      incl_closed := l.incl_closed
      proj_closed := l.proj_closed
      incl_deg := l.incl_deg
      proj_deg := l.proj_deg
      split := l.split }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence of relifts under `toNonpositiveLabel`. -/
def PageTestGeometry.toNonpositiveRelift {pt : R.Obj} (G : PageTestGeometry R pt) (l : G.Label) :
    l.Relift ≃ (G.toNonpositiveLabel l).Relift where
  toFun a := ⟨G.toNonpositiveLabel a.val, a.property.1, a.property.2⟩
  invFun a := ⟨G.toNonpositiveLabel.symm a.val, a.property.1, a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical isomorphism `G.toNonpositive.test (G.toNonpositiveLabel l) →
R.nonpositiveModelIncl.restrictLeft (G.test l)`. -/
def PageTestGeometry.toNonpositiveTestHom {pt : R.Obj} (G : PageTestGeometry R pt) (l : G.Label) :
    (G.toNonpositive.test (G.toNonpositiveLabel l)).Hom
      (R.nonpositiveModelIncl.restrictLeft (G.test l)) :=
  restrictLeftCompHom R.nonpositiveModelIncl G.vacuum (G.C.yoneda l.simple)

/-- Canonical inverse `R.nonpositiveModelIncl.restrictLeft (G.test l) →
G.toNonpositive.test (G.toNonpositiveLabel l)`. -/
def PageTestGeometry.toNonpositiveTestHomInv {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) :
    (R.nonpositiveModelIncl.restrictLeft (G.test l)).Hom
      (G.toNonpositive.test (G.toNonpositiveLabel l)) :=
  restrictLeftCompHomInv R.nonpositiveModelIncl G.vacuum (G.C.yoneda l.simple)

theorem PageTestGeometry.toNonpositiveTestHom_quasiIso {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) (c : R.nonpositiveModel.Obj) :
    ((G.toNonpositiveTestHom l).app c).QuasiIso :=
  restrictLeftCompHom_quasiIso R.nonpositiveModelIncl G.vacuum (G.C.yoneda l.simple) c

theorem PageTestGeometry.toNonpositiveTestHomInv_quasiIso {pt : R.Obj} (G : PageTestGeometry R pt)
    (l : G.Label) (c : R.nonpositiveModel.Obj) :
    ((G.toNonpositiveTestHomInv l).app c).QuasiIso :=
  restrictLeftCompHomInv_quasiIso R.nonpositiveModelIncl G.vacuum (G.C.yoneda l.simple) c

/-! ### 3. Test-module-independent Lemma 11.3(2) (`GeometricUpperInputs`, X 6909–6958) -/

section GeometricUpper

variable {pt : R.Obj} (G : PageTestGeometry R pt)

/-- Module-level analogue of `WidthTerm`: `M` is a retract (up to objectwise quasi-isomorphism)
of a shift `(G.test a'.val)⟨i', j⟩` with `i' ≤ i`, independent of any right test module `T`
(X 6950–6954). -/
def ModuleWidthTerm (terms : List G.Label) (i : ℤ) (M : R.LeftModule) : Prop :=
  ∃ l' ∈ terms, ∃ (a' : l'.Relift) (i' j : ℤ), i' ≤ i ∧
    ModuleShiftRetract M (G.test a'.val) (-i') (-j)

/-- **Test-module-independent inputs of Lemma X:11.3(2)** (X 6909–6958): width-zero
`UpperFreeRetract`s and positive-width locally nilpotent sweep products with smaller-width
module-level cones. Produces `UpperInputs G T` for every right test module `T`. -/
structure GeometricUpperInputs : Prop where
  /-- Width zero (X 6923–6930). -/
  zero : ∀ l : G.Label, G.totalWidth l = 0 →
    ∃ i₀ : ℤ, ∀ a : l.Relift, UpperFreeRetract pt i₀ (G.test a.val)
  /-- Positive width (X 6931–6954). -/
  sweep : ∀ l : G.Label, 0 < G.totalWidth l →
    ∃ (m i₀ : ℤ) (terms : List G.Label), 0 < m ∧
      (∀ l' ∈ terms, G.totalWidth l' < G.totalWidth l) ∧
      ∀ a : l.Relift, ∃ s : Sweep (G.test a.val) (2 * m) (-(2 * m)),
        (∀ (c : R.Obj) (ξ : ((G.test a.val).obj c).H), ∃ N : ℕ,
            (GComplex.Hom.bishiftMapH (A := (G.test a.val).obj c) (s.app c))^[N] ξ = 0) ∧
          UpperSeries (ModuleWidthTerm G terms) i₀ (LeftModule.cone s)

variable {G}

theorem ModuleWidthTerm.toWidthTerm {terms : List G.Label} {i : ℤ} {M : R.LeftModule}
    (h : ModuleWidthTerm G terms i M) (T : R.RightModule) : WidthTerm G T terms i M := by
  obtain ⟨l', hl', a', i', j, hle, hsh⟩ := h
  exact ⟨l', hl', a', i', j, hle, hsh.testedShift T⟩

/-- Instantiate `UpperInputs G T` for any right test module `T`. -/
theorem GeometricUpperInputs.toUpperInputs (I : GeometricUpperInputs G) (T : R.RightModule) :
    UpperInputs G T where
  zero := I.zero
  sweep l hpos := by
    obtain ⟨m, i₀, terms, hm, hterms, hs⟩ := I.sweep l hpos
    refine ⟨m, i₀, terms, hm, hterms, fun a => ?_⟩
    obtain ⟨s, nil, hser⟩ := hs a
    exact ⟨s, nil, hser.mono_base fun _ _ h => h.toWidthTerm T⟩

/-- Restrict a sweep map `s` along `toNonpositiveTestHom`. -/
private def sweepToNonpositive {a b : ℤ} {l : G.Label} (s : Sweep (G.test l) a b) :
    Sweep (G.toNonpositive.test (G.toNonpositiveLabel l)) a b :=
  (G.toNonpositiveTestHomInv l).comp
    ((R.nonpositiveModelIncl.restrictLeftMap s).comp
      ((restrictLeftBishiftHomInv R.nonpositiveModelIncl (G.test l) a b).comp
        ((G.toNonpositiveTestHom l).bishift a b)))

/-- Restrict `GeometricUpperInputs` to `R.nonpositiveModel` under cohomological nonpositivity
(X 6877–6885). -/
theorem GeometricUpperInputs.toNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0)
    (I : GeometricUpperInputs G) : GeometricUpperInputs G.toNonpositive where
  zero l h0 := by
    obtain ⟨i₀, hz⟩ := I.zero (G.toNonpositiveLabel.symm l) h0
    refine ⟨i₀, fun a => ?_⟩
    let a₀ := (G.toNonpositiveRelift (G.toNonpositiveLabel.symm l)).symm a
    exact (hz a₀).restrictNonpositive hR |>.of_iso
      (G.toNonpositiveTestHomInv a₀.val) (G.toNonpositiveTestHom a₀.val)
      (fun _ _ => rfl) (fun _ _ => rfl)
  sweep l hpos := by
    obtain ⟨m, i₀, terms, hm, hterms, hs⟩ := I.sweep (G.toNonpositiveLabel.symm l) hpos
    refine ⟨m, i₀, terms.map G.toNonpositiveLabel, hm, ?_, fun a => ?_⟩
    · intro l' hl'
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl'
      exact hterms l₀ hl₀
    · let a₀ := (G.toNonpositiveRelift (G.toNonpositiveLabel.symm l)).symm a
      obtain ⟨s, nil, hser⟩ := hs a₀
      let s₀ : Sweep (G.toNonpositive.test a.val) (2 * m) (-(2 * m)) := sweepToNonpositive s
      refine ⟨s₀, fun c ξ => nil c ξ, ?_⟩
      let u := (G.toNonpositiveTestHomInv a₀.val).bishift (2 * m) (-(2 * m)) |>.comp
        (restrictLeftBishiftHom R.nonpositiveModelIncl (G.test a₀.val) (2 * m) (-(2 * m)))
      let v := G.toNonpositiveTestHomInv a₀.val
      let coneIso : (R.nonpositiveModelIncl.restrictLeft (LeftModule.cone s)).Hom
          (LeftModule.cone s₀) :=
        (LeftModule.coneComparison (R.nonpositiveModelIncl.restrictLeftMap s) s₀ u v
          (fun _ _ => rfl)).comp (restrictLeftConeHom R.nonpositiveModelIncl s)
      have hconeIso : ∀ c, (coneIso.app c).QuasiIso := fun c =>
        GComplex.Hom.quasiIso_comp (restrictLeftConeHom_quasiIso R.nonpositiveModelIncl s c)
          (GComplex.coneComparison_quasiIso
            ((R.nonpositiveModelIncl.restrictLeftMap s).app c) (s₀.app c) (u.app c) (v.app c)
            (fun _ => rfl)
            (GComplex.Hom.quasiIso_comp
              (restrictLeftBishiftHom_quasiIso R.nonpositiveModelIncl (G.test a₀.val) _ _ c)
              (LeftModule.Hom.bishift_quasiIso _ _ _ (G.toNonpositiveTestHomInv_quasiIso a₀.val c)))
            (G.toNonpositiveTestHomInv_quasiIso a₀.val c))
      refine .quasiIso coneIso hconeIso
        (hser.restrictLeft R.nonpositiveModelIncl fun j M hM => ?_)
      obtain ⟨l', hl', a', i', j', hle, hsh⟩ := hM
      exact .base ⟨G.toNonpositiveLabel l', List.mem_map_of_mem hl',
        G.toNonpositiveRelift l' a', i', j', hle,
        (hsh.restrictLeft R.nonpositiveModelIncl).map_target_iso
          (G.toNonpositiveTestHomInv a'.val) (G.toNonpositiveTestHomInv_quasiIso a'.val)
          (G.toNonpositiveTestHom a'.val) (fun _ _ => rfl)⟩

/-- Module-level uniform `h`-upper bound on a family `test : X → R.LeftModule` (used to
discharge the `T`-dependent `upper` in `PassFamily`, X 7457–7468): either every `test x` is
built uniformly from width-zero `UpperFreeRetract`s and finitely many `G.test` labels, or
every `test x` carries a locally nilpotent sweep `s : (test x)⟨2m, -2m⟩ → test x` whose cone
is uniformly built that way. -/
def UniformSweepBound (G : PageTestGeometry R pt) {X : Type} (test : X → R.LeftModule) : Prop :=
  (∃ (i₀ : ℤ) (terms : List G.Label),
    ∀ x : X, UpperSeries (fun i M => UpperFreeRetract pt i M ∨ ModuleWidthTerm G terms i M)
      i₀ (test x)) ∨
  (∃ (m i₀ : ℤ) (terms : List G.Label), 0 < m ∧
    ∀ x : X, ∃ s : Sweep (test x) (2 * m) (-(2 * m)),
      (∀ (c : R.Obj) (ξ : ((test x).obj c).H), ∃ N : ℕ,
          (GComplex.Hom.bishiftMapH (A := (test x).obj c) (s.app c))^[N] ξ = 0) ∧
        UpperSeries (fun i M => UpperFreeRetract pt i M ∨ ModuleWidthTerm G terms i M)
          i₀ (LeftModule.cone s))

/-- `UniformSweepBound` transfers to `R.nonpositiveModel` under cohomological nonpositivity. -/
theorem UniformSweepBound.toNonpositive (hR : ∀ a b, (R.Hom a b).CohHLE 0) {X : Type}
    {test : X → R.LeftModule} (h : UniformSweepBound G test) :
    UniformSweepBound G.toNonpositive (fun x => R.nonpositiveModelIncl.restrictLeft (test x)) := by
  have hbase : ∀ (terms : List G.Label) (i : ℤ) (M : R.LeftModule),
      (UpperFreeRetract pt i M ∨ ModuleWidthTerm G terms i M) →
      UpperSeries
        (fun i M => UpperFreeRetract (R := R.nonpositiveModel) pt i M ∨
          ModuleWidthTerm G.toNonpositive (terms.map G.toNonpositiveLabel) i M)
        i (R.nonpositiveModelIncl.restrictLeft M) := by
    intro terms i M hM
    rcases hM with hfree | ⟨l', hl', a', i', j, hle, hsh⟩
    · exact .base (Or.inl (hfree.restrictNonpositive hR))
    · exact .base (Or.inr ⟨G.toNonpositiveLabel l', List.mem_map_of_mem hl',
        G.toNonpositiveRelift l' a', i', j, hle,
        (hsh.restrictLeft R.nonpositiveModelIncl).map_target_iso
          (G.toNonpositiveTestHomInv a'.val) (G.toNonpositiveTestHomInv_quasiIso a'.val)
          (G.toNonpositiveTestHom a'.val) (fun _ _ => rfl)⟩)
  rcases h with ⟨i₀, terms, hser⟩ | ⟨m, i₀, terms, hm, hs⟩
  · exact Or.inl ⟨i₀, terms.map G.toNonpositiveLabel, fun x =>
      (hser x).restrictLeft R.nonpositiveModelIncl (hbase terms)⟩
  · refine Or.inr ⟨m, i₀, terms.map G.toNonpositiveLabel, hm, fun x => ?_⟩
    obtain ⟨s, nil, hser⟩ := hs x
    let s₀ : Sweep (R.nonpositiveModelIncl.restrictLeft (test x)) (2 * m) (-(2 * m)) :=
      (R.nonpositiveModelIncl.restrictLeftMap s).comp
        (restrictLeftBishiftHomInv R.nonpositiveModelIncl (test x) (2 * m) (-(2 * m)))
    refine ⟨s₀, fun c ξ => nil c ξ, ?_⟩
    let u := restrictLeftBishiftHom R.nonpositiveModelIncl (test x) (2 * m) (-(2 * m))
    let v := LeftModule.Hom.id (R.nonpositiveModelIncl.restrictLeft (test x))
    let coneIso : (R.nonpositiveModelIncl.restrictLeft (LeftModule.cone s)).Hom
        (LeftModule.cone s₀) :=
      (LeftModule.coneComparison (R.nonpositiveModelIncl.restrictLeftMap s) s₀ u v
        (fun _ _ => rfl)).comp (restrictLeftConeHom R.nonpositiveModelIncl s)
    have hconeIso : ∀ c, (coneIso.app c).QuasiIso := fun c =>
      GComplex.Hom.quasiIso_comp (restrictLeftConeHom_quasiIso R.nonpositiveModelIncl s c)
        (GComplex.coneComparison_quasiIso
          ((R.nonpositiveModelIncl.restrictLeftMap s).app c) (s₀.app c) (u.app c) (v.app c)
          (fun _ => rfl)
          (restrictLeftBishiftHom_quasiIso R.nonpositiveModelIncl (test x) _ _ c)
          ((GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id))
    exact .quasiIso coneIso hconeIso
      (hser.restrictLeft R.nonpositiveModelIncl (hbase terms))

/-- From `GeometricUpperInputs G` and `UniformSweepBound G test`, every bounded-above right
test module `T` gives a uniform upper bound in `h` on `test x` across all `x : X`
(X 6909–6958, 7457–7468). -/
theorem UniformSweepBound.exists_upper (I : GeometricUpperInputs G) {T : R.RightModule} {n₀ : ℤ}
    (hT : (T.obj pt).CohHLE n₀) {X : Type} {test : X → R.LeftModule}
    (h : UniformSweepBound G test) :
    ∃ upper : ℤ, ∀ x : X, (barTensor T (test x)).CohHLE upper := by
  have hstep : ∀ (terms : List G.Label) (i₀ : ℤ),
      ∃ V : ℤ, ∀ M : R.LeftModule,
        UpperSeries (fun i M => UpperFreeRetract pt i M ∨ ModuleWidthTerm G terms i M) i₀ M →
        (barTensor T M).CohHLE (V + i₀) := by
    intro terms i₀
    obtain ⟨W, hW⟩ := exists_common_upper terms fun l' _ =>
      (I.toUpperInputs T).exists_upper hT l'
    refine ⟨max n₀ W, fun M hser => hser.cohHLE T (max n₀ W) fun j N hN => ?_⟩
    rcases hN with hfree | ⟨l', hl', a', i', j', hle, hsh⟩
    · exact fun h q hh => hfree.cohHLE hT h q (by omega)
    · intro h q hh
      by_contra hne
      exact hsh.testedShift T h q hne (hW l' hl' a' _ _ (by omega))
  rcases h with ⟨i₀, terms, hser⟩ | ⟨m, i₀, terms, hm, hs⟩
  · obtain ⟨V, hV⟩ := hstep terms i₀
    exact ⟨V + i₀, fun x => hV (test x) (hser x)⟩
  · obtain ⟨V, hV⟩ := hstep terms i₀
    refine ⟨V + i₀ - 2 * m + 1, fun x => ?_⟩
    obtain ⟨s, nil, hser⟩ := hs x
    have hc : (barTensor T (LeftModule.cone s)).CohHLE (V + i₀ - 2 * m + 1 + 2 * m - 1) :=
      fun h q hh => hV (LeftModule.cone s) hser h q (by omega)
    exact fun h q hh => s.Hdeg_eq_bot (by omega) (s.onH_locallyNilpotent nil) hc hh

end GeometricUpper

end PageCalculation

end ExoticS4
