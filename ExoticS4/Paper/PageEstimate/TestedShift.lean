/-
Paper X, Sections 11.2 and 11.6: the test of a shifted placement is the shift of the test.
-/
module

public import ExoticS4.Paper.Heart.PerverseSorting
public import ExoticS4.Lib.Homological.DGCat.BarBishift
public import ExoticS4.Lib.Homological.DGCat.BishiftCone
public import ExoticS4.Paper.PlanarHom.GradedTransfer

/-!
# The test of a shift

"We use centered bidegrees, which leave `δ = h + q` unchanged. The functor `D` takes exact
triangles of links to exact triangles" (X 6874–6876), and Section X:11.6 reads the shifts
`g⟨d, -d⟩` and `g'⟨-d', d'⟩` on the tests: `H^{h,q} D(g) ↪ H^{h+d,q-d} D(S)` (X 7576–7583).
This file proves that the test of a shift is the shift of the test.

* `TestedShift T M M' a b`: a nonzero tested bidegree `(h, q)` of `M` is a nonzero tested
  bidegree `(h + a, q + b)` of `M'`.
* `TestedShift.bishift`, `TestedShift.unbishift`: `D(M⟨a, b⟩) = D(M)⟨a, b⟩`, from
  `DGCat.barTensorBishift`.
* `TestedShift.of_quasiIso`, `TestedShift.of_quasiIso'`: objectwise quasi-isomorphic modules
  have the same tested bidegrees.
* `DGCat.DGFunctor.transferBishift`: the placement commutes with the shift,
  `TestedShift.transfer_shiftedYoneda`: the placement of a shifted representable
  `Hom(X, -)⟨a, b⟩` is, on tests, the shift of the module (11.3) of the placement of `X`.
* `TestedShift.of_shift`, `TestedShift.of_shift'`: if the module of `X` is quasi-isomorphic to
  the shift `Hom(X₀, -)⟨a, b⟩`, the test of the placement of `X` is the shift by `(a, b)` of
  the test of the placement of `X₀`.
* `ShiftOfSeries`, `ShiftOfSeries.cohGE`, `Series.transfer_shiftedSimple`: the placement of a
  shifted simple `L⟨a, b⟩` is tested in `δ ≥ a + b` once the module (11.3) of the placement
  of `L` is built from base modules tested in `δ ≥ 0`.
* `ShiftedBase T base`: the modules that are, on tested cohomology, shifts of base modules.
  `Series.bishift`: the modules built from them are closed under the shift, which is exact
  (`Lib/Homological/DGCat/BishiftCone.lean`), and `Series.transfer_bishift_yoneda`: the
  placement of `L⟨a, b⟩` is built with shifts at least `a + b` once the module (11.3) of the
  placement of `L` is built with shifts at least zero.
-/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat Strict

variable {k : Type} [Field k] {R : DGCat k}

/-- `M'` is `M` shifted by `(a, b)`, on tested cohomology: a nonzero tested bidegree `(h, q)`
of `M` is a nonzero tested bidegree `(h + a, q + b)` of `M'`. -/
def TestedShift (T : R.RightModule) (M M' : R.LeftModule) (a b : ℤ) : Prop :=
  ∀ h q, (barTensor T M).Hdeg h q ≠ ⊥ → (barTensor T M').Hdeg (h + a) (q + b) ≠ ⊥

namespace TestedShift

variable {T : R.RightModule} {M M' M'' : R.LeftModule} {a b a' b' : ℤ}

theorem trans (h₁ : TestedShift T M M' a b) (h₂ : TestedShift T M' M'' a' b') :
    TestedShift T M M'' (a + a') (b + b') := fun h q hne => by
  have := h₂ _ _ (h₁ h q hne)
  rwa [add_assoc, add_assoc] at this

theorem congr (h₁ : TestedShift T M M' a b) (ha : a = a') (hb : b = b') :
    TestedShift T M M' a' b' := ha ▸ hb ▸ h₁

/-- Objectwise quasi-isomorphic modules have the same tested bidegrees. -/
theorem of_quasiIso (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso) : TestedShift T M M' 0 0 :=
  fun h q hne hb => hne (((barMap_quasiIso T φ hφ).Hdeg_eq_bot_iff h q).2
    (by rwa [add_zero, add_zero] at hb))

theorem of_quasiIso' (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso) : TestedShift T M' M 0 0 :=
  fun h q hne hb => hne (((barMap_quasiIso T φ hφ).Hdeg_eq_bot_iff h q).1
    (by rwa [add_zero, add_zero] at hb))

variable (T) in
/-- **The test of a shift is the shift of the test**: `D(M⟨a, b⟩) = D(M)⟨a, b⟩`. -/
theorem bishift (M : R.LeftModule) (a b : ℤ) : TestedShift T M (M.bishift a b) a b :=
  fun h q hne hb => hne (by
    have := (barTensor_bishift_Hdeg_eq_bot_iff T M a b (h + a) (q + b)).1 hb
    rwa [add_sub_cancel_right, add_sub_cancel_right] at this)

variable (T) in
theorem unbishift (M : R.LeftModule) (a b : ℤ) : TestedShift T (M.bishift a b) M (-a) (-b) :=
  fun h q hne hb => hne ((barTensor_bishift_Hdeg_eq_bot_iff T M a b h q).2
    (by rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at hb))

end TestedShift

end ExoticS4.PageCalculation

namespace ExoticS4.DGCat

open Strict PageCalculation

variable {k : Type} [Field k] {C R P : DGCat k}

/-- **The placement commutes with the shift**: the isomorphism of left modules from the shift
of the transfer of `N` to the transfer of `N⟨a, b⟩`. -/
def DGFunctor.transferBishift (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    (N : P.LeftModule) (a b : ℤ) :
    ((vacuum.transfer place N).bishift a b).Hom (vacuum.transfer place (N.bishift a b)) where
  app c := ((Bimodule.ofFunctor place).tensorLeftBishift N a b).app (vacuum.obj c)
  natural x y f z := ((Bimodule.ofFunctor place).tensorLeftBishift N a b).natural
    (vacuum.obj x) (vacuum.obj y) ((vacuum.map x y).f f) z

theorem DGFunctor.transferBishift_quasiIso (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    (N : P.LeftModule) (a b : ℤ) (c : R.Obj) :
    ((vacuum.transferBishift place N a b).app c).QuasiIso :=
  (Bimodule.ofFunctor place).tensorLeftBishift_quasiIso N a b (vacuum.obj c)

/-- The transfer of an objectwise quasi-isomorphism is an objectwise quasi-isomorphism. -/
theorem DGFunctor.transferMap_quasiIso (vacuum : R.DGFunctor C) (place : P.DGFunctor C)
    {N N' : P.LeftModule} (φ : N.Hom N') (hφ : ∀ c, (φ.app c).QuasiIso) (c : R.Obj) :
    ((vacuum.transferMap place φ).app c).QuasiIso :=
  barMap_quasiIso ((Bimodule.ofFunctor place).right (vacuum.obj c)) φ hφ

end ExoticS4.DGCat

namespace ExoticS4.PageCalculation

open DGCat Strict

variable {k : Type} [Field k] {C R P : DGCat k} (T : R.RightModule) (vacuum : R.DGFunctor C)
  (place : P.DGFunctor C)

namespace TestedShift

/-- The transfer of a representable is, on tests, the module (11.3) of the placement. -/
theorem transfer_yoneda (X : P.Obj) :
    TestedShift T (vacuum.transfer place (P.yoneda X)) (vacuumHom vacuum (place.obj X)) 0 0 :=
  of_quasiIso (vacuum.restrictLeftMap (place.induceRepresentable X)) fun c =>
    Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor place) X (vacuum.obj c)

theorem transfer_yoneda' (X : P.Obj) :
    TestedShift T (vacuumHom vacuum (place.obj X)) (vacuum.transfer place (P.yoneda X)) 0 0 :=
  of_quasiIso' (vacuum.restrictLeftMap (place.induceRepresentable X)) fun c =>
    Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor place) X (vacuum.obj c)

/-- **The placement of a shifted representable**: the transfer of `Hom(X, -)⟨a, b⟩` is, on
tests, the shift by `(a, b)` of the module (11.3) of the placement of `X`. -/
theorem transfer_shiftedYoneda (X : P.Obj) (a b : ℤ) :
    TestedShift T (vacuum.transfer place ((P.yoneda X).bishift a b))
      (vacuumHom vacuum (place.obj X)) (-a) (-b) :=
  (((of_quasiIso' (T := T) (vacuum.transferBishift place (P.yoneda X) a b)
    (vacuum.transferBishift_quasiIso place (P.yoneda X) a b)).trans
      (unbishift T (vacuum.transfer place (P.yoneda X)) a b)).trans
        (transfer_yoneda T vacuum place X)).congr (by ring) (by ring)

theorem transfer_shiftedYoneda' (X : P.Obj) (a b : ℤ) :
    TestedShift T (vacuumHom vacuum (place.obj X))
      (vacuum.transfer place ((P.yoneda X).bishift a b)) a b :=
  (((transfer_yoneda' T vacuum place X).trans
    (bishift T (vacuum.transfer place (P.yoneda X)) a b)).trans
      (of_quasiIso (T := T) (vacuum.transferBishift place (P.yoneda X) a b)
        (vacuum.transferBishift_quasiIso place (P.yoneda X) a b))).congr (by ring) (by ring)

variable {T vacuum place}

/-- **The test of a shifted object** (X 7576–7583). If the module of `X` is quasi-isomorphic
to the shift `Hom(X₀, -)⟨a, b⟩`, a nonzero tested bidegree `(h, q)` of the placement of `X₀`
is a nonzero tested bidegree `(h + a, q + b)` of the placement of `X`. -/
theorem of_shift {X₀ X : P.Obj} {a b : ℤ} (φ : ((P.yoneda X₀).bishift a b).Hom (P.yoneda X))
    (hφ : ∀ c, (φ.app c).QuasiIso) :
    TestedShift T (vacuumHom vacuum (place.obj X₀)) (vacuumHom vacuum (place.obj X)) a b :=
  (((transfer_shiftedYoneda' T vacuum place X₀ a b).trans
    (of_quasiIso (vacuum.transferMap place φ) (vacuum.transferMap_quasiIso place φ hφ))).trans
      (transfer_yoneda T vacuum place X)).congr (by ring) (by ring)

/-- The converse of `TestedShift.of_shift`. -/
theorem of_shift' {X₀ X : P.Obj} {a b : ℤ} (φ : ((P.yoneda X₀).bishift a b).Hom (P.yoneda X))
    (hφ : ∀ c, (φ.app c).QuasiIso) :
    TestedShift T (vacuumHom vacuum (place.obj X)) (vacuumHom vacuum (place.obj X₀)) (-a) (-b) :=
  (((transfer_yoneda' T vacuum place X).trans
    (of_quasiIso' (vacuum.transferMap place φ) (vacuum.transferMap_quasiIso place φ hφ))).trans
      (transfer_shiftedYoneda T vacuum place X₀ a b)).congr (by ring) (by ring)

end TestedShift

/-- A module that is, on tested cohomology, a shift `M₀⟨a, b⟩` with `a + b ≥ n` of a module
`M₀` built from the base modules with shifts at least zero. -/
def ShiftOfSeries (base : ℤ → R.LeftModule → Prop) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (M₀ : R.LeftModule) (a b : ℤ), n ≤ a + b ∧ Series base 0 M₀ ∧ TestedShift T M M₀ (-a) (-b)

/-- A shift by `(a, b)`, `a + b ≥ n`, of a module tested in `δ ≥ 0` is tested in `δ ≥ n`. -/
theorem ShiftOfSeries.cohGE {T : R.RightModule} {base : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (n : ℤ) (M : R.LeftModule)
    (hM : ShiftOfSeries T base n M) : (barTensor T M).CohGE n := by
  obtain ⟨M₀, a, b, hn, hs, ht⟩ := hM
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  by_contra hne
  exact ht h (m - h) hne ((hs.cohGE T hb).Hdeg_eq_bot (by omega))

/-- **The placement of a shifted simple** (X 7574–7575). If the module (11.3) of the placement
of the simple `L μ` is built from the base modules with shifts at least zero, the placement of
`L μ⟨a, b⟩` is, on tests, a shift of it by `(a, b)`. -/
theorem Series.transfer_shiftedSimple {ι : Type} (L : ι → P.Obj)
    {base : ℤ → R.LeftModule → Prop} (x : ShiftLabel ι)
    (h : Series base 0 (vacuumHom vacuum (place.obj (L x.1)))) :
    Series (ShiftOfSeries T base) x.deg (vacuum.transfer place (shiftedSimple L x)) :=
  .base ⟨_, x.2.1, x.2.2, le_rfl, h,
    TestedShift.transfer_shiftedYoneda T vacuum place (L x.1) x.2.1 x.2.2⟩

/-- A module that is, on tested cohomology, a shift `M₀⟨a, b⟩` of a base module `M₀` of shift
`m`, with `n ≤ m + a + b`. -/
def ShiftedBase (base : ℤ → R.LeftModule → Prop) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (M₀ : R.LeftModule) (m a b : ℤ), base m M₀ ∧ n ≤ m + a + b ∧ TestedShift T M M₀ (-a) (-b)

variable {T} in
theorem ShiftedBase.of_base {base : ℤ → R.LeftModule → Prop} {n : ℤ} {M : R.LeftModule}
    (h : base n M) : ShiftedBase T base n M :=
  ⟨M, n, 0, 0, h, by omega, fun _ _ hne => by simpa using hne⟩

variable {T} in
/-- A shift by `(a, b)` of a module tested in `δ ≥ m` is tested in `δ ≥ m + a + b`. -/
theorem ShiftedBase.cohGE {base : ℤ → R.LeftModule → Prop}
    (hb : ∀ n M, base n M → (barTensor T M).CohGE n) (n : ℤ) (M : R.LeftModule)
    (hM : ShiftedBase T base n M) : (barTensor T M).CohGE n := by
  obtain ⟨M₀, m, a, b, hm, hn, ht⟩ := hM
  intro j hj
  refine iSup_eq_bot.mpr fun h => ?_
  by_contra hne
  exact ht h (j - h) hne ((hb m M₀ hm).Hdeg_eq_bot (by omega))

variable {T} in
/-- **The shift is exact** (X 6966–6968): a module built from shifts of base modules with
shifts at least `n` has its shift `M⟨a, b⟩` built with shifts at least `n + a + b`. -/
theorem Series.bishift {base : ℤ → R.LeftModule → Prop} {n : ℤ} {M : R.LeftModule} (a b : ℤ)
    (h : Series (ShiftedBase T base) n M) :
    Series (ShiftedBase T base) (n + (a + b)) (M.bishift a b) := by
  induction h with
  | @base n M h =>
    obtain ⟨M₀, m, a₀, b₀, hm, hn, ht⟩ := h
    exact .base ⟨M₀, m, a₀ + a, b₀ + b, hm, by omega,
      ((TestedShift.unbishift T M a b).trans ht).congr (by ring) (by ring)⟩
  | zero h => exact .zero h
  | mono hm _ ih => exact .mono (by omega) ih
  | @cone n L L' φ _ _ ihL ihL' =>
    refine .quasiIso (LeftModule.coneBishift φ a b) (LeftModule.coneBishift_quasiIso φ a b)
      (.cone (φ.bishift a b) ?_ ihL')
    rwa [add_right_comm] at ihL
  | ext φ _ _ ihL ihc =>
    exact .ext (φ.bishift a b) ihL (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ihc)
  | @suspend n M _ ih =>
    refine .quasiIso' (M.suspendBishift a b) (M.suspendBishift_quasiIso a b) ?_
    rw [sub_add_eq_add_sub]
    exact .suspend ih
  | @fiber n L L' φ _ _ ihL' ihc =>
    refine .fiber (φ.bishift a b) ihL' (.quasiIso (LeftModule.coneBishiftInv φ a b)
      (LeftModule.coneBishiftInv_quasiIso φ a b) ?_)
    rwa [sub_add_eq_add_sub] at ihc
  | quasiIso φ hφ _ ih =>
    exact .quasiIso (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih
  | quasiIso' φ hφ _ ih =>
    exact .quasiIso' (φ.bishift a b) (fun c => φ.bishift_quasiIso a b (hφ c)) ih

variable {T} in
/-- **The placement of a shifted representable** (X 7574–7575, 7128–7131). If the module
(11.3) of the placement of `X` is built from shifts of base modules with shifts at least
zero, the placement of `Hom(X, -)⟨a, b⟩` is built from them with shifts at least `a + b`:
the placement commutes with the shift (`DGFunctor.transferBishift`) and the shift is exact
(`Series.bishift`). -/
theorem Series.transfer_bishift_yoneda {base : ℤ → R.LeftModule → Prop} (X : P.Obj) (a b : ℤ)
    (h : Series (ShiftedBase T base) 0 (vacuumHom vacuum (place.obj X))) :
    Series (ShiftedBase T base) (a + b) (vacuum.transfer place ((P.yoneda X).bishift a b)) := by
  have h' := Series.bishift a b h
  rw [zero_add] at h'
  exact .quasiIso (vacuum.transferBishift place (P.yoneda X) a b)
    (vacuum.transferBishift_quasiIso place (P.yoneda X) a b)
    (.quasiIso' ((vacuum.restrictLeftMap (place.induceRepresentable X)).bishift a b)
      (fun c => LeftModule.Hom.bishift_quasiIso _ a b
        (Bimodule.leftUnitHom_quasiIso (Bimodule.ofFunctor place) X (vacuum.obj c))) h')

end ExoticS4.PageCalculation
