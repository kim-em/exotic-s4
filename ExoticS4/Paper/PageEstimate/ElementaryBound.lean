/-
Paper X, Lemma 11.3(1): elementary terms are retracts of sums of shifted free modules.
-/
module

public import ExoticS4.Paper.PageEstimate.TestedShift
public import ExoticS4.Lib.Homological.DGCat.Yoneda

/-!
# Lemma X:11.3(1) from its last step

Lemma X:11.3(1) (X 6905–6908): "If `l` avoids the nodes and consists of regular fibers,
straight families in leg collars and at most one bare exceptional core per cable region, then
`H(D(l))` lies in `δ ≥ 0` for regular and straight framings. If some such cable region
contains one exceptional core, `D(l)` vanishes regardless of its framing."

Its proof ends (X 6918–6922): "In every contributing block the projection of the elementary
link is a retract of a finite sum of vacua with combined shift zero. Its Hom from the vacuum
is therefore a retract of a sum of shifted free modules. Tensoring with `N` gives the claimed
support and vanishing." This file proves the last sentence.

* `barTensor_shiftedYoneda_cohGE`: for a right module `T` with cohomology in `δ ≥ 0`, the
  test `T ⊗ᴸ Hom(c, -)⟨a, b⟩` of a shifted free module is in `δ ≥ a + b`.
* `FreeRetract pt n M`: the left module `M` is a retract, up to objectwise
  quasi-isomorphism, of a module built by finitely many cones and extensions from acyclic
  modules and the shifted free modules `Hom(pt, -)⟨a, b⟩` with `a + b ≥ n`.
* `FreeRetract.cohGE`: such a module is tested in `δ ≥ n`.
* `FreeRetract.of_acyclic`: an acyclic module is one for every `n` (the case of an
  exceptional core).
-/

@[expose] public noncomputable section

namespace ExoticS4.PageCalculation

open DGCat

variable {k : Type} [Field k] {R : DGCat k}

/-- The test of a shifted free module `Hom(c, -)⟨a, b⟩` by a right module with cohomology in
`δ ≥ 0` is in `δ ≥ a + b`: it is `T(c)⟨a, b⟩`. -/
theorem barTensor_shiftedYoneda_cohGE {T : R.RightModule} (hT : T.CohGE 0) (c : R.Obj)
    (a b : ℤ) : (barTensor T ((R.yoneda c).bishift a b)).CohGE (a + b) := by
  intro m hm
  refine iSup_eq_bot.mpr fun h => ?_
  rw [barTensor_bishift_Hdeg_eq_bot_iff, (yonedaAug_quasiIso T c).Hdeg_eq_bot_iff]
  exact (hT c).Hdeg_eq_bot (by omega)

/-- A shifted free module `Hom(pt, -)⟨a, b⟩` with `a + b ≥ n`. -/
def ShiftedFree (pt : R.Obj) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ a b : ℤ, n ≤ a + b ∧ M = (R.yoneda pt).bishift a b

/-- **The elementary terms of Lemma X:11.3(1)** (X 6918–6921): "Its Hom from the vacuum is
therefore a retract of a sum of shifted free modules." The module `M` is a retract, up to
objectwise quasi-isomorphism, of a module `F` built by finitely many cones and extensions
from acyclic modules and the shifted free modules `Hom(pt, -)⟨a, b⟩` with `a + b ≥ n`. -/
def FreeRetract (pt : R.Obj) (n : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (F : R.LeftModule) (i : M.Hom F) (r : F.Hom M), (∀ c, ((r.comp i).app c).QuasiIso) ∧
    Series (ShiftedFree pt) n F

/-- An acyclic module is a retract of the zero sum, for every `n`: "If some such cable region
contains one exceptional core, `D(l)` vanishes regardless of its framing" (X 6907–6908). -/
theorem FreeRetract.of_acyclic (pt : R.Obj) (n : ℤ) {M : R.LeftModule}
    (h : ∀ c, (M.obj c).Acyclic) : FreeRetract pt n M :=
  ⟨M, LeftModule.Hom.id M, LeftModule.Hom.id M,
    fun _ => GComplex.Hom.quasiIso_of_bijective _ Function.bijective_id, .zero h⟩

/-- **Lemma X:11.3(1)** (X 6921–6922): "Tensoring with `N` gives the claimed support and
vanishing." A retract of a module built from shifted free modules of shifts at least `n` is
tested in `δ ≥ n` by every right module with cohomology in `δ ≥ 0`. -/
theorem FreeRetract.cohGE {T : R.RightModule} (hT : T.CohGE 0) {pt : R.Obj} (n : ℤ)
    (M : R.LeftModule) (h : FreeRetract pt n M) : (barTensor T M).CohGE n := by
  obtain ⟨F, i, r, hri, hF⟩ := h
  have hFb : (barTensor T F).CohGE n := hF.cohGE T fun n N hN => by
    obtain ⟨a, b, hn, rfl⟩ := hN
    exact (barTensor_shiftedYoneda_cohGE hT pt a b).mono hn
  have hq := barMap_quasiIso T (r.comp i) hri
  have hcomp : (barMap T (r.comp i)).mapH = (barMap T r).mapH ∘ₗ (barMap T i).mapH := by
    refine LinearMap.ext fun ξ => ?_
    rw [LinearMap.comp_apply, ← GComplex.Hom.mapH_comp]
    exact GComplex.Hom.mapH_congr (fun x => (barMapV_comp false false T _ _ x).symm) ξ
  have hinj : Function.Injective (barMap T i).mapH := fun x y hxy => hq.1 (by
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, hxy])
  exact GComplex.CohGE.of_injective _ hinj hFb

end ExoticS4.PageCalculation
