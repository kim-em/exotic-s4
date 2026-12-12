/-
Paper X, Lemma 11.3(2): upper bounds in `h` pass through finite constructions.
-/
module

public import ExoticS4.Paper.Heart.CompositionSeries
public import ExoticS4.Lib.Homological.UpperBound

/-!
# Upper bounds in `h` of finite constructions

The proof of Lemma X:11.3(2) bounds the cone of the sweep product `s` by induction on width:
"Place the resulting finite smaller-width construction of the collar cone back into `l`.
Exterior torus translations preserve the construction and its shifts. The induction
hypothesis bounds its finitely many terms at all lifts." (X 6952–6954.) This file proves the
step from the terms to the construction.

* `GComplex.Hom.cone_Hdeg_eq_bot`: exactness of `H(B) → H(cone f) → H(A)[1]` at the cone, in
  one bidegree.
* `DGCat.UpperSeries base i M`: the left module `M` is built by finitely many cones and
  extensions from acyclic modules and base modules, `base j N` meaning that `N` is a base
  module of shift at most `j` in `h`.
* `DGCat.UpperSeries.cohHLE`: if every base module of shift at most `j` is tested in
  `h ≤ V + j`, a module built with shifts at most `i` is tested in `h ≤ V + i`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [CommRing k] {A B : GComplex k}

/-- Exactness of `H(B) → H(cone f) → H(A)[1]` at the cone, in one bidegree. -/
theorem Hom.cone_Hdeg_eq_bot (f : Hom A B) {h q : ℤ} (hA : A.Hdeg (h + 1) q = ⊥)
    (hB : B.Hdeg h q = ⊥) : (cone f).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨⟨a, b⟩, hcl, hdeg, rfl⟩ := (cone f).exists_cls_of_mem_Hdeg hξ
  obtain ⟨ha, hb⟩ := (mem_cone_deg f).1 hdeg
  have hcl' := hcl
  rw [cone_d_apply] at hcl'
  have hda : A.d a = 0 := neg_eq_zero.mp (congrArg Prod.fst hcl')
  have hfb : f.f a + B.d b = 0 := congrArg Prod.snd hcl'
  have hacls : A.cls a hda = 0 := by
    have hm := A.cls_mem_Hdeg hda ha
    rw [hA] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨a₀, ha₀⟩ := (A.cls_eq_zero_iff_exists a hda).1 hacls
  obtain ⟨a', ha'deg, ha'⟩ := A.exists_primitive_of_mem_deg ha a₀ ha₀
  have ha'deg' : a' ∈ A.deg h q := by rwa [add_sub_cancel_right] at ha'deg
  have hcb : B.d (b + f.f a') = 0 := by
    rw [map_add, ← f.comm_apply, ha', add_comm]
    exact hfb
  have hbdeg : b + f.f a' ∈ B.deg h q := add_mem hb (f.map_mem_deg ha'deg')
  have hbcls : B.cls _ hcb = 0 := by
    have hm := B.cls_mem_Hdeg hcb hbdeg
    rw [hB] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨b', hb'⟩ := (B.cls_eq_zero_iff_exists _ hcb).1 hbcls
  refine (Submodule.mem_bot k).2 (((cone f).cls_eq_zero_iff_exists _ hcl).2
    ⟨((-a', b') : A.V × B.V), ?_⟩)
  rw [cone_d_apply, map_neg, map_neg, neg_neg, ha', hb']
  exact Prod.ext rfl (by change -f.f a' + (b + f.f a') = b; abel)

end ExoticS4.GComplex

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The left modules built from base modules by cones, extensions and quasi-isomorphisms,
with an upper bound on their shifts in `h` (X 6952–6954). `base i M` says that `M` is a base
module of shift at most `i`. -/
inductive UpperSeries (base : ℤ → C.LeftModule → Prop) : ℤ → C.LeftModule → Prop
  | base {i : ℤ} {M : C.LeftModule} (h : base i M) : UpperSeries base i M
  | zero {i : ℤ} {M : C.LeftModule} (h : ∀ c, (M.obj c).Acyclic) : UpperSeries base i M
  | mono {i j : ℤ} {M : C.LeftModule} (hij : i ≤ j) (h : UpperSeries base i M) :
      UpperSeries base j M
  | cone {i : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL : UpperSeries base (i + 1) L)
      (hL' : UpperSeries base i L') : UpperSeries base i (LeftModule.cone φ)
  | ext {i : ℤ} {L L' : C.LeftModule} (φ : L.Hom L') (hL : UpperSeries base i L)
      (hc : UpperSeries base i (LeftModule.cone φ)) : UpperSeries base i L'
  | quasiIso {i : ℤ} {M M' : C.LeftModule} (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
      (h : UpperSeries base i M) : UpperSeries base i M'
  | quasiIso' {i : ℤ} {M M' : C.LeftModule} (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
      (h : UpperSeries base i M') : UpperSeries base i M

/-- **"The induction hypothesis bounds its finitely many terms at all lifts"** (X 6954). If
every base module of shift at most `j` is tested in `h ≤ V + j`, a module built from them
with shifts at most `i` is tested in `h ≤ V + i`. -/
theorem UpperSeries.cohHLE {base : ℤ → C.LeftModule → Prop} (T : C.RightModule) (V : ℤ)
    (hb : ∀ i M, base i M → (barTensor T M).CohHLE (V + i)) {i : ℤ} {M : C.LeftModule}
    (h : UpperSeries base i M) : (barTensor T M).CohHLE (V + i) := by
  induction h with
  | base h => exact hb _ _ h
  | zero h =>
    exact fun h' q _ => ((barTensor_acyclic T _ h).cohGE (h' + q + 1)).Hdeg_eq_bot (by omega)
  | mono hij _ ih => exact fun h' q hh => ih h' q (by omega)
  | cone φ _ _ ihL ihL' =>
    refine GComplex.CohHLE.of_surjective _ (leftBarCone_quasiIso T φ).2 fun h' q hh => ?_
    exact (barMap T φ).cone_Hdeg_eq_bot (ihL (h' + 1) q (by omega)) (ihL' h' q hh)
  | ext φ _ _ ihL ihc =>
    exact fun h' q hh => (barMap T φ).Hdeg_eq_bot_of_cone (ihL h' q hh)
      (GComplex.CohHLE.of_injective _ (leftBarCone_quasiIso T φ).1 ihc h' q hh)
  | quasiIso φ hφ _ ih => exact GComplex.CohHLE.of_surjective _ (barMap_quasiIso T φ hφ).2 ih
  | quasiIso' φ hφ _ ih => exact GComplex.CohHLE.of_injective _ (barMap_quasiIso T φ hφ).1 ih

end ExoticS4.DGCat
