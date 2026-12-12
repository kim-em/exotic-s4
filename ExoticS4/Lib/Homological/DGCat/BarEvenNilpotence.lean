/-
Local nilpotence on the bar construction of an operator of even degree on the left module.
-/
module

public import ExoticS4.Lib.Homological.EvenEndNilpotence
public import ExoticS4.Lib.Homological.TensorEndNilpotence
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# Local nilpotence on the bar construction, from the left module

Let `g c : L c → L c` be a family of linear maps on a left module `L`, commuting with the
action, the differentials and the parity operators (for example a map of modules
`L⟨2a, b⟩ → L`). It induces an operator on `M ⊗ᴸ L` for every right module `M`. Over a
field:

* `GComplex.sum_lmap_locallyNilpotent`: a direct sum of operators that are locally nilpotent
  on cohomology is locally nilpotent on cohomology.
* `DGCat.mapLayer_locallyNilpotent`: if every `g c` is locally nilpotent on `H(L c)`, the
  induced operator on each layer `⨁ M c₀ ⊗ Hom(c₁, c₀)[1] ⊗ ⋯ ⊗ L c_s` of the bar
  construction is locally nilpotent on cohomology, by the Künneth isomorphism.
* `DGCat.barMapV_locallyNilpotent`: the induced operator on `H(M ⊗ᴸ L)` is then locally
  nilpotent, by descent on the bar length.

This is the step of X 6945–6949: "On each layer of the bar for tensor with `N`, tensoring
over the ground field gives the same local nilpotence on cohomology. Every class comes from
a finite skeleton. Some power of `s` lowers its filtration, so after finitely many such
decreases it vanishes."
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open TensorProduct DirectSum

namespace GComplex

variable {k : Type} [CommRing k] {ι : Type} (A : ι → GComplex k)

theorem sum_lmap_incl (f : ∀ i, Module.End k (A i).V) (i : ι) (x : (A i).V) :
    (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) (sumIncl A i x) =
      sumIncl A i (f i x) := by
  classical
  exact DirectSum.lmap_lof f i x

variable {A}

/-- A direct sum of even operators is an even operator on the direct sum. -/
theorem sum_lmap_mem_evenEnds {f : ∀ i, Module.End k (A i).V}
    (hf : ∀ i, f i ∈ evenEnds (A i)) :
    (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) ∈ evenEnds (GComplex.sum ι A) := by
  refine mem_evenEnds (fun x => ?_) (fun x => ?_)
  · have e : (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) ∘ₗ (GComplex.sum ι A).d =
        (GComplex.sum ι A).d ∘ₗ DirectSum.lmap f := sum_ext fun i x => by
      change (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V)
        ((GComplex.sum ι A).d (sumIncl A i x)) = (GComplex.sum ι A).d
          ((DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) (sumIncl A i x))
      rw [sum_d_incl, sum_lmap_incl, sum_lmap_incl, sum_d_incl, evenEnds_d (hf i)]
    exact LinearMap.congr_fun e x
  · have e : (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) ∘ₗ
        (GComplex.sum ι A).sgn = (GComplex.sum ι A).sgn ∘ₗ DirectSum.lmap f :=
      sum_ext fun i x => by
        change (DirectSum.lmap f : Module.End k (GComplex.sum ι A).V)
          ((GComplex.sum ι A).sgn (sumIncl A i x)) = (GComplex.sum ι A).sgn
            ((DirectSum.lmap f : Module.End k (GComplex.sum ι A).V) (sumIncl A i x))
        rw [sum_sgn_incl, sum_lmap_incl, sum_lmap_incl, sum_sgn_incl, evenEnds_sgn (hf i)]
    exact LinearMap.congr_fun e x

/-- Under the isomorphism `⨁ H(A i) ≅ H(⨁ A i)` the action of a direct sum of even
operators is the direct sum of the actions. -/
theorem sumCohomology_lmap {f : ∀ i, Module.End k (A i).V} (hf : ∀ i, f i ∈ evenEnds (A i))
    (ξ : ⨁ i, (A i).H) :
    sumCohomology A (DirectSum.lmap (fun i => evenMapH (f i) (hf i)) ξ) =
      evenMapH _ (sum_lmap_mem_evenEnds hf) (sumCohomology A ξ) := by
  classical
  suffices h : (sumCohomology A).toLinearMap ∘ₗ
      DirectSum.lmap (fun i => evenMapH (f i) (hf i)) =
      evenMapH _ (sum_lmap_mem_evenEnds hf) ∘ₗ (sumCohomology A).toLinearMap from
    LinearMap.congr_fun h ξ
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun η => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls η
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lmap_lof,
    sumCohomology_lof, evenMapH_cls, Hom.mapH_cls]
  exact cls_congr _ _ _ (sum_lmap_incl A f i x).symm

/-- A direct sum of even operators, each locally nilpotent on cohomology, is locally
nilpotent on the cohomology of the direct sum. -/
theorem sum_lmap_locallyNilpotent {f : ∀ i, Module.End k (A i).V}
    (hf : ∀ i, f i ∈ evenEnds (A i))
    (h : ∀ i (ξ : (A i).H), ∃ n : ℕ, (evenMapH (f i) (hf i) ^ n) ξ = 0) :
    ∀ ξ, ∃ n : ℕ, (evenMapH _ (sum_lmap_mem_evenEnds hf) ^ n) ξ = 0 :=
  locallyNilpotent_of_semiconj (sumCohomology A).toLinearMap (sumCohomology A).surjective
    (fun ξ => sumCohomology_lmap hf ξ)
    (directSum_lmap_locallyNilpotent (fun i => evenMapH (f i) (hf i)) h)

end GComplex

namespace DGCat

open GComplex

section Layers

variable {k : Type} [Field k] {C : DGCat k}

/-- One bar step of a family of even operators is an even operator. -/
theorem mapStep_mem_evenEnds {W : C.Obj → GComplex k} {g : ∀ c, Module.End k (W c).V}
    (hg : ∀ c, g c ∈ evenEnds (W c)) (c : C.Obj) :
    (mapStep false g c : Module.End k (barStep C W c).V) ∈ evenEnds (barStep C W c) :=
  sum_lmap_mem_evenEnds (A := fun c' => ((C.Hom c' c).shift).tensor (W c'))
    fun c' => lTensor_mem_evenEnds ((C.Hom c' c).shift) (hg c')

/-- One bar step preserves local nilpotence on cohomology, by the Künneth isomorphism. -/
theorem mapStep_locallyNilpotent {W : C.Obj → GComplex k} {g : ∀ c, Module.End k (W c).V}
    (hg : ∀ c, g c ∈ evenEnds (W c))
    (h : ∀ c (ξ : (W c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) (c : C.Obj) :
    ∀ ξ, ∃ n : ℕ, (evenMapH _ (mapStep_mem_evenEnds hg c) ^ n) ξ = 0 :=
  sum_lmap_locallyNilpotent (A := fun c' => ((C.Hom c' c).shift).tensor (W c'))
    (fun c' => lTensor_mem_evenEnds ((C.Hom c' c).shift) (hg c'))
    fun c' => evenMapH_lTensor_locallyNilpotent (hg c') (h c')

variable {L : C.LeftModule} {g : ∀ c, Module.End k (L.obj c).V}

/-- The operator induced on the tensors `Hom(c₁, c)[1] ⊗ ⋯ ⊗ L c_s` is even. -/
theorem mapT_mem_evenEnds (hg : ∀ c, g c ∈ evenEnds (L.obj c)) :
    ∀ (s : ℕ) (c : C.Obj), (mapT false g s c : Module.End k (barT L s c).V) ∈
      evenEnds (barT L s c)
  | 0, c => hg c
  | s + 1, c => mapStep_mem_evenEnds (mapT_mem_evenEnds hg s) c

/-- The operator induced on the tensors `Hom(c₁, c)[1] ⊗ ⋯ ⊗ L c_s` is locally nilpotent on
cohomology if it is on every `H(L c)`. -/
theorem mapT_locallyNilpotent (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (h : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) :
    ∀ (s : ℕ) (c : C.Obj) (ξ : (barT L s c).H),
      ∃ n : ℕ, (evenMapH _ (mapT_mem_evenEnds hg s c) ^ n) ξ = 0
  | 0, c => h c
  | s + 1, c => mapStep_locallyNilpotent (mapT_mem_evenEnds hg s)
      (mapT_locallyNilpotent hg h s) c

variable (M : C.RightModule)

/-- The operator induced on a layer of the bar construction is even. -/
theorem mapLayer_mem_evenEnds (hg : ∀ c, g c ∈ evenEnds (L.obj c)) (s : ℕ) :
    (mapLayer false M g s : Module.End k (barLayer M L s).V) ∈ evenEnds (barLayer M L s) :=
  sum_lmap_mem_evenEnds (A := fun c => (M.obj c).tensor (barT L s c))
    fun c => lTensor_mem_evenEnds (M.obj c) (mapT_mem_evenEnds hg s c)

/-- **Local nilpotence on the layers** (X 6945–6947): "On each layer of the bar for tensor
with `N`, tensoring over the ground field gives the same local nilpotence on cohomology." -/
theorem mapLayer_locallyNilpotent (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (h : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) (s : ℕ) :
    ∀ ξ, ∃ n : ℕ, (evenMapH _ (mapLayer_mem_evenEnds M hg s) ^ n) ξ = 0 :=
  sum_lmap_locallyNilpotent (A := fun c => (M.obj c).tensor (barT L s c))
    (fun c => lTensor_mem_evenEnds (M.obj c) (mapT_mem_evenEnds hg s c))
    fun c => evenMapH_lTensor_locallyNilpotent (mapT_mem_evenEnds hg s c)
      (mapT_locallyNilpotent hg h s c)

end Layers

section Descent

variable {k : Type} [CommRing k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)

/-- The iterates of an even operator preserving the bar length, on a cycle of length at
most `n`: the class of the iterate, and the class of its component of length `n`. -/
private theorem bar_iterated_even {F : Module.End k (barTensor M L).V}
    (hF : F ∈ evenEnds (barTensor M L)) (hl : PreservesLengthLinear M L F) (n : ℕ)
    {T : Module.End k (barLayer M L n).V} (hT : T ∈ evenEnds (barLayer M L n))
    (htop : barTopLinear M L F n = T) (j : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    ∃ (y : (barTensor M L).V) (hy : y ∈ barLength M L n) (hw : (barTensor M L).d y = 0),
      (evenMapH F hF ^ j) ((barTensor M L).cls x hz) = (barTensor M L).cls y hw ∧
      (evenMapH T hT ^ j)
          ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz)) =
        (barLayer M L n).cls (barLayerProj M L n y) (barLayerProj_closed M L n hy hw) := by
  induction j with
  | zero => exact ⟨x, hx, hz, by rw [pow_zero, one_apply_eq_self],
      by rw [pow_zero, one_apply_eq_self]⟩
  | succ j ih =>
    obtain ⟨y, hy, hw, ht, hl'⟩ := ih
    refine ⟨F y, hl n y hy, evenEnds_map_closed hF hw, ?_, ?_⟩
    · rw [pow_succ', mul_apply_eq_comp, ht, evenMapH_cls]
    · rw [pow_succ', mul_apply_eq_comp, hl', evenMapH_cls]
      exact cls_congr _ _ _ ((LinearMap.congr_fun htop _).symm.trans
        (barLayerProj_mapLinear M L F hl n hy).symm)

/-- **Descent on the bar length** (X 6947–6949): "Every class comes from a finite skeleton.
Some power of `s` lowers its filtration, so after finitely many such decreases it vanishes."
An even operator on `M ⊗ᴸ L` that preserves the bar length and is locally nilpotent on the
cohomology of every layer is locally nilpotent on cohomology. -/
theorem evenMapH_locallyNilpotent_of_layers {F : Module.End k (barTensor M L).V}
    (hF : F ∈ evenEnds (barTensor M L)) (hl : PreservesLengthLinear M L F)
    {T : ∀ n, Module.End k (barLayer M L n).V} (hT : ∀ n, T n ∈ evenEnds (barLayer M L n))
    (htop : ∀ n, barTopLinear M L F n = T n)
    (hlayers : ∀ n (ξ : (barLayer M L n).H), ∃ j : ℕ, (evenMapH (T n) (hT n) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j : ℕ, (evenMapH F hF ^ j) ξ = 0 := by
  have lowers (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
      ∃ j : ℕ, (evenMapH F hF ^ j) ξ ∈ barLengthBelowH M L n := by
    obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
    obtain ⟨j, hj⟩ := hlayers n
      ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz))
    obtain ⟨y, hy, hw, ht, hl'⟩ := bar_iterated_even M L hF hl n (hT n) (htop n) j hx hz
    exact ⟨j, ht.symm ▸ barClass_mem_below_of_top_zero M L n hy hw (hl'.symm.trans hj)⟩
  suffices ∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n →
      ∃ j : ℕ, (evenMapH F hF ^ j) ξ = 0 by
    intro ξ
    obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
    exact this n ξ hn
  intro n
  induction n with
  | zero =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers 0 ξ hξ
    exact ⟨j, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hj⟩
  | succ n ih =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers (n + 1) ξ hξ
    rw [barLengthBelowH_succ] at hj
    obtain ⟨i, hi⟩ := ih _ hj
    exact ⟨i + j, by simpa only [pow_add, mul_apply_eq_comp] using hi⟩

variable {L} (g : ∀ c, Module.End k (L.obj c).V)

/-- The operator induced on the bar construction preserves the bar length. -/
theorem barMapV_preservesLength : PreservesLengthLinear M L (barMapV false M g) :=
  fun n _ hx => barLength_le M L n ((barLength M L n).comap (barMapV false M g))
    (fun s hs y => by
      rw [Submodule.mem_comap, barMapV_incl]
      exact barLayerIncl_mem_length M L hs _) hx

/-- Its component on the layer of length `n` is the operator induced on that layer. -/
theorem barTopLinear_barMapV (n : ℕ) :
    barTopLinear M L (barMapV false M g) n = mapLayer false M g n :=
  LinearMap.ext fun x => by
    rw [barTopLinear, LinearMap.comp_apply, LinearMap.comp_apply, barMapV_incl,
      barLayerProj_incl]

end Descent

section Bar

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) {L : C.LeftModule}
  {g : ∀ c, Module.End k (L.obj c).V}

/-- The operator induced on `M ⊗ᴸ L` by a family of even operators commuting with the
action is even. -/
theorem barMapV_mem_evenEnds (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x)) :
    (barMapV false M g : Module.End k (barTensor M L).V) ∈ evenEnds (barTensor M L) := by
  refine mem_evenEnds (fun x => ?_) (fun x => ?_)
  · have h := barMapV_d false M g (fun _ => 0) hact
      (fun c x => by
        rw [sg_false, one_smul, evenEnds_d (hg c), sub_self]
        rfl) x
    rw [sg_false, one_smul, barMapV_zero, sub_eq_zero] at h
    exact h.symm
  · have e : (barMapV false M g : Module.End k (barTensor M L).V) ∘ₗ (barTensor M L).sgn =
        (barTensor M L).sgn ∘ₗ barMapV false M g := barTensor_ext fun s y => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, BarEndpoint.barTensor_sgn_layerIncl,
        barMapV_incl, barMapV_incl, BarEndpoint.barTensor_sgn_layerIncl,
        evenEnds_sgn (mapLayer_mem_evenEnds M hg s)]
    exact LinearMap.congr_fun e x

/-- **Local nilpotence on the bar construction** (X 6945–6949). A family of even operators
`g c` on a left module `L`, commuting with the action and locally nilpotent on every
`H(L c)`, induces a locally nilpotent operator on `H(M ⊗ᴸ L)`, for every right module `M`
over a field. -/
theorem barMapV_locallyNilpotent (hg : ∀ c, g c ∈ evenEnds (L.obj c))
    (hact : ∀ a b (f : (C.Hom a b).V) (x : (L.obj a).V),
      g b (L.actL a b f x) = L.actL a b f (g a x))
    (h : ∀ c (ξ : (L.obj c).H), ∃ n : ℕ, (evenMapH (g c) (hg c) ^ n) ξ = 0) :
    ∀ ξ : (barTensor M L).H,
      ∃ n : ℕ, (evenMapH _ (barMapV_mem_evenEnds M hg hact) ^ n) ξ = 0 :=
  evenMapH_locallyNilpotent_of_layers M L (barMapV_mem_evenEnds M hg hact)
    (barMapV_preservesLength M g) (fun n => mapLayer_mem_evenEnds M hg n)
    (fun n => barTopLinear_barMapV M g n) (fun n => mapLayer_locallyNilpotent M hg h n)

end Bar

end DGCat

end ExoticS4
