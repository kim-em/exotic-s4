/-
Paper X, Sections 11.2–11.6 & Theorems 11.1 / 13.1: conditional assembly of `Lemma11_4Assembly`,
`QuantumSorting`, and `ThroughStateCharacter` into `CrossingStep`, `TubeReduction`,
`SupportInputs`, `PageEstimateData`, and Theorem X:13.1 (`scalFin_injective`) given
`CubeSupportInputs`.
-/
import ExoticS4.Paper.Heart.Lemma11_4Assembly
import ExoticS4.Paper.Heart.PageInputs

/-!
# Conditional assembly of the page support induction and Theorems X:11.1 & X:13.1

This module connects the Lemma X:11.4 machinery (`Heart/Lemma11_4Assembly.lean`,
`Heart/QuantumSorting.lean`, `Heart/ThroughStateCharacter.lean`) to the page-support induction
(`PageEstimate/SupportDerivation.lean`), the relative page estimate (`Heart/PageInputs.lean`),
and Theorem X:13.1 (`Paper/Page.lean`), conditional on `CubeSupportInputs`:

1. **Simple-source bottom-layer nonvanishing (`ExoticS4.DGCat`)**:
   * `SimpleLabels.socle_injective_of_unit_ne_zero`: for a simple source `Y = L ν`, `δ = 0`-
     injectivity of a socle map `yoneda (L ν) → B` at all simples reduces to nonvanishing on
     the identity class of `L ν`.
   * `BottomLayer.proj_cls_ne_zero`: for any `BottomLayer L (L ν) X q` with `CohGE 0` on `X`,
     the composite map `D.proj : Hom X (L ν)` has nonzero cohomology class.
   * `BottomLayer.ofSimpleSocle`, `SurgeryCubeFiltration.bottomLayerOfSimpleSocle`: build
     `BottomLayer L (L ν) X q` given a filtration or `SurgeryCubeFiltration`, `SimpleLabels`,
     `QuantumSemiorthogonal`, and a socle map nonvanishing on `id (L ν)`.

2. **Conditional `CrossingStep` constructors (Section X:11.6, field `large`)**:
   * `SwitchedSurgeryCube`, `SwitchedStateCube.toSwitchedSurgeryCube`: general-`r` switched-cube
     filtration for the fiber of the negative-stack projection, generalizing `SwitchedStateCube`.
   * `CrossingStep.ofSurgeryCube`: builds `CrossingStep` given a general-`r`
     `SurgeryCubeFiltration`, a `SwitchedSurgeryCube`, `QuantumSemiorthogonal`, and a
     `δ = 0`-injective socle map into the extracted quantum layer.
   * `CrossingStep.ofThroughStateAndSwitchedCube`: `r = 4`, `W_top = 8`, `gammaStackCube`
     specialization given `ThroughStateCube`, `SwitchedStateCube`, and a socle map, with
     corollaries `CrossingStep.transfer_ofSurgeryCube` and
     `CrossingStep.transfer_ofThroughStateAndSwitchedCube`.
   * `CubeCrossingStep`: bundled general-`r` cube-driven crossing step with `.toCrossingStep`,
     `.ofThroughStateAndSwitchedCube`, and `.transfer`.

3. **Conditional `TubeReduction` and `TubeClosure` constructors (Lemma X:11.5, X 7113–7135)**:
   * `TubeReduction.ofSimpleFiltration`, `TubeReduction.ofSurgeryCube`: derive `proj`,
     `proj_closed`, `proj_deg`, `proj_ne` (and `powerFactors`, `power_filtration`, `factor_small`)
     given `SimpleLabels`, `QuantumSemiorthogonal`, filtrations/surgery cubes, and socle maps
     from `QuantumSorting` + `Lemma11_4Assembly`, yielding
     `TubeReduction.series_ofSimpleFiltration` and `TubeReduction.series_ofSurgeryCube`.
   * `CubeTubeReduction`, `CubeTubeClosure`: bundled surgery-cube / quantum-layer versions of
     `TubeReduction` and `TubeClosure`, with `.toTubeReduction`, `.toTubeClosure`, and `.series`.

4. **Conditional `CubeSupportInputs` → `SupportInputs` → `IntersectionSupport` → Theorems X:11.1 &
   X:13.1**:
   * `CubePassTable`, `CubePassFamily`, `CubeSupportInputs`: streamlined inputs replacing raw
     `CrossingStep` and `TubeReduction` with `CubeCrossingStep` and `CubeTubeReduction`.
   * `CubeSupportInputs.toSupportInputs`, `CubeSupportInputs.intersectionSupport`,
     `PageTestModel.ofCubeSupportInputs`.
   * `PageEstimateData.testBound_of_cubeSupportInputs`,
     `PageEstimateData.boundZero_of_cubeSupportInputs` (**Theorem X:11.1**),
     `PageEstimateData.localizedBoundZero_of_cubeSupportInputs` (**Theorem X:11.1_f**),
     `PageEstimate.thm_13_1_of_cubeSupportInputs` (**Theorem X:13.1**), and
     `PageEstimate.scalFin_injective_of_cubeSupportInputs`.
-/

noncomputable section

namespace ExoticS4

/-! ### 1. Simple-source bottom-layer nonvanishing -/

namespace DGCat

section SimpleBottomLayer

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- For a simple source `Y = L ν`, a morphism `socle : (P.yoneda (L ν)).Hom B` is injective on
`δ = 0` cohomology at every simple `L μ` as soon as it sends the identity class of `L ν` to a
nonzero class in `B.obj (L ν)`. -/
theorem SimpleLabels.socle_injective_of_unit_ne_zero (S : P.SimpleLabels L) {ν : ι}
    {B : P.LeftModule} (socle : (P.yoneda (L ν)).Hom B)
    (hne : (socle.app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) ≠ 0) :
    ∀ μ, ∀ ξ ∈ (P.Hom (L ν) (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0 := by
  intro μ ξ hξ h0
  by_cases h : ν = μ
  · subst h
    obtain ⟨c, rfl⟩ := S.exists_smul_id ν hξ
    rw [map_smul] at h0
    rcases smul_eq_zero.mp h0 with rfl | hc
    · exact zero_smul k _
    · exact absurd hc hne
  · rw [S.Hδ_zero_eq_bot h, Submodule.mem_bot] at hξ
    exact hξ

/-- For any `BottomLayer L (L ν) X q` of an object `X` with `CohGE 0` at all simples, the
composite projection `D.proj : Hom X (L ν)` has nonzero cohomology class (used to discharge
`TubeReduction.proj_ne` in Lemma X:11.5). -/
theorem BottomLayer.proj_cls_ne_zero (S : P.SimpleLabels L) {ν : ι} {X : P.Obj} {q : ℤ}
    (D : BottomLayer L (L ν) X q) (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0) :
    (P.Hom X (L ν)).cls D.proj D.proj_closed ≠ 0 := by
  intro h0
  have hid_mem : (P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν)) ∈
      (P.Hom (L ν) (L ν)).Hδ 0 :=
    (P.Hom (L ν) (L ν)).Hdeg_le_Hδ (zero_add 0)
      ((P.Hom (L ν) (L ν)).cls_mem_Hdeg (P.id_closed (L ν)) (P.id_deg (L ν)))
  have hmap : (((P.yoneda X).ofElement (L ν) D.proj D.proj_closed D.proj_deg).app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) = 0 := by
    rw [GComplex.Hom.mapH_cls]
    exact (GComplex.cls_congr _ _ _ ((P.yoneda X).id_actL (L ν) D.proj)).trans h0
  exact S.id_ne_zero ν (D.proj_injective S hX ν _ hid_mem hmap)

/-- `BottomLayer L (L ν) X q` constructed given `SimpleLabels`, `QuantumSemiorthogonal`, an
unsorted `SimpleFiltration` of `X` with `q ≤ t.2.2`, and a socle map
`P.yoneda (L ν) → F.quantumLayer Q q` nonzero on the identity class of `L ν`. -/
def BottomLayer.ofSimpleSocle (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    {ν : ι} {X : P.Obj} {l : Multiset (ShiftLabel ι)} {e q : ℤ}
    (F : SimpleFiltration L false l e (P.yoneda X)) (hmin : ∀ t ∈ l, q ≤ t.2.2)
    (socle : (P.yoneda (L ν)).Hom (F.quantumLayer Q q))
    (hne : (socle.app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) ≠ 0) :
    BottomLayer L (L ν) X q :=
  BottomLayer.ofFiltration Q F hmin socle (S.socle_injective_of_unit_ne_zero socle hne)

/-- `BottomLayer L (L ν) X b₀` constructed given a `SurgeryCubeFiltration` of `X`, `SimpleLabels`,
`QuantumSemiorthogonal`, and a socle map `P.yoneda (L ν) → C.quantumLayer Q` nonzero on the
identity class of `L ν`. -/
def SurgeryCubeFiltration.bottomLayerOfSimpleSocle {E : Type} [Fintype E] [DecidableEq E]
    {r : ℕ} {cube : ThroughStateCharacter.ThroughSurgeryCube r E} {X : P.Obj}
    {T : Multiset (ShiftLabel ι)} {b₀ : ℤ} {W_top : ℕ}
    (C : SurgeryCubeFiltration cube L X T b₀ W_top) (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {ν : ι}
    (socle : (P.yoneda (L ν)).Hom (C.quantumLayer Q))
    (hne : (socle.app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) ≠ 0) :
    BottomLayer L (L ν) X b₀ :=
  C.bottomLayer Q socle (S.socle_injective_of_unit_ne_zero socle hne)

/-- The composite projection obtained from `SurgeryCubeFiltration.bottomLayerOfSimpleSocle` has
nonzero cohomology class whenever `X` has `CohGE 0` at every simple. -/
theorem SurgeryCubeFiltration.proj_cls_ne_zero {E : Type} [Fintype E] [DecidableEq E]
    {r : ℕ} {cube : ThroughStateCharacter.ThroughSurgeryCube r E} {X : P.Obj}
    {T : Multiset (ShiftLabel ι)} {b₀ : ℤ} {W_top : ℕ}
    (C : SurgeryCubeFiltration cube L X T b₀ W_top) (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {ν : ι} (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda (L ν)).Hom (C.quantumLayer Q))
    (hne : (socle.app (L ν)).mapH
      ((P.Hom (L ν) (L ν)).cls (P.id (L ν)) (P.id_closed (L ν))) ≠ 0) :
    let D := C.bottomLayerOfSimpleSocle S Q socle hne
    (P.Hom X (L ν)).cls D.proj D.proj_closed ≠ 0 :=
  (C.bottomLayerOfSimpleSocle S Q socle hne).proj_cls_ne_zero S hX

end SimpleBottomLayer

end DGCat

/-! ### 2. Conditional `CrossingStep` constructors (Section X:11.6, field `large`) -/

namespace PageCalculation

open DGCat ExoticS4.PageTrace.ThroughState ExoticS4.ThroughStateCharacter

section SwitchedSurgeryCube

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageTestGeometry R pt} {Tmod : R.RightModule}

/-- **General-`r` switched-state cube filtration** for the fiber `M` of the projection of a
negative stack to its full through object (X 7064–7068, 7565–7567), generalizing
`SwitchedStateCube` from `r = 4` (`List.range 256`, `W_top = 8`) to an arbitrary index type `σ`
of switched states whose widths are strictly below `W_top`. -/
structure SwitchedSurgeryCube {P : DGCat k} {ι : Type} (σ : Type) (L : ι → P.Obj)
    (M : P.LeftModule) (W_top : ℕ) where
  /-- The list of switched states indexing the filtration of `M`. -/
  states : List σ
  /-- The shifted simples filtering each switched state. -/
  fac : σ → Multiset (ShiftLabel ι)
  /-- Width of each simple label (minimal intersection with the node on the page). -/
  w : ι → ℕ
  /-- Width of each switched state after discarding contractibles. -/
  stateWidth : σ → ℕ
  /-- The fiber `M` is filtered by the switched states, in any order. -/
  filtration : StagedFiltration L (states.map fac) M
  /-- Filtering powers by simples cannot increase width (X 7062–7063). -/
  fac_width : ∀ s ∈ states, ∀ x ∈ fac s, w x.1 ≤ stateWidth s
  /-- Every switched state has strictly smaller width than `W_top` (X 6977–6978). -/
  switched_width_lt : ∀ s ∈ states, stateWidth s < W_top

/-- Every simple factor of a `SwitchedSurgeryCube` has width strictly below `W_top`. -/
theorem SwitchedSurgeryCube.factor_width_lt {P : DGCat k} {ι σ : Type} {L : ι → P.Obj}
    {M : P.LeftModule} {W_top : ℕ} (c : SwitchedSurgeryCube σ L M W_top)
    {x : ShiftLabel ι} (hx : x ∈ (c.states.map c.fac).sum) : c.w x.1 < W_top := by
  obtain ⟨m, hm, hxm⟩ := StagedFiltration.exists_mem_of_mem_sum hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  exact (c.fac_width s hs x hxm).trans_lt (c.switched_width_lt s hs)

/-- Negative-fiber filtration and smaller-intersection bound given a `SwitchedSurgeryCube` and
smaller-width `Series` hypotheses `small`. -/
theorem SwitchedSurgeryCube.negFactors {P : DGCat k} {ι σ : Type} {L : ι → P.Obj}
    {M : P.LeftModule} {W_top : ℕ} (c : SwitchedSurgeryCube σ L M W_top)
    {place : P.DGFunctor G.C} {l : G.Label}
    (small : ∀ μ, c.w μ < W_top →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    ∃ (negFactors : Multiset (ShiftLabel ι)) (e : ℤ), SimpleFiltration L false negFactors e M ∧
      ∀ x ∈ negFactors,
        Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L x.1))) :=
  ⟨(c.states.map c.fac).sum, 0, c.filtration.simpleFiltration 0,
    fun _ hx => small _ (c.factor_width_lt hx)⟩

/-- Converting an `r = 4` `SwitchedStateCube` (`255` switched states of `gammaStackCube`,
`W_top = 8`) into a `SwitchedSurgeryCube`. -/
def SwitchedStateCube.toSwitchedSurgeryCube {P : DGCat k} {ι : Type} {L : ι → P.Obj}
    {M : P.LeftModule} (c : SwitchedStateCube L M) : SwitchedSurgeryCube ℕ L M 8 where
  states := (List.range 256).erase 0
  fac := c.fac
  w := c.w
  stateWidth := width
  filtration := c.filtration
  fac_width v hv x hx :=
    have hv' := (List.nodup_range.mem_erase_iff).1 hv
    c.fac_width v hv'.2 hv'.1 x hx
  switched_width_lt v hv :=
    have hv' := (List.nodup_range.mem_erase_iff).1 hv
    width_lt v hv'.2 hv'.1

end SwitchedSurgeryCube

section CrossingConstructors

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageTestGeometry R pt} {Tmod : R.RightModule}

/-- **General-`r` `CrossingStep` constructor** (Section X:11.6, field `large`): given
`Q : P.QuantumSemiorthogonal L`, a `SurgeryCubeFiltration` for the positive stack, a
`SwitchedSurgeryCube` for the fiber of the negative stack projection, and a `δ = 0`-injective
socle map into `posCube.quantumLayer Q`, constructs a `CrossingStep` (`bottom` via
`QuantumSorting` / `Lemma11_4Assembly`, `pos` via `SurgeryCubeFiltration.stackFactors`, and
`negFactors`/`neg_filtration`/`neg_small` via `SwitchedSurgeryCube`). -/
def CrossingStep.ofSurgeryCube {P : DGCat k} {ι γ E σ : Type} [Fintype E] [DecidableEq E]
    {r W_top W_neg : ℕ} {cube : ThroughSurgeryCube r E}
    {L : ι → P.Obj} (Q : P.QuantumSemiorthogonal L) {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (place : P.DGFunctor G.C) (d d' : ℤ) (large : N < d + d')
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : SurgeryCubeFiltration cube L (stack gPos μPos)
      (gFactors.map (internalShift d)) (-d) W_top)
    (socle : (P.yoneda gShift).Hom (posCube.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < W_top →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : SwitchedSurgeryCube σ L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)) W_neg)
    (neg_small : ∀ μ, negCube.w μ < W_neg →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0) :
    CrossingStep G Tmod L stack l target a N where
  place := place
  d := d
  d' := d'
  large := large
  g := g
  gShift := gShift
  shift := shift
  shift_quasiIso := shift_quasiIso
  gFactors := gFactors
  g_filtration := g_filtration
  gPos := gPos
  μPos := μPos
  bottom := posCube.bottomLayer Q socle hsocle
  source := source
  pos := SurgeryCubeFiltration.stackFactors posCube pos_small
  gNeg := gNeg
  μNeg := μNeg
  isotopy := isotopy
  gThr := gThr
  μThr := μThr
  g' := g'
  shift' := shift'
  shift'_quasiIso := shift'_quasiIso
  incl := incl
  incl_closed := incl_closed
  incl_deg := incl_deg
  negFactors := (negCube.states.map negCube.fac).sum
  neg_filtration := ⟨0, negCube.filtration.simpleFiltration 0⟩
  neg_small := fun _ hx => neg_small _ (negCube.factor_width_lt hx)
  tgt := tgt
  through := through

/-- **`r = 4` `CrossingStep` constructor given `ThroughStateCube`, `SwitchedStateCube`,
`QuantumSemiorthogonal`, and a socle map** (`gammaStackCube`, `W_top = 8`): instantiates
`ThroughStateCube.toSurgeryCubeFiltration` and `SwitchedStateCube.toSwitchedSurgeryCube` to
construct `bottom`, `pos`, `negFactors`, `neg_filtration`, and `neg_small`. -/
def CrossingStep.ofThroughStateAndSwitchedCube {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} (Q : P.QuantumSemiorthogonal L) {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (place : P.DGFunctor G.C) (d d' : ℤ) (large : N < d + d')
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : ThroughStateCube L (stack gPos μPos) (gFactors.map (internalShift d)))
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ posCube.fac v,
      -d + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (socle : (P.yoneda gShift).Hom ((posCube.toSurgeryCubeFiltration (-d) hq).quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : SwitchedStateCube L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)))
    (neg_small : ∀ μ, negCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0) :
    CrossingStep G Tmod L stack l target a N :=
  CrossingStep.ofSurgeryCube Q place d d' large g gShift shift shift_quasiIso gFactors
    g_filtration gPos μPos (posCube.toSurgeryCubeFiltration (-d) hq) socle hsocle pos_small
    source gNeg μNeg isotopy gThr μThr g' shift' shift'_quasiIso incl incl_closed incl_deg
    negCube.toSwitchedSurgeryCube neg_small tgt through

/-- **The large-intersection transfer step** (`CrossingStep.transfer`, Section X:11.6) directly
from a general-`r` `SurgeryCubeFiltration` and `SwitchedSurgeryCube`. -/
theorem CrossingStep.transfer_ofSurgeryCube {P : DGCat k} {ι γ E σ : Type}
    [Fintype E] [DecidableEq E] {r W_top W_neg : ℕ} {cube : ThroughSurgeryCube r E}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj}
    (E_stack : P.ExactStacking L stack) (Q : P.QuantumSemiorthogonal L)
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (place : P.DGFunctor G.C) (d d' : ℤ) (large : N < d + d')
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : SurgeryCubeFiltration cube L (stack gPos μPos)
      (gFactors.map (internalShift d)) (-d) W_top)
    (socle : (P.yoneda gShift).Hom (posCube.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < W_top →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : SwitchedSurgeryCube σ L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)) W_neg)
    (neg_small : ∀ μ, negCube.w μ < W_neg →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0)
    (ih : ∀ n M, SmallerFactor G Tmod l n M → (barTensor Tmod M).CohGE n) {h q : ℤ}
    (hn : h + q < 0) (hne : (barTensor Tmod (G.test a.val)).Hdeg h q ≠ ⊥) :
    (barTensor Tmod (G.test tgt.val)).Hdeg (h + d + d') (q - d - d') ≠ ⊥ :=
  (CrossingStep.ofSurgeryCube Q place d d' large g gShift shift shift_quasiIso gFactors
    g_filtration gPos μPos posCube socle hsocle pos_small source gNeg μNeg isotopy gThr μThr g'
    shift' shift'_quasiIso incl incl_closed incl_deg negCube neg_small tgt through).transfer
    E_stack ih hn hne

/-- **The large-intersection transfer step** (`CrossingStep.transfer`, Section X:11.6) directly
from `ThroughStateCube` and `SwitchedStateCube` (`r = 4`, `W_top = 8`, `gammaStackCube`). -/
theorem CrossingStep.transfer_ofThroughStateAndSwitchedCube {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} {stack : γ → ι → P.Obj}
    (E_stack : P.ExactStacking L stack) (Q : P.QuantumSemiorthogonal L)
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (place : P.DGFunctor G.C) (d d' : ℤ) (large : N < d + d')
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : ThroughStateCube L (stack gPos μPos) (gFactors.map (internalShift d)))
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ posCube.fac v,
      -d + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (socle : (P.yoneda gShift).Hom ((posCube.toSurgeryCubeFiltration (-d) hq).quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : SwitchedStateCube L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)))
    (neg_small : ∀ μ, negCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0)
    (ih : ∀ n M, SmallerFactor G Tmod l n M → (barTensor Tmod M).CohGE n) {h q : ℤ}
    (hn : h + q < 0) (hne : (barTensor Tmod (G.test a.val)).Hdeg h q ≠ ⊥) :
    (barTensor Tmod (G.test tgt.val)).Hdeg (h + d + d') (q - d - d') ≠ ⊥ :=
  (CrossingStep.ofThroughStateAndSwitchedCube Q place d d' large g gShift shift shift_quasiIso
    gFactors g_filtration gPos μPos posCube hq socle hsocle pos_small source gNeg μNeg isotopy
    gThr μThr g' shift' shift'_quasiIso incl incl_closed incl_deg negCube neg_small tgt
    through).transfer E_stack ih hn hne

variable (G Tmod) in
/-- **Bundled surgery-cube crossing step** (Section X:11.6, field `large`): replaces the manual
`bottom`, `pos`, `negFactors`, `neg_filtration`, and `neg_small` fields of `CrossingStep` by a
general-`r` `SurgeryCubeFiltration` for the positive stack, a socle map into its extracted bottom
quantum layer, and a `SwitchedSurgeryCube` for the negative-stack fiber. -/
structure CubeCrossingStep {P : DGCat k} {ι γ : Type} (L : ι → P.Obj)
    (Q : P.QuantumSemiorthogonal L) (stack : γ → ι → P.Obj)
    (l target : G.Label) (a : l.Relift) (N : ℤ) where
  /-- The placement of the page in the mapping torus. -/
  place : P.DGFunctor G.C
  /-- Half the number of crossings of the positive stack. -/
  d : ℤ
  /-- Half the number of crossings of the negative stack. -/
  d' : ℤ
  /-- `d + d'` exceeds the threshold `N`. -/
  large : N < d + d'
  /-- The object `g = L(r) ⊠ P`. -/
  g : P.Obj
  /-- The shifted object `g⟨d, -d⟩`. -/
  gShift : P.Obj
  /-- The shift comparison `g⟨d, -d⟩ → gShift`. -/
  shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift)
  /-- `shift` is an objectwise quasi-isomorphism. -/
  shift_quasiIso : ∀ c, (shift.app c).QuasiIso
  /-- The simple factors of `g`. -/
  gFactors : Multiset ι
  /-- `g⟨d, -d⟩` is filtered by `(L(r) ⊠ Q)⟨d, -d⟩`. -/
  g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
    (P.yoneda gShift)
  /-- Positive-stack generator index. -/
  gPos : γ
  /-- Positive-stack simple index. -/
  μPos : ι
  /-- Number of parallel through circles of the positive-stack surgery cube. -/
  r : ℕ
  /-- Crossing index type of the positive-stack surgery cube. -/
  E : Type
  /-- Finiteness of the crossing index type. -/
  instFintypeE : Fintype E
  /-- Decidable equality on the crossing index type. -/
  instDecidableEqE : DecidableEq E
  /-- Underlying `ThroughSurgeryCube` for the positive stack. -/
  cube : @ThroughSurgeryCube r E instFintypeE instDecidableEqE
  /-- Top width of the positive-stack surgery cube. -/
  topWidth : ℕ
  /-- Cube-of-resolutions filtration of the positive stack. -/
  posCube : @SurgeryCubeFiltration k _ P ι E instFintypeE instDecidableEqE r cube L
    (stack gPos μPos) (gFactors.map (internalShift d)) (-d) topWidth
  /-- Inclusion of `g⟨d, -d⟩` into the extracted bottom quantum layer. -/
  socle : (P.yoneda gShift).Hom (@SurgeryCubeFiltration.quantumLayer k _ P ι L E instFintypeE
    instDecidableEqE r cube (stack gPos μPos) (gFactors.map (internalShift d)) (-d) topWidth
    posCube Q)
  /-- `δ = 0`-injectivity of the socle inclusion into the bottom quantum layer. -/
  hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0
  /-- Placements of smaller-width simples of the positive stack are built from smaller
  intersections. -/
  pos_small : ∀ μ, posCube.w μ < topWidth →
    Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))
  /-- Unshifted comparison of `a` with the placement of `g`. -/
  source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0
  /-- Negative-stack generator index. -/
  gNeg : γ
  /-- Negative-stack simple index. -/
  μNeg : ι
  /-- Isotopy between the placements of the positive and negative stacks. -/
  isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
    (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0
  /-- Full through-object generator index. -/
  gThr : γ
  /-- Full through-object simple index. -/
  μThr : ι
  /-- Unshifted target through object `g'`. -/
  g' : P.Obj
  /-- The shift comparison `g'⟨-d', d'⟩ → stack gThr μThr`. -/
  shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr))
  /-- `shift'` is an objectwise quasi-isomorphism. -/
  shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso
  /-- Projection of the negative stack to its full through object, reflected. -/
  incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V
  /-- `incl` is closed. -/
  incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0
  /-- `incl` has bidegree `(0, 0)`. -/
  incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0
  /-- Index type of switched states of the negative stack. -/
  σ : Type
  /-- Top width bound for the negative switched cube. -/
  negWidth : ℕ
  /-- Switched-state cube filtration of the fiber of `incl`. -/
  negCube : SwitchedSurgeryCube σ L
    (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
      incl incl_closed incl_deg)) negWidth
  /-- Placements of smaller-width simples of the negative fiber are built from smaller
  intersections. -/
  neg_small : ∀ μ, negCube.w μ < negWidth →
    Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))
  /-- Lift of the fixed target label. -/
  tgt : target.Relift
  /-- Unshifted comparison of the placement of `g'` with `tgt`. -/
  through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0

/-- Converting a `CubeCrossingStep` into a `CrossingStep`. -/
def CubeCrossingStep.toCrossingStep {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {Q : P.QuantumSemiorthogonal L} {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (c : CubeCrossingStep G Tmod L Q stack l target a N) :
    CrossingStep G Tmod L stack l target a N := by
  letI := c.instFintypeE
  letI := c.instDecidableEqE
  exact CrossingStep.ofSurgeryCube Q c.place c.d c.d' c.large c.g c.gShift c.shift
    c.shift_quasiIso c.gFactors c.g_filtration c.gPos c.μPos c.posCube c.socle c.hsocle
    c.pos_small c.source c.gNeg c.μNeg c.isotopy c.gThr c.μThr c.g' c.shift' c.shift'_quasiIso
    c.incl c.incl_closed c.incl_deg c.negCube c.neg_small c.tgt c.through

/-- Constructing a `CubeCrossingStep` directly from `ThroughStateCube` and `SwitchedStateCube`
(`r = 4`, `W_top = 8`, `gammaStackCube`). -/
def CubeCrossingStep.ofThroughStateAndSwitchedCube {P : DGCat k} {ι γ : Type}
    {L : ι → P.Obj} (Q : P.QuantumSemiorthogonal L) {stack : γ → ι → P.Obj}
    {l target : G.Label} {a : l.Relift} {N : ℤ}
    (place : P.DGFunctor G.C) (d d' : ℤ) (large : N < d + d')
    (g gShift : P.Obj)
    (shift : ((P.yoneda g).bishift d (-d)).Hom (P.yoneda gShift))
    (shift_quasiIso : ∀ c, (shift.app c).QuasiIso)
    (gFactors : Multiset ι)
    (g_filtration : ∃ e, SimpleFiltration L false (gFactors.map (internalShift d)) e
      (P.yoneda gShift))
    (gPos : γ) (μPos : ι)
    (posCube : ThroughStateCube L (stack gPos μPos) (gFactors.map (internalShift d)))
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ posCube.fac v,
      -d + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (socle : (P.yoneda gShift).Hom ((posCube.toSurgeryCubeFiltration (-d) hq).quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom gShift (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (pos_small : ∀ μ, posCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (source : TestedShift Tmod (G.test a.val) (vacuumHom G.vacuum (place.obj g)) 0 0)
    (gNeg : γ) (μNeg : ι)
    (isotopy : TestedShift Tmod (vacuumHom G.vacuum (place.obj (stack gPos μPos)))
      (vacuumHom G.vacuum (place.obj (stack gNeg μNeg))) 0 0)
    (gThr : γ) (μThr : ι) (g' : P.Obj)
    (shift' : ((P.yoneda g').bishift (-d') d').Hom (P.yoneda (stack gThr μThr)))
    (shift'_quasiIso : ∀ c, (shift'.app c).QuasiIso)
    (incl : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).V)
    (incl_closed : (P.Hom (stack gThr μThr) (stack gNeg μNeg)).d incl = 0)
    (incl_deg : incl ∈ (P.Hom (stack gThr μThr) (stack gNeg μNeg)).deg 0 0)
    (negCube : SwitchedStateCube L
      (LeftModule.cone ((P.yoneda (stack gThr μThr)).ofElement (stack gNeg μNeg)
        incl incl_closed incl_deg)))
    (neg_small : ∀ μ, negCube.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ))))
    (tgt : target.Relift)
    (through : TestedShift Tmod (vacuumHom G.vacuum (place.obj g')) (G.test tgt.val) 0 0) :
    CubeCrossingStep G Tmod L Q stack l target a N where
  place := place
  d := d
  d' := d'
  large := large
  g := g
  gShift := gShift
  shift := shift
  shift_quasiIso := shift_quasiIso
  gFactors := gFactors
  g_filtration := g_filtration
  gPos := gPos
  μPos := μPos
  r := 4
  E := Fin 8
  instFintypeE := inferInstance
  instDecidableEqE := inferInstance
  cube := gammaStackCube
  topWidth := 8
  posCube := posCube.toSurgeryCubeFiltration (-d) hq
  socle := socle
  hsocle := hsocle
  pos_small := pos_small
  source := source
  gNeg := gNeg
  μNeg := μNeg
  isotopy := isotopy
  gThr := gThr
  μThr := μThr
  g' := g'
  shift' := shift'
  shift'_quasiIso := shift'_quasiIso
  incl := incl
  incl_closed := incl_closed
  incl_deg := incl_deg
  σ := ℕ
  negWidth := 8
  negCube := negCube.toSwitchedSurgeryCube
  neg_small := neg_small
  tgt := tgt
  through := through

/-- **The large-intersection transfer step** for a `CubeCrossingStep`. -/
theorem CubeCrossingStep.transfer {P : DGCat k} {ι γ : Type} {L : ι → P.Obj}
    {Q : P.QuantumSemiorthogonal L} {stack : γ → ι → P.Obj}
    (E : P.ExactStacking L stack) {l target : G.Label} {a : l.Relift} {N : ℤ}
    (c : CubeCrossingStep G Tmod L Q stack l target a N)
    (ih : ∀ n M, SmallerFactor G Tmod l n M → (barTensor Tmod M).CohGE n) {h q : ℤ}
    (hn : h + q < 0) (hne : (barTensor Tmod (G.test a.val)).Hdeg h q ≠ ⊥) :
    (barTensor Tmod (G.test c.tgt.val)).Hdeg (h + c.d + c.d') (q - c.d - c.d') ≠ ⊥ :=
  c.toCrossingStep.transfer E ih hn hne

end CrossingConstructors

/-! ### 3. Conditional `TubeReduction` and `TubeClosure` constructors (Lemma X:11.5) -/

section TubeConstructors

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageTestGeometry R pt} {Tmod : R.RightModule}

/-- **`TubeReduction` constructor given unsorted `SimpleFiltration`s** (Lemma X:11.5,
X 7113–7135): given `SimpleLabels`, `QuantumSemiorthogonal`, unsorted `SimpleFiltration`s, and
bottom-layer socle maps nonvanishing on `id (L (n + 2))`, derives `proj`, `proj_closed`,
`proj_deg`, and `proj_ne` via `BottomLayer.ofSimpleSocle` and `BottomLayer.proj_cls_ne_zero`. -/
def TubeReduction.ofSimpleFiltration {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (Q : A.QuantumSemiorthogonal L)
    (simple : ℕ → ι) (power : ℕ → A.Obj)
    (power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0)
    (start_zero : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 0)))))
    (start_one : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 1)))))
    (power_series : ∀ n,
      (∀ m ≤ n, Series (ShiftedBase Tmod base) 0
        (vacuumHom G.vacuum (place.obj (L (simple m))))) →
        Series (ShiftedBase Tmod base) 1 (vacuumHom G.vacuum (place.obj (power n))))
    (powerFactors : ℕ → Multiset (ShiftLabel ι))
    (e qmin : ℕ → ℤ)
    (F : ∀ n, SimpleFiltration L false
      ((simple (n + 2), 0, 0) ::ₘ powerFactors n) (e n) (A.yoneda (power n)))
    (hmin : ∀ n, ∀ t ∈ (simple (n + 2), 0, 0) ::ₘ powerFactors n, qmin n ≤ t.2.2)
    (socle : ∀ n, (A.yoneda (L (simple (n + 2)))).Hom ((F n).quantumLayer Q (qmin n)))
    (hsocle : ∀ n, ((socle n).app (L (simple (n + 2)))).mapH
      ((A.Hom (L (simple (n + 2))) (L (simple (n + 2)))).cls
        (A.id (L (simple (n + 2)))) (A.id_closed (L (simple (n + 2))))) ≠ 0)
    (factor_small : ∀ n, ∀ x ∈ powerFactors n,
      x.1 ≠ simple (n + 2) ∧ ∃ m ≤ n, x.1 = simple m) :
    TubeReduction G Tmod place L base where
  simple := simple
  power := power
  power_bound := power_bound
  proj n := (BottomLayer.ofSimpleSocle S Q (F n) (hmin n) (socle n) (hsocle n)).proj
  proj_closed n := (BottomLayer.ofSimpleSocle S Q (F n) (hmin n) (socle n) (hsocle n)).proj_closed
  proj_deg n := (BottomLayer.ofSimpleSocle S Q (F n) (hmin n) (socle n) (hsocle n)).proj_deg
  proj_ne n :=
    (BottomLayer.ofSimpleSocle S Q (F n) (hmin n) (socle n) (hsocle n)).proj_cls_ne_zero S
      (power_bound n)
  start_zero := start_zero
  start_one := start_one
  power_series := power_series
  powerFactors := powerFactors
  power_filtration n := ⟨e n, F n⟩
  factor_small := factor_small

/-- **Lemma X:11.5 (`TubeReduction.series`) directly from unsorted `SimpleFiltration`s** and
bottom-layer socle maps. -/
theorem TubeReduction.series_ofSimpleFiltration {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (Q : A.QuantumSemiorthogonal L)
    (simple : ℕ → ι) (power : ℕ → A.Obj)
    (power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0)
    (start_zero : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 0)))))
    (start_one : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 1)))))
    (power_series : ∀ n,
      (∀ m ≤ n, Series (ShiftedBase Tmod base) 0
        (vacuumHom G.vacuum (place.obj (L (simple m))))) →
        Series (ShiftedBase Tmod base) 1 (vacuumHom G.vacuum (place.obj (power n))))
    (powerFactors : ℕ → Multiset (ShiftLabel ι))
    (e qmin : ℕ → ℤ)
    (F : ∀ n, SimpleFiltration L false
      ((simple (n + 2), 0, 0) ::ₘ powerFactors n) (e n) (A.yoneda (power n)))
    (hmin : ∀ n, ∀ t ∈ (simple (n + 2), 0, 0) ::ₘ powerFactors n, qmin n ≤ t.2.2)
    (socle : ∀ n, (A.yoneda (L (simple (n + 2)))).Hom ((F n).quantumLayer Q (qmin n)))
    (hsocle : ∀ n, ((socle n).app (L (simple (n + 2)))).mapH
      ((A.Hom (L (simple (n + 2))) (L (simple (n + 2)))).cls
        (A.id (L (simple (n + 2)))) (A.id_closed (L (simple (n + 2))))) ≠ 0)
    (factor_small : ∀ n, ∀ x ∈ powerFactors n,
      x.1 ≠ simple (n + 2) ∧ ∃ m ≤ n, x.1 = simple m) (n : ℕ) :
    Series (ShiftedBase Tmod base) 0 (vacuumHom G.vacuum (place.obj (L (simple n)))) :=
  (TubeReduction.ofSimpleFiltration S Q simple power power_bound start_zero start_one power_series
    powerFactors e qmin F hmin socle hsocle factor_small).series S n

/-- **`TubeReduction` constructor given `SurgeryCubeFiltration`s** (Lemma X:11.5, X 7113–7135):
given `SimpleLabels`, `QuantumSemiorthogonal`, tube surgery-cube filtrations, and bottom-layer
socle maps, derives `proj`, `proj_closed`, `proj_deg`, `proj_ne`, `powerFactors`,
`power_filtration`, and `factor_small`. -/
def TubeReduction.ofSurgeryCube {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (Q : A.QuantumSemiorthogonal L)
    (simple : ℕ → ι) (power : ℕ → A.Obj)
    (power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0)
    (start_zero : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 0)))))
    (start_one : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 1)))))
    (power_series : ∀ n,
      (∀ m ≤ n, Series (ShiftedBase Tmod base) 0
        (vacuumHom G.vacuum (place.obj (L (simple m))))) →
        Series (ShiftedBase Tmod base) 1 (vacuumHom G.vacuum (place.obj (power n))))
    {r : ℕ → ℕ} {E : ℕ → Type} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    {cube : ∀ n, ThroughSurgeryCube (r n) (E n)} {b₀ : ℕ → ℤ} {W_top : ℕ → ℕ}
    (C : ∀ n, SurgeryCubeFiltration (cube n) L (power n) {(simple (n + 2), 0, 0)} (b₀ n) (W_top n))
    (socle : ∀ n, (A.yoneda (L (simple (n + 2)))).Hom ((C n).quantumLayer Q))
    (hsocle : ∀ n, ((socle n).app (L (simple (n + 2)))).mapH
      ((A.Hom (L (simple (n + 2))) (L (simple (n + 2)))).cls
        (A.id (L (simple (n + 2)))) (A.id_closed (L (simple (n + 2))))) ≠ 0)
    (small_simple : ∀ n μ, (C n).w μ < W_top n → ∃ m ≤ n, μ = simple m) :
    TubeReduction G Tmod place L base where
  simple := simple
  power := power
  power_bound := power_bound
  proj n := ((C n).bottomLayerOfSimpleSocle S Q (socle n) (hsocle n)).proj
  proj_closed n := ((C n).bottomLayerOfSimpleSocle S Q (socle n) (hsocle n)).proj_closed
  proj_deg n := ((C n).bottomLayerOfSimpleSocle S Q (socle n) (hsocle n)).proj_deg
  proj_ne n := (C n).proj_cls_ne_zero S Q (power_bound n) (socle n) (hsocle n)
  start_zero := start_zero
  start_one := start_one
  power_series := power_series
  powerFactors n := (C n).otherFactors
  power_filtration n := ⟨0, by
    simpa only [Multiset.singleton_add] using (C n).simpleFiltration⟩
  factor_small n x hx :=
    ⟨(C n).otherFactors_disjoint x hx (simple (n + 2), 0, 0) (Multiset.mem_singleton_self _),
      small_simple n x.1 ((C n).otherFactors_width x hx)⟩

/-- **Lemma X:11.5 (`TubeReduction.series`) directly from `SurgeryCubeFiltration`s** and
bottom-layer socle maps. -/
theorem TubeReduction.series_ofSurgeryCube {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (Q : A.QuantumSemiorthogonal L)
    (simple : ℕ → ι) (power : ℕ → A.Obj)
    (power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0)
    (start_zero : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 0)))))
    (start_one : Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple 1)))))
    (power_series : ∀ n,
      (∀ m ≤ n, Series (ShiftedBase Tmod base) 0
        (vacuumHom G.vacuum (place.obj (L (simple m))))) →
        Series (ShiftedBase Tmod base) 1 (vacuumHom G.vacuum (place.obj (power n))))
    {r : ℕ → ℕ} {E : ℕ → Type} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    {cube : ∀ n, ThroughSurgeryCube (r n) (E n)} {b₀ : ℕ → ℤ} {W_top : ℕ → ℕ}
    (C : ∀ n, SurgeryCubeFiltration (cube n) L (power n) {(simple (n + 2), 0, 0)} (b₀ n) (W_top n))
    (socle : ∀ n, (A.yoneda (L (simple (n + 2)))).Hom ((C n).quantumLayer Q))
    (hsocle : ∀ n, ((socle n).app (L (simple (n + 2)))).mapH
      ((A.Hom (L (simple (n + 2))) (L (simple (n + 2)))).cls
        (A.id (L (simple (n + 2)))) (A.id_closed (L (simple (n + 2))))) ≠ 0)
    (small_simple : ∀ n μ, (C n).w μ < W_top n → ∃ m ≤ n, μ = simple m) (n : ℕ) :
    Series (ShiftedBase Tmod base) 0 (vacuumHom G.vacuum (place.obj (L (simple n)))) :=
  (TubeReduction.ofSurgeryCube S Q simple power power_bound start_zero start_one power_series C
    socle hsocle small_simple).series S n

variable (G Tmod) in
/-- **Surgery-cube / quantum-layer form of `TubeReduction`** (Lemma X:11.5, X 7113–7135):
replaces the manual `proj`, `proj_closed`, `proj_deg`, `proj_ne`, `powerFactors`,
`power_filtration`, and `factor_small` fields of `TubeReduction` with a family of
`SurgeryCubeFiltration`s and bottom-layer socle maps. -/
structure CubeTubeReduction {A : DGCat k} (place : A.DGFunctor G.C) {ι : Type} (L : ι → A.Obj)
    (Q : A.QuantumSemiorthogonal L) (base : ℤ → R.LeftModule → Prop) where
  /-- The simple `L(n)` of highest weight `n`. -/
  simple : ℕ → ι
  /-- The full power `X(V^{⊗n})⟨-b⟩` surrounded by a regular fiber. -/
  power : ℕ → A.Obj
  /-- Nonnegative perverse lower bound on `power n`. -/
  power_bound : ∀ n μ, (A.Hom (power n) (L μ)).CohGE 0
  /-- Base case `n = 0`. -/
  start_zero : Series (ShiftedBase Tmod base) 0
    (vacuumHom G.vacuum (place.obj (L (simple 0))))
  /-- Base case `n = 1`. -/
  start_one : Series (ShiftedBase Tmod base) 0
    (vacuumHom G.vacuum (place.obj (L (simple 1))))
  /-- Inductive step on the outer regular fiber `power n`. -/
  power_series : ∀ n,
    (∀ m ≤ n, Series (ShiftedBase Tmod base) 0
      (vacuumHom G.vacuum (place.obj (L (simple m))))) →
      Series (ShiftedBase Tmod base) 1 (vacuumHom G.vacuum (place.obj (power n)))
  /-- Number of parallel through circles of the `n`-th tube surgery cube. -/
  r : ℕ → ℕ
  /-- Crossing index type of the `n`-th tube surgery cube. -/
  E : ℕ → Type
  /-- Finiteness of each crossing index type. -/
  instFintypeE : ∀ n, Fintype (E n)
  /-- Decidable equality on each crossing index type. -/
  instDecidableEqE : ∀ n, DecidableEq (E n)
  /-- The `n`-th tube `ThroughSurgeryCube`. -/
  cube : ∀ n, @ThroughSurgeryCube (r n) (E n) (instFintypeE n) (instDecidableEqE n)
  /-- Minimum quantum shift of the `n`-th tube surgery cube. -/
  b₀ : ℕ → ℤ
  /-- Top width of the `n`-th tube surgery cube. -/
  topWidth : ℕ → ℕ
  /-- Surgery-cube filtration of `power n` isolating `L (simple (n + 2))` as top factor. -/
  cubeFiltration : ∀ n, @SurgeryCubeFiltration k _ A ι (E n) (instFintypeE n)
    (instDecidableEqE n) (r n) (cube n) L (power n) {(simple (n + 2), 0, 0)} (b₀ n) (topWidth n)
  /-- Socle inclusion `L (simple (n + 2)) → quantumLayer` in the bottom quantum layer. -/
  socle : ∀ n, (A.yoneda (L (simple (n + 2)))).Hom
    (@SurgeryCubeFiltration.quantumLayer k _ A ι L (E n) (instFintypeE n) (instDecidableEqE n)
      (r n) (cube n) (power n) {(simple (n + 2), 0, 0)} (b₀ n) (topWidth n) (cubeFiltration n) Q)
  /-- Nonvanishing of `socle n` on the identity class of `L (simple (n + 2))`. -/
  hsocle : ∀ n, ((socle n).app (L (simple (n + 2)))).mapH
    ((A.Hom (L (simple (n + 2))) (L (simple (n + 2)))).cls
      (A.id (L (simple (n + 2)))) (A.id_closed (L (simple (n + 2))))) ≠ 0
  /-- Every simple of width strictly below `topWidth n` is `simple m` for some `m ≤ n`. -/
  small_simple : ∀ n μ, (cubeFiltration n).w μ < topWidth n → ∃ m ≤ n, μ = simple m

/-- Converting a `CubeTubeReduction` into a `TubeReduction`. -/
def CubeTubeReduction.toTubeReduction {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {Q : A.QuantumSemiorthogonal L} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (D : CubeTubeReduction G Tmod place L Q base) :
    TubeReduction G Tmod place L base := by
  letI := D.instFintypeE
  letI := D.instDecidableEqE
  exact TubeReduction.ofSurgeryCube S Q D.simple D.power D.power_bound D.start_zero D.start_one
    D.power_series D.cubeFiltration D.socle D.hsocle D.small_simple

/-- **Lemma X:11.5 (`TubeReduction.series`)** for a `CubeTubeReduction`. -/
theorem CubeTubeReduction.series {A : DGCat k} {place : A.DGFunctor G.C} {ι : Type}
    {L : ι → A.Obj} {Q : A.QuantumSemiorthogonal L} {base : ℤ → R.LeftModule → Prop}
    (S : A.SimpleLabels L) (D : CubeTubeReduction G Tmod place L Q base) (n : ℕ) :
    Series (ShiftedBase Tmod base) 0 (vacuumHom G.vacuum (place.obj (L (D.simple n)))) :=
  (D.toTubeReduction S).series S n

variable (G Tmod) in
/-- **Surgery-cube / quantum-layer form of `TubeClosure`**: replaces `TubeReduction` with
`CubeTubeReduction` and records `QuantumSemiorthogonal` for the tube category. -/
structure CubeTubeClosure (base : ℤ → R.LeftModule → Prop) (s : ℤ) (cored : Bool) where
  /-- The category of the tube. -/
  A : DGCat k
  /-- The index of its simples. -/
  ι : Type
  /-- The simples. -/
  L : ι → A.Obj
  /-- Proposition X:7.2(2) for the tube. -/
  simples : A.SimpleLabels L
  /-- Quantum semiorthogonality (negative-`q` vanishing) for the tube. -/
  quantum : A.QuantumSemiorthogonal L
  /-- The placement of the tube. -/
  place : A.DGFunctor G.C
  /-- Surgery-cube Lemma X:11.5 at this placement. -/
  reduction : CubeTubeReduction G Tmod place L quantum
    (fun n M => (cored = true → ∀ m, base m M) ∧ (cored = false → base (n + s) M))
  /-- The width of the closure. -/
  width : ℕ

/-- The test module of a `CubeTubeClosure`. -/
def CubeTubeClosure.term {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : CubeTubeClosure G Tmod base s cored) : R.LeftModule :=
  vacuumHom G.vacuum (c.place.obj (c.L (c.reduction.simple c.width)))

/-- Converting a `CubeTubeClosure` into a `TubeClosure`. -/
def CubeTubeClosure.toTubeClosure {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : CubeTubeClosure G Tmod base s cored) : TubeClosure G Tmod base s cored where
  A := c.A
  ι := c.ι
  L := c.L
  simples := c.simples
  place := c.place
  reduction := c.reduction.toTubeReduction c.simples
  width := c.width

/-- Converting a `CubeTubeClosure` to a `TubeClosure` preserves its test module. -/
theorem CubeTubeClosure.toTubeClosure_term {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : CubeTubeClosure G Tmod base s cored) : c.toTubeClosure.term = c.term := rfl

/-- **Lemma X:11.5 in a row of the table (`TubeClosure.series`)** directly from a
`CubeTubeClosure`. -/
theorem CubeTubeClosure.series {base : ℤ → R.LeftModule → Prop} {s : ℤ} {cored : Bool}
    (c : CubeTubeClosure G Tmod base s cored) {n : ℤ} (hn : cored = true ∨ n ≤ s) :
    Series (ShiftedBase Tmod base) n c.term :=
  c.toTubeClosure.series hn

end TubeConstructors

/-! ### 4. `CubeSupportInputs` → `SupportInputs` → `IntersectionSupport` → `PageTestModel` -/

section CubeSupport

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  (G : PageTestGeometry R pt) (Tmod : R.RightModule)

/-- Cube-driven analogue of `tableBase`: either a base module or a `CubeTubeClosure` in a row of
the table of Section X:11.5. -/
def cubeTableBase (base : ℤ → R.LeftModule → Prop) (s n : ℤ) (M : R.LeftModule) : Prop :=
  base n M ∨ ∃ (r : Closures) (c : CubeTubeClosure G Tmod base (s + r.outside) r.cored),
    c.term = M ∧ (r.cored = true ∨ n ≤ s + r.outside)

/-- Cube-driven analogue of `PassTable`: a map `f : M⟨2, -2⟩ → M'` whose cone is filtered into
`cubeTableBase` terms at level `s - 1`. -/
def CubePassTable (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M M' : R.LeftModule) : Prop :=
  ∃ f : (M.bishift 2 (-2)).Hom M',
    Series (cubeTableBase G Tmod base s) (s - 1) (LeftModule.cone f)

/-- Cube-driven analogue of `PassFamily`: a uniform bounded-above family of modules closed under
`CubePassTable` steps at level `s`. -/
def CubePassFamily (base : ℤ → R.LeftModule → Prop) (s : ℤ) (M : R.LeftModule) : Prop :=
  ∃ (X : Type) (test : X → R.LeftModule) (x₀ : X) (upper : ℤ), test x₀ = M ∧
    (∀ x, (barTensor Tmod (test x)).CohHLE upper) ∧
    ∀ x, ∃ x', CubePassTable G Tmod base s (test x) (test x')

variable {G Tmod}

/-- Every term of `cubeTableBase` is a term of `tableBase`. -/
theorem cubeTableBase.toTableBase {base : ℤ → R.LeftModule → Prop} {s n : ℤ} {M : R.LeftModule}
    (h : cubeTableBase G Tmod base s n M) : tableBase G Tmod base s n M := by
  rcases h with h | ⟨r, c, hterm, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨r, c.toTubeClosure, hterm, hn⟩

/-- Converting a `CubePassTable` into a `PassTable`. -/
theorem CubePassTable.toPassTable {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (P : CubePassTable G Tmod base s M M') : PassTable G Tmod base s M M' := by
  obtain ⟨f, hser⟩ := P
  exact ⟨f, hser.bind fun _ _ hM => Series.base hM.toTableBase⟩

/-- A `CubePassTable` yields a `PassStep` by reducing `CubeTubeClosure`s via Lemma X:11.5. -/
theorem CubePassTable.passStep {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M M' : R.LeftModule}
    (P : CubePassTable G Tmod base s M M') : PassStep (ShiftedBase Tmod base) s M M' :=
  P.toPassTable.passStep

/-- Converting a `CubePassFamily` into a `PassFamily`. -/
theorem CubePassFamily.toPassFamily {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M : R.LeftModule}
    (F : CubePassFamily G Tmod base s M) : PassFamily G Tmod base s M := by
  obtain ⟨X, test, x₀, upper, h0, hup, hstep⟩ := F
  exact ⟨X, test, x₀, upper, h0, hup, fun x =>
    let ⟨x', hx'⟩ := hstep x
    ⟨x', hx'.toPassTable⟩⟩

/-- **The kernel argument for the second pass** directly from a `CubePassFamily`. -/
theorem CubePassFamily.cohGE {base : ℤ → R.LeftModule → Prop} {s : ℤ} {M : R.LeftModule}
    (hb : ∀ n M, base n M → (barTensor Tmod M).CohGE n) (F : CubePassFamily G Tmod base s M) :
    (barTensor Tmod M).CohGE s :=
  F.toPassFamily.cohGE hb

/-- Injecting a `CubePassFamily` into `twoPassBase`. -/
theorem CubePassFamily.toTwoPassBase {elementary : ℤ → R.LeftModule → Prop} {n : ℤ}
    {M : R.LeftModule} (F : CubePassFamily G Tmod elementary n M) :
    twoPassBase G Tmod elementary n M :=
  Or.inr F.toPassFamily

variable (G Tmod) in
/-- **Streamlined cube-driven inputs of Sections X:11.2–11.6**: replaces raw `CrossingStep` and
`TubeReduction` in `SupportInputs` with `CubeCrossingStep` (using `SurgeryCubeFiltration` +
`QuantumSorting` + `SwitchedSurgeryCube`) and `CubePassTable` (using `CubeTubeClosure` /
`CubeTubeReduction`), alongside `UpperInputs` and `PassFamily`. -/
structure CubeSupportInputs where
  /-- The inputs of Lemma X:11.3(2). -/
  upper : UpperInputs G Tmod
  /-- Section X:11.5: cube-driven pass tables (with `CubeTubeClosure` for closures on `Q`, and
  `CubePassFamily.toTwoPassBase` available for second-pass terms). -/
  pass : ∀ l : G.Label, (G.nodeInt l).1 ≤ 2 → (G.nodeInt l).2 ≤ 2 → ∀ a : l.Relift,
    ∃ a' : l.Relift, CubePassTable G Tmod (twoPassBase G Tmod (FreeRetract pt)) 0
      (G.test a.val) (G.test a'.val)
  /-- The category of the four-holed page, reflected. -/
  page : DGCat k
  /-- The index of the simples of the page. -/
  ι : Type
  /-- The index of the planar generators. -/
  γ : Type
  /-- The simples of the page. -/
  simple : ι → page.Obj
  /-- The stacks of a simple by a planar generator. -/
  stack : γ → ι → page.Obj
  /-- Propositions X:7.2(2) and X:7.3 for the page. -/
  heart : page.ExactStacking simple stack
  /-- Quantum semiorthogonality (negative-`q` vanishing) for the page simples. -/
  quantum : page.QuantumSemiorthogonal simple
  /-- The fixed target label of Section X:11.6. -/
  target : ∀ l : G.Label, (2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) → G.Label
  /-- Section X:11.6: surgery-cube crossing comparisons with `d + d'` arbitrarily large. -/
  crossing : ∀ (l : G.Label) (hl : 2 < (G.nodeInt l).1 ∨ 2 < (G.nodeInt l).2) (a : l.Relift)
    (N : ℤ), CubeCrossingStep G Tmod simple quantum stack l (target l hl) a N

/-- Converting `CubeSupportInputs` into `PageCalculation.SupportInputs`. -/
def CubeSupportInputs.toSupportInputs (I : CubeSupportInputs G Tmod) :
    SupportInputs G Tmod where
  upper := I.upper
  pass l h1 h2 a :=
    let ⟨a', ht⟩ := I.pass l h1 h2 a
    ⟨a', ht.toPassTable⟩
  page := I.page
  ι := I.ι
  γ := I.γ
  simple := I.simple
  stack := I.stack
  heart := I.heart
  target := I.target
  crossing l hl a N := (I.crossing l hl a N).toCrossingStep

/-- **The intersection induction of Sections X:11.2–11.6** directly from `CubeSupportInputs`. -/
def CubeSupportInputs.intersectionSupport (I : CubeSupportInputs G Tmod) (hT : Tmod.CohGE 0)
    {n₀ : ℤ} (hup : (Tmod.obj pt).CohHLE n₀) :
    IntersectionSupport G.nodeInt (G.testedSupport Tmod) :=
  I.toSupportInputs.intersectionSupport hT hup

/-- Constructing a `PageTestModel` from `CubeSupportInputs` on all bounded-above truncations. -/
def PageTestModel.ofCubeSupportInputs (hR : R.NonpositiveHomological)
    (inputs : ∀ T : R.RightModule, T.CohGE 0 → ∀ n : ℕ,
      CubeSupportInputs G (T.upperTruncation hR n)) :
    PageTestModel G :=
  PageTestModel.ofSupportInputs hR fun T hT n => (inputs T hT n).toSupportInputs

end CubeSupport

end PageCalculation

/-! ### 5. Conditional assembly into `PageEstimateData`, Theorem X:11.1, and Theorem X:13.1 -/

section EndToEndPageEstimate

variable {k : Type} [Field k] [CharZero k]
  {G : DerivedGluingTheory k} {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
  {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin} {M : PolygonModule S}

namespace PageEstimateData

/-- **Sections X:11.2–11.6 (`TestBound`)** directly from `CubeSupportInputs` via
`PageEstimateData.testBound_of_supportInputs`. -/
theorem testBound_of_cubeSupportInputs (D : PageEstimateData M)
    (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs D.pageGeometry (T.upperTruncation hR n)) :
    D.TestBound :=
  D.testBound_of_supportInputs hR fun T hT n => (inputs T hT n).toSupportInputs

/-- **Theorem X:11.1 (`BoundZero`)** directly from `CubeSupportInputs` via
`testBound_of_cubeSupportInputs` and `boundZero_of_testBound`. -/
theorem boundZero_of_cubeSupportInputs (D : PageEstimateData M)
    (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs D.pageGeometry (T.upperTruncation hR n)) :
    D.BoundZero :=
  D.boundZero_of_testBound (D.testBound_of_cubeSupportInputs hR inputs)

/-- **Theorem X:11.1_f (`LocalizedBoundZero`)** directly from `CubeSupportInputs` via
`boundZero_of_cubeSupportInputs` and `localizedBoundZero_of_boundZero`. -/
theorem localizedBoundZero_of_cubeSupportInputs (D : PageEstimateData M)
    (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs D.pageGeometry (T.upperTruncation hR n)) :
    D.LocalizedBoundZero :=
  D.localizedBoundZero_of_boundZero (D.boundZero_of_cubeSupportInputs hR inputs)

/-- Replace `D.pageTests` by the `PageTestModel` constructed from `CubeSupportInputs`. -/
def withCubeSupportInputs (D : PageEstimateData M)
    (hR : D.R3o.NonpositiveHomological)
    (inputs : ∀ T : D.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs D.pageGeometry (T.upperTruncation hR n)) :
    PageEstimateData M :=
  { D with pageTests := PageCalculation.PageTestModel.ofCubeSupportInputs hR inputs }

end PageEstimateData

namespace PageEstimate

/-- Replace `P.pageTests` by the `PageTestModel` constructed from `CubeSupportInputs`. -/
def withCubeSupportInputs (P : PageEstimate M)
    (hR : P.R3o.NonpositiveHomological)
    (inputs : ∀ T : P.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs P.pageGeometry (T.upperTruncation hR n)) :
    PageEstimate M :=
  { P with pageTests := PageCalculation.PageTestModel.ofCubeSupportInputs hR inputs }

/-- **Theorem X:13.1** derived directly from `LocalizedBoundZero` (without reading `P.pageTests`,
`P.resK`, `P.resCone`, or `P.markedLocalization`). -/
theorem thm_13_1_of_localizedBoundZero (P : PageEstimate M)
    (hloc : P.toPageEstimateData.LocalizedBoundZero) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  DGCat.sector_survival (P.lower.comp P.omit3f) M.Nf M.Kf M.sectors P.ptF M.ptf P.lower_pt
    M.kOf M.kOf_closed M.kOf_deg P.sector_strict
    (fun χ => (M.sectors.proj_surj χ).comp (P.omit3f_surj.comp P.lower_surj))
    (DGCat.LeftModule.HasRelativeBound.restrict_of_strict P.lower P.lower_surj P.lower_strict
      P.omit3f hloc.1)
    (DGCat.LeftModule.cone_ofElement_restrict_of_strict P.lower P.lower_surj P.lower_strict
      P.omit3f M.Kf P.ptF _ _ _ hloc.2)
    P.kO_plus M.thm_10_6_Nf

/-- Conditional **Theorem X:13.1**: given `P : PageEstimate M`, `hR : P.R3o.NonpositiveHomological`,
and `CubeSupportInputs` for every upper truncation of every `CohGE 0` right module `T` (without
using `P.pageTests`). -/
theorem thm_13_1_of_cubeSupportInputs (P : PageEstimate M)
    (hR : P.R3o.NonpositiveHomological)
    (inputs : ∀ T : P.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs P.pageGeometry (T.upperTruncation hR n)) :
    M.Wfin.CohGE 0 ∧
      ∀ ξ ∈ (M.Nf.obj M.ptf).Hδ 0, ((M.sectors.toRight false).app M.ptf).mapH ξ = 0 →
        M.sewKO ξ = 0 → ξ = 0 :=
  P.thm_13_1_of_localizedBoundZero
    (P.toPageEstimateData.localizedBoundZero_of_cubeSupportInputs hR inputs)

/-- Conditional **Theorem X:13.1 (`scalFin_injective`)**: given `P : PageEstimate M`,
`hR : P.R3o.NonpositiveHomological`, and `CubeSupportInputs` for every upper truncation of every
`CohGE 0` right module `T` (without using `P.pageTests`). -/
theorem scalFin_injective_of_cubeSupportInputs (P : PageEstimate M)
    (hR : P.R3o.NonpositiveHomological)
    (inputs : ∀ T : P.R3o.RightModule, T.CohGE 0 → ∀ n : ℕ,
      PageCalculation.CubeSupportInputs P.pageGeometry (T.upperTruncation hR n)) :
    Function.Injective M.scalFin := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := (P.thm_13_1_of_cubeSupportInputs hR inputs).2 (M.scal a) (M.thm_10_6_degree a)
    (M.thm_10_6_positive a) ha
  exact (injective_iff_map_eq_zero M.scal).mp M.thm_10_6_injective a h

end PageEstimate

end EndToEndPageEstimate

end ExoticS4
