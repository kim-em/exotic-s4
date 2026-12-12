/- Assembled algebraic MM6 clip and phase comparison (Bar-Natan Fig. 12; ETW Lemma 4.12). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Movie.R3MixedGroupedEvaluation

/-!
# Algebraic MM6 clip comparison

Assembles the two paths from the common four-crossing word `1+ 2- 1- 2-` (`commonSource`)
to the surviving two-crossing pair `2- 1-` (`survivingPair`):

* `uniformPath`: negative R3 (`negativeStep`) followed by front parallel R2 (`pairEquiv true`).
* `mixedPath`: mixed R3 (`mixedStep`) followed by back parallel R2 (`pairEquiv false`).

Proves:
1. `mixed_blocks`: `ProductBlock` for `mixedStep` in both directions at every spectator state.
2. Three-strand alternating `ThroughTest` (homotopy-invariant and multiplicative under
   composition): both `uniformPath` and `mixedPath` evaluate to `+1` in both directions on
   both alternating pigment choices, forcing the phase `c = 1` in ETW Lemma 4.12.
3. Exact equality of the all-oriented foam blocks `uniformPath.hom.f vSrc vTgt =
   mixedPath.hom.f vSrc vTgt` and `uniformPath.inv.f vTgt vSrc = mixedPath.inv.f vTgt vSrc`
   on all eight three-strand boundary colourings.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM6

open CategoryTheory Equiv ReidemeisterThree ReidemeisterDiagram
open MovieTool MovieTool.R3Input MovieTool.R3Placement
open Movie.MM6 (tripleExterior survivingPair pairBoundary pairDisk pairExterior
  matching_through pairEquiv pair_insert_remove mixedStep negativeStep negative_blocks)
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### 1. Assembled MM6 paths and mixed ProductBlock -/

/-- Common four-crossing source `1+ 2- 1- 2-` in the uniform-R3 cut presentation. -/
abbrev commonSource : Diagram P k (Fin 3) :=
  (tripleExterior false).plug (rightSigned false false false)

/-- Local parallel R2 equivalence inside the three-strand pair disk. -/
def pairDiskEquiv (front : Bool) :
    Cx.HEquiv ((pairDisk (P := P) (k := k) front).plug parallelBigon).complex
      ((pairDisk front).plug r2Strands).complex :=
  (pairDisk front).mapHEquiv FoamCat.RII.Parallel.equiv

private theorem productBlock_ctx_congr {C D : Type}
    {X₁ X₂ Y₁ Y₂ : Diagram P k C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {H₁ H₂ : DiagramContext P k C D} (hH : H₁ = H₂)
    {f₁ : X₁.complex ⟶ Y₁.complex} {f₂ : X₂.complex ⟶ Y₂.complex} (hf : HEq f₁ f₂)
    {i₁ : (H₁.plug X₁).complex.X.ι} {i₂ : (H₂.plug X₂).complex.X.ι} (hi : HEq i₁ i₂)
    {j₁ : (H₁.plug Y₁).complex.X.ι} {j₂ : (H₂.plug Y₂).complex.X.ι} (hj : HEq j₁ j₂)
    (h : ProductBlock ((H₁.map f₁).f i₁ j₁)) :
    ProductBlock ((H₂.map f₂).f i₂ j₂) := by
  subst hX; subst hY; subst hH; subst hf; subst hi; subst hj; exact h

private theorem productBlock_index_eq {C : Type} {K L : Cx (FoamCat P k C)}
    (f : K.X ⟶ L.X) {i i' : K.X.ι} {j j' : L.X.ι}
    (hi : i = i') (hj : j = j') (h : ProductBlock (f i j)) : ProductBlock (f i' j') := by
  subst hi; subst hj; exact h

private theorem mixed_blocks_gen (H : DiagramContext P k (Fin 3) (Fin 3)) (s : Spectators H) :
    let l := vertex (X := leftSigned true false false) H (leftOriented true false false) s
    let r := vertex (X := rightSigned true false false) H (rightOriented true false false) s
    ProductBlock ((H.map (X := leftSigned true false false) (Y := rightSigned true false false)
      (mixedEquiv true false).hom).f l r) ∧
    ProductBlock ((H.map (X := rightSigned true false false) (Y := leftSigned true false false)
      (mixedEquiv true false).inv).f r l) := by
  have h := ExoticS4.Movie.R3Placement.mixed_contextual_blocks (P := P) (k := k) true false H s
  have heq : mixedPrimitive (P := P) (k := k) true false = mixedEquiv true false := by
    dsimp only [mixedPrimitive]
  rw [heq] at h
  exact h

/-- In the mixed four-crossing cut, both directions of `mixedStep` give the product cylinder
at every matching choice of the back crossing resolution. -/
theorem mixed_blocks (s : Spectators (tripleExterior (P := P) (k := k) true)) :
    let H := tripleExterior (P := P) (k := k) true
    let l := vertex (X := leftSigned true false false) H (leftOriented true false false) s
    let r := vertex (X := rightSigned true false false) H (rightOriented true false false) s
    ProductBlock (mixedStep.hom.f l r) ∧ ProductBlock (mixedStep.inv.f r l) := by
  have h := mixed_blocks_gen (P := P) (k := k) (tripleExterior true) s
  exact ⟨productBlock_ctx_congr rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl h.1,
    productBlock_ctx_congr rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl h.2⟩

private theorem negStep_block :
    ProductBlock ((negativeStep (P := P) (k := k)).hom.f
      (true, ((false, false), false)) (true, ((false, false), false))) ∧
    ProductBlock ((negativeStep (P := P) (k := k)).inv.f
      (true, ((false, false), false)) (true, ((false, false), false))) := by
  have h := negative_blocks (P := P) (k := k) (true, ())
  have hr : MovieTool.R3Placement.vertex (X := rightSigned (P := P) (k := k) false false false)
      (tripleExterior false) (rightOriented false false false) (true, ()) =
      (true, ((false, false), false)) := rfl
  have hl : MovieTool.R3Placement.vertex (X := leftSigned (P := P) (k := k) false false false)
      (tripleExterior false) (leftOriented false false false) (true, ()) =
      (true, ((false, false), false)) := rfl
  exact ⟨productBlock_index_eq (negativeStep (P := P) (k := k)).hom.f hr hl h.1,
    productBlock_index_eq (negativeStep (P := P) (k := k)).inv.f hl hr h.2⟩

private theorem mixStep_block :
    ProductBlock ((mixedStep (P := P) (k := k)).hom.f
      (((true, false), false), false) (((false, false), true), false)) ∧
    ProductBlock ((mixedStep (P := P) (k := k)).inv.f
      (((false, false), true), false) (((true, false), false), false)) := by
  have h := mixed_blocks (P := P) (k := k) ((), false)
  have hl : MovieTool.R3Placement.vertex (X := leftSigned (P := P) (k := k) true false false)
      (tripleExterior true) (leftOriented true false false) ((), false) =
      (((true, false), false), false) := rfl
  have hr : MovieTool.R3Placement.vertex (X := rightSigned (P := P) (k := k) true false false)
      (tripleExterior true) (rightOriented true false false) ((), false) =
      (((false, false), true), false) := rfl
  exact ⟨productBlock_index_eq (mixedStep (P := P) (k := k)).hom.f hl hr h.1,
    productBlock_index_eq (mixedStep (P := P) (k := k)).inv.f hr hl h.2⟩

/-- Uniform-R3 path: negative R3 at the back, recut, then front parallel R2 removal. -/
def uniformPath :
    Cx.HEquiv (commonSource (P := P) (k := k)).complex survivingPair.complex :=
  negativeStep.trans
    ((Cx.HEquiv.ofIso midUniformRecut.iso).trans
      ((pairEquiv true).trans (Cx.HEquiv.ofIso (targetRecut true).iso)))

/-- Mixed-R3 path: recut, mixed R3 at the front, recut, then back parallel R2 removal. -/
def mixedPath :
    Cx.HEquiv (commonSource (P := P) (k := k)).complex survivingPair.complex :=
  (Cx.HEquiv.ofIso sourceRecut.iso).trans
    (mixedStep.trans
      ((Cx.HEquiv.ofIso midMixedRecut.iso).trans
        ((pairEquiv false).trans (Cx.HEquiv.ofIso (targetRecut false).iso))))

/-- Full MM6 round trip on the common four-crossing source `1+ 2- 1- 2-`. -/
def sourceLoop :
    Cx.HEquiv (commonSource (P := P) (k := k)).complex commonSource.complex :=
  uniformPath.trans mixedPath.symm

/-- Full MM6 round trip on the surviving two-crossing target `2- 1-`. -/
def targetLoop :
    Cx.HEquiv (survivingPair (P := P) (k := k)).complex survivingPair.complex :=
  uniformPath.symm.trans mixedPath

private theorem sourceRecut_hom_f :
    (sourceRecut (P := P) (k := k)).iso.hom.f =
      (stackAssocRecut (first true) survivingPair (second false)).iso.inv.f ≫
      ((stackLeftCtx (second false)).map
        (stackAssocRecut (first true) (second false) (first false)).iso.inv).f := rfl

private theorem sourceRecut_inv_f :
    (sourceRecut (P := P) (k := k)).iso.inv.f =
      ((stackLeftCtx (second false)).map
        (stackAssocRecut (first true) (second false) (first false)).iso.hom).f ≫
      (stackAssocRecut (first true) survivingPair (second false)).iso.hom.f := rfl

private theorem midUniformRecut_hom_f :
    (midUniformRecut (P := P) (k := k)).iso.hom.f =
      ((stackRightCtx (first true)).map
        (stackAssocRecut (first false) (second false) (first false)).iso.hom).f ≫
      ((stackAssocRecut (first true) (first false) survivingPair).iso.inv.f ≫
        ((stackLeftCtx survivingPair).map (pairBigonRecut true).iso.inv).f) := rfl

private theorem midUniformRecut_inv_f :
    (midUniformRecut (P := P) (k := k)).iso.inv.f =
      (((stackLeftCtx survivingPair).map (pairBigonRecut true).iso.hom).f ≫
        (stackAssocRecut (first true) (first false) survivingPair).iso.hom.f) ≫
      ((stackRightCtx (first true)).map
        (stackAssocRecut (first false) (second false) (first false)).iso.inv).f := rfl

private theorem midMixedRecut_hom_f :
    (midMixedRecut (P := P) (k := k)).iso.hom.f =
      (stackAssocRecut survivingPair (second true) (second false)).iso.hom.f ≫
      ((stackRightCtx survivingPair).map (pairBigonRecut false).iso.inv).f := rfl

private theorem midMixedRecut_inv_f :
    (midMixedRecut (P := P) (k := k)).iso.inv.f =
      ((stackRightCtx survivingPair).map (pairBigonRecut false).iso.hom).f ≫
      (stackAssocRecut survivingPair (second true) (second false)).iso.inv.f := rfl

private theorem targetRecut_true_hom_f :
    (targetRecut (P := P) (k := k) true).iso.hom.f =
      ((stackLeftCtx survivingPair).map (pairStrandsRecut true).iso.hom).f ≫
      (stackLeftUnitRecut survivingPair).iso.inv.f := rfl

private theorem targetRecut_true_inv_f :
    (targetRecut (P := P) (k := k) true).iso.inv.f =
      (stackLeftUnitRecut survivingPair).iso.hom.f ≫
      ((stackLeftCtx survivingPair).map (pairStrandsRecut true).iso.inv).f := rfl

private theorem targetRecut_false_hom_f :
    (targetRecut (P := P) (k := k) false).iso.hom.f =
      ((stackRightCtx survivingPair).map (pairStrandsRecut false).iso.hom).f ≫
      (stackRightUnitRecut survivingPair).iso.inv.f := rfl

private theorem targetRecut_false_inv_f :
    (targetRecut (P := P) (k := k) false).iso.inv.f =
      (stackRightUnitRecut survivingPair).iso.hom.f ≫
      ((stackRightCtx survivingPair).map (pairStrandsRecut false).iso.inv).f := rfl

private theorem uniformPath_hom_f :
    (uniformPath (P := P) (k := k)).hom.f =
      negativeStep.hom.f ≫ (midUniformRecut.iso.hom.f ≫
        ((pairEquiv true).hom.f ≫ (targetRecut true).iso.hom.f)) := rfl

private theorem uniformPath_inv_f :
    (uniformPath (P := P) (k := k)).inv.f =
      (((targetRecut true).iso.inv.f ≫ (pairEquiv true).inv.f) ≫
        midUniformRecut.iso.inv.f) ≫ negativeStep.inv.f := rfl

private theorem mixedPath_hom_f :
    (mixedPath (P := P) (k := k)).hom.f =
      sourceRecut.iso.hom.f ≫ (mixedStep.hom.f ≫ (midMixedRecut.iso.hom.f ≫
        ((pairEquiv false).hom.f ≫ (targetRecut false).iso.hom.f))) := rfl

private theorem mixedPath_inv_f :
    (mixedPath (P := P) (k := k)).inv.f =
      ((((targetRecut false).iso.inv.f ≫ (pairEquiv false).inv.f) ≫
        midMixedRecut.iso.inv.f) ≫ mixedStep.inv.f) ≫ sourceRecut.iso.inv.f := rfl

/-! ### 2. Three-strand alternating through-test -/

/-- Physical top (`top = true`) and bottom (`top = false`) colours of a three-strand web. -/
def cutColors {E : Type} (top : Bool) (W : Web (Fin 3) E) (σ : E → Bool) (c : Fin 3) : Bool :=
  if top = decide (c ≠ 2) then W.bdOut σ c else W.bdIn σ c

/-- Alternating three-strand colouring: strands 1 and 3 carry `a`, strand 2 carries `!a`. -/
def alternating (a : Bool) : Fin 3 → Bool := fun c => if c = 2 then !a else a

private theorem stack_top {E F : Type} (U : Web (Fin 3) E) (V : Web (Fin 3) F)
    (σ : E ⊕ F → Bool) :
    cutColors true (stackWeb U V) σ = cutColors true U (σ ∘ Sum.inl) := by
  funext c
  fin_cases c
  · rfl
  · rfl
  · exact congrArg σ (stackWeb_next_lower U V 2)

private theorem stack_bottom {E F : Type} (U : Web (Fin 3) E) (V : Web (Fin 3) F)
    (σ : E ⊕ F → Bool) :
    cutColors false (stackWeb U V) σ = cutColors false V (σ ∘ Sum.inr) := by
  funext c
  fin_cases c
  · exact congrArg σ (stackWeb_next_upper U V 0)
  · exact congrArg σ (stackWeb_next_upper U V 1)
  · rfl

private theorem stack_seam {E F : Type} {U : Web (Fin 3) E} {V : Web (Fin 3) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) :
    cutColors false U (σ ∘ Sum.inl) = cutColors true V (σ ∘ Sum.inr) := by
  funext c
  have hre := ((Web.reindex_adm stackingBoundary).mp h).2
  fin_cases c
  · have hm : Sum.inr (0 : Fin 3) ∉ Set.range stackingBoundary := by
      rintro ⟨i, hi⟩; fin_cases i <;> simp [stackingBoundary] at hi
    have he := hre (.inr 0) hm
    rw [Web.reglue_bdIn] at he
    exact he
  · have hm : Sum.inr (1 : Fin 3) ∉ Set.range stackingBoundary := by
      rintro ⟨i, hi⟩; fin_cases i <;> simp [stackingBoundary] at hi
    have he := hre (.inr 1) hm
    rw [Web.reglue_bdIn] at he
    exact he
  · have hm : Sum.inl (2 : Fin 3) ∉ Set.range stackingBoundary := by
      rintro ⟨i, hi⟩; fin_cases i <;> simp [stackingBoundary] at hi
    have he := hre (.inl 2) hm
    rw [Web.reglue_bdIn] at he
    exact he.symm

/-- An upper alternating cut forces a unique cube vertex and unique admissible colouring,
propagating the same three colours to the lower cut. -/
structure ThroughTest (a : Bool) (D : Diagram P k (Fin 3)) where
  /-- The unique selected resolution vertex. -/
  index : D.complex.X.ι
  /-- The unique admissible colouring at each resolution (meaningful at `index`). -/
  color : ∀ i, (D.complex.X.X i).E → Bool
  /-- Any admissible state with upper alternating boundary forces `index`, `color`, and
  lower alternating boundary. -/
  only : ∀ i (σ : (D.complex.X.X i).E → Bool),
    (D.complex.X.X i).web.Adm σ → cutColors true (D.complex.X.X i).web σ = alternating a →
      i = index ∧ σ = color i ∧ cutColors false (D.complex.X.X i).web σ = alternating a
  /-- The selected colouring is admissible and realizes the upper alternating boundary. -/
  realized : (D.complex.X.X index).web.Adm (color index) ∧
    cutColors true (D.complex.X.X index).web (color index) = alternating a

namespace ThroughTest

variable {a : Bool} {D E F : Diagram P k (Fin 3)}

/-- Read the tested matrix entry between two `ThroughTest` witnesses. -/
def entry (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (f : D.complex.X ⟶ E.complex.X) : R :=
  (f u.index v.index).val (u.color u.index) (v.color v.index)

private theorem supported_at (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (f : D.complex.X ⟶ E.complex.X) (j : E.complex.X.ι) (τ : (E.complex.X.X j).E → Bool)
    (h : (f u.index j).val (u.color u.index) τ ≠ 0) : j = v.index ∧ τ = v.color j := by
  obtain ⟨_, ha, hout, hin⟩ := (f u.index j).property.supported _ _ h
  have htop : cutColors true (E.complex.X.X j).web τ = alternating a := by
    rw [← u.realized.2]
    funext c
    unfold cutColors
    split <;> first | exact (congrFun hout c).symm | exact (congrFun hin c).symm
  exact ⟨(v.only _ _ ha htop).1, (v.only _ _ ha htop).2.1⟩

/-- The alternating through-entry is strictly multiplicative under matrix composition. -/
theorem entry_comp (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (w : ThroughTest a F) (f : D.complex.X ⟶ E.complex.X) (g : E.complex.X ⟶ F.complex.X) :
    u.entry w (f ≫ g) = u.entry v f * v.entry w g := by
  classical
  let read : ((D.complex.X.X u.index) ⟶ (F.complex.X.X w.index)) →+ R :=
    { toFun φ := φ.val (u.color u.index) (w.color w.index)
      map_zero' := rfl
      map_add' _ _ := rfl }
  change read ((f ≫ g) u.index w.index) = _
  rw [Mat_.comp_apply, map_sum, Finset.sum_eq_single v.index]
  · change ((f u.index v.index).val ⬝ (g v.index w.index).val) _ _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (v.color v.index)]
    · rfl
    · intro τ _ hτ
      exact (congrArg (· * _) (Classical.byContradiction fun h =>
        hτ (supported_at u v f _ _ h).2)).trans (zero_mul _)
    · simp
  · intro j _ hj
    change ((f u.index j).val ⬝ (g j w.index).val) _ _ = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun τ _ => (congrArg (· * _) (Classical.byContradiction fun h =>
      hj (supported_at u v f _ τ h).1)).trans (zero_mul _)
  · simp

/-- The identity matrix evaluates to `+1`. -/
theorem entry_id (u : ThroughTest (P := P) (k := k) a D) : u.entry u (𝟙 D.complex.X) = 1 := by
  simpa only [entry, Mat_.id_apply_self, FoamCat.id_val, Web.proj, Matrix.diagonal_apply_eq]
    using (Web.chi_pos u.realized.1 : (Web.chi _ : R) = 1)

/-- Scalar multiplication scales the tested entry by `algebraMap k R c`. -/
theorem entry_smul (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (c : k) (f : D.complex ⟶ E.complex) :
    u.entry v (Cx.smulMap c f).f = algebraMap k R c * u.entry v f.f := by
  simp only [entry, Cx.smulMap, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def]

private theorem cylinder_color {X Y : FoamCat P k (Fin 3)} (e : X = Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) (ha : X.web.Adm σ)
    (ht : cutColors true X.web σ = alternating a)
    (only : ∀ c, Y.web.Adm c → cutColors true Y.web c = alternating a → c = τ) :
    (eqToHom e).val σ τ = 1 := by
  subst Y
  rw [← only σ ha ht]
  exact (Web.proj_apply_self X.web σ).trans (Web.chi_pos ha)

/-- Any `ProductBlock` at the tested vertices evaluates to `+1`. -/
theorem entry_productBlock (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (f : D.complex.X ⟶ E.complex.X) (h : ProductBlock (f u.index v.index)) :
    u.entry v f = 1 := by
  obtain ⟨e, he⟩ := h
  unfold entry
  rw [he]
  exact cylinder_color e _ _ u.realized.1 u.realized.2
    (fun c ha ht => (v.only _ c ha ht).2.1)

/-- The diagonal differential entry vanishes by homological degree. -/
theorem entry_d (u : ThroughTest (P := P) (k := k) a D) : u.entry u D.complex.d = 0 := by
  have h : D.complex.d u.index u.index = 0 :=
    Classical.byContradiction fun hn =>
      (by omega : D.complex.deg u.index ≠ D.complex.deg u.index + 1)
        (D.complex.d_deg _ _ hn)
  simp only [entry, h, FoamCat.zero_val, Matrix.zero_apply]

/-- The alternating through-entry is invariant under chain homotopy. -/
theorem entry_homotopic (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    {f g : D.complex ⟶ E.complex} (h : Cx.Homotopic f g) :
    u.entry v f.f = u.entry v g.f := by
  obtain ⟨H⟩ := h
  have he := congrArg (u.entry v) H.eq
  change _ = u.entry v (D.complex.d ≫ H.h) + u.entry v (H.h ≫ E.complex.d) + u.entry v g.f at he
  simpa only [entry_comp u u v, entry_comp u v v, entry_d, zero_mul, mul_zero, zero_add] using he

/-- Inverse equivalences have reciprocal alternating through-entries. -/
theorem entry_equiv (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (e : Cx.HEquiv D.complex E.complex) :
    u.entry v e.hom.f * v.entry u e.inv.f = 1 ∧
      v.entry u e.inv.f * u.entry v e.hom.f = 1 :=
  ⟨(u.entry_comp v u _ _).symm.trans ((u.entry_homotopic u e.hom_inv).trans u.entry_id),
   (v.entry_comp u v _ _).symm.trans ((v.entry_homotopic v e.inv_hom).trans v.entry_id)⟩

/-- If `e.hom` has through-entry `+1`, then `e.inv` also has through-entry `+1`. -/
theorem entry_inv_one (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (e : Cx.HEquiv D.complex E.complex) (h : u.entry v e.hom.f = 1) :
    v.entry u e.inv.f = 1 := by
  simpa [h] using (u.entry_equiv v e).1

/-- Stack two `ThroughTest` witnesses vertically. -/
def stack (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E) :
    ThroughTest a (ReidemeisterThree.stack D E) where
  index := (u.index, v.index)
  color i := Sum.elim (u.color i.1) (v.color i.2)
  only := by
    rintro ⟨i, j⟩ σ ha ht
    let A := (D.complex.X.X i).web
    let B := (E.complex.X.X j).web
    change (stackWeb A B).Adm σ at ha
    change cutColors true (stackWeb A B) σ = alternating a at ht
    obtain ⟨hi, hσ, hb⟩ := u.only i _ (stackWeb_adm_left ha) ((stack_top A B σ).symm.trans ht)
    obtain ⟨hj, hτ, hbot⟩ := v.only j _ (stackWeb_adm_right ha) ((stack_seam ha).symm.trans hb)
    exact ⟨Prod.ext hi hj, funext (fun x => match x with
      | .inl m => congrFun hσ m | .inr n => congrFun hτ n), (stack_bottom A B σ).trans hbot⟩
  realized := by
    let A := (D.complex.X.X u.index).web
    let B := (E.complex.X.X v.index).web
    let σ := Sum.elim (u.color u.index) (v.color v.index)
    have hu := (u.only _ _ u.realized.1 u.realized.2).2.2
    have hmatch : cutColors false A (u.color u.index) = cutColors true B (v.color v.index) :=
      hu.trans v.realized.2.symm
    change (stackWeb A B).Adm σ ∧ cutColors true (stackWeb A B) σ = alternating a
    refine ⟨(Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr
      (Web.tensor_adm.mpr ⟨u.realized.1, v.realized.1⟩), ?_⟩, (stack_top A B σ).trans u.realized.2⟩
    rintro (c | c) hc <;> rw [Web.reglue_bdIn] <;> fin_cases c
    all_goals first
      | exact (hc (by decide)).elim
      | exact congrFun hmatch 0
      | exact congrFun hmatch 1
      | exact (congrFun hmatch 2).symm

/-- Entry of a `stackLeftCtx`-placed map equals the left factor's entry. -/
theorem entry_stackLeft (u : ThroughTest (P := P) (k := k) a D) (u' : ThroughTest a E)
    (v : ThroughTest a F) (f : D.complex ⟶ E.complex) :
    (u.stack v).entry (u'.stack v) ((stackLeftCtx F).map f).f = u.entry u' f.f := by
  change (stackHom (f.f u.index u'.index) ((𝟙 F.complex.X) v.index v.index)).val _ _ = _
  rw [stackHom_val, Mat_.id_apply_self, FoamCat.id_val]
  have h1 : (u.stack v).color (u.stack v).index ∘ Sum.inl = u.color u.index := rfl
  have h2 : (u'.stack v).color (u'.stack v).index ∘ Sum.inl = u'.color u'.index := rfl
  have h3 : (u.stack v).color (u.stack v).index ∘ Sum.inr = v.color v.index := rfl
  have h4 : (u'.stack v).color (u'.stack v).index ∘ Sum.inr = v.color v.index := rfl
  rw [h1, h2, h3, h4, Web.proj_apply_self]
  have hAdm : (stackWeb (D.complex.X.X u.index).web (F.complex.X.X v.index).web).Adm
      ((u.stack v).color (u.stack v).index) := (u.stack v).realized.1
  have hV := v.realized.1
  simp [ThroughTest.entry, Web.chi_pos hAdm, Web.chi_pos hV]

/-- Entry of a `stackRightCtx`-placed map equals the right factor's entry. -/
theorem entry_stackRight (u : ThroughTest (P := P) (k := k) a D) (v : ThroughTest a E)
    (v' : ThroughTest a F) (f : E.complex ⟶ F.complex) :
    (u.stack v).entry (u.stack v') ((stackRightCtx D).map f).f = v.entry v' f.f := by
  change (stackHom ((𝟙 D.complex.X) u.index u.index) (f.f v.index v'.index)).val _ _ = _
  rw [stackHom_val, Mat_.id_apply_self, FoamCat.id_val]
  have h1 : (u.stack v).color (u.stack v).index ∘ Sum.inl = u.color u.index := rfl
  have h2 : (u.stack v').color (u.stack v').index ∘ Sum.inl = u.color u.index := rfl
  have h3 : (u.stack v).color (u.stack v).index ∘ Sum.inr = v.color v.index := rfl
  have h4 : (u.stack v').color (u.stack v').index ∘ Sum.inr = v'.color v'.index := rfl
  rw [h1, h2, h3, h4, Web.proj_apply_self]
  have hAdm : (stackWeb (D.complex.X.X u.index).web (E.complex.X.X v.index).web).Adm
      ((u.stack v).color (u.stack v).index) := (u.stack v).realized.1
  have hU := u.realized.1
  simp [ThroughTest.entry, Web.chi_pos hAdm, Web.chi_pos hU]

end ThroughTest

/-! ### 3. Concrete `ThroughTest` witnesses for all MM6 diagrams -/

private theorem smoothing_only (firstSite a turnback : Bool) (σ : Fin 3 → Bool) :
    cutColors true (smoothing firstSite turnback) σ = alternating a →
      turnback = false ∧ σ = alternating a ∧
        cutColors false (smoothing firstSite turnback) σ = alternating a := by
  decide +revert

/-- Alternating through-test on `Diagram.flat strands`. -/
def strandsTest (a : Bool) : ThroughTest (P := P) (k := k) a (.flat strands) where
  index := ()
  color _ := alternating a
  only := by
    intro () σ _ ht
    have h := smoothing_only true a false σ ht
    exact ⟨rfl, h.2.1, h.2.2⟩
  realized := ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, funext fun c => by fin_cases c <;> rfl⟩

private theorem first_true_web :
    ((first (P := P) (k := k) true).complex.X.X true).web =
      (strands (P := P) (k := k)).web :=
  congrArg (fun p => (⟨p, Function.Embedding.refl (Fin 3)⟩ : Web (Fin 3) (Fin 3)))
    (Equiv.swap_mul_self (0 : Fin 3) 2)

private theorem second_true_web :
    ((second (P := P) (k := k) true).complex.X.X true).web =
      (strands (P := P) (k := k)).web :=
  congrArg (fun p => (⟨p, Function.Embedding.refl (Fin 3)⟩ : Web (Fin 3) (Fin 3)))
    (Equiv.swap_mul_self (1 : Fin 3) 2)

/-- Alternating through-test on a `first` crossing. -/
def firstTest (a positive : Bool) : ThroughTest (P := P) (k := k) a (first positive) where
  index := match positive with | true => true | false => false
  color i := by cases positive <;> cases i <;> exact alternating a
  only := by
    cases positive <;> intro i <;> cases i <;> intro σ _ ht
    · have h := smoothing_only true a false σ ht; exact ⟨rfl, h.2.1, h.2.2⟩
    · exact ((by decide : true ≠ false) (smoothing_only true a true σ ht).1).elim
    · exact ((by decide : true ≠ false) (smoothing_only true a true σ ht).1).elim
    · rw [first_true_web] at ht ⊢
      have h := smoothing_only true a false σ ht; exact ⟨rfl, h.2.1, h.2.2⟩
  realized := by
    cases positive
    · exact ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, funext fun c => by fin_cases c <;> rfl⟩
    · rw [first_true_web]
      exact ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, funext fun c => by fin_cases c <;> rfl⟩

/-- Alternating through-test on a `second` crossing. -/
def secondTest (a positive : Bool) : ThroughTest (P := P) (k := k) a (second positive) where
  index := match positive with | true => true | false => false
  color i := by cases positive <;> cases i <;> exact alternating a
  only := by
    cases positive <;> intro i <;> cases i <;> intro σ _ ht
    · have h := smoothing_only false a false σ ht; exact ⟨rfl, h.2.1, h.2.2⟩
    · exact ((by decide : true ≠ false) (smoothing_only false a true σ ht).1).elim
    · exact ((by decide : true ≠ false) (smoothing_only false a true σ ht).1).elim
    · rw [second_true_web] at ht ⊢
      have h := smoothing_only false a false σ ht; exact ⟨rfl, h.2.1, h.2.2⟩
  realized := by
    cases positive
    · exact ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, funext fun c => by fin_cases c <;> rfl⟩
    · rw [second_true_web]
      exact ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, funext fun c => by fin_cases c <;> rfl⟩

/-- Alternating through-test on `siteGen front positive`. -/
def siteGenTest (a front positive : Bool) :
    ThroughTest (P := P) (k := k) a (siteGen front positive) :=
  match front with
  | true => firstTest a positive
  | false => secondTest a positive

/-- Alternating through-test on `(pairDisk front).plug r2Strands`. -/
def pairDiskStrandsTest (a front : Bool) :
    ThroughTest (P := P) (k := k) a ((pairDisk front).plug r2Strands) where
  index := ((), ())
  color _ := alternating a ∘ (pairBoundaryEquiv front).symm
  only := by
    intro ⟨(), ()⟩ σ _ ht
    have hout : ∀ i : Fin 3,
        (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.out i =
          pairBoundaryEquiv front i := by
      intro i; cases front <;> fin_cases i <;> rfl
    have hbd : ∀ c : Fin 3, σ (pairBoundaryEquiv front c) = alternating a c := by
      intro c
      have hc := congrFun ht c
      have hthr := matching_through (P := P) (k := k) front c
      fin_cases c
      · dsimp only [cutColors, Web.bdOut] at hc; rw [hout] at hc; exact hc
      · dsimp only [cutColors, Web.bdOut] at hc; rw [hout] at hc; exact hc
      · dsimp only [cutColors, Web.bdIn] at hc; rw [hthr, hout] at hc; exact hc
    have hσ : σ = alternating a ∘ (pairBoundaryEquiv front).symm := by
      funext x
      have hx := hbd ((pairBoundaryEquiv front).symm x)
      rw [Equiv.apply_symm_apply] at hx
      exact hx
    refine ⟨rfl, hσ, ?_⟩
    funext c
    have hthr := matching_through (P := P) (k := k) front c
    fin_cases c
    · dsimp only [cutColors, Web.bdIn]; rw [hthr, hout]; exact hbd 0
    · dsimp only [cutColors, Web.bdIn]; rw [hthr, hout]; exact hbd 1
    · dsimp only [cutColors, Web.bdOut]; rw [hout]; exact hbd 2
  realized := by
    have hout : ∀ i : Fin 3,
        (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.out i =
          pairBoundaryEquiv front i := by
      intro i; cases front <;> fin_cases i <;> rfl
    refine ⟨fun p hp => (hp ⟨(pairBoundaryEquiv front).symm p, by
        rw [hout, (pairBoundaryEquiv front).apply_symm_apply]⟩).elim, ?_⟩
    funext c
    have hthr := matching_through (P := P) (k := k) front c
    fin_cases c
    · dsimp only [cutColors, Web.bdOut]; rw [hout]; simp
    · dsimp only [cutColors, Web.bdOut]; rw [hout]; simp
    · dsimp only [cutColors, Web.bdIn]; rw [hthr, hout]; simp

/-- Alternating colouring of the five-arc parallel bigon web at the surviving vertex. -/
def pairDiskBigonColor (a : Bool) : (Bool ⊕ Bool) ⊕ Unit → Bool
  | .inr () => a
  | .inl (.inl false) => !a
  | .inl (.inl true) => a
  | .inl (.inr false) => a
  | .inl (.inr true) => !a

private theorem pairDiskBigon_next_val (front i j : Bool) (p : (Bool ⊕ Bool) ⊕ Unit) :
    (pairDiskBigonWeb front i j).next p = match p with
      | .inr () => .inr ()
      | .inl (.inl true) => .inl (.inr j)
      | .inl (.inl false) => .inl (.inr (!j))
      | .inl (.inr false) => .inl (.inl i)
      | .inl (.inr true) => .inl (.inl (!i)) := by
  rcases p with (((_ | _) | (_ | _)) | ⟨⟩)
  · have h := Web.reglue_next_of_notMem (Web.bigonResolution (!i) (!j)) (swap false true)
      (p := .inl false) (by rintro ⟨(_ | _), hc⟩ <;> simp [Web.bigonResolution_out] at hc)
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      (.inl false)) = _
    rw [h, Web.bigonResolution_next]
  · have h := Web.reglue_next_out (Web.bigonResolution (!i) (!j)) (swap false true) false
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      ((Web.bigonResolution (!i) (!j)).out false)) = _
    rw [h, Web.bigonResolution_out, Web.bigonResolution_next]; simp
  · have h := Web.reglue_next_of_notMem (Web.bigonResolution (!i) (!j)) (swap false true)
      (p := .inr false) (by rintro ⟨(_ | _), hc⟩ <;> simp [Web.bigonResolution_out] at hc)
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      (.inr false)) = _
    rw [h, Web.bigonResolution_next]; simp
  · have h := Web.reglue_next_out (Web.bigonResolution (!i) (!j)) (swap false true) true
    change Sum.inl (((Web.bigonResolution (!i) (!j)).reglue (swap false true)).next
      ((Web.bigonResolution (!i) (!j)).out true)) = _
    rw [h, Web.bigonResolution_out, Web.bigonResolution_next]; simp
  · rfl

private theorem pairDiskBigon_adm_true_false (front : Bool) (σ : (Bool ⊕ Bool) ⊕ Unit → Bool)
    (h1 : σ (.inl (.inl false)) = σ (.inl (.inr true)))
    (h2 : σ (.inl (.inr false)) = σ (.inl (.inl true))) :
    (pairDiskBigonWeb front true false).Adm σ := by
  intro p hp
  rcases p with (((_ | _) | (_ | _)) | ⟨⟩)
  · rw [pairDiskBigon_next_val]; exact h1.symm
  · exfalso
    cases front
    · exact hp ⟨1, rfl⟩
    · exact hp ⟨0, rfl⟩
  · rw [pairDiskBigon_next_val]; exact h2.symm
  · exfalso; cases front <;> exact hp ⟨2, rfl⟩
  · exfalso
    cases front
    · exact hp ⟨0, rfl⟩
    · exact hp ⟨1, rfl⟩

private theorem pairDiskBigonWeb_only (a front i j : Bool) (σ : (Bool ⊕ Bool) ⊕ Unit → Bool)
    (hAdm : (pairDiskBigonWeb front i j).Adm σ)
    (ht : cutColors true (pairDiskBigonWeb front i j) σ = alternating a) :
    i = true ∧ j = false ∧ σ = pairDiskBigonColor a ∧
      cutColors false (pairDiskBigonWeb front i j) σ = alternating a := by
  have h0 : σ (pairDiskBigonWeb front i j |>.out 0) = a := congrFun ht 0
  have h1 : σ (pairDiskBigonWeb front i j |>.out 1) = a := congrFun ht 1
  have h2 : σ ((pairDiskBigonWeb front i j).next ((pairDiskBigonWeb front i j).out 2)) = !a :=
    congrFun ht 2
  have haL : σ ((pairDiskBigonWeb front i j).next (.inl (.inl false))) = σ (.inl (.inl false)) :=
    hAdm (.inl (.inl false)) (by rintro ⟨c, hc⟩; cases front <;> fin_cases c <;> cases hc)
  have haR : σ ((pairDiskBigonWeb front i j).next (.inl (.inr false))) = σ (.inl (.inr false)) :=
    hAdm (.inl (.inr false)) (by rintro ⟨c, hc⟩; cases front <;> fin_cases c <;> cases hc)
  have ho : ∀ c : Fin 3, (pairDiskBigonWeb front i j).out c =
      match c with
      | 0 => if front then .inl (.inl true) else .inr ()
      | 1 => if front then .inr () else .inl (.inl true)
      | 2 => .inl (.inr true) := by
    intro c; cases front <;> fin_cases c <;> rfl
  rw [ho 0] at h0
  rw [ho 1] at h1
  rw [ho 2, pairDiskBigon_next_val] at h2
  rw [pairDiskBigon_next_val] at haL haR
  have hTrue : σ (.inl (.inl true)) = a := by
    cases front
    · simpa using h1
    · simpa using h0
  have hUnit : σ (.inr ()) = a := by
    cases front
    · simpa using h0
    · simpa using h1
  cases i
  · simp [hTrue] at h2
  · cases j
    · simp only [Bool.not_true, Bool.not_false] at h2 haL haR
      have hσ : σ = pairDiskBigonColor a := by
        funext p
        rcases p with (((_ | _) | (_ | _)) | ⟨⟩)
        · exact h2
        · exact hTrue
        · exact haR.symm.trans hTrue
        · exact haL.trans h2
        · exact hUnit
      refine ⟨rfl, rfl, hσ, ?_⟩
      funext c
      rw [hσ]
      cases front <;> fin_cases c <;>
        simp [cutColors, Web.bdOut, Web.bdIn, ho, pairDiskBigon_next_val, pairDiskBigonColor,
          alternating]
    · simp only [Bool.not_true] at h2 haL haR
      have : a = !a := hTrue.symm.trans (haR.trans (haL.trans h2))
      cases a <;> cases this

/-- Alternating through-test on `(pairDisk front).plug parallelBigon`. -/
def pairDiskBigonTest (a front : Bool) :
    ThroughTest (P := P) (k := k) a ((pairDisk front).plug parallelBigon) where
  index := ((true, false), ())
  color p := pairDiskBigonColor a ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj front p.1.1 p.1.2))
  only := by
    rintro ⟨⟨i, j⟩, ⟨⟩⟩ σ ha ht
    have hobj := pairDiskBigon_obj (P := P) (k := k) front i j
    let σ' : (Bool ⊕ Bool) ⊕ Unit → Bool := σ ∘ cast (congrArg FoamCat.E hobj).symm
    have htr : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y) (f : X.E → Bool),
        (X.web.Adm f ↔ Y.web.Adm (f ∘ cast (congrArg FoamCat.E h).symm)) ∧
        (cutColors true X.web f = cutColors true Y.web (f ∘ cast (congrArg FoamCat.E h).symm)) ∧
        (cutColors false X.web f = cutColors false Y.web (f ∘ cast (congrArg FoamCat.E h).symm)) :=
      by intro X Y h f; cases h; exact ⟨Iff.rfl, rfl, rfl⟩
    obtain ⟨hA', hT', hB'⟩ := htr hobj σ
    obtain ⟨hi, hj, hσ', hbot⟩ :=
      pairDiskBigonWeb_only a front i j σ' (hA'.mp ha) (hT'.symm.trans ht)
    refine ⟨by simp [hi, hj], ?_, hB'.trans hbot⟩
    funext x
    have := congrFun hσ' (cast (congrArg FoamCat.E hobj) x)
    simpa [σ'] using this
  realized := by
    have hobj := pairDiskBigon_obj (P := P) (k := k) front true false
    have htr : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y) (g : Y.E → Bool),
        (X.web.Adm (g ∘ cast (congrArg FoamCat.E h)) ↔ Y.web.Adm g) ∧
        (cutColors true X.web (g ∘ cast (congrArg FoamCat.E h)) = cutColors true Y.web g) :=
      by intro X Y h g; cases h; exact ⟨Iff.rfl, rfl⟩
    obtain ⟨hA', hT'⟩ := htr hobj (pairDiskBigonColor a)
    rw [hA', hT']
    refine ⟨pairDiskBigon_adm_true_false front (pairDiskBigonColor a) rfl rfl, ?_⟩
    funext c
    cases front <;> fin_cases c
    · rfl
    · rfl
    · change pairDiskBigonColor a
        ((pairDiskBigonWeb false true false).next (.inl (.inr true))) = !a
      rw [pairDiskBigon_next_val]; rfl
    · rfl
    · rfl
    · change pairDiskBigonColor a
        ((pairDiskBigonWeb true true false).next (.inl (.inr true))) = !a
      rw [pairDiskBigon_next_val]; rfl

/-- Through-test on `survivingPair = 2- 1-`. -/
def survivingPairTest (a : Bool) : ThroughTest (P := P) (k := k) a survivingPair :=
  (secondTest a false).stack (firstTest a false)

/-- Through-test on `commonSource` (uniform-R3 presentation of `1+ 2- 1- 2-`). -/
def srcUniformTest (a : Bool) : ThroughTest (P := P) (k := k) a commonSource :=
  (firstTest a true).stack (((secondTest a false).stack (firstTest a false)).stack
    (secondTest a false))

/-- Through-test on the mixed-R3 presentation of `1+ 2- 1- 2-`. -/
def srcMixedTest (a : Bool) :
    ThroughTest (P := P) (k := k) a ((tripleExterior true).plug (leftSigned true false false)) :=
  (((firstTest a true).stack (secondTest a false)).stack (firstTest a false)).stack
    (secondTest a false)

/-- Through-test after uniform R3 (`1+ 1- 2- 1-`). -/
def midUniformR3Test (a : Bool) :
    ThroughTest (P := P) (k := k) a ((tripleExterior false).plug (leftSigned false false false)) :=
  (firstTest a true).stack (((firstTest a false).stack (secondTest a false)).stack
    (firstTest a false))

/-- Through-test on the front parallel R2 bigon cut. -/
def midUniformR2Test (a : Bool) :
    ThroughTest (P := P) (k := k) a ((pairExterior true).plug parallelBigon) :=
  (pairDiskBigonTest a true).stack (survivingPairTest a)

/-- Through-test after mixed R3 (`2- 1- 2+ 2-`). -/
def midMixedR3Test (a : Bool) :
    ThroughTest (P := P) (k := k) a ((tripleExterior true).plug (rightSigned true false false)) :=
  ((survivingPairTest a).stack (secondTest a true)).stack (secondTest a false)

/-- Through-test on the back parallel R2 bigon cut. -/
def midMixedR2Test (a : Bool) :
    ThroughTest (P := P) (k := k) a ((pairExterior false).plug parallelBigon) :=
  (survivingPairTest a).stack (pairDiskBigonTest a false)

/-- Through-test on either parallel R2 strand target cut. -/
def tgtPairTest (a front : Bool) :
    ThroughTest (P := P) (k := k) a ((pairExterior front).plug r2Strands) :=
  match front with
  | true => (pairDiskStrandsTest a true).stack (survivingPairTest a)
  | false => (survivingPairTest a).stack (pairDiskStrandsTest a false)

/-! ### 4. Stepwise through-test evaluation (= +1 at every step) -/

private theorem stackAssocRecut_through (a : Bool) {A B C : Diagram P k (Fin 3)}
    (u : ThroughTest a A) (v : ThroughTest a B) (w : ThroughTest a C) :
    ((u.stack v).stack w).entry (u.stack (v.stack w))
      (stackAssocRecut A B C).iso.hom.f = 1 := by
  change ((stackAssocRecut A B C).matrix ((u.index, v.index), w.index)
    ((stackAssocRecut A B C).vertex ((u.index, v.index), w.index))).val _ _ = 1
  rw [CubeRecut.matrix_vertex]
  change (stackAssocWebRecut (A.complex.X.X u.index) (B.complex.X.X v.index)
    (C.complex.X.X w.index)).iso.hom.val
    (((u.stack v).stack w).color ((u.index, v.index), w.index))
    ((u.stack (v.stack w)).color (u.index, (v.index, w.index))) = 1
  rw [stackAssocWebRecut_val]
  have hAdm : (stackWeb (stackWeb (A.complex.X.X u.index).web (B.complex.X.X v.index).web)
      (C.complex.X.X w.index).web).Adm
      (((u.stack v).stack w).color ((u.index, v.index), w.index)) :=
    ((u.stack v).stack w).realized.1
  have hcomp : (u.stack (v.stack w)).color (u.index, (v.index, w.index)) ∘
      sumAssoc _ _ _ = ((u.stack v).stack w).color ((u.index, v.index), w.index) := by
    funext x; rcases x with ((x | x) | x) <;> rfl
  simp [Web.relabelMat, hAdm, hcomp, Web.chi]

private theorem stackLeftUnitRecut_through (a : Bool) {D : Diagram P k (Fin 3)}
    (u : ThroughTest a D) :
    u.entry ((strandsTest a).stack u) (stackLeftUnitRecut D).iso.hom.f = 1 := by
  change ((stackLeftUnitRecut D).matrix u.index ((stackLeftUnitRecut D).vertex u.index)).val _ _ = 1
  rw [CubeRecut.matrix_vertex]
  change (stackLeftUnitWebRecut _).iso.hom.val
    (u.color u.index) (((strandsTest a).stack u).color ((), u.index)) = 1
  rw [stackLeftUnitWebRecut_val]
  have hAdm := u.realized.1
  have hExt : ((strandsTest a).stack u).color ((), u.index) =
      extendStackLeft (D.complex.X.X u.index).web (u.color u.index) := by
    funext x
    rcases x with c | p
    · have ht := congrFun u.realized.2 c
      fin_cases c <;>
        simpa [ThroughTest.stack, strandsTest, extendStackLeft, cutColors] using ht.symm
    · rfl
  simp [hAdm, hExt, Web.chi]

private theorem stackRightUnitRecut_through (a : Bool) {D : Diagram P k (Fin 3)}
    (u : ThroughTest a D) :
    u.entry (u.stack (strandsTest a)) (stackRightUnitRecut D).iso.hom.f = 1 := by
  change ((stackRightUnitRecut D).matrix u.index
    ((stackRightUnitRecut D).vertex u.index)).val _ _ = 1
  rw [CubeRecut.matrix_vertex]
  change (stackRightUnitWebRecut _).iso.hom.val
    (u.color u.index) ((u.stack (strandsTest a)).color (u.index, ())) = 1
  rw [stackRightUnitWebRecut_val]
  have hAdm := u.realized.1
  have hbot := (u.only _ _ u.realized.1 u.realized.2).2.2
  have hExt : (u.stack (strandsTest a)).color (u.index, ()) =
      extendStackRight (D.complex.X.X u.index).web (u.color u.index) := by
    funext x
    rcases x with p | c
    · rfl
    · have hb := congrFun hbot c
      fin_cases c <;>
        simpa [ThroughTest.stack, strandsTest, extendStackRight, cutColors] using hb.symm
  simp [hAdm, hExt, Web.chi]

private theorem pairStrandsRecut_through (a front : Bool) :
    (pairDiskStrandsTest (P := P) (k := k) a front).entry (strandsTest a)
      (pairStrandsRecut front).iso.hom.f = 1 := by
  let p : ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.ι := ((), ())
  change ((pairStrandsRecut (P := P) (k := k) front).matrix p
    ((pairStrandsRecut front).vertex p)).val _ _ = 1
  rw [CubeRecut.matrix_vertex]
  change ((pairStrandsRecut (P := P) (k := k) front).term ((), ())).iso.hom.val _ _ = 1
  rw [pairStrandsRecut_val]
  simp [pairDiskStrandsTest, strandsTest, Web.chi]

private theorem pairBigonTerm_hom (front : Bool) :
    (pairBigonTerm (P := P) (k := k) front ((true, false), ())).iso.hom =
      eqToHom (pairDiskBigon_obj front true false) ≫
        (pairBigonSlotRecut front true false).iso.hom ≫
        eqToHom (stackedBigon_obj front true false).symm := by
  unfold pairBigonTerm
  simp only [Iso.trans_hom, FoamCat.WebRecut.iso, eqToIso.hom]

private theorem pairBigonRecut_through (a front : Bool) :
    (pairDiskBigonTest (P := P) (k := k) a front).entry
      ((siteGenTest a front true).stack (siteGenTest a front false))
      (pairBigonRecut front).iso.hom.f = 1 := by
  have htr : ∀ {X Y X' Y' : FoamCat P k (Fin 3)} (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y')
      (σ : X'.E → Bool) (τ : Y'.E → Bool),
      (eqToHom hX ≫ f ≫ eqToHom hY.symm).val
        (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) = f.val σ τ := by
    intro _ _ _ _ hX hY f σ τ; cases hX; cases hY; simp; rfl
  have hAdm : (pairDiskBigonWeb front true false).Adm (pairDiskBigonColor a) :=
    pairDiskBigon_adm_true_false front (pairDiskBigonColor a) rfl rfl
  have hExt : Sum.elim (alternating a) (alternating a) =
      extendPairBigon front (pairDiskBigonColor a) := by
    funext x
    cases front <;> rcases x with c | c <;> fin_cases c <;>
      simp [alternating, extendPairBigon, pairDiskBigonColor, pairBigonArcEquiv, Web.extend]
  cases front
  · have hcol : ((siteGenTest (P := P) (k := k) a false true).stack
        (siteGenTest a false false)).color
        ((siteGenTest (P := P) (k := k) a false true).stack (siteGenTest a false false)).index =
        (Sum.elim (alternating a) (alternating a)) ∘
          cast (congrArg FoamCat.E (stackedBigon_obj false true false)) := rfl
    dsimp only [ThroughTest.entry, pairDiskBigonTest]
    have hmat : (pairBigonRecut (P := P) (k := k) false).iso.hom.f ((true, false), ())
        ((siteGenTest (P := P) (k := k) a false true).stack (siteGenTest a false false)).index =
        (pairBigonTerm (P := P) (k := k) false ((true, false), ())).iso.hom :=
      (pairBigonRecut (P := P) (k := k) false).matrix_vertex ((true, false), ())
    rw [hmat, pairBigonTerm_hom, hcol,
      htr (pairDiskBigon_obj false true false) (stackedBigon_obj false true false),
      pairBigonSlotRecut_val]
    simp [hAdm, hExt, Web.chi]
  · have hcol : ((siteGenTest (P := P) (k := k) a true true).stack
        (siteGenTest a true false)).color
        ((siteGenTest (P := P) (k := k) a true true).stack (siteGenTest a true false)).index =
        (Sum.elim (alternating a) (alternating a)) ∘
          cast (congrArg FoamCat.E (stackedBigon_obj true true false)) := rfl
    dsimp only [ThroughTest.entry, pairDiskBigonTest]
    have hmat : (pairBigonRecut (P := P) (k := k) true).iso.hom.f ((true, false), ())
        ((siteGenTest (P := P) (k := k) a true true).stack (siteGenTest a true false)).index =
        (pairBigonTerm (P := P) (k := k) true ((true, false), ())).iso.hom :=
      (pairBigonRecut (P := P) (k := k) true).matrix_vertex ((true, false), ())
    rw [hmat, pairBigonTerm_hom, hcol,
      htr (pairDiskBigon_obj true true false) (stackedBigon_obj true true false),
      pairBigonSlotRecut_val]
    simp [hAdm, hExt, Web.chi]

private theorem pairBoundaryEquiv_symm_inl (front b : Bool) :
    (pairBoundaryEquiv front).symm (.inl b) = if b then 2 else if front then 0 else 1 := by
  apply (pairBoundaryEquiv front).symm_apply_eq.mpr
  cases front <;> cases b <;> rfl

private theorem pairBoundaryEquiv_symm_inr (front : Bool) :
    (pairBoundaryEquiv front).symm (.inr ()) = if front then 1 else 0 := by
  apply (pairBoundaryEquiv front).symm_apply_eq.mpr
  cases front <;> rfl

private theorem parallel_survivor_hom_val :
    (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).hom.val = FoamCat.RII.isoC.hom.val := by
  simp only [FoamCat.RII.Parallel.survivorIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    FoamCat.comp_val, FoamCat.RII.normV, FoamCat.RII.webIso_inv_val]
  exact (FoamCat.RII.isoC (P := P) (k := k)).hom.property.supported.mul_proj

private theorem parallel_survivor_inv_val :
    (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).inv.val = FoamCat.RII.isoC.inv.val := by
  simp only [FoamCat.RII.Parallel.survivorIso, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
    FoamCat.comp_val, FoamCat.RII.normV, FoamCat.RII.webIso_hom_val]
  exact (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
    W.proj * (FoamCat.RII.isoC (P := P) (k := k)).inv.val)
      (FoamCat.RII.par_webV (P := P) (k := k))).trans
    (FoamCat.RII.isoC (P := P) (k := k)).inv.property.supported.proj_mul

private theorem pairDiskEquiv_hom_val (front : Bool) :
    ((pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())).val =
      (((pairDisk (P := P) (k := k) front).plug parallelBigon).complex.X.X
        ((true, false), ())).web.proj ⬝
        Web.tmul (FoamCat.RII.isoC (P := P) (k := k)).inv.val
          (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj := by
  let wire : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩
  change ((FoamCat.reindex (pairBoundary front)).map (FoamCat.tensor.map
    ((FoamCat.reglue (swap false true)).map
      (FoamCat.RII.Parallel.projection.f (true, false) ()))
    ((𝟙 (Diagram.flat wire).complex.X) () ()))).val = _
  rw [Mat_.id_apply_self]
  change _ ⬝ Web.tmul (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).inv.val
      (Subtype.val (𝟙 wire)) = _
  rw [parallel_survivor_inv_val, FoamCat.id_val]
  rfl

private theorem pairDiskEquiv_inv_val (front : Bool) :
    ((pairDiskEquiv (P := P) (k := k) front).inv.f ((), ()) ((true, false), ())).val =
      (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X
        ((), ())).web.proj ⬝
        Web.tmul (FoamCat.RII.isoC (P := P) (k := k)).hom.val
          (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj := by
  let wire : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl Unit⟩, 0⟩
  change ((FoamCat.reindex (pairBoundary front)).map (FoamCat.tensor.map
    ((FoamCat.reglue (swap false true)).map
      (FoamCat.RII.Parallel.inclusion.f () (true, false)))
    ((𝟙 (Diagram.flat wire).complex.X) () ()))).val = _
  rw [Mat_.id_apply_self]
  change _ ⬝ Web.tmul (FoamCat.RII.Parallel.survivorIso (P := P) (k := k)).hom.val
      (Subtype.val (𝟙 wire)) = _
  rw [parallel_survivor_hom_val, FoamCat.id_val]
  rfl

private theorem pairDiskR2_through (a front : Bool) :
    (pairDiskBigonTest (P := P) (k := k) a front).entry (pairDiskStrandsTest a front)
      (pairDiskEquiv front).hom.f = 1 := by
  have htr : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y)
      (f : X ⟶ ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ()))
      (σ : Y.E → Bool) (τ : Bool ⊕ Unit → Bool),
      f.val (σ ∘ cast (congrArg FoamCat.E h)) τ = (eqToHom h.symm ≫ f).val σ τ := by
    intro X Y h f σ τ; cases h; simp; rfl
  change ((pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())).val _ _ = 1
  dsimp only [pairDiskBigonTest, pairDiskStrandsTest]
  rw [htr (pairDiskBigon_obj front true false)]
  have hval : (eqToHom (pairDiskBigon_obj (P := P) (k := k) front true false).symm ≫
      (pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())).val =
      (pairDiskBigonWeb front true false).proj ⬝
        Web.tmul (FoamCat.RII.isoC (P := P) (k := k)).inv.val
          (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj := by
    ext σ τ
    have h1 : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y)
        (g : X ⟶ ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ()))
        (a : Y.E → Bool) (b : Bool ⊕ Unit → Bool),
        (eqToHom h.symm ≫ g).val a b = g.val (a ∘ cast (congrArg FoamCat.E h)) b := by
      intro X Y h g a b; cases h; simp; rfl
    rw [h1 (pairDiskBigon_obj front true false), pairDiskEquiv_hom_val]
    have hproj : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y) (s : Y.E → Bool),
        X.web.proj (R := R) (s ∘ cast (congrArg FoamCat.E h))
            (s ∘ cast (congrArg FoamCat.E h)) =
          Y.web.proj (R := R) s s := by intro X Y h s; cases h; rfl
    simp only [Web.proj, Matrix.diagonal_mul]
    rw [← Web.proj_apply_self, hproj (pairDiskBigon_obj front true false), Web.proj_apply_self]
    rfl
  rw [hval]
  simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, Matrix.diagonal_apply]
  rw [FoamCat.RII.isoC_inv_apply]
  have hAdm : (pairDiskBigonWeb front true false).Adm (pairDiskBigonColor a) :=
    pairDiskBigon_adm_true_false front (pairDiskBigonColor a) rfl rfl
  have hU : ∀ f : Unit → Bool,
      (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).Adm f :=
    fun _ _ hp => (hp ⟨(), rfl⟩).elim
  have hEqInl : pairDiskBigonColor a ∘ Sum.inl =
      FoamCat.RII.expandC ((alternating a ∘ (pairBoundaryEquiv front).symm) ∘ Sum.inl) := by
    funext b
    cases front <;> rcases b with ((_ | _) | (_ | _)) <;>
      simp [pairDiskBigonColor, FoamCat.RII.expandC, alternating, pairBoundaryEquiv_symm_inl]
  have hEqInr : pairDiskBigonColor a ∘ Sum.inr =
      (alternating a ∘ (pairBoundaryEquiv front).symm) ∘ Sum.inr := by
    funext ⟨⟩
    cases front <;> simp [pairDiskBigonColor, alternating, pairBoundaryEquiv_symm_inr]
  simp [hAdm, hU, hEqInl, hEqInr, Web.chi]

private theorem sourceRecut_through (a : Bool) :
    (srcUniformTest (P := P) (k := k) a).entry (srcMixedTest a) sourceRecut.iso.hom.f = 1 := by
  let M : Diagram P k (Fin 3) :=
    stack (stack (first true) (stack (second false) (first false))) (second false)
  let mTest : ThroughTest (P := P) (k := k) a M :=
    ((firstTest a true).stack (survivingPairTest a)).stack (secondTest a false)
  rw [sourceRecut_hom_f, ThroughTest.entry_comp (srcUniformTest a) mTest (srcMixedTest a)]
  have h1 : (srcUniformTest (P := P) (k := k) a).entry mTest
      (stackAssocRecut (first true) survivingPair (second false)).iso.inv.f = 1 :=
    mTest.entry_inv_one (srcUniformTest a)
      (Cx.HEquiv.ofIso (stackAssocRecut (first true) survivingPair (second false)).iso)
      (stackAssocRecut_through a (firstTest a true) (survivingPairTest a) (secondTest a false))
  have h2 : mTest.entry (srcMixedTest a)
      ((stackLeftCtx (second false)).map
        (stackAssocRecut (first true) (second false) (first false)).iso.inv).f = 1 := by
    dsimp only [mTest, srcMixedTest]
    rw [ThroughTest.entry_stackLeft]
    exact (((firstTest a true).stack (secondTest a false)).stack (firstTest a false)).entry_inv_one
      ((firstTest a true).stack (survivingPairTest a))
      (Cx.HEquiv.ofIso (stackAssocRecut (first true) (second false) (first false)).iso)
      (stackAssocRecut_through a (firstTest a true) (secondTest a false) (firstTest a false))
  rw [h1, h2, one_mul]

private theorem midUniformRecut_through (a : Bool) :
    (midUniformR3Test (P := P) (k := k) a).entry (midUniformR2Test a)
      midUniformRecut.iso.hom.f = 1 := by
  let M₁ : Diagram P k (Fin 3) := stack (first true) (stack (first false) survivingPair)
  let M₂ : Diagram P k (Fin 3) := stack (stack (first true) (first false)) survivingPair
  let t₁ : ThroughTest (P := P) (k := k) a M₁ :=
    (firstTest a true).stack ((firstTest a false).stack (survivingPairTest a))
  let t₂ : ThroughTest (P := P) (k := k) a M₂ :=
    ((firstTest a true).stack (firstTest a false)).stack (survivingPairTest a)
  rw [midUniformRecut_hom_f,
    ThroughTest.entry_comp (midUniformR3Test a) t₁ (midUniformR2Test a),
    ThroughTest.entry_comp t₁ t₂ (midUniformR2Test a)]
  have h1 : (midUniformR3Test (P := P) (k := k) a).entry t₁
      ((stackRightCtx (first true)).map
        (stackAssocRecut (first false) (second false) (first false)).iso.hom).f = 1 := by
    dsimp only [midUniformR3Test, t₁]
    rw [ThroughTest.entry_stackRight]
    exact stackAssocRecut_through a (firstTest a false) (secondTest a false) (firstTest a false)
  have h2 : t₁.entry t₂
      (stackAssocRecut (first true) (first false) survivingPair).iso.inv.f = 1 :=
    t₂.entry_inv_one t₁
      (Cx.HEquiv.ofIso (stackAssocRecut (first true) (first false) survivingPair).iso)
      (stackAssocRecut_through a (firstTest a true) (firstTest a false) (survivingPairTest a))
  have h3 : t₂.entry (midUniformR2Test a)
      ((stackLeftCtx survivingPair).map (pairBigonRecut true).iso.inv).f = 1 := by
    dsimp only [t₂, midUniformR2Test]
    rw [ThroughTest.entry_stackLeft]
    exact (pairDiskBigonTest a true).entry_inv_one
      ((firstTest a true).stack (firstTest a false))
      (Cx.HEquiv.ofIso (pairBigonRecut true).iso)
      (pairBigonRecut_through a true)
  rw [h1, h2, h3, one_mul, one_mul]

private theorem midMixedRecut_through (a : Bool) :
    (midMixedR3Test (P := P) (k := k) a).entry (midMixedR2Test a) midMixedRecut.iso.hom.f = 1 := by
  let M : Diagram P k (Fin 3) := stack survivingPair (stack (second true) (second false))
  let tM : ThroughTest (P := P) (k := k) a M :=
    (survivingPairTest a).stack ((secondTest a true).stack (secondTest a false))
  rw [midMixedRecut_hom_f, ThroughTest.entry_comp (midMixedR3Test a) tM (midMixedR2Test a)]
  have h1 : (midMixedR3Test (P := P) (k := k) a).entry tM
      (stackAssocRecut survivingPair (second true) (second false)).iso.hom.f = 1 :=
    stackAssocRecut_through a (survivingPairTest a) (secondTest a true) (secondTest a false)
  have h2 : tM.entry (midMixedR2Test a)
      ((stackRightCtx survivingPair).map (pairBigonRecut false).iso.inv).f = 1 := by
    dsimp only [tM, midMixedR2Test]
    rw [ThroughTest.entry_stackRight]
    exact (pairDiskBigonTest a false).entry_inv_one
      ((secondTest a true).stack (secondTest a false))
      (Cx.HEquiv.ofIso (pairBigonRecut false).iso)
      (pairBigonRecut_through a false)
  rw [h1, h2, one_mul]

private theorem targetRecut_through (a front : Bool) :
    (tgtPairTest (P := P) (k := k) a front).entry (survivingPairTest a)
      (targetRecut front).iso.hom.f = 1 := by
  cases front
  · let M : Diagram P k (Fin 3) := stack survivingPair (.flat strands)
    let tM : ThroughTest (P := P) (k := k) a M := (survivingPairTest a).stack (strandsTest a)
    rw [targetRecut_false_hom_f,
      ThroughTest.entry_comp (tgtPairTest a false) tM (survivingPairTest a)]
    have h1 : (tgtPairTest (P := P) (k := k) a false).entry tM
        ((stackRightCtx survivingPair).map (pairStrandsRecut false).iso.hom).f = 1 := by
      dsimp only [tgtPairTest, tM]
      rw [ThroughTest.entry_stackRight]
      exact pairStrandsRecut_through a false
    have h2 : tM.entry (survivingPairTest a) (stackRightUnitRecut survivingPair).iso.inv.f = 1 :=
      (survivingPairTest a).entry_inv_one tM
        (Cx.HEquiv.ofIso (stackRightUnitRecut survivingPair).iso)
        (stackRightUnitRecut_through a (survivingPairTest a))
    rw [h1, h2, one_mul]
  · let M : Diagram P k (Fin 3) := stack (.flat strands) survivingPair
    let tM : ThroughTest (P := P) (k := k) a M := (strandsTest a).stack (survivingPairTest a)
    rw [targetRecut_true_hom_f,
      ThroughTest.entry_comp (tgtPairTest a true) tM (survivingPairTest a)]
    have h1 : (tgtPairTest (P := P) (k := k) a true).entry tM
        ((stackLeftCtx survivingPair).map (pairStrandsRecut true).iso.hom).f = 1 := by
      dsimp only [tgtPairTest, tM]
      rw [ThroughTest.entry_stackLeft]
      exact pairStrandsRecut_through a true
    have h2 : tM.entry (survivingPairTest a) (stackLeftUnitRecut survivingPair).iso.inv.f = 1 :=
      (survivingPairTest a).entry_inv_one tM
        (Cx.HEquiv.ofIso (stackLeftUnitRecut survivingPair).iso)
        (stackLeftUnitRecut_through a (survivingPairTest a))
    rw [h1, h2, one_mul]

/-- Through-test on either parallel R2 bigon cut (`front = true` or `false`). -/
abbrev midR2Test (a front : Bool) :
    ThroughTest (P := P) (k := k) a ((pairExterior front).plug parallelBigon) :=
  match front with
  | true => midUniformR2Test a
  | false => midMixedR2Test a

private theorem pairEquiv_through (a front : Bool) :
    (midR2Test (P := P) (k := k) a front).entry
      (tgtPairTest a front) (pairEquiv front).hom.f = 1 := by
  cases front
  · change (midMixedR2Test (P := P) (k := k) a).entry (tgtPairTest a false)
      ((stackRightCtx (survivingPair (P := P) (k := k))).map
        (pairDiskEquiv (P := P) (k := k) false).hom).f = 1
    dsimp only [midMixedR2Test, tgtPairTest]
    rw [ThroughTest.entry_stackRight]
    exact pairDiskR2_through a false
  · change (midUniformR2Test (P := P) (k := k) a).entry (tgtPairTest a true)
      ((stackLeftCtx (survivingPair (P := P) (k := k))).map
        (pairDiskEquiv (P := P) (k := k) true).hom).f = 1
    dsimp only [midUniformR2Test, tgtPairTest]
    rw [ThroughTest.entry_stackLeft]
    exact pairDiskR2_through a true

/-! ### 5. Main MM6 through-test and phase comparison theorems (ETW Lemma 4.12) -/

/-- The uniform-R3 path evaluates to `+1` on both alternating pigment tests. -/
theorem uniformPath_through_hom (a : Bool) :
    (srcUniformTest (P := P) (k := k) a).entry (survivingPairTest a) uniformPath.hom.f = 1 := by
  rw [uniformPath_hom_f,
    ThroughTest.entry_comp (srcUniformTest a) (midUniformR3Test a) (survivingPairTest a),
    ThroughTest.entry_comp (midUniformR3Test a) (midUniformR2Test a) (survivingPairTest a),
    ThroughTest.entry_comp (midUniformR2Test a) (tgtPairTest a true) (survivingPairTest a)]
  have h1 : (srcUniformTest (P := P) (k := k) a).entry (midUniformR3Test a)
      negativeStep.hom.f = 1 :=
    (srcUniformTest a).entry_productBlock (midUniformR3Test a) negativeStep.hom.f
      (productBlock_index_eq (negativeStep (P := P) (k := k)).hom.f rfl rfl negStep_block.1)
  rw [h1, midUniformRecut_through a, pairEquiv_through a true, targetRecut_through a true]
  simp

/-- The inverse of the uniform-R3 path evaluates to `+1` on both alternating pigment tests. -/
theorem uniformPath_through_inv (a : Bool) :
    (survivingPairTest (P := P) (k := k) a).entry (srcUniformTest a) uniformPath.inv.f = 1 :=
  (srcUniformTest a).entry_inv_one (survivingPairTest a) uniformPath (uniformPath_through_hom a)

/-- The mixed-R3 path evaluates to `+1` on both alternating pigment tests. -/
theorem mixedPath_through_hom (a : Bool) :
    (srcUniformTest (P := P) (k := k) a).entry (survivingPairTest a) mixedPath.hom.f = 1 := by
  rw [mixedPath_hom_f,
    ThroughTest.entry_comp (srcUniformTest a) (srcMixedTest a) (survivingPairTest a),
    ThroughTest.entry_comp (srcMixedTest a) (midMixedR3Test a) (survivingPairTest a),
    ThroughTest.entry_comp (midMixedR3Test a) (midMixedR2Test a) (survivingPairTest a),
    ThroughTest.entry_comp (midMixedR2Test a) (tgtPairTest a false) (survivingPairTest a)]
  have h2 : (srcMixedTest (P := P) (k := k) a).entry (midMixedR3Test a) mixedStep.hom.f = 1 :=
    (srcMixedTest a).entry_productBlock (midMixedR3Test a) mixedStep.hom.f
      (productBlock_index_eq (mixedStep (P := P) (k := k)).hom.f rfl rfl mixStep_block.1)
  rw [sourceRecut_through a, h2, midMixedRecut_through a, pairEquiv_through a false,
    targetRecut_through a false]
  simp

/-- The inverse of the mixed-R3 path evaluates to `+1` on both alternating pigment tests. -/
theorem mixedPath_through_inv (a : Bool) :
    (survivingPairTest (P := P) (k := k) a).entry (srcUniformTest a) mixedPath.inv.f = 1 :=
  (srcUniformTest a).entry_inv_one (survivingPairTest a) mixedPath (mixedPath_through_hom a)

/-- Exact alternating-colour agreement of both MM6 paths in both time directions. -/
theorem through_comparison (a : Bool) :
    (srcUniformTest (P := P) (k := k) a).entry (survivingPairTest a) uniformPath.hom.f =
      (srcUniformTest (P := P) (k := k) a).entry (survivingPairTest a) mixedPath.hom.f ∧
    (survivingPairTest (P := P) (k := k) a).entry (srcUniformTest a) uniformPath.inv.f =
      (survivingPairTest (P := P) (k := k) a).entry (srcUniformTest a) mixedPath.inv.f :=
  ⟨(uniformPath_through_hom a).trans (mixedPath_through_hom a).symm,
   (uniformPath_through_inv a).trans (mixedPath_through_inv a).symm⟩

/-- Both full MM6 loops evaluate to `+1` on the alternating through-test. -/
theorem loop_through (a : Bool) :
    (srcUniformTest (P := P) (k := k) a).entry (srcUniformTest a) sourceLoop.hom.f = 1 ∧
    (survivingPairTest (P := P) (k := k) a).entry (survivingPairTest a) targetLoop.hom.f = 1 := by
  constructor
  · change (srcUniformTest a).entry (srcUniformTest a) (uniformPath.hom.f ≫ mixedPath.inv.f) = 1
    rw [ThroughTest.entry_comp (srcUniformTest a) (survivingPairTest a) (srcUniformTest a),
      uniformPath_through_hom a, mixedPath_through_inv a, one_mul]
  · change (survivingPairTest a).entry (survivingPairTest a)
      (uniformPath.inv.f ≫ mixedPath.hom.f) = 1
    rw [ThroughTest.entry_comp (survivingPairTest a) (srcUniformTest a) (survivingPairTest a),
      uniformPath_through_inv a, mixedPath_through_hom a, one_mul]

/-- ETW Lemma 4.12 phase determination: any homotopy `uniformPath.hom ~ c • mixedPath.hom`
over a faithful scalar ring forces `c = 1`. -/
theorem phase_eq_one_of_homotopic [FaithfulSMul k R] (c : k)
    (h : Cx.Homotopic (uniformPath (P := P) (k := k)).hom (Cx.smulMap c mixedPath.hom)) :
    c = 1 := by
  apply FaithfulSMul.algebraMap_injective k R
  have he := (srcUniformTest (P := P) (k := k) false).entry_homotopic
    (survivingPairTest false) h
  rw [uniformPath_through_hom false, ThroughTest.entry_smul, mixedPath_through_hom false,
    mul_one] at he
  rw [map_one]
  exact he.symm

/-- ETW Lemma 4.12 phase determination for the inverse direction. -/
theorem inv_phase_eq_one_of_homotopic [FaithfulSMul k R] (c : k)
    (h : Cx.Homotopic (uniformPath (P := P) (k := k)).inv (Cx.smulMap c mixedPath.inv)) :
    c = 1 := by
  apply FaithfulSMul.algebraMap_injective k R
  have he := (survivingPairTest (P := P) (k := k) false).entry_homotopic
    (srcUniformTest false) h
  rw [uniformPath_through_inv false, ThroughTest.entry_smul, mixedPath_through_inv false,
    mul_one] at he
  rw [map_one]
  exact he.symm

private theorem smulMap_one {C : Type} {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    Cx.smulMap (1 : k) f = f :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => one_smul k (f.f i j))

/-- Given local rank-one spanning between the two paths, they are strictly homotopic with
sign `+1`. -/
theorem homotopic_of_span [FaithfulSMul k R]
    (hspan : ∃ c : k, Cx.Homotopic (uniformPath (P := P) (k := k)).hom
      (Cx.smulMap c mixedPath.hom)) :
    Cx.Homotopic (uniformPath (P := P) (k := k)).hom mixedPath.hom := by
  obtain ⟨c, hc⟩ := hspan
  have h1 : c = 1 := phase_eq_one_of_homotopic c hc
  subst h1
  simpa only [smulMap_one] using hc

/-- Given local rank-one spanning for the inverse paths, they are homotopic with sign `+1`. -/
theorem inv_homotopic_of_span [FaithfulSMul k R]
    (hspan : ∃ c : k, Cx.Homotopic (uniformPath (P := P) (k := k)).inv
      (Cx.smulMap c mixedPath.inv)) :
    Cx.Homotopic (uniformPath (P := P) (k := k)).inv mixedPath.inv := by
  obtain ⟨c, hc⟩ := hspan
  have h1 : c = 1 := inv_phase_eq_one_of_homotopic c hc
  subst h1
  simpa only [smulMap_one] using hc

/-- Signed evaluator comparison packaging for the alternating through-entry relation. -/
theorem signedEvaluator_through_comparison (a : Bool) :
    Movie.SignedEvaluatorComparison
      (Iso.refl (commonSource (P := P) (k := k)).complex)
      (Iso.refl survivingPair.complex)
      uniformPath.hom mixedPath.hom
      uniformPath.hom mixedPath.hom
      (fun φ ψ =>
        (srcUniformTest a).entry (survivingPairTest a) φ.f =
          (srcUniformTest a).entry (survivingPairTest a) ψ.f) where
  left := by simp
  right := by simp

/-! ### 6. Exact all-oriented foam block equality on all eight colourings -/

/-- The all-oriented vertex of `commonSource`. -/
abbrev vSrc : (commonSource (P := P) (k := k)).complex.X.ι := (true, ((false, false), false))

/-- The all-oriented vertex of `survivingPair`. -/
abbrev vTgt : (survivingPair (P := P) (k := k)).complex.X.ι := (false, false)

/-- Straight-strand extension of a three-strand colouring on `commonSource.complex.X.X vSrc`. -/
def srcOrientedState (c : Fin 3 → Bool) :
    ((commonSource (P := P) (k := k)).complex.X.X vSrc).E → Bool :=
  Sum.elim c (Sum.elim (Sum.elim c c) c)

/-- Straight-strand extension of a three-strand colouring on `survivingPair.complex.X.X vTgt`. -/
def tgtOrientedState (c : Fin 3 → Bool) :
    ((survivingPair (P := P) (k := k)).complex.X.X vTgt).E → Bool :=
  Sum.elim c c

private def SendsTo {X Y : FoamCat P k (Fin 3)} (f : X ⟶ Y) (σ : X.E → Bool) (τ : Y.E → Bool) :
    Prop :=
  ∀ t, f.val σ t = Web.chi (t = τ)

private theorem SendsTo.eval {X Y : FoamCat P k (Fin 3)} {f : X ⟶ Y} {σ : X.E → Bool}
    {τ : Y.E → Bool} (h : SendsTo f σ τ) : f.val σ τ = 1 :=
  (h τ).trans (Web.chi_pos rfl)

private theorem SendsTo.comp {X Y Z : FoamCat P k (Fin 3)} {f : X ⟶ Y} {g : Y ⟶ Z}
    {σ : X.E → Bool} {ξ : Y.E → Bool} {τ : Z.E → Bool}
    (hf : SendsTo f σ ξ) (hg : SendsTo g ξ τ) : SendsTo (f ≫ g) σ τ := by
  intro t
  rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single ξ]
  · rw [hf ξ, Web.chi_pos rfl, one_mul, hg t]
  · intro u _ hu; rw [hf u, Web.chi_neg hu, zero_mul]
  · simp

private theorem SendsTo.id {X : FoamCat P k (Fin 3)} {σ : X.E → Bool} (hA : X.web.Adm σ) :
    SendsTo (𝟙 X) σ σ := by
  intro t
  rw [FoamCat.id_val]
  by_cases h : t = σ
  · subst h; rw [Web.proj_apply_self, Web.chi_pos hA, Web.chi_pos rfl]
  · rw [Web.proj_apply_ne _ (Ne.symm h), Web.chi_neg h]

private theorem SendsTo.adm_target [Nontrivial R] {X Y : FoamCat P k (Fin 3)} {f : X ⟶ Y}
    {σ : X.E → Bool} {τ : Y.E → Bool} (hf : SendsTo f σ τ) : Y.web.Adm τ := by
  have hne : f.val σ τ ≠ 0 := by rw [hf.eval]; exact one_ne_zero
  exact (f.property.supported σ τ hne).2.1

private theorem SendsTo.stack {X X' Y Y' : FoamCat P k (Fin 3)} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {σ₁ : X.E → Bool} {τ₁ : X'.E → Bool} {σ₂ : Y.E → Bool} {τ₂ : Y'.E → Bool}
    (hf : SendsTo f σ₁ τ₁) (hg : SendsTo g σ₂ τ₂)
    (hAdm : (stackWeb X.web Y.web).Adm (Sum.elim σ₁ σ₂)) :
    SendsTo (stackHom f g) (Sum.elim σ₁ σ₂) (Sum.elim τ₁ τ₂) := by
  intro t
  have h1 : Sum.elim σ₁ σ₂ ∘ Sum.inl = σ₁ := rfl
  have h2 : Sum.elim σ₁ σ₂ ∘ Sum.inr = σ₂ := rfl
  rw [stackHom_val, h1, h2, Web.chi_pos hAdm, one_mul, hf (t ∘ Sum.inl), hg (t ∘ Sum.inr),
    Web.chi_mul_chi]
  apply Web.chi_congr
  constructor
  · rintro ⟨ha, hb⟩; funext x; rcases x with a | a
    · exact congrFun ha a
    · exact congrFun hb a
  · intro h; subst h; exact ⟨rfl, rfl⟩

private theorem SendsTo.of_productBlock {X Y : FoamCat P k (Fin 3)} {f : X ⟶ Y}
    (hf : ProductBlock f) (σ : X.E → Bool) (τ : Y.E → Bool)
    (hAdm : X.web.Adm σ)
    (heq : ∀ h : X = Y, τ ∘ cast (congrArg FoamCat.E h) = σ) :
    SendsTo f σ τ := by
  obtain ⟨rfl, rfl⟩ := hf
  have hστ : τ = σ := heq rfl
  subst hστ
  exact SendsTo.id hAdm

private theorem SendsTo.of_productBlock_id {E : Type} {X Y : FoamCat P k (Fin 3)} {f : X ⟶ Y}
    (hf : ProductBlock f) {σ : X.E → Bool} {τ : Y.E → Bool}
    (hX : X.E = E) (hY : Y.E = E) (g : E → Bool)
    (hσ : ∀ x, σ x = g (cast hX x)) (hτ : ∀ y, τ y = g (cast hY y))
    (hAdm : X.web.Adm σ) :
    SendsTo f σ τ := by
  obtain ⟨rfl, rfl⟩ := hf
  have hστ : τ = σ := funext fun x => (hτ x).trans (hσ x).symm
  subst hστ
  exact SendsTo.id hAdm

private theorem survivingPair_oriented_adm
    (τ : ((survivingPair (P := P) (k := k)).complex.X.X vTgt).E → Bool) :
    ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web.Adm τ ↔
      ∃ c : Fin 3 → Bool, τ = tgtOrientedState c := by
  constructor
  · intro h
    refine ⟨τ ∘ Sum.inl, ?_⟩
    funext x
    rcases x with c | c
    · rfl
    · have hse := stack_seam (U := ((second (P := P) (k := k) false).complex.X.X false).web)
        (V := ((first (P := P) (k := k) false).complex.X.X false).web) h
      have hc := congrFun hse c
      fin_cases c <;> exact hc.symm
  · rintro ⟨c, rfl⟩
    change (stackWeb (strands (P := P) (k := k)).web strands.web).Adm (Sum.elim c c)
    refine (Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr
      (Web.tensor_adm.mpr ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, fun _ hp => (hp ⟨_, rfl⟩).elim⟩), ?_⟩
    rintro (i | i) hi <;> rw [Web.reglue_bdIn] <;> fin_cases i <;> rfl

private theorem commonSource_oriented_adm
    (σ : ((commonSource (P := P) (k := k)).complex.X.X vSrc).E → Bool) :
    ((commonSource (P := P) (k := k)).complex.X.X vSrc).web.Adm σ ↔
      ∃ c : Fin 3 → Bool, σ = srcOrientedState c := by
  change (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
    ((rightSigned (P := P) (k := k) false false false).complex.X.X
      ((false, false), false)).web).Adm σ ↔ _
  rw [first_true_web]
  constructor
  · intro h
    have hR : ((rightSigned (P := P) (k := k) false false false).complex.X.X
        ((false, false), false)).web.Adm (σ ∘ Sum.inr) := stackWeb_adm_right h
    have hRL : (stackWeb (strands (P := P) (k := k)).web strands.web).Adm
        ((σ ∘ Sum.inr) ∘ Sum.inl) := stackWeb_adm_left hR
    have h1 := stack_seam h
    have h2 := stack_seam hR
    have h3 := stack_seam hRL
    refine ⟨σ ∘ Sum.inl, ?_⟩
    have e1 : (σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl = σ ∘ Sum.inl := by
      funext i
      have hi := congrFun h1 i
      have htop : cutColors true ((rightSigned (P := P) (k := k) false false false).complex.X.X
          ((false, false), false)).web (σ ∘ Sum.inr) =
          cutColors true (strands (P := P) (k := k)).web ((σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl) :=
        (stack_top _ _ _).trans (stack_top _ _ _)
      rw [htop] at hi; fin_cases i <;> exact hi.symm
    have e2 : (σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr = σ ∘ Sum.inl := by
      funext i
      have hi := congrFun h3 i
      have hi' : ((σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl) i = ((σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr) i :=
        by fin_cases i <;> exact hi
      exact hi'.symm.trans (congrFun e1 i)
    have e3 : (σ ∘ Sum.inr) ∘ Sum.inr = σ ∘ Sum.inl := by
      funext i
      have hi := congrFun h2 i
      have hbot : cutColors false (stackWeb (strands (P := P) (k := k)).web strands.web)
          ((σ ∘ Sum.inr) ∘ Sum.inl) =
          cutColors false (strands (P := P) (k := k)).web ((σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr) :=
        stack_bottom _ _ _
      change cutColors false (stackWeb (strands (P := P) (k := k)).web strands.web)
        ((σ ∘ Sum.inr) ∘ Sum.inl) i = _ at hi
      rw [hbot] at hi
      have hi' : ((σ ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inr) i = ((σ ∘ Sum.inr) ∘ Sum.inr) i :=
        by fin_cases i <;> exact hi
      exact hi'.symm.trans (congrFun e2 i)
    funext x
    rcases x with i | ((i | i) | i)
    · rfl
    · exact congrFun e1 i
    · exact congrFun e2 i
    · exact congrFun e3 i
  · rintro ⟨c, rfl⟩
    let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
    have h2 : (stackWeb S S).Adm (Sum.elim c c) :=
      (survivingPair_oriented_adm (P := P) (k := k) (tgtOrientedState c)).mpr ⟨c, rfl⟩
    have h3 : (stackWeb (stackWeb S S) S).Adm (Sum.elim (Sum.elim c c) c) := by
      refine (Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr
        (Web.tensor_adm.mpr ⟨h2, fun _ hp => (hp ⟨_, rfl⟩).elim⟩), ?_⟩
      rintro (i | i) hi <;> rw [Web.reglue_bdIn] <;> fin_cases i
      all_goals first | exact (hi (by decide)).elim | rfl |
        exact congrArg (Sum.elim c c) (stackWeb_next_upper S S _)
    refine (Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr
      (Web.tensor_adm.mpr ⟨fun _ hp => (hp ⟨_, rfl⟩).elim, h3⟩), ?_⟩
    rintro (i | i) hi <;> rw [Web.reglue_bdIn] <;> fin_cases i
    all_goals first | exact (hi (by decide)).elim | rfl |
      exact congrArg (Sum.elim (Sum.elim c c) c)
        ((stackWeb_next_lower (stackWeb S S) S 2).trans
          (congrArg Sum.inl (stackWeb_next_lower S S 2)))

private theorem commonSource_bdOut (c : Fin 3 → Bool) :
    ((commonSource (P := P) (k := k)).complex.X.X vSrc).web.bdOut (srcOrientedState c) = c := by
  funext i; fin_cases i <;> rfl

private theorem survivingPair_bdOut (c : Fin 3 → Bool) :
    ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web.bdOut (tgtOrientedState c) = c := by
  funext i; fin_cases i <;> rfl

private def pairDiskBigonState (front : Bool) (c : Fin 3 → Bool) :
    (Bool ⊕ Bool) ⊕ Unit → Bool
  | .inr () => c (if front then 1 else 0)
  | .inl (.inl false) => c 2
  | .inl (.inl true) => c (if front then 0 else 1)
  | .inl (.inr false) => c (if front then 0 else 1)
  | .inl (.inr true) => c 2

private theorem pairDiskBigonState_adm (front : Bool) (c : Fin 3 → Bool) :
    (pairDiskBigonWeb front true false).Adm (pairDiskBigonState front c) :=
  pairDiskBigon_adm_true_false front (pairDiskBigonState front c) rfl rfl

private theorem pairBigonTerm_sendsTo (front : Bool) (c : Fin 3 → Bool) :
    let s := pairDiskBigonState front c ∘
      cast (congrArg FoamCat.E (pairDiskBigon_obj (P := P) (k := k) front true false))
    let t := (Sum.elim c c) ∘
      cast (congrArg FoamCat.E (stackedBigon_obj (P := P) (k := k) front true false))
    SendsTo (pairBigonTerm (P := P) (k := k) front ((true, false), ())).iso.hom s t ∧
    SendsTo (pairBigonTerm (P := P) (k := k) front ((true, false), ())).iso.inv t s := by
  intro s t
  have htr : ∀ {X Y X' Y' : FoamCat P k (Fin 3)} (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y')
      (a : X'.E → Bool) (b : Y'.E → Bool),
      (eqToHom hX ≫ f ≫ eqToHom hY.symm).val
        (a ∘ cast (congrArg FoamCat.E hX)) (b ∘ cast (congrArg FoamCat.E hY)) = f.val a b := by
    intro _ _ _ _ hX hY f a b; cases hX; cases hY; simp; rfl
  have hExt : Sum.elim c c = extendPairBigon front (pairDiskBigonState front c) := by
    funext x; cases front <;> rcases x with i | i <;> fin_cases i <;>
      simp [extendPairBigon, pairDiskBigonState, pairBigonArcEquiv, Web.extend]
  have hAdm := pairDiskBigonState_adm front c
  constructor
  · intro u
    let u' : Fin 3 ⊕ Fin 3 → Bool :=
      u ∘ cast (congrArg FoamCat.E (stackedBigon_obj (P := P) (k := k) front true false)).symm
    have hu : u = u' ∘ cast (congrArg FoamCat.E (stackedBigon_obj front true false)) := by
      funext x; simp [u']
    rw [hu]
    change (eqToHom (pairDiskBigon_obj front true false) ≫
      (pairBigonSlotRecut front true false).iso.hom ≫
      eqToHom (stackedBigon_obj front true false).symm).val _ _ = _
    rw [htr (pairDiskBigon_obj front true false) (stackedBigon_obj front true false),
      pairBigonSlotRecut_val]
    rw [Web.chi_congr (show ((pairDiskBigonWeb front true false).Adm (pairDiskBigonState front c) ∧
        u' = extendPairBigon front (pairDiskBigonState front c)) ↔
        u' ∘ cast (congrArg FoamCat.E (stackedBigon_obj front true false)) = t from by
      rw [← hExt]
      constructor
      · rintro ⟨_, h⟩; rw [h]
      · intro h; refine ⟨hAdm, ?_⟩; funext x
        have hx := congrFun h (cast (congrArg FoamCat.E (stackedBigon_obj front true false)).symm x)
        simpa [t] using hx)]
  · intro u
    let u' : (Bool ⊕ Bool) ⊕ Unit → Bool :=
      u ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj (P := P) (k := k) front true false)).symm
    have hu : u = u' ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)) := by
      funext x; simp [u']
    rw [hu]
    have hinv : (pairBigonTerm (P := P) (k := k) front ((true, false), ())).iso.inv =
        eqToHom (stackedBigon_obj front true false) ≫
          (pairBigonSlotRecut front true false).iso.inv ≫
          eqToHom (pairDiskBigon_obj front true false).symm := by
      simp only [pairBigonTerm, FoamCat.WebRecut.iso, Iso.trans_inv, eqToIso.inv, Category.assoc]
    rw [hinv, htr (stackedBigon_obj front true false) (pairDiskBigon_obj front true false),
      webRecut_inv_val, Matrix.transpose_apply, pairBigonSlotRecut_val]
    apply Web.chi_congr
    have hE : u' ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)) = s ↔
        u' = pairDiskBigonState front c := by
      constructor
      · intro h; funext x
        have hx := congrFun h
          (cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)).symm x)
        simpa [s] using hx
      · intro h; rw [h]
    rw [hE]
    constructor
    · rintro ⟨_, hExt'⟩
      funext x
      cases front <;> rcases x with (((_ | _) | (_ | _)) | ⟨⟩)
      all_goals first
        | exact (congrFun hExt' (.inl 2)).symm
        | exact (congrFun hExt' (.inl 0)).symm
        | exact (congrFun hExt' (.inl 1)).symm
        | exact (congrFun hExt' (.inr 0)).symm
        | exact (congrFun hExt' (.inr 1)).symm
        | exact (congrFun hExt' (.inr 2)).symm
    · intro h; rw [h]; exact ⟨hAdm, hExt⟩

private theorem pairDiskR2_sendsTo (front : Bool) (c : Fin 3 → Bool) :
    let s := pairDiskBigonState front c ∘
      cast (congrArg FoamCat.E (pairDiskBigon_obj (P := P) (k := k) front true false))
    let t := c ∘ (pairBoundaryEquiv front).symm
    SendsTo ((pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())) s t ∧
    SendsTo ((pairDiskEquiv (P := P) (k := k) front).inv.f ((), ()) ((true, false), ())) t s := by
  intro s t
  have hAdm := pairDiskBigonState_adm front c
  have hU : ∀ f : Unit → Bool,
      (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).Adm f :=
    fun _ _ hp => (hp ⟨(), rfl⟩).elim
  have hC1 : (pairDiskBigonState front c ∘ Sum.inl) = FoamCat.RII.expandC (t ∘ Sum.inl) := by
    funext b; cases front <;> rcases b with ((_ | _) | (_ | _)) <;>
      simp [pairDiskBigonState, FoamCat.RII.expandC, t, pairBoundaryEquiv_symm_inl]
  have hC2 : (pairDiskBigonState front c ∘ Sum.inr) = t ∘ Sum.inr := by
    funext ⟨⟩; cases front <;> simp [pairDiskBigonState, t, pairBoundaryEquiv_symm_inr]
  constructor
  · intro u
    have h1 : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y)
        (g : X ⟶ ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ()))
        (a : Y.E → Bool),
        g.val (a ∘ cast (congrArg FoamCat.E h)) u = (eqToHom h.symm ≫ g).val a u := by
      intro X Y h g a; cases h; simp; rfl
    rw [h1 (pairDiskBigon_obj front true false)]
    have hval0 : (eqToHom (pairDiskBigon_obj (P := P) (k := k) front true false).symm ≫
        (pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())).val
          (pairDiskBigonState front c) u =
        ((pairDiskBigonWeb front true false).proj ⬝
          Web.tmul (FoamCat.RII.isoC (P := P) (k := k)).inv.val
            (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj)
          (pairDiskBigonState front c) u := by
      have hproj : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y) (a : Y.E → Bool),
          X.web.proj (R := R) (a ∘ cast (congrArg FoamCat.E h))
              (a ∘ cast (congrArg FoamCat.E h)) =
            Y.web.proj (R := R) a a := by intro X Y h a; cases h; rfl
      rw [← h1 (pairDiskBigon_obj front true false), pairDiskEquiv_hom_val]
      simp only [Web.proj, Matrix.diagonal_mul]
      rw [← Web.proj_apply_self, hproj (pairDiskBigon_obj front true false), Web.proj_apply_self]
      rfl
    have hval : (eqToHom (pairDiskBigon_obj (P := P) (k := k) front true false).symm ≫
        (pairDiskEquiv (P := P) (k := k) front).hom.f ((true, false), ()) ((), ())).val
          (pairDiskBigonState front c) u =
        Web.chi ((pairDiskBigonWeb front true false).Adm (pairDiskBigonState front c)) *
          (Web.chi (pairDiskBigonState front c ∘ Sum.inl = FoamCat.RII.expandC (u ∘ Sum.inl)) *
            (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj
              (pairDiskBigonState front c ∘ Sum.inr) (u ∘ Sum.inr)) := by
      rw [hval0]
      simp only [Web.proj, Matrix.diagonal_mul, Web.tmul, FoamCat.RII.isoC_inv_apply]
    rw [hval, Web.chi_pos hAdm, one_mul]
    by_cases hu : u = t
    · rw [hu]; simp [hC1, hC2, Web.proj_apply_self, hU, Web.chi]
    · have hne : ¬(pairDiskBigonState front c ∘ Sum.inl = FoamCat.RII.expandC (u ∘ Sum.inl) ∧
          pairDiskBigonState front c ∘ Sum.inr = u ∘ Sum.inr) := by
        rintro ⟨ha, hb⟩; apply hu; funext (x : Bool ⊕ Unit)
        have h1' := congrFun ha (.inl true)
        have h2' := congrFun ha (.inr true)
        have h3' := congrFun hb ()
        dsimp only [t, Function.comp_apply]
        cases front <;> rcases x with ((_ | _) | ⟨⟩)
        · rw [pairBoundaryEquiv_symm_inl]
          simpa [pairDiskBigonState, FoamCat.RII.expandC] using h1'.symm
        · rw [pairBoundaryEquiv_symm_inl]
          simpa [pairDiskBigonState, FoamCat.RII.expandC] using h2'.symm
        · rw [pairBoundaryEquiv_symm_inr]
          simpa [pairDiskBigonState] using h3'.symm
        · rw [pairBoundaryEquiv_symm_inl]
          simpa [pairDiskBigonState, FoamCat.RII.expandC] using h1'.symm
        · rw [pairBoundaryEquiv_symm_inl]
          simpa [pairDiskBigonState, FoamCat.RII.expandC] using h2'.symm
        · rw [pairBoundaryEquiv_symm_inr]
          simpa [pairDiskBigonState] using h3'.symm
      by_cases ha : pairDiskBigonState front c ∘ Sum.inl = FoamCat.RII.expandC (u ∘ Sum.inl)
      · rw [Web.proj_apply_ne _ (fun h => hne ⟨ha, h⟩)]; simp [Web.chi, hu]
      · simp [Web.chi, ha, hu]
  · intro u
    let u' : (Bool ⊕ Bool) ⊕ Unit → Bool :=
      u ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj (P := P) (k := k) front true false)).symm
    have hu : u = u' ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)) := by
      funext x; simp [u']
    have h1 : ∀ {X Y : FoamCat P k (Fin 3)} (h : X = Y)
        (g : ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ()) ⟶ X)
        (b : Y.E → Bool),
        g.val t (b ∘ cast (congrArg FoamCat.E h)) = (g ≫ eqToHom h).val t b := by
      intro X Y h g b; cases h; simp; rfl
    rw [hu, h1 (pairDiskBigon_obj front true false)]
    have hout : ∀ i : Fin 3,
        (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.out i =
          pairBoundaryEquiv front i := by
      intro i; cases front <;> fin_cases i <;> rfl
    have hAdmT : (((pairDisk (P := P) (k := k) front).plug r2Strands).complex.X.X ((), ())).web.Adm
        t := fun p hp => (hp ⟨(pairBoundaryEquiv front).symm p, by
          rw [hout, (pairBoundaryEquiv front).apply_symm_apply]⟩).elim
    have hval0 : ((pairDiskEquiv (P := P) (k := k) front).inv.f ((), ()) ((true, false), ()) ≫
        eqToHom (pairDiskBigon_obj front true false)).val t u' =
        (Web.tmul (FoamCat.RII.isoC (P := P) (k := k)).hom.val
          (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj) t u' := by
      rw [← h1 (pairDiskBigon_obj front true false), pairDiskEquiv_inv_val]
      simp only [Web.proj, Matrix.diagonal_mul, hAdmT, Web.chi_pos, one_mul]
      rfl
    have hval : ((pairDiskEquiv (P := P) (k := k) front).inv.f ((), ()) ((true, false), ()) ≫
        eqToHom (pairDiskBigon_obj front true false)).val t u' =
        Web.chi (u' ∘ Sum.inl = FoamCat.RII.expandC (t ∘ Sum.inl)) *
          (⟨1, Function.Embedding.refl Unit⟩ : Web Unit Unit).proj
            (t ∘ Sum.inr) (u' ∘ Sum.inr) := by
      rw [hval0]
      simp only [Web.tmul, FoamCat.RII.isoC_hom_apply]
    rw [hval]
    have hE : u' ∘ cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)) = s ↔
        u' = pairDiskBigonState front c := by
      constructor
      · intro h; funext x
        have hx := congrFun h
          (cast (congrArg FoamCat.E (pairDiskBigon_obj front true false)).symm x)
        simpa [s] using hx
      · intro h; rw [h]
    rw [Web.chi_congr hE]
    by_cases hu' : u' = pairDiskBigonState front c
    · rw [hu']; simp [hC1, hC2, Web.proj_apply_self, hU, Web.chi]
    · by_cases ha : u' ∘ Sum.inl = FoamCat.RII.expandC (t ∘ Sum.inl)
      · have hb : t ∘ Sum.inr ≠ u' ∘ Sum.inr := by
          intro h; apply hu'; funext x; rcases x with a | a
          · exact (congrFun ha a).trans (congrFun hC1 a).symm
          · exact (congrFun h a).symm.trans (congrFun hC2 a).symm
        rw [Web.proj_apply_ne _ hb]; simp [Web.chi, hu']
      · simp [Web.chi, ha, hu']

private theorem stackAssoc_sendsTo {X Y Z : FoamCat P k (Fin 3)}
    (σ₁ : X.E → Bool) (σ₂ : Y.E → Bool) (σ₃ : Z.E → Bool)
    (hAdmL : (stackWeb (stackWeb X.web Y.web) Z.web).Adm (Sum.elim (Sum.elim σ₁ σ₂) σ₃)) :
    SendsTo (stackAssocWebRecut X Y Z).iso.hom
      (Sum.elim (Sum.elim σ₁ σ₂) σ₃) (Sum.elim σ₁ (Sum.elim σ₂ σ₃)) ∧
    SendsTo (stackAssocWebRecut X Y Z).iso.inv
      (Sum.elim σ₁ (Sum.elim σ₂ σ₃)) (Sum.elim (Sum.elim σ₁ σ₂) σ₃) := by
  have hcomp : Sum.elim σ₁ (Sum.elim σ₂ σ₃) ∘ sumAssoc X.E Y.E Z.E =
      Sum.elim (Sum.elim σ₁ σ₂) σ₃ := by funext x; rcases x with ((a | a) | a) <;> rfl
  constructor
  · intro t
    rw [stackAssocWebRecut_val]
    simp only [Web.relabelMat, hAdmL, true_and]
    apply Web.chi_congr
    constructor
    · intro h; funext x; rcases x with a | (a | a)
      · exact congrFun h (.inl (.inl a))
      · exact congrFun h (.inl (.inr a))
      · exact congrFun h (.inr a)
    · intro h; subst h; exact hcomp
  · intro t
    rw [webRecut_inv_val, Matrix.transpose_apply, stackAssocWebRecut_val]
    apply Web.chi_congr
    constructor
    · rintro ⟨_, h⟩; rw [← h, hcomp]
    · intro h; subst h; exact ⟨hAdmL, hcomp⟩

private theorem pairStrands_sendsTo (front : Bool) (c : Fin 3 → Bool) :
    SendsTo ((pairStrandsRecut (P := P) (k := k) front).term ((), ())).iso.hom
      (c ∘ (pairBoundaryEquiv front).symm) c ∧
    SendsTo ((pairStrandsRecut (P := P) (k := k) front).term ((), ())).iso.inv
      c (c ∘ (pairBoundaryEquiv front).symm) := by
  constructor
  · intro t
    rw [pairStrandsRecut_val]
    apply Web.chi_congr
    constructor
    · intro h; funext i; have := congrFun h (pairBoundaryEquiv front i); simpa using this
    · intro h; subst h; rfl
  · intro t
    rw [webRecut_inv_val, Matrix.transpose_apply, pairStrandsRecut_val]
    simp [eq_comm]

private theorem stackLeftUnit_sendsTo (c : Fin 3 → Bool) :
    SendsTo (stackLeftUnitWebRecut ((survivingPair (P := P) (k := k)).complex.X.X vTgt)).iso.hom
      (tgtOrientedState c) (Sum.elim c (tgtOrientedState c)) ∧
    SendsTo (stackLeftUnitWebRecut ((survivingPair (P := P) (k := k)).complex.X.X vTgt)).iso.inv
      (Sum.elim c (tgtOrientedState c)) (tgtOrientedState c) := by
  have hAdm := (survivingPair_oriented_adm (P := P) (k := k) (tgtOrientedState c)).mpr ⟨c, rfl⟩
  have hExt : Sum.elim c (tgtOrientedState c) =
      extendStackLeft ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web
        (tgtOrientedState c) := by
    let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
    change Sum.elim c (Sum.elim c c) = extendStackLeft (stackWeb S S) (Sum.elim c c)
    funext x; rcases x with i | (i | i) <;> fin_cases i <;>
      first | rfl | (simp [extendStackLeft, Web.bdIn, stackWeb_out, stackWeb_next_lower]; rfl)
  constructor
  · intro t; rw [stackLeftUnitWebRecut_val]; simp [hAdm, ← hExt]
  · intro t; rw [webRecut_inv_val, Matrix.transpose_apply, stackLeftUnitWebRecut_val]
    apply Web.chi_congr
    constructor
    · rintro ⟨_, h⟩; funext x; exact (congrFun h (.inr x)).symm
    · intro h; subst h; exact ⟨hAdm, hExt⟩

private theorem stackRightUnit_sendsTo (c : Fin 3 → Bool) :
    SendsTo (stackRightUnitWebRecut ((survivingPair (P := P) (k := k)).complex.X.X vTgt)).iso.hom
      (tgtOrientedState c) (Sum.elim (tgtOrientedState c) c) ∧
    SendsTo (stackRightUnitWebRecut ((survivingPair (P := P) (k := k)).complex.X.X vTgt)).iso.inv
      (Sum.elim (tgtOrientedState c) c) (tgtOrientedState c) := by
  have hAdm := (survivingPair_oriented_adm (P := P) (k := k) (tgtOrientedState c)).mpr ⟨c, rfl⟩
  have hExt : Sum.elim (tgtOrientedState c) c =
      extendStackRight ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web
        (tgtOrientedState c) := by
    let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
    change Sum.elim (Sum.elim c c) c = extendStackRight (stackWeb S S) (Sum.elim c c)
    funext x; rcases x with (i | i) | i <;> fin_cases i <;>
      first | rfl | (simp [extendStackRight, Web.bdIn, stackWeb_out, stackWeb_next_upper]; rfl)
  constructor
  · intro t; rw [stackRightUnitWebRecut_val]; simp [hAdm, ← hExt]
  · intro t; rw [webRecut_inv_val, Matrix.transpose_apply, stackRightUnitWebRecut_val]
    apply Web.chi_congr
    constructor
    · rintro ⟨_, h⟩; funext x; exact (congrFun h (.inl x)).symm
    · intro h; subst h; exact ⟨hAdm, hExt⟩

private theorem tripleNegLeft_deg (a b c : Bool) :
    ((tripleExterior (P := P) (k := k) false).plug
      (leftSigned false false false)).complex.deg (true, ((a, b), c)) =
      0 + (((if a then (1 : ℤ) else 0) + (if b then 1 else 0)) + (if c then 1 else 0)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem negativeStep_hom_ne_left {i j} {s t : Bool} (h : s ≠ t) :
    (negativeStep (P := P) (k := k)).hom.f (s, i) (t, j) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map ((𝟙 (first (P := P) (k := k) true).complex.X) s t) _)) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem negativeStep_inv_ne_left {i j} {s t : Bool} (h : s ≠ t) :
    (negativeStep (P := P) (k := k)).inv.f (s, i) (t, j) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map ((𝟙 (first (P := P) (k := k) true).complex.X) s t) _)) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem mixedStep_hom_ne_right {i j} {s t : Bool} (h : s ≠ t) :
    (mixedStep (P := P) (k := k)).hom.f (i, s) (j, t) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map _ ((𝟙 (second (P := P) (k := k) false).complex.X) s t))) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem mixedStep_inv_ne_right {i j} {s t : Bool} (h : s ≠ t) :
    (mixedStep (P := P) (k := k)).inv.f (i, s) (j, t) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map _ ((𝟙 (second (P := P) (k := k) false).complex.X) s t))) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem negativeStep_vSrc_unique
    (u : ((tripleExterior (P := P) (k := k) false).plug
      (leftSigned false false false)).complex.X.ι)
    (hu : u ≠ (true, ((false, false), false))) :
    (negativeStep (P := P) (k := k)).hom.f vSrc u = 0 := by
  rcases u with ⟨s, ⟨⟨a, b⟩, c⟩⟩
  by_cases hs : s = true
  · subst s
    by_contra hn
    have hdeg := (negativeStep (P := P) (k := k)).hom.deg vSrc (true, ((a, b), c)) hn
    have hv : (commonSource (P := P) (k := k)).complex.deg vSrc = 0 := rfl
    rw [hv, add_zero, tripleNegLeft_deg] at hdeg
    cases a <;> cases b <;> cases c
    · exact hu rfl
    all_goals exact (by decide : _ ≠ (0 : ℤ)) hdeg
  · exact negativeStep_hom_ne_left (Ne.symm hs)

private theorem mat_comp_eq_single {C : Type} {X Y Z : Mat_ (FoamCat P k C)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (l : Z.ι) (j₀ : Y.ι)
    (h : ∀ j, j ≠ j₀ → f i j ≫ g j l = 0) :
    (f ≫ g) i l = f i j₀ ≫ g j₀ l := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j₀ (fun j _ hj => h j hj) (by simp)]

private theorem mat_comp_single {C : Type} {X Y Z : Mat_ (FoamCat P k C)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {i : X.ι} {l : Z.ι} (j₀ : Y.ι)
    {rhs : X.X i ⟶ Z.X l}
    (h0 : ∀ j, j ≠ j₀ → f i j ≫ g j l = 0)
    (h1 : f i j₀ ≫ g j₀ l = rhs) :
    (f ≫ g) i l = rhs :=
  (mat_comp_eq_single f g i l j₀ h0).trans h1

private theorem ctx_right_map {C D E F : Type} (θ : Perm (D ⊕ E)) (g : F ↪ D ⊕ E)
    (upper : Diagram P k D) (inner : DiagramContext P k C E)
    {X Y : Diagram P k C} (f : X.complex ⟶ Y.complex) :
    (DiagramContext.close g (.reglue θ (.right upper inner))).map f =
      (DiagramContext.close g (.reglue θ (.right upper .hole))).map (inner.map f) := rfl

private theorem ctx_left_map {C D E F : Type} (θ : Perm (D ⊕ E)) (g : F ↪ D ⊕ E)
    (inner : DiagramContext P k C D) (lower : Diagram P k E)
    {X Y : Diagram P k C} (f : X.complex ⟶ Y.complex) :
    (DiagramContext.close g (.reglue θ (.left inner lower))).map f =
      (DiagramContext.close g (.reglue θ (.left .hole lower))).map (inner.map f) := rfl

private theorem pairEquiv_false_hom_eq :
    (pairEquiv (P := P) (k := k) false).hom =
      (stackRightCtx survivingPair).map (pairDiskEquiv false).hom := by
  let φ : (parallelBigon (P := P) (k := k)).complex ⟶ r2Strands.complex :=
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).hom
  exact ctx_right_map (sumComm (Fin 3) (Fin 3)) stackingBoundary survivingPair (pairDisk false) φ

private theorem pairEquiv_false_inv_eq :
    (pairEquiv (P := P) (k := k) false).inv =
      (stackRightCtx survivingPair).map (pairDiskEquiv false).inv := by
  let φ : (r2Strands (P := P) (k := k)).complex ⟶ parallelBigon.complex :=
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).inv
  exact ctx_right_map (sumComm (Fin 3) (Fin 3)) stackingBoundary survivingPair (pairDisk false) φ

private theorem pairEquiv_true_hom_eq :
    (pairEquiv (P := P) (k := k) true).hom =
      (stackLeftCtx survivingPair).map (pairDiskEquiv true).hom := by
  let φ : (parallelBigon (P := P) (k := k)).complex ⟶ r2Strands.complex :=
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).hom
  exact ctx_left_map (sumComm (Fin 3) (Fin 3)) stackingBoundary (pairDisk true) survivingPair φ

private theorem pairEquiv_true_inv_eq :
    (pairEquiv (P := P) (k := k) true).inv =
      (stackLeftCtx survivingPair).map (pairDiskEquiv true).inv := by
  let φ : (r2Strands (P := P) (k := k)).complex ⟶ parallelBigon.complex :=
    (FoamCat.RII.Parallel.equiv (P := P) (k := k)).inv
  exact ctx_left_map (sumComm (Fin 3) (Fin 3)) stackingBoundary (pairDisk true) survivingPair φ

private theorem stackLeft_map_diag {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (i : A.complex.X.ι) (j : B.complex.X.ι) (u : D.complex.X.ι) :
    ((stackLeftCtx D).map f).f (i, u) (j, u) = stackHom (f.f i j) (𝟙 (D.complex.X.X u)) := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map (f.f i j) ((𝟙 D.complex.X) u u))) = _
  rw [Mat_.id_apply_self]
  rfl

private theorem stackRight_map_diag {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (u : D.complex.X.ι) (i : A.complex.X.ι) (j : B.complex.X.ι) :
    ((stackRightCtx D).map f).f (u, i) (u, j) = stackHom (𝟙 (D.complex.X.X u)) (f.f i j) := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map ((𝟙 D.complex.X) u u) (f.f i j))) = _
  rw [Mat_.id_apply_self]
  rfl

private theorem cubeRecut_hom_vertex {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) : r.iso.hom.f i (r.vertex i) = (r.term i).iso.hom :=
  r.matrix_vertex i

private theorem cubeRecut_inv_vertex {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) : r.iso.inv.f (r.vertex i) i = (r.term i).iso.inv :=
  r.inverse_vertex i

private theorem cubeRecut_matrix_eq_zero {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) (j : L.X.ι) (h : r.vertex i ≠ j) : r.matrix i j = 0 := by
  classical simp [CubeRecut.matrix, h]

private theorem cubeRecut_inverse_eq_zero {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (j : L.X.ι) (i : K.X.ι) (h : j ≠ r.vertex i) : r.inverse j i = 0 := by
  classical simp [CubeRecut.inverse, h]

private theorem cubeRecut_hom_eq_zero {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (i : K.X.ι) (j : L.X.ι) (h : r.vertex i ≠ j) : r.iso.hom.f i j = 0 :=
  cubeRecut_matrix_eq_zero r i j h

private theorem cubeRecut_inv_eq_zero {C : Type} {K L : Cx (FoamCat P k C)}
    (r : CubeRecut K L) (j : L.X.ι) (i : K.X.ι) (h : j ≠ r.vertex i) : r.iso.inv.f j i = 0 :=
  cubeRecut_inverse_eq_zero r j i h

private theorem stackLeft_map_zero_left {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (i : A.complex.X.ι) (j : B.complex.X.ι)
    (u v : D.complex.X.ι) (h : f.f i j = 0) :
    ((stackLeftCtx D).map f).f (i, u) (j, v) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map (f.f i j) _)) = 0
  rw [h, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem stackLeft_map_ne_right {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (i : A.complex.X.ι) (j : B.complex.X.ι)
    (u v : D.complex.X.ι) (h : u ≠ v) :
    ((stackLeftCtx D).map f).f (i, u) (j, v) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map _ ((𝟙 D.complex.X) u v))) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem stackRight_map_zero_right {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (u v : D.complex.X.ι)
    (i : A.complex.X.ι) (j : B.complex.X.ι) (h : f.f i j = 0) :
    ((stackRightCtx D).map f).f (u, i) (v, j) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map _ (f.f i j))) = 0
  rw [h, Pairing.map_zero_right, Functor.map_zero, Functor.map_zero]

private theorem stackRight_map_ne_left {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (u v : D.complex.X.ι)
    (i : A.complex.X.ι) (j : B.complex.X.ι) (h : u ≠ v) :
    ((stackRightCtx D).map f).f (u, i) (v, j) = 0 := by
  change (FoamCat.reindex stackingBoundary).map ((FoamCat.reglue _).map
    (FoamCat.tensor.map ((𝟙 D.complex.X) u v) _)) = 0
  rw [Mat_.id_apply_of_ne _ _ _ h, Pairing.map_zero_left, Functor.map_zero, Functor.map_zero]

private theorem zero_comp_of_eq {C : Type} {X Y Z : FoamCat P k C}
    {f : X ⟶ Y} (g : Y ⟶ Z) (h : f = 0) : f ≫ g = 0 := by
  rw [h, Limits.zero_comp]

private theorem comp_zero_of_eq {C : Type} {X Y Z : FoamCat P k C}
    (f : X ⟶ Y) {g : Y ⟶ Z} (h : g = 0) : f ≫ g = 0 := by
  rw [h, Limits.comp_zero]

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_back_vTgt_unique
    (u : ((pairExterior (P := P) (k := k) false).plug parallelBigon).complex.X.ι)
    (hu : u ≠ ((false, false), ((true, false), ()))) (hspec : u.2.1.2 = false) :
    (pairEquiv (P := P) (k := k) false).hom.f u ((false, false), ((), ())) = 0 := by
  rw [pairEquiv_false_hom_eq]
  rcases u with ⟨sp, ⟨⟨a, b⟩, ⟨⟩⟩⟩
  dsimp only at hspec; subst b
  by_cases hsp : sp = (false, false)
  · subst sp
    cases a
    · have hz : (pairDiskEquiv (P := P) (k := k) false).hom.f
          ((false, false), ()) ((), ()) = 0 :=
        Classical.byContradiction fun hn => by
          have hd := (pairDiskEquiv (P := P) (k := k) false).hom.deg
            ((false, false), ()) ((), ()) hn
          have h1 : ((pairDisk (P := P) (k := k) false).plug r2Strands).complex.deg ((), ()) = 0 :=
            rfl
          have h2 : ((pairDisk (P := P) (k := k) false).plug parallelBigon).complex.deg
              ((false, false), ()) = -1 := rfl
          rw [h1, h2] at hd; omega
      exact stackRight_map_zero_right (D := survivingPair)
        (pairDiskEquiv (P := P) (k := k) false).hom
        (false, false) (false, false) ((false, false), ()) ((), ()) hz
    · exact (hu rfl).elim
  · exact stackRight_map_ne_left (D := survivingPair)
      (pairDiskEquiv (P := P) (k := k) false).hom
      sp (false, false) ((a, false), ()) ((), ()) hsp

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_false_inv_unique
    (u : ((pairExterior (P := P) (k := k) false).plug parallelBigon).complex.X.ι)
    (hu : u ≠ ((false, false), ((true, false), ()))) (hspec : u.2.1.2 = false) :
    (pairEquiv (P := P) (k := k) false).inv.f ((false, false), ((), ())) u = 0 := by
  rw [pairEquiv_false_inv_eq]
  rcases u with ⟨sp, ⟨⟨a, b⟩, ⟨⟩⟩⟩
  dsimp only at hspec; subst b
  by_cases hsp : (false, false) = sp
  · subst hsp
    cases a
    · have hz : (pairDiskEquiv (P := P) (k := k) false).inv.f
          ((), ()) ((false, false), ()) = 0 :=
        Classical.byContradiction fun hn => by
          have hd := (pairDiskEquiv (P := P) (k := k) false).inv.deg
            ((), ()) ((false, false), ()) hn
          have h1 : ((pairDisk (P := P) (k := k) false).plug r2Strands).complex.deg ((), ()) = 0 :=
            rfl
          have h2 : ((pairDisk (P := P) (k := k) false).plug parallelBigon).complex.deg
              ((false, false), ()) = -1 := rfl
          rw [h1, h2] at hd; omega
      exact stackRight_map_zero_right (D := survivingPair)
        (pairDiskEquiv (P := P) (k := k) false).inv
        (false, false) (false, false) ((), ()) ((false, false), ()) hz
    · exact (hu rfl).elim
  · exact stackRight_map_ne_left (D := survivingPair)
      (pairDiskEquiv (P := P) (k := k) false).inv
      (false, false) sp ((), ()) ((a, false), ()) hsp

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_true_hom_ne (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hsp : vTgt ≠ sp) :
    (pairEquiv (P := P) (k := k) true).hom.f (((true, false), ()), vTgt) (((), ()), sp) = 0 := by
  rw [pairEquiv_true_hom_eq]
  exact stackLeft_map_ne_right (D := survivingPair) (pairDiskEquiv (P := P) (k := k) true).hom
    ((true, false), ()) ((), ()) vTgt sp hsp

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_false_hom_ne (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hsp : vTgt ≠ sp) :
    (pairEquiv (P := P) (k := k) false).hom.f (vTgt, ((true, false), ())) (sp, ((), ())) = 0 := by
  rw [pairEquiv_false_hom_eq]
  exact stackRight_map_ne_left (D := survivingPair) (pairDiskEquiv (P := P) (k := k) false).hom
    vTgt sp ((true, false), ()) ((), ()) hsp

private theorem SendsTo.of_eq {X Y : FoamCat P k (Fin 3)} {f g : X ⟶ Y}
    {s : X.E → Bool} {t : Y.E → Bool} (h : f = g) (hg : SendsTo g s t) : SendsTo f s t :=
  h ▸ hg

private theorem SendsTo.of_cubeHom {K L : Cx (FoamCat P k (Fin 3))}
    (r : CubeRecut K L) (i : K.X.ι) {s : (K.X.X i).E → Bool} {t : (L.X.X (r.vertex i)).E → Bool}
    (h : SendsTo (r.term i).iso.hom s t) : SendsTo (r.iso.hom.f i (r.vertex i)) s t :=
  SendsTo.of_eq (r.matrix_vertex i) h

private theorem SendsTo.of_cubeInv {K L : Cx (FoamCat P k (Fin 3))}
    (r : CubeRecut K L) (i : K.X.ι) {s : (L.X.X (r.vertex i)).E → Bool} {t : (K.X.X i).E → Bool}
    (h : SendsTo (r.term i).iso.inv s t) : SendsTo (r.iso.inv.f (r.vertex i) i) s t :=
  SendsTo.of_eq (r.inverse_vertex i) h

private theorem SendsTo.of_stackLeft {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (i : A.complex.X.ι) (j : B.complex.X.ι) (u : D.complex.X.ι)
    {s₁ : (A.complex.X.X i).E → Bool} {t₁ : (B.complex.X.X j).E → Bool}
    {s₂ : (D.complex.X.X u).E → Bool}
    (hf : SendsTo (f.f i j) s₁ t₁)
    (hAdm : (stackObj (A.complex.X.X i) (D.complex.X.X u)).web.Adm (Sum.elim s₁ s₂)) :
    SendsTo (((stackLeftCtx D).map f).f (i, u) (j, u)) (Sum.elim s₁ s₂) (Sum.elim t₁ s₂) :=
  SendsTo.of_eq (stackLeft_map_diag f i j u)
    (hf.stack (SendsTo.id (stackWeb_adm_right hAdm)) hAdm)

private theorem SendsTo.of_stackRight {A B D : Diagram P k (Fin 3)}
    (f : A.complex ⟶ B.complex) (u : D.complex.X.ι) (i : A.complex.X.ι) (j : B.complex.X.ι)
    {s₁ : (D.complex.X.X u).E → Bool}
    {s₂ : (A.complex.X.X i).E → Bool} {t₂ : (B.complex.X.X j).E → Bool}
    (hf : SendsTo (f.f i j) s₂ t₂)
    (hAdm : (stackObj (D.complex.X.X u) (A.complex.X.X i)).web.Adm (Sum.elim s₁ s₂)) :
    SendsTo (((stackRightCtx D).map f).f (u, i) (u, j)) (Sum.elim s₁ s₂) (Sum.elim s₁ t₂) :=
  SendsTo.of_eq (stackRight_map_diag f u i j)
    ((SendsTo.id (stackWeb_adm_left hAdm)).stack hf hAdm)

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_true_hom_diag :
    (pairEquiv (P := P) (k := k) true).hom.f (((true, false), ()), vTgt) (((), ()), vTgt) =
      stackHom ((pairDiskEquiv (P := P) (k := k) true).hom.f ((true, false), ()) ((), ()))
        (𝟙 ((survivingPair (P := P) (k := k)).complex.X.X vTgt)) := by
  rw [pairEquiv_true_hom_eq]
  exact stackLeft_map_diag (D := survivingPair) (pairDiskEquiv (P := P) (k := k) true).hom
    ((true, false), ()) ((), ()) vTgt

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_true_inv_diag :
    (pairEquiv (P := P) (k := k) true).inv.f (((), ()), vTgt) (((true, false), ()), vTgt) =
      stackHom ((pairDiskEquiv (P := P) (k := k) true).inv.f ((), ()) ((true, false), ()))
        (𝟙 ((survivingPair (P := P) (k := k)).complex.X.X vTgt)) := by
  rw [pairEquiv_true_inv_eq]
  exact stackLeft_map_diag (D := survivingPair) (pairDiskEquiv (P := P) (k := k) true).inv
    ((), ()) ((true, false), ()) vTgt

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_false_hom_diag :
    (pairEquiv (P := P) (k := k) false).hom.f (vTgt, ((true, false), ())) (vTgt, ((), ())) =
      stackHom (𝟙 ((survivingPair (P := P) (k := k)).complex.X.X vTgt))
        ((pairDiskEquiv (P := P) (k := k) false).hom.f ((true, false), ()) ((), ())) := by
  rw [pairEquiv_false_hom_eq]
  exact stackRight_map_diag (D := survivingPair) (pairDiskEquiv (P := P) (k := k) false).hom
    vTgt ((true, false), ()) ((), ())

set_option maxHeartbeats 1000000 in
-- 4-crossing context map reduction on `pairExterior`.
private theorem pairEquiv_false_inv_diag :
    (pairEquiv (P := P) (k := k) false).inv.f (vTgt, ((), ())) (vTgt, ((true, false), ())) =
      stackHom (𝟙 ((survivingPair (P := P) (k := k)).complex.X.X vTgt))
        ((pairDiskEquiv (P := P) (k := k) false).inv.f ((), ()) ((true, false), ())) := by
  rw [pairEquiv_false_inv_eq]
  exact stackRight_map_diag (D := survivingPair) (pairDiskEquiv (P := P) (k := k) false).inv
    vTgt ((), ()) ((true, false), ())

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `sourceRecut.iso.hom`.
private theorem sourceRecut_hom_zero (a b d s : Bool)
    (hu : (((a, b), d), s) ≠ (((true, false), false), false)) :
    (sourceRecut (P := P) (k := k)).iso.hom.f vSrc (((a, b), d), s) = 0 := by
  rw [sourceRecut_hom_f]
  refine mat_comp_single ((true, vTgt), false) (fun x hx => ?_) ?_
  · exact zero_comp_of_eq _ (cubeRecut_inv_eq_zero _ _ _ (by
      intro h; apply hx; rcases x with ⟨⟨_, ⟨_, _⟩⟩, _⟩
      dsimp only [stackAssocRecut, prodAssoc, Equiv.coe_fn_mk, vSrc, vTgt] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl))
  · by_cases hs : false = s
    · subst hs
      exact comp_zero_of_eq _ (stackLeft_map_zero_left (D := second false)
        (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false)).iso.inv
        (true, vTgt) ((a, b), d) false false
        (cubeRecut_inv_eq_zero
          (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false))
          (true, vTgt) ((a, b), d) (fun h => hu (by
            have h1 : a = true := (congrArg Prod.fst h).symm
            have h2 : b = false := (congrArg (fun t => t.2.1) h).symm
            have h3 : d = false := (congrArg (fun t => t.2.2) h).symm
            rw [h1, h2, h3]))))
    · exact comp_zero_of_eq _ (stackLeft_map_ne_right (D := second false)
        (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false)).iso.inv
        (true, vTgt) ((a, b), d) false s hs)

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `sourceRecut.iso.inv`.
private theorem sourceRecut_inv_zero (a b d s : Bool)
    (hu : (((a, b), d), s) ≠ (((true, false), false), false)) :
    (sourceRecut (P := P) (k := k)).iso.inv.f (((a, b), d), s) vSrc = 0 := by
  rw [sourceRecut_inv_f]
  refine mat_comp_single ((a, (b, d)), s) (fun ⟨x, s'⟩ hxs => ?_) ?_
  · by_cases hs : s = s'
    · subst hs
      exact zero_comp_of_eq _ (stackLeft_map_zero_left (D := second false)
        (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false)).iso.hom
        ((a, b), d) x s s
        (cubeRecut_hom_eq_zero
          (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false))
          ((a, b), d) x (fun h => hxs (by
            have h' : (a, (b, d)) = x := h
            rw [← h']))))
    · exact zero_comp_of_eq _ (stackLeft_map_ne_right (D := second false)
        (stackAssocRecut (P := P) (k := k) (first true) (second false) (first false)).iso.hom
        ((a, b), d) x s s' hs)
  · exact comp_zero_of_eq _ (cubeRecut_hom_eq_zero _ _ _ (fun h => hu (by
      have h1 : a = true := congrArg Prod.fst h
      have h2 : b = false := congrArg (fun t => t.2.1.1) h
      have h3 : d = false := congrArg (fun t => t.2.1.2) h
      have h4 : s = false := congrArg (fun t => t.2.2) h
      rw [h1, h2, h3, h4])))

set_option maxHeartbeats 1000000 in
-- 4-crossing `SendsTo` transport on `sourceRecut`.
private theorem sourceRecut_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (leftSigned true false false)).complex.X.X (((true, false), false), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    SendsTo ((sourceRecut (P := P) (k := k)).iso.hom.f vSrc (((true, false), false), false))
      (srcOrientedState c) sM ∧
    SendsTo ((sourceRecut (P := P) (k := k)).iso.inv.f (((true, false), false), false) vSrc)
      sM (srcOrientedState c) := by
  intro sM
  let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
  let s1 : (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) ⊕ Fin 3 → Bool := Sum.elim (Sum.elim c (Sum.elim c c)) c
  have hAdm0 := (commonSource_oriented_adm (P := P) (k := k) (srcOrientedState c)).mpr ⟨c, rfl⟩
  have hAdm0' : (stackWeb S (stackWeb (stackWeb S S) S)).Adm
      (Sum.elim c (Sum.elim (Sum.elim c c) c)) := by
    change (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
      (stackWeb (stackWeb S S) S)).Adm (Sum.elim c (Sum.elim (Sum.elim c c) c)) at hAdm0
    rw [first_true_web] at hAdm0; exact hAdm0
  have hAdm1 : (stackWeb (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
      (stackWeb S S)) S).Adm s1 := by
    rw [first_true_web]
    have hEq : s1 = (Sum.elim c (Sum.elim (Sum.elim c c) c)) ∘
        sumAssoc (Fin 3) (Fin 3 ⊕ Fin 3) (Fin 3) := by
      funext x; rcases x with ((i | (i | i)) | i) <;> rfl
    rw [hEq]
    exact (Web.relabel_adm (sumAssoc (Fin 3) (Fin 3 ⊕ Fin 3) (Fin 3))).mp
      (Eq.mp (congrArg (fun W : Web (Fin 3) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3) ⊕ Fin 3) =>
        W.Adm (Sum.elim c (Sum.elim (Sum.elim c c) c)))
          (stackWeb_assoc S (stackWeb S S) S).symm) hAdm0')
  have hAdmL : (stackWeb (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web S)
      S).Adm (Sum.elim (Sum.elim c c) c) := by
    rw [first_true_web]
    have h1' : (stackWeb S (stackWeb S S)).Adm (s1 ∘ Sum.inl) := by
      have h := stackWeb_adm_left hAdm1; rw [first_true_web] at h; exact h
    have hEq : Sum.elim (Sum.elim c c) c = (s1 ∘ Sum.inl) ∘ sumAssoc (Fin 3) (Fin 3) (Fin 3) := by
      funext x; rcases x with ((i | i) | i) <;> rfl
    rw [hEq]
    exact (Web.relabel_adm (sumAssoc (Fin 3) (Fin 3) (Fin 3))).mp
      (Eq.mp (congrArg (fun W : Web (Fin 3) (Fin 3 ⊕ Fin 3 ⊕ Fin 3) =>
        W.Adm (s1 ∘ Sum.inl)) (stackWeb_assoc S S S).symm) h1')
  have h1 := stackAssoc_sendsTo (X := (first (P := P) (k := k) true).complex.X.X true)
    (Y := survivingPair.complex.X.X (false, false)) (Z := (second false).complex.X.X false)
    c (Sum.elim c c) c hAdm1
  have h2 := stackAssoc_sendsTo (X := (first (P := P) (k := k) true).complex.X.X true)
    (Y := (second false).complex.X.X false) (Z := (first false).complex.X.X false)
    c c c hAdmL
  let r1 := stackAssocRecut (P := P) (k := k) (first true) survivingPair (second false)
  let r2 := stackAssocRecut (P := P) (k := k) (first true) (second false) (first false)
  have hf1 : SendsTo (r1.iso.inv.f vSrc ((true, (false, false)), false))
      (srcOrientedState c) s1 :=
    SendsTo.of_cubeInv r1 ((true, (false, false)), false) h1.2
  have hf2 : SendsTo (((stackLeftCtx (second (P := P) (k := k) false)).map r2.iso.inv).f
      ((true, (false, false)), false) (((true, false), false), false)) s1 sM :=
    SendsTo.of_stackLeft (D := second false) r2.iso.inv
      (true, (false, false)) ((true, false), false) false
      (SendsTo.of_cubeInv r2 ((true, false), false) h2.2) hAdm1
  have hAdmM := hf2.adm_target
  have hg1 : SendsTo (((stackLeftCtx (second (P := P) (k := k) false)).map r2.iso.hom).f
      (((true, false), false), false) ((true, (false, false)), false)) sM s1 :=
    SendsTo.of_stackLeft (D := second false) r2.iso.hom
      ((true, false), false) (true, (false, false)) false
      (SendsTo.of_cubeHom r2 ((true, false), false) h2.1) hAdmM
  have hg2 : SendsTo (r1.iso.hom.f ((true, (false, false)), false) vSrc)
      s1 (srcOrientedState c) :=
    SendsTo.of_cubeHom r1 ((true, (false, false)), false) h1.1
  have shom := mat_comp_eq_single r1.iso.inv.f
    ((stackLeftCtx (second (P := P) (k := k) false)).map r2.iso.inv).f
    vSrc (((true, false), false), false) ((true, (false, false)), false) (fun x hx =>
      zero_comp_of_eq _ (cubeRecut_inv_eq_zero r1 vSrc x (by
        intro h; apply hx; rcases x with ⟨⟨_, ⟨_, _⟩⟩, _⟩
        dsimp only [r1, stackAssocRecut, prodAssoc, Equiv.coe_fn_mk, vSrc] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl)))
  have sinv := mat_comp_eq_single
    ((stackLeftCtx (second (P := P) (k := k) false)).map r2.iso.hom).f r1.iso.hom.f
    (((true, false), false), false) vSrc ((true, (false, false)), false) (fun ⟨x, s⟩ hxs => by
      by_cases hs : false = s
      · subst hs
        exact zero_comp_of_eq _ (stackLeft_map_zero_left (D := second false) r2.iso.hom
          ((true, false), false) x false false
          (cubeRecut_hom_eq_zero r2 ((true, false), false) x (fun h => hxs (by
            have h' : (true, (false, false)) = x := h
            rw [← h']))))
      · exact zero_comp_of_eq _ (stackLeft_map_ne_right (D := second false) r2.iso.hom
          ((true, false), false) x false s hs))
  exact ⟨SendsTo.of_eq ((congrFun (congrFun (sourceRecut_hom_f (P := P) (k := k)) _ ) _).trans shom)
      (hf1.comp hf2),
    SendsTo.of_eq ((congrFun (congrFun (sourceRecut_inv_f (P := P) (k := k)) _) _).trans sinv)
      (hg1.comp hg2)⟩

set_option maxHeartbeats 1000000 in
-- 3-crossing unit recut block reduction on `targetRecut false`.
private theorem targetRecut_false_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sT : (((pairExterior (P := P) (k := k) false).plug r2Strands).complex.X.X
      (vTgt, ((), ()))).E → Bool :=
      Sum.elim (tgtOrientedState c) (c ∘ (pairBoundaryEquiv false).symm)
    SendsTo ((targetRecut (P := P) (k := k) false).iso.hom.f (vTgt, ((), ())) vTgt)
      sT (tgtOrientedState c) ∧
    SendsTo ((targetRecut (P := P) (k := k) false).iso.inv.f vTgt (vTgt, ((), ())))
      (tgtOrientedState c) sT := by
  have hIdP : SendsTo (𝟙 (survivingPair (P := P) (k := k)).complex.X.X vTgt)
      (tgtOrientedState c) (tgtOrientedState c) :=
    SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)
  have hps := pairStrands_sendsTo (P := P) (k := k) false c
  have hru := stackRightUnit_sendsTo (P := P) (k := k) c
  have hAdmS := hru.1.adm_target
  have hStInv := hIdP.stack hps.2 hAdmS
  have hAdmT := hStInv.adm_target
  have hhom : (targetRecut (P := P) (k := k) false).iso.hom.f (vTgt, ((), ())) vTgt =
      stackHom (𝟙 _) ((pairStrandsRecut (P := P) (k := k) false).term ((), ())).iso.hom ≫
        (stackRightUnitWebRecut _).iso.inv := by
    rw [targetRecut_false_hom_f]
    refine mat_comp_single (vTgt, ()) (fun ⟨sp, ⟨⟩⟩ hsp => ?_) ?_
    · rw [stackRight_map_ne_left _ _ _ _ _ (fun h => hsp (by rw [h])), Limits.zero_comp]
    · exact congrArg₂ (· ≫ ·)
        ((stackRight_map_diag (D := survivingPair)
          (pairStrandsRecut (P := P) (k := k) false).iso.hom vTgt ((), ()) ()).trans
          (congrArg (stackHom _)
            (cubeRecut_hom_vertex (pairStrandsRecut (P := P) (k := k) false) ((), ()))))
        (cubeRecut_inv_vertex (stackRightUnitRecut (P := P) (k := k) survivingPair) vTgt)
  have hinv : (targetRecut (P := P) (k := k) false).iso.inv.f vTgt (vTgt, ((), ())) =
      (stackRightUnitWebRecut _).iso.hom ≫
        stackHom (𝟙 _) ((pairStrandsRecut (P := P) (k := k) false).term ((), ())).iso.inv := by
    rw [targetRecut_false_inv_f]
    refine mat_comp_single (vTgt, ()) (fun ⟨sp, ⟨⟩⟩ hsp => ?_) ?_
    · rw [cubeRecut_hom_eq_zero _ _ _
          (fun h => hsp (by simpa [stackRightUnitRecut] using h.symm)),
        Limits.zero_comp]
    · exact congrArg₂ (· ≫ ·)
        (cubeRecut_hom_vertex (stackRightUnitRecut (P := P) (k := k) survivingPair) vTgt)
        ((stackRight_map_diag (D := survivingPair)
          (pairStrandsRecut (P := P) (k := k) false).iso.inv vTgt () ((), ())).trans
          (congrArg (stackHom _)
            (cubeRecut_inv_vertex (pairStrandsRecut (P := P) (k := k) false) ((), ()))))
  exact ⟨hhom ▸ (hIdP.stack hps.1 hAdmT).comp hru.2, hinv ▸ hru.1.comp hStInv⟩

set_option maxHeartbeats 1000000 in
-- 3-crossing unit recut block reduction on `targetRecut true`.
private theorem targetRecut_true_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sT : (((pairExterior (P := P) (k := k) true).plug r2Strands).complex.X.X
      (((), ()), vTgt)).E → Bool :=
      Sum.elim (c ∘ (pairBoundaryEquiv true).symm) (tgtOrientedState c)
    SendsTo ((targetRecut (P := P) (k := k) true).iso.hom.f (((), ()), vTgt) vTgt)
      sT (tgtOrientedState c) ∧
    SendsTo ((targetRecut (P := P) (k := k) true).iso.inv.f vTgt (((), ()), vTgt))
      (tgtOrientedState c) sT := by
  have hIdP : SendsTo (𝟙 (survivingPair (P := P) (k := k)).complex.X.X vTgt)
      (tgtOrientedState c) (tgtOrientedState c) :=
    SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)
  have hps := pairStrands_sendsTo (P := P) (k := k) true c
  have hlu := stackLeftUnit_sendsTo (P := P) (k := k) c
  have hAdmS := hlu.1.adm_target
  have hStInv := hps.2.stack hIdP hAdmS
  have hAdmT := hStInv.adm_target
  have hhom : (targetRecut (P := P) (k := k) true).iso.hom.f (((), ()), vTgt) vTgt =
      stackHom ((pairStrandsRecut (P := P) (k := k) true).term ((), ())).iso.hom (𝟙 _) ≫
        (stackLeftUnitWebRecut _).iso.inv := by
    rw [targetRecut_true_hom_f]
    refine mat_comp_single ((), vTgt) (fun ⟨⟨⟩, sp⟩ hsp => ?_) ?_
    · rw [stackLeft_map_ne_right _ _ _ _ _ (fun h => hsp (by rw [h])), Limits.zero_comp]
    · exact congrArg₂ (· ≫ ·)
        ((stackLeft_map_diag (D := survivingPair)
          (pairStrandsRecut (P := P) (k := k) true).iso.hom ((), ()) () vTgt).trans
          (congrArg (stackHom · _)
            (cubeRecut_hom_vertex (pairStrandsRecut (P := P) (k := k) true) ((), ()))))
        (cubeRecut_inv_vertex (stackLeftUnitRecut (P := P) (k := k) survivingPair) vTgt)
  have hinv : (targetRecut (P := P) (k := k) true).iso.inv.f vTgt (((), ()), vTgt) =
      (stackLeftUnitWebRecut _).iso.hom ≫
        stackHom ((pairStrandsRecut (P := P) (k := k) true).term ((), ())).iso.inv (𝟙 _) := by
    rw [targetRecut_true_inv_f]
    refine mat_comp_single ((), vTgt) (fun ⟨⟨⟩, sp⟩ hsp => ?_) ?_
    · rw [cubeRecut_hom_eq_zero _ _ _
          (fun h => hsp (by simpa [stackLeftUnitRecut] using h.symm)),
        Limits.zero_comp]
    · exact congrArg₂ (· ≫ ·)
        (cubeRecut_hom_vertex (stackLeftUnitRecut (P := P) (k := k) survivingPair) vTgt)
        ((stackLeft_map_diag (D := survivingPair)
          (pairStrandsRecut (P := P) (k := k) true).iso.inv () ((), ()) vTgt).trans
          (congrArg (stackHom · _)
            (cubeRecut_inv_vertex (pairStrandsRecut (P := P) (k := k) true) ((), ()))))
  exact ⟨hhom ▸ (hps.1.stack hIdP hAdmT).comp hlu.2, hinv ▸ hlu.1.comp hStInv⟩

private theorem targetRecut_true_inv_zero (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hsp : vTgt ≠ sp) :
    (targetRecut (P := P) (k := k) true).iso.inv.f vTgt (((), ()), sp) = 0 := by
  rw [targetRecut_true_inv_f]
  refine mat_comp_single ((), vTgt) (fun ⟨⟨⟩, sp'⟩ hsp' => ?_) ?_
  · exact zero_comp_of_eq _ (cubeRecut_hom_eq_zero _ _ _ (fun h => hsp' (by
      simpa [stackLeftUnitRecut] using h.symm)))
  · exact comp_zero_of_eq _ (stackLeft_map_ne_right (D := survivingPair)
      (pairStrandsRecut (P := P) (k := k) true).iso.inv () ((), ()) vTgt sp hsp)

private theorem targetRecut_false_hom_zero (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hsp : sp ≠ vTgt) :
    (targetRecut (P := P) (k := k) false).iso.hom.f (sp, ((), ())) vTgt = 0 := by
  rw [targetRecut_false_hom_f]
  refine mat_comp_single (sp, ()) (fun ⟨sp', ⟨⟩⟩ hsp' => ?_) ?_
  · exact zero_comp_of_eq _ (stackRight_map_ne_left (D := survivingPair)
      (pairStrandsRecut (P := P) (k := k) false).iso.hom sp sp' ((), ()) ()
      (fun h => hsp' (by rw [h])))
  · exact comp_zero_of_eq _ (cubeRecut_inv_eq_zero _ _ _ (fun h => hsp (by
      have h1 : sp = vTgt := congrArg Prod.fst h
      exact h1)))

private theorem targetRecut_false_inv_zero (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hsp : vTgt ≠ sp) :
    (targetRecut (P := P) (k := k) false).iso.inv.f vTgt (sp, ((), ())) = 0 := by
  rw [targetRecut_false_inv_f]
  refine mat_comp_single (vTgt, ()) (fun ⟨sp', ⟨⟩⟩ hsp' => ?_) ?_
  · exact zero_comp_of_eq _ (cubeRecut_hom_eq_zero _ _ _ (fun h => hsp' (by
      simpa [stackRightUnitRecut] using h.symm)))
  · exact comp_zero_of_eq _ (stackRight_map_ne_left (D := survivingPair)
      (pairStrandsRecut (P := P) (k := k) false).iso.inv vTgt sp () ((), ()) hsp)

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `midUniformRecut.iso.hom`.
private theorem midUniformRecut_hom_zero (a b : Bool)
    (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hw : (((a, b), ()), sp) ≠ (((true, false), ()), vTgt)) :
    (midUniformRecut (P := P) (k := k)).iso.hom.f (true, ((false, false), false))
      (((a, b), ()), sp) = 0 := by
  rw [midUniformRecut_hom_f]
  refine mat_comp_single (true, (false, vTgt)) (fun ⟨s, x⟩ hsx => ?_) ?_
  · by_cases hs : true = s
    · subst hs
      exact zero_comp_of_eq _ (stackRight_map_zero_right (D := first true)
        (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)).iso.hom
        true true ((false, false), false) x
        (cubeRecut_hom_eq_zero
          (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false))
          ((false, false), false) x (fun h => hsx (by
            have h' : (false, vTgt) = x := h
            rw [← h']))))
    · exact zero_comp_of_eq _ (stackRight_map_ne_left (D := first true)
        (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)).iso.hom
        true s ((false, false), false) x hs)
  · have hstep := mat_comp_eq_single
      (stackAssocRecut (P := P) (k := k) (first true) (first false) survivingPair).iso.inv.f
      ((stackLeftCtx survivingPair).map (pairBigonRecut (P := P) (k := k) true).iso.inv).f
      (true, (false, vTgt)) (((a, b), ()), sp) ((true, false), vTgt) (fun x hx =>
        zero_comp_of_eq _ (cubeRecut_inv_eq_zero _ _ _ (by
          intro h; apply hx; rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
          dsimp only [stackAssocRecut, prodAssoc, Equiv.coe_fn_mk, vTgt] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl)))
    refine comp_zero_of_eq _ (hstep.trans ?_)
    by_cases hsp : vTgt = sp
    · subst hsp
      exact comp_zero_of_eq _ (stackLeft_map_zero_left (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) true).iso.inv (true, false) ((a, b), ()) vTgt vTgt
        (cubeRecut_inv_eq_zero (pairBigonRecut (P := P) (k := k) true)
          (true, false) ((a, b), ()) (fun h => hw (by
            have h1 : a = true := (congrArg Prod.fst h).symm
            have h2 : b = false := (congrArg Prod.snd h).symm
            rw [h1, h2]))))
    · exact comp_zero_of_eq _ (stackLeft_map_ne_right (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) true).iso.inv (true, false) ((a, b), ()) vTgt sp hsp)

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `midUniformRecut.iso.inv`.
private theorem midUniformRecut_inv_zero (a b : Bool)
    (sp : (survivingPair (P := P) (k := k)).complex.X.ι)
    (hw : (((a, b), ()), sp) ≠ (((true, false), ()), vTgt)) :
    (midUniformRecut (P := P) (k := k)).iso.inv.f (((a, b), ()), sp)
      (true, ((false, false), false)) = 0 := by
  rw [midUniformRecut_inv_f]
  refine mat_comp_single (true, (false, vTgt)) (fun ⟨s, x⟩ hsx => ?_) ?_
  · by_cases hs : s = true
    · subst hs
      exact comp_zero_of_eq _ (stackRight_map_zero_right (D := first true)
        (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)).iso.inv
        true true x ((false, false), false)
        (cubeRecut_inv_eq_zero
          (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false))
          x ((false, false), false) (fun h => hsx (by
            have h' : x = (false, vTgt) := h
            rw [h']))))
    · exact comp_zero_of_eq _ (stackRight_map_ne_left (D := first true)
        (stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)).iso.inv
        s true x ((false, false), false) hs)
  · have hstep := mat_comp_eq_single
      ((stackLeftCtx (survivingPair (P := P) (k := k))).map
        (pairBigonRecut (P := P) (k := k) true).iso.hom).f
      (stackAssocRecut (P := P) (k := k) (first true) (first false) survivingPair).iso.hom.f
      (((a, b), ()), sp) (true, (false, vTgt)) ((a, b), sp) (fun ⟨x, sp'⟩ hxs => by
        by_cases hsp : sp = sp'
        · subst hsp
          exact zero_comp_of_eq _ (stackLeft_map_zero_left (D := survivingPair)
            (pairBigonRecut (P := P) (k := k) true).iso.hom ((a, b), ()) x sp sp
            (cubeRecut_hom_eq_zero (pairBigonRecut (P := P) (k := k) true) ((a, b), ()) x
              (fun h => hxs (by
                have h' : (a, b) = x := h
                rw [← h']))))
        · exact zero_comp_of_eq _ (stackLeft_map_ne_right (D := survivingPair)
            (pairBigonRecut (P := P) (k := k) true).iso.hom ((a, b), ()) x sp sp' hsp))
    refine zero_comp_of_eq _ (hstep.trans (comp_zero_of_eq _ (cubeRecut_hom_eq_zero _ _ _
      (fun h => hw (by
        have h1 : a = true := congrArg Prod.fst h
        have h2 : b = false := congrArg (fun t => t.2.1) h
        have h3 : sp = vTgt := congrArg (fun t => t.2.2) h
        rw [h1, h2, h3])))))

set_option maxHeartbeats 1500000 in
-- 4-crossing forward `SendsTo` transport on `midUniformRecut`.
private theorem midUniformRecut_hom_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sL : (((tripleExterior (P := P) (k := k) false).plug
      (leftSigned false false false)).complex.X.X (true, ((false, false), false))).E → Bool :=
      Sum.elim c (Sum.elim (Sum.elim c c) c)
    let sR2 : (((pairExterior (P := P) (k := k) true).plug parallelBigon).complex.X.X
      (((true, false), ()), vTgt)).E → Bool :=
      Sum.elim (pairDiskBigonState true c ∘
        cast (congrArg FoamCat.E (pairDiskBigon_obj true true false))) (tgtOrientedState c)
    SendsTo ((midUniformRecut (P := P) (k := k)).iso.hom.f (true, ((false, false), false))
        (((true, false), ()), vTgt)) sL sR2 := by
  intro sL sR2
  let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
  have hAdm0 : (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
      (stackWeb (stackWeb S S) S)).Adm sL :=
    (commonSource_oriented_adm (P := P) (k := k) (srcOrientedState c)).mpr ⟨c, rfl⟩
  have h1 := stackAssoc_sendsTo (X := (first (P := P) (k := k) false).complex.X.X false)
    (Y := (second false).complex.X.X false) (Z := (first false).complex.X.X false)
    c c c (stackWeb_adm_right hAdm0)
  let r1 := stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)
  let r2 := stackAssocRecut (P := P) (k := k) (first true) (first false) survivingPair
  let r3 := pairBigonRecut (P := P) (k := k) true
  have hf1 : SendsTo (((stackRightCtx (first (P := P) (k := k) true)).map r1.iso.hom).f
      (true, ((false, false), false)) (true, (false, vTgt)))
      sL (Sum.elim c (Sum.elim c (Sum.elim c c))) :=
    SendsTo.of_stackRight (D := first true) r1.iso.hom true ((false, false), false) (false, vTgt)
      (SendsTo.of_cubeHom r1 ((false, false), false) h1.1) hAdm0
  have hAdm1 := hf1.adm_target
  have hAdm2 : (stackWeb (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web S)
      (stackWeb S S)).Adm (Sum.elim (Sum.elim c c) (Sum.elim c c)) := by
    rw [first_true_web]
    have h1' : (stackWeb S (stackWeb S (stackWeb S S))).Adm
        (Sum.elim c (Sum.elim c (Sum.elim c c))) := by
      change (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
        (stackWeb S (stackWeb S S))).Adm _ at hAdm1
      rw [first_true_web] at hAdm1; exact hAdm1
    have hEq : Sum.elim (Sum.elim c c) (Sum.elim c c) =
        Sum.elim c (Sum.elim c (Sum.elim c c)) ∘ sumAssoc (Fin 3) (Fin 3) (Fin 3 ⊕ Fin 3) := by
      funext x; rcases x with ((i | i) | (i | i)) <;> rfl
    rw [hEq]
    exact (Web.relabel_adm (sumAssoc (Fin 3) (Fin 3) (Fin 3 ⊕ Fin 3))).mp
      (Eq.mp (congrArg (fun W : Web (Fin 3) (Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3) =>
        W.Adm (Sum.elim c (Sum.elim c (Sum.elim c c))))
          (stackWeb_assoc S S (stackWeb S S)).symm) h1')
  have h2 := stackAssoc_sendsTo (X := (first (P := P) (k := k) true).complex.X.X true)
    (Y := (first false).complex.X.X false) (Z := survivingPair.complex.X.X vTgt)
    c c (tgtOrientedState c) hAdm2
  have h3 := pairBigonTerm_sendsTo (P := P) (k := k) true c
  have ht3 : (Sum.elim c c) ∘
      cast (congrArg FoamCat.E (stackedBigon_obj (P := P) (k := k) true true false)) =
      Sum.elim c c := funext fun x => congrArg (Sum.elim c c) (cast_eq _ x)
  rw [ht3] at h3
  have hf2 : SendsTo (r2.iso.inv.f (true, (false, vTgt)) ((true, false), vTgt))
      (Sum.elim c (Sum.elim c (Sum.elim c c))) (Sum.elim (Sum.elim c c) (tgtOrientedState c)) :=
    SendsTo.of_cubeInv r2 ((true, false), vTgt) h2.2
  have hf3 : SendsTo (((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.inv).f
      ((true, false), vTgt) (((true, false), ()), vTgt))
      (Sum.elim (Sum.elim c c) (tgtOrientedState c)) sR2 :=
    SendsTo.of_stackLeft (D := survivingPair) r3.iso.inv (true, false) ((true, false), ()) vTgt
      (SendsTo.of_cubeInv r3 ((true, false), ()) h3.2) hAdm2
  have sh1 := mat_comp_eq_single
    ((stackRightCtx (first (P := P) (k := k) true)).map r1.iso.hom).f
    (r2.iso.inv.f ≫ ((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.inv).f)
    (true, ((false, false), false)) (((true, false), ()), vTgt) (true, (false, vTgt))
    (fun ⟨s, x⟩ hsx => by
      by_cases hs : true = s
      · subst hs
        exact zero_comp_of_eq _ (stackRight_map_zero_right (D := first true) r1.iso.hom
          true true ((false, false), false) x
          (cubeRecut_hom_eq_zero r1 ((false, false), false) x (fun h => hsx (by
            have h' : (false, vTgt) = x := h
            rw [← h']))))
      · exact zero_comp_of_eq _ (stackRight_map_ne_left (D := first true) r1.iso.hom
          true s ((false, false), false) x hs))
  have sh2 := mat_comp_eq_single r2.iso.inv.f
    ((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.inv).f
    (true, (false, vTgt)) (((true, false), ()), vTgt) ((true, false), vTgt) (fun x hx =>
      zero_comp_of_eq _ (cubeRecut_inv_eq_zero r2 (true, (false, vTgt)) x (by
        intro h; apply hx; rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
        dsimp only [r2, stackAssocRecut, prodAssoc, Equiv.coe_fn_mk, vTgt] at h
        rcases h with ⟨rfl, rfl, rfl⟩; rfl)))
  exact SendsTo.of_eq
    ((congrFun (congrFun (midUniformRecut_hom_f (P := P) (k := k)) _) _).trans sh1)
    (hf1.comp (SendsTo.of_eq sh2 (hf2.comp hf3)))

set_option maxHeartbeats 1500000 in
-- 4-crossing inverse `SendsTo` transport on `midUniformRecut`.
private theorem midUniformRecut_inv_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sL : (((tripleExterior (P := P) (k := k) false).plug
      (leftSigned false false false)).complex.X.X (true, ((false, false), false))).E → Bool :=
      Sum.elim c (Sum.elim (Sum.elim c c) c)
    let sR2 : (((pairExterior (P := P) (k := k) true).plug parallelBigon).complex.X.X
      (((true, false), ()), vTgt)).E → Bool :=
      Sum.elim (pairDiskBigonState true c ∘
        cast (congrArg FoamCat.E (pairDiskBigon_obj true true false))) (tgtOrientedState c)
    SendsTo ((midUniformRecut (P := P) (k := k)).iso.inv.f (((true, false), ()), vTgt)
        (true, ((false, false), false))) sR2 sL := by
  intro sL sR2
  let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
  have hAdm0 : (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
      (stackWeb (stackWeb S S) S)).Adm sL :=
    (commonSource_oriented_adm (P := P) (k := k) (srcOrientedState c)).mpr ⟨c, rfl⟩
  have h1 := stackAssoc_sendsTo (X := (first (P := P) (k := k) false).complex.X.X false)
    (Y := (second false).complex.X.X false) (Z := (first false).complex.X.X false)
    c c c (stackWeb_adm_right hAdm0)
  let r1 := stackAssocRecut (P := P) (k := k) (first false) (second false) (first false)
  let r2 := stackAssocRecut (P := P) (k := k) (first true) (first false) survivingPair
  let r3 := pairBigonRecut (P := P) (k := k) true
  have hAdmR2 := (midUniformRecut_hom_sendsTo (P := P) (k := k) c).adm_target
  have h3 := pairBigonTerm_sendsTo (P := P) (k := k) true c
  have ht3 : (Sum.elim c c) ∘
      cast (congrArg FoamCat.E (stackedBigon_obj (P := P) (k := k) true true false)) =
      Sum.elim c c := funext fun x => congrArg (Sum.elim c c) (cast_eq _ x)
  rw [ht3] at h3
  have hg1 : SendsTo (((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.hom).f
      (((true, false), ()), vTgt) ((true, false), vTgt))
      sR2 (Sum.elim (Sum.elim c c) (tgtOrientedState c)) :=
    SendsTo.of_stackLeft (D := survivingPair) r3.iso.hom ((true, false), ()) (true, false) vTgt
      (SendsTo.of_cubeHom r3 ((true, false), ()) h3.1) hAdmR2
  have hAdm2 := hg1.adm_target
  have h2 := stackAssoc_sendsTo (X := (first (P := P) (k := k) true).complex.X.X true)
    (Y := (first false).complex.X.X false) (Z := survivingPair.complex.X.X vTgt)
    c c (tgtOrientedState c) hAdm2
  have hg2 : SendsTo (r2.iso.hom.f ((true, false), vTgt) (true, (false, vTgt)))
      (Sum.elim (Sum.elim c c) (tgtOrientedState c)) (Sum.elim c (Sum.elim c (Sum.elim c c))) :=
    SendsTo.of_cubeHom r2 ((true, false), vTgt) h2.1
  have hg3 : SendsTo (((stackRightCtx (first (P := P) (k := k) true)).map r1.iso.inv).f
      (true, (false, vTgt)) (true, ((false, false), false)))
      (Sum.elim c (Sum.elim c (Sum.elim c c))) sL :=
    SendsTo.of_stackRight (D := first true) r1.iso.inv true (false, vTgt) ((false, false), false)
      (SendsTo.of_cubeInv r1 ((false, false), false) h1.2) hg2.adm_target
  have si1 := mat_comp_eq_single
    (((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.hom).f ≫ r2.iso.hom.f)
    ((stackRightCtx (first (P := P) (k := k) true)).map r1.iso.inv).f
    (((true, false), ()), vTgt) (true, ((false, false), false)) (true, (false, vTgt))
    (fun ⟨s, x⟩ hsx => by
      by_cases hs : s = true
      · subst hs
        exact comp_zero_of_eq _ (stackRight_map_zero_right (D := first true) r1.iso.inv
          true true x ((false, false), false)
          (cubeRecut_inv_eq_zero r1 x ((false, false), false) (fun h => hsx (by
            have h' : x = (false, vTgt) := h
            rw [h']))))
      · exact comp_zero_of_eq _ (stackRight_map_ne_left (D := first true) r1.iso.inv
          s true x ((false, false), false) hs))
  have si2 := mat_comp_eq_single
    ((stackLeftCtx (survivingPair (P := P) (k := k))).map r3.iso.hom).f r2.iso.hom.f
    (((true, false), ()), vTgt) (true, (false, vTgt)) ((true, false), vTgt) (fun ⟨x, sp⟩ hxs => by
      by_cases hsp : vTgt = sp
      · subst hsp
        exact zero_comp_of_eq _ (stackLeft_map_zero_left (D := survivingPair) r3.iso.hom
          ((true, false), ()) x vTgt vTgt
          (cubeRecut_hom_eq_zero r3 ((true, false), ()) x (fun h => hxs (by
            have h' : (true, false) = x := h
            rw [← h']))))
      · exact zero_comp_of_eq _ (stackLeft_map_ne_right (D := survivingPair) r3.iso.hom
          ((true, false), ()) x vTgt sp hsp))
  exact SendsTo.of_eq
    ((congrFun (congrFun (midUniformRecut_inv_f (P := P) (k := k)) _) _).trans si1)
    ((SendsTo.of_eq si2 (hg1.comp hg2)).comp hg3)

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `midMixedRecut.iso.hom`.
private theorem midMixedRecut_hom_zero (a b d : Bool)
    (sp : (survivingPair (P := P) (k := k)).complex.X.ι) (x y : Bool)
    (hw : (sp, ((x, y), ())) ≠
      (((a, b) : (survivingPair (P := P) (k := k)).complex.X.ι), ((d, false), ()))) :
    (midMixedRecut (P := P) (k := k)).iso.hom.f (((a, b), d), false)
      (sp, ((x, y), ())) = 0 := by
  rw [midMixedRecut_hom_f]
  refine mat_comp_single
    (((a, b) : (survivingPair (P := P) (k := k)).complex.X.ι), (d, false)) (fun z hz' => ?_) ?_
  · exact zero_comp_of_eq _ (cubeRecut_hom_eq_zero _ _ _ (fun h => hz' (by
      dsimp only [stackAssocRecut, prodAssoc, Equiv.coe_fn_mk] at h
      exact h.symm)))
  · by_cases hsp : ((a, b) : (survivingPair (P := P) (k := k)).complex.X.ι) = sp
    · subst hsp
      exact comp_zero_of_eq _ (stackRight_map_zero_right (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) false).iso.inv
        (a, b) (a, b) (d, false) ((x, y), ())
        (cubeRecut_inv_eq_zero (pairBigonRecut (P := P) (k := k) false)
          (d, false) ((x, y), ()) (fun h => hw (by
            have h1 : x = d := (congrArg Prod.fst h).symm
            have h2 : y = false := (congrArg Prod.snd h).symm
            rw [h1, h2]))))
    · exact comp_zero_of_eq _ (stackRight_map_ne_left (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) false).iso.inv
        (a, b) sp (d, false) ((x, y), ()) hsp)

set_option maxHeartbeats 1000000 in
-- 4-crossing off-diagonal vanishing on `midMixedRecut.iso.inv`.
private theorem midMixedRecut_inv_zero (a b d : Bool)
    (sp : (survivingPair (P := P) (k := k)).complex.X.ι) (x y : Bool)
    (hw : (sp, ((x, y), ())) ≠
      (((a, b) : (survivingPair (P := P) (k := k)).complex.X.ι), ((d, false), ()))) :
    (midMixedRecut (P := P) (k := k)).iso.inv.f (sp, ((x, y), ()))
      (((a, b), d), false) = 0 := by
  rw [midMixedRecut_inv_f]
  refine mat_comp_single (sp, (x, y)) (fun ⟨sp', z⟩ hzs => ?_) ?_
  · by_cases hsp : sp = sp'
    · subst hsp
      exact zero_comp_of_eq _ (stackRight_map_zero_right (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) false).iso.hom sp sp ((x, y), ()) z
        (cubeRecut_hom_eq_zero (pairBigonRecut (P := P) (k := k) false) ((x, y), ()) z
          (fun h => hzs (by
            have h' : (x, y) = z := h
            rw [← h']))))
    · exact zero_comp_of_eq _ (stackRight_map_ne_left (D := survivingPair)
        (pairBigonRecut (P := P) (k := k) false).iso.hom sp sp' ((x, y), ()) z hsp)
  · exact comp_zero_of_eq _ (cubeRecut_inv_eq_zero _ _ _ (fun h => hw (by
      have h1 : sp = (a, b) := congrArg Prod.fst h
      have h2 : x = d := congrArg (fun t => t.2.1) h
      have h3 : y = false := congrArg (fun t => t.2.2) h
      rw [h1, h2, h3])))

set_option maxHeartbeats 1000000 in
-- 4-crossing `SendsTo` transport on `midMixedRecut`.
private theorem midMixedRecut_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (rightSigned true false false)).complex.X.X (((false, false), true), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    let sR2 : (((pairExterior (P := P) (k := k) false).plug parallelBigon).complex.X.X
      (vTgt, ((true, false), ()))).E → Bool :=
      Sum.elim (tgtOrientedState c) (pairDiskBigonState false c ∘
        cast (congrArg FoamCat.E (pairDiskBigon_obj false true false)))
    SendsTo ((midMixedRecut (P := P) (k := k)).iso.hom.f (((false, false), true), false)
        (vTgt, ((true, false), ()))) sM sR2 ∧
    SendsTo ((midMixedRecut (P := P) (k := k)).iso.inv.f (vTgt, ((true, false), ()))
        (((false, false), true), false)) sR2 sM := by
  intro sM sR2
  let S : Web (Fin 3) (Fin 3) := (strands (P := P) (k := k)).web
  have hAdmM : (((tripleExterior (P := P) (k := k) true).plug
      (rightSigned true false false)).complex.X.X (((false, false), true), false)).web.Adm sM := by
    have h := (sourceRecut_sendsTo (P := P) (k := k) c).1.adm_target
    change (stackWeb (stackWeb (stackWeb ((first (P := P) (k := k) true).complex.X.X true).web
      S) S) S).Adm sM at h
    change (stackWeb (stackWeb (stackWeb S S)
      ((second (P := P) (k := k) true).complex.X.X true).web) S).Adm sM
    rw [first_true_web] at h
    rw [second_true_web]
    exact h
  have h1 := stackAssoc_sendsTo (X := survivingPair.complex.X.X vTgt)
    (Y := (second (P := P) (k := k) true).complex.X.X true)
    (Z := (second false).complex.X.X false) (tgtOrientedState c) c c hAdmM
  let r1 := stackAssocRecut (P := P) (k := k) survivingPair (second true) (second false)
  let r2 := pairBigonRecut (P := P) (k := k) false
  have hf1 : SendsTo (r1.iso.hom.f (((false, false), true), false) (vTgt, (true, false)))
      sM (Sum.elim (tgtOrientedState c) (Sum.elim c c)) :=
    SendsTo.of_cubeHom r1 (((false, false), true), false) h1.1
  have hAdm2 := hf1.adm_target
  have h2 := pairBigonTerm_sendsTo (P := P) (k := k) false c
  have ht2 : (Sum.elim c c) ∘
      cast (congrArg FoamCat.E (stackedBigon_obj (P := P) (k := k) false true false)) =
      Sum.elim c c := funext fun x => congrArg (Sum.elim c c) (cast_eq _ x)
  rw [ht2] at h2
  have hf2 : SendsTo (((stackRightCtx (survivingPair (P := P) (k := k))).map r2.iso.inv).f
      (vTgt, (true, false)) (vTgt, ((true, false), ())))
      (Sum.elim (tgtOrientedState c) (Sum.elim c c)) sR2 :=
    SendsTo.of_stackRight (D := survivingPair) r2.iso.inv vTgt (true, false) ((true, false), ())
      (SendsTo.of_cubeInv r2 ((true, false), ()) h2.2) hAdm2
  have hAdmR2 := hf2.adm_target
  have hg1 : SendsTo (((stackRightCtx (survivingPair (P := P) (k := k))).map r2.iso.hom).f
      (vTgt, ((true, false), ())) (vTgt, (true, false)))
      sR2 (Sum.elim (tgtOrientedState c) (Sum.elim c c)) :=
    SendsTo.of_stackRight (D := survivingPair) r2.iso.hom vTgt ((true, false), ()) (true, false)
      (SendsTo.of_cubeHom r2 ((true, false), ()) h2.1) hAdmR2
  have hg2 : SendsTo (r1.iso.inv.f (vTgt, (true, false)) (((false, false), true), false))
      (Sum.elim (tgtOrientedState c) (Sum.elim c c)) sM :=
    SendsTo.of_cubeInv r1 (((false, false), true), false) h1.2
  have shom := mat_comp_eq_single r1.iso.hom.f
    ((stackRightCtx (survivingPair (P := P) (k := k))).map r2.iso.inv).f
    (((false, false), true), false) (vTgt, ((true, false), ())) (vTgt, (true, false))
    (fun x hx => zero_comp_of_eq _ (cubeRecut_hom_eq_zero r1 (((false, false), true), false) x
      (fun h => hx (by
        have h' : (vTgt, (true, false)) = x := h
        exact h'.symm))))
  have sinv := mat_comp_eq_single
    ((stackRightCtx (survivingPair (P := P) (k := k))).map r2.iso.hom).f r1.iso.inv.f
    (vTgt, ((true, false), ())) (((false, false), true), false) (vTgt, (true, false))
    (fun ⟨sp, x⟩ hxs => by
      by_cases hsp : vTgt = sp
      · subst hsp
        exact zero_comp_of_eq _ (stackRight_map_zero_right (D := survivingPair) r2.iso.hom
          vTgt vTgt ((true, false), ()) x
          (cubeRecut_hom_eq_zero r2 ((true, false), ()) x (fun h => hxs (by
            have h' : (true, false) = x := h
            rw [← h']))))
      · exact zero_comp_of_eq _ (stackRight_map_ne_left (D := survivingPair) r2.iso.hom
          vTgt sp ((true, false), ()) x hsp))
  exact ⟨SendsTo.of_eq
      ((congrFun (congrFun (midMixedRecut_hom_f (P := P) (k := k)) _) _).trans shom)
      (hf1.comp hf2),
    SendsTo.of_eq ((congrFun (congrFun (midMixedRecut_inv_f (P := P) (k := k)) _) _).trans sinv)
      (hg1.comp hg2)⟩

set_option maxHeartbeats 1000000 in
-- 4-crossing path composition on `uniformPath.hom`.
private theorem uniformPath_oriented_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    SendsTo ((uniformPath (P := P) (k := k)).hom.f vSrc vTgt)
      (srcOrientedState c) (tgtOrientedState c) := by
  have s1 := mat_comp_eq_single (negativeStep (P := P) (k := k)).hom.f
    ((midUniformRecut (P := P) (k := k)).iso.hom.f ≫
      ((pairEquiv (P := P) (k := k) true).hom.f ≫ (targetRecut (P := P) (k := k) true).iso.hom.f))
    vSrc vTgt (true, ((false, false), false)) (fun u hu =>
      zero_comp_of_eq _ (negativeStep_vSrc_unique (P := P) (k := k) u hu))
  have s2 := mat_comp_eq_single (midUniformRecut (P := P) (k := k)).iso.hom.f
    ((pairEquiv (P := P) (k := k) true).hom.f ≫ (targetRecut (P := P) (k := k) true).iso.hom.f)
    (true, ((false, false), false)) vTgt (((true, false), ()), vTgt) (fun ⟨⟨⟨a, b⟩, ⟨⟩⟩, sp⟩ hw =>
      zero_comp_of_eq _ (midUniformRecut_hom_zero (P := P) (k := k) a b sp hw))
  have s3 := mat_comp_eq_single (pairEquiv (P := P) (k := k) true).hom.f
    (targetRecut (P := P) (k := k) true).iso.hom.f
    (((true, false), ()), vTgt) vTgt (((), ()), vTgt) (fun ⟨⟨⟨⟩, ⟨⟩⟩, sp⟩ hsp =>
      zero_comp_of_eq _ (pairEquiv_true_hom_ne (P := P) (k := k) sp (fun h => hsp (by rw [h]))))
  have hAdm0 := (commonSource_oriented_adm (P := P) (k := k) (srcOrientedState c)).mpr ⟨c, rfl⟩
  have h1 : SendsTo ((negativeStep (P := P) (k := k)).hom.f vSrc (true, ((false, false), false)))
      (srcOrientedState c) (Sum.elim c (Sum.elim (Sum.elim c c) c)) :=
    SendsTo.of_productBlock (negStep_block (P := P) (k := k)).1 _ _ hAdm0 (fun _ => rfl)
  have h2 := midUniformRecut_hom_sendsTo (P := P) (k := k) c
  have h3 := SendsTo.of_eq (pairEquiv_true_hom_diag (P := P) (k := k))
    ((pairDiskR2_sendsTo (P := P) (k := k) true c).1.stack
      (SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)) h2.adm_target)
  have h4 := (targetRecut_true_sendsTo (P := P) (k := k) c).1
  exact SendsTo.of_eq
    ((congrFun (congrFun (uniformPath_hom_f (P := P) (k := k)) vSrc) vTgt).trans s1)
    (h1.comp (SendsTo.of_eq s2 (h2.comp (SendsTo.of_eq s3 (h3.comp h4)))))

set_option maxHeartbeats 1000000 in
-- 4-crossing tail vanishing on `midMixedRecut.iso.hom` followed by back parallel R2.
private theorem midMixed_tail_hom_zero (a b d : Bool)
    (hu : (((a, b), d), false) ≠ (((false, false), true), false)) :
    ((midMixedRecut (P := P) (k := k)).iso.hom.f ≫
      ((pairEquiv (P := P) (k := k) false).hom.f ≫
        (targetRecut (P := P) (k := k) false).iso.hom.f))
      (((a, b), d), false) vTgt = 0 := by
  let ab : (survivingPair (P := P) (k := k)).complex.X.ι := (a, b)
  refine mat_comp_single (ab, ((d, false), ()))
    (fun ⟨sp, ⟨⟨x, y⟩, ⟨⟩⟩⟩ hw =>
      zero_comp_of_eq _ (midMixedRecut_hom_zero (P := P) (k := k) a b d sp x y hw)) ?_
  have hstep := mat_comp_eq_single (pairEquiv (P := P) (k := k) false).hom.f
    (targetRecut (P := P) (k := k) false).iso.hom.f
    (ab, ((d, false), ())) vTgt (vTgt, ((), ()))
    (fun ⟨sp, ⟨⟨⟩, ⟨⟩⟩⟩ hsp =>
      comp_zero_of_eq _ (targetRecut_false_hom_zero (P := P) (k := k) sp
        (fun h => hsp (by rw [h]))))
  have hne : (ab, ((d, false), ())) ≠ (vTgt, ((true, false), ())) := by
    intro h; apply hu
    have h1 : a = false := congrArg (fun t => t.1.1) h
    have h2 : b = false := congrArg (fun t => t.1.2) h
    have h3 : d = true := congrArg (fun t => t.2.1.1) h
    rw [h1, h2, h3]
  exact comp_zero_of_eq _ (hstep.trans (zero_comp_of_eq _
    (pairEquiv_back_vTgt_unique (P := P) (k := k) _ hne rfl)))

set_option maxHeartbeats 1000000 in
-- 4-crossing tail `SendsTo` transport on `midMixedRecut.iso.hom` followed by back parallel R2.
private theorem mixedPath_tail_hom_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (rightSigned true false false)).complex.X.X (((false, false), true), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    SendsTo (((midMixedRecut (P := P) (k := k)).iso.hom.f ≫
        ((pairEquiv (P := P) (k := k) false).hom.f ≫
          (targetRecut (P := P) (k := k) false).iso.hom.f))
        (((false, false), true), false) vTgt)
      sM (tgtOrientedState c) := by
  intro sM
  have s3 := mat_comp_eq_single (midMixedRecut (P := P) (k := k)).iso.hom.f
    ((pairEquiv (P := P) (k := k) false).hom.f ≫ (targetRecut (P := P) (k := k) false).iso.hom.f)
    (((false, false), true), false) vTgt (vTgt, ((true, false), ())) (fun ⟨sp, ⟨⟨a, b⟩, ⟨⟩⟩⟩ hw =>
      zero_comp_of_eq _ (midMixedRecut_hom_zero (P := P) (k := k) false false true sp a b hw))
  have s4 := mat_comp_eq_single (pairEquiv (P := P) (k := k) false).hom.f
    (targetRecut (P := P) (k := k) false).iso.hom.f
    (vTgt, ((true, false), ())) vTgt (vTgt, ((), ())) (fun ⟨sp, ⟨⟨⟩, ⟨⟩⟩⟩ hsp =>
      zero_comp_of_eq _ (pairEquiv_false_hom_ne (P := P) (k := k) sp (fun h => hsp (by rw [h]))))
  have h3 := (midMixedRecut_sendsTo (P := P) (k := k) c).1
  have h4 := SendsTo.of_eq (pairEquiv_false_hom_diag (P := P) (k := k))
    ((SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)).stack
      (pairDiskR2_sendsTo (P := P) (k := k) false c).1 h3.adm_target)
  have h5 := (targetRecut_false_sendsTo (P := P) (k := k) c).1
  exact SendsTo.of_eq s3 (h3.comp (SendsTo.of_eq s4 (h4.comp h5)))

set_option maxHeartbeats 1000000 in
-- 4-crossing `SendsTo` transport on `mixedStep.hom` followed by the back-R2 tail.
private theorem mixedPath_mid_hom_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (leftSigned true false false)).complex.X.X (((true, false), false), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    SendsTo (((mixedStep (P := P) (k := k)).hom.f ≫ ((midMixedRecut (P := P) (k := k)).iso.hom.f ≫
        ((pairEquiv (P := P) (k := k) false).hom.f ≫
          (targetRecut (P := P) (k := k) false).iso.hom.f)))
        (((true, false), false), false) vTgt)
      sM (tgtOrientedState c) := by
  intro sM
  have s2 := mat_comp_eq_single (mixedStep (P := P) (k := k)).hom.f
    ((midMixedRecut (P := P) (k := k)).iso.hom.f ≫
      ((pairEquiv (P := P) (k := k) false).hom.f ≫
        (targetRecut (P := P) (k := k) false).iso.hom.f))
    (((true, false), false), false) vTgt (((false, false), true), false)
    (fun ⟨⟨⟨a, b⟩, d⟩, s⟩ hu => by
      by_cases hs : s = false
      · subst s
        exact comp_zero_of_eq _ (midMixed_tail_hom_zero (P := P) (k := k) a b d hu)
      · exact zero_comp_of_eq _ (mixedStep_hom_ne_right (P := P) (k := k) (Ne.symm hs)))
  have hAdm := (sourceRecut_sendsTo (P := P) (k := k) c).1.adm_target
  have h2 : SendsTo ((mixedStep (P := P) (k := k)).hom.f (((true, false), false), false)
      (((false, false), true), false))
      sM (Sum.elim (Sum.elim (Sum.elim c c) c) c) :=
    SendsTo.of_productBlock_id (E := ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3)
      (mixStep_block (P := P) (k := k)).1 rfl rfl (Sum.elim (Sum.elim (Sum.elim c c) c) c)
      (fun _ => rfl) (fun _ => rfl) hAdm
  exact SendsTo.of_eq s2 (h2.comp (mixedPath_tail_hom_sendsTo (P := P) (k := k) c))

set_option maxHeartbeats 1000000 in
-- 4-crossing path composition on `mixedPath.hom`.
private theorem mixedPath_oriented_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    SendsTo ((mixedPath (P := P) (k := k)).hom.f vSrc vTgt)
      (srcOrientedState c) (tgtOrientedState c) := by
  have s1 := mat_comp_eq_single (sourceRecut (P := P) (k := k)).iso.hom.f
    ((mixedStep (P := P) (k := k)).hom.f ≫ ((midMixedRecut (P := P) (k := k)).iso.hom.f ≫
      ((pairEquiv (P := P) (k := k) false).hom.f ≫
        (targetRecut (P := P) (k := k) false).iso.hom.f)))
    vSrc vTgt (((true, false), false), false) (fun ⟨⟨⟨a, b⟩, d⟩, s⟩ hu =>
      zero_comp_of_eq _ (sourceRecut_hom_zero (P := P) (k := k) a b d s hu))
  exact SendsTo.of_eq ((congrFun (congrFun (mixedPath_hom_f (P := P) (k := k)) vSrc) vTgt).trans s1)
    ((sourceRecut_sendsTo (P := P) (k := k) c).1.comp
      (mixedPath_mid_hom_sendsTo (P := P) (k := k) c))

set_option maxHeartbeats 1000000 in
-- 4-crossing path composition on `uniformPath.inv`.
private theorem uniformPath_inv_oriented_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    SendsTo ((uniformPath (P := P) (k := k)).inv.f vTgt vSrc)
      (tgtOrientedState c) (srcOrientedState c) := by
  have s1 := mat_comp_eq_single
    (((targetRecut (P := P) (k := k) true).iso.inv.f ≫ (pairEquiv (P := P) (k := k) true).inv.f) ≫
      (midUniformRecut (P := P) (k := k)).iso.inv.f)
    (negativeStep (P := P) (k := k)).inv.f
    vTgt vSrc (true, ((false, false), false)) (fun ⟨s, ⟨⟨a, b⟩, d⟩⟩ hu => by
      by_cases hs : s = true
      · subst s
        have hdeg : ((tripleExterior (P := P) (k := k) false).plug
            (leftSigned false false false)).complex.deg (true, ((a, b), d)) ≠ 0 := by
          rw [tripleNegLeft_deg]
          cases a <;> cases b <;> cases d
          · exact (hu rfl).elim
          all_goals decide
        exact comp_zero_of_eq _ (Classical.byContradiction fun hn => hdeg (by
          have hd := (negativeStep (P := P) (k := k)).inv.deg (true, ((a, b), d)) vSrc hn
          have hv : (commonSource (P := P) (k := k)).complex.deg vSrc = 0 := rfl
          rw [hv] at hd; omega))
      · exact comp_zero_of_eq _ (negativeStep_inv_ne_left (P := P) (k := k) hs))
  have s2 := mat_comp_eq_single
    ((targetRecut (P := P) (k := k) true).iso.inv.f ≫ (pairEquiv (P := P) (k := k) true).inv.f)
    (midUniformRecut (P := P) (k := k)).iso.inv.f
    vTgt (true, ((false, false), false)) (((true, false), ()), vTgt) (fun ⟨⟨⟨a, b⟩, ⟨⟩⟩, sp⟩ hw =>
      comp_zero_of_eq _ (midUniformRecut_inv_zero (P := P) (k := k) a b sp hw))
  have s3 := mat_comp_eq_single (targetRecut (P := P) (k := k) true).iso.inv.f
    (pairEquiv (P := P) (k := k) true).inv.f
    vTgt (((true, false), ()), vTgt) (((), ()), vTgt) (fun ⟨⟨⟨⟩, ⟨⟩⟩, sp⟩ hsp =>
      zero_comp_of_eq _ (targetRecut_true_inv_zero (P := P) (k := k) sp
        (fun h => hsp (by rw [h]))))
  have h1 := (targetRecut_true_sendsTo (P := P) (k := k) c).2
  have h2 := SendsTo.of_eq (pairEquiv_true_inv_diag (P := P) (k := k))
    ((pairDiskR2_sendsTo (P := P) (k := k) true c).2.stack
      (SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)) h1.adm_target)
  have h3 := midUniformRecut_inv_sendsTo (P := P) (k := k) c
  have h4 : SendsTo ((negativeStep (P := P) (k := k)).inv.f (true, ((false, false), false)) vSrc)
      (Sum.elim c (Sum.elim (Sum.elim c c) c)) (srcOrientedState c) :=
    SendsTo.of_productBlock (negStep_block (P := P) (k := k)).2 _ _ h3.adm_target (fun _ => rfl)
  exact SendsTo.of_eq
    ((congrFun (congrFun (uniformPath_inv_f (P := P) (k := k)) vTgt) vSrc).trans s1)
    ((SendsTo.of_eq s2 ((SendsTo.of_eq s3 (h1.comp h2)).comp h3)).comp h4)

set_option maxHeartbeats 1000000 in
-- 4-crossing inverse tail vanishing on back parallel R2 followed by `midMixedRecut.iso.inv`.
private theorem midMixed_tail_inv_zero (a b d : Bool)
    (hu : (((a, b), d), false) ≠ (((false, false), true), false)) :
    (((targetRecut (P := P) (k := k) false).iso.inv.f ≫
        (pairEquiv (P := P) (k := k) false).inv.f) ≫
      (midMixedRecut (P := P) (k := k)).iso.inv.f)
      vTgt (((a, b), d), false) = 0 := by
  let ab : (survivingPair (P := P) (k := k)).complex.X.ι := (a, b)
  refine mat_comp_single (ab, ((d, false), ()))
    (fun ⟨sp, ⟨⟨x, y⟩, ⟨⟩⟩⟩ hw =>
      comp_zero_of_eq _ (midMixedRecut_inv_zero (P := P) (k := k) a b d sp x y hw)) ?_
  have hstep := mat_comp_eq_single (targetRecut (P := P) (k := k) false).iso.inv.f
    (pairEquiv (P := P) (k := k) false).inv.f
    vTgt (ab, ((d, false), ())) (vTgt, ((), ()))
    (fun ⟨sp, ⟨⟨⟩, ⟨⟩⟩⟩ hsp =>
      zero_comp_of_eq _ (targetRecut_false_inv_zero (P := P) (k := k) sp
        (fun h => hsp (by rw [h]))))
  have hne : (ab, ((d, false), ())) ≠ (vTgt, ((true, false), ())) := by
    intro h; apply hu
    have h1 : a = false := congrArg (fun t => t.1.1) h
    have h2 : b = false := congrArg (fun t => t.1.2) h
    have h3 : d = true := congrArg (fun t => t.2.1.1) h
    rw [h1, h2, h3]
  exact zero_comp_of_eq _ (hstep.trans (comp_zero_of_eq _
    (pairEquiv_false_inv_unique (P := P) (k := k) _ hne rfl)))

set_option maxHeartbeats 1000000 in
-- 4-crossing inverse tail `SendsTo` transport on back parallel R2 followed by `midMixedRecut`.
private theorem mixedPath_tail_inv_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (rightSigned true false false)).complex.X.X (((false, false), true), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    SendsTo ((((targetRecut (P := P) (k := k) false).iso.inv.f ≫
        (pairEquiv (P := P) (k := k) false).inv.f) ≫
        (midMixedRecut (P := P) (k := k)).iso.inv.f)
        vTgt (((false, false), true), false))
      (tgtOrientedState c) sM := by
  intro sM
  have s3 := mat_comp_eq_single
    ((targetRecut (P := P) (k := k) false).iso.inv.f ≫ (pairEquiv (P := P) (k := k) false).inv.f)
    (midMixedRecut (P := P) (k := k)).iso.inv.f
    vTgt (((false, false), true), false) (vTgt, ((true, false), ())) (fun ⟨sp, ⟨⟨a, b⟩, ⟨⟩⟩⟩ hw =>
      comp_zero_of_eq _ (midMixedRecut_inv_zero (P := P) (k := k) false false true sp a b hw))
  have s4 := mat_comp_eq_single (targetRecut (P := P) (k := k) false).iso.inv.f
    (pairEquiv (P := P) (k := k) false).inv.f
    vTgt (vTgt, ((true, false), ())) (vTgt, ((), ())) (fun ⟨sp, ⟨⟨⟩, ⟨⟩⟩⟩ hsp =>
      zero_comp_of_eq _ (targetRecut_false_inv_zero (P := P) (k := k) sp
        (fun h => hsp (by rw [h]))))
  have h1 := (targetRecut_false_sendsTo (P := P) (k := k) c).2
  have h2 := SendsTo.of_eq (pairEquiv_false_inv_diag (P := P) (k := k))
    ((SendsTo.id ((survivingPair_oriented_adm (tgtOrientedState c)).mpr ⟨c, rfl⟩)).stack
      (pairDiskR2_sendsTo (P := P) (k := k) false c).2 h1.adm_target)
  have h3 := (midMixedRecut_sendsTo (P := P) (k := k) c).2
  exact SendsTo.of_eq s3 ((SendsTo.of_eq s4 (h1.comp h2)).comp h3)

set_option maxHeartbeats 1000000 in
-- 4-crossing inverse `SendsTo` transport on the back-R2 tail followed by `mixedStep.inv`.
private theorem mixedPath_mid_inv_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    let sM : (((tripleExterior (P := P) (k := k) true).plug
      (leftSigned true false false)).complex.X.X (((true, false), false), false)).E → Bool :=
      Sum.elim (Sum.elim (Sum.elim c c) c) c
    SendsTo (((((targetRecut (P := P) (k := k) false).iso.inv.f ≫
        (pairEquiv (P := P) (k := k) false).inv.f) ≫
        (midMixedRecut (P := P) (k := k)).iso.inv.f) ≫ (mixedStep (P := P) (k := k)).inv.f)
        vTgt (((true, false), false), false))
      (tgtOrientedState c) sM := by
  intro sM
  have s2 := mat_comp_eq_single
    (((targetRecut (P := P) (k := k) false).iso.inv.f ≫
        (pairEquiv (P := P) (k := k) false).inv.f) ≫
      (midMixedRecut (P := P) (k := k)).iso.inv.f)
    (mixedStep (P := P) (k := k)).inv.f
    vTgt (((true, false), false), false) (((false, false), true), false)
    (fun ⟨⟨⟨a, b⟩, d⟩, s⟩ hu => by
      by_cases hs : s = false
      · subst s
        exact zero_comp_of_eq _ (midMixed_tail_inv_zero (P := P) (k := k) a b d hu)
      · exact comp_zero_of_eq _ (mixedStep_inv_ne_right (P := P) (k := k) hs))
  have htail := mixedPath_tail_inv_sendsTo (P := P) (k := k) c
  have h4 : SendsTo ((mixedStep (P := P) (k := k)).inv.f (((false, false), true), false)
      (((true, false), false), false))
      (Sum.elim (Sum.elim (Sum.elim c c) c) c) sM :=
    SendsTo.of_productBlock_id (E := ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3)
      (mixStep_block (P := P) (k := k)).2 rfl rfl (Sum.elim (Sum.elim (Sum.elim c c) c) c)
      (fun _ => rfl) (fun _ => rfl) htail.adm_target
  exact SendsTo.of_eq s2 (htail.comp h4)

set_option maxHeartbeats 1000000 in
-- 4-crossing path composition on `mixedPath.inv`.
private theorem mixedPath_inv_oriented_sendsTo [Nontrivial R] (c : Fin 3 → Bool) :
    SendsTo ((mixedPath (P := P) (k := k)).inv.f vTgt vSrc)
      (tgtOrientedState c) (srcOrientedState c) := by
  have s1 := mat_comp_eq_single
    ((((targetRecut (P := P) (k := k) false).iso.inv.f ≫
        (pairEquiv (P := P) (k := k) false).inv.f) ≫
      (midMixedRecut (P := P) (k := k)).iso.inv.f) ≫ (mixedStep (P := P) (k := k)).inv.f)
    (sourceRecut (P := P) (k := k)).iso.inv.f
    vTgt vSrc (((true, false), false), false) (fun ⟨⟨⟨a, b⟩, d⟩, s⟩ hu =>
      comp_zero_of_eq _ (sourceRecut_inv_zero (P := P) (k := k) a b d s hu))
  exact SendsTo.of_eq
    ((congrFun (congrFun (mixedPath_inv_f (P := P) (k := k)) vTgt) vSrc).trans s1)
    ((mixedPath_mid_inv_sendsTo (P := P) (k := k) c).comp
      (sourceRecut_sendsTo (P := P) (k := k) c).2)

/-- Exact equality of the all-oriented foam blocks of `uniformPath.hom` and `mixedPath.hom`
across all eight three-strand boundary colourings. -/
theorem oriented_block_eq_hom :
    (uniformPath (P := P) (k := k)).hom.f vSrc vTgt = mixedPath.hom.f vSrc vTgt := by
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact FoamCat.hom_ext (by ext σ τ; exact Subsingleton.elim _ _)
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hσ : ((commonSource (P := P) (k := k)).complex.X.X vSrc).web.Adm σ
  · obtain ⟨c, rfl⟩ := (commonSource_oriented_adm σ).mp hσ
    exact (uniformPath_oriented_sendsTo c τ).trans (mixedPath_oriented_sendsTo c τ).symm
  · have hu : ((uniformPath (P := P) (k := k)).hom.f vSrc vTgt).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((uniformPath.hom.f vSrc vTgt).property.supported _ _ hn).1
    have hm : ((mixedPath (P := P) (k := k)).hom.f vSrc vTgt).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((mixedPath.hom.f vSrc vTgt).property.supported _ _ hn).1
    rw [hu, hm]

/-- Exact equality of the all-oriented foam blocks of `uniformPath.inv` and `mixedPath.inv`
across all eight three-strand boundary colourings. -/
theorem oriented_block_eq_inv :
    (uniformPath (P := P) (k := k)).inv.f vTgt vSrc = mixedPath.inv.f vTgt vSrc := by
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact FoamCat.hom_ext (by ext σ τ; exact Subsingleton.elim _ _)
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hσ : ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web.Adm σ
  · obtain ⟨c, rfl⟩ := (survivingPair_oriented_adm σ).mp hσ
    exact (uniformPath_inv_oriented_sendsTo c τ).trans (mixedPath_inv_oriented_sendsTo c τ).symm
  · have hu : ((uniformPath (P := P) (k := k)).inv.f vTgt vSrc).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((uniformPath.inv.f vTgt vSrc).property.supported _ _ hn).1
    have hm : ((mixedPath (P := P) (k := k)).inv.f vTgt vSrc).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((mixedPath.inv.f vTgt vSrc).property.supported _ _ hn).1
    rw [hu, hm]

/-- At the all-oriented vertex, `uniformPath.hom` and `mixedPath.inv` are exact mutual
inverses in `FoamCat P k (Fin 3)`. -/
theorem oriented_block_hom_inv :
    (uniformPath (P := P) (k := k)).hom.f vSrc vTgt ≫ mixedPath.inv.f vTgt vSrc =
      𝟙 (commonSource.complex.X.X vSrc) := by
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact FoamCat.hom_ext (by ext σ τ; exact Subsingleton.elim _ _)
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hσ : ((commonSource (P := P) (k := k)).complex.X.X vSrc).web.Adm σ
  · obtain ⟨c, rfl⟩ := (commonSource_oriented_adm σ).mp hσ
    have h := (uniformPath_oriented_sendsTo (P := P) (k := k) c).comp
      (mixedPath_inv_oriented_sendsTo c) τ
    have hid := SendsTo.id hσ τ
    exact h.trans hid.symm
  · have hL : ((uniformPath (P := P) (k := k)).hom.f vSrc vTgt ≫
        mixedPath.inv.f vTgt vSrc).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((uniformPath.hom.f vSrc vTgt ≫ mixedPath.inv.f vTgt vSrc).property.supported _ _ hn).1
    have hR : Subtype.val (𝟙 ((commonSource (P := P) (k := k)).complex.X.X vSrc)) σ τ = 0 := by
      rw [FoamCat.id_val, Web.proj, Matrix.diagonal_apply]
      split_ifs <;> simp [Web.chi, hσ]
    rw [hL, hR]

/-- At the all-oriented vertex, `uniformPath.inv` and `mixedPath.hom` are exact mutual
inverses in `FoamCat P k (Fin 3)`. -/
theorem oriented_block_inv_hom :
    (uniformPath (P := P) (k := k)).inv.f vTgt vSrc ≫ mixedPath.hom.f vSrc vTgt =
      𝟙 (survivingPair.complex.X.X vTgt) := by
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact FoamCat.hom_ext (by ext σ τ; exact Subsingleton.elim _ _)
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hσ : ((survivingPair (P := P) (k := k)).complex.X.X vTgt).web.Adm σ
  · obtain ⟨c, rfl⟩ := (survivingPair_oriented_adm σ).mp hσ
    have h := (uniformPath_inv_oriented_sendsTo (P := P) (k := k) c).comp
      (mixedPath_oriented_sendsTo c) τ
    have hid := SendsTo.id hσ τ
    exact h.trans hid.symm
  · have hL : ((uniformPath (P := P) (k := k)).inv.f vTgt vSrc ≫
        mixedPath.hom.f vSrc vTgt).val σ τ = 0 :=
      Classical.byContradiction fun hn =>
        hσ ((uniformPath.inv.f vTgt vSrc ≫ mixedPath.hom.f vSrc vTgt).property.supported _ _ hn).1
    have hR : Subtype.val (𝟙 ((survivingPair (P := P) (k := k)).complex.X.X vTgt)) σ τ = 0 := by
      rw [FoamCat.id_val, Web.proj, Matrix.diagonal_apply]
      split_ifs <;> simp [Web.chi, hσ]
    rw [hL, hR]

end ExoticS4.Gl2.Tangle.MovieMove.MM6
