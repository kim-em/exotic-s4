module

public import ExoticS4.Lib.Movie.ExceptionalQuadruplePlacedStills

/-! # Alternating boundary pigment test on the six-crossing MM10 endpoints
F lines 1272–1283 and ETW Lemma 4.16, lines 2137–2142.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord
open scoped Web

/-- The physical top and bottom colours in a four-strand rectangle. -/
def cutColors {E : Type} (top : Bool) (W : Web (Fin 4) E) (σ : E → Bool) (c : Fin 4) : Bool :=
  if top = decide (c.val % 2 = 0) then W.bdOut σ c else W.bdIn σ c

/-- The resolution web of the four-strand vertical stack. -/
def stackWeb {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F) : Web (Fin 4) (E ⊕ F) :=
  ((U.tensor V).reglue (Equiv.sumComm _ _)).reindex Placed.stackingBoundary

private theorem stack_top {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (σ : E ⊕ F → Bool) :
    cutColors true (stackWeb U V) σ = cutColors true U (σ ∘ Sum.inl) := by
  funext i
  fin_cases i <;> first | rfl | exact congrArg σ (Web.reglue_next_out (U.tensor V)
    (Equiv.sumComm _ _) (.inr _))

private theorem stack_bottom {E F : Type} (U : Web (Fin 4) E) (V : Web (Fin 4) F)
    (σ : E ⊕ F → Bool) :
    cutColors false (stackWeb U V) σ = cutColors false V (σ ∘ Sum.inr) := by
  funext i
  fin_cases i <;> first | rfl | exact congrArg σ (Web.reglue_next_out (U.tensor V)
    (Equiv.sumComm _ _) (.inl _))

private theorem seam_even {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) (c : Fin 4) (hc : c.val % 2 = 0) :
    U.bdIn (σ ∘ Sum.inl) c = V.bdOut (σ ∘ Sum.inr) c := by
  have hm : Sum.inr c ∉ Set.range Placed.stackingBoundary := by
    fin_cases c <;> revert hc <;> decide
  have he := ((Web.reindex_adm _).mp h).2 (.inr c) hm
  rw [Web.reglue_bdIn] at he
  exact he

private theorem seam_odd {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) (c : Fin 4) (hc : c.val % 2 ≠ 0) :
    V.bdIn (σ ∘ Sum.inr) c = U.bdOut (σ ∘ Sum.inl) c := by
  have hm : Sum.inl c ∉ Set.range Placed.stackingBoundary := by
    fin_cases c <;> revert hc <;> decide
  have he := ((Web.reindex_adm _).mp h).2 (.inl c) hm
  rw [Web.reglue_bdIn] at he
  exact he

private theorem stack_seam {E F : Type} {U : Web (Fin 4) E} {V : Web (Fin 4) F}
    {σ : E ⊕ F → Bool} (h : (stackWeb U V).Adm σ) :
    cutColors false U (σ ∘ Sum.inl) = cutColors true V (σ ∘ Sum.inr) := by
  funext c
  by_cases hc : c.val % 2 = 0
  · simpa only [cutColors, decide_eq_true hc, Bool.false_eq_true, ite_false, ite_true] using
      seam_even h c hc
  · simpa only [cutColors, decide_eq_false hc, Bool.true_eq_false, ite_false, ite_true] using
      (seam_odd h c hc).symm

/-- Test the top cut with opposite pigments in every two adjacent columns. -/
def alternating : Fin 4 → Bool := ![false, true, false, true]

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- An upper alternating cut forces a unique cube vertex and a unique
colouring. It propagates the same four colours to the lower cut. -/
structure ThroughTest (D : Diagram P k (Fin 4)) where
  /-- The selected resolution in the actual complex. -/
  index : D.complex.X.ι
  /-- Column colouring extended to all internal marks. -/
  color : ∀ i, (D.complex.X.X i).E → Bool
  /-- All admissible states with this upper boundary coincide. -/
  only : ∀ i (σ : (D.complex.X.X i).E → Bool),
    (D.complex.X.X i).web.Adm σ → cutColors true (D.complex.X.X i).web σ = alternating →
      i = index ∧ σ = color i ∧ cutColors false (D.complex.X.X i).web σ = alternating
  /-- The selected colouring exists at this resolution. -/
  realized : (D.complex.X.X index).web.Adm (color index) ∧
    cutColors true (D.complex.X.X index).web (color index) = alternating

/-- Extend the test across a vertical composition using the colours
on the actual internal cuts. -/
def ThroughTest.stack {U V : Diagram P k (Fin 4)} (u : ThroughTest U) (v : ThroughTest V) :
    ThroughTest (Placed.stack U V) where
  index := (u.index, v.index)
  color i := Sum.elim (u.color i.1) (v.color i.2)
  only := by
    rintro ⟨i, j⟩ σ ha ht
    let A := (U.complex.X.X i).web
    let B := (V.complex.X.X j).web
    change (stackWeb A B).Adm σ at ha
    change cutColors true (stackWeb A B) σ = alternating at ht
    have hpieces := Web.tensor_adm.mp ((Web.reglue_adm _).mp ((Web.reindex_adm _).mp ha).1)
    obtain ⟨hi, hσ, hb⟩ := u.only i _ hpieces.1 ((stack_top A B σ).symm.trans ht)
    obtain ⟨hj, hτ, hbot⟩ := v.only j _ hpieces.2 ((stack_seam ha).symm.trans hb)
    exact ⟨Prod.ext hi hj, funext (fun x => match x with
      | .inl m => congrFun hσ m | .inr n => congrFun hτ n), (stack_bottom A B σ).trans hbot⟩
  realized := by
    let A := (U.complex.X.X u.index).web
    let B := (V.complex.X.X v.index).web
    let σ := Sum.elim (u.color u.index) (v.color v.index)
    have hu := (u.only _ _ u.realized.1 u.realized.2).2.2
    have hmatch : cutColors false A (u.color u.index) = cutColors true B (v.color v.index) :=
      hu.trans v.realized.2.symm
    change (stackWeb A B).Adm σ ∧ cutColors true (stackWeb A B) σ = alternating
    refine ⟨(Web.reindex_adm _).mpr ⟨(Web.reglue_adm _).mpr
      (Web.tensor_adm.mpr ⟨u.realized.1, v.realized.1⟩), ?_⟩, (stack_top A B σ).trans u.realized.2⟩
    rintro (c | c) hc <;> rw [Web.reglue_bdIn] <;> fin_cases c
    all_goals first
      | exact (hc (by decide)).elim
      | exact congrFun hmatch 0
      | exact congrFun hmatch 2
      | exact (congrFun hmatch 1).symm
      | exact (congrFun hmatch 3).symm

/-- The all-oriented bit on a signed crossing has homological degree zero. -/
def crossingIndex (a : Fin 3) (positive : Bool) :
    (Placed.crossing (P := P) (k := k) a positive).complex.X.ι :=
  match positive with | true => true | false => false

/-- Both signs have degree zero at the column-preserving resolution (F lines 1280–1283). -/
theorem crossing_degree (a : Fin 3) (b : Bool) :
    (Placed.crossing (P := P) (k := k) a b).complex.deg (crossingIndex a b) = 0 := by
  cases b <;> rfl

/-- The Koszul factor for exchanging any two of the six measured layers
on the tested resolution, including the outer endpoint exchanges. -/
theorem exchange_sign (a b : Fin 3) (p q : Bool) :
    Int.negOnePow ((Placed.crossing (P := P) (k := k) a p).complex.deg (crossingIndex a p) *
      (Placed.crossing (P := P) (k := k) b q).complex.deg (crossingIndex b q)) = 1 := by
  rw [crossing_degree, crossing_degree, zero_mul, Int.negOnePow_zero]

/-- Mark each resolution with its four column pigments for the boundary test. -/
def crossingColor (a : Fin 3) (positive : Bool)
    (i : (Placed.crossing (P := P) (k := k) a positive).complex.X.ι) :
    ((Placed.crossing (P := P) (k := k) a positive).complex.X.X i).E → Bool :=
  match positive, i with
  | true, true | true, false | false, true | false, false => alternating

private def crossingWeb (a : Fin 3) (positive resolution : Bool) : Web (Fin 4) (Fin 4) :=
  let swap := Equiv.swap a.castSucc a.succ
  let base := if positive then swap else 1
  ⟨if resolution then swap * base else base, Function.Embedding.refl _⟩

private theorem crossing_only (a : Fin 3) (b i : Bool) (σ : Fin 4 → Bool) :
    cutColors true (crossingWeb a b i) σ = alternating →
      i = b ∧ σ = alternating ∧ cutColors false (crossingWeb a b i) σ = alternating := by
  decide +revert

private theorem crossing_realized (a : Fin 3) (b : Bool) :
    cutColors true (crossingWeb a b b) alternating = alternating := by decide +revert

/-- At a single crossing the nonoriented smoothing connects adjacent upper
ends, whose two pigments disagree. The straight smoothing extends uniquely. -/
def crossingTest (a : Fin 3) (b : Bool) : ThroughTest (Placed.crossing (P := P) (k := k) a b) where
  index := crossingIndex a b
  color := crossingColor a b
  only := by
    cases b <;> intro i <;> cases i <;> intro σ _ <;>
      first | exact crossing_only a false false σ | exact crossing_only a false true σ
            | exact crossing_only a true false σ | exact crossing_only a true true σ
  realized := by
    cases b <;> constructor
    all_goals first | exact fun _ h => (h ⟨_, rfl⟩).elim
                    | exact crossing_realized a false | exact crossing_realized a true

/-- The six signed layers of each of the ten measured MM10 stills admit
precisely the all-oriented vertex and its column colouring at this boundary. -/
def stillTest (side : Bool) (j : Fin 5) : ThroughTest (Placed.diagram (P := P) (k := k) side j) :=
  let test (n : Fin 6) := crossingTest (P := P) (k := k) (Placed.site side j n)
    (positiveSign (Placed.label side j n))
  (((((test 0).stack (test 1)).stack (test 2)).stack (test 3)).stack (test 4)).stack (test 5)

namespace ThroughTest

variable {D E F : Diagram P k (Fin 4)}

/-- Read the tested entry of any matrix between the actual cubes. -/
def entry (u : ThroughTest D) (v : ThroughTest E) (f : D.complex.X ⟶ E.complex.X) : R :=
  (f u.index v.index).val (u.color u.index) (v.color v.index)

private theorem supported_at (u : ThroughTest D) (v : ThroughTest E)
    (f : D.complex.X ⟶ E.complex.X) (j : E.complex.X.ι) (τ : (E.complex.X.X j).E → Bool)
    (h : (f u.index j).val (u.color u.index) τ ≠ 0) : j = v.index ∧ τ = v.color j := by
  obtain ⟨_, ha, hout, hin⟩ := (f u.index j).property.supported _ _ h
  have htop : cutColors true (E.complex.X.X j).web τ = alternating := by
    rw [← u.realized.2]
    funext c
    unfold cutColors
    split <;> first | exact (congrFun hout c).symm | exact (congrFun hin c).symm
  exact ⟨(v.only _ _ ha htop).1, (v.only _ _ ha htop).2.1⟩

/-- No intermediate cube vertex or noncanonical colouring contributes.
This factors a coefficient of the complete matrix product, with no
hypothesis on off-diagonal entries of the local Gaussian maps. -/
theorem entry_comp (u : ThroughTest D) (v : ThroughTest E) (w : ThroughTest F)
    (f : D.complex.X ⟶ E.complex.X) (g : E.complex.X ⟶ F.complex.X) :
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

/-- The full stationary clip evaluates to +1 on the selected admissible state. -/
theorem entry_id (u : ThroughTest D) : u.entry u (𝟙 D.complex.X) = 1 := by
  simpa only [entry, Mat_.id_apply_self, FoamCat.id_val, Web.proj, Matrix.diagonal_apply_eq]
    using (Web.chi_pos u.realized.1 : (Web.chi _ : R) = 1)

private theorem cylinder_color {X Y : FoamCat P k (Fin 4)} (e : X = Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) (ha : X.web.Adm σ)
    (ht : cutColors true X.web σ = alternating)
    (only : ∀ c, Y.web.Adm c → cutColors true Y.web c = alternating → c = τ) :
    (eqToHom e).val σ τ = 1 := by
  subst Y
  rw [← only σ ha ht]
  exact (Web.proj_apply_self X.web σ).trans (Web.chi_pos ha)

/-- An equality cylinder between the selected resolution objects has scalar
+1 in the full matrix. The two colours agree by boundary uniqueness. -/
theorem entry_cylinder (u : ThroughTest D) (v : ThroughTest E)
    (f : D.complex.X ⟶ E.complex.X) (e : D.complex.X.X u.index = E.complex.X.X v.index)
    (h : f u.index v.index = eqToHom e) : u.entry v f = 1 := by
  unfold entry
  rw [h]
  exact cylinder_color e _ _ u.realized.1 u.realized.2
    (fun c ha ht => (v.only _ c ha ht).2.1)

/-- The tested differential is zero by homological degree. -/
theorem entry_d (u : ThroughTest D) : u.entry u D.complex.d = 0 := by
  have h : D.complex.d u.index u.index = 0 :=
    Classical.byContradiction fun hn => (by omega : D.complex.deg u.index ≠ D.complex.deg u.index + 1)
      (D.complex.d_deg _ _ hn)
  simp only [entry, h, FoamCat.zero_val, Matrix.zero_apply]

/-- The coefficient at these endpoints is unchanged by chain homotopy,
including when the incoming or outgoing differential has other nonzero blocks. -/
theorem entry_homotopic (u : ThroughTest D) (v : ThroughTest E)
    {f g : D.complex ⟶ E.complex} (h : Cx.Homotopic f g) : u.entry v f.f = u.entry v g.f := by
  obtain ⟨H⟩ := h
  have he := congrArg (u.entry v) H.eq
  change _ = u.entry v (D.complex.d ≫ H.h) + u.entry v (H.h ≫ E.complex.d) + u.entry v g.f at he
  simpa only [entry_comp u u v, entry_comp u v v, entry_d, zero_mul, mul_zero, zero_add] using he

/-- Either time direction of a chain equivalence has reciprocal tested entry
on the alternating line, over the original coefficient ring. -/
theorem entry_equiv (u : ThroughTest D) (v : ThroughTest E)
    (e : Cx.HEquiv D.complex E.complex) :
    u.entry v e.hom.f * v.entry u e.inv.f = 1 ∧
      v.entry u e.inv.f * u.entry v e.hom.f = 1 :=
  ⟨(u.entry_comp v u _ _).symm.trans ((u.entry_homotopic u e.hom_inv).trans u.entry_id),
   (v.entry_comp u v _ _).symm.trans ((v.entry_homotopic v e.inv_hom).trans v.entry_id)⟩

end ThroughTest

end ExoticS4.Gl2.Tangle.Movie.MM10
