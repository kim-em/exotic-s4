/- The parallel bigon inside the three-strand braid (F l.599–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceDifferential
import all ExoticS4.Lib.Gl2.Tangle.Movie.MM6SourceRecut

/-!
# The parallel R2 pair of MM6 as a stack of two crossings

The R2 removals in ETW Lemma 4.12 (l.1900–1924) act on a bigon beside a straight strand.
Subdividing that strand once gives the stack of the two crossings in the braid word.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM6
open CategoryTheory ReidemeisterThree MovieTool
open scoped Web

/-- The arcs of the bigon and of the subdivided spare strand. -/
abbrev PairArcs := Option ((Bool ⊕ Bool) ⊕ Unit)

/-- The active outer arc and the spare arc at either site. -/
def pairArc (front spare : Bool) : Fin 3 := if front = spare then 1 else 0

/-- Match the arcs of each crossing, and the two halves of the spare strand. -/
def pairLabels (front : Bool) : PairArcs ≃ Fin 3 ⊕ Fin 3 where
  toFun
    | some (.inl (.inl b)) => .inl (if b then pairArc front false else 2)
    | some (.inl (.inr b)) => .inr (if b then 2 else pairArc front false)
    | some (.inr _) => .inl (pairArc front true)
    | none => .inr (pairArc front true)
  invFun
    | .inl i => if i = 2 then some (.inl (.inl false))
        else if i = pairArc front false then some (.inl (.inl true)) else some (.inr ())
    | .inr i => if i = 2 then some (.inl (.inr true))
        else if i = pairArc front false then some (.inl (.inr false)) else none
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- A resolution of the parallel bigon beside its spare strand. -/
def pairDiskWeb (front i j : Bool) : Web (Fin 3) ((Bool ⊕ Bool) ⊕ Unit) :=
  (((Web.bigonResolution (!i) (!j)).reglue (Equiv.swap false true)).tensor
    ⟨1, Function.Embedding.refl Unit⟩).reindex (pairBoundary front)

/-- The same resolution in the stack of the two braid crossings. -/
def pairStackWeb (front i j : Bool) : Web (Fin 3) (Fin 3 ⊕ Fin 3) :=
  stackWeb (smoothing front (!i)) (smoothing front j)

/-- The successor permutations agree after subdividing the spare strand. -/
theorem pair_next (front i j : Bool) (p : Fin 3 ⊕ Fin 3) :
    (((pairDiskWeb front i j).subdivide (.inr ())).relabel (pairLabels front)).next p =
      (pairStackWeb front i j).next p := by
  simp only [pairDiskWeb, Web.bigonResolution, pairStackWeb, stackWeb, Web.relabel,
    Web.tensor, Web.subdivide, Web.surgery, Web.addCircle, Web.reglue, Web.reindex,
    viaEmbedding_eq_finite]
  decide +revert

/-- The three boundary cuts agree after subdividing the spare strand. -/
theorem pair_out (front i j : Bool) (p : Fin 3) :
    (((pairDiskWeb front i j).subdivide (.inr ())).relabel (pairLabels front)).out p =
      (pairStackWeb front i j).out p := by
  decide +revert

/-- Every resolution of the bigon, with its spare strand subdivided, is the resolution of
the two stacked crossings. -/
theorem pair_web (front i j : Bool) :
    ((pairDiskWeb front i j).subdivide (.inr ())).relabel (pairLabels front) =
      pairStackWeb front i j :=
  Web.ext (Equiv.ext (pair_next front i j)) (Function.Embedding.ext (pair_out front i j))

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A braid crossing at the first or the second site. -/
def braidCrossing (front positive : Bool) : Diagram P k (Fin 3) :=
  match front with
  | true => first positive
  | false => second positive

/-- The same crossing on its own two strands, as it occurs in the parallel bigon. -/
def pairCrossing (positive : Bool) : Diagram P k Bool :=
  match positive with
  | true => .positive FoamCat.swapArcs false true Bool.false_ne_true
  | false => .negative FoamCat.swapArcs false true Bool.false_ne_true

/-- Subdivision matrices intertwine two foams which agree on subdivided states. -/
private theorem subdivide_comm {X X' Y Y' : FoamCat P k (Fin 3)} (u : X.E) (u' : X'.E)
    (e : Option X.E ≃ Y.E) (e' : Option X'.E ≃ Y'.E)
    (f : X ⟶ X') (g : Y ⟶ Y') (t : X ⟶ Y) (t' : X' ⟶ Y')
    (ht : ∀ σ τ, t.val σ τ = Web.chi (X.web.Adm σ ∧ τ ∘ e = Web.extend (σ u) σ))
    (ht' : ∀ σ τ, t'.val σ τ = Web.chi (X'.web.Adm σ ∧ τ ∘ e' = Web.extend (σ u') σ))
    (h : ∀ σ τ, X.web.Adm σ → g.val (Web.extend (σ u) σ ∘ e.symm) τ =
      Web.chi (τ (e' none) = τ (e' (some u'))) * f.val σ (τ ∘ e' ∘ some)) :
    f ≫ t' = t ≫ g := by
  apply FoamCat.hom_ext
  ext σ τ
  have hl : (f ≫ t').val σ τ =
      Web.chi (τ (e' none) = τ (e' (some u'))) * f.val σ (τ ∘ e' ∘ some) := by
    rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ e' ∘ some), ht', mul_comm]
    · by_cases hf : f.val σ (τ ∘ e' ∘ some) = 0
      · rw [hf, mul_zero, mul_zero]
      · congr 2
        refine propext ((and_iff_right (f.property.supported _ _ hf).2.1).trans ?_)
        rw [Web.eq_extend_iff]
        exact and_iff_left rfl
    · intro ρ _ hρ
      have hn : ¬ (X'.web.Adm ρ ∧ τ ∘ e' = Web.extend (ρ u') ρ) := fun h =>
        hρ ((Web.eq_extend_iff _ _ _).mp h.2).2.symm
      rw [ht', Web.chi_neg hn, mul_zero]
    · simp
  have hr : (t ≫ g).val σ τ =
      Web.chi (X.web.Adm σ) * g.val (Web.extend (σ u) σ ∘ e.symm) τ := by
    rw [FoamCat.comp_val, Matrix.mul_apply,
      Finset.sum_eq_single (Web.extend (σ u) σ ∘ e.symm), ht]
    · congr 2
      exact propext (and_iff_left (by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]))
    · intro ρ _ hρ
      have hn : ¬ (X.web.Adm σ ∧ ρ ∘ e = Web.extend (σ u) σ) := fun h => hρ (by
        rw [← h.2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id])
      rw [ht, Web.chi_neg hn, zero_mul]
    · simp
  rw [hl, hr]
  by_cases hσ : X.web.Adm σ
  · rw [Web.chi_pos hσ, one_mul, h σ τ hσ]
  · rw [Web.chi_neg hσ, zero_mul]
    by_cases hf : f.val σ (τ ∘ e' ∘ some) = 0
    · rw [hf, mul_zero]
    · exact (hσ (f.property.supported _ _ hf).1).elim

/-- Place the two arcs of a crossing and the spare arc among the three strands. -/
def crossingLabels (front positive : Bool) : Bool ⊕ Unit ≃ Fin 3 where
  toFun
    | .inl b => if b = positive then pairArc front false else 2
    | .inr _ => pairArc front true
  invFun i := if i = 2 then .inl (!positive)
    else if i = pairArc front false then .inl positive else .inr ()
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- The resolutions of a crossing, indexed by its two-term complex. -/
def braidIndex (front positive : Bool) : Bool → (braidCrossing (P := P) (k := k)
    front positive).complex.X.ι :=
  match front, positive with
  | true, true => id
  | true, false => id
  | false, true => id
  | false, false => id

/-- The resolutions of the two-strand crossing. -/
def pairIndex (positive : Bool) : Bool → (pairCrossing (P := P) (k := k) positive).complex.X.ι :=
  match positive with
  | true => id
  | false => id

/-- The arcs of a resolved two-strand crossing and a spare arc label the braid resolution. -/
def leafLabels (front positive i : Bool) :
    ((pairCrossing (P := P) (k := k) positive).complex.X.X (pairIndex positive i)).E ⊕ Unit ≃
      ((braidCrossing (P := P) (k := k) front positive).complex.X.X
        (braidIndex front positive i)).E :=
  match front, positive, i with
  | true, true, true => crossingLabels true true
  | true, true, false => crossingLabels true true
  | true, false, true => crossingLabels true false
  | true, false, false => crossingLabels true false
  | false, true, true => crossingLabels false true
  | false, true, false => crossingLabels false true
  | false, false, true => crossingLabels false false
  | false, false, false => crossingLabels false false

private theorem labels_comp (front positive : Bool) (σ τ : Fin 3 → Bool) :
    σ = τ ↔ σ ∘ crossingLabels front positive ∘ Sum.inl =
        τ ∘ crossingLabels front positive ∘ Sum.inl ∧
      σ (crossingLabels front positive (.inr ())) =
        τ (crossingLabels front positive (.inr ())) := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ?_⟩
  funext x
  obtain ⟨y, rfl⟩ := (crossingLabels front positive).surjective x
  rcases y with b | ⟨⟩
  · exact congrFun h.1 b
  · exact h.2

omit [Invertible (2 : R)] in
/-- The saddle of a braid crossing is the two-strand saddle beside the spare arc. -/
private theorem leaf_saddle (front positive : Bool) (W : Web (Fin 3) (Fin 3)) (V : Web Bool Bool)
    (hW : ∀ σ, W.Adm σ) (hV : ∀ σ, V.Adm σ) (σ τ : Fin 3 → Bool) :
    W.saddleMat P (pairArc front false) 2 σ τ =
      V.saddleMat P false true (σ ∘ crossingLabels front positive ∘ Sum.inl)
          (τ ∘ crossingLabels front positive ∘ Sum.inl) *
        Web.chi (σ (crossingLabels front positive (.inr ())) =
          τ (crossingLabels front positive (.inr ()))) := by
  by_cases h : σ = τ
  · subst h
    simp only [Web.saddleMat, Matrix.diagonal_apply_eq, hW, hV, true_and]
    by_cases hc : σ (pairArc front false) = σ 2
    · cases positive <;> simp [crossingLabels, Web.chi, hc]
    · cases positive <;> simp [crossingLabels, Web.chi, hc, Ne.symm hc]
  · rw [Web.saddleMat, Matrix.diagonal_apply_ne _ h]
    rw [labels_comp front positive] at h
    by_cases h₁ : σ ∘ crossingLabels front positive ∘ Sum.inl =
        τ ∘ crossingLabels front positive ∘ Sum.inl
    · rw [Web.chi_neg fun h₂ => h ⟨h₁, h₂⟩, mul_zero]
    · rw [Web.saddleMat, Matrix.diagonal_apply_ne _ h₁, zero_mul]

omit [Invertible (2 : R)] in
/-- The identity of a braid resolution is the two-strand identity beside the spare arc. -/
private theorem leaf_proj (front positive : Bool) (W : Web (Fin 3) (Fin 3)) (V : Web Bool Bool)
    (hW : ∀ σ, W.Adm σ) (hV : ∀ σ, V.Adm σ) (σ τ : Fin 3 → Bool) :
    (W.proj σ τ : R) =
      V.proj (σ ∘ crossingLabels front positive ∘ Sum.inl)
          (τ ∘ crossingLabels front positive ∘ Sum.inl) *
        Web.chi (σ (crossingLabels front positive (.inr ())) =
          τ (crossingLabels front positive (.inr ()))) := by
  by_cases h : σ = τ
  · subst h
    simp [Web.proj, Web.chi, hW, hV]
  · rw [Web.proj_apply_ne _ h]
    rw [labels_comp front positive] at h
    by_cases h₁ : σ ∘ crossingLabels front positive ∘ Sum.inl =
        τ ∘ crossingLabels front positive ∘ Sum.inl
    · rw [Web.chi_neg fun h₂ => h ⟨h₁, h₂⟩, mul_zero]
    · rw [Web.proj_apply_ne _ h₁, zero_mul]

private theorem cut_adm {C : Type} (W : Web C C) (h : W.out = Function.Embedding.refl C)
    (σ : C → Bool) : W.Adm σ :=
  fun p hp => (hp ⟨p, by rw [h]; rfl⟩).elim

/-- A matrix entry of a braid crossing is the two-strand entry beside the spare arc. -/
private def LeafEntry (front positive i i' : Bool)
    (f : (braidCrossing (P := P) (k := k) front positive).complex.X.X
        (braidIndex front positive i) ⟶
      (braidCrossing (P := P) (k := k) front positive).complex.X.X (braidIndex front positive i'))
    (g : (pairCrossing (P := P) (k := k) positive).complex.X.X (pairIndex positive i) ⟶
      (pairCrossing (P := P) (k := k) positive).complex.X.X (pairIndex positive i')) : Prop :=
  ∀ σ τ, f.val σ τ =
    g.val (σ ∘ leafLabels (P := P) (k := k) front positive i ∘ Sum.inl)
        (τ ∘ leafLabels (P := P) (k := k) front positive i' ∘ Sum.inl) *
      Web.chi (σ (leafLabels (P := P) (k := k) front positive i (.inr ())) =
        τ (leafLabels (P := P) (k := k) front positive i' (.inr ())))

private theorem leafEntry_d (front positive i i' : Bool) :
    LeafEntry (P := P) (k := k) front positive i i'
      ((braidCrossing front positive).complex.d _ _) ((pairCrossing positive).complex.d _ _) := by
  intro σ τ
  cases i <;> cases i'
  case false.true =>
    cases front <;> cases positive
    · exact leaf_saddle false false (strands (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_saddle false true (secondTurnback (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_saddle true false (strands (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_saddle true true (firstTurnback (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
  all_goals
    cases front <;> cases positive <;> exact (zero_mul _).symm

private theorem leafEntry_id (front positive i i' : Bool) :
    LeafEntry (P := P) (k := k) front positive i i'
      ((𝟙 (braidCrossing (P := P) (k := k) front positive).complex.X :
        (braidCrossing front positive).complex.X ⟶ (braidCrossing front positive).complex.X) _ _)
      ((𝟙 (pairCrossing (P := P) (k := k) positive).complex.X :
        (pairCrossing positive).complex.X ⟶ (pairCrossing positive).complex.X) _ _) := by
  intro σ τ
  by_cases h : i = i'
  · subst h
    rw [Mat_.id_apply_self, Mat_.id_apply_self]
    cases i <;> cases front <;> cases positive
    · exact leaf_proj false false (strands (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj false true (secondTurnback (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj true false (strands (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj true true (firstTurnback (P := P) (k := k)).web (Web.smoothing true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj false false ((strands (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        ((Web.smoothing true).surgery false true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj false true ((secondTurnback (P := P) (k := k)).web.surgery
        (1 : Fin 3) (2 : Fin 3))
        ((Web.smoothing true).surgery false true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj true false ((strands (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        ((Web.smoothing true).surgery false true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
    · exact leaf_proj true true ((firstTurnback (P := P) (k := k)).web.surgery
        (0 : Fin 3) (2 : Fin 3))
        ((Web.smoothing true).surgery false true)
        (cut_adm _ rfl) (cut_adm _ rfl) σ τ
  · have h₁ : pairIndex (P := P) (k := k) positive i ≠ pairIndex positive i' := by
      cases positive <;> exact h
    have h₂ : braidIndex (P := P) (k := k) front positive i ≠ braidIndex front positive i' := by
      cases front <;> cases positive <;> exact h
    rw [Mat_.id_apply_of_ne _ _ _ h₁, Mat_.id_apply_of_ne _ _ _ h₂]
    exact (zero_mul _).symm

private theorem leaf_degree (front positive i : Bool) :
    (braidCrossing (P := P) (k := k) front positive).complex.deg (braidIndex front positive i) =
      (pairCrossing (P := P) (k := k) positive).complex.deg (pairIndex positive i) := by
  cases front <;> cases positive <;> rfl

private theorem leafEntry_sgn (front positive i i' : Bool) :
    LeafEntry (P := P) (k := k) front positive i i'
      ((braidCrossing front positive).complex.sgn _ _)
      ((pairCrossing positive).complex.sgn _ _) := by
  intro σ τ
  have h := leafEntry_id (P := P) (k := k) front positive i i' σ τ
  simp only [Cx.sgn, leaf_degree]
  rcases Int.even_or_odd ((pairCrossing (P := P) (k := k) positive).complex.deg
    (pairIndex positive i)) with hd | hd
  · simpa only [Int.negOnePow_even _ hd, one_smul] using h
  · simp only [Int.negOnePow_odd _ hd, Units.neg_smul, one_smul]
    exact (congrArg Neg.neg h).trans (neg_mul _ _).symm

/-- The web of a bigon and a spare strand in the disk of `pairDisk`. -/
def diskWeb {E F : Type} (front : Bool) (W : Web Bool E) (V : Web Bool F) :
    Web (Fin 3) ((E ⊕ F) ⊕ Unit) :=
  (((((W.tensor V).reglue FoamCat.bigonPerm).reindex FoamCat.bigonEmb).reglue
    (Equiv.swap false true)).tensor ⟨1, Function.Embedding.refl Unit⟩).reindex (pairBoundary front)

/-- Two crossings in the disk of the parallel R2 move. -/
def diskDiagram (front : Bool) (K L : Diagram P k Bool) : Diagram P k (Fin 3) :=
  (pairDisk front).plug (Diagram.compose FoamCat.bigonPerm FoamCat.bigonEmb K L)

private theorem disk_map_apply (front : Bool) {X X' Y Y' : FoamCat P k Bool}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : (X.E ⊕ Y.E) ⊕ Unit → Bool) (τ : (X'.E ⊕ Y'.E) ⊕ Unit → Bool)
    (h : (diskWeb front X.web Y.web).Adm σ) :
    ((FoamCat.reindex (pairBoundary front)).map (FoamCat.tensor.map
      ((FoamCat.reglue (Equiv.swap false true)).map ((FoamCat.reindex FoamCat.bigonEmb).map
        ((FoamCat.reglue FoamCat.bigonPerm).map (FoamCat.tensor.map f g))))
      (𝟙 (⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩ : FoamCat P k Unit)))).val σ τ =
      f.val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
        g.val (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) *
          Web.chi (σ (.inr ()) = τ (.inr ())) := by
  have hb : (((X.web.tensor Y.web).reglue FoamCat.bigonPerm).reindex FoamCat.bigonEmb).Adm
      (σ ∘ Sum.inl) :=
    (Web.reglue_adm _).mp (Web.tensor_adm.mp ((Web.reindex_adm _).mp h).1).1
  change ((diskWeb front X.web Y.web).proj ⬝ Web.tmul
    ((((X.web.tensor Y.web).reglue FoamCat.bigonPerm).reindex FoamCat.bigonEmb).proj ⬝
      Web.tmul f.val g.val) (Web.proj ⟨1, Function.Embedding.refl Unit⟩)) σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos h, one_mul, Web.tmul_apply, Web.proj,
    Matrix.diagonal_mul, Web.chi_pos hb, one_mul, Web.tmul_apply]
  congr 1
  by_cases hu : σ (.inr ()) = τ (.inr ())
  · have he : σ ∘ Sum.inr = τ ∘ Sum.inr := funext fun _ => hu
    rw [he, Web.proj_apply_self, Web.chi_pos hu, Web.chi_pos (cut_adm _ rfl _)]
  · rw [Web.proj_apply_ne _ fun he => hu (congrFun he ()), Web.chi_neg hu]

private theorem disk_d_apply (front : Bool) (K L : Diagram P k Bool)
    (i i' : K.complex.X.ι) (j j' : L.complex.X.ι)
    (σ : ((K.complex.X.X i).E ⊕ (L.complex.X.X j).E) ⊕ Unit → Bool)
    (τ : ((K.complex.X.X i').E ⊕ (L.complex.X.X j').E) ⊕ Unit → Bool)
    (h : (diskWeb front (K.complex.X.X i).web (L.complex.X.X j).web).Adm σ) :
    ((diskDiagram front K L).complex.d ((i, j), ()) ((i', j'), ())).val σ τ =
      ((K.complex.d i i').val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
          ((𝟙 L.complex.X : L.complex.X ⟶ L.complex.X) j j').val
            (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) +
        (K.complex.sgn i i').val (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
          (L.complex.d j j').val (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr)) *
        Web.chi (σ (.inr ()) = τ (.inr ())) := by
  let w : FoamCat P k Unit := ⟨Unit, ⟨1, Function.Embedding.refl _⟩, 0⟩
  let B := (FoamCat.reglue (Equiv.swap false true)).map ((FoamCat.reindex FoamCat.bigonEmb).map
    ((FoamCat.reglue FoamCat.bigonPerm).map
      ((FoamCat.tensor.tensor K.complex L.complex).d (i, j) (i', j'))))
  have hd : (diskDiagram front K L).complex.d ((i, j), ()) ((i', j'), ()) =
      (FoamCat.reindex (pairBoundary front)).map (FoamCat.tensor.map B (𝟙 w)) := by
    change (FoamCat.reindex (pairBoundary front)).map
      (FoamCat.tensor.map B ((𝟙 (Cx.single w 0).X : (Cx.single w 0).X ⟶ _) () ()) +
        FoamCat.tensor.map _ (0 : w ⟶ w)) = _
    rw [Pairing.map_zero_right, add_zero]
    erw [Mat_.id_apply_self]
    rfl
  have ht : (FoamCat.tensor.tensor K.complex L.complex).d (i, j) (i', j') =
      FoamCat.tensor.map (K.complex.d i i') ((𝟙 L.complex.X : L.complex.X ⟶ L.complex.X) j j') +
        FoamCat.tensor.map (K.complex.sgn i i') (L.complex.d j j') := rfl
  rw [hd]
  simp only [B, ht, Functor.map_add, Pairing.map_add_left]
  rw [add_mul, ← disk_map_apply front _ _ σ τ h, ← disk_map_apply front _ _ σ τ h]
  rfl

/-- Combine the arc labels of two crossings, sending the halves of the spare strand to the
spare arcs of the two factors. -/
def joinLabels {A B A' B' : Type} (e : A ⊕ Unit ≃ A') (f : B ⊕ Unit ≃ B') :
    Option ((A ⊕ B) ⊕ Unit) ≃ A' ⊕ B' :=
  Equiv.trans
    { toFun := fun
        | some (.inl (.inl a)) => .inl (.inl a)
        | some (.inl (.inr b)) => .inr (.inl b)
        | some (.inr u) => .inl (.inr u)
        | none => .inr (.inr ())
      invFun := fun
        | .inl (.inl a) => some (.inl (.inl a))
        | .inr (.inl b) => some (.inl (.inr b))
        | .inl (.inr u) => some (.inr u)
        | .inr (.inr _) => none
      left_inv := by rintro (_ | ((_ | _) | _)) <;> rfl
      right_inv := by rintro ((_ | _) | (_ | _)) <;> rfl }
    (Equiv.sumCongr e f)

private theorem joinLabels_eq (front : Bool) :
    joinLabels (crossingLabels front true) (crossingLabels front false) = pairLabels front :=
  Equiv.ext (by decide +revert)

private theorem pair_edge_apply (front i j i' j' : Bool)
    (σ : (((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true i)).E ⊕
      ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false j)).E) ⊕ Unit → Bool)
    (τ : ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i')).E ⊕
      ((braidCrossing (P := P) (k := k) front false).complex.X.X
        (braidIndex front false j')).E → Bool)
    (h : (diskWeb front ((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true i)).web
      ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false j)).web).Adm σ)
    (h' : Web.Adm (stackWeb
      ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i)).web
      ((braidCrossing (P := P) (k := k) front false).complex.X.X (braidIndex front false j)).web)
      (Web.extend (σ (.inr ())) σ ∘ (joinLabels (leafLabels (P := P) (k := k) front true i)
          (leafLabels (P := P) (k := k) front false j)).symm)) :
    let e' := joinLabels (leafLabels (P := P) (k := k) front true i')
      (leafLabels (P := P) (k := k) front false j')
    ((stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.d
      (braidIndex front true i, braidIndex front false j)
      (braidIndex front true i', braidIndex front false j')).val
        (Web.extend (σ (.inr ())) σ ∘ (joinLabels (leafLabels (P := P) (k := k) front true i)
          (leafLabels (P := P) (k := k) front false j)).symm) τ =
      Web.chi (τ (e' none) = τ (e' (some (.inr ())))) *
        ((diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.d
          ((pairIndex true i, pairIndex false j), ())
          ((pairIndex true i', pairIndex false j'), ())).val σ (τ ∘ e' ∘ some) := by
  intro e'
  let e := joinLabels (leafLabels (P := P) (k := k) front true i)
    (leafLabels (P := P) (k := k) front false j)
  let ρ := Web.extend (σ (.inr ())) σ ∘ e.symm
  have hρ (x) : ρ (e x) = Web.extend (σ (.inr ())) σ x :=
    congrArg (Web.extend (σ (.inr ())) σ) (e.symm_apply_apply x)
  have h₁ : (ρ ∘ Sum.inl) ∘ leafLabels (P := P) (k := k) front true i ∘ Sum.inl =
      σ ∘ Sum.inl ∘ Sum.inl := funext fun a => hρ (some (.inl (.inl a)))
  have h₂ : (ρ ∘ Sum.inr) ∘ leafLabels (P := P) (k := k) front false j ∘ Sum.inl =
      σ ∘ Sum.inl ∘ Sum.inr := funext fun a => hρ (some (.inl (.inr a)))
  have h₃ : (ρ ∘ Sum.inl) (leafLabels (P := P) (k := k) front true i (.inr ())) = σ (.inr ()) :=
    hρ (some (.inr ()))
  have h₄ : (ρ ∘ Sum.inr) (leafLabels (P := P) (k := k) front false j (.inr ())) = σ (.inr ()) :=
    hρ none
  refine (stack_d_entry (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)
    (braidIndex front true i, braidIndex front false j)
    (braidIndex front true i', braidIndex front false j') ρ τ h').trans ?_
  rw [disk_d_apply front _ _ _ _ _ _ σ _ h]
  unfold entry
  dsimp only
  rw [leafEntry_d front true i i', leafEntry_id front false j j', leafEntry_sgn front true i i',
    leafEntry_d front false j j', h₁, h₂, h₃, h₄]
  change (_ * Web.chi (σ (.inr ()) = τ (e' (some (.inr ()))))) *
      (_ * Web.chi (σ (.inr ()) = τ (e' none))) +
    (_ * Web.chi (σ (.inr ()) = τ (e' (some (.inr ()))))) *
      (_ * Web.chi (σ (.inr ()) = τ (e' none))) =
    Web.chi (τ (e' none) = τ (e' (some (.inr ())))) *
      (_ * Web.chi (σ (.inr ()) = τ (e' (some (.inr ())))))
  by_cases hs : σ (.inr ()) = τ (e' (some (.inr ())))
  · have hc : (Web.chi (σ (.inr ()) = τ (e' none)) : R) =
        Web.chi (τ (e' none) = τ (e' (some (.inr ())))) :=
      Web.chi_congr (by rw [hs, eq_comm])
    rw [hc, Web.chi_pos hs]
    simp only [mul_one]
    ring!
  · rw [Web.chi_neg hs]
    simp only [mul_zero, zero_mul, add_zero]

/-- A resolution of the bigon beside its spare strand, with its quantum shift. -/
def pairDiskObject (front i j : Bool) : FoamCat P k (Fin 3) :=
  ⟨(Bool ⊕ Bool) ⊕ Unit, pairDiskWeb front i j, crossingDegree true i + crossingDegree false j⟩

/-- The same resolution of the two stacked crossings. -/
def pairStackObject (front i j : Bool) : FoamCat P k (Fin 3) :=
  ⟨Fin 3 ⊕ Fin 3, pairStackWeb front i j, crossingDegree true i + crossingDegree false j⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Subdivision and relabelling preserve the stored quantum shift. -/
theorem pair_object (front i j : Bool) :
    ((pairDiskObject (P := P) (k := k) front i j).subdivide (.inr ())).relabel
      (pairLabels front) = pairStackObject front i j :=
  congrArg (fun W : Web (Fin 3) (Fin 3 ⊕ Fin 3) =>
    (⟨Fin 3 ⊕ Fin 3, W, crossingDegree true i + crossingDegree false j⟩ : FoamCat P k (Fin 3)))
    (pair_web front i j)

private theorem pairCrossing_obj (positive i : Bool) :
    (pairCrossing (P := P) (k := k) positive).complex.X.X (pairIndex positive i) =
      ⟨Bool, Web.smoothing (!i), crossingDegree positive i⟩ := by
  have h : (Web.smoothing true).surgery false true = Web.smoothing false :=
    Web.ext (Equiv.swap_mul_self false true) rfl
  cases i
  · cases positive <;> rfl
  · cases positive
    · exact congrArg (fun W => (⟨Bool, W, 1⟩ : FoamCat P k Bool)) h
    · exact congrArg (fun W => (⟨Bool, W, 0⟩ : FoamCat P k Bool)) h

private theorem braidCrossing_obj (front positive i : Bool) :
    (braidCrossing (P := P) (k := k) front positive).complex.X.X (braidIndex front positive i) =
      ⟨Fin 3, smoothing front (smoothingIndex positive i), crossingDegree positive i⟩ := by
  cases front <;> cases positive
  · exact second_negative_obj i
  · exact second_positive_obj i
  · exact first_negative_obj i
  · exact first_positive_obj i

/-- Two crossings placed in the disk of the R2 move, as objects. -/
private abbrev diskObject (front : Bool) (X Y : FoamCat P k Bool) : FoamCat P k (Fin 3) :=
  ⟨(X.E ⊕ Y.E) ⊕ Unit, diskWeb front X.web Y.web, X.shift + Y.shift + 0⟩

/-- Identify the cube term of the disk, including its stored shift. -/
theorem pair_disk_obj (front i j : Bool) :
    (diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.X.X
      ((pairIndex true i, pairIndex false j), ()) = pairDiskObject front i j := by
  change diskObject front ((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true i))
    ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false j)) = _
  rw [pairCrossing_obj, pairCrossing_obj]
  simp only [diskObject, add_zero]
  rfl

/-- Identify the cube term of the stacked crossings, including its stored shift. -/
theorem pair_stack_obj (front i j : Bool) :
    (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.X.X
      (braidIndex front true i, braidIndex front false j) = pairStackObject front i j := by
  change stackObject _ _ = _
  rw [braidCrossing_obj, braidCrossing_obj]
  rfl

/-- The recut of a resolution subdivides the spare strand and relabels the arcs. -/
def pairTerm (front i j : Bool) : FoamCat.WebRecut
    ((diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.X.X
      ((pairIndex true i, pairIndex false j), ()))
    ((stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.X.X
      (braidIndex front true i, braidIndex front false j)) :=
  (FoamCat.WebRecut.identify (pair_disk_obj front i j)).then
    ((FoamCat.WebRecut.subdivide (pairDiskObject (P := P) (k := k) front i j) (.inr ())).then
      ((FoamCat.WebRecut.relabel ((pairDiskObject (P := P) (k := k) front i j).subdivide (.inr ()))
        (pairLabels front)).then
        ((FoamCat.WebRecut.identify (pair_object front i j)).then
          (FoamCat.WebRecut.identify (pair_stack_obj front i j).symm))))

private theorem subdivide_relabel_val {E F : Type} [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq F] {W V : Web (Fin 3) E} {V' U : Web (Fin 3) F} {n m m' l : ℤ} (u : E)
    (e : Option E ≃ F) (h₁ : (⟨E, W, n⟩ : FoamCat P k (Fin 3)) = ⟨E, V, m⟩)
    (h₂ : (⟨F, (V.subdivide u).relabel e, m⟩ : FoamCat P k (Fin 3)) = ⟨F, V', m'⟩)
    (h₃ : (⟨F, V', m'⟩ : FoamCat P k (Fin 3)) = ⟨F, U, l⟩) (σ : E → Bool) (τ : F → Bool) :
    (eqToHom h₁ ≫ ((⟨E, V, m⟩ : FoamCat P k (Fin 3)).subdivisionIso u).hom ≫
      (((⟨E, V, m⟩ : FoamCat P k (Fin 3)).subdivide u).relabelIso e).hom ≫
        eqToHom h₂ ≫ eqToHom h₃).val σ τ =
      Web.chi (W.Adm σ ∧ τ ∘ e = Web.extend (σ u) σ) := by
  cases h₁
  cases h₂
  cases h₃
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  change (W.insertMat u ⬝ (W.subdivide u).relabelMat e) σ τ = _
  rw [Web.insertMat_mul_apply]
  by_cases h : W.Adm σ
  · rw [Web.chi_pos h, one_mul]
    exact Web.chi_congr (and_congr_left fun _ => iff_of_true
      ((Web.subdivide_adm W u _).mpr ⟨h, rfl⟩) h)
  · rw [Web.chi_neg h, zero_mul, Web.chi_neg fun hn => h hn.1]

private theorem recut_pair_val {X Y : FoamCat P k Bool} {X' Y' : FoamCat P k (Fin 3)}
    (front i j : Bool) (e : X.E ⊕ Unit ≃ X'.E) (f : Y.E ⊕ Unit ≃ Y'.E)
    (hX : X = ⟨Bool, Web.smoothing (!i), crossingDegree true i⟩)
    (hY : Y = ⟨Bool, Web.smoothing (!j), crossingDegree false j⟩)
    (hX' : X' = ⟨Fin 3, smoothing front (!i), crossingDegree true i⟩)
    (hY' : Y' = ⟨Fin 3, smoothing front j, crossingDegree false j⟩)
    (he : HEq e (crossingLabels front true)) (hf : HEq f (crossingLabels front false))
    (h₁ : diskObject front X Y = pairDiskObject front i j)
    (h₃ : pairStackObject front i j = stackObject X' Y')
    (σ : (X.E ⊕ Y.E) ⊕ Unit → Bool) (τ : X'.E ⊕ Y'.E → Bool) :
    (eqToHom h₁ ≫ ((pairDiskObject (P := P) (k := k) front i j).subdivisionIso (.inr ())).hom ≫
      (((pairDiskObject (P := P) (k := k) front i j).subdivide (.inr ())).relabelIso
        (pairLabels front)).hom ≫ eqToHom (pair_object front i j) ≫ eqToHom h₃).val σ τ =
      Web.chi ((diskWeb front X.web Y.web).Adm σ ∧
        τ ∘ joinLabels e f = Web.extend (σ (.inr ())) σ) := by
  subst hX hY hX' hY'
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hf
  have h := subdivide_relabel_val (P := P) (k := k)
    (W := diskWeb front (Web.smoothing (!i)) (Web.smoothing (!j))) (V := pairDiskWeb front i j)
    (V' := pairStackWeb front i j) (U := stackWeb (smoothing front (!i)) (smoothing front j))
    (.inr ()) (pairLabels front) h₁ (pair_object front i j) h₃ σ τ
  refine h.trans ?_
  exact congrArg (fun e : PairArcs ≃ Fin 3 ⊕ Fin 3 =>
    Web.chi ((pairDiskWeb front i j).Adm σ ∧ τ ∘ e = Web.extend (σ (.inr ())) σ))
    (joinLabels_eq front).symm

private theorem leafLabels_heq (front positive i : Bool) :
    HEq (leafLabels (P := P) (k := k) front positive i) (crossingLabels front positive) := by
  cases front <;> cases positive <;> cases i <;> rfl

private theorem pairTerm_val (front i j : Bool)
    (σ : (((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true i)).E ⊕
      ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false j)).E) ⊕ Unit → Bool)
    (τ : ((braidCrossing (P := P) (k := k) front true).complex.X.X (braidIndex front true i)).E ⊕
      ((braidCrossing (P := P) (k := k) front false).complex.X.X
        (braidIndex front false j)).E → Bool) :
    (pairTerm (P := P) (k := k) front i j).iso.hom.val σ τ =
      Web.chi ((diskWeb front
        ((pairCrossing (P := P) (k := k) true).complex.X.X (pairIndex true i)).web
        ((pairCrossing (P := P) (k := k) false).complex.X.X (pairIndex false j)).web).Adm σ ∧
        τ ∘ joinLabels (leafLabels (P := P) (k := k) front true i)
          (leafLabels (P := P) (k := k) front false j) = Web.extend (σ (.inr ())) σ) :=
  recut_pair_val front i j _ _ (pairCrossing_obj true i) (pairCrossing_obj false j)
    (braidCrossing_obj front true i) (braidCrossing_obj front false j)
    (leafLabels_heq front true i) (leafLabels_heq front false j)
    (pair_disk_obj front i j) (pair_stack_obj front i j).symm σ τ

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem pair_adm {X Y : FoamCat P k Bool} {X' Y' : FoamCat P k (Fin 3)}
    (front i j : Bool) (e : X.E ⊕ Unit ≃ X'.E) (f : Y.E ⊕ Unit ≃ Y'.E)
    (hX : X = ⟨Bool, Web.smoothing (!i), crossingDegree true i⟩)
    (hY : Y = ⟨Bool, Web.smoothing (!j), crossingDegree false j⟩)
    (hX' : X' = ⟨Fin 3, smoothing front (!i), crossingDegree true i⟩)
    (hY' : Y' = ⟨Fin 3, smoothing front j, crossingDegree false j⟩)
    (he : HEq e (crossingLabels front true)) (hf : HEq f (crossingLabels front false))
    (σ : (X.E ⊕ Y.E) ⊕ Unit → Bool) (h : (diskWeb front X.web Y.web).Adm σ) :
    (stackWeb X'.web Y'.web).Adm (Web.extend (σ (.inr ())) σ ∘ (joinLabels e f).symm) := by
  subst hX hY hX' hY'
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hf
  change (pairStackWeb front i j).Adm (Web.extend (σ (.inr ())) σ ∘
    (joinLabels (crossingLabels front true) (crossingLabels front false)).symm)
  rw [joinLabels_eq, ← pair_web, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id]
  exact (Web.subdivide_adm _ _ _).mpr ⟨h, rfl⟩

/-- The recuts of the bigon commute with every signed edge of the two squares
(F l.1272–1283). -/
theorem pair_edge (front i j i' j' : Bool) :
    (diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.d
        ((pairIndex true i, pairIndex false j), ()) ((pairIndex true i', pairIndex false j'), ()) ≫
      (pairTerm front i' j').iso.hom =
    (pairTerm front i j).iso.hom ≫
      (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.d
        (braidIndex front true i, braidIndex front false j)
        (braidIndex front true i', braidIndex front false j') :=
  subdivide_comm
    (X := (diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.X.X
      ((pairIndex true i, pairIndex false j), ()))
    (X' :=
      (diskDiagram front (pairCrossing (P := P) (k := k) true) (pairCrossing false)).complex.X.X
      ((pairIndex true i', pairIndex false j'), ()))
    (Y :=
      (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.X.X
      (braidIndex front true i, braidIndex front false j))
    (Y' :=
      (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex.X.X
      (braidIndex front true i', braidIndex front false j'))
    (Sum.inr ()) (Sum.inr ())
    (joinLabels (leafLabels (P := P) (k := k) front true i) (leafLabels front false j))
    (joinLabels (leafLabels (P := P) (k := k) front true i') (leafLabels front false j')) _ _ _ _
    (pairTerm_val front i j) (pairTerm_val front i' j') fun σ τ h =>
      pair_edge_apply front i j i' j' σ τ h (pair_adm front i j _ _
        (pairCrossing_obj true i) (pairCrossing_obj false j)
        (braidCrossing_obj front true i) (braidCrossing_obj front false j)
        (leafLabels_heq front true i) (leafLabels_heq front false j) σ h)

/-- The parallel bigon beside a spare strand is recut to the stack of its two crossings at the
first or the second site of the braid (ETW Lemma 4.12, l.1900–1924). -/
def pairRecut (front : Bool) : CubeRecut
    ((pairDisk (P := P) (k := k) front).plug ReidemeisterDiagram.parallelBigon).complex
    (stack (braidCrossing (P := P) (k := k) front true) (braidCrossing front false)).complex :=
  match front with
  | true =>
    { vertex :=
        { toFun := fun p => p.1
          invFun := fun p => (p, ())
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      term := fun p => pairTerm true p.1.1 p.1.2
      degree := fun p => by rcases p with ⟨⟨_ | _, _ | _⟩, _⟩ <;> rfl
      edge := fun p q => pair_edge true p.1.1 p.1.2 q.1.1 q.1.2 }
  | false =>
    { vertex :=
        { toFun := fun p => p.1
          invFun := fun p => (p, ())
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      term := fun p => pairTerm false p.1.1 p.1.2
      degree := fun p => by rcases p with ⟨⟨_ | _, _ | _⟩, _⟩ <;> rfl
      edge := fun p q => pair_edge false p.1.1 p.1.2 q.1.1 q.1.2 }

end ExoticS4.Gl2.Tangle.Movie.MM6
