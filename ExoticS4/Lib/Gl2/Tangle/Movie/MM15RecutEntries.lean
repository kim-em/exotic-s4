/- The recut-cylinder entries of the placed MM15 cubes (BN l.956–978, F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Recut
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormalCoefficients

/-!
# Colour transport along the MM15 recuts

The colour of each new subdivision is the colour at the retained site. The
bare circle, when present, is already in the source of the cylinder and keeps
its independent pigment.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory ReidemeisterThree
open scoped Web
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Extend a state of the first insertion through the remaining subdivisions. -/
def stripExtend (after turned i j : Bool) :
    (m : ℕ) → (NormalArcs 1 → Bool) → NormalArcs (m + 1) → Bool
  | 0, σ => σ
  | m + 1, σ =>
    let τ := stripExtend after turned i j m σ
    let a := retainedSite (insertionSites after turned i j (Fin.ofNat 6 (m + 1))) (m + 1)
    Web.extend (τ a) τ

/-- The successive colour extensions are admissible whenever the initial state is. -/
theorem stripExtend_adm (after turned i j : Bool) (σ : NormalArcs 1 → Bool)
    (h : (stripStage after turned i j 1).Adm σ) :
    (m : ℕ) → (stripStage after turned i j (m + 1)).Adm
      (stripExtend after turned i j m σ)
  | 0 => h
  | m + 1 => (Web.subdivide_adm (stripStage after turned i j (m + 1))
      (retainedSite (insertionSites after turned i j (Fin.ofNat 6 (m + 1))) (m + 1))
      (stripExtend after turned i j (m + 1) σ)).mpr
      ⟨stripExtend_adm after turned i j σ h m, rfl⟩

/-- The encoded state in the original strip carries all the prescribed retained colours. -/
def stripEncode (after turned i j : Bool) (σ : NormalArcs 1 → Bool) : StripArcs → Bool :=
  stripExtend after turned i j 5 σ ∘ (stripArcEquiv after turned i j).symm

/-- A subdivision sequence evaluates the matrix that follows it on the uniquely
extended state, with coefficient one. -/
theorem stripSuccessive_hom_mul_apply {I : Type} (after turned i j : Bool) (q : ℤ)
    (σ : NormalArcs 1 → Bool) (h : (stripStage after turned i j 1).Adm σ) (t : I) :
    (m : ℕ) → (M : Matrix (NormalArcs (m + 1) → Bool) I R) →
      ((stripSuccessiveIso (P := P) (k := k) after turned i j q m).hom.val ⬝ M) σ t =
        M (stripExtend after turned i j m σ) t
  | 0, M => by
    simp only [stripSuccessiveIso, Iso.refl_hom, FoamCat.id_val, Web.proj, Matrix.diagonal_mul,
      Web.chi_pos h, one_mul, stripExtend]
  | m + 1, M => by
    change (((stripSuccessiveIso (P := P) (k := k) after turned i j q m).hom.val ⬝
      (stripStage after turned i j (m + 1)).insertMat
        (retainedSite (insertionSites after turned i j (Fin.ofNat 6 (m + 1))) (m + 1))) ⬝ M)
      σ t = _
    rw [Matrix.mul_assoc, stripSuccessive_hom_mul_apply after turned i j q σ h,
      Web.insertMat_mul_apply, Web.chi_pos (stripExtend_adm after turned i j σ h m), one_mul,
      stripExtend]

private theorem comp_webEqHom_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} (q : ℤ)
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, q⟩)
    (f : X ⟶ (⟨E, W, q⟩ : FoamCat P k C)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The actual forward recut has coefficient one at the encoded state. -/
theorem stripStageCylinder_hom_apply (after turned i j : Bool) (q : ℤ)
    (σ : NormalArcs 1 → Bool) (h : (stripStage after turned i j 1).Adm σ)
    (τ : StripArcs → Bool) :
    (stripStageCylinder (P := P) (k := k) after turned i j q).hom.val σ τ =
      Web.chi (τ = stripEncode after turned i j σ) := by
  simp only [stripStageCylinder, Iso.trans_hom, eqToIso.hom, ← Category.assoc, comp_webEqHom_val]
  rw [FoamCat.comp_val, FoamCat.relabelIso, FoamCat.homMk_val,
    stripSuccessive_hom_mul_apply after turned i j q σ h]
  simp only [stripStageObj, Web.relabelMat, stripExtend_adm after turned i j σ h 5,
    true_and, stripEncode]
  exact Web.chi_congr ((stripArcEquiv after turned i j).eq_comp_symm _ _).symm

private theorem transpose_trans {C : Type} {X Y Z : FoamCat P k C}
    {e : X ≅ Y} {f : Y ≅ Z}
    (he : e.inv.val = e.hom.val.transpose) (hf : f.inv.val = f.hom.val.transpose) :
    (e ≪≫ f).inv.val = (e ≪≫ f).hom.val.transpose := by
  simp only [Iso.trans_inv, Iso.trans_hom, FoamCat.comp_val, Matrix.transpose_mul, he, hf]

private theorem transpose_webEqIso {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} (q : ℤ)
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, q⟩) :
    (eqToIso h).inv.val = (eqToIso h).hom.val.transpose := by
  cases h
  exact (Matrix.diagonal_transpose _).symm

private theorem stripSuccessiveIso_inv_val (after turned i j : Bool) (q : ℤ) :
    (m : ℕ) → (stripSuccessiveIso (P := P) (k := k) after turned i j q m).inv.val =
      (stripSuccessiveIso after turned i j q m).hom.val.transpose
  | 0 => (Matrix.diagonal_transpose _).symm
  | m + 1 => transpose_trans (stripSuccessiveIso_inv_val after turned i j q m) rfl

/-- Reading the same recut backwards is ordinary matrix transposition. -/
theorem stripStageCylinder_inv_val (after turned i j : Bool) (q : ℤ) :
    (stripStageCylinder (P := P) (k := k) after turned i j q).inv.val =
      (stripStageCylinder after turned i j q).hom.val.transpose :=
  transpose_trans (stripSuccessiveIso_inv_val after turned i j q 5)
    (transpose_trans rfl (transpose_webEqIso q _))

/-- The inverse recut extracts an encoded state with the same coefficient. -/
theorem stripStageCylinder_inv_apply (after turned i j : Bool) (q : ℤ)
    (σ : NormalArcs 1 → Bool) (h : (stripStage after turned i j 1).Adm σ)
    (τ : StripArcs → Bool) :
    (stripStageCylinder (P := P) (k := k) after turned i j q).inv.val τ σ =
      Web.chi (τ = stripEncode after turned i j σ) :=
  (congrArg (fun M => M τ σ) (stripStageCylinder_inv_val after turned i j q)).trans
    (stripStageCylinder_hom_apply after turned i j q σ h τ)

/-- A recut foam is evaluated at the two encoded strip states. -/
theorem stripStageCylinder_transport_apply (after turned i j after' turned' l m : Bool) (q r : ℤ)
    (f : (⟨StripArcs, placedWeb after turned i j, q⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨StripArcs, placedWeb after' turned' l m, r⟩)
    (σ τ : NormalArcs 1 → Bool) (hσ : (stripStage after turned i j 1).Adm σ)
    (hτ : (stripStage after' turned' l m 1).Adm τ) :
    ((stripStageCylinder after turned i j q).hom ≫ f ≫
      (stripStageCylinder after' turned' l m r).inv).val σ τ =
      f.val (stripEncode after turned i j σ) (stripEncode after' turned' l m τ) := by
  simp only [FoamCat.comp_val, Matrix.mul_apply, stripStageCylinder_hom_apply _ _ _ _ _ σ hσ,
    stripStageCylinder_inv_apply _ _ _ _ _ τ hτ, Web.chi, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The first insertion is coloured by the retained site or by the independent
circle pigment. -/
def stripInitial (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    NormalArcs 1 → Bool :=
  Web.extend (if hasCircle after turned i j then t
    else σ (retainedSite (insertionSites after turned i j 0) 0)) σ

/-- Outgoing boundary label for each arc in each strip resolution. Label `3`
records the sole independent circle pigment when a circle is present. -/
def stripColourLabels (after turned i j : Bool) (a : StripArcs) : Fin 4 :=
  (match after, turned with
  | false, false => ![![0, 1, 2, 0, 1, 2, 0, 1, 2], ![0, 0, 2, 0, 1, 2, 1, 1, 2],
      ![0, 1, 0, 0, 1, 0, 0, 1, 2], ![0, 0, 1, 0, 1, 1, 1, 1, 2]]
  | false, true => ![![0, 1, 2, 2, 1, 2, 2, 1, 2], ![0, 2, 2, 2, 1, 2, 1, 1, 2],
      ![0, 1, 3, 3, 1, 3, 3, 1, 2], ![0, 1, 1, 1, 1, 1, 1, 1, 2]]
  | true, false => ![![0, 1, 2, 0, 1, 2, 0, 1, 2], ![0, 1, 2, 1, 1, 2, 1, 1, 2],
      ![0, 1, 0, 0, 1, 2, 2, 1, 2], ![0, 1, 1, 1, 1, 2, 2, 1, 2]]
  | true, true => ![![0, 0, 2, 0, 0, 2, 0, 1, 2], ![0, 3, 2, 3, 3, 2, 3, 1, 2],
      ![0, 2, 0, 0, 2, 2, 2, 1, 2], ![0, 2, 2, 2, 2, 2, 2, 1, 2]] :
      Fin 4 → Fin 9 → Fin 4) (stripIndex i j) (normalArcNumber a)

/-- The expanded colouring in the three-layer strip, with an optional circle. -/
def stripColour (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) : StripArcs → Bool :=
  fun a => let c := stripColourLabels after turned i j a
    if c = 3 then t else σ (Fin.ofNat 3 c.val)

private theorem stripExtend_labels (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    stripExtend after turned i j 5 (stripInitial after turned i j σ t) =
      stripColour after turned i j σ t ∘ stripArcMap after turned i j := by
  decide +revert

/-- The cylinder's encoded colour is the colour of its boundary arc or of the
bare circle, with the complete finite routing table made explicit. -/
theorem stripEncode_initial (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    stripEncode after turned i j (stripInitial after turned i j σ t) =
      stripColour after turned i j σ t :=
  ((stripArcEquiv after turned i j).eq_comp_symm _ _).mpr
    (stripExtend_labels after turned i j σ t).symm |>.symm

private theorem stripMatching_adm (after turned i j : Bool) (σ : Fin 3 → Bool) :
    (stripStage after turned i j 0).Adm σ := fun a ha => (ha ⟨a, rfl⟩).elim

/-- Every pair of boundary colours and a possible circle colour is admissible
in the corresponding web, before any further subdivisions. -/
theorem stripInitial_adm (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    (stripStage after turned i j 1).Adm (stripInitial after turned i j σ t) := by
  cases h : hasCircle after turned i j
  · let W := stripStage after turned i j 0
    let a := retainedSite (insertionSites after turned i j 0) 0
    simpa [stripStage, stripInitial, h, W, a] using
      (Web.subdivide_adm W a (Web.extend (σ a) σ)).mpr
        ⟨stripMatching_adm after turned i j σ, rfl⟩
  · simpa [stripStage, stripInitial, h] using
      (Web.addCircle_adm (W := stripStage after turned i j 0)
        (τ := Web.extend t σ)).mpr (stripMatching_adm after turned i j σ)

/-- The colour lookup parametrizes admissible states in the original strip. -/
theorem stripColour_adm (after turned i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    (placedWeb after turned i j).Adm (stripColour after turned i j σ t) := by
  rw [strip_relabel, Web.relabel_adm]
  exact (stripExtend_labels after turned i j σ t) ▸
    stripExtend_adm after turned i j (stripInitial after turned i j σ t)
      (stripInitial_adm after turned i j σ t) 5

/-- The two boundary colours carried by the front saddle arcs. At a split,
both arcs have the same boundary colour and the new circle takes that colour. -/
def frontPigments (after i j : Bool) : Fin 3 × Fin 3 :=
  if after then if j then (2, 1) else if i then (1, 1) else (0, 1)
  else if i && j then (0, 1) else if j then (0, 0) else (0, 2)

private theorem frontColourTable (after i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    let a := frontArcs after 0
    let b := frontArcs after (siteArc (!after))
    let p := frontPigments after i j
    let S := stripColour after false i j σ false
    let T := stripColour after true i j σ t
    S a = σ p.1 ∧ S b = σ p.2 ∧
      (S = T ↔ if hasCircle after true i j then t = σ p.1 else σ p.1 = σ p.2) := by
  decide +revert

omit [Invertible (2 : R)] in
/-- Before the integral circle splitting, each genuine strip saddle has the
T2 pigment of its active arcs. The circle, when created, carries that pigment. -/
theorem frontSaddle_coefficient (after i j : Bool) (σ : Fin 3 → Bool) (t : Bool) :
    let p := frontPigments after i j
    (placedWeb after false i j).saddleMat P (frontArcs after 0) (frontArcs after (siteArc (!after)))
        (stripColour after false i j σ false) (stripColour after true i j σ t) =
      Web.chi (if hasCircle after true i j then t = σ p.1 else σ p.1 = σ p.2) *
        Spikes.T2.saddle P (σ p.1) (σ p.2) := by
  dsimp only
  obtain ⟨ha, hb, hc⟩ := frontColourTable after i j σ t
  simp only [Web.saddleMat, Matrix.diagonal_apply, ha, hb,
    stripColour_adm, true_and, hc, Spikes.T2.saddle]
  split_ifs <;> simp_all [Web.chi]

end ExoticS4.Gl2.Tangle.MovieMove.MM15
