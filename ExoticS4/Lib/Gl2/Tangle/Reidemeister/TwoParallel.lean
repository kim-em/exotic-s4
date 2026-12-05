/-
Parallel Reidemeister II by transposing the concrete cap/cup identities (F l.1272-1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoRelations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.FourTermSwap
/-! # The parallel RII contraction

Exchanging the crossing indices puts the circle at the first middle vertex. The
parallel cap/cup and differential matrices are the signed transposes of the
antiparallel matrices. Thus the same local cancellation and neck identities apply;
no Reidemeister equivalence is assumed in constructing these foams (F l.1272-1283).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
open scoped Web
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]
/-- A simultaneous quantum shift, retaining the same actual foam matrices. -/
def qshift (n : ℤ) : FoamCat P k Bool ⥤ FoamCat P k Bool where
  obj X := ⟨X.E, X.web, X.shift + n⟩
  map f := homMk f.val (f.property.of_eq (by dsimp; omega))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The reversed undotted cap, with the negative tensor sign. -/
def betaP : resolution (P := P) (k := k) true false 0 ⟶ resolution true true (-1) :=
  -(isoB.inv ≫ cap ≫ ((qshift (P := P) (k := k) (-2)).mapIso isoD).hom)
/-- The reversed undotted cup for the parallel cancellation. -/
def gammaP : resolution (P := P) (k := k) false false 1 ⟶ resolution true false 0 :=
  ((qshift (P := P) (k := k) 2).mapIso isoA).inv ≫ cup ≫ isoB.hom
theorem betaP_val : (betaP (P := P) (k := k)).val = -(gamma (P := P) (k := k)).val.transpose := by
  change -((isoB (P := P) (k := k)).inv.val ⬝
    ((cap (P := P) (k := k)).val ⬝ (isoD (P := P) (k := k)).hom.val)) =
    -(gamma (P := P) (k := k)).val.transpose
  simp only [gamma, comp_val, Matrix.transpose_mul, isoB_inv_val, isoD_inv_val,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rfl
theorem gammaP_val : (gammaP (P := P) (k := k)).val = (beta (P := P) (k := k)).val.transpose := by
  change (isoA (P := P) (k := k)).inv.val ⬝
    ((cup (P := P) (k := k)).val ⬝ (isoB (P := P) (k := k)).hom.val) =
      (beta (P := P) (k := k)).val.transpose
  simp only [beta, comp_val, Matrix.transpose_mul, isoB_inv_val, isoA_inv_val,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  rfl

/-- The actual parallel crossing pair from the RII skeleton. -/
abbrev parallelCx : Cx (FoamCat P k Bool) :=
  bigon ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true)
    (swapArcs.negCrossing Bool.false_ne_true)
theorem par_webB :
    ((parallelCx (P := P) (k := k)).X.X (false, true)).web = Web.bigonResolution true false := by
  simp [parallelCx, bigon, compose, Cx.map, Functor.mapMat_, Pairing.tensor,
    Pairing.matObj, tensor, tensorObj, reglue, reindex, posCrossing, negCrossing,
    Cx.twoTerm, Cx.twoTermX, surgery, shiftBy, swapArcs, Web.surgery,
    Web.bigonResolution, Web.smoothing, cond, Equiv.swap_mul_self]

theorem par_webD :
    ((parallelCx (P := P) (k := k)).X.X (true, true)).web = Web.bigonResolution false false := by
  simp [parallelCx, bigon, compose, Cx.map, Functor.mapMat_, Pairing.tensor,
    Pairing.matObj, tensor, tensorObj, reglue, reindex, posCrossing, negCrossing,
    Cx.twoTerm, Cx.twoTermX, surgery, shiftBy, swapArcs, Web.surgery,
    Web.bigonResolution, Web.smoothing, cond, Equiv.swap_mul_self]

theorem par_webV :
    ((parallelCx (P := P) (k := k)).X.X (true, false)).web = Web.bigonResolution false true := by
  simp [parallelCx, bigon, compose, Cx.map, Functor.mapMat_, Pairing.tensor,
    Pairing.matObj, tensor, tensorObj, reglue, reindex, posCrossing, negCrossing,
    Cx.twoTerm, Cx.twoTermX, surgery, shiftBy, swapArcs, Web.surgery,
    Web.bigonResolution, Web.smoothing, cond, Equiv.swap_mul_self]

/-- A web equality induces a cylinder isomorphism without changing the arc labels. -/
def webIso {W W' : Web Bool (Bool ⊕ Bool)} (n : ℤ) (h : W = W') :
    (⟨Bool ⊕ Bool,W,n⟩ : FoamCat P k Bool) ≅ ⟨Bool ⊕ Bool,W',n⟩ :=
  eqToIso (congrArg (fun V : Web Bool (Bool ⊕ Bool) =>
    (⟨Bool ⊕ Bool,V,n⟩ : FoamCat P k Bool)) h)
theorem webIso_hom_val {W W' : Web Bool (Bool ⊕ Bool)} (n : ℤ) (h : W = W') :
    (webIso (P := P) (k := k) n h).hom.val = W.proj := by
  cases h
  rfl
theorem webIso_inv_val {W W' : Web Bool (Bool ⊕ Bool)} (n : ℤ) (h : W = W') :
    (webIso (P := P) (k := k) n h).inv.val = W'.proj := by
  cases h
  rfl
/-- Identify the actual circle vertex with the verified circle resolution. -/
def normB : (parallelCx (P := P) (k := k)).X.X (false, true) ≅ resolution true false 0 :=
  webIso 0 (par_webB)
/-- Identify the actual final vertex with the verified matching resolution. -/
def normD : (parallelCx (P := P) (k := k)).X.X (true, true) ≅ resolution false false 1 :=
  webIso 1 (par_webD)
/-- Identify the actual surviving vertex with the verified exchanged matching. -/
def normV : (parallelCx (P := P) (k := k)).X.X (true, false) ≅ resolution false true 0 :=
  webIso 0 (par_webV)

/-- The concrete cap from the actual parallel circle vertex. -/
def betaActual : (parallelCx (P := P) (k := k)).X.X (false, true) ⟶
    (parallelCx (P := P) (k := k)).X.X (false, false) := normB.hom ≫ betaP
/-- The concrete cup into the actual parallel circle vertex. -/
def gammaActual : (parallelCx (P := P) (k := k)).X.X (true, true) ⟶
    (parallelCx (P := P) (k := k)).X.X (false, true) := normD.hom ≫ gammaP ≫ normB.inv
theorem betaActual_val : (betaActual (P := P) (k := k)).val =
    -(gamma (P := P) (k := k)).val.transpose := by
  change (normB (P := P) (k := k)).hom.val ⬝ (betaP (P := P) (k := k)).val = _
  rw [show (normB (P := P) (k := k)).hom.val = (Web.bigonResolution true false).proj by
    exact (webIso_hom_val 0 par_webB).trans (congrArg
      (fun W : Web Bool (Bool ⊕ Bool) => (W.proj : Matrix _ _ R)) par_webB)]
  have h := congrArg Subtype.val (Category.id_comp (betaP (P := P) (k := k)))
  exact h.trans betaP_val
theorem gammaActual_val : (gammaActual (P := P) (k := k)).val =
    (beta (P := P) (k := k)).val.transpose := by
  change (normD (P := P) (k := k)).hom.val ⬝
    ((gammaP (P := P) (k := k)).val ⬝ (normB (P := P) (k := k)).inv.val) = _
  rw [show (normD (P := P) (k := k)).hom.val = (Web.bigonResolution false false).proj by
    exact (webIso_hom_val 1 par_webD).trans (congrArg
      (fun W : Web Bool (Bool ⊕ Bool) => (W.proj : Matrix _ _ R)) par_webD)]
  rw [show (normB (P := P) (k := k)).inv.val = (Web.bigonResolution true false).proj by
    exact webIso_inv_val 0 par_webB]
  have h := congrArg Subtype.val (Category.id_comp (gammaP (P := P) (k := k) ≫
    𝟙 (resolution true false 0)))
  exact h.trans ((congrArg Subtype.val (Category.comp_id gammaP)).trans gammaP_val)

/-- The signed first differential after exchanging the crossing indices. -/
def edgePA := (parallelCx (P := P) (k := k)).d (false, false) (false, true)
/-- The edge from the first vertex to the surviving parallel matching. -/
def edgePB := (parallelCx (P := P) (k := k)).d (false, false) (true, false)
/-- The edge from the parallel circle vertex to the last vertex. -/
def edgePC := (parallelCx (P := P) (k := k)).d (false, true) (true, true)
/-- The edge from the surviving parallel matching to the last vertex. -/
def edgePD := (parallelCx (P := P) (k := k)).d (true, false) (true, true)

theorem edgePA_val : (edgePA (P := P) (k := k)).val =
    -(edgeC (P := P) (k := k)).val.transpose := by
  unfold edgePA parallelCx
  rw [bigon_d_apply, tensor_d_apply]
  have hK : ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).d false false = 0 := rfl
  rw [hK, Pairing.map_zero_left, zero_add]
  have hs : ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).sgn false false =
      -𝟙 (((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).X.X false) := by
    change (-1 : ℤ).negOnePow • ((𝟙 ((swapArcs (P := P) (k := k)).posCrossing
      Bool.false_ne_true).X) false false) = _
    erw [Mat_.id_apply_self]
    simp [Int.negOnePow_neg, Units.smul_def]
  erw [hs, Pairing.map_neg_left, Functor.map_neg, Functor.map_neg, neg_val]
  change -((Web.bigonResolution true true).proj ⬝ Web.tmul
    (Web.smoothing true).proj ((Web.smoothing true).saddleMat P false true)) = _
  rw [edgeC_val, Matrix.diagonal_transpose]
  congr 1
  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hw : ∀ ξ : Bool → Bool, (Web.smoothing true).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.smoothing]
  simp only [Web.chi_pos (hw (σ ∘ Sum.inl)), one_mul]
  cases h0 : σ (.inl false) <;> cases h1 : σ (.inl true) <;>
    cases h2 : σ (.inr false) <;> cases h3 : σ (.inr true) <;>
    simp [Web.bigonResolution_adm, Web.chi, hw, Function.comp_def, h0, h2, h3]
theorem edgePB_val : (edgePB (P := P) (k := k)).val =
    (edgeD (P := P) (k := k)).val.transpose := by
  unfold edgePB parallelCx
  rw [bigon_d_apply, tensor_d_apply]
  have hL : ((swapArcs (P := P) (k := k)).negCrossing Bool.false_ne_true).d false false = 0 := rfl
  rw [hL, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  change (Web.bigonResolution true true).proj ⬝ Web.tmul ((Web.smoothing true).saddleMat P false
    true)
    (Web.smoothing true).proj = _

  rw [edgeD_val, Matrix.diagonal_transpose]

  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hw : ∀ (s : Bool) (ξ : Bool → Bool), (Web.smoothing s).Adm ξ := by
    intro s ξ
    simp [Web.Adm, Web.smoothing]
  cases h0 : σ (.inl false) <;> cases h1 : σ (.inl true) <;>
    cases h2 : σ (.inr false) <;> cases h3 : σ (.inr true) <;>
    simp [Web.bigonResolution_adm, Web.chi, hw, Function.comp_def, h0, h1, h2, h3]

theorem edgePC_val : (edgePC (P := P) (k := k)).val =
    (edgeA (P := P) (k := k)).val.transpose := by
  unfold edgePC parallelCx
  rw [bigon_d_apply, tensor_d_apply]
  have hL : ((swapArcs (P := P) (k := k)).negCrossing Bool.false_ne_true).d true true = 0 := rfl
  rw [hL, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  change ((parallelCx (P := P) (k := k)).X.X (false, true)).web.proj ⬝ Web.tmul ((Web.smoothing
    true).saddleMat P false true)
    ((Web.smoothing true).surgery false true).proj = _
  erw [par_webB]
  rw [edgeA_val, Matrix.diagonal_transpose]

  simp only [Web.saddleMat, Web.proj]
  erw [tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  change Bool ⊕ Bool → Bool at σ
  change Web.chi ((Web.bigonResolution true false).Adm σ) *
    ((Web.chi ((Web.smoothing true).Adm (σ ∘ Sum.inl) ∧
      σ (.inl false) = σ (.inl true)) * (P.r (σ (.inl false)) : R)) *
      Web.chi (((Web.smoothing true).surgery false true).Adm (σ ∘ Sum.inr))) =
      Web.chi ((Web.bigonResolution false false).Adm σ) * (P.r (σ (.inl false)) : R)
  have hw : ∀ (s : Bool) (ξ : Bool → Bool), (Web.smoothing s).Adm ξ := by
    intro s ξ
    simp [Web.Adm, Web.smoothing]
  have hw' : ∀ ξ : Bool → Bool, ((Web.smoothing true).surgery false true).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.surgery, Web.smoothing]
  cases h0 : σ (.inl false) <;> cases h1 : σ (.inl true) <;>
    cases h2 : σ (.inr false) <;> cases h3 : σ (.inr true) <;>
    simp [Web.bigonResolution_adm, Web.chi, hw, hw', Function.comp_def, h0, h1, h2]


theorem edgePD_val : (edgePD (P := P) (k := k)).val =
    -(edgeB (P := P) (k := k)).val.transpose := by
  unfold edgePD parallelCx
  rw [bigon_d_apply, tensor_d_apply]
  have hK : ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).d true true = 0 := rfl
  rw [hK, Pairing.map_zero_left, zero_add]
  have hs : ((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).sgn true true =
      𝟙 (((swapArcs (P := P) (k := k)).posCrossing Bool.false_ne_true).X.X true) := by
    change (0 : ℤ).negOnePow • ((𝟙 ((swapArcs (P := P) (k := k)).posCrossing
      Bool.false_ne_true).X) true true) = _
    erw [Mat_.id_apply_self]
    simp
  rw [hs]
  change ((parallelCx (P := P) (k := k)).X.X (true, false)).web.proj ⬝ Web.tmul
    ((Web.smoothing true).surgery false true).proj
    ((Web.smoothing true).saddleMat P false true) = _
  erw [par_webV]
  rw [edgeB_val, Matrix.transpose_neg, neg_neg, Matrix.diagonal_transpose]
  simp only [Web.saddleMat, Web.proj]
  erw [tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  change Bool ⊕ Bool → Bool at σ
  change Web.chi ((Web.bigonResolution false true).Adm σ) *
    (Web.chi (((Web.smoothing true).surgery false true).Adm (σ ∘ Sum.inl)) *
      (Web.chi ((Web.smoothing true).Adm (σ ∘ Sum.inr) ∧
        σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R))) =
    Web.chi ((Web.bigonResolution false false).Adm σ ∧
      σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R)
  have hw : ∀ ξ : Bool → Bool, (Web.smoothing true).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.smoothing]
  have hw' : ∀ ξ : Bool → Bool, ((Web.smoothing true).surgery false true).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.surgery, Web.smoothing]
  cases h0 : σ (.inl false) <;> cases h1 : σ (.inl true) <;>
    cases h2 : σ (.inr false) <;> cases h3 : σ (.inr true) <;>
    simp [Web.bigonResolution_adm, Web.chi, hw, hw', Function.comp_def, h0, h1, h2, h3]

theorem edgePA_betaActual : edgePA ≫ betaActual =
    𝟙 ((parallelCx (P := P) (k := k)).X.X (false, false)) := by
  apply hom_ext
  change (edgePA (P := P) (k := k)).val ⬝ (betaActual (P := P) (k := k)).val =
    ((Web.bigonResolution true true).proj : Matrix _ _ R)
  have h := congrArg Subtype.val (gamma_edgeC (P := P) (k := k))
  change (gamma (P := P) (k := k)).val ⬝ (edgeC (P := P) (k := k)).val =
    ((Web.bigonResolution true true).proj : Matrix _ _ R) at h
  calc
    _ = -(edgeC (P := P) (k := k)).val.transpose ⬝
        -(gamma (P := P) (k := k)).val.transpose :=
      congrArg₂ (fun (M N : Matrix ((Bool ⊕ Bool) → Bool) ((Bool ⊕ Bool) → Bool) R) => M ⬝ N)
        edgePA_val betaActual_val
    _ = ((gamma (P := P) (k := k)).val ⬝ (edgeC (P := P) (k := k)).val).transpose := by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul]
    _ = _ := (congrArg Matrix.transpose h).trans (Matrix.diagonal_transpose _)

set_option maxHeartbeats 800000 in
-- Elaborating the actual tensor cube carries dependent arc types through the planar functors.
theorem gammaActual_edgePC : gammaActual ≫ edgePC =
    𝟙 ((parallelCx (P := P) (k := k)).X.X (true, true)) := by
  apply hom_ext
  erw [comp_val, gammaActual_val, edgePC_val, ← Matrix.transpose_mul]
  have h := congrArg Subtype.val (edgeA_beta (P := P) (k := k))
  erw [comp_val, id_val] at h
  erw [h, Matrix.diagonal_transpose, id_val]
  exact (congrArg (fun W : Web Bool (Bool ⊕ Bool) => (W.proj : Matrix _ _ R)) par_webD).symm

theorem gammaActual_betaActual : gammaActual ≫ betaActual =
    (0 : (parallelCx (P := P) (k := k)).X.X (true, true) ⟶
      (parallelCx (P := P) (k := k)).X.X (false, false)) := by
  apply hom_ext
  erw [comp_val, gammaActual_val, betaActual_val, Matrix.mul_neg, ← Matrix.transpose_mul]
  have h := congrArg Subtype.val (gamma_beta (P := P) (k := k))
  erw [comp_val, zero_val] at h
  erw [h, Matrix.transpose_zero, neg_zero, zero_val]

set_option maxHeartbeats 800000 in
-- Elaborating the actual tensor cube carries dependent arc types through the planar functors.
theorem middleActual : betaActual ≫ edgePA + edgePC ≫ gammaActual +
    (betaActual ≫ edgePB) ≫ edgePD ≫ gammaActual =
      𝟙 ((parallelCx (P := P) (k := k)).X.X (false, true)) := by
  apply hom_ext
  have h := congrArg (fun f => f.val.transpose) (neck_id (P := P) (k := k))
  simp only [neck, add_val, comp_val, Matrix.transpose_add, Matrix.transpose_mul,
    id_val, Web.proj, Matrix.diagonal_transpose] at h
  simp only [add_val, comp_val, betaActual_val, gammaActual_val, edgePA_val,
    edgePB_val, edgePC_val, edgePD_val, Matrix.neg_mul, Matrix.mul_neg, neg_neg, id_val]
  erw [show ((parallelCx (P := P) (k := k)).X.X (false, true)).web.proj =
      ((Web.bigonResolution true false).proj : Matrix _ _ R) from
    congrArg (fun W : Web Bool (Bool ⊕ Bool) => (W.proj : Matrix _ _ R)) par_webB]
  have h' := h
  rw [add_comm ((edgeA (P := P) (k := k)).val.transpose ⬝
    (beta (P := P) (k := k)).val.transpose)] at h'
  simp only [Matrix.mul_assoc] at h' ⊢
  exact h'

/-- The explicit parallel Reidemeister-II homotopy equivalence (F l.1272-1283). -/
def parallelEquiv : Cx.HEquiv (parallelCx (P := P) (k := k))
    (Cx.single (swapArcs (P := P) (k := k)) 0) := by
  let K := parallelCx (P := P) (k := k)
  have hd : ∀ p, K.deg p = Cx.RIIDiamond.degree p := by
    rintro ⟨(_ | _), (_ | _)⟩ <;> rfl
  let e := Cx.FourCubeSwap.extractIso K.X.X K.deg K.d K.d_deg K.d_comp_d hd
  have es : K ≅ Cx.FourCubeSwap.target K.d_deg K.d_comp_d hd := e
  let r := Cx.RIIDiamond.equiv edgePA edgePB edgePC edgePD
    (Cx.FourCubeSwap.square K.d_deg K.d_comp_d hd) betaActual gammaActual
    edgePA_betaActual gammaActual_edgePC gammaActual_betaActual middleActual
  exact ((Cx.HEquiv.ofIso es).trans r).trans
    (Cx.HEquiv.ofIso (Cx.singleIso (normV ≪≫ isoC.symm) 0))
end ExoticS4.Gl2.Tangle.FoamCat.RII
