module

public import ExoticS4.Lib.Homological.DGCat.BankDifferential
public import ExoticS4.Lib.Gl2.Tangle.FoamConeTrace
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic
public import ExoticS4.Lib.Annular.PlanarStack

/-!
# A nonclosed boundary-face letter with two spectators

In the disk model of F 554–576 and 2587–2601 the inclusion of the shifted
source into its cone is a graded foam matrix. Its bar boundary retains the
off-diagonal block of the cone. Planar stacking tensors that block with parity on the left spectator
and the identity on the right, even when both spectators have differentials.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle DGCat TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R k A B E : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Gl2.Pigments R}

local notation "T" => pairing (A := A) (B := B) (D := E) (P := P) (k := k)

/-- The differential of a degree-zero matrix stacked with a stationary
spectator. Its own differential cancels in the commutator (F 203–217, 1283). -/
theorem stack_matrix_d {K L : Cx (FoamCat P k (A ⊕ B))} (S : Cx (FoamCat P k (B ⊕ E)))
    (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u) :
    Cx.homDifferential (k := k) ((T).tensor K S) ((T).tensor L S) ((T).matMap u (𝟙 S.X)) =
      (T).matMap (Cx.homDifferential (k := k) K L u) (𝟙 S.X) := by
  have spectator : IsHomog S.deg S.deg 0 (𝟙 S.X) := IsHomog.id
  have hdeg : IsHomog ((T).tensor K S).deg ((T).tensor L S).deg 0 ((T).matMap u (𝟙 S.X)) :=
    ((T).isHomog_matMap hu spectator).of_eq (add_zero 0)
  simp only [Cx.homDifferential_apply, Cx.matrixSign_of_homog (K := (T).tensor K S)
    (L := (T).tensor L S) hdeg, Cx.matrixSign_of_homog hu,
    Int.negOnePow_zero, Units.val_one, one_zsmul]
  change (T).matMap u (𝟙 S.X) ≫ ((T).matMap L.d (𝟙 S.X) + (T).matMap L.sgn S.d) -
    ((T).matMap K.d (𝟙 S.X) + (T).matMap K.sgn S.d) ≫ (T).matMap u (𝟙 S.X) = _
  simp only [Preadditive.comp_add, Preadditive.add_comp, ← Pairing.matMap_comp,
    Category.id_comp, Category.comp_id, Cx.sgn_comm hu, sub_eq_add_neg,
    Pairing.matMap_add_left, Pairing.matMap_neg_left]
  abel

/-- A spectator on the other side contributes its parity matrix when the
degree-one differential crosses it (F 203–217, 1283). -/
theorem matrix_stack_d (S : Cx (FoamCat P k (A ⊕ B))) {K L : Cx (FoamCat P k (B ⊕ E))}
    (u : K.X ⟶ L.X) (hu : IsHomog K.deg L.deg 0 u) :
    Cx.homDifferential (k := k) ((T).tensor S K) ((T).tensor S L) ((T).matMap (𝟙 S.X) u) =
      (T).matMap S.sgn (Cx.homDifferential (k := k) K L u) := by
  have spectator : IsHomog S.deg S.deg 0 (𝟙 S.X) := IsHomog.id
  have hdeg : IsHomog ((T).tensor S K).deg ((T).tensor S L).deg 0 ((T).matMap (𝟙 S.X) u) :=
    ((T).isHomog_matMap spectator hu).of_eq (add_zero 0)
  simp only [Cx.homDifferential_apply, Cx.matrixSign_of_homog (K := (T).tensor S K)
    (L := (T).tensor S L) hdeg, Cx.matrixSign_of_homog hu, Int.negOnePow_zero, Units.val_one,
    one_zsmul]
  change (T).matMap (𝟙 S.X) u ≫ ((T).matMap S.d (𝟙 L.X) + (T).matMap S.sgn L.d) -
    ((T).matMap S.d (𝟙 K.X) + (T).matMap S.sgn K.d) ≫ (T).matMap (𝟙 S.X) u = _
  have hn (v : K.X ⟶ L.X) : (T).matMap S.sgn (-v) = -(T).matMap S.sgn v :=
    funext fun _ => funext fun _ => (T).map_neg_right _ _
  simp only [Preadditive.comp_add, Preadditive.add_comp, ← Pairing.matMap_comp,
    Category.id_comp, Category.comp_id, sub_eq_add_neg, Pairing.matMap_add_right, hn]
  abel

variable {J U : Type} (F : J → Cx (FoamCat P k U))

open FoamCat

local notation "𝒟" => dgCatOn F

/-- Insert a pair of actual foam matrices with independent outer objects
in the two-sided bar of their common disk (F 561–575). -/
def matrixPair {a b c : J} (l : (F a).X ⟶ (F b).X) (r : (F b).X ⟶ (F c).X) :
    (barTensor ((𝒟).coyoneda c) ((𝒟).yoneda a)).V :=
  (barPair ((𝒟).coyoneda c) ((𝒟).yoneda a) b).f (matrixIncl _ _ r ⊗ₜ[k] matrixIncl _ _ l)

/-- The suspended matrix between closed boundary ends has both matrix
stacks as its faces and the actual matrix commutator as its remaining
letter (F 554–576, 2587–2601). -/
theorem matrix_crossing_d {a b c d : J} (l : (F a).X ⟶ (F b).X)
    (u : (F b).X ⟶ (F c).X) (r : (F c).X ⟶ (F d).X)
    (hl : Cx.homDifferential (k := k) _ _ l = 0)
    (hr : Cx.homDifferential (k := k) _ _ r = 0) :
    (barTensor ((𝒟).coyoneda d) ((𝒟).yoneda a)).d (crossingWord ((𝒟).coyoneda d) ((𝒟).yoneda a)
      (matrixIncl _ _ r) (matrixIncl _ _ u) (matrixIncl _ _ l)) =
      matrixPair F (l ≫ u) r - matrixPair F l (u ≫ r) -
      crossingWord ((𝒟).coyoneda d) ((𝒟).yoneda a) (((𝒟).Hom c d).sgn (matrixIncl _ _ r))
        (matrixIncl _ _ (Cx.homDifferential (k := k) _ _ u)) (matrixIncl _ _ l) := by
  have cl {i j : J} (v : (F i).X ⟶ (F j).X) (hv : Cx.homDifferential (k := k) _ _ v = 0) :
      ((𝒟).Hom i j).d (matrixIncl _ _ v) = 0 :=
    (matrixIncl_d _ _ _).trans ((congrArg (matrixIncl _ _) hv).trans (map_zero _))
  have stack {i j t : J} (v : (F i).X ⟶ (F j).X) (w : (F j).X ⟶ (F t).X) :
      (𝒟).compL i j t (matrixIncl _ _ w) (matrixIncl _ _ v) = matrixIncl _ _ (v ≫ w) :=
    (TensorProduct.lift.tmul _ _).trans (matrixIncl_comp _ _ _ v w)
  rw [crossingWord_d_closed_ends _ _ _ _ _ (cl r hr) (cl l hl)]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (congrArg (fun x => (barPair ((𝒟).coyoneda d) ((𝒟).yoneda a) c).f (matrixIncl _ _ r ⊗ₜ[k] x))
        (stack l u))
      (congrArg (fun x => (barPair ((𝒟).coyoneda d) ((𝒟).yoneda a) b).f (x ⊗ₜ[k] matrixIncl _ _ l))
        (stack u r)))
    (congrArg (fun y => crossingWord ((𝒟).coyoneda d) ((𝒟).yoneda a)
      (((𝒟).Hom c d).sgn (matrixIncl _ _ r)) y (matrixIncl _ _ l)) (matrixIncl_d _ _ u))

/-- The shifted-source inclusion is closed exactly when the underlying cone
arrow vanishes. Composing with the actual target projection detects the
off-diagonal matrix (F 2587–2601). -/
theorem cone_inclusion_closed_iff {K L : Cx (FoamCat P k U)} (f : K ⟶ L) :
    Cx.homDifferential (k := k) (K.hShift 1) (Cx.cone f) (Cx.coneInclSource f) = 0 ↔
      f.f = 0 := by
  rw [Cx.coneInclSource_d]
  exact ⟨fun h => by
    simpa only [Category.assoc, Cx.coneInclTarget_projTarget, Category.comp_id, Limits.zero_comp]
      using congrArg (· ≫ Cx.coneProjTarget f) h, fun h => h ▸ Limits.zero_comp⟩

private theorem matrixIncl_injective (K L : Cx (FoamCat P k U)) :
    Function.Injective (matrixIncl K L) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  intro a b h
  have hv := DirectSum.of_injective (β := fun q => (homComplexQ K L q).V) 0 h
  exact funext fun i => funext fun j =>
    Subtype.ext (congrArg (fun v : (homComplexQ K L 0).V => (v i j).val) hv)

/-- The identity cone of a single actual web gives a nonclosed letter in
the full quantum-graded foam Hom. The constant coloring detects its source
identity (F 1196–1201, 2587–2601). -/
theorem single_cone_letter_nonclosed [Nontrivial R] (Z : FoamCat P k U) (n : ℤ) :
    let K := Cx.single Z n
    let f := 𝟙 K
    (homComplex (K.hShift 1) (Cx.cone f)).d
      (matrixIncl _ _ (Cx.coneInclSource f)) ≠ 0 := by
  intro K f h
  have hc := (matrixIncl_injective (K.hShift 1) (Cx.cone f))
    (((matrixIncl_d _ _ (Cx.coneInclSource f)).symm.trans h).trans (map_zero _).symm)
  have zero := (cone_inclusion_closed_iff f).mp hc
  have entry : 𝟙 Z = 0 := (Mat_.id_apply_self K.X ()).symm.trans
    (congrArg (fun m : K.X ⟶ K.X => m () ()) zero)
  let σ : Z.E → Bool := fun _ => false
  have coeff := congrArg (fun m : Z ⟶ Z => m.val σ σ) entry
  have ha : Z.web.Adm σ := fun _ _ => rfl
  apply one_ne_zero (α := R)
  simpa only [FoamCat.id_val, Web.proj_apply_self, Web.chi_pos ha, FoamCat.zero_val,
    Matrix.zero_apply] using coeff

variable {B₀ B₁ : Type} (L : Cx (FoamCat P k (A ⊕ B₀))) (S : Cx (FoamCat P k (B₁ ⊕ E)))
  (K : J → Cx (FoamCat P k (B₀ ⊕ B₁))) {u v : J} (f : K u ⟶ K v)

local notation "P₁" => pairing (P := P) (k := k) (A := A) (B := B₀) (D := B₁)
local notation "P₂" => pairing (P := P) (k := k) (A := A) (B := B₁) (D := E)
local notation "src" => (Sum.inr ConeExtension.shiftedSource : J ⊕ ConeExtension)
local notation "cone" => (Sum.inr ConeExtension.cone : J ⊕ ConeExtension)

/-- The concrete disk complex after stacking the cone presentation with both
spectators, in the indicated order (F 554–576, 1283). -/
def spectatorFamily (i : J ⊕ ConeExtension) : Cx (FoamCat P k (A ⊕ E)) :=
  (P₂).tensor ((P₁).tensor L (coneFamily K f i)) S

local notation "G" => spectatorFamily L S K f

/-- The actual two-sidedly placed cone inclusion has the off-diagonal
differential with parity on the left spectator and identity on the right.
Neither spectator is required to have zero differential. -/
theorem spectator_inclusion_d :
    Cx.homDifferential (k := k) (G src) (G cone)
      ((P₂).matMap ((P₁).matMap (𝟙 L.X) (Cx.coneInclSource f)) (𝟙 S.X)) =
      (P₂).matMap ((P₁).matMap L.sgn (f.f ≫ Cx.coneInclTarget f)) (𝟙 S.X) := by
  have hd : IsHomog L.deg L.deg 0 (𝟙 L.X) := IsHomog.id
  exact (stack_matrix_d S _ (((P₁).isHomog_matMap hd (Cx.coneInclSource_deg f)).of_eq
    (add_zero 0))).trans (congrArg (fun y => (P₂).matMap y (𝟙 S.X))
      ((matrix_stack_d L _ (Cx.coneInclSource_deg f)).trans
        (congrArg ((P₁).matMap L.sgn) (Cx.coneInclSource_d (k := k) f))))

/-- With both spectators and arbitrary residual ends, the cone inclusion
has the two opposite stacking faces and the signed interior word. The
left spectator can contribute nontrivial parity and both spectators may
have differentials (F 554–576, 1283, 2587–2601). -/
theorem spectator_cone_faces {a d : J ⊕ ConeExtension}
    (l : (G a).X ⟶ (G src).X) (r : (G cone).X ⟶ (G d).X)
    (hl : Cx.homDifferential (k := k) (G a) (G src) l = 0)
    (hr : Cx.homDifferential (k := k) (G cone) (G d) r = 0) :
    let D := dgCatOn G
    let M := D.coyoneda d
    let N := D.yoneda a
    let incl : (G src).X ⟶ (G cone).X :=
      (P₂).matMap ((P₁).matMap (𝟙 L.X) (Cx.coneInclSource f)) (𝟙 S.X)
    let twist : (G src).X ⟶ (G cone).X :=
      (P₂).matMap ((P₁).matMap L.sgn (f.f ≫ Cx.coneInclTarget f)) (𝟙 S.X)
    (barTensor M N).d (crossingWord M N (matrixIncl (G cone) (G d) r)
      (matrixIncl (G src) (G cone) incl) (matrixIncl _ _ l)) =
      matrixPair G (a := a) (b := cone) (c := d) (l ≫ incl) r -
        matrixPair G (a := a) (b := src) (c := d) l (incl ≫ r) -
        crossingWord M N ((D.Hom cone d).sgn (matrixIncl _ _ r))
          (matrixIncl (G src) (G cone) twist) (matrixIncl _ _ l) := by
  dsimp only
  rw [matrix_crossing_d G _ _ _ hl hr, spectator_inclusion_d]

end ExoticS4.Annular.PlanarStack
