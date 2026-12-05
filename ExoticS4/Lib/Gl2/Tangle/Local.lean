/-
Local neck cutting, delooping and Gaussian elimination for the foam complexes of F, Section 2.2.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Relations
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Basic

/-!
# Local foam calculus

Neck cutting splits the identity on a web with a bare circle into the two complementary
dotted cup-cap composites (F lines 1211–1212, 1233–1247). All equalities hold over the
equivariant lattice, before specialization.

`Cx.twoTermRetraction` constructs the explicit projection, inclusion, and negative contracting
homotopy for a split two-term complex. This is the elementary cancellation needed for the
Reidemeister I normalization of F lines 1281–1282.

`FoamCat.delooping` realizes a bare circle as the direct sum of the shifts `1` and `-1`,
using the four explicit cup/cap maps. Its inverse equations use neck cutting and the
equivariant sphere relations.

`Cx.SplitPivot.homotopyEquiv` supplies general Gaussian elimination over any preadditive
category: given a raw graded splitting and an invertible differential block in adjacent
homological degrees, it constructs the reduced complex, corrected projection/inclusion, and
negative inverse-pivot contraction. `SplitPivot.complex_d` proves the Schur-complement formula.
No reduced differential or chain-map equations are assumed (F lines 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory

namespace Web

variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  (P : Pigments R) (W : Web C E)

/-- The undotted death-birth composite, evaluated on two colourings. -/
theorem deathMat_mul_birthMat_apply (σ τ : Option E → Bool) :
    (W.deathMat P ⬝ W.birthMat P) σ τ =
      chi (W.Adm (σ ∘ some) ∧ τ ∘ some = σ ∘ some) *
        (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · by_cases h : W.Adm (σ ∘ some) <;>
      simp [deathMat, birthMat, h, chi_pos, chi_neg, mul_comm, mul_left_comm]
  · intro b _ hb
    simp [deathMat, Ne.symm hb, chi_neg]
  · simp

/-- Neck cutting: the two complementary dotted cap-cup composites sum to the cylinder.
This is the bare-circle splitting used in F lines 1211–1212 and 1233–1247. -/
theorem neck_cutting [Invertible (2 : R)] :
    (W.deathMat P ⬝ W.birthMat P) ⬝ W.addCircle.dotMat P none +
      W.addCircle.dotMat P none ⬝ (W.deathMat P ⬝ W.birthMat P) = W.addCircle.proj := by
  ext σ τ
  simp only [Matrix.add_apply, dotMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
    deathMat_mul_birthMat_apply]
  by_cases hs : τ ∘ some = σ ∘ some
  · by_cases hA : W.Adm (σ ∘ some)
    · simp only [hs, hA, and_self, chi_pos, addCircle_adm, one_mul]
      by_cases hn : σ none = τ none
      · have heq : σ = τ := funext fun | none => hn | some p => congrFun hs.symm p
        subst τ
        rw [proj_apply_self, chi_pos (addCircle_adm.mpr hA)]
        calc
          _ = (2 * P.dot none σ) * ((((P.r (σ none))⁻¹ : Rˣ) : R) ^ 2) := by ring
          _ = 1 := by rw [P.two_mul_dot_apply, ← mul_pow, Units.mul_inv, one_pow]
      · have hz : P.dot none τ + P.dot none σ = 0 :=
          P.dot_add_dot_apply_of_ne (p := false) (q := true)
            (σ := fun b : Bool => bif b then σ none else τ none) (Ne.symm hn)
        rw [proj_apply_ne _ (fun h => hn (congrFun h none))]
        linear_combination (((P.r (σ none))⁻¹ : Rˣ) : R) * (((P.r (τ none))⁻¹ : Rˣ) : R) * hz
    · simp [hA, chi, proj, Matrix.diagonal_apply, addCircle_adm]
  · have hne : σ ≠ τ := fun h => hs (congrArg (· ∘ some) h.symm)
    simp [hs, chi, proj_apply_ne _ hne]

end Web

namespace Cx

section Cancellation

-- The finite-family indices of `twoTerm` and `single` must unfold during matrix matching.
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category A] [Preadditive A] {X Y Z : A}

/-- Projection from a two-term complex onto a summand of its last term. -/
def twoTermProjection {f : X ⟶ Y} (p : Y ⟶ Z) (hp : f ≫ p = 0) :
    twoTerm f (-1) ⟶ single Z 0 where
  f := fun b _ => match b with | false => 0 | true => p
  deg := by
    rintro (_ | _) _ h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (single Z 0).d = 0 from rfl, Limits.comp_zero]
    refine Mat_.hom_ext _ _ fun (b : Bool) (_ : Unit) => ?_
    change (∑ l : Bool, twoTermD f b l ≫ (match l with | false => 0 | true => p)) = 0
    rw [Fintype.sum_bool]
    cases b
    · change f ≫ p + (0 : X ⟶ X) ≫ (0 : X ⟶ Z) = 0
      simp only [hp, Limits.zero_comp, add_zero]
    · change (0 : Y ⟶ Y) ≫ p + (0 : Y ⟶ X) ≫ (0 : X ⟶ Z) = 0
      simp only [Limits.zero_comp, add_zero]

/-- Inclusion into the last term of a two-term complex. -/
def twoTermInclusion {f : X ⟶ Y} (i : Z ⟶ Y) : single Z 0 ⟶ twoTerm f (-1) where
  f := fun _ b => match b with | false => 0 | true => i
  deg := by
    rintro _ (_ | _) h
    · exact (h rfl).elim
    · rfl
  comm := by
    rw [show (single Z 0).d = 0 from rfl, Limits.zero_comp]
    refine Mat_.hom_ext _ _ fun (_ : Unit) (b : Bool) => ?_
    change (0 : Z ⟶ (twoTermX X Y).X b) =
      ∑ l : Bool, (show Z ⟶ (twoTermX X Y).X l from match l with
        | false => 0 | true => i) ≫ twoTermD f l b
    rw [Fintype.sum_bool]
    cases b
    · change (0 : Z ⟶ X) = i ≫ (0 : Y ⟶ X) + (0 : Z ⟶ X) ≫ (0 : X ⟶ X)
      simp only [Limits.comp_zero, add_zero]
    · change (0 : Z ⟶ Y) = i ≫ (0 : Y ⟶ Y) + (0 : Z ⟶ X) ≫ f
      simp only [Limits.comp_zero, Limits.zero_comp, add_zero]

/-- Cancel a split first term; the surviving summand is in degree zero. -/
def twoTermRetraction (f : X ⟶ Y) (g : Y ⟶ X) (p : Y ⟶ Z) (i : Z ⟶ Y)
    (hfp : f ≫ p = 0) (hfg : f ≫ g = 𝟙 X)
    (hpi : p ≫ i + g ≫ f = 𝟙 Y) (hip : i ≫ p = 𝟙 Z) :
    HEquiv (twoTerm f (-1)) (single Z 0) where
  hom := twoTermProjection p hfp
  inv := twoTermInclusion i
  hom_inv := by
    refine ⟨⟨fun a b => match a, b with | true, false => -g | _, _ => 0, ?_, ?_⟩⟩
    · rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl
    · refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
      simp only [comp_f, id_f, Mat_.comp_apply, Mat_.add_apply]
      cases a <;> cases b
      all_goals dsimp only [twoTermProjection, twoTermInclusion, twoTerm, twoTermX, single]
      all_goals rw [Fintype.sum_bool, Fintype.sum_bool]
      all_goals dsimp only [twoTermD]
      all_goals simp [Preadditive.comp_neg,
        Preadditive.neg_comp, hfg]
      · change (0 : X ⟶ X) = -𝟙 X + 𝟙 X
        simp
      · change p ≫ i = -(g ≫ f) + 𝟙 Y
        simpa only [sub_eq_add_neg, add_comm] using (eq_sub_iff_add_eq.mpr hpi)
  inv_hom := by
    refine Homotopic.of_eq (hom_ext ?_)
    refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
    cases a; cases b
    change (∑ j : Bool,
      (show Z ⟶ (twoTermX X Y).X j from match j with | false => 0 | true => i) ≫
      (show (twoTermX X Y).X j ⟶ Z from match j with | false => 0 | true => p)) = _
    rw [Fintype.sum_bool]
    dsimp only
    rw [id_f, Mat_.id_apply_self]
    change i ≫ p + (0 : Z ⟶ X) ≫ (0 : X ⟶ Z) = 𝟙 Z
    simp only [Limits.zero_comp, add_zero, hip]

end Cancellation

section GaussianElimination

variable {A : Type*} [Category A] [Preadditive A]
set_option backward.isDefEq.respectTransparency false
variable (K : Cx A) {M : Mat_ A} (i : M ⟶ K.X) (p : K.X ⟶ M) (h : K.X ⟶ K.X)
    (hip : i ≫ p = 𝟙 M) (he : p ≫ i + K.d ≫ h + h ≫ K.d = 𝟙 K.X)
include he in
/-- A homotopy projection commutes with the original differential. -/
theorem retract_comm : K.d ≫ (p ≫ i) = (p ≫ i) ≫ K.d := by
  have hl := congrArg (fun f => K.d ≫ f) he
  have hr := congrArg (fun f => f ≫ K.d) he
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Category.comp_id, Category.id_comp] at hl hr
  simp only [← Category.assoc K.d K.d, K.d_comp_d, Limits.zero_comp, Limits.comp_zero,
    add_zero] at hl hr
  simpa only [Category.assoc] using add_right_cancel (hl.trans hr.symm)
/-- Square-zero remains zero after postcomposition. -/
theorem d_comp_d_assoc {N : Mat_ A} (f : K.X ⟶ N) : K.d ≫ K.d ≫ f = 0 := by
  rw [← Category.assoc, K.d_comp_d, Limits.zero_comp]
include he in
/-- Compressing the differential along a deformation retract preserves square-zero. -/
theorem retract_square : (i ≫ K.d ≫ p) ≫ (i ≫ K.d ≫ p) = 0 := by
  calc
    _ = i ≫ (K.d ≫ (p ≫ i)) ≫ K.d ≫ p := by simp only [Category.assoc]
    _ = i ≫ ((p ≫ i) ≫ K.d) ≫ K.d ≫ p := by rw [retract_comm K i p h he]
    _ = 0 := by simp only [Category.assoc, d_comp_d_assoc, Limits.comp_zero]
include hip he in
/-- The projection into the compressed complex commutes with the differential. -/
theorem retract_projection_comm : K.d ≫ p = p ≫ (i ≫ K.d ≫ p) := by
  calc
    _ = (K.d ≫ (p ≫ i)) ≫ p := by simp only [Category.assoc, hip, Category.comp_id]
    _ = ((p ≫ i) ≫ K.d) ≫ p := by rw [retract_comm K i p h he]
    _ = _ := by simp only [Category.assoc]
include hip he in
/-- The inclusion from the compressed complex commutes with the differential. -/
theorem retract_inclusion_comm : (i ≫ K.d ≫ p) ≫ i = i ≫ K.d := by
  calc
    _ = i ≫ (K.d ≫ (p ≫ i)) := by simp only [Category.assoc]
    _ = i ≫ ((p ≫ i) ≫ K.d) := by rw [retract_comm K i p h he]
    _ = _ := by simp only [← Category.assoc, hip, Category.id_comp]
variable (n : M.ι → ℤ) (hi : IsHomog n K.deg 0 i) (hp : IsHomog K.deg n 0 p)
include he in
/-- The reduced complex determined by a graded deformation retract (F l.1272–1283). -/
def retractComplex : Cx A where
  X := M
  deg := n
  d := i ≫ K.d ≫ p
  d_deg := (hi.comp (K.d_deg.comp hp)).of_eq (by omega)
  d_comp_d := retract_square K i p h he
include hip he in
/-- The projection chain map of the graded deformation retract. -/
def retractProjection : K ⟶ retractComplex K i p h he n hi hp where
  f := p
  deg := hp
  comm := retract_projection_comm K i p h hip he
include hip he in
/-- The inclusion chain map of the graded deformation retract. -/
def retractInclusion : retractComplex K i p h he n hi hp ⟶ K where
  f := i
  deg := hi
  comm := retract_inclusion_comm K i p h hip he
include hip he in
/-- The negative contraction gives the homotopy on the original complex. -/
theorem retract_hom_inv (hh : IsHomog K.deg K.deg (-1) h) :
    Homotopic (retractProjection K i p h hip he n hi hp ≫
      retractInclusion K i p h hip he n hi hp) (𝟙 K) := by
  refine ⟨⟨-h, hh.neg, ?_⟩⟩
  change p ≫ i = K.d ≫ (-h) + (-h) ≫ K.d + 𝟙 K.X
  simp only [Preadditive.comp_neg, Preadditive.neg_comp]
  rw [← he]
  abel
include hip he in
/-- A graded deformation retract induces an explicit homotopy equivalence. -/
def retractHEquiv (hh : IsHomog K.deg K.deg (-1) h) :
    HEquiv K (retractComplex K i p h he n hi hp) where
  hom := retractProjection K i p h hip he n hi hp
  inv := retractInclusion K i p h hip he n hi hp
  hom_inv := retract_hom_inv K i p h hip he n hi hp hh
  inv_hom := Homotopic.of_eq (hom_ext hip)
/-- Algebraic Gaussian data: a raw complement, forward pivot `t` and inverse `h`.
`SplitPivot.toGaussianData` derives these equations from an invertible differential block;
no reduced differential or chain maps are supplied (F l.1272–1283). -/
structure GaussianData (K : Cx A) where
  /-- The surviving finite family. -/
  M : Mat_ A
  /-- The homological degree of each surviving term. -/
  deg : M.ι → ℤ
  /-- The raw inclusion of the surviving terms. -/
  j : M ⟶ K.X
  /-- The raw projection onto the surviving terms. -/
  q : K.X ⟶ M
  /-- The embedded forward pivot block, of degree one. -/
  t : K.X ⟶ K.X
  /-- The embedded inverse pivot block, of degree minus one. -/
  h : K.X ⟶ K.X
  j_deg : IsHomog deg K.deg 0 j
  q_deg : IsHomog K.deg deg 0 q
  t_deg : IsHomog K.deg K.deg 1 t
  h_deg : IsHomog K.deg K.deg (-1) h
  j_q : j ≫ q = 𝟙 M
  resolution : q ≫ j + t ≫ h + h ≫ t = 𝟙 K.X
  j_h : j ≫ h = 0
  h_q : h ≫ q = 0
  h_h : h ≫ h = 0
  h_d_h : h ≫ K.d ≫ h = h
  h_d_t : h ≫ K.d ≫ t = 0
  t_d_h : t ≫ K.d ≫ h = 0
namespace GaussianData
variable {K} (D : GaussianData K)
/-- The corrected inclusion `j - j d h`. -/
def inclusion : D.M ⟶ K.X := D.j - D.j ≫ K.d ≫ D.h
/-- The corrected projection `q - h d q`. -/
def projection : K.X ⟶ D.M := D.q - D.h ≫ K.d ≫ D.q
/-- The corrected Gaussian inclusion has degree zero. -/
theorem inclusion_deg : IsHomog D.deg K.deg 0 D.inclusion :=
  D.j_deg.sub ((D.j_deg.comp (K.d_deg.comp D.h_deg)).of_eq (by omega))
/-- The corrected Gaussian projection has degree zero. -/
theorem projection_deg : IsHomog K.deg D.deg 0 D.projection :=
  D.q_deg.sub ((D.h_deg.comp (K.d_deg.comp D.q_deg)).of_eq (by omega))
/-- The corrected maps cancel exactly on the surviving terms. -/
theorem inclusion_projection : D.inclusion ≫ D.projection = 𝟙 D.M := by
  simp only [inclusion, projection, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  simp only [← Category.assoc D.j D.h, ← Category.assoc D.h D.h, D.j_h, D.h_q,
    D.h_h, D.j_q, Limits.zero_comp, Limits.comp_zero, sub_zero]
private theorem h_d_h_assoc {N : Mat_ A} (f : K.X ⟶ N) :
    D.h ≫ K.d ≫ D.h ≫ f = D.h ≫ f := by
  simpa only [Category.assoc] using congrArg (fun x => x ≫ f) D.h_d_h
private theorem h_d_t_assoc {N : Mat_ A} (f : K.X ⟶ N) :
    D.h ≫ K.d ≫ D.t ≫ f = 0 := by
  simpa only [Category.assoc, Limits.zero_comp] using congrArg (fun x => x ≫ f) D.h_d_t
/-- The corrected maps and contraction resolve the original identity. -/
theorem projection_inclusion :
    D.projection ≫ D.inclusion + K.d ≫ D.h + D.h ≫ K.d = 𝟙 K.X := by
  have hraw : D.q ≫ D.j = 𝟙 K.X - D.t ≫ D.h - D.h ≫ D.t := by
    rw [← D.resolution]
    abel
  calc
    _ = ((D.q ≫ D.j) - (D.q ≫ D.j) ≫ K.d ≫ D.h - D.h ≫ K.d ≫ (D.q ≫ D.j) +
        D.h ≫ K.d ≫ (D.q ≫ D.j) ≫ K.d ≫ D.h) + K.d ≫ D.h + D.h ≫ K.d := by
      simp only [inclusion, projection, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.assoc]
      abel
    _ = 𝟙 K.X := by
      rw [hraw]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
        Category.id_comp, Category.comp_id]
      simp only [D.h_d_h, D.t_d_h, D.h_d_h_assoc, D.h_d_t_assoc, d_comp_d_assoc,
        Limits.comp_zero, sub_zero]
      abel
/-- The surviving complex with its computed differential. -/
def complex : Cx A :=
  retractComplex K D.inclusion D.projection D.h D.projection_inclusion D.deg
    D.inclusion_deg D.projection_deg
/-- Gaussian cancellation with explicit chain maps and contraction `-h`. -/
def homotopyEquiv : HEquiv K D.complex :=
  retractHEquiv K D.inclusion D.projection D.h D.inclusion_projection
    D.projection_inclusion D.deg D.inclusion_deg D.projection_deg D.h_deg
/-- The reduced differential is the Schur complement (F l.1272–1283). -/
theorem complex_d :
    D.complex.d = D.j ≫ K.d ≫ D.q - D.j ≫ K.d ≫ D.h ≫ K.d ≫ D.q := by
  change (D.j - D.j ≫ K.d ≫ D.h) ≫ K.d ≫ (D.q - D.h ≫ K.d ≫ D.q) = _
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, D.h_d_h_assoc]
  abel
end GaussianData
private theorem sameConstant_eq_zero {U V : Mat_ A} {f : U ⟶ V} {r d : ℤ}
    (hf : IsHomog (fun _ => r) (fun _ => r) d f) (hd : d ≠ 0) : f = 0 := by
  refine Mat_.hom_ext _ _ fun u v => ?_
  by_contra hn
  have hh := hf u v hn
  change r = r + d at hh
  omega
/-- A split invertible block of a finite graded complex, for general Gaussian elimination.
`S` lies in degree `n`, `T` in degree `n + 1`, and `M` records the surviving terms.
The fields describe only the raw graded splitting and the differential pivot; all corrected
chain maps, the Schur-complement differential and the homotopies are constructed below.
This is the cancellation used for the local tangle complexes of F l.1272–1283. -/
structure SplitPivot (K : Cx A) where
  /-- The source block of the pivot. -/
  S : Mat_ A
  /-- The target block of the pivot. -/
  T : Mat_ A
  /-- The surviving finite family. -/
  M : Mat_ A
  /-- The homological degree of the source pivot block. -/
  n : ℤ
  /-- The homological degree of each surviving term. -/
  deg : M.ι → ℤ
  /-- The raw inclusion of the source pivot block. -/
  ιS : S ⟶ K.X
  /-- The raw projection onto the source pivot block. -/
  πS : K.X ⟶ S
  /-- The raw inclusion of the target pivot block. -/
  ιT : T ⟶ K.X
  /-- The raw projection onto the target pivot block. -/
  πT : K.X ⟶ T
  /-- The raw inclusion of the surviving terms. -/
  j : M ⟶ K.X
  /-- The raw projection onto the surviving terms. -/
  q : K.X ⟶ M
  /-- The isomorphism equal to the source-to-target differential block. -/
  pivot : S ≅ T
  ιS_deg : IsHomog (fun _ => n) K.deg 0 ιS
  πS_deg : IsHomog K.deg (fun _ => n) 0 πS
  ιT_deg : IsHomog (fun _ => n + 1) K.deg 0 ιT
  πT_deg : IsHomog K.deg (fun _ => n + 1) 0 πT
  j_deg : IsHomog deg K.deg 0 j
  q_deg : IsHomog K.deg deg 0 q
  source_inverse : ιS ≫ πS = 𝟙 S
  target_inverse : ιT ≫ πT = 𝟙 T
  survivor_inverse : j ≫ q = 𝟙 M
  resolution : q ≫ j + πS ≫ ιS + πT ≫ ιT = 𝟙 K.X
  survivor_target : j ≫ πT = 0
  source_survivor : ιS ≫ q = 0
  source_target : ιS ≫ πT = 0
  pivot_eq : ιS ≫ K.d ≫ πT = pivot.hom
namespace SplitPivot
variable {K} (D : SplitPivot K)
/-- Embed the forward pivot into the original endomorphism matrix. -/
def pivotEnd : K.X ⟶ K.X := D.πS ≫ D.pivot.hom ≫ D.ιT
/-- Embed the inverse pivot into the original endomorphism matrix. -/
def inverseEnd : K.X ⟶ K.X := D.πT ≫ D.pivot.inv ≫ D.ιS
/-- The source self-block vanishes by homological grading. -/
theorem source_self_zero : D.ιS ≫ K.d ≫ D.πS = 0 :=
  sameConstant_eq_zero ((D.ιS_deg.comp (K.d_deg.comp D.πS_deg)).of_eq
    (show (0 + (1 + 0) : ℤ) = 1 from by omega)) (by decide)
/-- The target self-block vanishes by homological grading. -/
theorem target_self_zero : D.ιT ≫ K.d ≫ D.πT = 0 :=
  sameConstant_eq_zero ((D.ιT_deg.comp (K.d_deg.comp D.πT_deg)).of_eq
    (show (0 + (1 + 0) : ℤ) = 1 from by omega)) (by decide)
private theorem pivot_deg : IsHomog (fun _ => D.n) (fun _ => D.n + 1) 1 D.pivot.hom :=
  fun _ _ _ => rfl
private theorem pivot_inv_deg :
    IsHomog (fun _ => D.n + 1) (fun _ => D.n) (-1) D.pivot.inv :=
  fun _ _ _ => show D.n = (D.n + 1) + (-1) from by omega
/-- The embedded forward pivot block has degree one. -/
theorem pivotEnd_deg : IsHomog K.deg K.deg 1 D.pivotEnd :=
  (D.πS_deg.comp (D.pivot_deg.comp D.ιT_deg)).of_eq (by omega)
/-- The embedded inverse pivot block has degree minus one. -/
theorem inverseEnd_deg : IsHomog K.deg K.deg (-1) D.inverseEnd :=
  (D.πT_deg.comp (D.pivot_inv_deg.comp D.ιS_deg)).of_eq (by omega)
/-- The pivot followed by its inverse projects onto the source block. -/
theorem pivotEnd_inverseEnd : D.pivotEnd ≫ D.inverseEnd = D.πS ≫ D.ιS := by
  calc
    _ = D.πS ≫ D.pivot.hom ≫ (D.ιT ≫ D.πT) ≫ D.pivot.inv ≫ D.ιS := by
      simp only [pivotEnd, inverseEnd, Category.assoc]
    _ = _ := by simp [D.target_inverse]
/-- The inverse followed by the pivot projects onto the target block. -/
theorem inverseEnd_pivotEnd : D.inverseEnd ≫ D.pivotEnd = D.πT ≫ D.ιT := by
  calc
    _ = D.πT ≫ D.pivot.inv ≫ (D.ιS ≫ D.πS) ≫ D.pivot.hom ≫ D.ιT := by
      simp only [pivotEnd, inverseEnd, Category.assoc]
    _ = _ := by simp [D.source_inverse]
/-- The raw surviving inclusion misses the inverse pivot block. -/
theorem j_inverseEnd : D.j ≫ D.inverseEnd = 0 := by
  simp only [inverseEnd, ← Category.assoc D.j D.πT, D.survivor_target, Limits.zero_comp]
/-- The raw surviving projection kills the inverse pivot block. -/
theorem inverseEnd_q : D.inverseEnd ≫ D.q = 0 := by
  simp only [inverseEnd, Category.assoc, D.source_survivor, Limits.comp_zero]
/-- The inverse pivot block squares to zero. -/
theorem inverseEnd_square : D.inverseEnd ≫ D.inverseEnd = 0 := by
  calc
    _ = D.πT ≫ D.pivot.inv ≫ (D.ιS ≫ D.πT) ≫ D.pivot.inv ≫ D.ιS := by
      simp only [inverseEnd, Category.assoc]
    _ = 0 := by simp [D.source_target]
/-- The original differential agrees with the pivot between the selected blocks. -/
theorem inverseEnd_d_inverseEnd : D.inverseEnd ≫ K.d ≫ D.inverseEnd = D.inverseEnd := by
  calc
    _ = D.πT ≫ D.pivot.inv ≫ (D.ιS ≫ K.d ≫ D.πT) ≫ D.pivot.inv ≫ D.ιS := by
      simp only [inverseEnd, Category.assoc]
    _ = _ := by simp [D.pivot_eq, inverseEnd]
/-- The first mixed composite vanishes by the source self-block calculation. -/
theorem inverseEnd_d_pivotEnd : D.inverseEnd ≫ K.d ≫ D.pivotEnd = 0 := by
  calc
    _ = D.πT ≫ D.pivot.inv ≫ (D.ιS ≫ K.d ≫ D.πS) ≫ D.pivot.hom ≫ D.ιT := by
      simp only [inverseEnd, pivotEnd, Category.assoc]
    _ = 0 := by simp [D.source_self_zero]
/-- The second mixed composite vanishes by the target self-block calculation. -/
theorem pivotEnd_d_inverseEnd : D.pivotEnd ≫ K.d ≫ D.inverseEnd = 0 := by
  calc
    _ = D.πS ≫ D.pivot.hom ≫ (D.ιT ≫ K.d ≫ D.πT) ≫ D.pivot.inv ≫ D.ιS := by
      simp only [inverseEnd, pivotEnd, Category.assoc]
    _ = 0 := by simp [D.target_self_zero]
/-- Derive all elementary contraction equations from the raw splitting and pivot. -/
def toGaussianData : GaussianData K where
  M := D.M
  deg := D.deg
  j := D.j
  q := D.q
  t := D.pivotEnd
  h := D.inverseEnd
  j_deg := D.j_deg
  q_deg := D.q_deg
  t_deg := D.pivotEnd_deg
  h_deg := D.inverseEnd_deg
  j_q := D.survivor_inverse
  resolution := by simpa only [D.pivotEnd_inverseEnd, D.inverseEnd_pivotEnd] using D.resolution
  j_h := D.j_inverseEnd
  h_q := D.inverseEnd_q
  h_h := D.inverseEnd_square
  h_d_h := D.inverseEnd_d_inverseEnd
  h_d_t := D.inverseEnd_d_pivotEnd
  t_d_h := D.pivotEnd_d_inverseEnd
/-- The surviving complex with its computed differential. -/
def complex : Cx A := D.toGaussianData.complex
/-- Gaussian cancellation with explicit chain maps and contraction `-h`. -/
def homotopyEquiv : HEquiv K D.complex := D.toGaussianData.homotopyEquiv
/-- The reduced differential is the Schur complement (F l.1272–1283). -/
theorem complex_d :
    D.complex.d = D.j ≫ K.d ≫ D.q -
      D.j ≫ K.d ≫ D.πT ≫ D.pivot.inv ≫ D.ιS ≫ K.d ≫ D.q := by
  calc
    _ = D.j ≫ K.d ≫ D.q - D.j ≫ K.d ≫ D.inverseEnd ≫ K.d ≫ D.q :=
      D.toGaussianData.complex_d
    _ = _ := by simp only [inverseEnd, Category.assoc]
/-- The forward chain map is the raw projection minus the inverse-pivot correction. -/
theorem hom_f : D.homotopyEquiv.hom.f =
    D.q - D.πT ≫ D.pivot.inv ≫ D.ιS ≫ K.d ≫ D.q := by
  change D.q - D.inverseEnd ≫ K.d ≫ D.q = _
  simp only [inverseEnd, Category.assoc]
/-- The backward chain map is the raw inclusion minus the inverse-pivot correction. -/
theorem inv_f : D.homotopyEquiv.inv.f =
    D.j - D.j ≫ K.d ≫ D.πT ≫ D.pivot.inv ≫ D.ιS := by
  change D.j - D.j ≫ K.d ≫ D.inverseEnd = _
  simp only [inverseEnd]
end SplitPivot

end GaussianElimination

end Cx

section Delooping

set_option backward.isDefEq.respectTransparency false

namespace Web
variable {C E : Type} {R : Type*} [CommRing R] [Fintype E] [DecidableEq E]
  (P : Pigments R) (W : Web C E) [Invertible (2 : R)]
/-- Two dots on an arc act by the equivariant parameter. -/
private theorem dotMat_mul_dotMat (p : E) :
    W.dotMat P p ⬝ W.dotMat P p = P.tee (fun _ : E => false) • W.proj := by
  ext σ τ
  by_cases h : σ = τ <;> simp [dotMat, proj, h]
  by_cases hA : W.Adm τ <;> simp [chi, hA]
  exact congrFun (P.dot_mul_dot p) τ
/-- A sphere with two dots vanishes also over the equivariant lattice. -/
theorem birthMat_mul_dotMat_mul_dotMat_mul_deathMat :
    ((W.birthMat P ⬝ W.addCircle.dotMat P none) ⬝ W.addCircle.dotMat P none) ⬝
      W.deathMat P = 0 := by
  rw [Matrix.mul_assoc (W.birthMat P), dotMat_mul_dotMat]
  rw [Matrix.mul_smul, Matrix.smul_mul, (supported_birthMat P W).mul_proj,
    birthMat_mul_deathMat, smul_zero]
end Web
open Web
namespace FoamCat
variable {C : Type} {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]
/-- Adjoin a bare circle, without changing the quantum shift. -/
def circleObject (X : FoamCat P k C) : FoamCat P k C :=
  ⟨Option X.E, X.web.addCircle, X.shift⟩
/-- Undotted cup, landing in the bare-circle object. -/
def circleCup (X : FoamCat P k C) : X.shiftBy 1 ⟶ X.circleObject :=
  homMk (X.web.birthMat P) ((IsFoam.birth X.web).of_eq (by
    change (-1 : ℤ) = X.shift - (X.shift + 1)
    omega))
/-- Dotted cup, landing in the bare-circle object. -/
def circleDotCup (X : FoamCat P k C) : X.shiftBy (-1) ⟶ X.circleObject :=
  homMk (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none)
    (((IsFoam.birth X.web).comp (IsFoam.dot X.web.addCircle none)).of_eq (by
      change (-1 + 2 : ℤ) = X.shift - (X.shift + (-1))
      omega))
/-- Undotted cap from the bare-circle object. -/
def circleCap (X : FoamCat P k C) : X.circleObject ⟶ X.shiftBy (-1) :=
  homMk (X.web.deathMat P) ((IsFoam.death X.web).of_eq (by
    change (-1 : ℤ) = X.shift + (-1) - X.shift
    omega))
/-- Dotted cap from the bare-circle object. -/
def circleDotCap (X : FoamCat P k C) : X.circleObject ⟶ X.shiftBy 1 :=
  homMk (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P)
    (((IsFoam.dot X.web.addCircle none).comp (IsFoam.death X.web)).of_eq (by
      change (2 + (-1) : ℤ) = X.shift + 1 - X.shift
      omega))
/-- Complementary undotted cup and dotted cap compose to the identity. -/
theorem circleCup_dotCap (X : FoamCat P k C) :
    X.circleCup ≫ X.circleDotCap = 𝟙 (X.shiftBy 1) :=
  hom_ext ((Matrix.mul_assoc _ _ _).symm.trans
    (Web.birthMat_mul_dotMat_mul_deathMat P X.web))
/-- Complementary dotted cup and undotted cap compose to the identity. -/
theorem circleDotCup_cap (X : FoamCat P k C) :
    X.circleDotCup ≫ X.circleCap = 𝟙 (X.shiftBy (-1)) :=
  hom_ext (Web.birthMat_mul_dotMat_mul_deathMat P X.web)
/-- The undotted off-diagonal component vanishes. -/
theorem circleCup_cap (X : FoamCat P k C) : X.circleCup ≫ X.circleCap = 0 :=
  hom_ext (Web.birthMat_mul_deathMat P X.web)
/-- The twice-dotted off-diagonal component vanishes equivariantly. -/
theorem circleDotCup_dotCap (X : FoamCat P k C) : X.circleDotCup ≫ X.circleDotCap = 0 :=
  hom_ext ((Matrix.mul_assoc _ _ _).symm.trans
    (Web.birthMat_mul_dotMat_mul_dotMat_mul_deathMat P X.web))
/-- The two circle summands account for the whole identity (F lines 1233–1247). -/
theorem circle_resolution (X : FoamCat P k C) :
    X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup = 𝟙 X.circleObject := by
  apply hom_ext
  change (X.web.addCircle.dotMat P none ⬝ X.web.deathMat P) ⬝ X.web.birthMat P +
    X.web.deathMat P ⬝ (X.web.birthMat P ⬝ X.web.addCircle.dotMat P none) = X.web.addCircle.proj
  rw [Matrix.mul_assoc (X.web.addCircle.dotMat P none),
    ← Matrix.mul_assoc (X.web.deathMat P), add_comm, Web.neck_cutting]
/-- The two shifted summands in the bare-circle decomposition. -/
def circlePair (X : FoamCat P k C) : Mat_ (FoamCat P k C) :=
  ⟨Bool, fun b => bif b then X.shiftBy (-1) else X.shiftBy 1⟩
/-- Delooping in the equivariant foam category (F lines 1211–1212, 1233–1247). -/
def delooping (X : FoamCat P k C) :
    (Mat_.embedding (FoamCat P k C)).obj X.circleObject ≅ X.circlePair where
  hom := fun _ b => match b with | false => X.circleDotCap | true => X.circleCap
  inv := fun b _ => match b with | false => X.circleCup | true => X.circleDotCup
  hom_inv_id := by
    refine Mat_.hom_ext _ _ fun (a b : PUnit) => ?_
    cases a; cases b
    simp [Mat_.comp_apply, circlePair, add_comm]
    change X.circleDotCap ≫ X.circleCup + X.circleCap ≫ X.circleDotCup = 𝟙 X.circleObject
    exact circle_resolution X
  inv_hom_id := by
    refine Mat_.hom_ext _ _ fun (a b : Bool) => ?_
    cases a <;> cases b
    all_goals simp [Mat_.comp_apply, circlePair, circleCup_dotCap,
      circleDotCup_cap, circleCup_cap, circleDotCup_dotCap]
    all_goals rfl
end FoamCat

end Delooping

end ExoticS4.Gl2.Tangle
