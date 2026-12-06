/-
The commutator Hom complex of finite complexes (F l.1191-1195, 1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx
public import ExoticS4.Lib.Homological.DGCat.Basic

/-!
# Hom complexes of finite complexes

Matrices of every homological degree, with differential
`δ f = f ≫ d - d ≫ sgn f`. This first adapter retains the degree-zero quantum
arrows of the input linear category. The quantum shifts of FoamCat are objects;
a full quantum enrichment additionally requires assembling all target shifts.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory TensorProduct

universe u v

variable {k : Type} {A : Type u} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

namespace Cx

/-- The matrix module inherited entrywise from a linear category. -/
instance matrixModule (M N : Mat_ A) : Module k (M ⟶ N) :=
  inferInstanceAs (Module k (∀ i j, M.X i ⟶ N.X j))

/-- Matrices over a linear category form a linear category. -/
instance matrixLinear : Linear k (Mat_ A) where
  smul_comp M N K r f g := by
    ext i j
    change (∑ t, (r • f i t) ≫ g t j) = r • ∑ t, f i t ≫ g t j
    simp [Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i j
    change (∑ t, f i t ≫ (r • g t j)) = r • ∑ t, f i t ≫ g t j
    simp [Finset.smul_sum]

/-- The parity operator on matrices, using the difference of the degrees. -/
def matrixSign (K L : Cx A) : (K.X ⟶ L.X) →ₗ[k] (K.X ⟶ L.X) where
  toFun f i j := (Int.negOnePow (L.deg j - K.deg i) : ℤ) • f i j
  map_add' f g := by ext i j; exact smul_add _ _ _
  map_smul' r f := by ext i j; exact smul_comm _ _ _

/-- On a homogeneous matrix the parity is the usual cohomological sign. -/
theorem matrixSign_of_homog {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg n f) :
    matrixSign (k := k) K L f = (Int.negOnePow n : ℤ) • f := by
  ext i j
  change (Int.negOnePow (L.deg j - K.deg i) : ℤ) • f i j = (Int.negOnePow n : ℤ) • f i j
  by_cases hij : f i j = 0
  · simp [hij]
  · simp [show L.deg j - K.deg i = n by linarith [hf i j hij]]

/-- Parity respects composition of arbitrary, possibly inhomogeneous matrices. -/
theorem matrixSign_comp (K L N : Cx A) (f : K.X ⟶ L.X) (g : L.X ⟶ N.X) :
    matrixSign (k := k) K N (f ≫ g) = matrixSign (k := k) K L f ≫ matrixSign (k := k) L N g := by
  ext i j
  change (Int.negOnePow (N.deg j - K.deg i) : ℤ) • (∑ t, f i t ≫ g t j) =
    ∑ t, ((Int.negOnePow (L.deg t - K.deg i) : ℤ) • f i t) ≫
      ((Int.negOnePow (N.deg j - L.deg t) : ℤ) • g t j)
  simp only [Finset.smul_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
  simp only [← Units.val_mul, ← Int.negOnePow_add, sub_add_sub_cancel]

/-- Applying parity twice is the identity. -/
theorem matrixSign_sq (K L : Cx A) (f : K.X ⟶ L.X) :
    matrixSign (k := k) K L (matrixSign (k := k) K L f) = f := by
  ext i j
  exact GComplex.negOnePow_smul_smul _ _

/-- The differential of a complex has odd parity. -/
theorem matrixSign_d (K : Cx A) : matrixSign (k := k) K K K.d = -K.d := by
  simpa using matrixSign_of_homog (k := k) K.d_deg

/-- The commutator differential on all matrices, including inhomogeneous ones. -/
def homDifferential (K L : Cx A) : (K.X ⟶ L.X) →ₗ[k] (K.X ⟶ L.X) :=
  (Linear.comp K.X L.X L.X).flip L.d -
    (Linear.comp K.X K.X L.X K.d).comp (matrixSign K L)

/-- Formula for the commutator differential. -/
theorem homDifferential_apply (K L : Cx A) (f : K.X ⟶ L.X) :
    homDifferential (k := k) K L f = f ≫ L.d - K.d ≫ matrixSign (k := k) K L f := rfl

/-- The commutator differential squares to zero. -/
theorem homDifferential_sq (K L : Cx A) :
    homDifferential (k := k) K L ∘ₗ homDifferential (k := k) K L = 0 := by
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, homDifferential_apply, map_sub, matrixSign_comp, matrixSign_d]
  simp only [matrixSign_sq, Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
    L.d_comp_d, Limits.comp_zero, LinearMap.zero_apply]
  rw [← Category.assoc K.d K.d, K.d_comp_d, Limits.zero_comp]
  abel

/-- Matrices of a specified homological degree. -/
def homPart (K L : Cx A) (n : ℤ) : Submodule k (K.X ⟶ L.X) where
  carrier := {f | IsHomog K.deg L.deg n f}
  zero_mem' := IsHomog.zero
  add_mem' := IsHomog.add
  smul_mem' r f hf i j hij := hf i j fun h0 => hij (by
    change r • f i j = 0
    rw [h0, smul_zero])

/-- A matrix with one possibly nonzero entry. -/
def matrixUnit (K L : Cx A) (i : K.X.ι) (j : L.X.ι) (x : K.X.X i ⟶ L.X.X j) :
    K.X ⟶ L.X := by
  classical exact Pi.single i (Pi.single j x)

/-- Every matrix is the sum of its individual entries. -/
theorem sum_matrixUnit (K L : Cx A) (f : K.X ⟶ L.X) :
    (∑ i, ∑ j, matrixUnit K L i j (f i j)) = f := by
  classical
  ext i j
  change (∑ a, ∑ b, Pi.single a (Pi.single b (f a b)) : ∀ a b, K.X.X a ⟶ L.X.X b) i j = f i j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]
    simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha.symm]
  · simp

/-- A matrix unit has degree target minus source. -/
theorem matrixUnit_homPart (K L : Cx A) (i : K.X.ι) (j : L.X.ι)
    (x : K.X.X i ⟶ L.X.X j) : matrixUnit K L i j x ∈ homPart (k := k) K L (L.deg j - K.deg i) := by
  classical
  intro a b hab
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      omega
    · simp [matrixUnit, hb] at hab
  · simp [matrixUnit, ha] at hab

/-- Bidegrees for the enhancement of quantum-degree-zero arrows. -/
def homBideg (K L : Cx A) (h q : ℤ) : Submodule k (K.X ⟶ L.X) :=
  if q = 0 then homPart (k := k) K L h else ⊥

/-- An entry projection of a matrix. -/
def entryLinear (K L : Cx A) (i : K.X.ι) (j : L.X.ι) :
    (K.X ⟶ L.X) →ₗ[k] (K.X.X i ⟶ L.X.X j) where
  toFun f := f i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix bidegrees span the whole matrix module. -/
theorem iSup_homBideg (K L : Cx A) :
    (⨆ p : ℤ × ℤ, homBideg (k := k) K L p.1 p.2) = ⊤ := by
  apply top_unique
  intro f _
  rw [← sum_matrixUnit K L f]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem (L.deg j - K.deg i, 0)
      (by simpa [homBideg] using matrixUnit_homPart (k := k) K L i j (f i j))

/-- The matrix bidegrees form an internal direct sum. -/
theorem homBideg_isInternal (K L : Cx A) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => homBideg (k := k) K L p.1 p.2) := by
  apply GComplex.isInternal_of_proj
    (fun p : ℤ × ℤ => homBideg (k := k) K L p.1 p.2)
    (fun ij : K.X.ι × L.X.ι => K.X.X ij.1 ⟶ L.X.X ij.2)
    (fun ij => (L.deg ij.2 - K.deg ij.1, 0))
    (fun ij => entryLinear K L ij.1 ij.2) (iSup_homBideg K L)
  · intro p ij hne f hf
    change f ij.1 ij.2 = 0
    by_cases hq : p.2 = 0
    · rw [homBideg, ite_eq_left hq] at hf
      by_contra hentry
      exact hne (Prod.ext (by linarith [hf ij.1 ij.2 hentry]) hq.symm)
    · rw [homBideg, ite_eq_right hq] at hf
      have hf0 := (Submodule.mem_bot k).1 hf
      rw [hf0]
      rfl
  · intro f hf
    ext i j
    exact hf (i, j)

/-- The commutator raises the homological degree by one. -/
theorem homDifferential_mem {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : f ∈ homPart (k := k) K L n) :
    homDifferential (k := k) K L f ∈ homPart (k := k) K L (n + 1) := by
  have hs : matrixSign (k := k) K L f ∈ homPart (k := k) K L n := by
    rw [matrixSign_of_homog hf]
    exact zsmul_mem hf _
  exact (hf.comp L.d_deg).sub ((K.d_deg.comp hs).of_eq (add_comm 1 n))

/-- The actual Hom complex of all homological degrees of quantum-preserving matrices. -/
def homComplex₀ (K L : Cx A) : GComplex k where
  V := K.X ⟶ L.X
  deg := homBideg K L
  d := homDifferential K L
  sgn := matrixSign K L
  isInternal := homBideg_isInternal K L
  d_sq := homDifferential_sq K L
  d_deg h q f hf := by
    by_cases hq : q = 0
    · simp only [homBideg, ite_eq_left hq] at hf ⊢
      exact homDifferential_mem hf
    · simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hf ⊢
      rw [hf, map_zero]
  sgn_deg h q f hf := by
    by_cases hq : q = 0
    · simp only [homBideg, ite_eq_left hq] at hf
      exact matrixSign_of_homog hf
    · simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hf
      rw [hf, map_zero, smul_zero]

/-- Degree-zero cocycles are exactly the chain maps of `Cx`. -/
theorem homDifferential_zero_iff {K L : Cx A} (f : K.X ⟶ L.X)
    (hf : IsHomog K.deg L.deg 0 f) :
    homDifferential (k := k) K L f = 0 ↔ K.d ≫ f = f ≫ L.d := by
  rw [homDifferential_apply, matrixSign_of_homog hf]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero]
  exact eq_comm

/-- Chain maps sit as closed elements in bidegree `(0,0)`. -/
theorem Hom.closed {K L : Cx A} (φ : K ⟶ L) :
    (homComplex₀ (k := k) K L).d φ.f = 0 :=
  (homDifferential_zero_iff φ.f φ.deg).2 φ.comm

/-- Homotopies are precisely commutator primitives of the difference of chain maps. -/
theorem homotopic_iff_boundary {K L : Cx A} (φ ψ : K ⟶ L) :
    Homotopic φ ψ ↔ ∃ H ∈ homPart (k := k) K L (-1),
      homDifferential (k := k) K L H = φ.f - ψ.f := by
  constructor
  · rintro ⟨H⟩
    refine ⟨H.h, H.deg, ?_⟩
    rw [homDifferential_apply, matrixSign_of_homog H.deg]
    norm_num
    rw [H.eq]
    abel
  · rintro ⟨H, hdeg, hboundary⟩
    refine ⟨⟨H, hdeg, ?_⟩⟩
    rw [homDifferential_apply, matrixSign_of_homog hdeg] at hboundary
    norm_num at hboundary
    calc
      φ.f = (H ≫ L.d + K.d ≫ H) + ψ.f := ((eq_sub_iff_add_eq).1 hboundary).symm
      _ = _ := by abel

/-- The Leibniz rule in the composition convention `g ⊗ f ↦ f ≫ g`. -/
theorem homDifferential_comp (K L N : Cx A) (f : K.X ⟶ L.X) (g : L.X ⟶ N.X) :
    homDifferential (k := k) K N (f ≫ g) =
      f ≫ homDifferential (k := k) L N g +
        homDifferential (k := k) K L f ≫ matrixSign (k := k) L N g := by
  simp only [homDifferential_apply, matrixSign_comp, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.assoc]
  abel

/-- Composition as a chain map between the actual matrix Hom complexes. -/
def homComp₀ (K L N : Cx A) :
    GComplex.Hom ((homComplex₀ (k := k) L N).tensor (homComplex₀ (k := k) K L))
      (homComplex₀ (k := k) K N) where
  f := TensorProduct.lift (Linear.comp K.X L.X N.X).flip
  comm := by
    apply TensorProduct.ext'
    intro g f
    change TensorProduct.lift (Linear.comp K.X L.X N.X).flip
      ((homDifferential (k := k) L N g ⊗ₜ[k] f :
        (L.X ⟶ N.X) ⊗[k] (K.X ⟶ L.X)) +
        (matrixSign (k := k) L N g ⊗ₜ[k] homDifferential (k := k) K L f :
          (L.X ⟶ N.X) ⊗[k] (K.X ⟶ L.X))) =
      homDifferential (k := k) K N (f ≫ g)
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact (homDifferential_comp K L N f g).symm
  deg_le h q := GComplex.tensorDeg_le _ _ fun a b g f hg hf => by
    change g ∈ homBideg (k := k) L N a b at hg
    change f ∈ homBideg (k := k) K L (h - a) (q - b) at hf
    change f ≫ g ∈ homBideg (k := k) K N h q
    by_cases hb : b = 0
    · by_cases hqb : q - b = 0
      · have hq : q = 0 := by omega
        simp only [homBideg, ite_eq_left hb] at hg
        simp only [homBideg, ite_eq_left hqb] at hf
        rw [homBideg, ite_eq_left hq]
        exact (hf.comp hg).of_eq (sub_add_cancel h a)
      · simp only [homBideg, ite_eq_right hqb, Submodule.mem_bot] at hf
        rw [hf, Limits.zero_comp]
        exact zero_mem _
    · simp only [homBideg, ite_eq_right hb, Submodule.mem_bot] at hg
      rw [hg, Limits.comp_zero]
      exact zero_mem _

section Map

variable {B : Type v} [Category.{0} B] [Preadditive B] [Linear k B]
  (F : A ⥤ B) [F.Additive] [F.Linear k]

/-- The entrywise action of a linear functor on the matrix module. -/
def matrixMap (K L : Cx A) : (K.X ⟶ L.X) →ₗ[k]
    (((Cx.map F).obj K).X ⟶ ((Cx.map F).obj L).X) where
  toFun := F.mapMat_.map
  map_add' := mapMat_map_add F
  map_smul' r f := by
    ext i j
    exact F.map_smul r (f i j)

/-- Entrywise maps respect parity, including on inhomogeneous matrices. -/
theorem matrixMap_sign (K L : Cx A) (f : K.X ⟶ L.X) :
    matrixMap (k := k) F K L (matrixSign (k := k) K L f) =
      matrixSign (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L)
        (matrixMap (k := k) F K L f) := by
  ext i j
  exact F.map_zsmul

/-- Entrywise maps commute with the commutator differential. -/
theorem matrixMap_differential (K L : Cx A) (f : K.X ⟶ L.X) :
    matrixMap (k := k) F K L (homDifferential (k := k) K L f) =
      homDifferential (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L)
        (matrixMap (k := k) F K L f) := by
  rw [homDifferential_apply, map_sub, homDifferential_apply]
  rw [← matrixMap_sign F K L f]
  change F.mapMat_.map (f ≫ L.d) - F.mapMat_.map (K.d ≫ matrixSign (k := k) K L f) =
    F.mapMat_.map f ≫ F.mapMat_.map L.d -
      F.mapMat_.map K.d ≫ F.mapMat_.map (matrixSign (k := k) K L f)
  rw [Functor.map_comp, Functor.map_comp]

/-- The adapter is compatible with linear functors, in particular reduction modulo T. -/
def homComplexMap₀ (K L : Cx A) :
    GComplex.Hom (homComplex₀ (k := k) K L)
      (homComplex₀ (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L)) where
  f := matrixMap (k := k) F K L
  comm := LinearMap.ext (matrixMap_differential (k := k) F K L)
  deg_le h q f hf := by
    by_cases hq : q = 0
    · change f ∈ homBideg (k := k) K L h q at hf
      rw [homBideg, ite_eq_left hq] at hf
      change matrixMap (k := k) F K L f ∈ homBideg (k := k) _ _ h q
      rw [homBideg, ite_eq_left hq]
      exact isHomog_map F hf
    · change f ∈ homBideg (k := k) K L h q at hf
      simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hf
      rw [hf]
      exact zero_mem _

end Map

/-- A finite complex with its indices fixed to `Fin size`, giving a small object type
when the input category is small. -/
structure FinModel (A : Type u) [Category.{0} A] [Preadditive A] where
  /-- Number of summands. -/
  size : ℕ
  /-- Objects in the summands. -/
  obj : Fin size → A
  /-- Cohomological degree of each summand. -/
  degree : Fin size → ℤ
  /-- Differential matrix. -/
  differential : ∀ i j, obj i ⟶ obj j
  differential_deg : ∀ i j, differential i j ≠ 0 → degree j = degree i + 1
  differential_sq : ∀ i j, ∑ t, differential i t ≫ differential t j = 0

/-- A finite representative determines an actual `Cx`. -/
def FinModel.toCx (K : FinModel A) : Cx A where
  X := ⟨Fin K.size, K.obj⟩
  deg := K.degree
  d := K.differential
  d_deg := K.differential_deg
  d_comp_d := by
    ext i j
    exact K.differential_sq i j

/-- A representative indexed by `Fin n` for any of the existing finite complexes. -/
def finModel (K : Cx A) : FinModel A where
  size := Fintype.card K.X.ι
  obj i := K.X.X ((Fintype.equivFin K.X.ι).symm i)
  degree i := K.deg ((Fintype.equivFin K.X.ι).symm i)
  differential i j := K.d ((Fintype.equivFin K.X.ι).symm i) ((Fintype.equivFin K.X.ι).symm j)
  differential_deg i j := K.d_deg _ _
  differential_sq i j := by
    exact ((Fintype.equivFin K.X.ι).symm.sum_comp
      (fun t => K.d ((Fintype.equivFin K.X.ι).symm i) t ≫
        K.d t ((Fintype.equivFin K.X.ι).symm j))).trans
      (congrFun (congrFun K.d_comp_d ((Fintype.equivFin K.X.ι).symm i))
        ((Fintype.equivFin K.X.ι).symm j))

/-- The full dg category on a small family of finite complexes, with all homological
degrees of quantum-preserving arrows. The ambient linear category may be large. -/
def dgCatOn₀ {I : Type} (objects : I → Cx A) : DGCat k where
  Obj := I
  Hom K L := homComplex₀ (objects K) (objects L)
  comp K L N := homComp₀ (objects K) (objects L) (objects N)
  id K := 𝟙 (objects K).X
  id_deg K := IsHomog.id
  id_closed K := (homDifferential_zero_iff _ IsHomog.id).2 (by simp)
  id_comp K L f := Category.comp_id f
  comp_id K L f := Category.id_comp f
  assoc K L N M f g h := (Category.assoc f g h).symm

/-- A small dg category of finite complexes, using the quantum-preserving arrows.
All homological degrees are retained; quantum shifts are still objects. -/
def dgCat₀ {A : Type} [Category.{0} A] [Preadditive A] [Linear k A] : DGCat k :=
  dgCatOn₀ (fun K : FinModel A => K.toCx)

end Cx

end ExoticS4.Gl2.Tangle
