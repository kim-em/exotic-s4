/-
Unified foam complex category assembly bridging all 11 pure `Cx*` leaves:
dg-Hom enrichment, contravariant duality, shifts and mapping cones, entrywise normalized
adjunctions, Gaussian pivot cancellation, coordinate reindexing, vertex expansion,
natural transformations, and bifunctorial tensor products
(Paper F l.1191–1195, 1272–1283, 2596–2601).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Cx
public import ExoticS4.Lib.Gl2.Tangle.CxDG
public import ExoticS4.Lib.Gl2.Tangle.CxDual
public import ExoticS4.Lib.Gl2.Tangle.CxAdjunction
public import ExoticS4.Lib.Gl2.Tangle.CxCone
public import ExoticS4.Lib.Gl2.Tangle.CxCancel
public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.CxCoordinateIso
public import ExoticS4.Lib.Gl2.Tangle.CxExpand
public import ExoticS4.Lib.Gl2.Tangle.CxNatural
public import ExoticS4.Lib.Gl2.Tangle.CxTensor

/-!
# Unified Foam Complex Category Assembly

This module bridges all eleven pure `ExoticS4.Lib.Gl2.Tangle.Cx*` leaves into four
interlocking categorical packages and a top-level unifying master assembly:

1. `FoamComplexDGAndDualityPackage` (`Cx`, `CxDG`, `CxDual`):
   Assembles finite matrix complexes, commutator dg-Hom complexes (`homComplex₀`,
   `homComp₀`, `dgCatOn₀`), boundary characterizations of chain homotopy, `FinModel`
   reindexing isomorphisms, and contravariant dg-duality (`dualFunctor`,
   `dualHomComplex₀`) with exact triangular Koszul signs that specialize to scalar-free
   duality on chain maps (degree `0`) and chain homotopies (degree `-1`).
2. `ShiftConeAndAdjunctionPackage` (`CxCone`, `CxAdjunction`, `CxNatural`):
   Assembles homological shift functoriality, mapping cone exact-triangle block laws,
   cone functoriality (for commutative and homotopy-commutative squares), contractibility
   of isomorphism cones, diagonal natural transformation laws, and entrywise normalized
   disk adjunctions (`normalizedAdjunction₀`) with both mate and unmate entry formulas
   and homotopy preservation.
3. `GaussianCancellationPivotPackage` (`CxCancel`, `CxCancelEntries`, `CxCoordinateIso`,
   `CxExpand`):
   Assembles invertible-entry Gaussian elimination (`entryPivot`), Schur-complement
   differentials, explicit survivor, diagonal, and cancelled-row/column entries,
   dg-boundary contraction, cardinality drop by `2`, coordinate reindexing isomorphisms,
   and the whole-complex expand-then-cancel pipeline.
4. `BifunctorialTensorHomotopyPackage` (`CxTensor`, `CxDG`, `CxCone`, `CxNatural`,
   `CxCancel`):
   Assembles bifunctorial tensor products of foam complexes, simultaneous two-variable
   homotopy preservation, exact Koszul dg-commutator compatibility in both variables,
   shift and mapping-cone tensor isomorphisms, natural transformation compatibility, and
   local Gaussian cancellation inside either tensor factor.
5. Cross-package coherence theorems (`dual_hShift_iso`, `dual_cone_iso`,
   `dual_expand_iso`, `dual_entryPivot_hequiv`, `map_entryPivot_hequiv`) and the
   top-level `FoamComplexCategoryAssemblyPackage`.

References: Paper F, Section 2.2 (l.1191–1195, 1272–1283, 2596–2601).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Cx.FoamComplexCategoryAssembly

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Cx
open ExoticS4.Strict

/-! ## Section 1: Chain-map Algebra, Homotopy Congruence, and Commutator DG-Hom Calculus -/

section HomotopyAndDG

variable {A : Type*} [Category A] [Preadditive A]

/-- The zero chain map between two finite complexes. -/
def zeroHom (K L : Cx A) : K ⟶ L where
  f := 0
  deg := IsHomog.zero
  comm := by simp only [Limits.comp_zero, Limits.zero_comp]

/-- The sum of two chain maps. -/
def addHom {K L : Cx A} (φ ψ : K ⟶ L) : K ⟶ L where
  f := φ.f + ψ.f
  deg := φ.deg.add ψ.deg
  comm := by rw [Preadditive.comp_add, Preadditive.add_comp, φ.comm, ψ.comm]

/-- The negation of a chain map. -/
def negHom {K L : Cx A} (φ : K ⟶ L) : K ⟶ L where
  f := -φ.f
  deg := φ.deg.neg
  comm := by rw [Preadditive.comp_neg, Preadditive.neg_comp, φ.comm]

/-- The difference of two chain maps. -/
def subHom {K L : Cx A} (φ ψ : K ⟶ L) : K ⟶ L where
  f := φ.f - ψ.f
  deg := φ.deg.sub ψ.deg
  comm := by rw [Preadditive.comp_sub, Preadditive.sub_comp, φ.comm, ψ.comm]

theorem zeroHom_f (K L : Cx A) : (zeroHom K L).f = 0 := rfl

theorem addHom_f {K L : Cx A} (φ ψ : K ⟶ L) : (addHom φ ψ).f = φ.f + ψ.f := rfl

theorem negHom_f {K L : Cx A} (φ : K ⟶ L) : (negHom φ).f = -φ.f := rfl

theorem subHom_f {K L : Cx A} (φ ψ : K ⟶ L) : (subHom φ ψ).f = φ.f - ψ.f := rfl

/-- Left composition with the zero chain map vanishes. -/
theorem zeroHom_comp {K L N : Cx A} (ψ : L ⟶ N) : zeroHom K L ≫ ψ = zeroHom K N :=
  Cx.hom_ext (Limits.zero_comp)

/-- Right composition with the zero chain map vanishes. -/
theorem comp_zeroHom {K L N : Cx A} (φ : K ⟶ L) : φ ≫ zeroHom L N = zeroHom K N :=
  Cx.hom_ext (Limits.comp_zero)

/-- Chain homotopy is an equivalence relation on `K ⟶ L`. -/
theorem homotopic_equivalence (K L : Cx A) : Equivalence (Homotopic (K := K) (L := L)) where
  refl := Homotopic.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Chain homotopy is a congruence for composition in both arguments simultaneously. -/
theorem homotopic_comp {K L N : Cx A} {φ φ' : K ⟶ L} {ψ ψ' : L ⟶ N}
    (hφ : Homotopic φ φ') (hψ : Homotopic ψ ψ') :
    Homotopic (φ ≫ ψ) (φ' ≫ ψ') :=
  (hφ.comp_left ψ).trans (hψ.comp_right φ')

/-- Adding homotopic pairs of chain maps yields homotopic sums. -/
theorem homotopic_add {K L : Cx A} {φ φ' ψ ψ' : K ⟶ L}
    (hφ : Homotopic φ φ') (hψ : Homotopic ψ ψ') :
    Homotopic (addHom φ ψ) (addHom φ' ψ') := by
  obtain ⟨H₁⟩ := hφ
  obtain ⟨H₂⟩ := hψ
  refine ⟨⟨H₁.h + H₂.h, H₁.deg.add H₂.deg, ?_⟩⟩
  rw [addHom_f, addHom_f, H₁.eq, H₂.eq, Preadditive.comp_add, Preadditive.add_comp]
  abel

/-- Negating homotopic chain maps yields homotopic negations. -/
theorem homotopic_neg {K L : Cx A} {φ φ' : K ⟶ L} (h : Homotopic φ φ') :
    Homotopic (negHom φ) (negHom φ') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨-H.h, H.deg.neg, ?_⟩⟩
  rw [negHom_f, negHom_f, H.eq, Preadditive.comp_neg, Preadditive.neg_comp]
  abel

/-- Subtracting homotopic pairs of chain maps yields homotopic differences. -/
theorem homotopic_sub {K L : Cx A} {φ φ' ψ ψ' : K ⟶ L}
    (hφ : Homotopic φ φ') (hψ : Homotopic ψ ψ') :
    Homotopic (subHom φ ψ) (subHom φ' ψ') := by
  have h := homotopic_add hφ (homotopic_neg hψ)
  have h1 : addHom φ (negHom ψ) = subHom φ ψ := Cx.hom_ext (sub_eq_add_neg _ _).symm
  have h2 : addHom φ' (negHom ψ') = subHom φ' ψ' := Cx.hom_ext (sub_eq_add_neg _ _).symm
  rwa [h1, h2] at h

/-- Homotopic homotopy equivalences have homotopic inverses. -/
theorem hequiv_inv_homotopic {K L : Cx A} (e₁ e₂ : HEquiv K L)
    (h : Homotopic e₁.hom e₂.hom) : Homotopic e₁.inv e₂.inv := by
  have h1 : Homotopic ((e₁.inv ≫ e₁.hom) ≫ e₂.inv) (𝟙 L ≫ e₂.inv) :=
    e₁.inv_hom.comp_left e₂.inv
  have h2 : Homotopic (e₁.inv ≫ e₁.hom ≫ e₂.inv) (e₁.inv ≫ e₂.hom ≫ e₂.inv) :=
    (h.comp_left e₂.inv).comp_right e₁.inv
  have h3 : Homotopic (e₁.inv ≫ e₂.hom ≫ e₂.inv) (e₁.inv ≫ 𝟙 K) :=
    e₂.hom_inv.comp_right e₁.inv
  rw [Category.assoc, Category.id_comp] at h1
  rw [Category.comp_id] at h3
  exact h3.symm.trans (h2.symm.trans h1)

/-- Composing a homotopy equivalence with its inverse is homotopic to the identity. -/
theorem hequiv_trans_symm_homotopic {K L : Cx A} (e : HEquiv K L) :
    Homotopic (e.trans e.symm).hom (𝟙 K) ∧ Homotopic (e.trans e.symm).inv (𝟙 K) :=
  ⟨e.hom_inv, e.hom_inv⟩

/-- Associativity of `HEquiv.trans` on both forward and backward chain maps. -/
theorem hequiv_trans_assoc {K L N M : Cx A}
    (e₁ : HEquiv K L) (e₂ : HEquiv L N) (e₃ : HEquiv N M) :
    ((e₁.trans e₂).trans e₃).hom = (e₁.trans (e₂.trans e₃)).hom ∧
      ((e₁.trans e₂).trans e₃).inv = (e₁.trans (e₂.trans e₃)).inv :=
  ⟨Category.assoc _ _ _, (Category.assoc _ _ _).symm⟩

/-- `HEquiv.symm` is strictly involutive. -/
theorem hequiv_symm_symm {K L : Cx A} (e : HEquiv K L) : e.symm.symm = e := rfl

end HomotopyAndDG

section DGCalculus

variable {k : Type} {A : Type*} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

/-- The identity matrix is a degree-zero cocycle for `homDifferential`. -/
theorem homDifferential_id (K : Cx A) :
    homDifferential (k := k) K K (𝟙 K.X) = 0 :=
  (homDifferential_zero_iff (k := k) (𝟙 K.X) IsHomog.id).2
    (by rw [Category.comp_id, Category.id_comp])

/-- The internal differential of a complex is a degree-one cocycle for `homDifferential`. -/
theorem homDifferential_d (K : Cx A) :
    homDifferential (k := k) K K K.d = 0 := by
  rw [homDifferential_apply, matrixSign_d, Preadditive.comp_neg, K.d_comp_d, neg_zero, sub_self]

/-- Explicit commutator formula on homogeneous matrices of arbitrary degree `n`. -/
theorem homDifferential_apply_of_homog {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg n f) :
    homDifferential (k := k) K L f =
      f ≫ L.d - (Int.negOnePow n : ℤ) • (K.d ≫ f) := by
  rw [homDifferential_apply, matrixSign_of_homog hf, Preadditive.comp_zsmul]

/-- The parity operator anticommutes with `homDifferential` on arbitrary matrices. -/
theorem matrixSign_homDifferential (K L : Cx A) (f : K.X ⟶ L.X) :
    matrixSign (k := k) K L (homDifferential (k := k) K L f) =
      -homDifferential (k := k) K L (matrixSign (k := k) K L f) := by
  rw [homDifferential_apply, map_sub, matrixSign_comp, matrixSign_comp, matrixSign_d,
    matrixSign_d, matrixSign_sq, homDifferential_apply, matrixSign_sq, Preadditive.comp_neg,
    Preadditive.neg_comp]
  abel

/-- Composition of two closed matrices is closed in `homComplex₀`. -/
theorem homDifferential_closed_comp {K L N : Cx A} {f : K.X ⟶ L.X} {g : L.X ⟶ N.X}
    (hf : homDifferential (k := k) K L f = 0) (hg : homDifferential (k := k) L N g = 0) :
    homDifferential (k := k) K N (f ≫ g) = 0 := by
  rw [homDifferential_comp, hf, hg, Limits.comp_zero, Limits.zero_comp, add_zero]

/-- Two chain maps are homotopic iff their difference is a coboundary in `homComplex₀`. -/
theorem homotopic_iff_homComplex_boundary {K L : Cx A} (φ ψ : K ⟶ L) :
    Homotopic φ ψ ↔
      ∃ H ∈ (homComplex₀ (k := k) K L).deg (-1) 0,
        (homComplex₀ (k := k) K L).d H = φ.f - ψ.f := by
  simpa only [homComplex₀, homBideg, ite_true] using homotopic_iff_boundary (k := k) φ ψ

/-- A chain map is nullhomotopic iff its underlying matrix is a coboundary in `homComplex₀`. -/
theorem nullhomotopic_iff_boundary {K L : Cx A} (φ : K ⟶ L) :
    Homotopic φ (zeroHom K L) ↔
      ∃ H ∈ homPart (k := k) K L (-1), homDifferential (k := k) K L H = φ.f := by
  simpa only [zeroHom_f, sub_zero] using homotopic_iff_boundary (k := k) φ (zeroHom K L)

/-- Every `Cx` is canonically isomorphic to its `Fin`-indexed model `finModel`. -/
def finModelIso (K : Cx A) : (finModel K).toCx ≅ K :=
  reindexIso K (Fin (Fintype.card K.X.ι)) (Fintype.equivFin K.X.ι).symm

/-- Every `Cx` is homotopy equivalent to its `Fin`-indexed model `finModel`. -/
def finModelHEquiv (K : Cx A) : HEquiv (finModel K).toCx K :=
  HEquiv.ofIso (finModelIso K)

/-- `dgCatOn₀` composition on pure tensors is ordinary matrix composition. -/
theorem dgCatOn₀_comp_apply {I : Type} (objects : I → Cx A) (a b c : I)
    (g : (objects b).X ⟶ (objects c).X) (f : (objects a).X ⟶ (objects b).X) :
    (dgCatOn₀ (k := k) objects).compL a b c g f = f ≫ g := by
  change TensorProduct.lift (Linear.comp (objects a).X (objects b).X (objects c).X).flip
    (g ⊗ₜ[k] f) = f ≫ g
  rw [TensorProduct.lift.tmul]
  rfl

/-- Linear functors strictly intertwine `homComp₀` on pure tensors. -/
theorem homComplexMap₀_comp_apply {B : Type*} [Category.{0} B] [Preadditive B] [Linear k B]
    (F : A ⥤ B) [F.Additive] [F.Linear k] (K L N : Cx A)
    (f : K.X ⟶ L.X) (g : L.X ⟶ N.X) :
    (homComplexMap₀ (k := k) F K N).f ((homComp₀ (k := k) K L N).f (g ⊗ₜ[k] f)) =
      (homComp₀ (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L) ((Cx.map F).obj N)).f
        ((homComplexMap₀ (k := k) F L N).f g ⊗ₜ[k] (homComplexMap₀ (k := k) F K L).f f) := by
  change F.mapMat_.map (TensorProduct.lift (Linear.comp K.X L.X N.X).flip (g ⊗ₜ[k] f)) =
    TensorProduct.lift
      (Linear.comp ((Cx.map F).obj K).X ((Cx.map F).obj L).X ((Cx.map F).obj N).X).flip
      (F.mapMat_.map g ⊗ₜ[k] F.mapMat_.map f)
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  exact F.mapMat_.map_comp f g

end DGCalculus

/-! ## Section 2: Contravariant DG-Duality & `FoamComplexDGAndDualityPackage` -/

section ContravariantDuality

variable {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B]
  (F : Aᵒᵖ ⥤ B) [F.Additive]

/-- Contravariant functor on `Cx` induced by an additive functor `Aᵒᵖ ⥤ B`. -/
def dualFunctor : (Cx A)ᵒᵖ ⥤ Cx B where
  obj K := Cx.dual F K.unop
  map φ := Cx.dualHom F φ.unop
  map_id K := Cx.dualHom_id F K.unop
  map_comp φ ψ := Cx.dualHom_comp F ψ.unop φ.unop

/-- Dualizing an isomorphism of complexes reverses source and target. -/
def dualIso {K L : Cx A} (e : K ≅ L) : Cx.dual F L ≅ Cx.dual F K where
  hom := Cx.dualHom F e.hom
  inv := Cx.dualHom F e.inv
  hom_inv_id := by rw [← Cx.dualHom_comp, e.inv_hom_id, Cx.dualHom_id]
  inv_hom_id := by rw [← Cx.dualHom_comp, e.hom_inv_id, Cx.dualHom_id]

theorem dualMatrix_neg {M N : Mat_ A} (f : M ⟶ N) :
    dualMatrix F (-f) = -dualMatrix F f :=
  funext fun _ => funext fun _ => F.map_neg

theorem dualMatrix_sub {M N : Mat_ A} (f g : M ⟶ N) :
    dualMatrix F (f - g) = dualMatrix F f - dualMatrix F g :=
  funext fun _ => funext fun _ => F.map_sub

theorem dualMatrix_zsmul {M N : Mat_ A} (n : ℤ) (f : M ⟶ N) :
    dualMatrix F (n • f) = n • dualMatrix F f :=
  funext fun _ => funext fun _ => F.map_zsmul

/-- `dualHom` preserves the zero chain map. -/
theorem dualHom_zero (K L : Cx A) :
    Cx.dualHom F (zeroHom K L) = zeroHom (Cx.dual F L) (Cx.dual F K) :=
  Cx.hom_ext (dualMatrix_zero F K.X L.X)

/-- `dualHom` preserves addition of chain maps. -/
theorem dualHom_add {K L : Cx A} (φ ψ : K ⟶ L) :
    Cx.dualHom F (addHom φ ψ) = addHom (Cx.dualHom F φ) (Cx.dualHom F ψ) :=
  Cx.hom_ext (dualMatrix_add F φ.f ψ.f)

/-- `dualHom` preserves subtraction of chain maps. -/
theorem dualHom_sub {K L : Cx A} (φ ψ : K ⟶ L) :
    Cx.dualHom F (subHom φ ψ) = subHom (Cx.dualHom F φ) (Cx.dualHom F ψ) :=
  Cx.hom_ext (dualMatrix_sub F φ.f ψ.f)

end ContravariantDuality

section DualDG

/-- The triangular Koszul sign `(-1)^(n(n+1)/2)` that upgrades unsigned transposition
to a genuine contravariant dg-chain map on all homological degrees while remaining `+1`
in degrees `0` (chain maps) and `-1` (homotopies). -/
def triSign (n : ℤ) : ℤ := (Int.negOnePow ((n * (n + 1)) / 2) : ℤ)

theorem triSign_zero : triSign 0 = 1 := by
  simp [triSign]

theorem triSign_neg_one : triSign (-1) = 1 := by
  simp [triSign]

private theorem two_dvd_mul_succ (n : ℤ) : 2 ∣ n * (n + 1) := by
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem triSign_succ (n : ℤ) :
    triSign (n + 1) = (Int.negOnePow (n + 1) : ℤ) * triSign n := by
  unfold triSign
  have hdiv : ((n + 1) * (n + 1 + 1)) / 2 = (n + 1) + (n * (n + 1)) / 2 := by
    have hmul : (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) := by ring
    rw [hmul, Int.mul_add_ediv_left _ _ (by decide)]
  rw [hdiv, Int.negOnePow_add, Units.val_mul]

theorem triSign_add (m n : ℤ) :
    triSign (m + n) = (Int.negOnePow (m * n) : ℤ) * triSign m * triSign n := by
  unfold triSign
  obtain ⟨a, ha⟩ := two_dvd_mul_succ m
  obtain ⟨b, hb⟩ := two_dvd_mul_succ n
  have hsum : (m + n) * (m + n + 1) = 2 * (m * n + a + b) := by
    calc
      (m + n) * (m + n + 1) = 2 * (m * n) + m * (m + 1) + n * (n + 1) := by ring
      _ = 2 * (m * n) + 2 * a + 2 * b := by rw [ha, hb]
      _ = 2 * (m * n + a + b) := by ring
  have h1 : (m * (m + 1)) / 2 = a := by rw [ha]; omega
  have h2 : (n * (n + 1)) / 2 = b := by rw [hb]; omega
  have h3 : ((m + n) * (m + n + 1)) / 2 = m * n + a + b := by rw [hsum]; omega
  rw [h1, h2, h3, Int.negOnePow_add, Int.negOnePow_add, Units.val_mul, Units.val_mul]

theorem triSign_mul_self (n : ℤ) : triSign n * triSign n = 1 := by
  unfold triSign
  rw [← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), Units.val_one]

variable {k : Type} {A B : Type*} [CommRing k]
  [Category.{0} A] [Preadditive A] [Linear k A]
  [Category.{0} B] [Preadditive B] [Linear k B]
  (F : Aᵒᵖ ⥤ B) [F.Additive]

/-- Transposition strictly commutes with the matrix parity operator `matrixSign`. -/
theorem dualMatrix_matrixSign (K L : Cx A) (f : K.X ⟶ L.X) :
    dualMatrix F (matrixSign (k := k) K L f) =
      matrixSign (k := k) (Cx.dual F L) (Cx.dual F K) (dualMatrix F f) := by
  ext i j
  change F.map (((Int.negOnePow (L.deg i - K.deg j) : ℤ) • f j i)).op =
    (Int.negOnePow (-K.deg j - -L.deg i) : ℤ) • F.map (f j i).op
  have hdeg : -K.deg j - -L.deg i = L.deg i - K.deg j := by omega
  rw [hdeg, op_zsmul, F.map_zsmul]

/-- Fundamental dg-duality commutator identity on arbitrary (possibly inhomogeneous) matrices:
`δ(fᵀ) = - (δ(sgn f))ᵀ`. -/
theorem dualMatrix_homDifferential (K L : Cx A) (f : K.X ⟶ L.X) :
    homDifferential (k := k) (Cx.dual F L) (Cx.dual F K) (dualMatrix F f) =
      -dualMatrix F (homDifferential (k := k) K L (matrixSign (k := k) K L f)) := by
  rw [homDifferential_apply, homDifferential_apply, matrixSign_sq,
    dualMatrix_sub, dualMatrix_comp, dualMatrix_comp, ← dualMatrix_matrixSign F K L f]
  change dualMatrix F f ≫ dualMatrix F K.d -
      dualMatrix F L.d ≫ dualMatrix F (matrixSign (k := k) K L f) =
    -(dualMatrix F L.d ≫ dualMatrix F (matrixSign (k := k) K L f) -
      dualMatrix F f ≫ dualMatrix F K.d)
  abel

/-- On a homogeneous matrix of degree `n`, transposition intertwines `homDifferential`
with the sign `(-1)^(n + 1)`. -/
theorem dualMatrix_homDifferential_of_homog {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg n f) :
    homDifferential (k := k) (Cx.dual F L) (Cx.dual F K) (dualMatrix F f) =
      (Int.negOnePow (n + 1) : ℤ) • dualMatrix F (homDifferential (k := k) K L f) := by
  rw [dualMatrix_homDifferential F K L f, matrixSign_of_homog hf, map_zsmul,
    dualMatrix_zsmul, Int.negOnePow_succ, Units.val_neg, neg_smul]

/-- On degree-`0` matrices, transposition anticommutes with `homDifferential`. -/
theorem dualMatrix_homDifferential_deg0 {K L : Cx A} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg 0 f) :
    homDifferential (k := k) (Cx.dual F L) (Cx.dual F K) (dualMatrix F f) =
      -dualMatrix F (homDifferential (k := k) K L f) := by
  simpa using dualMatrix_homDifferential_of_homog (k := k) F hf

/-- On degree-`-1` matrices (homotopies), transposition strictly commutes with `homDifferential`,
explaining why `Homotopy.dual` requires no sign change. -/
theorem dualMatrix_homDifferential_degNeg1 {K L : Cx A} {h : K.X ⟶ L.X}
    (hh : IsHomog K.deg L.deg (-1) h) :
    homDifferential (k := k) (Cx.dual F L) (Cx.dual F K) (dualMatrix F h) =
      dualMatrix F (homDifferential (k := k) K L h) := by
  simpa using dualMatrix_homDifferential_of_homog (k := k) F hh

variable [F.Linear k]

/-- The `k`-linear entrywise transposition map with triangular Koszul sign `triSign`. -/
def dualSignedMatrix (K L : Cx A) :
    (K.X ⟶ L.X) →ₗ[k] ((Cx.dual F L).X ⟶ (Cx.dual F K).X) where
  toFun f i j := triSign (L.deg i - K.deg j) • dualMatrix F f i j
  map_add' f g := by
    ext i j
    change triSign (L.deg i - K.deg j) • (dualMatrix F (f + g) i j) =
      triSign (L.deg i - K.deg j) • dualMatrix F f i j +
        triSign (L.deg i - K.deg j) • dualMatrix F g i j
    rw [dualMatrix_add, Mat_.add_apply, smul_add]
  map_smul' r f := by
    ext i j
    change triSign (L.deg i - K.deg j) • F.map (r • (f j i).op) =
      r • (triSign (L.deg i - K.deg j) • F.map (f j i).op)
    rw [F.map_smul, smul_comm]

/-- On a homogeneous matrix of degree `n`, `dualSignedMatrix` scales `dualMatrix` by `triSign n`. -/
theorem dualSignedMatrix_of_homog {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg n f) :
    dualSignedMatrix (k := k) F K L f = triSign n • dualMatrix F f := by
  ext i j
  change triSign (L.deg i - K.deg j) • dualMatrix F f i j =
    triSign n • dualMatrix F f i j
  by_cases hfj : f j i = 0
  · have hz : dualMatrix F f i j = 0 := by
      change F.map (f j i).op = 0
      rw [hfj, op_zero, F.map_zero]
    rw [hz, smul_zero, smul_zero]
  · rw [show L.deg i - K.deg j = n by linarith [hf j i hfj]]

/-- On degree-`0` matrices (chain maps), `dualSignedMatrix` is strictly scalar-free. -/
theorem dualSignedMatrix_deg0 {K L : Cx A} {f : K.X ⟶ L.X}
    (hf : IsHomog K.deg L.deg 0 f) :
    dualSignedMatrix (k := k) F K L f = dualMatrix F f := by
  rw [dualSignedMatrix_of_homog F hf, triSign_zero, one_smul]

/-- On degree-`-1` matrices (homotopies), `dualSignedMatrix` is strictly scalar-free. -/
theorem dualSignedMatrix_degNeg1 {K L : Cx A} {h : K.X ⟶ L.X}
    (hh : IsHomog K.deg L.deg (-1) h) :
    dualSignedMatrix (k := k) F K L h = dualMatrix F h := by
  rw [dualSignedMatrix_of_homog F hh, triSign_neg_one, one_smul]

/-- `dualSignedMatrix` preserves the identity matrix. -/
theorem dualSignedMatrix_id (K : Cx A) :
    dualSignedMatrix (k := k) F K K (𝟙 K.X) = 𝟙 (Cx.dual F K).X := by
  rw [dualSignedMatrix_deg0 F IsHomog.id, dualMatrix_id]
  rfl

/-- `dualSignedMatrix` reverses composition of homogeneous matrices with the exact Koszul
sign `(-1)^(m * n)`. -/
theorem dualSignedMatrix_comp_homog {K L N : Cx A} {m n : ℤ}
    {f : K.X ⟶ L.X} {g : L.X ⟶ N.X}
    (hf : IsHomog K.deg L.deg m f) (hg : IsHomog L.deg N.deg n g) :
    dualSignedMatrix (k := k) F K N (f ≫ g) =
      (Int.negOnePow (m * n) : ℤ) •
        (dualSignedMatrix (k := k) F L N g ≫ dualSignedMatrix (k := k) F K L f) := by
  rw [dualSignedMatrix_of_homog F (hf.comp hg), dualSignedMatrix_of_homog F hf,
    dualSignedMatrix_of_homog F hg, dualMatrix_comp, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, smul_smul, triSign_add]
  ring_nf

/-- `dualSignedMatrix` preserves every homogeneous degree. -/
theorem dualSignedMatrix_mem {K L : Cx A} {n : ℤ} {f : K.X ⟶ L.X}
    (hf : f ∈ homPart (k := k) K L n) :
    dualSignedMatrix (k := k) F K L f ∈ homPart (k := k) (Cx.dual F L) (Cx.dual F K) n := by
  rw [dualSignedMatrix_of_homog F hf]
  exact Submodule.smul_of_tower_mem _ _ (isHomog_dual F hf)

/-- `dualSignedMatrix` strictly commutes with `homDifferential` on arbitrary matrices. -/
theorem dualSignedMatrix_homDifferential (K L : Cx A) (f : K.X ⟶ L.X) :
    homDifferential (k := k) (Cx.dual F L) (Cx.dual F K) (dualSignedMatrix (k := k) F K L f) =
      dualSignedMatrix (k := k) F K L (homDifferential (k := k) K L f) := by
  rw [← sum_matrixUnit K L f]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmem : matrixUnit K L i j (f i j) ∈ homPart (k := k) K L (L.deg j - K.deg i) :=
    matrixUnit_homPart K L i j (f i j)
  have hdmem : homDifferential (k := k) K L (matrixUnit K L i j (f i j)) ∈
      homPart (k := k) K L (L.deg j - K.deg i + 1) :=
    homDifferential_mem hmem
  rw [dualSignedMatrix_of_homog F hmem, map_zsmul,
    dualMatrix_homDifferential_of_homog F hmem, dualSignedMatrix_of_homog F hdmem,
    smul_smul, triSign_succ, mul_comm]

/-- Contravariant dg-chain map on `homComplex₀` induced by a `k`-linear contravariant
functor `F : Aᵒᵖ ⥤ B`. -/
def dualHomComplex₀ (K L : Cx A) :
    GComplex.Hom (homComplex₀ (k := k) K L)
      (homComplex₀ (k := k) (Cx.dual F L) (Cx.dual F K)) where
  f := dualSignedMatrix (k := k) F K L
  comm := LinearMap.ext fun f => (dualSignedMatrix_homDifferential (k := k) F K L f).symm
  deg_le h q f hf := by
    by_cases hq : q = 0
    · change f ∈ homBideg (k := k) K L h q at hf
      rw [homBideg, ite_eq_left hq] at hf
      change dualSignedMatrix (k := k) F K L f ∈
        homBideg (k := k) (Cx.dual F L) (Cx.dual F K) h q
      rw [homBideg, ite_eq_left hq]
      exact dualSignedMatrix_mem (k := k) F hf
    · change f ∈ homBideg (k := k) K L h q at hf
      simp only [homBideg, ite_eq_right hq, Submodule.mem_bot] at hf
      change dualSignedMatrix (k := k) F K L f ∈
        homBideg (k := k) (Cx.dual F L) (Cx.dual F K) h q
      rw [hf, map_zero]
      exact zero_mem _

/-- A commutator boundary witnessing `φ ≃ ψ` maps under `dualHomComplex₀` to a commutator
boundary witnessing `dualHom F φ ≃ dualHom F ψ`. -/
theorem dualHomComplex₀_boundary {K L : Cx A} {φ ψ : K ⟶ L} {H : K.X ⟶ L.X}
    (hH : homDifferential (k := k) K L H = φ.f - ψ.f) :
    (homComplex₀ (k := k) (Cx.dual F L) (Cx.dual F K)).d
        ((dualHomComplex₀ (k := k) F K L).f H) =
      (Cx.dualHom F φ).f - (Cx.dualHom F ψ).f := by
  change homDifferential (k := k) (Cx.dual F L) (Cx.dual F K)
      (dualSignedMatrix (k := k) F K L H) =
    dualMatrix F φ.f - dualMatrix F ψ.f
  rw [dualSignedMatrix_homDifferential, hH, map_sub,
    dualSignedMatrix_deg0 F φ.deg, dualSignedMatrix_deg0 F ψ.deg]

/-- Homotopy preservation under duality derived directly from `dualHomComplex₀_boundary`. -/
theorem homotopic_dual_via_dg {K L : Cx A} {φ ψ : K ⟶ L}
    (h : ∃ H ∈ homPart (k := k) K L (-1), homDifferential (k := k) K L H = φ.f - ψ.f) :
    Homotopic (Cx.dualHom F φ) (Cx.dualHom F ψ) := by
  rw [homotopic_iff_boundary (k := k)]
  obtain ⟨H, hHdeg, hHbdy⟩ := h
  exact ⟨(dualHomComplex₀ (k := k) F K L).f H, dualSignedMatrix_mem F hHdeg,
    dualHomComplex₀_boundary (k := k) F hHbdy⟩

/-- Package 1: Unified finite-complex dg-Hom enrichment and contravariant dg-duality
bridging `Cx`, `CxDG`, and `CxDual` (Paper F l.1191–1195, 1272–1283). -/
structure FoamComplexDGAndDualityPackage
    (k : Type) [CommRing k]
    (A B : Type*) [Category.{0} A] [Preadditive A] [Linear k A]
    [Category.{0} B] [Preadditive B] [Linear k B]
    (F : Aᵒᵖ ⥤ B) [F.Additive] [F.Linear k] where
  /-- Contravariant functor on finite complexes. -/
  dualFun : (Cx A)ᵒᵖ ⥤ Cx B
  /-- Contravariant dg-chain map on `homComplex₀`. -/
  dualDG : ∀ K L : Cx A,
    GComplex.Hom (homComplex₀ (k := k) K L)
      (homComplex₀ (k := k) (Cx.dual F L) (Cx.dual F K))
  /-- Commutator differential squares to zero on every Hom complex. -/
  diff_sq : ∀ K L : Cx A,
    homDifferential (k := k) K L ∘ₗ homDifferential (k := k) K L = 0
  /-- Leibniz rule for matrix composition in `homComplex₀`. -/
  leibniz : ∀ (K L N : Cx A) (f : K.X ⟶ L.X) (g : L.X ⟶ N.X),
    homDifferential (k := k) K N (f ≫ g) =
      f ≫ homDifferential (k := k) L N g +
        homDifferential (k := k) K L f ≫ matrixSign (k := k) L N g
  /-- Chain homotopies are precisely `-1`-coboundaries for `homDifferential`. -/
  homotopic_iff : ∀ {K L : Cx A} (φ ψ : K ⟶ L),
    Homotopic φ ψ ↔
      ∃ H ∈ homPart (k := k) K L (-1), homDifferential (k := k) K L H = φ.f - ψ.f
  /-- `dualDG` is scalar-free on degree-`0` chain maps. -/
  dualDG_deg0 : ∀ {K L : Cx A} (φ : K ⟶ L),
    (dualDG K L).f φ.f = (Cx.dualHom F φ).f
  /-- `dualDG` is scalar-free on degree-`-1` homotopies. -/
  dualDG_degNeg1 : ∀ {K L : Cx A} {h : K.X ⟶ L.X},
    IsHomog K.deg L.deg (-1) h → (dualDG K L).f h = dualMatrix F h
  /-- `dualDG` reverses homogeneous composition with exact Koszul sign `(-1)^(m * n)`. -/
  dualDG_comp : ∀ {K L N : Cx A} {m n : ℤ} {f : K.X ⟶ L.X} {g : L.X ⟶ N.X},
    IsHomog K.deg L.deg m f → IsHomog L.deg N.deg n g →
    (dualDG K N).f (f ≫ g) =
      (Int.negOnePow (m * n) : ℤ) • ((dualDG L N).f g ≫ (dualDG K L).f f)
  /-- Duality preserves chain homotopies. -/
  dual_homotopic : ∀ {K L : Cx A} {φ ψ : K ⟶ L},
    Homotopic φ ψ → Homotopic (Cx.dualHom F φ) (Cx.dualHom F ψ)
  /-- Duality reverses homotopy equivalences. -/
  dualHEquiv : ∀ {K L : Cx A}, HEquiv K L → HEquiv (Cx.dual F L) (Cx.dual F K)
  /-- Every finite complex is canonically isomorphic to its `Fin`-indexed model. -/
  finIso : ∀ K : Cx A, (finModel K).toCx ≅ K

/-- Constructive assembly of `FoamComplexDGAndDualityPackage` for any `k`-linear
contravariant functor `F : Aᵒᵖ ⥤ B`. -/
def FoamComplexDGAndDualityPackage.build :
    FoamComplexDGAndDualityPackage k A B F where
  dualFun := dualFunctor F
  dualDG := dualHomComplex₀ (k := k) F
  diff_sq := homDifferential_sq (k := k)
  leibniz := homDifferential_comp (k := k)
  homotopic_iff := homotopic_iff_boundary (k := k)
  dualDG_deg0 φ := dualSignedMatrix_deg0 (k := k) F φ.deg
  dualDG_degNeg1 hh := dualSignedMatrix_degNeg1 (k := k) F hh
  dualDG_comp hf hg := dualSignedMatrix_comp_homog (k := k) F hf hg
  dual_homotopic h :=
    homotopic_dual_via_dg (k := k) F ((homotopic_iff_boundary (k := k) _ _).1 h)
  dualHEquiv e := e.dual F
  finIso := finModelIso

end DualDG

/-! ## Section 3: Shifts, Mapping Cones, Natural Transformations, and Normalized Adjunctions -/

section ShiftsAndCones

variable {A : Type*} [Category.{0} A] [Preadditive A]

/-- Functorial action of homological shift `hShift` on chain maps. -/
def hShiftMap {K L : Cx A} (φ : K ⟶ L) (n : ℤ) : K.hShift n ⟶ L.hShift n where
  f := φ.f
  deg i j hij := by
    have h := φ.deg i j hij
    change L.deg j - n = K.deg i - n + 0
    omega
  comm := by
    change ((Int.negOnePow n : ℤ) • K.d) ≫ φ.f = φ.f ≫ ((Int.negOnePow n : ℤ) • L.d)
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, φ.comm]

/-- Homological shift by `n` as an endofunctor of `Cx A`. -/
def hShiftFunctor (n : ℤ) : Cx A ⥤ Cx A where
  obj K := K.hShift n
  map φ := hShiftMap φ n
  map_id _ := Cx.hom_ext rfl
  map_comp _ _ := Cx.hom_ext rfl

/-- Shifting by `0` is canonically isomorphic to the identity complex. -/
def hShiftZeroIso (K : Cx A) : K.hShift 0 ≅ K where
  hom :=
    { f := 𝟙 K.X
      deg := by simpa [hShift] using IsHomog.id (dM := K.deg)
      comm := by simp [hShift] }
  inv :=
    { f := 𝟙 K.X
      deg := by simpa [hShift] using IsHomog.id (dM := K.deg)
      comm := by simp [hShift] }
  hom_inv_id := Cx.hom_ext (Category.id_comp _)
  inv_hom_id := Cx.hom_ext (Category.id_comp _)

/-- Iterated homological shifts add cleanly: `(K[m])[n] ≅ K[m + n]`. -/
def hShiftAddIso (K : Cx A) (m n : ℤ) : (K.hShift m).hShift n ≅ K.hShift (m + n) where
  hom :=
    { f := 𝟙 K.X
      deg i j hij := by
        have h := IsHomog.id (dM := K.deg) i j hij
        change K.deg j - (m + n) = (K.deg i - m) - n + 0
        omega
      comm := by
        change ((Int.negOnePow n : ℤ) • (Int.negOnePow m : ℤ) • K.d) ≫ 𝟙 K.X =
          𝟙 K.X ≫ ((Int.negOnePow (m + n) : ℤ) • K.d)
        rw [Category.comp_id, Category.id_comp, smul_smul, ← Units.val_mul,
          ← Int.negOnePow_add, add_comm n m] }
  inv :=
    { f := 𝟙 K.X
      deg i j hij := by
        have h := IsHomog.id (dM := K.deg) i j hij
        change (K.deg j - m) - n = K.deg i - (m + n) + 0
        omega
      comm := by
        change ((Int.negOnePow (m + n) : ℤ) • K.d) ≫ 𝟙 K.X =
          𝟙 K.X ≫ ((Int.negOnePow n : ℤ) • (Int.negOnePow m : ℤ) • K.d)
        rw [Category.comp_id, Category.id_comp, smul_smul, ← Units.val_mul,
          ← Int.negOnePow_add, add_comm n m] }
  hom_inv_id := Cx.hom_ext (Category.id_comp _)
  inv_hom_id := Cx.hom_ext (Category.id_comp _)

/-- Homological shift preserves chain homotopies (scaling the homotopy matrix by `(-1)^n`). -/
theorem homotopic_hShift {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopic φ ψ) (n : ℤ) :
    Homotopic (hShiftMap φ n) (hShiftMap ψ n) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨(Int.negOnePow n : ℤ) • H.h, ?_, ?_⟩⟩
  · intro i j hij
    have hz : H.h i j ≠ 0 := fun h0 => hij (by
      change (Int.negOnePow n : ℤ) • H.h i j = 0
      rw [h0, smul_zero])
    have hd := H.deg i j hz
    change L.deg j - n = K.deg i - n + (-1)
    omega
  · change φ.f = ((Int.negOnePow n : ℤ) • K.d) ≫ ((Int.negOnePow n : ℤ) • H.h) +
      ((Int.negOnePow n : ℤ) • H.h) ≫ ((Int.negOnePow n : ℤ) • L.d) + ψ.f
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_smul]
    exact H.eq

/-- Homological shift preserves homotopy equivalences. -/
def hequivHShift {K L : Cx A} (e : HEquiv K L) (n : ℤ) :
    HEquiv (K.hShift n) (L.hShift n) where
  hom := hShiftMap e.hom n
  inv := hShiftMap e.inv n
  hom_inv := homotopic_hShift e.hom_inv n
  inv_hom := homotopic_hShift e.inv_hom n

/-- The source inclusion followed by the target projection in a mapping cone vanishes. -/
theorem coneInclSource_projTarget {X Y : Cx A} (f : X ⟶ Y) :
    coneInclSource f ≫ coneProjTarget f = 0 := by
  have h := congrArg (fun g => coneInclSource f ≫ g) (cone_split f)
  simp only [Preadditive.comp_add, ← Category.assoc, coneInclSource_projSource,
    Category.id_comp, Category.comp_id] at h
  have h0 : coneInclSource f ≫ coneProjTarget f ≫ coneInclTarget f = 0 := by
    have h' := congrArg (fun g => g - coneInclSource f) h
    simpa [add_sub_cancel_left] using h'
  have h1 := congrArg (fun g => g ≫ coneProjTarget f) h0
  simpa only [Category.assoc, coneInclTarget_projTarget, Category.comp_id,
    Limits.zero_comp] using h1

/-- The target inclusion of a mapping cone commutes with the differential. -/
theorem coneInclTarget_comm {X Y : Cx A} (f : X ⟶ Y) :
    Y.d ≫ coneInclTarget f = coneInclTarget f ≫ (cone f).d :=
  (homDifferential_zero_iff (k := ℤ) (coneInclTarget f) (coneInclTarget_deg f)).1
    (coneInclTarget_d (k := ℤ) f)

/-- The source projection of a mapping cone commutes with the differential. -/
theorem coneProjSource_comm {X Y : Cx A} (f : X ⟶ Y) :
    (cone f).d ≫ coneProjSource f = coneProjSource f ≫ (X.hShift 1).d :=
  (homDifferential_zero_iff (k := ℤ) (coneProjSource f) (coneProjSource_deg f)).1
    (coneProjSource_d (k := ℤ) f)

/-- Action of the cone differential on the shifted-source inclusion block. -/
theorem coneInclSource_comp_d {X Y : Cx A} (f : X ⟶ Y) :
    coneInclSource f ≫ (cone f).d =
      (X.hShift 1).d ≫ coneInclSource f + f.f ≫ coneInclTarget f := by
  have h := coneInclSource_d (k := ℤ) f
  rw [homDifferential_apply, matrixSign_of_homog (coneInclSource_deg f)] at h
  simp only [Int.negOnePow_zero, Units.val_one, one_smul] at h
  calc
    coneInclSource f ≫ (cone f).d =
        (coneInclSource f ≫ (cone f).d - (X.hShift 1).d ≫ coneInclSource f) +
          (X.hShift 1).d ≫ coneInclSource f := by abel
    _ = f.f ≫ coneInclTarget f + (X.hShift 1).d ≫ coneInclSource f := by rw [h]
    _ = _ := by abel

/-- Action of the cone differential on the target projection block. -/
theorem cone_d_comp_projTarget {X Y : Cx A} (f : X ⟶ Y) :
    (cone f).d ≫ coneProjTarget f =
      coneProjTarget f ≫ Y.d + coneProjSource f ≫ f.f := by
  have h := coneProjTarget_d (k := ℤ) f
  rw [homDifferential_apply, matrixSign_of_homog (coneProjTarget_deg f)] at h
  simp only [Int.negOnePow_zero, Units.val_one, one_smul] at h
  calc
    (cone f).d ≫ coneProjTarget f =
        coneProjTarget f ≫ Y.d - (coneProjTarget f ≫ Y.d - (cone f).d ≫ coneProjTarget f) := by
      abel
    _ = coneProjTarget f ≫ Y.d - -(coneProjSource f ≫ f.f) := by rw [h]
    _ = _ := by abel

/-- Block decomposition of the mapping cone differential in terms of the four public block maps. -/
theorem cone_d_eq {X Y : Cx A} (f : X ⟶ Y) :
    (cone f).d =
      coneProjSource f ≫ (X.hShift 1).d ≫ coneInclSource f +
        coneProjTarget f ≫ Y.d ≫ coneInclTarget f +
        coneProjSource f ≫ f.f ≫ coneInclTarget f := by
  calc
    (cone f).d = 𝟙 (cone f).X ≫ (cone f).d := (Category.id_comp _).symm
    _ = (coneProjSource f ≫ coneInclSource f + coneProjTarget f ≫ coneInclTarget f) ≫
          (cone f).d := by rw [cone_split f]
    _ = coneProjSource f ≫ (coneInclSource f ≫ (cone f).d) +
          coneProjTarget f ≫ (coneInclTarget f ≫ (cone f).d) := by
      rw [Preadditive.add_comp, Category.assoc, Category.assoc]
    _ = coneProjSource f ≫ ((X.hShift 1).d ≫ coneInclSource f + f.f ≫ coneInclTarget f) +
          coneProjTarget f ≫ (Y.d ≫ coneInclTarget f) := by
      rw [coneInclSource_comp_d f, ← coneInclTarget_comm f]
    _ = _ := by
      rw [Preadditive.comp_add]
      abel

/-- The target inclusion of a mapping cone as an actual chain map `Y ⟶ cone f`. -/
def coneInclTargetHom {X Y : Cx A} (f : X ⟶ Y) : Y ⟶ cone f where
  f := coneInclTarget f
  deg := coneInclTarget_deg f
  comm := coneInclTarget_comm f

/-- The shifted-source projection of a mapping cone as an actual chain map `cone f ⟶ X[1]`. -/
def coneProjSourceHom {X Y : Cx A} (f : X ⟶ Y) : cone f ⟶ X.hShift 1 where
  f := coneProjSource f
  deg := coneProjSource_deg f
  comm := coneProjSource_comm f

/-- Exactness of the cone sequence `Y → cone f → X[1]`. -/
theorem coneInclTargetHom_comp_projSourceHom {X Y : Cx A} (f : X ⟶ Y) :
    coneInclTargetHom f ≫ coneProjSourceHom f = zeroHom Y (X.hShift 1) :=
  Cx.hom_ext (coneInclTarget_projSource f)

/-- The composite `X → Y → cone f` is canonically nullhomotopic via `coneInclSource f`. -/
theorem cone_comp_inclTarget_nullhomotopic {X Y : Cx A} (f : X ⟶ Y) :
    Homotopic (f ≫ coneInclTargetHom f) (zeroHom X (cone f)) := by
  refine ⟨⟨coneInclSource f, ?_, ?_⟩⟩
  · intro i j hij
    have h := coneInclSource_deg f i j hij
    change (cone f).deg j = X.deg i + (-1)
    have h' : (X.hShift 1).deg i = X.deg i - 1 := rfl
    omega
  · change f.f ≫ coneInclTarget f =
      X.d ≫ coneInclSource f + coneInclSource f ≫ (cone f).d + 0
    rw [add_zero, coneInclSource_comp_d f]
    have hsd : (X.hShift 1).d = -X.d := by simp [hShift]
    rw [hsd, Preadditive.neg_comp]
    abel

/-- Cone functoriality for a homotopy-commutative square `f ≫ v ≃ u ≫ f'`, producing an
upper-triangular chain map `cone f ⟶ cone f'`. -/
def coneMapOfHomotopy {X X' Y Y' : Cx A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') (h : Homotopy (f ≫ v) (u ≫ f')) :
    cone f ⟶ cone f' where
  f :=
    coneProjSource f ≫ u.f ≫ coneInclSource f' +
      coneProjTarget f ≫ v.f ≫ coneInclTarget f' +
      coneProjSource f ≫ h.h ≫ coneInclTarget f'
  deg := by
    have hu : IsHomog (X.hShift 1).deg (X'.hShift 1).deg 0 u.f := (hShiftMap u 1).deg
    have hh : IsHomog (X.hShift 1).deg Y'.deg 0 h.h := by
      intro i j hij
      have hdeg := h.deg i j hij
      change Y'.deg j = (X.deg i - 1) + 0
      omega
    exact (((coneProjSource_deg f).comp (hu.comp (coneInclSource_deg f'))).of_eq (by omega)).add
      (((coneProjTarget_deg f).comp (v.deg.comp (coneInclTarget_deg f'))).of_eq (by omega)) |>.add
        (((coneProjSource_deg f).comp (hh.comp (coneInclTarget_deg f'))).of_eq (by omega))
  comm := by
    have hsd : (X.hShift 1).d = -X.d := by simp [hShift]
    have hsd' : (X'.hShift 1).d = -X'.d := by simp [hShift]
    have hheq : f.f ≫ v.f = X.d ≫ h.h + h.h ≫ Y'.d + u.f ≫ f'.f := h.eq
    calc
      (cone f).d ≫ (coneProjSource f ≫ u.f ≫ coneInclSource f' +
          coneProjTarget f ≫ v.f ≫ coneInclTarget f' +
          coneProjSource f ≫ h.h ≫ coneInclTarget f')
        = ((cone f).d ≫ coneProjSource f) ≫ u.f ≫ coneInclSource f' +
            ((cone f).d ≫ coneProjTarget f) ≫ v.f ≫ coneInclTarget f' +
            ((cone f).d ≫ coneProjSource f) ≫ h.h ≫ coneInclTarget f' := by
          simp only [Preadditive.comp_add, Category.assoc]
      _ = coneProjSource f ≫ (X.hShift 1).d ≫ u.f ≫ coneInclSource f' +
            coneProjTarget f ≫ Y.d ≫ v.f ≫ coneInclTarget f' +
            coneProjSource f ≫ f.f ≫ v.f ≫ coneInclTarget f' +
            coneProjSource f ≫ (X.hShift 1).d ≫ h.h ≫ coneInclTarget f' := by
          rw [coneProjSource_comm f, cone_d_comp_projTarget f]
          simp only [Preadditive.add_comp, Category.assoc]
          abel
      _ = coneProjSource f ≫ u.f ≫ (X'.hShift 1).d ≫ coneInclSource f' +
            coneProjTarget f ≫ v.f ≫ Y'.d ≫ coneInclTarget f' +
            coneProjSource f ≫ u.f ≫ f'.f ≫ coneInclTarget f' +
            coneProjSource f ≫ h.h ≫ Y'.d ≫ coneInclTarget f' := by
          rw [hsd, hsd']
          simp only [Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc X.d u.f,
            u.comm, ← Category.assoc Y.d v.f, v.comm, ← Category.assoc f.f v.f, hheq,
            Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
          abel
      _ = coneProjSource f ≫ u.f ≫ (coneInclSource f' ≫ (cone f').d) +
            coneProjTarget f ≫ v.f ≫ (coneInclTarget f' ≫ (cone f').d) +
            coneProjSource f ≫ h.h ≫ (coneInclTarget f' ≫ (cone f').d) := by
          rw [coneInclSource_comp_d f', ← coneInclTarget_comm f']
          simp only [Preadditive.comp_add]
          abel
      _ = (coneProjSource f ≫ u.f ≫ coneInclSource f' +
            coneProjTarget f ≫ v.f ≫ coneInclTarget f' +
            coneProjSource f ≫ h.h ≫ coneInclTarget f') ≫ (cone f').d := by
          simp only [Preadditive.add_comp, Category.assoc]

/-- Cone functoriality for a strictly commutative square `f ≫ v = u ≫ f'`. -/
def coneMap {X X' Y Y' : Cx A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') (hsq : f ≫ v = u ≫ f') : cone f ⟶ cone f' :=
  coneMapOfHomotopy u v ⟨0, IsHomog.zero, by
    rw [Limits.comp_zero, Limits.zero_comp, add_zero, zero_add]
    exact congrArg Hom.f hsq⟩

theorem coneMap_f {X X' Y Y' : Cx A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') (hsq : f ≫ v = u ≫ f') :
    (coneMap u v hsq).f =
      coneProjSource f ≫ u.f ≫ coneInclSource f' +
        coneProjTarget f ≫ v.f ≫ coneInclTarget f' := by
  change coneProjSource f ≫ u.f ≫ coneInclSource f' +
    coneProjTarget f ≫ v.f ≫ coneInclTarget f' +
    coneProjSource f ≫ 0 ≫ coneInclTarget f' = _
  simp only [Limits.zero_comp, Limits.comp_zero, add_zero]

/-- `coneMap` preserves identities. -/
theorem coneMap_id {X Y : Cx A} (f : X ⟶ Y) :
    coneMap (𝟙 X) (𝟙 Y) (by rw [Category.comp_id, Category.id_comp]) = 𝟙 (cone f) := by
  apply Cx.hom_ext
  rw [coneMap_f]
  simp only [id_f, Category.id_comp, cone_split]

/-- `coneMap` preserves composition of commutative squares. -/
theorem coneMap_comp {X X' X'' Y Y' Y'' : Cx A}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {f'' : X'' ⟶ Y''}
    (u : X ⟶ X') (v : Y ⟶ Y') (hsq₁ : f ≫ v = u ≫ f')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (hsq₂ : f' ≫ v' = u' ≫ f'') :
    coneMap (u ≫ u') (v ≫ v')
      (by rw [← Category.assoc, hsq₁, Category.assoc, hsq₂, Category.assoc]) =
      coneMap u v hsq₁ ≫ coneMap u' v' hsq₂ := by
  apply Cx.hom_ext
  rw [comp_f, coneMap_f, coneMap_f, coneMap_f]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, comp_f]
  have h1 : coneInclSource f' ≫ coneProjSource f' = 𝟙 (X'.hShift 1).X :=
    coneInclSource_projSource f'
  have h2 : coneInclSource f' ≫ coneProjTarget f' = 0 := coneInclSource_projTarget f'
  have h3 : coneInclTarget f' ≫ coneProjSource f' = 0 := coneInclTarget_projSource f'
  have h4 : coneInclTarget f' ≫ coneProjTarget f' = 𝟙 Y'.X := coneInclTarget_projTarget f'
  simp only [← Category.assoc (coneInclSource f'), ← Category.assoc (coneInclTarget f'),
    h1, h2, h3, h4, Category.id_comp, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]

/-- Naturality of the target inclusion `Y ⟶ cone f` with respect to `coneMap`. -/
theorem coneMap_inclTarget {X X' Y Y' : Cx A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') (hsq : f ≫ v = u ≫ f') :
    coneInclTargetHom f ≫ coneMap u v hsq = v ≫ coneInclTargetHom f' := by
  apply Cx.hom_ext
  rw [comp_f, comp_f, coneMap_f]
  change coneInclTarget f ≫ (coneProjSource f ≫ u.f ≫ coneInclSource f' +
    coneProjTarget f ≫ v.f ≫ coneInclTarget f') = v.f ≫ coneInclTarget f'
  rw [Preadditive.comp_add, ← Category.assoc, coneInclTarget_projSource, Limits.zero_comp,
    zero_add, ← Category.assoc, coneInclTarget_projTarget, Category.id_comp]

/-- Naturality of the shifted-source projection `cone f ⟶ X[1]` with respect to `coneMap`. -/
theorem coneMap_projSource {X X' Y Y' : Cx A} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (u : X ⟶ X') (v : Y ⟶ Y') (hsq : f ≫ v = u ≫ f') :
    coneMap u v hsq ≫ coneProjSourceHom f' = coneProjSourceHom f ≫ hShiftMap u 1 := by
  apply Cx.hom_ext
  rw [comp_f, comp_f, coneMap_f]
  change (coneProjSource f ≫ u.f ≫ coneInclSource f' +
    coneProjTarget f ≫ v.f ≫ coneInclTarget f') ≫ coneProjSource f' =
    coneProjSource f ≫ u.f
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, coneInclSource_projSource,
    Category.comp_id, Category.assoc, Category.assoc, coneInclTarget_projSource,
    Limits.comp_zero, Limits.comp_zero, add_zero]

/-- The mapping cone of any chain isomorphism `e : X ≅ Y` is contractible: its identity
chain map is nullhomotopic via the explicit degree-`-1` contraction
`coneProjTarget e.hom ≫ e.inv.f ≫ coneInclSource e.hom`. -/
theorem cone_of_iso_contractible {X Y : Cx A} (e : X ≅ Y) :
    Homotopic (𝟙 (cone e.hom)) (zeroHom (cone e.hom) (cone e.hom)) := by
  let H : (cone e.hom).X ⟶ (cone e.hom).X :=
    coneProjTarget e.hom ≫ e.inv.f ≫ coneInclSource e.hom
  have hHdeg : IsHomog (cone e.hom).deg (cone e.hom).deg (-1) H := by
    have hinv : IsHomog Y.deg (X.hShift 1).deg (-1) e.inv.f := by
      intro i j hij
      have h := e.inv.deg i j hij
      change X.deg j - 1 = Y.deg i + (-1)
      omega
    exact ((coneProjTarget_deg e.hom).comp (hinv.comp (coneInclSource_deg e.hom))).of_eq
      (by omega)
  refine ⟨⟨H, hHdeg, ?_⟩⟩
  rw [id_f, zeroHom_f, add_zero]
  have hsd : (X.hShift 1).d = -X.d := by simp [hShift]
  have he1 : e.hom.f ≫ e.inv.f = 𝟙 X.X := congrArg Hom.f e.hom_inv_id
  have he2 : e.inv.f ≫ e.hom.f = 𝟙 Y.X := congrArg Hom.f e.inv_hom_id
  have h1 : (cone e.hom).d ≫ H =
      coneProjTarget e.hom ≫ Y.d ≫ e.inv.f ≫ coneInclSource e.hom +
        coneProjSource e.hom ≫ coneInclSource e.hom := by
    have h3 : e.hom.f ≫ e.inv.f ≫ coneInclSource e.hom = coneInclSource e.hom := by
      rw [← Category.assoc, he1, Category.id_comp]
    dsimp only [H]
    rw [← Category.assoc, cone_d_comp_projTarget e.hom, Preadditive.add_comp, Category.assoc,
      Category.assoc, h3]
  have h2 : H ≫ (cone e.hom).d =
      -(coneProjTarget e.hom ≫ Y.d ≫ e.inv.f ≫ coneInclSource e.hom) +
        coneProjTarget e.hom ≫ coneInclTarget e.hom := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, coneInclSource_comp_d e.hom, Preadditive.comp_add,
      Preadditive.comp_add, hsd, Preadditive.neg_comp, Preadditive.comp_neg,
      Preadditive.comp_neg, ← Category.assoc e.inv.f X.d, ← e.inv.comm,
      ← Category.assoc e.inv.f e.hom.f, he2, Category.id_comp, Category.assoc]
  rw [h1, h2]
  symm
  calc
    (coneProjTarget e.hom ≫ Y.d ≫ e.inv.f ≫ coneInclSource e.hom +
        coneProjSource e.hom ≫ coneInclSource e.hom) +
      (-(coneProjTarget e.hom ≫ Y.d ≫ e.inv.f ≫ coneInclSource e.hom) +
        coneProjTarget e.hom ≫ coneInclTarget e.hom)
      = coneProjSource e.hom ≫ coneInclSource e.hom +
          coneProjTarget e.hom ≫ coneInclTarget e.hom := by abel
    _ = 𝟙 (cone e.hom).X := cone_split e.hom

/-- Full biproduct orthogonality system for the four mapping-cone block maps. -/
theorem cone_biproduct_laws {X Y : Cx A} (f : X ⟶ Y) :
    coneInclSource f ≫ coneProjSource f = 𝟙 (X.hShift 1).X ∧
      coneInclTarget f ≫ coneProjTarget f = 𝟙 Y.X ∧
      coneInclSource f ≫ coneProjTarget f = 0 ∧
      coneInclTarget f ≫ coneProjSource f = 0 ∧
      coneProjSource f ≫ coneInclSource f + coneProjTarget f ≫ coneInclTarget f =
        𝟙 (cone f).X :=
  ⟨coneInclSource_projSource f, coneInclTarget_projTarget f,
    coneInclSource_projTarget f, coneInclTarget_projSource f, cone_split f⟩

end ShiftsAndCones

section ShiftDG

variable {k : Type} {A : Type*} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

/-- Shifting both endpoints of a matrix complex leaves `matrixSign` unchanged. -/
theorem hShift_matrixSign (K L : Cx A) (n : ℤ) (f : K.X ⟶ L.X) :
    matrixSign (k := k) (K.hShift n) (L.hShift n) f = matrixSign (k := k) K L f := by
  ext i j
  change (Int.negOnePow ((L.deg j - n) - (K.deg i - n)) : ℤ) • f i j =
    (Int.negOnePow (L.deg j - K.deg i) : ℤ) • f i j
  rw [sub_sub_sub_cancel_right]

/-- Shifting both endpoints scales `homDifferential` by `(-1)^n`. -/
theorem hShift_homDifferential (K L : Cx A) (n : ℤ) (f : K.X ⟶ L.X) :
    homDifferential (k := k) (K.hShift n) (L.hShift n) f =
      (Int.negOnePow n : ℤ) • homDifferential (k := k) K L f := by
  rw [homDifferential_apply, homDifferential_apply, hShift_matrixSign]
  change f ≫ ((Int.negOnePow n : ℤ) • L.d) -
      ((Int.negOnePow n : ℤ) • K.d) ≫ matrixSign (k := k) K L f =
    (Int.negOnePow n : ℤ) • (f ≫ L.d - K.d ≫ matrixSign (k := k) K L f)
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_sub]

end ShiftDG

section NaturalTransformations

variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]

/-- The diagonal matrix of the identity natural transformation is the identity matrix. -/
theorem natTransMatrix_id (F : A ⥤ B) [F.Additive] (M : Mat_ A) :
    natTransMatrix (𝟙 F) M = 𝟙 (F.mapMat_.obj M) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp only [natTransMatrix, dite_true, eqToHom_refl, F.map_id, Category.comp_id,
      Mat_.id_apply_self]
    rfl
  · simp [natTransMatrix, Mat_.id_apply_of_ne _ _ _ h, h]

/-- Vertical composition of natural transformations multiplies their diagonal matrices. -/
theorem natTransMatrix_vcomp {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
    (η : F ⟶ G) (θ : G ⟶ H) (M : Mat_ A) :
    natTransMatrix (η ≫ θ) M = natTransMatrix η M ≫ natTransMatrix θ M := by
  classical
  refine Mat_.hom_ext _ _ fun (i j : M.ι) => ?_
  change natTransMatrix (η ≫ θ) M i j =
    ∑ b : M.ι, natTransMatrix η M i b ≫ natTransMatrix θ M b j
  symm
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [natTransMatrix]
    · simp [natTransMatrix, h]
  · intro b _ hb
    simp [natTransMatrix, hb.symm]
  · simp

/-- `mapNatTrans` preserves the identity natural transformation. -/
theorem mapNatTrans_id (F : A ⥤ B) [F.Additive] :
    mapNatTrans (𝟙 F) = 𝟙 (Cx.map F) := by
  apply NatTrans.ext
  funext K
  exact Cx.hom_ext (natTransMatrix_id F K.X)

/-- `mapNatTrans` preserves vertical composition of natural transformations. -/
theorem mapNatTrans_vcomp {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]
    (η : F ⟶ G) (θ : G ⟶ H) :
    mapNatTrans (η ≫ θ) = mapNatTrans η ≫ mapNatTrans θ := by
  apply NatTrans.ext
  funext K
  exact Cx.hom_ext (natTransMatrix_vcomp η θ K.X)

/-- Natural transformations respect chain homotopies between mapped complexes. -/
theorem mapNatTrans_homotopic {F G : A ⥤ B} [F.Additive] [G.Additive]
    (η : F ⟶ G) {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopic φ ψ) :
    Homotopic ((Cx.map F).map φ ≫ (mapNatTrans η).app L)
      ((mapNatTrans η).app K ≫ (Cx.map G).map ψ) := by
  rw [(mapNatTrans η).naturality φ]
  exact (h.map G).comp_right ((mapNatTrans η).app K)

/-- An additive functor strictly commutes with homological shifts on complexes. -/
theorem map_hShift_eq {A B : Type*} [Category.{0} A] [Category.{0} B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] (K : Cx A) (n : ℤ) :
    (Cx.map F).obj (K.hShift n) = ((Cx.map F).obj K).hShift n := by
  cases K with
  | mk X deg d d_deg d_comp_d =>
    dsimp only [Cx.map, hShift]
    congr 1
    ext i j
    exact F.map_zsmul

/-- An additive functor preserves mapping cones up to an explicit chain isomorphism
constructed purely from the mapping-cone block maps. -/
def mapConeIso {A B : Type*} [Category.{0} A] [Category.{0} B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive]
    {X Y : Cx A} (f : X ⟶ Y) :
    (Cx.map F).obj (cone f) ≅ cone ((Cx.map F).map f) := by
  let fF := (Cx.map F).map f
  let homM : ((Cx.map F).obj (cone f)).X ⟶ (cone fF).X :=
    F.mapMat_.map (coneProjSource f) ≫ coneInclSource fF +
      F.mapMat_.map (coneProjTarget f) ≫ coneInclTarget fF
  let invM : (cone fF).X ⟶ ((Cx.map F).obj (cone f)).X :=
    coneProjSource fF ≫ F.mapMat_.map (coneInclSource f) +
      coneProjTarget fF ≫ F.mapMat_.map (coneInclTarget f)
  have hShiftD : F.mapMat_.map (X.hShift 1).d = (((Cx.map F).obj X).hShift 1).d := by
    ext a b
    exact F.map_zsmul
  have hhom_deg : IsHomog ((Cx.map F).obj (cone f)).deg (cone fF).deg 0 homM :=
    (((isHomog_map F (coneProjSource_deg f)).comp (coneInclSource_deg fF)).of_eq (add_zero 0)).add
      (((isHomog_map F (coneProjTarget_deg f)).comp (coneInclTarget_deg fF)).of_eq (add_zero 0))
  have hinv_deg : IsHomog (cone fF).deg ((Cx.map F).obj (cone f)).deg 0 invM :=
    (((coneProjSource_deg fF).comp (isHomog_map F (coneInclSource_deg f))).of_eq (add_zero 0)).add
      (((coneProjTarget_deg fF).comp (isHomog_map F (coneInclTarget_deg f))).of_eq (add_zero 0))
  have hhom_inv : homM ≫ invM = 𝟙 ((Cx.map F).obj (cone f)).X := by
    dsimp only [homM, invM]
    have h1 : coneInclSource fF ≫ coneProjSource fF ≫ F.mapMat_.map (coneInclSource f) =
        F.mapMat_.map (coneInclSource f) := by
      rw [← Category.assoc, coneInclSource_projSource, Category.id_comp]
    have h2 : coneInclSource fF ≫ coneProjTarget fF ≫ F.mapMat_.map (coneInclTarget f) = 0 := by
      rw [← Category.assoc, coneInclSource_projTarget, Limits.zero_comp]
    have h3 : coneInclTarget fF ≫ coneProjSource fF ≫ F.mapMat_.map (coneInclSource f) = 0 := by
      rw [← Category.assoc, coneInclTarget_projSource, Limits.zero_comp]
    have h4 : coneInclTarget fF ≫ coneProjTarget fF ≫ F.mapMat_.map (coneInclTarget f) =
        F.mapMat_.map (coneInclTarget f) := by
      rw [← Category.assoc, coneInclTarget_projTarget, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add]
    rw [← F.mapMat_.map_comp, ← F.mapMat_.map_comp, ← mapMat_map_add, cone_split f,
      F.mapMat_.map_id]
    rfl
  have hinv_hom : invM ≫ homM = 𝟙 (cone fF).X := by
    dsimp only [homM, invM]
    have h1 : F.mapMat_.map (coneInclSource f) ≫ F.mapMat_.map (coneProjSource f) ≫
        coneInclSource fF = coneInclSource fF := by
      rw [← Category.assoc, ← F.mapMat_.map_comp, coneInclSource_projSource,
        F.mapMat_.map_id, Category.id_comp]
    have h2 : F.mapMat_.map (coneInclSource f) ≫ F.mapMat_.map (coneProjTarget f) ≫
        coneInclTarget fF = 0 := by
      rw [← Category.assoc, ← F.mapMat_.map_comp, coneInclSource_projTarget,
        mapMat_map_zero, Limits.zero_comp]
    have h3 : F.mapMat_.map (coneInclTarget f) ≫ F.mapMat_.map (coneProjSource f) ≫
        coneInclSource fF = 0 := by
      rw [← Category.assoc, ← F.mapMat_.map_comp, coneInclTarget_projSource,
        mapMat_map_zero, Limits.zero_comp]
    have h4 : F.mapMat_.map (coneInclTarget f) ≫ F.mapMat_.map (coneProjTarget f) ≫
        coneInclTarget fF = coneInclTarget fF := by
      rw [← Category.assoc, ← F.mapMat_.map_comp, coneInclTarget_projTarget,
        F.mapMat_.map_id, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add, cone_split fF]
  have hhom_comm : ((Cx.map F).obj (cone f)).d ≫ homM = homM ≫ (cone fF).d := by
    dsimp only [homM]
    change F.mapMat_.map (cone f).d ≫ _ = _
    have hL1 : F.mapMat_.map (cone f).d ≫ F.mapMat_.map (coneProjSource f) =
        F.mapMat_.map (coneProjSource f) ≫ (((Cx.map F).obj X).hShift 1).d := by
      rw [← F.mapMat_.map_comp, coneProjSource_comm f, F.mapMat_.map_comp, hShiftD]
    have hL2 : F.mapMat_.map (cone f).d ≫ F.mapMat_.map (coneProjTarget f) =
        F.mapMat_.map (coneProjTarget f) ≫ F.mapMat_.map Y.d +
          F.mapMat_.map (coneProjSource f) ≫ F.mapMat_.map f.f := by
      rw [← F.mapMat_.map_comp, cone_d_comp_projTarget f, mapMat_map_add,
        F.mapMat_.map_comp, F.mapMat_.map_comp]
    rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, hL1, ← Category.assoc, hL2,
      Preadditive.add_comp]
    simp only [Category.assoc]
    rw [coneInclSource_comp_d fF, ← coneInclTarget_comm fF, Preadditive.comp_add]
    dsimp only [fF, Cx.map]
    abel
  have hinv_comm : (cone fF).d ≫ invM = invM ≫ ((Cx.map F).obj (cone f)).d := by
    have h1 := congrArg (fun g => invM ≫ g ≫ invM) hhom_comm
    simpa only [Category.assoc, hhom_inv, Category.comp_id,
      ← Category.assoc invM homM, hinv_hom, Category.id_comp] using h1.symm
  exact
    { hom := ⟨homM, hhom_deg, hhom_comm⟩
      inv := ⟨invM, hinv_deg, hinv_comm⟩
      hom_inv_id := Cx.hom_ext hhom_inv
      inv_hom_id := Cx.hom_ext hinv_hom }

end NaturalTransformations

section NaturalDG

variable {k : Type} {A B : Type*} [CommRing k]
  [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]
  {F G : A ⥤ B} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

omit [Linear k A] [F.Linear k] [G.Linear k] in
/-- The diagonal matrix of a natural transformation is a degree-zero cocycle in `homComplex₀`. -/
theorem natTransMatrix_closed (η : F ⟶ G) (K : Cx A) :
    homDifferential (k := k) ((Cx.map F).obj K) ((Cx.map G).obj K) (natTransMatrix η K.X) = 0 :=
  (homDifferential_zero_iff (k := k) (K := (Cx.map F).obj K) (L := (Cx.map G).obj K)
    (natTransMatrix η K.X) (natTransMatrix_deg η K.X K.deg)).2 (natTransMatrix_naturality η K.d)

/-- Diagonal natural transformations strictly intertwine `homDifferential` on arbitrary matrices. -/
theorem natTransMatrix_homDifferential_naturality (η : F ⟶ G) (K L : Cx A) (f : K.X ⟶ L.X) :
    homDifferential (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L) (F.mapMat_.map f) ≫
        natTransMatrix η L.X =
      natTransMatrix η K.X ≫
        homDifferential (k := k) ((Cx.map G).obj K) ((Cx.map G).obj L) (G.mapMat_.map f) := by
  change homDifferential (k := k) ((Cx.map F).obj K) ((Cx.map F).obj L)
        (matrixMap (k := k) F K L f) ≫ natTransMatrix η L.X =
      natTransMatrix η K.X ≫
        homDifferential (k := k) ((Cx.map G).obj K) ((Cx.map G).obj L)
          (matrixMap (k := k) G K L f)
  rw [← matrixMap_differential (k := k) F K L f, ← matrixMap_differential (k := k) G K L f]
  exact natTransMatrix_naturality η (homDifferential (k := k) K L f)

end NaturalDG

section AdjunctionBridge

universe uAdj

variable {k : Type} {A B : Type uAdj} [CommRing k]
  [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B]
  {I J : Type} (K : I → Cx A) (L : J → Cx B)
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  (adj : F ⊣ G)

/-- Off-diagonal entries of the normalized counit vanish (derived purely from
`counit_natural` on matrix units). -/
theorem normalizedAdjunction₀_counit_offdiag (y : AdjunctionOn.RightInput I J)
    (b j : (AdjunctionOn.realizeRight K L F G y).X.ι) (hbj : b ≠ j) :
    (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y b j = 0 := by
  classical
  let Y := AdjunctionOn.realizeRight K L F G y
  let eb : Y.X ⟶ Y.X := matrixUnit Y Y b b (𝟙 (Y.X.X b))
  have hnat := (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit_natural y y eb
  have hcomp := congrFun (congrFun hnat b) j
  have hlhs : ((AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y ≫ eb) b j = 0 := by
    change (∑ t : Y.X.ι,
      (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y b t ≫ eb t j) = 0
    refine Finset.sum_eq_zero fun t _ => ?_
    have heb : eb t j = 0 := by
      change (Pi.single b (Pi.single b (𝟙 (Y.X.X b))) : ∀ a c, Y.X.X a ⟶ Y.X.X c) t j = 0
      by_cases ht : t = b
      · subst ht
        simp [hbj.symm]
      · simp [ht]
    rw [heb, Limits.comp_zero]
  have hrhs :
      (F.mapMat_.map (G.mapMat_.map eb) ≫
        (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y) b j =
      (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y b j := by
    change (∑ t : Y.X.ι, F.map (G.map (eb b t)) ≫
      (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y t j) = _
    rw [Finset.sum_eq_single b]
    · have heb : eb b b = 𝟙 (Y.X.X b) := by
        change (Pi.single b (Pi.single b (𝟙 (Y.X.X b))) : ∀ a c, Y.X.X a ⟶ Y.X.X c) b b = _
        simp
      rw [heb, G.map_id, F.map_id, Category.id_comp]
    · intro t _ ht
      have heb : eb b t = 0 := by
        change (Pi.single b (Pi.single b (𝟙 (Y.X.X b))) : ∀ a c, Y.X.X a ⟶ Y.X.X c) b t = 0
        simp [ht]
      rw [heb, G.map_zero, F.map_zero, Limits.zero_comp]
    · simp
  have heq :
      ((AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y ≫ eb) b j =
      (F.mapMat_.map (G.mapMat_.map eb) ≫
        (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y) b j := by
    rw [dgCatOn₀_comp_apply, dgCatOn₀_comp_apply] at hnat
    exact congrFun (congrFun hnat b) j
  rw [hlhs, hrhs] at heq
  exact heq.symm

/-- Entrywise formula for the inverse mate (`unmate`) of `normalizedAdjunction₀`,
complementing `AdjunctionOn.normalizedAdjunction₀_mate_entry`. -/
theorem normalizedAdjunction₀_unmate_entry (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    (g : (AdjunctionOn.realizeLeft K L F G x).X ⟶
      ((Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)).X)
    (i : (AdjunctionOn.realizeLeft K L F G x).X.ι)
    (j : (AdjunctionOn.realizeRight K L F G y).X.ι) :
    ((AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).unmate x y).f g i j =
      F.map (g i j) ≫ adj.counit.app ((AdjunctionOn.realizeRight K L F G y).X.X j) := by
  rw [NormalizedAdjunction.unmate_apply]
  change (∑ b : (AdjunctionOn.realizeRight K L F G y).X.ι,
    F.map (g i b) ≫ (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).counit y b j) = _
  rw [Finset.sum_eq_single j]
  · rw [AdjunctionOn.normalizedAdjunction₀_counit_entry]
  · intro b _ hb
    rw [normalizedAdjunction₀_counit_offdiag (k := k) K L adj y b j hb, Limits.comp_zero]
  · simp

/-- The normalized mate sends chain maps to chain maps. -/
def normalizedAdjunction₀MateHom (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    (φ : (Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x) ⟶
      AdjunctionOn.realizeRight K L F G y) :
    AdjunctionOn.realizeLeft K L F G x ⟶
      (Cx.map G).obj (AdjunctionOn.realizeRight K L F G y) := by
  let m := (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).mate x y
  have hmem : φ.f ∈ ((AdjunctionOn.rightCategory (k := k) K L F G).Hom
      ((AdjunctionOn.leftFunctor (k := k) K L F G).obj x) y).deg 0 0 := φ.deg
  have hdeg : IsHomog (AdjunctionOn.realizeLeft K L F G x).deg
      ((Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)).deg 0 (m.f φ.f) :=
    m.deg_le 0 0 hmem
  refine ⟨m.f φ.f, hdeg, ?_⟩
  apply (homDifferential_zero_iff (k := k) (m.f φ.f) hdeg).1
  have hcomm := m.comm_apply φ.f
  have hclosed : ((AdjunctionOn.rightCategory (k := k) K L F G).Hom
      ((AdjunctionOn.leftFunctor (k := k) K L F G).obj x) y).d φ.f = 0 := φ.closed
  change ((AdjunctionOn.leftCategory (k := k) K L F G).Hom x
      ((AdjunctionOn.rightFunctor (k := k) K L F G).obj y)).d (m.f φ.f) = 0
  rw [← hcomm, hclosed, map_zero]

/-- The normalized inverse mate sends chain maps to chain maps. -/
def normalizedAdjunction₀UnmateHom (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    (ψ : AdjunctionOn.realizeLeft K L F G x ⟶
      (Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)) :
    (Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x) ⟶
      AdjunctionOn.realizeRight K L F G y := by
  let u := (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).unmate x y
  have hmem : ψ.f ∈ ((AdjunctionOn.leftCategory (k := k) K L F G).Hom x
      ((AdjunctionOn.rightFunctor (k := k) K L F G).obj y)).deg 0 0 := ψ.deg
  have hdeg : IsHomog ((Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x)).deg
      (AdjunctionOn.realizeRight K L F G y).deg 0 (u.f ψ.f) :=
    u.deg_le 0 0 hmem
  refine ⟨u.f ψ.f, hdeg, ?_⟩
  apply (homDifferential_zero_iff (k := k) (u.f ψ.f) hdeg).1
  have hcomm := u.comm_apply ψ.f
  have hclosed : ((AdjunctionOn.leftCategory (k := k) K L F G).Hom x
      ((AdjunctionOn.rightFunctor (k := k) K L F G).obj y)).d ψ.f = 0 := ψ.closed
  change ((AdjunctionOn.rightCategory (k := k) K L F G).Hom
      ((AdjunctionOn.leftFunctor (k := k) K L F G).obj x) y).d (u.f ψ.f) = 0
  rw [← hcomm, hclosed, map_zero]

/-- `normalizedAdjunction₀MateHom` and `normalizedAdjunction₀UnmateHom` are strict inverses. -/
theorem normalizedAdjunction₀_unmateHom_mateHom (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    (φ : (Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x) ⟶
      AdjunctionOn.realizeRight K L F G y) :
    normalizedAdjunction₀UnmateHom (k := k) K L adj x y
      (normalizedAdjunction₀MateHom (k := k) K L adj x y φ) = φ :=
  Cx.hom_ext ((AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).unmate_mate x y φ.f)

/-- `normalizedAdjunction₀MateHom` and `normalizedAdjunction₀UnmateHom` are strict inverses
in the other order. -/
theorem normalizedAdjunction₀_mateHom_unmateHom (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    (ψ : AdjunctionOn.realizeLeft K L F G x ⟶
      (Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)) :
    normalizedAdjunction₀MateHom (k := k) K L adj x y
      (normalizedAdjunction₀UnmateHom (k := k) K L adj x y ψ) = ψ :=
  Cx.hom_ext ((AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).mate_unmate x y ψ.f)

/-- The normalized mate preserves chain homotopies. -/
theorem normalizedAdjunction₀_mate_homotopic (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    {φ₁ φ₂ : (Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x) ⟶
      AdjunctionOn.realizeRight K L F G y}
    (h : Homotopic φ₁ φ₂) :
    Homotopic (normalizedAdjunction₀MateHom (k := k) K L adj x y φ₁)
      (normalizedAdjunction₀MateHom (k := k) K L adj x y φ₂) := by
  rw [homotopic_iff_boundary (k := k)] at h ⊢
  obtain ⟨H, hHdeg, hHbdy⟩ := h
  let m := (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).mate x y
  have hmem : H ∈ ((AdjunctionOn.rightCategory (k := k) K L F G).Hom
      ((AdjunctionOn.leftFunctor (k := k) K L F G).obj x) y).deg (-1) 0 := hHdeg
  have hmdeg : m.f H ∈ homPart (k := k) (AdjunctionOn.realizeLeft K L F G x)
      ((Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)) (-1) :=
    m.deg_le (-1) 0 hmem
  refine ⟨m.f H, hmdeg, ?_⟩
  change ((AdjunctionOn.leftCategory (k := k) K L F G).Hom x
      ((AdjunctionOn.rightFunctor (k := k) K L F G).obj y)).d (m.f H) = m.f φ₁.f - m.f φ₂.f
  rw [← m.comm_apply H]
  change m.f (homDifferential (k := k) ((Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x))
      (AdjunctionOn.realizeRight K L F G y) H) = m.f φ₁.f - m.f φ₂.f
  rw [hHbdy, map_sub]

/-- The normalized inverse mate preserves chain homotopies. -/
theorem normalizedAdjunction₀_unmate_homotopic (x : AdjunctionOn.LeftInput I J)
    (y : AdjunctionOn.RightInput I J)
    {ψ₁ ψ₂ : AdjunctionOn.realizeLeft K L F G x ⟶
      (Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)}
    (h : Homotopic ψ₁ ψ₂) :
    Homotopic (normalizedAdjunction₀UnmateHom (k := k) K L adj x y ψ₁)
      (normalizedAdjunction₀UnmateHom (k := k) K L adj x y ψ₂) := by
  rw [homotopic_iff_boundary (k := k)] at h ⊢
  obtain ⟨H, hHdeg, hHbdy⟩ := h
  let u := (AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj).unmate x y
  have hmem : H ∈ ((AdjunctionOn.leftCategory (k := k) K L F G).Hom x
      ((AdjunctionOn.rightFunctor (k := k) K L F G).obj y)).deg (-1) 0 := hHdeg
  have hudeg : u.f H ∈ homPart (k := k) ((Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x))
      (AdjunctionOn.realizeRight K L F G y) (-1) :=
    u.deg_le (-1) 0 hmem
  refine ⟨u.f H, hudeg, ?_⟩
  change ((AdjunctionOn.rightCategory (k := k) K L F G).Hom
      ((AdjunctionOn.leftFunctor (k := k) K L F G).obj x) y).d (u.f H) = u.f ψ₁.f - u.f ψ₂.f
  rw [← u.comm_apply H]
  change u.f (homDifferential (k := k) (AdjunctionOn.realizeLeft K L F G x)
      ((Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)) H) = u.f ψ₁.f - u.f ψ₂.f
  rw [hHbdy, map_sub]

/-- Package 2: Unified shifts, mapping cones, natural transformations, and entrywise
normalized disk adjunctions bridging `CxCone`, `CxAdjunction`, and `CxNatural`
(Paper F l.1248–1255, 1515–1528, 2596–2601). -/
structure ShiftConeAndAdjunctionPackage
    (k : Type) [CommRing k]
    (A B : Type uAdj) [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]
    [Linear k A] [Linear k B]
    {I J : Type} (K : I → Cx A) (L : J → Cx B)
    (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (adj : F ⊣ G) where
  /-- The normalized dg-adjunction on the closure of `K` and `L`. -/
  normAdj : NormalizedAdjunction
    (AdjunctionOn.leftFunctor (k := k) K L F G)
    (AdjunctionOn.rightFunctor (k := k) K L F G)
  /-- Shift functor on complexes over `A`. -/
  shiftFun : ℤ → (Cx A ⥤ Cx A)
  /-- `hShift` identity matrices are closed in both directions. -/
  shift_closed : ∀ (X : Cx A) (n : ℤ),
    homDifferential (k := k) X (X.hShift n) (𝟙 X.X) = 0 ∧
      homDifferential (k := k) (X.hShift n) X (𝟙 X.X) = 0
  /-- Cone inclusion/projection differential laws. -/
  cone_blocks : ∀ {X Y : Cx A} (f : X ⟶ Y),
    homDifferential (k := k) (X.hShift 1) (cone f) (coneInclSource f) = f.f ≫ coneInclTarget f ∧
      homDifferential (k := k) (cone f) Y (coneProjTarget f) = -(coneProjSource f ≫ f.f)
  /-- Exactness and nullhomotopy of the canonical cone sequence `X → Y → cone f → X[1]`. -/
  cone_exact : ∀ {X Y : Cx A} (f : X ⟶ Y),
    coneInclTargetHom f ≫ coneProjSourceHom f = zeroHom Y (X.hShift 1) ∧
      Homotopic (f ≫ coneInclTargetHom f) (zeroHom X (cone f))
  /-- Mapping cones of chain isomorphisms are contractible. -/
  cone_iso_contractible : ∀ {X Y : Cx A} (e : X ≅ Y),
    Homotopic (𝟙 (cone e.hom)) (zeroHom (cone e.hom) (cone e.hom))
  /-- Additive functors preserve mapping cones up to chain isomorphism. -/
  leftPreservesCone : ∀ {X Y : Cx A} (f : X ⟶ Y),
    (Cx.map F).obj (cone f) ≅ cone ((Cx.map F).map f)
  /-- Natural transformations act diagonally in degree `0` and commute with all matrices. -/
  nat_laws : ∀ {H₁ H₂ : A ⥤ B} [H₁.Additive] [H₂.Additive] (η : H₁ ⟶ H₂)
    (X Y : Cx A) (f : X.X ⟶ Y.X),
    IsHomog (M := H₁.mapMat_.obj X.X) (N := H₂.mapMat_.obj X.X) X.deg X.deg 0
      (natTransMatrix η X.X) ∧
    H₁.mapMat_.map f ≫ natTransMatrix η Y.X = natTransMatrix η X.X ≫ H₂.mapMat_.map f
  /-- Entrywise mate formula on all homological degrees. -/
  mate_entry : ∀ (x : AdjunctionOn.LeftInput I J) (y : AdjunctionOn.RightInput I J)
    (f : ((Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x)).X ⟶
      (AdjunctionOn.realizeRight K L F G y).X)
    (i : (AdjunctionOn.realizeLeft K L F G x).X.ι)
    (j : (AdjunctionOn.realizeRight K L F G y).X.ι),
    (normAdj.mate x y).f f i j =
      adj.unit.app ((AdjunctionOn.realizeLeft K L F G x).X.X i) ≫ G.map (f i j)
  /-- Entrywise inverse mate formula on all homological degrees. -/
  unmate_entry : ∀ (x : AdjunctionOn.LeftInput I J) (y : AdjunctionOn.RightInput I J)
    (g : (AdjunctionOn.realizeLeft K L F G x).X ⟶
      ((Cx.map G).obj (AdjunctionOn.realizeRight K L F G y)).X)
    (i : (AdjunctionOn.realizeLeft K L F G x).X.ι)
    (j : (AdjunctionOn.realizeRight K L F G y).X.ι),
    (normAdj.unmate x y).f g i j =
      F.map (g i j) ≫ adj.counit.app ((AdjunctionOn.realizeRight K L F G y).X.X j)
  /-- Mate and unmate preserve chain homotopies in both directions. -/
  adj_homotopic : ∀ (x : AdjunctionOn.LeftInput I J) (y : AdjunctionOn.RightInput I J)
    {φ₁ φ₂ : (Cx.map F).obj (AdjunctionOn.realizeLeft K L F G x) ⟶
      AdjunctionOn.realizeRight K L F G y},
    Homotopic φ₁ φ₂ →
      Homotopic (normalizedAdjunction₀MateHom (k := k) K L adj x y φ₁)
        (normalizedAdjunction₀MateHom (k := k) K L adj x y φ₂)

/-- Constructive assembly of `ShiftConeAndAdjunctionPackage`. -/
def ShiftConeAndAdjunctionPackage.build :
    ShiftConeAndAdjunctionPackage k A B K L F G adj where
  normAdj := AdjunctionOn.normalizedAdjunction₀ (k := k) K L adj
  shiftFun := hShiftFunctor
  shift_closed X n := ⟨hShift_to_d (k := k) X n, hShift_from_d (k := k) X n⟩
  cone_blocks f := ⟨coneInclSource_d (k := k) f, coneProjTarget_d (k := k) f⟩
  cone_exact f :=
    ⟨coneInclTargetHom_comp_projSourceHom f, cone_comp_inclTarget_nullhomotopic f⟩
  cone_iso_contractible := cone_of_iso_contractible
  leftPreservesCone := mapConeIso F
  nat_laws η X _Y f := ⟨natTransMatrix_deg η X.X X.deg, natTransMatrix_naturality η f⟩
  mate_entry := AdjunctionOn.normalizedAdjunction₀_mate_entry (k := k) K L adj
  unmate_entry := normalizedAdjunction₀_unmate_entry (k := k) K L adj
  adj_homotopic x y := normalizedAdjunction₀_mate_homotopic (k := k) K L adj x y

end AdjunctionBridge

/-! ## Section 4: Gaussian Cancellation, Pivot Entries, Coordinate Isos, and Expansion -/

section GaussianAndExpansion

variable {A : Type*} [Category A] [Preadditive A]

/-- Removing an invertible differential entry drops the summand count by exactly `2`. -/
theorem entryPivot_card (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    Fintype.card (entryPivot K s t hst ht e he).complex.X.ι = Fintype.card K.X.ι - 2 :=
  MatIndex.complement_card K.X s t hst

/-- The Gaussian inclusion followed by the Gaussian projection is strictly the identity. -/
theorem entryPivot_inv_comp_hom (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    (entryPivot K s t hst ht e he).homotopyEquiv.inv ≫
        (entryPivot K s t hst ht e he).homotopyEquiv.hom =
      𝟙 (entryPivot K s t hst ht e he).complex :=
  Cx.hom_ext (entryPivot K s t hst ht e he).toGaussianData.inclusion_projection

/-- The Gaussian projection vanishes identically on the cancelled source row `s`. -/
theorem entryPivot_hom_source_row (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f s j = 0 := by
  rw [entryPivot_hom_apply, Mat_.id_apply_of_ne K.X s j.val j.property.1.symm,
    Mat_.id_apply_of_ne K.X s t hst, Limits.zero_comp, sub_zero]

/-- On the cancelled target row `t`, the Gaussian projection equals `-e⁻¹ ≫ d_{s,j}`. -/
theorem entryPivot_hom_target_row (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f t j = -(e.inv ≫ K.d s j.val) := by
  rw [entryPivot_hom_apply, Mat_.id_apply_of_ne K.X t j.val j.property.2.symm,
    Mat_.id_apply_self K.X t, Category.id_comp, zero_sub]

/-- The Gaussian inclusion vanishes identically on the cancelled target column `t`. -/
theorem entryPivot_inv_target_col (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i t = 0 := by
  rw [entryPivot_inv_apply, Mat_.id_apply_of_ne K.X i.val t i.property.2,
    Mat_.id_apply_of_ne K.X s t hst, Limits.comp_zero, Limits.comp_zero, sub_zero]

/-- On the cancelled source column `s`, the Gaussian inclusion equals `-d_{i,t} ≫ e⁻¹`. -/
theorem entryPivot_inv_source_col (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i s = -(K.d i.val t ≫ e.inv) := by
  rw [entryPivot_inv_apply, Mat_.id_apply_of_ne K.X i.val s i.property.1,
    Mat_.id_apply_self K.X s, Category.comp_id, zero_sub]

/-- If a surviving vertex has no arrow into the pivot target `t`, its reduced differential
row is unchanged by Gaussian elimination. -/
theorem entryPivot_d_of_zero_left (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i j : (MatIndex.complement K.X s t).ι) (hz : K.d i.val t = 0) :
    (entryPivot K s t hst ht e he).complex.d i j = K.d i.val j.val := by
  rw [entryPivot_d, hz, Limits.zero_comp, sub_zero]

/-- If the pivot source `s` has no arrow into a surviving vertex `j`, that column of the
reduced differential is unchanged by Gaussian elimination. -/
theorem entryPivot_d_of_zero_right (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i j : (MatIndex.complement K.X s t).ι) (hz : K.d s j.val = 0) :
    (entryPivot K s t hst ht e he).complex.d i j = K.d i.val j.val := by
  rw [entryPivot_d, hz, Limits.comp_zero, Limits.comp_zero, sub_zero]

/-- Iterated reindexing along composed bijections is canonically chain-isomorphic to
single-step reindexing. -/
def reindexCompIso (K : Cx A) {I J : Type} [Fintype I] [Fintype J]
    (e₁ : I ≃ J) (e₂ : J ≃ K.X.ι) :
    Cx.reindex (Cx.reindex K J e₂) I e₁ ≅ Cx.reindex K I (e₁.trans e₂) :=
  Cx.coordinateIso _ _ (Equiv.refl I) (fun _ => Iso.refl _) (fun _ => rfl)
    (fun _ _ => by simp only [Cx.reindex, Equiv.refl_apply, Iso.refl_hom,
      Category.comp_id, Category.id_comp, Equiv.trans_apply])

/-- Transporting an indexed Gaussian cancellation across any chain isomorphism `e₀ : K ≅ L`. -/
def isoEntryPivotHEquiv {K L : Cx A} (e₀ : K ≅ L)
    (s t : L.X.ι) (hst : s ≠ t) (ht : L.deg t = L.deg s + 1)
    (e : L.X.X s ≅ L.X.X t) (he : L.d s t = e.hom) :
    HEquiv K (entryPivot L s t hst ht e he).complex :=
  (HEquiv.ofIso e₀).trans (entryPivot L s t hst ht e he).homotopyEquiv

/-- Gaussian elimination followed by canonical reindexing to `Fin (card - 2)`. -/
def entryPivotFinReindexHEquiv (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    HEquiv K (Cx.reindex (entryPivot K s t hst ht e he).complex
      (Fin (Fintype.card K.X.ι - 2))
      ((Fintype.equivFin (entryPivot K s t hst ht e he).complex.X.ι).trans
        (finCongr (entryPivot_card K s t hst ht e he))).symm) :=
  (entryPivot K s t hst ht e he).homotopyEquiv.trans
    (HEquiv.ofIso (Cx.reindexIso _ _ _).symm)

/-- Total summand count of an expanded complex. -/
theorem expand_card (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) :
    Fintype.card (expand K Y e).X.ι = ∑ i : K.X.ι, Fintype.card (Y i).ι :=
  Fintype.card_sigma

/-- Whole-complex vertex expansion followed immediately by Gaussian elimination of an
invertible expanded differential entry `(p, q)` (the deloop-and-cancel move). -/
def expandThenCancelHEquiv (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
    (p q : (expandedX K Y).ι) (hpq : p ≠ q)
    (hq : (expand K Y e).deg q = (expand K Y e).deg p + 1)
    (ep : (expand K Y e).X.X p ≅ (expand K Y e).X.X q)
    (hep : (expand K Y e).d p q = ep.hom) :
    HEquiv K (entryPivot (expand K Y e) p q hpq hq ep hep).complex :=
  isoEntryPivotHEquiv (expandIso K Y e) p q hpq hq ep hep

/-- Summand count after expanding all vertices and cancelling one pivot pair. -/
theorem expandThenCancel_card (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
    (p q : (expandedX K Y).ι) (hpq : p ≠ q)
    (hq : (expand K Y e).deg q = (expand K Y e).deg p + 1)
    (ep : (expand K Y e).X.X p ≅ (expand K Y e).X.X q)
    (hep : (expand K Y e).d p q = ep.hom) :
    Fintype.card (entryPivot (expand K Y e) p q hpq hq ep hep).complex.X.ι =
      (∑ i : K.X.ι, Fintype.card (Y i).ι) - 2 := by
  rw [entryPivot_card, expand_card]

/-- Explicit Schur-complement differential of the expand-then-cancel complex in terms of the
original differential `K.d` and the vertex expansion isomorphisms `e`. -/
theorem expandThenCancel_d (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
    (p q : (expandedX K Y).ι) (hpq : p ≠ q)
    (hq : (expand K Y e).deg q = (expand K Y e).deg p + 1)
    (ep : (expand K Y e).X.X p ≅ (expand K Y e).X.X q)
    (hep : (expand K Y e).d p q = ep.hom)
    (a b : (MatIndex.complement (expand K Y e).X p q).ι) :
    (entryPivot (expand K Y e) p q hpq hq ep hep).complex.d a b =
      (e a.val.1).inv a.val.2 PUnit.unit ≫ K.d a.val.1 b.val.1 ≫
        (e b.val.1).hom PUnit.unit b.val.2 -
      ((e a.val.1).inv a.val.2 PUnit.unit ≫ K.d a.val.1 q.1 ≫ (e q.1).hom PUnit.unit q.2) ≫
        ep.inv ≫
      ((e p.1).inv p.2 PUnit.unit ≫ K.d p.1 b.val.1 ≫ (e b.val.1).hom PUnit.unit b.val.2) := by
  rw [entryPivot_d, expand_d_apply, expand_d_apply, expand_d_apply]

/-- If the original complex had no differential edge `(a.1, b.1)` and no path through the
pivot `(a.1, q.1)` or `(p.1, b.1)`, the expand-then-cancel differential entry vanishes. -/
theorem expandThenCancel_d_of_disconnected (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
    (p q : (expandedX K Y).ι) (hpq : p ≠ q)
    (hq : (expand K Y e).deg q = (expand K Y e).deg p + 1)
    (ep : (expand K Y e).X.X p ≅ (expand K Y e).X.X q)
    (hep : (expand K Y e).d p q = ep.hom)
    (a b : (MatIndex.complement (expand K Y e).X p q).ι)
    (hab : K.d a.val.1 b.val.1 = 0)
    (hpivot : K.d a.val.1 q.1 = 0 ∨ K.d p.1 b.val.1 = 0) :
    (entryPivot (expand K Y e) p q hpq hq ep hep).complex.d a b = 0 := by
  rw [entryPivot_d, expand_d_eq_zero K Y e a.val b.val hab]
  rcases hpivot with haq | hpb
  · rw [expand_d_eq_zero K Y e a.val q haq, Limits.zero_comp, sub_zero]
  · rw [expand_d_eq_zero K Y e p b.val hpb, Limits.comp_zero, Limits.comp_zero, sub_zero]

end GaussianAndExpansion

section GaussianDG

variable {k : Type} {A : Type*} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

/-- The negative inverse-pivot endomorphism is an explicit dg-boundary in `homComplex₀`
witnessing `hom ≫ inv ≃ 𝟙 K`. -/
theorem entryPivot_contraction_boundary (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    homDifferential (k := k) K K (-(entryPivot K s t hst ht e he).inverseEnd) =
      (entryPivot K s t hst ht e he).homotopyEquiv.hom.f ≫
          (entryPivot K s t hst ht e he).homotopyEquiv.inv.f -
        𝟙 K.X := by
  let P := entryPivot K s t hst ht e he
  rw [homDifferential_apply_of_homog P.inverseEnd_deg.neg]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, Preadditive.neg_comp, Preadditive.comp_neg, sub_neg_eq_add]
  have hres : P.homotopyEquiv.hom.f ≫ P.homotopyEquiv.inv.f +
      K.d ≫ P.inverseEnd + P.inverseEnd ≫ K.d = 𝟙 K.X :=
    P.toGaussianData.projection_inclusion
  calc
    -(P.inverseEnd ≫ K.d) + -(K.d ≫ P.inverseEnd)
      = P.homotopyEquiv.hom.f ≫ P.homotopyEquiv.inv.f -
          (P.homotopyEquiv.hom.f ≫ P.homotopyEquiv.inv.f +
            K.d ≫ P.inverseEnd + P.inverseEnd ≫ K.d) := by abel
    _ = P.homotopyEquiv.hom.f ≫ P.homotopyEquiv.inv.f - 𝟙 K.X := by rw [hres]

/-- Package 3: Unified Gaussian pivot cancellation, explicit survivor/diagonal/pivot matrix
entries, dg-boundary contraction, coordinate reindexing, and vertex expansion bridging
`CxCancel`, `CxCancelEntries`, `CxCoordinateIso`, and `CxExpand` (Paper F l.1272–1283). -/
structure GaussianCancellationPivotPackage
    (k : Type) [CommRing k]
    (A : Type*) [Category.{0} A] [Preadditive A] [Linear k A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) where
  /-- The split pivot data for `(s, t)`. -/
  pivot : SplitPivot K
  /-- Exact homotopy equivalence from `K` to the reduced complex. -/
  hequiv : HEquiv K pivot.complex
  /-- Reindexed homotopy equivalence onto a `Fin (card - 2)` complex. -/
  finReindexHEquiv : HEquiv K
    (Cx.reindex (entryPivot K s t hst ht e he).complex
      (Fin (Fintype.card K.X.ι - 2))
      ((Fintype.equivFin (entryPivot K s t hst ht e he).complex.X.ι).trans
        (finCongr (entryPivot_card K s t hst ht e he))).symm)
  /-- Summand cardinality drops by `2`. -/
  card_drop : Fintype.card (entryPivot K s t hst ht e he).complex.X.ι = Fintype.card K.X.ι - 2
  /-- Entrywise Schur-complement differential formula. -/
  schur_d : ∀ i j : (MatIndex.complement K.X s t).ι,
    (entryPivot K s t hst ht e he).complex.d i j =
      K.d i.val j.val - K.d i.val t ≫ e.inv ≫ K.d s j.val
  /-- Retained survivor rows/columns of both Gaussian maps are the raw identity. -/
  survivor_entries : ∀ i j : (MatIndex.complement K.X s t).ι,
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f i.val j =
        (𝟙 (MatIndex.complement K.X s t) : _ ⟶ _) i j ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i j.val =
        (𝟙 (MatIndex.complement K.X s t) : _ ⟶ _) i j
  /-- Diagonal identity on every retained summand. -/
  diagonal_id : ∀ i : (MatIndex.complement K.X s t).ι,
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f i.val i =
        𝟙 ((MatIndex.complement K.X s t).X i) ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i i.val =
        𝟙 ((MatIndex.complement K.X s t).X i)
  /-- Cancelled row/column boundary formulas. -/
  pivot_rows_cols : ∀ i : (MatIndex.complement K.X s t).ι,
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f s i = 0 ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.hom.f t i = -(e.inv ≫ K.d s i.val) ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i t = 0 ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i s = -(K.d i.val t ≫ e.inv)
  /-- Explicit dg-boundary contraction in `homComplex₀`. -/
  dg_contraction :
    homDifferential (k := k) K K (-(entryPivot K s t hst ht e he).inverseEnd) =
      (entryPivot K s t hst ht e he).homotopyEquiv.hom.f ≫
          (entryPivot K s t hst ht e he).homotopyEquiv.inv.f -
        𝟙 K.X
  /-- Reindexing preserves the square-zero equation on every finite index bijection. -/
  reindex_sq_zero : ∀ (I : Type) [Fintype I] (σ : I ≃ K.X.ι) (i j : I),
    (∑ r : I, K.d (σ i) (σ r) ≫ K.d (σ r) (σ j)) = 0
  /-- Whole-complex vertex expansion is a chain isomorphism preserving zero edges. -/
  expand_laws : ∀ (Y : K.X.ι → Mat_ A) (ev : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i),
    Nonempty (K ≅ expand K Y ev) ∧
      ∀ (p q : (expandedX K Y).ι), K.d p.1 q.1 = 0 → (expand K Y ev).d p q = 0

/-- Constructive assembly of `GaussianCancellationPivotPackage`. -/
def GaussianCancellationPivotPackage.build
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    GaussianCancellationPivotPackage k A K s t hst ht e he where
  pivot := entryPivot K s t hst ht e he
  hequiv := (entryPivot K s t hst ht e he).homotopyEquiv
  finReindexHEquiv := entryPivotFinReindexHEquiv K s t hst ht e he
  card_drop := entryPivot_card K s t hst ht e he
  schur_d := entryPivot_d K s t hst ht e he
  survivor_entries i j :=
    ⟨entryPivot_hom_survivor K s t hst ht e he i j,
      entryPivot_inv_survivor K s t hst ht e he i j⟩
  diagonal_id := entryPivot_diagonal K s t hst ht e he
  pivot_rows_cols i :=
    ⟨entryPivot_hom_source_row K s t hst ht e he i,
      entryPivot_hom_target_row K s t hst ht e he i,
      entryPivot_inv_target_col K s t hst ht e he i,
      entryPivot_inv_source_col K s t hst ht e he i⟩
  dg_contraction := entryPivot_contraction_boundary (k := k) K s t hst ht e he
  reindex_sq_zero I _ σ i j := Cx.reindex_square_zero K I σ i j
  expand_laws Y ev := ⟨⟨expandIso K Y ev⟩, fun p q h0 => expand_d_eq_zero K Y ev p q h0⟩

end GaussianDG

/-! ## Section 5: Bifunctorial Tensor Products, Koszul DG-Maps, and Homotopy Compatibility -/

section TensorBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D] (T : Pairing A B D)

/-- Right negation of matrix pairings via `Pairing.mapRightHom`. -/
theorem matMap_neg_right {M M' : Mat_ A} {N N' : Mat_ B} (f : M ⟶ M') (g : N ⟶ N') :
    T.matMap f (-g) = -T.matMap f g := by
  ext p q
  exact T.map_neg_right _ _

/-- Left subtraction of matrix pairings. -/
theorem matMap_sub_left {M M' : Mat_ A} {N N' : Mat_ B} (f f' : M ⟶ M') (g : N ⟶ N') :
    T.matMap (f - f') g = T.matMap f g - T.matMap f' g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, T.matMap_add_left, T.matMap_neg_left]

/-- Right subtraction of matrix pairings. -/
theorem matMap_sub_right {M M' : Mat_ A} {N N' : Mat_ B} (f : M ⟶ M') (g g' : N ⟶ N') :
    T.matMap f (g - g') = T.matMap f g - T.matMap f g' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, T.matMap_add_right, matMap_neg_right]

/-- Left `ℤ`-scalar multiplication of matrix pairings via `Pairing.mapLeftHom`. -/
theorem matMap_zsmul_left {M M' : Mat_ A} {N N' : Mat_ B} (n : ℤ) (f : M ⟶ M') (g : N ⟶ N') :
    T.matMap (n • f) g = n • T.matMap f g := by
  ext p q
  exact map_zsmul (T.mapLeftHom (g p.2 q.2)) n (f p.1 q.1)

/-- Right `ℤ`-scalar multiplication of matrix pairings via `Pairing.mapRightHom`. -/
theorem matMap_zsmul_right {M M' : Mat_ A} {N N' : Mat_ B} (n : ℤ) (f : M ⟶ M') (g : N ⟶ N') :
    T.matMap f (n • g) = n • T.matMap f g := by
  ext p q
  exact map_zsmul (T.mapRightHom (f p.1 q.1)) n (g p.2 q.2)

/-- Fixing the right factor `L` gives an explicit functor `Cx A ⥤ Cx D`. -/
def tensorLeftFunctor (L : Cx B) : Cx A ⥤ Cx D where
  obj K := T.tensor K L
  map φ := T.tensorMap φ (𝟙 L)
  map_id K := T.tensorMap_id K L
  map_comp φ φ' := by rw [← T.tensorMap_comp φ φ' (𝟙 L) (𝟙 L), Category.id_comp]

/-- Fixing the left factor `K` gives an explicit functor `Cx B ⥤ Cx D`. -/
def tensorRightFunctor (K : Cx A) : Cx B ⥤ Cx D where
  obj L := T.tensor K L
  map ψ := T.tensorMap (𝟙 K) ψ
  map_id L := T.tensorMap_id K L
  map_comp ψ ψ' := by rw [← T.tensorMap_comp (𝟙 K) (𝟙 K) ψ ψ', Category.id_comp]

/-- Tensor product of two chain isomorphisms is a chain isomorphism. -/
def tensorIso {K K' : Cx A} {L L' : Cx B} (e₁ : K ≅ K') (e₂ : L ≅ L') :
    T.tensor K L ≅ T.tensor K' L' where
  hom := T.tensorMap e₁.hom e₂.hom
  inv := T.tensorMap e₁.inv e₂.inv
  hom_inv_id := by rw [← T.tensorMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, T.tensorMap_id]
  inv_hom_id := by rw [← T.tensorMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, T.tensorMap_id]

/-- Simultaneous two-variable homotopy preservation for `Pairing.tensorMap`. -/
theorem tensorMap_homotopic_both {K K' : Cx A} {L L' : Cx B}
    {φ φ' : K ⟶ K'} {ψ ψ' : L ⟶ L'}
    (hφ : Homotopic φ φ') (hψ : Homotopic ψ ψ') :
    Homotopic (T.tensorMap φ ψ) (T.tensorMap φ' ψ') :=
  (T.tensorMap_homotopic_left hφ ψ).trans (T.tensorMap_homotopic_right φ' hψ)

/-- Summand count of a tensor product of finite complexes. -/
theorem tensor_card (K : Cx A) (L : Cx B) :
    Fintype.card (T.tensor K L).X.ι = Fintype.card K.X.ι * Fintype.card L.X.ι :=
  Fintype.card_prod _ _

/-- Local Gaussian cancellation inside the left tensor factor. -/
def tensorEntryPivotLeftHEquiv (K : Cx A) (L : Cx B) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    HEquiv (T.tensor K L) (T.tensor (entryPivot K s t hst ht e he).complex L) :=
  T.tensorHEquiv (entryPivot K s t hst ht e he).homotopyEquiv (HEquiv.refl L)

/-- Local Gaussian cancellation inside the right tensor factor. -/
def tensorEntryPivotRightHEquiv (K : Cx A) (L : Cx B) (s t : L.X.ι) (hst : s ≠ t)
    (ht : L.deg t = L.deg s + 1) (e : L.X.X s ≅ L.X.X t) (he : L.d s t = e.hom) :
    HEquiv (T.tensor K L) (T.tensor K (entryPivot L s t hst ht e he).complex) :=
  T.tensorHEquiv (HEquiv.refl K) (entryPivot L s t hst ht e he).homotopyEquiv

/-- Natural transformation naturality inside the left tensor factor. -/
theorem tensorMap_natTrans_left {C : Type*} [Category C] [Preadditive C]
    {F G : C ⥤ A} [F.Additive] [G.Additive] (η : F ⟶ G)
    {K K' : Cx C} {L L' : Cx B} (φ : K ⟶ K') (ψ : L ⟶ L') :
    T.tensorMap ((Cx.map F).map φ) ψ ≫ T.tensorMap ((mapNatTrans η).app K') (𝟙 L') =
      T.tensorMap ((mapNatTrans η).app K) (𝟙 L) ≫ T.tensorMap ((Cx.map G).map φ) ψ := by
  rw [← T.tensorMap_comp, ← T.tensorMap_comp, Category.comp_id, Category.id_comp,
    (mapNatTrans η).naturality φ]

/-- Natural transformation naturality inside the right tensor factor. -/
theorem tensorMap_natTrans_right {C : Type*} [Category C] [Preadditive C]
    {F G : C ⥤ B} [F.Additive] [G.Additive] (η : F ⟶ G)
    {K K' : Cx A} {L L' : Cx C} (φ : K ⟶ K') (ψ : L ⟶ L') :
    T.tensorMap φ ((Cx.map F).map ψ) ≫ T.tensorMap (𝟙 K') ((mapNatTrans η).app L') =
      T.tensorMap (𝟙 K) ((mapNatTrans η).app L) ≫ T.tensorMap φ ((Cx.map G).map ψ) := by
  rw [← T.tensorMap_comp, ← T.tensorMap_comp, Category.comp_id, Category.id_comp,
    (mapNatTrans η).naturality ψ]

end TensorBifunctor

section TensorDGAndCones

variable {k : Type} {A B D : Type*} [CommRing k]
  [Category.{0} A] [Category.{0} B] [Category.{0} D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  [Linear k A] [Linear k B] [Linear k D]
  (T : Pairing A B D)

/-- Fundamental identity linking the complex sign `K.sgn` and matrix parity `matrixSign`
for arbitrary (possibly inhomogeneous) matrices: `K.sgn ≫ matrixSign K K' f = f ≫ K'.sgn`. -/
theorem sgn_comp_matrixSign (K K' : Cx A) (f : K.X ⟶ K'.X) :
    K.sgn ≫ matrixSign (k := k) K K' f = f ≫ K'.sgn := by
  ext i j
  rw [Cx.sgn_comp_apply, Cx.comp_sgn_apply]
  change (K.deg i).negOnePow • ((Int.negOnePow (K'.deg j - K.deg i) : ℤ) • f i j) =
    (K'.deg j).negOnePow • f i j
  rw [Units.smul_def, Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    add_sub_cancel]

omit [Linear k B] in
/-- Tensoring on the left with a chain map `ψ` strictly intertwines `matrixSign`. -/
theorem leftTensor_matrixSign {K K' : Cx A} {L L' : Cx B}
    (f : K.X ⟶ K'.X) (ψ : L ⟶ L') :
    matrixSign (k := k) (T.tensor K L) (T.tensor K' L') (T.matMap f ψ.f) =
      T.matMap (matrixSign (k := k) K K' f) ψ.f := by
  ext p q
  change (Int.negOnePow ((K'.deg q.1 + L'.deg q.2) - (K.deg p.1 + L.deg p.2)) : ℤ) •
      T.map (f p.1 q.1) (ψ.f p.2 q.2) =
    T.map ((Int.negOnePow (K'.deg q.1 - K.deg p.1) : ℤ) • f p.1 q.1) (ψ.f p.2 q.2)
  rw [show T.map ((Int.negOnePow (K'.deg q.1 - K.deg p.1) : ℤ) • f p.1 q.1) (ψ.f p.2 q.2) =
      (Int.negOnePow (K'.deg q.1 - K.deg p.1) : ℤ) • T.map (f p.1 q.1) (ψ.f p.2 q.2) from
    map_zsmul (T.mapLeftHom (ψ.f p.2 q.2)) _ _]
  by_cases hψ : ψ.f p.2 q.2 = 0
  · rw [hψ, T.map_zero_right, smul_zero, smul_zero]
  · have hdeg := ψ.deg p.2 q.2 hψ
    have heq : (K'.deg q.1 + L'.deg q.2) - (K.deg p.1 + L.deg p.2) = K'.deg q.1 - K.deg p.1 := by
      omega
    rw [heq]

omit [Linear k B] in
/-- Left tensoring with any chain map `ψ : L ⟶ L'` strictly commutes with `homDifferential`
on all matrices `f : K.X ⟶ K'.X` (of arbitrary, possibly inhomogeneous degree). -/
theorem leftTensor_homDifferential {K K' : Cx A} {L L' : Cx B}
    (f : K.X ⟶ K'.X) (ψ : L ⟶ L') :
    homDifferential (k := k) (T.tensor K L) (T.tensor K' L') (T.matMap f ψ.f) =
      T.matMap (homDifferential (k := k) K K' f) ψ.f := by
  rw [homDifferential_apply, leftTensor_matrixSign (k := k) T f ψ, homDifferential_apply,
    matMap_sub_left]
  change T.matMap f ψ.f ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d) -
      (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫ T.matMap (matrixSign (k := k) K K' f) ψ.f =
    T.matMap (f ≫ K'.d) ψ.f - T.matMap (K.d ≫ matrixSign (k := k) K K' f) ψ.f
  rw [Preadditive.comp_add, Preadditive.add_comp, ← T.matMap_comp, ← T.matMap_comp,
    ← T.matMap_comp, ← T.matMap_comp, Category.comp_id, Category.id_comp, ψ.comm,
    sgn_comp_matrixSign (k := k) K K' f]
  abel

/-- Koszul-twisted right tensor matrix `p, q ↦ (-1)^(deg p₁ * (deg q₂ - deg p₂)) • T(φ, g)`.
It equals `T.matMap φ.f g` in degree `0` and `T.matMap (K.sgn ≫ φ.f) g` in degree `-1`,
and strictly commutes with `homDifferential` in every homological degree. -/
def rightTensorMat {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') (g : L.X ⟶ L'.X) :
    (T.tensor K L).X ⟶ (T.tensor K' L').X :=
  fun p q =>
    (Int.negOnePow (K.deg p.1 * (L'.deg q.2 - L.deg p.2)) : ℤ) • T.map (φ.f p.1 q.1) (g p.2 q.2)

/-- `rightTensorMat` is additive in the matrix argument `g`. -/
theorem rightTensorMat_add {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') (g₁ g₂ : L.X ⟶ L'.X) :
    rightTensorMat T φ (g₁ + g₂) = rightTensorMat T φ g₁ + rightTensorMat T φ g₂ := by
  ext p q
  change _ • T.map (φ.f p.1 q.1) (g₁ p.2 q.2 + g₂ p.2 q.2) = _
  rw [T.map_add_right, smul_add]
  rfl

/-- `rightTensorMat` commutes with finite sums in the matrix argument `g`. -/
theorem rightTensorMat_sum {ι : Type*} (s : Finset ι) {K K' : Cx A} {L L' : Cx B}
    (φ : K ⟶ K') (g : ι → (L.X ⟶ L'.X)) :
    rightTensorMat T φ (∑ i ∈ s, g i) = ∑ i ∈ s, rightTensorMat T φ (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext p q
    simp only [Finset.sum_empty]
    change (Int.negOnePow (K.deg p.1 * (L'.deg q.2 - L.deg p.2)) : ℤ) •
        T.map (φ.f p.1 q.1) 0 = 0
    rw [T.map_zero_right, smul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rightTensorMat_add, ih]

/-- On a homogeneous matrix `g` of even degree `m`, `rightTensorMat` has no Koszul twist. -/
theorem rightTensorMat_of_homog_even {K K' : Cx A} {L L' : Cx B} {m : ℤ}
    (φ : K ⟶ K') {g : L.X ⟶ L'.X} (hg : IsHomog L.deg L'.deg m g) (hm : Even m) :
    rightTensorMat T φ g = T.matMap φ.f g := by
  ext p q
  change (Int.negOnePow (K.deg p.1 * (L'.deg q.2 - L.deg p.2)) : ℤ) •
      T.map (φ.f p.1 q.1) (g p.2 q.2) = T.map (φ.f p.1 q.1) (g p.2 q.2)
  by_cases hgz : g p.2 q.2 = 0
  · rw [hgz, T.map_zero_right, smul_zero]
  · have hd : L'.deg q.2 - L.deg p.2 = m := by linarith [hg p.2 q.2 hgz]
    rw [hd, Int.negOnePow_even _ (hm.mul_left (K.deg p.1)), Units.val_one, one_smul]

/-- On a homogeneous matrix `g` of odd degree `m`, `rightTensorMat` inserts `K.sgn`. -/
theorem rightTensorMat_of_homog_odd {K K' : Cx A} {L L' : Cx B} {m : ℤ}
    (φ : K ⟶ K') {g : L.X ⟶ L'.X} (hg : IsHomog L.deg L'.deg m g) (hm : Odd m) :
    rightTensorMat T φ g = T.matMap (K.sgn ≫ φ.f) g := by
  ext p q
  change (Int.negOnePow (K.deg p.1 * (L'.deg q.2 - L.deg p.2)) : ℤ) •
      T.map (φ.f p.1 q.1) (g p.2 q.2) = T.map ((K.sgn ≫ φ.f) p.1 q.1) (g p.2 q.2)
  rw [Cx.sgn_comp_apply, Units.smul_def,
    show T.map ((Int.negOnePow (K.deg p.1) : ℤ) • φ.f p.1 q.1) (g p.2 q.2) =
      (Int.negOnePow (K.deg p.1) : ℤ) • T.map (φ.f p.1 q.1) (g p.2 q.2) from
      map_zsmul (T.mapLeftHom (g p.2 q.2)) _ _]
  by_cases hgz : g p.2 q.2 = 0
  · rw [hgz, T.map_zero_right, smul_zero, smul_zero]
  · have hd : L'.deg q.2 - L.deg p.2 = m := by linarith [hg p.2 q.2 hgz]
    rw [hd]
    rcases hm with ⟨r, rfl⟩
    have hmul : K.deg p.1 * (2 * r + 1) = K.deg p.1 + 2 * (K.deg p.1 * r) := by ring
    rw [hmul, Int.negOnePow_add, Int.negOnePow_even _ (even_two_mul (K.deg p.1 * r)), mul_one]

/-- On degree-`0` matrices, `rightTensorMat` equals `T.matMap φ.f g`. -/
theorem rightTensorMat_deg0 {K K' : Cx A} {L L' : Cx B}
    (φ : K ⟶ K') {g : L.X ⟶ L'.X} (hg : IsHomog L.deg L'.deg 0 g) :
    rightTensorMat T φ g = T.matMap φ.f g :=
  rightTensorMat_of_homog_even T φ hg ⟨0, rfl⟩

/-- On degree-`-1` matrices (homotopies), `rightTensorMat` equals `T.matMap (K.sgn ≫ φ.f) g`. -/
theorem rightTensorMat_degNeg1 {K K' : Cx A} {L L' : Cx B}
    (φ : K ⟶ K') {g : L.X ⟶ L'.X} (hg : IsHomog L.deg L'.deg (-1) g) :
    rightTensorMat T φ g = T.matMap (K.sgn ≫ φ.f) g :=
  rightTensorMat_of_homog_odd T φ hg (by decide)

omit [Linear k A] in
/-- On every homogeneous matrix `g` of arbitrary degree `m`, `rightTensorMat` strictly
commutes with `homDifferential`. -/
theorem rightTensor_homDifferential_of_homog {K K' : Cx A} {L L' : Cx B} {m : ℤ}
    (φ : K ⟶ K') {g : L.X ⟶ L'.X} (hg : IsHomog L.deg L'.deg m g) :
    homDifferential (k := k) (T.tensor K L) (T.tensor K' L') (rightTensorMat T φ g) =
      rightTensorMat T φ (homDifferential (k := k) L L' g) := by
  have hdg : IsHomog L.deg L'.deg (m + 1) (homDifferential (k := k) L L' g) :=
    homDifferential_mem (k := k) hg
  have h₁ : K.sgn ≫ K.sgn ≫ φ.f = φ.f := by
    rw [← Category.assoc, Cx.sgn_comp_sgn, Category.id_comp]
  have h₂ : (K.sgn ≫ φ.f) ≫ K'.sgn = φ.f := by
    rw [Category.assoc, ← Cx.sgn_comm φ.deg]
    exact h₁
  have h₃ : K.d ≫ K.sgn ≫ φ.f = -((K.sgn ≫ φ.f) ≫ K'.d) := by
    rw [Category.assoc, ← φ.comm, ← Category.assoc K.sgn, Cx.sgn_anticomm K.d_deg odd_one,
      Preadditive.neg_comp, neg_neg, Category.assoc]
  rcases Int.even_or_odd m with hm | hm
  · have hm1 : Odd (m + 1) := hm.add_one
    rw [rightTensorMat_of_homog_even T φ hg hm,
      rightTensorMat_of_homog_odd T φ hdg hm1,
      homDifferential_apply_of_homog ((T.isHomog_matMap φ.deg hg).of_eq (zero_add m)),
      homDifferential_apply_of_homog hg,
      Int.negOnePow_even _ hm, Units.val_one, one_smul, one_smul, matMap_sub_right]
    change T.matMap φ.f g ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d) -
        (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫ T.matMap φ.f g =
      T.matMap (K.sgn ≫ φ.f) (g ≫ L'.d) - T.matMap (K.sgn ≫ φ.f) (L.d ≫ g)
    rw [Preadditive.comp_add, Preadditive.add_comp, ← T.matMap_comp, ← T.matMap_comp,
      ← T.matMap_comp, ← T.matMap_comp, Category.comp_id, Category.id_comp, φ.comm,
      Cx.sgn_comm φ.deg]
    abel
  · have hm1 : Even (m + 1) := hm.add_odd odd_one
    have hdeg_odd : IsHomog (T.tensor K L).deg (T.tensor K' L').deg m
        (T.matMap (K.sgn ≫ φ.f) g) :=
      (T.isHomog_matMap ((K.isHomog_sgn.comp φ.deg).of_eq (zero_add 0)) hg).of_eq (zero_add m)
    rw [rightTensorMat_of_homog_odd T φ hg hm,
      rightTensorMat_of_homog_even T φ hdg hm1,
      homDifferential_apply_of_homog hdeg_odd,
      homDifferential_apply_of_homog hg,
      Int.negOnePow_odd _ hm, Units.val_neg, Units.val_one]
    simp only [neg_smul, one_smul, sub_neg_eq_add, T.matMap_add_right]
    change T.matMap (K.sgn ≫ φ.f) g ≫ (T.matMap K'.d (𝟙 L'.X) + T.matMap K'.sgn L'.d) +
        (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d) ≫ T.matMap (K.sgn ≫ φ.f) g =
      T.matMap φ.f (g ≫ L'.d) + T.matMap φ.f (L.d ≫ g)
    rw [Preadditive.comp_add, Preadditive.add_comp, ← T.matMap_comp, ← T.matMap_comp,
      ← T.matMap_comp, ← T.matMap_comp, Category.comp_id, Category.id_comp, h₁, h₂, h₃,
      T.matMap_neg_left]
    abel

omit [Linear k A] in
/-- Right tensoring via `rightTensorMat` strictly commutes with `homDifferential` on
arbitrary (possibly inhomogeneous) matrices `g : L.X ⟶ L'.X`. -/
theorem rightTensor_homDifferential {K K' : Cx A} {L L' : Cx B}
    (φ : K ⟶ K') (g : L.X ⟶ L'.X) :
    homDifferential (k := k) (T.tensor K L) (T.tensor K' L') (rightTensorMat T φ g) =
      rightTensorMat T φ (homDifferential (k := k) L L' g) := by
  rw [← sum_matrixUnit L L' g]
  simp only [rightTensorMat_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact rightTensor_homDifferential_of_homog (k := k) T φ
    (matrixUnit_homPart (k := k) L L' i j (g i j))

omit [CommRing k] [Linear k A] [Linear k B] [Linear k D] in
/-- Left homological shift commutes strictly with `Pairing.tensor`. -/
def tensorShiftLeftIso (K : Cx A) (L : Cx B) (n : ℤ) :
    T.tensor (K.hShift n) L ≅ (T.tensor K L).hShift n := by
  have hsgn : (K.hShift n).sgn = (Int.negOnePow n : ℤ) • K.sgn := by
    ext i j
    change (K.deg i - n).negOnePow • (𝟙 K.X : K.X ⟶ K.X) i j =
      (Int.negOnePow n : ℤ) • ((K.deg i).negOnePow • (𝟙 K.X : K.X ⟶ K.X) i j)
    rw [Units.smul_def, Units.smul_def, smul_smul, ← Units.val_mul,
      Int.negOnePow_sub, mul_comm]
  have hd : (T.tensor (K.hShift n) L).d = ((T.tensor K L).hShift n).d := by
    change T.matMap ((Int.negOnePow n : ℤ) • K.d) (𝟙 L.X) + T.matMap (K.hShift n).sgn L.d =
      (Int.negOnePow n : ℤ) • (T.matMap K.d (𝟙 L.X) + T.matMap K.sgn L.d)
    rw [hsgn, matMap_zsmul_left, matMap_zsmul_left, smul_add]
  refine
    { hom :=
        { f := 𝟙 (T.tensor K L).X
          deg p q hpq := by
            have h := IsHomog.id (dM := (T.tensor K L).deg) p q hpq
            change (K.deg q.1 + L.deg q.2) - n = (K.deg p.1 - n + L.deg p.2) + 0
            have h' : K.deg q.1 + L.deg q.2 = K.deg p.1 + L.deg p.2 + 0 := h
            omega
          comm := by
            rw [hd]
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      inv :=
        { f := 𝟙 (T.tensor K L).X
          deg p q hpq := by
            have h := IsHomog.id (dM := (T.tensor K L).deg) p q hpq
            change (K.deg q.1 - n) + L.deg q.2 = (K.deg p.1 + L.deg p.2 - n) + 0
            have h' : K.deg q.1 + L.deg q.2 = K.deg p.1 + L.deg p.2 + 0 := h
            omega
          comm := by
            rw [hd]
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      hom_inv_id := Cx.hom_ext (Category.id_comp _)
      inv_hom_id := Cx.hom_ext (Category.id_comp _) }

omit [CommRing k] [Linear k A] [Linear k B] [Linear k D] in
/-- Right homological shift commutes with `Pairing.tensor` via the Koszul sign
`(-1)^(n * deg p₁)`. -/
def tensorShiftRightIso (K : Cx A) (L : Cx B) (n : ℤ) :
    T.tensor K (L.hShift n) ≅ (T.tensor K L).hShift n := by
  let c : ∀ p : (T.tensor K (L.hShift n)).X.ι,
      (T.tensor K (L.hShift n)).X.X p ≅ ((T.tensor K L).hShift n).X.X p := fun p =>
    { hom := (Int.negOnePow (n * K.deg p.1) : ℤ) • 𝟙 (T.obj (K.X.X p.1) (L.X.X p.2))
      inv := (Int.negOnePow (n * K.deg p.1) : ℤ) • 𝟙 (T.obj (K.X.X p.1) (L.X.X p.2))
      hom_inv_id := by
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
          Units.val_one, one_smul]
        exact Category.id_comp _
      inv_hom_id := by
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
          ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _),
          Units.val_one, one_smul]
        exact Category.id_comp _ }
  refine Cx.coordinateIso (T.tensor K (L.hShift n)) ((T.tensor K L).hShift n)
    (Equiv.refl _) c
    (fun p => by change (K.deg p.1 + L.deg p.2) - n = K.deg p.1 + (L.deg p.2 - n); omega)
    (fun p q => ?_)
  change (T.map (K.d p.1 q.1) ((𝟙 L.X : L.X ⟶ L.X) p.2 q.2) +
      T.map (K.sgn p.1 q.1) ((Int.negOnePow n : ℤ) • L.d p.2 q.2)) ≫
      ((Int.negOnePow (n * K.deg q.1) : ℤ) • 𝟙 (T.obj (K.X.X q.1) (L.X.X q.2))) =
    ((Int.negOnePow (n * K.deg p.1) : ℤ) • 𝟙 (T.obj (K.X.X p.1) (L.X.X p.2))) ≫
      ((Int.negOnePow n : ℤ) • (T.map (K.d p.1 q.1) ((𝟙 L.X : L.X ⟶ L.X) p.2 q.2) +
        T.map (K.sgn p.1 q.1) (L.d p.2 q.2)))
  rw [Preadditive.add_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Category.comp_id, Category.comp_id, Preadditive.zsmul_comp, Category.id_comp,
    smul_add, smul_add,
    show T.map (K.sgn p.1 q.1) ((Int.negOnePow n : ℤ) • L.d p.2 q.2) =
      (Int.negOnePow n : ℤ) • T.map (K.sgn p.1 q.1) (L.d p.2 q.2) from
      map_zsmul (T.mapRightHom (K.sgn p.1 q.1)) _ _]
  congr 1
  · by_cases hd : K.d p.1 q.1 = 0
    · simp only [hd, T.map_zero_left, smul_zero]
    · have hdeg := K.d_deg p.1 q.1 hd
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hdeg, mul_add, mul_one]
  · by_cases hs : p.1 = q.1
    · rw [hs, smul_smul]
    · have hsz : K.sgn p.1 q.1 = 0 := by
        rw [Cx.sgn, Mat_.id_apply_of_ne K.X p.1 q.1 hs, smul_zero]
      simp only [hsz, T.map_zero_left, smul_zero]

omit [CommRing k] [Linear k A] [Linear k B] [Linear k D] in
/-- Tensoring a mapping cone on the left commutes with `cone` via an explicit chain
isomorphism built purely from the mapping-cone block maps. -/
def tensorConeLeftIso {X Y : Cx A} (f : X ⟶ Y) (L : Cx B) :
    T.tensor (cone f) L ≅ cone (T.tensorMap f (𝟙 L)) := by
  let fL := T.tensorMap f (𝟙 L)
  let homM : (T.tensor (cone f) L).X ⟶ (cone fL).X :=
    T.matMap (coneProjSource f) (𝟙 L.X) ≫ coneInclSource fL +
      T.matMap (coneProjTarget f) (𝟙 L.X) ≫ coneInclTarget fL
  let invM : (cone fL).X ⟶ (T.tensor (cone f) L).X :=
    coneProjSource fL ≫ T.matMap (coneInclSource f) (𝟙 L.X) +
      coneProjTarget fL ≫ T.matMap (coneInclTarget f) (𝟙 L.X)
  have hsgnShift : (X.hShift 1).sgn = -X.sgn := by
    ext i j
    change (X.deg i - 1).negOnePow • (𝟙 X.X : X.X ⟶ X.X) i j =
      -((X.deg i).negOnePow • (𝟙 X.X : X.X ⟶ X.X) i j)
    rw [Int.negOnePow_sub, Int.negOnePow_one, Units.smul_def, Units.smul_def,
      Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_smul]
  have hsdX : (X.hShift 1).d = -X.d := by simp [hShift]
  have hsdT : ((T.tensor X L).hShift 1).d =
      T.matMap (X.hShift 1).d (𝟙 L.X) + T.matMap (X.hShift 1).sgn L.d := by
    change (Int.negOnePow 1 : ℤ) • (T.matMap X.d (𝟙 L.X) + T.matMap X.sgn L.d) = _
    rw [hsdX, hsgnShift, T.matMap_neg_left, T.matMap_neg_left]
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_add]
  have hdegPS : IsHomog (T.tensor (cone f) L).deg ((T.tensor X L).hShift 1).deg 0
      (T.matMap (coneProjSource f) (𝟙 L.X)) := by
    intro p q hpq
    have h := (T.isHomog_matMap (coneProjSource_deg f) (IsHomog.id (dM := L.deg))) p q hpq
    change (X.deg q.1 + L.deg q.2) - 1 = (cone f).deg p.1 + L.deg p.2 + 0
    have h' : (X.deg q.1 - 1) + L.deg q.2 = (cone f).deg p.1 + L.deg p.2 + (0 + 0) := h
    omega
  have hdegIS : IsHomog ((T.tensor X L).hShift 1).deg (T.tensor (cone f) L).deg 0
      (T.matMap (coneInclSource f) (𝟙 L.X)) := by
    intro p q hpq
    have h := (T.isHomog_matMap (coneInclSource_deg f) (IsHomog.id (dM := L.deg))) p q hpq
    change (cone f).deg q.1 + L.deg q.2 = (X.deg p.1 + L.deg p.2 - 1) + 0
    have h' : (cone f).deg q.1 + L.deg q.2 = (X.deg p.1 - 1) + L.deg p.2 + (0 + 0) := h
    omega
  have hhom_deg : IsHomog (T.tensor (cone f) L).deg (cone fL).deg 0 homM :=
    ((hdegPS.comp (coneInclSource_deg fL)).of_eq (add_zero 0)).add
      ((((T.isHomog_matMap (coneProjTarget_deg f) (IsHomog.id (dM := L.deg))).of_eq
        (add_zero 0)).comp (coneInclTarget_deg fL)).of_eq (add_zero 0))
  have hinv_deg : IsHomog (cone fL).deg (T.tensor (cone f) L).deg 0 invM :=
    (((coneProjSource_deg fL).comp hdegIS).of_eq (add_zero 0)).add
      (((coneProjTarget_deg fL).comp
        ((T.isHomog_matMap (coneInclTarget_deg f) (IsHomog.id (dM := L.deg))).of_eq
          (add_zero 0))).of_eq (add_zero 0))
  have hhom_inv : homM ≫ invM = 𝟙 (T.tensor (cone f) L).X := by
    dsimp only [homM, invM]
    have h1 : coneInclSource fL ≫ coneProjSource fL ≫ T.matMap (coneInclSource f) (𝟙 L.X) =
        T.matMap (coneInclSource f) (𝟙 L.X) := by
      rw [← Category.assoc, coneInclSource_projSource, Category.id_comp]
    have h2 : coneInclSource fL ≫ coneProjTarget fL ≫ T.matMap (coneInclTarget f) (𝟙 L.X) = 0 := by
      rw [← Category.assoc, coneInclSource_projTarget, Limits.zero_comp]
    have h3 : coneInclTarget fL ≫ coneProjSource fL ≫ T.matMap (coneInclSource f) (𝟙 L.X) = 0 := by
      rw [← Category.assoc, coneInclTarget_projSource, Limits.zero_comp]
    have h4 : coneInclTarget fL ≫ coneProjTarget fL ≫ T.matMap (coneInclTarget f) (𝟙 L.X) =
        T.matMap (coneInclTarget f) (𝟙 L.X) := by
      rw [← Category.assoc, coneInclTarget_projTarget, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add]
    rw [← T.matMap_comp, ← T.matMap_comp, Category.id_comp,
      ← T.matMap_add_left, cone_split f, T.matMap_id]
    rfl
  have hinv_hom : invM ≫ homM = 𝟙 (cone fL).X := by
    dsimp only [homM, invM]
    have h1 : T.matMap (coneInclSource f) (𝟙 L.X) ≫ T.matMap (coneProjSource f) (𝟙 L.X) ≫
        coneInclSource fL = coneInclSource fL := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclSource_projSource, Category.id_comp,
        T.matMap_id, Category.id_comp]
    have h2 : T.matMap (coneInclSource f) (𝟙 L.X) ≫ T.matMap (coneProjTarget f) (𝟙 L.X) ≫
        coneInclTarget fL = 0 := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclSource_projTarget, T.matMap_zero_left,
        Limits.zero_comp]
    have h3 : T.matMap (coneInclTarget f) (𝟙 L.X) ≫ T.matMap (coneProjSource f) (𝟙 L.X) ≫
        coneInclSource fL = 0 := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclTarget_projSource, T.matMap_zero_left,
        Limits.zero_comp]
    have h4 : T.matMap (coneInclTarget f) (𝟙 L.X) ≫ T.matMap (coneProjTarget f) (𝟙 L.X) ≫
        coneInclTarget fL = coneInclTarget fL := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclTarget_projTarget, Category.id_comp,
        T.matMap_id, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add, cone_split fL]
  have hhom_comm : (T.tensor (cone f) L).d ≫ homM = homM ≫ (cone fL).d := by
    dsimp only [homM]
    have hL1 : (T.tensor (cone f) L).d ≫ T.matMap (coneProjSource f) (𝟙 L.X) =
        T.matMap (coneProjSource f) (𝟙 L.X) ≫ ((T.tensor X L).hShift 1).d := by
      rw [hsdT]
      change (T.matMap (cone f).d (𝟙 L.X) + T.matMap (cone f).sgn L.d) ≫
          T.matMap (coneProjSource f) (𝟙 L.X) =
        T.matMap (coneProjSource f) (𝟙 L.X) ≫
          (T.matMap (X.hShift 1).d (𝟙 L.X) + T.matMap (X.hShift 1).sgn L.d)
      simp only [Preadditive.add_comp, Preadditive.comp_add, ← T.matMap_comp,
        Category.comp_id, Category.id_comp, coneProjSource_comm f,
        Cx.sgn_comm (coneProjSource_deg f)]
    have hL2 : (T.tensor (cone f) L).d ≫ T.matMap (coneProjTarget f) (𝟙 L.X) =
        T.matMap (coneProjTarget f) (𝟙 L.X) ≫ (T.tensor Y L).d +
          T.matMap (coneProjSource f) (𝟙 L.X) ≫ fL.f := by
      change (T.matMap (cone f).d (𝟙 L.X) + T.matMap (cone f).sgn L.d) ≫
          T.matMap (coneProjTarget f) (𝟙 L.X) =
        T.matMap (coneProjTarget f) (𝟙 L.X) ≫ (T.matMap Y.d (𝟙 L.X) + T.matMap Y.sgn L.d) +
          T.matMap (coneProjSource f) (𝟙 L.X) ≫ T.matMap f.f (𝟙 L.X)
      simp only [Preadditive.add_comp, Preadditive.comp_add, ← T.matMap_comp,
        Category.comp_id, Category.id_comp, cone_d_comp_projTarget f, T.matMap_add_left,
        Cx.sgn_comm (coneProjTarget_deg f)]
      abel
    rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, hL1, ← Category.assoc, hL2,
      Preadditive.add_comp]
    simp only [Category.assoc]
    rw [coneInclSource_comp_d fL, ← coneInclTarget_comm fL, Preadditive.comp_add]
    abel
  have hinv_comm : (cone fL).d ≫ invM = invM ≫ (T.tensor (cone f) L).d := by
    have h1 := congrArg (fun g => invM ≫ g ≫ invM) hhom_comm
    simpa only [Category.assoc, hhom_inv, Category.comp_id,
      ← Category.assoc invM homM, hinv_hom, Category.id_comp] using h1.symm
  exact
    { hom := ⟨homM, hhom_deg, hhom_comm⟩
      inv := ⟨invM, hinv_deg, hinv_comm⟩
      hom_inv_id := Cx.hom_ext hhom_inv
      inv_hom_id := Cx.hom_ext hinv_hom }

omit [CommRing k] [Linear k A] [Linear k B] [Linear k D] in
/-- Tensoring a mapping cone on the right commutes with `cone` via an explicit Koszul-signed
chain isomorphism built purely from the mapping-cone block maps. -/
def tensorConeRightIso (K : Cx A) {X Y : Cx B} (g : X ⟶ Y) :
    T.tensor K (cone g) ≅ cone (T.tensorMap (𝟙 K) g) := by
  let Kg := T.tensorMap (𝟙 K) g
  let homM : (T.tensor K (cone g)).X ⟶ (cone Kg).X :=
    T.matMap K.sgn (coneProjSource g) ≫ coneInclSource Kg +
      T.matMap (𝟙 K.X) (coneProjTarget g) ≫ coneInclTarget Kg
  let invM : (cone Kg).X ⟶ (T.tensor K (cone g)).X :=
    coneProjSource Kg ≫ T.matMap K.sgn (coneInclSource g) +
      coneProjTarget Kg ≫ T.matMap (𝟙 K.X) (coneInclTarget g)
  have hsdX : (X.hShift 1).d = -X.d := by simp [hShift]
  have hsdT : ((T.tensor K X).hShift 1).d =
      T.matMap (-K.d) (𝟙 X.X) + T.matMap K.sgn (X.hShift 1).d := by
    change (Int.negOnePow 1 : ℤ) • (T.matMap K.d (𝟙 X.X) + T.matMap K.sgn X.d) = _
    rw [hsdX, T.matMap_neg_left, matMap_neg_right]
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_add]
  have hdegPS : IsHomog (T.tensor K (cone g)).deg ((T.tensor K X).hShift 1).deg 0
      (T.matMap K.sgn (coneProjSource g)) := by
    intro p q hpq
    have h := (T.isHomog_matMap K.isHomog_sgn (coneProjSource_deg g)) p q hpq
    change (K.deg q.1 + X.deg q.2) - 1 = K.deg p.1 + (cone g).deg p.2 + 0
    have h' : K.deg q.1 + (X.deg q.2 - 1) = K.deg p.1 + (cone g).deg p.2 + (0 + 0) := h
    omega
  have hdegIS : IsHomog ((T.tensor K X).hShift 1).deg (T.tensor K (cone g)).deg 0
      (T.matMap K.sgn (coneInclSource g)) := by
    intro p q hpq
    have h := (T.isHomog_matMap K.isHomog_sgn (coneInclSource_deg g)) p q hpq
    change K.deg q.1 + (cone g).deg q.2 = (K.deg p.1 + X.deg p.2 - 1) + 0
    have h' : K.deg q.1 + (cone g).deg q.2 = K.deg p.1 + (X.deg p.2 - 1) + (0 + 0) := h
    omega
  have hhom_deg : IsHomog (T.tensor K (cone g)).deg (cone Kg).deg 0 homM :=
    ((hdegPS.comp (coneInclSource_deg Kg)).of_eq (add_zero 0)).add
      ((((T.isHomog_matMap IsHomog.id (coneProjTarget_deg g)).of_eq (add_zero 0)).comp
        (coneInclTarget_deg Kg)).of_eq (add_zero 0))
  have hinv_deg : IsHomog (cone Kg).deg (T.tensor K (cone g)).deg 0 invM :=
    (((coneProjSource_deg Kg).comp hdegIS).of_eq (add_zero 0)).add
      (((coneProjTarget_deg Kg).comp
        ((T.isHomog_matMap IsHomog.id (coneInclTarget_deg g)).of_eq (add_zero 0))).of_eq
          (add_zero 0))
  have hhom_inv : homM ≫ invM = 𝟙 (T.tensor K (cone g)).X := by
    dsimp only [homM, invM]
    have h1 : coneInclSource Kg ≫ coneProjSource Kg ≫ T.matMap K.sgn (coneInclSource g) =
        T.matMap K.sgn (coneInclSource g) := by
      rw [← Category.assoc, coneInclSource_projSource, Category.id_comp]
    have h2 : coneInclSource Kg ≫ coneProjTarget Kg ≫ T.matMap (𝟙 K.X) (coneInclTarget g) = 0 := by
      rw [← Category.assoc, coneInclSource_projTarget, Limits.zero_comp]
    have h3 : coneInclTarget Kg ≫ coneProjSource Kg ≫ T.matMap K.sgn (coneInclSource g) = 0 := by
      rw [← Category.assoc, coneInclTarget_projSource, Limits.zero_comp]
    have h4 : coneInclTarget Kg ≫ coneProjTarget Kg ≫ T.matMap (𝟙 K.X) (coneInclTarget g) =
        T.matMap (𝟙 K.X) (coneInclTarget g) := by
      rw [← Category.assoc, coneInclTarget_projTarget, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add]
    rw [← T.matMap_comp, ← T.matMap_comp, Cx.sgn_comp_sgn, Category.id_comp,
      ← T.matMap_add_right, cone_split g, T.matMap_id]
    rfl
  have hinv_hom : invM ≫ homM = 𝟙 (cone Kg).X := by
    dsimp only [homM, invM]
    have h1 : T.matMap K.sgn (coneInclSource g) ≫ T.matMap K.sgn (coneProjSource g) ≫
        coneInclSource Kg = coneInclSource Kg := by
      rw [← Category.assoc, ← T.matMap_comp, Cx.sgn_comp_sgn, coneInclSource_projSource,
        T.matMap_id, Category.id_comp]
    have h2 : T.matMap K.sgn (coneInclSource g) ≫ T.matMap (𝟙 K.X) (coneProjTarget g) ≫
        coneInclTarget Kg = 0 := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclSource_projTarget, T.matMap_zero_right,
        Limits.zero_comp]
    have h3 : T.matMap (𝟙 K.X) (coneInclTarget g) ≫ T.matMap K.sgn (coneProjSource g) ≫
        coneInclSource Kg = 0 := by
      rw [← Category.assoc, ← T.matMap_comp, coneInclTarget_projSource, T.matMap_zero_right,
        Limits.zero_comp]
    have h4 : T.matMap (𝟙 K.X) (coneInclTarget g) ≫ T.matMap (𝟙 K.X) (coneProjTarget g) ≫
        coneInclTarget Kg = coneInclTarget Kg := by
      rw [← Category.assoc, ← T.matMap_comp, Category.id_comp, coneInclTarget_projTarget,
        T.matMap_id, Category.id_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, add_zero, zero_add, cone_split Kg]
  have hhom_comm : (T.tensor K (cone g)).d ≫ homM = homM ≫ (cone Kg).d := by
    dsimp only [homM]
    have hKdSgn : K.d ≫ K.sgn = K.sgn ≫ (-K.d) := by
      rw [Preadditive.comp_neg, Cx.sgn_anticomm K.d_deg odd_one, neg_neg]
    have hL1 : (T.tensor K (cone g)).d ≫ T.matMap K.sgn (coneProjSource g) =
        T.matMap K.sgn (coneProjSource g) ≫ ((T.tensor K X).hShift 1).d := by
      change (T.matMap K.d (𝟙 (cone g).X) + T.matMap K.sgn (cone g).d) ≫
          T.matMap K.sgn (coneProjSource g) = _
      rw [hsdT, Preadditive.add_comp, Preadditive.comp_add, ← T.matMap_comp, ← T.matMap_comp,
        ← T.matMap_comp, ← T.matMap_comp, Category.id_comp, Category.comp_id,
        hKdSgn, Cx.sgn_comp_sgn, coneProjSource_comm g]
    have hL2 : (T.tensor K (cone g)).d ≫ T.matMap (𝟙 K.X) (coneProjTarget g) =
        T.matMap (𝟙 K.X) (coneProjTarget g) ≫ (T.tensor K Y).d +
          T.matMap K.sgn (coneProjSource g) ≫ Kg.f := by
      change (T.matMap K.d (𝟙 (cone g).X) + T.matMap K.sgn (cone g).d) ≫
          T.matMap (𝟙 K.X) (coneProjTarget g) =
        T.matMap (𝟙 K.X) (coneProjTarget g) ≫ (T.matMap K.d (𝟙 Y.X) + T.matMap K.sgn Y.d) +
          T.matMap K.sgn (coneProjSource g) ≫ T.matMap (𝟙 K.X) g.f
      simp only [Preadditive.add_comp, Preadditive.comp_add, ← T.matMap_comp,
        Category.comp_id, Category.id_comp, cone_d_comp_projTarget g, T.matMap_add_right]
      abel
    rw [Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc, hL1, ← Category.assoc, hL2,
      Preadditive.add_comp]
    simp only [Category.assoc]
    rw [coneInclSource_comp_d Kg, ← coneInclTarget_comm Kg, Preadditive.comp_add]
    abel
  have hinv_comm : (cone Kg).d ≫ invM = invM ≫ (T.tensor K (cone g)).d := by
    have h1 := congrArg (fun h => invM ≫ h ≫ invM) hhom_comm
    simpa only [Category.assoc, hhom_inv, Category.comp_id,
      ← Category.assoc invM homM, hinv_hom, Category.id_comp] using h1.symm
  exact
    { hom := ⟨homM, hhom_deg, hhom_comm⟩
      inv := ⟨invM, hinv_deg, hinv_comm⟩
      hom_inv_id := Cx.hom_ext hhom_inv
      inv_hom_id := Cx.hom_ext hinv_hom }

/-- Package 4: Unified bifunctorial tensor products of foam complexes, two-variable homotopy
preservation, Koszul dg-commutator compatibility, shift/cone tensor isomorphisms,
naturality, and local Gaussian cancellation bridging `CxTensor`, `CxDG`, `CxCone`,
`CxNatural`, and `CxCancel` (Paper F l.1283, 2596–2601). -/
structure BifunctorialTensorHomotopyPackage
    (k : Type) [CommRing k]
    (A B D : Type*) [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k D]
    (T : Pairing A B D) where
  /-- Left tensor functor for a fixed right complex. -/
  leftFun : Cx B → (Cx A ⥤ Cx D)
  /-- Right tensor functor for a fixed left complex. -/
  rightFun : Cx A → (Cx B ⥤ Cx D)
  /-- Additive map in the first argument on morphism groups. -/
  leftAdd : ∀ {X X' : A} {Y Y' : B}, (Y ⟶ Y') → (X ⟶ X') →+ (T.obj X Y ⟶ T.obj X' Y')
  /-- Additive map in the second argument on morphism groups. -/
  rightAdd : ∀ {X X' : A} {Y Y' : B}, (X ⟶ X') → (Y ⟶ Y') →+ (T.obj X Y ⟶ T.obj X' Y')
  /-- Tensor functoriality on identities and composites. -/
  map_laws :
    (∀ (K : Cx A) (L : Cx B), T.tensorMap (𝟙 K) (𝟙 L) = 𝟙 (T.tensor K L)) ∧
      (∀ {K K' K'' : Cx A} {L L' L'' : Cx B} (φ : K ⟶ K') (φ' : K' ⟶ K'')
        (ψ : L ⟶ L') (ψ' : L' ⟶ L''),
        T.tensorMap (φ ≫ φ') (ψ ≫ ψ') = T.tensorMap φ ψ ≫ T.tensorMap φ' ψ')
  /-- Two-variable homotopy preservation. -/
  homotopy_left : ∀ {K K' : Cx A} {L L' : Cx B} {φ φ' : K ⟶ K'}, Homotopic φ φ' →
    ∀ (ψ : L ⟶ L'), Homotopic (T.tensorMap φ ψ) (T.tensorMap φ' ψ)
  /-- Homotopy preservation in the right variable. -/
  homotopy_right : ∀ {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') {ψ ψ' : L ⟶ L'},
    Homotopic ψ ψ' → Homotopic (T.tensorMap φ ψ) (T.tensorMap φ ψ')
  /-- Simultaneous homotopy preservation in both variables. -/
  homotopy_both : ∀ {K K' : Cx A} {L L' : Cx B} {φ φ' : K ⟶ K'} {ψ ψ' : L ⟶ L'},
    Homotopic φ φ' → Homotopic ψ ψ' → Homotopic (T.tensorMap φ ψ) (T.tensorMap φ' ψ')
  /-- Tensor product of homotopy equivalences. -/
  tensorHEquiv : ∀ {K K' : Cx A} {L L' : Cx B},
    HEquiv K K' → HEquiv L L' → HEquiv (T.tensor K L) (T.tensor K' L')
  /-- Left tensoring strictly commutes with `homDifferential` on arbitrary matrices. -/
  dg_left : ∀ {K K' : Cx A} {L L' : Cx B} (f : K.X ⟶ K'.X) (ψ : L ⟶ L'),
    homDifferential (k := k) (T.tensor K L) (T.tensor K' L') (T.matMap f ψ.f) =
      T.matMap (homDifferential (k := k) K K' f) ψ.f
  /-- Koszul-twisted right tensoring strictly commutes with `homDifferential`. -/
  dg_right : ∀ {K K' : Cx A} {L L' : Cx B} (φ : K ⟶ K') (g : L.X ⟶ L'.X),
    homDifferential (k := k) (T.tensor K L) (T.tensor K' L') (rightTensorMat T φ g) =
      rightTensorMat T φ (homDifferential (k := k) L L' g)
  /-- Shift compatibility in both tensor variables. -/
  shiftLeftIso : ∀ (K : Cx A) (L : Cx B) (n : ℤ),
    T.tensor (K.hShift n) L ≅ (T.tensor K L).hShift n
  /-- Right shift compatibility via Koszul sign. -/
  shiftRightIso : ∀ (K : Cx A) (L : Cx B) (n : ℤ),
    T.tensor K (L.hShift n) ≅ (T.tensor K L).hShift n
  /-- Mapping cone compatibility in the left variable. -/
  coneLeftIso : ∀ {X Y : Cx A} (f : X ⟶ Y) (L : Cx B),
    T.tensor (cone f) L ≅ cone (T.tensorMap f (𝟙 L))
  /-- Mapping cone compatibility in the right variable. -/
  coneRightIso : ∀ (K : Cx A) {X Y : Cx B} (g : X ⟶ Y),
    T.tensor K (cone g) ≅ cone (T.tensorMap (𝟙 K) g)
  /-- Local Gaussian cancellation inside the left tensor factor. -/
  localCancelLeft : ∀ (K : Cx A) (L : Cx B) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom),
    HEquiv (T.tensor K L) (T.tensor (entryPivot K s t hst ht e he).complex L)

/-- Constructive assembly of `BifunctorialTensorHomotopyPackage`. -/
def BifunctorialTensorHomotopyPackage.build :
    BifunctorialTensorHomotopyPackage k A B D T where
  leftFun := tensorLeftFunctor T
  rightFun := tensorRightFunctor T
  leftAdd g := T.mapLeftHom g
  rightAdd f := T.mapRightHom f
  map_laws := ⟨T.tensorMap_id, fun φ φ' ψ ψ' => T.tensorMap_comp φ φ' ψ ψ'⟩
  homotopy_left h ψ := T.tensorMap_homotopic_left h ψ
  homotopy_right φ := T.tensorMap_homotopic_right φ
  homotopy_both hφ hψ := tensorMap_homotopic_both T hφ hψ
  tensorHEquiv e₁ e₂ := T.tensorHEquiv e₁ e₂
  dg_left f ψ := leftTensor_homDifferential (k := k) T f ψ
  dg_right φ g := rightTensor_homDifferential (k := k) T φ g
  shiftLeftIso := tensorShiftLeftIso T
  shiftRightIso := tensorShiftRightIso T
  coneLeftIso f L := tensorConeLeftIso T f L
  coneRightIso K := tensorConeRightIso T K
  localCancelLeft := tensorEntryPivotLeftHEquiv T

end TensorDGAndCones

/-! ## Section 6: Cross-Package Coherence and Top-Level Master Assembly -/

section CrossPackageCoherence

variable {A B : Type*} [Category.{0} A] [Category.{0} B] [Preadditive A] [Preadditive B]

/-- Duality negates homological shifts: `dual F (K[n]) ≅ (dual F K)[-n]`. -/
def dualHShiftIso (F : Aᵒᵖ ⥤ B) [F.Additive] (K : Cx A) (n : ℤ) :
    Cx.dual F (K.hShift n) ≅ (Cx.dual F K).hShift (-n) := by
  have hd : (Cx.dual F (K.hShift n)).d = ((Cx.dual F K).hShift (-n)).d := by
    change dualMatrix F ((Int.negOnePow n : ℤ) • K.d) =
      (Int.negOnePow (-n) : ℤ) • dualMatrix F K.d
    rw [dualMatrix_zsmul, Int.negOnePow_neg]
  refine
    { hom :=
        { f := 𝟙 (Cx.dual F K).X
          deg i j hij := by
            have h := IsHomog.id (dM := (Cx.dual F K).deg) i j hij
            change -K.deg j - -n = -(K.deg i - n) + 0
            have h' : -K.deg j = -K.deg i + 0 := h
            omega
          comm := by
            rw [hd]
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      inv :=
        { f := 𝟙 (Cx.dual F K).X
          deg i j hij := by
            have h := IsHomog.id (dM := (Cx.dual F K).deg) i j hij
            change -(K.deg j - n) = (-K.deg i - -n) + 0
            have h' : -K.deg j = -K.deg i + 0 := h
            omega
          comm := by
            rw [hd]
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      hom_inv_id := Cx.hom_ext (Category.id_comp _)
      inv_hom_id := Cx.hom_ext (Category.id_comp _) }

/-- Triangulated duality for mapping cones: `dual F (cone f) ≅ (cone (dualHom F f))[-1]`,
constructed purely from the mapping-cone block maps and `CxDual`. -/
def dualConeIso (F : Aᵒᵖ ⥤ B) [F.Additive] {X Y : Cx A} (f : X ⟶ Y) :
    Cx.dual F (cone f) ≅ (cone (Cx.dualHom F f)).hShift (-1) := by
  let fD := Cx.dualHom F f
  let homM : (Cx.dual F (cone f)).X ⟶ ((cone fD).hShift (-1)).X :=
    dualMatrix F (coneInclTarget f) ≫ coneInclSource fD -
      dualMatrix F (coneInclSource f) ≫ coneInclTarget fD
  let invM : ((cone fD).hShift (-1)).X ⟶ (Cx.dual F (cone f)).X :=
    coneProjSource fD ≫ dualMatrix F (coneProjTarget f) -
      coneProjTarget fD ≫ dualMatrix F (coneProjSource f)
  have hdegIS : IsHomog (Cx.dual F Y).deg ((cone fD).hShift (-1)).deg 0 (coneInclSource fD) := by
    intro i j hij
    have h := coneInclSource_deg fD i j hij
    change (cone fD).deg j - -1 = -Y.deg i + 0
    have h' : (cone fD).deg j = (-Y.deg i - 1) + 0 := h
    omega
  have hdegIT : IsHomog (Cx.dual F (X.hShift 1)).deg ((cone fD).hShift (-1)).deg 0
      (coneInclTarget fD) := by
    intro i j hij
    have h := coneInclTarget_deg fD i j hij
    change (cone fD).deg j - -1 = -(X.deg i - 1) + 0
    have h' : (cone fD).deg j = -X.deg i + 0 := h
    omega
  have hdegPS : IsHomog ((cone fD).hShift (-1)).deg (Cx.dual F Y).deg 0 (coneProjSource fD) := by
    intro i j hij
    have h := coneProjSource_deg fD i j hij
    change -Y.deg j = ((cone fD).deg i - -1) + 0
    have h' : -Y.deg j - 1 = (cone fD).deg i + 0 := h
    omega
  have hdegPT : IsHomog ((cone fD).hShift (-1)).deg (Cx.dual F (X.hShift 1)).deg 0
      (coneProjTarget fD) := by
    intro i j hij
    have h := coneProjTarget_deg fD i j hij
    change -(X.deg j - 1) = ((cone fD).deg i - -1) + 0
    have h' : -X.deg j = (cone fD).deg i + 0 := h
    omega
  have hhom_deg : IsHomog (Cx.dual F (cone f)).deg ((cone fD).hShift (-1)).deg 0 homM :=
    (((isHomog_dual F (coneInclTarget_deg f)).comp hdegIS).of_eq (add_zero 0)).sub
      (((isHomog_dual F (coneInclSource_deg f)).comp hdegIT).of_eq (add_zero 0))
  have hinv_deg : IsHomog ((cone fD).hShift (-1)).deg (Cx.dual F (cone f)).deg 0 invM :=
    ((hdegPS.comp (isHomog_dual F (coneProjTarget_deg f))).of_eq (add_zero 0)).sub
      ((hdegPT.comp (isHomog_dual F (coneProjSource_deg f))).of_eq (add_zero 0))
  have hhom_inv : homM ≫ invM = 𝟙 (Cx.dual F (cone f)).X := by
    dsimp only [homM, invM]
    have h1 : coneInclSource fD ≫ coneProjSource fD ≫ dualMatrix F (coneProjTarget f) =
        dualMatrix F (coneProjTarget f) := by
      rw [← Category.assoc, coneInclSource_projSource, Category.id_comp]
    have h2 : coneInclSource fD ≫ coneProjTarget fD ≫ dualMatrix F (coneProjSource f) = 0 := by
      rw [← Category.assoc, coneInclSource_projTarget, Limits.zero_comp]
    have h3 : coneInclTarget fD ≫ coneProjSource fD ≫ dualMatrix F (coneProjTarget f) = 0 := by
      rw [← Category.assoc, coneInclTarget_projSource, Limits.zero_comp]
    have h4 : coneInclTarget fD ≫ coneProjTarget fD ≫ dualMatrix F (coneProjSource f) =
        dualMatrix F (coneProjSource f) := by
      rw [← Category.assoc, coneInclTarget_projTarget, Category.id_comp]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, sub_zero, zero_sub, sub_neg_eq_add]
    rw [← dualMatrix_comp, ← dualMatrix_comp, ← dualMatrix_add, add_comm, cone_split f,
      dualMatrix_id]
    rfl
  have hinv_hom : invM ≫ homM = 𝟙 ((cone fD).hShift (-1)).X := by
    dsimp only [homM, invM]
    have h1 : dualMatrix F (coneProjTarget f) ≫ dualMatrix F (coneInclTarget f) ≫
        coneInclSource fD = coneInclSource fD := by
      rw [← Category.assoc, ← dualMatrix_comp, coneInclTarget_projTarget, dualMatrix_id,
        Category.id_comp]
    have h2 : dualMatrix F (coneProjTarget f) ≫ dualMatrix F (coneInclSource f) ≫
        coneInclTarget fD = 0 := by
      rw [← Category.assoc, ← dualMatrix_comp, coneInclSource_projTarget, dualMatrix_zero,
        Limits.zero_comp]
    have h3 : dualMatrix F (coneProjSource f) ≫ dualMatrix F (coneInclTarget f) ≫
        coneInclSource fD = 0 := by
      rw [← Category.assoc, ← dualMatrix_comp, coneInclTarget_projSource, dualMatrix_zero,
        Limits.zero_comp]
    have h4 : dualMatrix F (coneProjSource f) ≫ dualMatrix F (coneInclSource f) ≫
        coneInclTarget fD = coneInclTarget fD := by
      rw [← Category.assoc, ← dualMatrix_comp, coneInclSource_projSource, dualMatrix_id,
        Category.id_comp]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      h1, h2, h3, h4, Limits.comp_zero, sub_zero, zero_sub, sub_neg_eq_add, cone_split fD]
  have hhom_comm : (Cx.dual F (cone f)).d ≫ homM = homM ≫ ((cone fD).hShift (-1)).d := by
    dsimp only [homM]
    have hsd1 : (Int.negOnePow (-1) : ℤ) • (cone fD).d = -(cone fD).d := by simp
    have hsdY : ((Cx.dual F Y).hShift 1).d = -(Cx.dual F Y).d := by simp [hShift]
    have hsdX : (X.hShift 1).d = -X.d := by simp [hShift]
    have hL1 : (Cx.dual F (cone f)).d ≫ dualMatrix F (coneInclTarget f) =
        dualMatrix F (coneInclTarget f) ≫ (Cx.dual F Y).d := by
      change dualMatrix F (cone f).d ≫ dualMatrix F (coneInclTarget f) =
        dualMatrix F (coneInclTarget f) ≫ dualMatrix F Y.d
      rw [← dualMatrix_comp, ← coneInclTarget_comm f, dualMatrix_comp]
    have hL2 : (Cx.dual F (cone f)).d ≫ dualMatrix F (coneInclSource f) =
        -(dualMatrix F (coneInclSource f) ≫ (Cx.dual F X).d) +
          dualMatrix F (coneInclTarget f) ≫ fD.f := by
      change dualMatrix F (cone f).d ≫ dualMatrix F (coneInclSource f) =
        -(dualMatrix F (coneInclSource f) ≫ dualMatrix F X.d) +
          dualMatrix F (coneInclTarget f) ≫ dualMatrix F f.f
      rw [← dualMatrix_comp, coneInclSource_comp_d f, hsdX, Preadditive.neg_comp,
        dualMatrix_add, dualMatrix_neg, dualMatrix_comp, dualMatrix_comp]
    change (Cx.dual F (cone f)).d ≫ _ = _ ≫ ((Int.negOnePow (-1) : ℤ) • (cone fD).d)
    rw [hsd1, Preadditive.comp_sub, Preadditive.comp_neg, Preadditive.sub_comp,
      ← Category.assoc, hL1, ← Category.assoc, hL2, Preadditive.add_comp,
      Preadditive.neg_comp]
    simp only [Category.assoc]
    rw [coneInclSource_comp_d fD, hsdY, ← coneInclTarget_comm fD, Preadditive.comp_add,
      Preadditive.neg_comp, Preadditive.comp_neg]
    abel
  have hinv_comm : ((cone fD).hShift (-1)).d ≫ invM = invM ≫ (Cx.dual F (cone f)).d := by
    have h1 := congrArg (fun g => invM ≫ g ≫ invM) hhom_comm
    simpa only [Category.assoc, hhom_inv, Category.comp_id,
      ← Category.assoc invM homM, hinv_hom, Category.id_comp] using h1.symm
  exact
    { hom := ⟨homM, hhom_deg, hhom_comm⟩
      inv := ⟨invM, hinv_deg, hinv_comm⟩
      hom_inv_id := Cx.hom_ext hhom_inv
      inv_hom_id := Cx.hom_ext hinv_hom }

/-- Dualizing a whole-complex vertex expansion gives a chain isomorphism
`dual F (expand K Y e) ≅ dual F K`. -/
def dualExpandIso (F : Aᵒᵖ ⥤ B) [F.Additive] (K : Cx A) (Y : K.X.ι → Mat_ A)
    (e : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i) :
    Cx.dual F (expand K Y e) ≅ Cx.dual F K :=
  dualIso F (expandIso K Y e)

/-- Dualizing an indexed Gaussian cancellation gives a homotopy equivalence from the
dual reduced complex back to `dual F K`. -/
def dualEntryPivotHEquiv (F : Aᵒᵖ ⥤ B) [F.Additive] (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    HEquiv (Cx.dual F (entryPivot K s t hst ht e he).complex) (Cx.dual F K) :=
  (entryPivot K s t hst ht e he).homotopyEquiv.dual F

/-- An additive covariant functor transports any Gaussian pivot homotopy equivalence. -/
def mapEntryPivotHEquiv (F : A ⥤ B) [F.Additive] (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    HEquiv ((Cx.map F).obj K) ((Cx.map F).obj (entryPivot K s t hst ht e he).complex) :=
  (entryPivot K s t hst ht e he).homotopyEquiv.map F

/-- The dual of the mapping cone of a chain isomorphism is contractible. -/
theorem dual_cone_of_iso_contractible (F : Aᵒᵖ ⥤ B) [F.Additive] {X Y : Cx A} (e : X ≅ Y) :
    Homotopic (𝟙 (Cx.dual F (cone e.hom)))
      (zeroHom (Cx.dual F (cone e.hom)) (Cx.dual F (cone e.hom))) := by
  have h := (cone_of_iso_contractible e).dual F
  rwa [dualHom_id, dualHom_zero] at h

/-- Tensoring the mapping cone of a chain isomorphism on the left yields a contractible
complex. -/
theorem tensor_cone_of_iso_contractible_left {D : Type*} [Category.{0} D] [Preadditive D]
    (T : Pairing A B D) {X Y : Cx A} (e : X ≅ Y) (L : Cx B) :
    Homotopic (𝟙 (T.tensor (cone e.hom) L))
      (zeroHom (T.tensor (cone e.hom) L) (T.tensor (cone e.hom) L)) := by
  have h := T.tensorMap_homotopic_left (cone_of_iso_contractible e) (𝟙 L)
  have hz : T.tensorMap (zeroHom (cone e.hom) (cone e.hom)) (𝟙 L) =
      zeroHom (T.tensor (cone e.hom) L) (T.tensor (cone e.hom) L) :=
    Cx.hom_ext (T.matMap_zero_left _)
  rwa [T.tensorMap_id, hz] at h

/-- Tensoring the mapping cone of a chain isomorphism on the right yields a contractible
complex. -/
theorem tensor_cone_of_iso_contractible_right {D : Type*} [Category.{0} D] [Preadditive D]
    (T : Pairing A B D) (K : Cx A) {X Y : Cx B} (e : X ≅ Y) :
    Homotopic (𝟙 (T.tensor K (cone e.hom)))
      (zeroHom (T.tensor K (cone e.hom)) (T.tensor K (cone e.hom))) := by
  have h := T.tensorMap_homotopic_right (𝟙 K) (cone_of_iso_contractible e)
  have hz : T.tensorMap (𝟙 K) (zeroHom (cone e.hom) (cone e.hom)) =
      zeroHom (T.tensor K (cone e.hom)) (T.tensor K (cone e.hom)) :=
    Cx.hom_ext (T.matMap_zero_right _)
  rwa [T.tensorMap_id, hz] at h

end CrossPackageCoherence

section MasterAssembly

universe uM

/-- Top-level unifying master package combining all four packages
(`FoamComplexDGAndDualityPackage`, `ShiftConeAndAdjunctionPackage`,
`GaussianCancellationPivotPackage`, and `BifunctorialTensorHomotopyPackage`) together with
the cross-package coherence theorems bridging all 11 pure `Cx*` leaves
(Paper F l.1191–1195, 1272–1283, 2596–2601). -/
structure FoamComplexCategoryAssemblyPackage
    (k : Type) [CommRing k]
    (A B D : Type uM) [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k D]
    {I J : Type} (Ks : I → Cx A) (Ls : J → Cx B)
    (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (adj : F ⊣ G)
    (Fdual : Aᵒᵖ ⥤ B) [Fdual.Additive] [Fdual.Linear k]
    (T : Pairing A B D)
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) where
  /-- Package 1: dg-Hom enrichment and contravariant dg-duality. -/
  dgDuality : FoamComplexDGAndDualityPackage k A B Fdual
  /-- Package 2: shifts, mapping cones, natural transformations, and normalized adjunction. -/
  shiftConeAdj : ShiftConeAndAdjunctionPackage k A B Ks Ls F G adj
  /-- Package 3: Gaussian pivot cancellation, explicit entries, coordinate isos, and expansion. -/
  gaussianPivot : GaussianCancellationPivotPackage k A K s t hst ht e he
  /-- Package 4: bifunctorial tensor products, Koszul dg-maps, and homotopy preservation. -/
  tensorHomotopy : BifunctorialTensorHomotopyPackage k A B D T
  /-- Cross-package coherence: duality negates shifts and rotates mapping cones. -/
  dual_shift_and_cone :
    (∀ (X : Cx A) (n : ℤ), Nonempty (Cx.dual Fdual (X.hShift n) ≅ (Cx.dual Fdual X).hShift (-n))) ∧
      (∀ {X Y : Cx A} (f : X ⟶ Y),
        Nonempty (Cx.dual Fdual (cone f) ≅ (cone (Cx.dualHom Fdual f)).hShift (-1)))
  /-- Cross-package coherence: covariant and contravariant transport of the Gaussian pivot. -/
  pivot_transport :
    Nonempty (HEquiv ((Cx.map F).obj K)
      ((Cx.map F).obj (entryPivot K s t hst ht e he).complex)) ∧
    Nonempty (HEquiv (Cx.dual Fdual (entryPivot K s t hst ht e he).complex)
      (Cx.dual Fdual K))
  /-- Cross-package coherence: local tensor cancellation and isomorphism-cone contractibility. -/
  tensor_local_coherence :
    (∀ (L : Cx B),
      Nonempty (HEquiv (T.tensor K L)
        (T.tensor (entryPivot K s t hst ht e he).complex L))) ∧
    (∀ {X Y : Cx A} (iso : X ≅ Y) (L : Cx B),
      Homotopic (𝟙 (T.tensor (cone iso.hom) L))
        (zeroHom (T.tensor (cone iso.hom) L) (T.tensor (cone iso.hom) L)))

/-- Master assembly builder: given any `k`-linear adjunction `F ⊣ G`, `k`-linear contravariant
duality `Fdual`, biadditive pairing `T`, and invertible differential pivot `(s, t)` on a finite
foam complex `K`, all four categorical packages and cross-package coherence laws assemble
constructively with zero external axioms. -/
def foamComplexCategoryAssemblyMaster
    (k : Type) [CommRing k]
    (A B D : Type uM) [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k D]
    {I J : Type} (Ks : I → Cx A) (Ls : J → Cx B)
    (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (adj : F ⊣ G)
    (Fdual : Aᵒᵖ ⥤ B) [Fdual.Additive] [Fdual.Linear k]
    (T : Pairing A B D)
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    FoamComplexCategoryAssemblyPackage k A B D Ks Ls F G adj Fdual T K s t hst ht e he where
  dgDuality := FoamComplexDGAndDualityPackage.build (k := k) Fdual
  shiftConeAdj := ShiftConeAndAdjunctionPackage.build (k := k) Ks Ls adj
  gaussianPivot := GaussianCancellationPivotPackage.build (k := k) K s t hst ht e he
  tensorHomotopy := BifunctorialTensorHomotopyPackage.build (k := k) T
  dual_shift_and_cone :=
    ⟨fun X n => ⟨dualHShiftIso Fdual X n⟩, fun f => ⟨dualConeIso Fdual f⟩⟩
  pivot_transport :=
    ⟨⟨mapEntryPivotHEquiv F K s t hst ht e he⟩,
      ⟨dualEntryPivotHEquiv Fdual K s t hst ht e he⟩⟩
  tensor_local_coherence :=
    ⟨fun L => ⟨tensorEntryPivotLeftHEquiv T K L s t hst ht e he⟩,
      fun iso L => tensor_cone_of_iso_contractible_left T iso L⟩

/-- Existence theorem for the unified foam complex category assembly package across all
eleven pure `Cx*` leaves. -/
theorem foamComplexCategoryAssembly_master
    (k : Type) [CommRing k]
    (A B D : Type uM) [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k D]
    {I J : Type} (Ks : I → Cx A) (Ls : J → Cx B)
    (F : A ⥤ B) (G : B ⥤ A) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (adj : F ⊣ G)
    (Fdual : Aᵒᵖ ⥤ B) [Fdual.Additive] [Fdual.Linear k]
    (T : Pairing A B D)
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t) (ht : K.deg t = K.deg s + 1)
    (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    Nonempty (FoamComplexCategoryAssemblyPackage k A B D Ks Ls F G adj Fdual T K s t hst ht e he) :=
  ⟨foamComplexCategoryAssemblyMaster k A B D Ks Ls F G adj Fdual T K s t hst ht e he⟩

/-- Local deloop-cancel-tensor-dualize pipeline combining `CxExpand`, `CxCancel`,
`CxCancelEntries`, `CxCoordinateIso`, `CxTensor`, and `CxDual`: expanding vertices of `K`,
cancelling an invertible entry `(p, q)`, tensoring with any exterior complex `L`, and
comparing against a `Fin`-reindexed model produces an explicit homotopy equivalence with
cardinal drop `2` and exact Schur-complement differential. -/
theorem foamComplexCategory_local_reidemeister_pipeline
    {A B D : Type uM} [Category.{0} A] [Category.{0} B] [Category.{0} D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    (T : Pairing A B D) (K : Cx A) (L : Cx B)
    (Y : K.X.ι → Mat_ A) (ev : ∀ i, (Mat_.embedding A).obj (K.X.X i) ≅ Y i)
    (p q : (expandedX K Y).ι) (hpq : p ≠ q)
    (hq : (expand K Y ev).deg q = (expand K Y ev).deg p + 1)
    (ep : (expand K Y ev).X.X p ≅ (expand K Y ev).X.X q)
    (hep : (expand K Y ev).d p q = ep.hom) :
    Nonempty (HEquiv (T.tensor K L)
      (T.tensor (entryPivot (expand K Y ev) p q hpq hq ep hep).complex L)) ∧
    Fintype.card (entryPivot (expand K Y ev) p q hpq hq ep hep).complex.X.ι =
      (∑ i : K.X.ι, Fintype.card (Y i).ι) - 2 ∧
    (∀ i : (MatIndex.complement (expand K Y ev).X p q).ι,
      (entryPivot (expand K Y ev) p q hpq hq ep hep).homotopyEquiv.hom.f i.val i =
          𝟙 ((MatIndex.complement (expand K Y ev).X p q).X i) ∧
        (entryPivot (expand K Y ev) p q hpq hq ep hep).homotopyEquiv.inv.f i i.val =
          𝟙 ((MatIndex.complement (expand K Y ev).X p q).X i)) :=
  ⟨⟨T.tensorHEquiv (expandThenCancelHEquiv K Y ev p q hpq hq ep hep) (HEquiv.refl L)⟩,
    expandThenCancel_card K Y ev p q hpq hq ep hep,
    entryPivot_diagonal (expand K Y ev) p q hpq hq ep hep⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.Cx.FoamComplexCategoryAssembly
