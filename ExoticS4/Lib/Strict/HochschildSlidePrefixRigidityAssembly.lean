/-
Library assembly of cofree string cochains, product totalization towers, completed tower
cohomology, Hochschild cochain towers, ungraded and quantum-graded derived natural
transformation rigidity, Khovanov dot-algebra unipotent rigidity, shifted left-bar transfer signs,
slide operations, normalized endpoint coherence, signed movie and marked prefixes, cyclic trace
slide words, homological layer upper bounds, and cyclic quantum support bounds
(Route S K.0, K.2, K.2q, F.6a, K.9; Paper F §2.2, §3.2, §5.7, l.1324–1394, 1483–1491, 2564–2598;
Paper X l.4342–4343, 5857–5864).
-/
module

public import ExoticS4.Lib.Strict.Cofree
public import ExoticS4.Lib.Strict.Totalization
public import ExoticS4.Lib.Strict.TowerCohomology
public import ExoticS4.Lib.Strict.Hochschild
public import ExoticS4.Lib.Strict.NatTrans
public import ExoticS4.Lib.Strict.QGraded
public import ExoticS4.Lib.Strict.DotAlgebra
public import ExoticS4.Lib.Strict.BarTransferSigns
public import ExoticS4.Lib.Strict.SlideOperations
public import ExoticS4.Lib.Strict.SlideEndCoherence
public import ExoticS4.Lib.Strict.SlideMoviePrefix
public import ExoticS4.Lib.Strict.SlideMarkedPrefix
public import ExoticS4.Lib.Strict.TraceSlideWords
public import ExoticS4.Lib.Strict.TraceLayerUpperBound
public import ExoticS4.Lib.Strict.TraceQuantumSupport

/-!
# Hochschild, Slide-Prefix, Dot-Algebra, and Cyclic-Trace Rigidity Assembly

This library assembly combines fifteen Hochschild-tower, derived natural transformation rigidity,
Khovanov dot-algebra, shifted-bar slide-prefix coherence, and cyclic trace slide-word/support-bound
modules of `ExoticS4/Lib/Strict/` into five sections:

1. **Section 1 — Cofree String Cochains, Product Totalization Towers & Tower Cohomology**
   (`Cofree`, `Totalization`, `TowerCohomology`):
   functorial calculus of `Fam.Hom`, `Fam.cofreeMap`, `Fam.iterMap`, `Fam.iterSub`, `Fam.pre`,
   `Fam.next`, and `LinCat.reverse` / `Coeff.reverse` duality; tower morphisms `TowerHom` and
   homotopies `TowerHomotopy` descending functorially to `Tower.Cohomology`; column-zero
   cohomology `Col0Cohomology`, the edge homomorphism `edgeMap0 : T.H0 →ₗ[k] Col0Cohomology T`,
   complete cohomological rigidity (`cohomology_subsingleton_of_negExact`, injectivity of
   `edgeMap0`, exact identification of its range with `col0KerDelta`, and the canonical linear
   equivalence `H0EquivCol0KerDelta`); and the bundled `TowerCohomologyRigidityPackage`.
2. **Section 2 — Hochschild Cochain Towers, Derived Natural Transformations, Q-Graded Rigidity &
   Khovanov Dot-Algebra Rigidity**
   (`Hochschild`, `NatTrans`, `QGraded`, `DotAlgebra`):
   bimodule morphisms `CoeffHom` lifting functorially to `TowerHom` and `Tower.Cohomology`;
   direct bridge `noNegHom_of_noNegHomQ` (passing from bigraded `NoNegHomQ` to ungraded
   `NoNegHom` via finite homogeneous projections); quantum shift automorphisms of `C.grLin` and
   `(qCoeff hC U V).tower`; cohomological rigidity for `natCoeff` and `qCoeff`; complete algebraic
   calculus of Khovanov's `T = 0` dot algebra (`dot₀_comp_dot₀_eq_zero`, commutativity of dots,
   the dot-commutant algebra, scalar identification of lowest-degree-preserving dot-commuting
   endomorphisms, and unipotent rigidity); and the bundled `HochschildRigidityPackage`,
   `QuantumGradedRigidityPackage`, and `DotAlgebraRigidityPackage`.
3. **Section 3 — Shifted Left-Bar Transfer Signs, Slide Operations & Normalized Endpoint Coherence**
   (`BarTransferSigns`, `SlideOperations`, `SlideEndCoherence`, `SlideMoviePrefix`,
   `SlideMarkedPrefix`):
   arithmetic and mod-4 periodicity of `EndpointBar.liftSign`; explicit arity-one and arity-two
   formulas for `EndpointBar.operations` matching `Coeff.delta_one_apply` and
   `BarHigher.endpointResidual_pair`; linearity and exterior-composition functoriality for both
   `slideOperationsOfCochain` and `EndpointBar.operations`; tower inclusion `normalizedTowerIncl`,
   negative cohomology vanishing of `normalizedTower`, and the exact biconditional detecting
   `(normalizedTower U V hC).H0` classes via projected object maps (uniting `model_d_eq_zero` with
   `normalized_classOf_eq_of_project_eq`); full additive and compositional category calculus of
   `SignedObjectSlide` and `SignedMoviePrefix`; and the bundled `SignedSlidePrefixPackage` and
   `NormalizedEndpointCoherencePackage`.
4. **Section 4 — Cyclic Trace Slide Words, Tensor Passages, Layer Upper Bounds & Quantum Support**
   (`TraceSlideWords`, `TraceLayerUpperBound`, `TraceQuantumSupport`):
   the general functor-pair bimodule `functorPairBimodule U V` identifying `SignedObjectSlide U V`
   with `Trace.DiskSlide` and turning every `SignedMoviePrefix U V` into `DiskSlide.Passage`s on
   all `DiskArrow`s; word concatenation `Word.append`, length, singletons, multi-factor cyclic cut
   invariance, tensor-passage laws, and retract-passage uniqueness; generalization of
   `diagonal_quantum_zero` to arbitrary bimodules and twisted diagonals; automatic `CohHLE 0` and
   quantum support bounds derived from `QTransferData`; and the bundled
   `CyclicTraceSlideWordPackage` and `TraceSupportBoundPackage`.
5. **Section 5 — Combined Hochschild, Slide-Prefix & Cyclic-Trace Rigidity Assembly**:
   bundled structures `HochschildSlidePrefixMaster`, `CyclicTraceSlideSupportMaster`, and
   `HochschildSlidePrefixRigidityMaster`, together with combined synthesis theorems across
   fifteen modules.
-/

@[expose] public noncomputable section

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Lib.Strict.HochschildSlidePrefixRigidityAssembly

open TensorProduct DirectSum CategoryTheory
open ExoticS4 ExoticS4.DGCat ExoticS4.Strict ExoticS4.Strict.EndpointBar
open ExoticS4.Strict.Trace ExoticS4.Gl2

/-! ## 1. Cofree String Cochains, Product Totalization Towers & Tower Cohomology -/

section CofreeFamilyCalculus

variable {k : Type} [CommRing k] {C : LinCat k}

/-- Identity morphism on a family of `k`-modules over `C`. -/
def famId (W : Fam C) : Fam.Hom W W := fun _ => LinearMap.id

/-- Composition of morphisms of families over `C`. -/
def famComp {W₁ W₂ W₃ : Fam C} (g : Fam.Hom W₂ W₃) (f : Fam.Hom W₁ W₂) : Fam.Hom W₁ W₃ :=
  fun a => (g a).comp (f a)

@[simp] theorem famId_apply (W : Fam C) (a : C.Obj) (x : W.X a) :
    famId W a x = x := rfl

@[simp] theorem famComp_apply {W₁ W₂ W₃ : Fam C} (g : Fam.Hom W₂ W₃) (f : Fam.Hom W₁ W₂)
    (a : C.Obj) (x : W₁.X a) :
    famComp g f a x = g a (f a x) := rfl

theorem famComp_id_left {W₁ W₂ : Fam C} (f : Fam.Hom W₁ W₂) :
    famComp (famId W₂) f = f := by
  funext a; ext x; rfl

theorem famComp_id_right {W₁ W₂ : Fam C} (f : Fam.Hom W₁ W₂) :
    famComp f (famId W₁) = f := by
  funext a; ext x; rfl

theorem famComp_assoc {W₁ W₂ W₃ W₄ : Fam C} (h : Fam.Hom W₃ W₄) (g : Fam.Hom W₂ W₃)
    (f : Fam.Hom W₁ W₂) :
    famComp (famComp h g) f = famComp h (famComp g f) := by
  funext a; ext x; rfl

/-- `cofreeMap` preserves the identity family morphism. -/
theorem cofreeMap_id (W : Fam C) : Fam.cofreeMap (famId W) = famId W.cofree := by
  funext a; ext φ; rfl

/-- `iterMap` preserves the identity family morphism at every iteration depth. -/
theorem iterMap_id (W : Fam C) (s : ℕ) : Fam.iterMap (famId W) s = famId (W.iter s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change Fam.cofreeMap (Fam.iterMap (famId W) s) = famId (W.iter s).cofree
    rw [ih, cofreeMap_id]

/-- Pointwise evaluation of `iterMap (famId W)`. -/
@[simp] theorem iterMap_id_apply (W : Fam C) (s : ℕ) (a : C.Obj) (φ : (W.iter s).X a) :
    Fam.iterMap (famId W) s a φ = φ := by
  rw [iterMap_id]; rfl

/-- `iterMap` is strictly functorial with respect to `famComp`. -/
theorem iterMap_famComp {W₁ W₂ W₃ : Fam C} (g : Fam.Hom W₂ W₃) (f : Fam.Hom W₁ W₂) (s : ℕ) :
    Fam.iterMap (famComp g f) s = famComp (Fam.iterMap g s) (Fam.iterMap f s) :=
  Fam.iterMap_comp g f s

/-- Iterating `cofree` after one `cofree` step shifts the iteration index by one. -/
theorem iter_cofree_eq (W : Fam C) (n : ℕ) : W.cofree.iter n = W.iter (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fam.iter, ih]

/-- `cofreeSub` is monotone in the family of submodules. -/
theorem cofreeSub_mono {W : Fam C} {S₁ S₂ : ∀ a, Submodule k (W.X a)}
    (h : ∀ a, S₁ a ≤ S₂ a) (a : C.Obj) :
    Fam.cofreeSub S₁ a ≤ Fam.cofreeSub S₂ a :=
  fun _ hφ a' f => h a' (hφ a' f)

/-- `iterSub` is monotone at every string length. -/
theorem iterSub_mono {W : Fam C} {S₁ S₂ : ∀ a, Submodule k (W.X a)}
    (h : ∀ a, S₁ a ≤ S₂ a) (s : ℕ) (a : C.Obj) :
    Fam.iterSub S₁ s a ≤ Fam.iterSub S₂ s a := by
  induction s generalizing a with
  | zero => exact h a
  | succ s ih => exact cofreeSub_mono ih a

/-- `cofreeSub` commutes with finite infima of submodules. -/
theorem cofreeSub_inf {W : Fam C} (S₁ S₂ : ∀ a, Submodule k (W.X a)) (a : C.Obj) :
    Fam.cofreeSub (fun b => S₁ b ⊓ S₂ b) a = Fam.cofreeSub S₁ a ⊓ Fam.cofreeSub S₂ a := by
  ext φ
  simp only [Submodule.mem_inf, Fam.mem_cofreeSub]
  exact ⟨fun h => ⟨fun a' f => (h a' f).left, fun a' f => (h a' f).right⟩,
    fun h a' f => ⟨h.left a' f, h.right a' f⟩⟩

/-- `iterSub` commutes with finite infima at every string length. -/
theorem iterSub_inf {W : Fam C} (S₁ S₂ : ∀ a, Submodule k (W.X a)) (s : ℕ) (a : C.Obj) :
    Fam.iterSub (fun b => S₁ b ⊓ S₂ b) s a = Fam.iterSub S₁ s a ⊓ Fam.iterSub S₂ s a := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    change Fam.cofreeSub (Fam.iterSub (fun b => S₁ b ⊓ S₂ b) s) a = _
    have hfun : Fam.iterSub (fun b => S₁ b ⊓ S₂ b) s =
        fun b => Fam.iterSub S₁ s b ⊓ Fam.iterSub S₂ s b := funext ih
    rw [hfun, cofreeSub_inf]
    rfl

/-- `cofreeSub` of the top submodule family is top. -/
theorem cofreeSub_top (W : Fam C) (a : C.Obj) :
    Fam.cofreeSub (fun b => (⊤ : Submodule k (W.X b))) a = ⊤ :=
  top_unique fun _ _ _ _ => Submodule.mem_top

/-- `iterSub` of the top submodule family is top at every string length. -/
theorem iterSub_top (W : Fam C) (s : ℕ) (a : C.Obj) :
    Fam.iterSub (fun b => (⊤ : Submodule k (W.X b))) s a = ⊤ := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    change Fam.cofreeSub (Fam.iterSub (fun b => (⊤ : Submodule k (W.X b))) s) a = ⊤
    have hfun : Fam.iterSub (fun b => (⊤ : Submodule k (W.X b))) s =
        fun b => (⊤ : Submodule k ((W.iter s).X b)) := funext ih
    rw [hfun, cofreeSub_top]

/-- `cofreeSub` of the bottom submodule family is bottom. -/
theorem cofreeSub_bot (W : Fam C) (a : C.Obj) :
    Fam.cofreeSub (fun b => (⊥ : Submodule k (W.X b))) a = ⊥ := by
  refine bot_unique fun φ hφ => ?_
  rw [Submodule.mem_bot]
  funext a'
  ext f
  exact (Submodule.mem_bot k).mp (hφ a' f)

/-- `iterSub` of the bottom submodule family is bottom at every string length. -/
theorem iterSub_bot (W : Fam C) (s : ℕ) (a : C.Obj) :
    Fam.iterSub (fun b => (⊥ : Submodule k (W.X b))) s a = ⊥ := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    change Fam.cofreeSub (Fam.iterSub (fun b => (⊥ : Submodule k (W.X b))) s) a = ⊥
    have hfun : Fam.iterSub (fun b => (⊥ : Submodule k (W.X b))) s =
        fun b => (⊥ : Submodule k ((W.iter s).X b)) := funext ih
    rw [hfun, cofreeSub_bot]

/-- Precomposition by the zero arrow vanishes identically. -/
theorem pre_zero (W : Fam C) {a a' : C.Obj} (φ : W.cofree.X a) :
    W.pre (0 : C.Hom a a') φ = 0 := by
  funext a''; ext g; simp

/-- Precomposition respects negation in the arrow slot. -/
theorem pre_neg (W : Fam C) {a a' : C.Obj} (f : C.Hom a a') (φ : W.cofree.X a) :
    W.pre (-f) φ = -W.pre f φ := by
  funext a''; ext g; simp

/-- Precomposition respects subtraction in the arrow slot. -/
theorem pre_sub (W : Fam C) {a a' : C.Obj} (f g : C.Hom a a') (φ : W.cofree.X a) :
    W.pre (f - g) φ = W.pre f φ - W.pre g φ := by
  rw [sub_eq_add_neg, W.pre_add, pre_neg, sub_eq_add_neg]

/-- Curried bilinear form of `Fam.pre` as a `k`-linear map from arrows to endomorphisms. -/
def preBilin (W : Fam C) (a a' : C.Obj) :
    C.Hom a a' →ₗ[k] W.cofree.X a →ₗ[k] W.cofree.X a' where
  toFun f := W.pre f
  map_add' f g := LinearMap.ext (W.pre_add f g)
  map_smul' c f := LinearMap.ext (W.pre_smul c f)

@[simp] theorem preBilin_apply (W : Fam C) (a a' : C.Obj) (f : C.Hom a a') (φ : W.cofree.X a) :
    preBilin W a a' f φ = W.pre f φ := rfl

/-- Pointwise evaluation of `Fam.next` on a sum of cochains. -/
theorem next_map_add {W : Fam C} (D : Fam.Hom W W.cofree) (a : C.Obj)
    (φ ψ : W.cofree.X a) :
    Fam.next D a (φ + ψ) = Fam.next D a φ + Fam.next D a ψ :=
  map_add (Fam.next D a) φ ψ

/-- Pointwise evaluation of `Fam.next` on a scalar multiple of a cochain. -/
theorem next_map_smul {W : Fam C} (D : Fam.Hom W W.cofree) (a : C.Obj) (c : k)
    (φ : W.cofree.X a) :
    Fam.next D a (c • φ) = c • Fam.next D a φ :=
  map_smul (Fam.next D a) c φ

/-- Compatibility of `Fam.pre` with `Fam.next`: precomposing the first arrow of `next D φ`
equals applying `next D` to the precomposed cochain. -/
theorem pre_next {W : Fam C} (D : Fam.Hom W W.cofree) {a a' : C.Obj} (f : C.Hom a a')
    (φ : W.cofree.X a) :
    W.cofree.pre f (Fam.next D a φ) = Fam.next D a' (W.pre f φ) := by
  funext a''; ext g : 1
  rw [Fam.pre_apply, Fam.next_apply, Fam.next_apply, Fam.pre_pre, Fam.pre_apply]

/-- Reversing a `LinCat` twice is definitionally involutive. -/
theorem linCat_reverse_reverse (A : LinCat k) : A.reverse.reverse = A := rfl

/-- Reversing a `Coeff` bimodule twice is definitionally involutive. -/
theorem coeff_reverse_reverse {A : LinCat k} (M : Coeff A) : M.reverse.reverse = M := rfl

/-- Degree-`t` exactness of a coefficient bimodule is invariant under arrow reversal. -/
theorem coeff_exact_reverse_iff {A : LinCat k} (M : Coeff A) (t : ℤ) :
    M.reverse.Exact t ↔ M.Exact t :=
  ⟨fun h a b => h b a, fun h b a => h a b⟩

/-- Negative-degree exactness of a coefficient bimodule is invariant under arrow reversal. -/
theorem coeff_negExact_reverse_iff {A : LinCat k} (M : Coeff A) :
    M.reverse.NegExact ↔ M.NegExact :=
  forall₂_congr fun t _ => coeff_exact_reverse_iff M t

end CofreeFamilyCalculus

section TowerMorphismsAndCohomology

variable {k : Type} [CommRing k]

/-- A morphism of product totalization towers: columnwise linear maps preserving degrees and
commuting with both the vertical differential `d` and horizontal differential `δ`. -/
structure TowerHom (T T' : Tower k) where
  /-- The linear map on column `s`. -/
  col : ∀ s, T.E s →ₗ[k] T'.E s
  /-- Compatibility with vertical differentials. -/
  comm_d : ∀ s x, T'.d s (col s x) = col s (T.d s x)
  /-- Compatibility with horizontal differentials. -/
  comm_δ : ∀ s x, T'.δ s (col s x) = col (s + 1) (T.δ s x)
  /-- Preservation of column degrees. -/
  deg_le : ∀ s t x, x ∈ T.deg s t → col s x ∈ T'.deg s t

namespace TowerHom

/-- Identity morphism on a tower. -/
def id (T : Tower k) : TowerHom T T where
  col _ := LinearMap.id
  comm_d _ _ := rfl
  comm_δ _ _ := rfl
  deg_le _ _ _ hx := hx

/-- Composition of tower morphisms. -/
def comp {T₁ T₂ T₃ : Tower k} (g : TowerHom T₂ T₃) (f : TowerHom T₁ T₂) : TowerHom T₁ T₃ where
  col s := (g.col s).comp (f.col s)
  comm_d s x := (g.comm_d s (f.col s x)).trans (congrArg (g.col s) (f.comm_d s x))
  comm_δ s x := (g.comm_δ s (f.col s x)).trans (congrArg (g.col (s + 1)) (f.comm_δ s x))
  deg_le s t x hx := g.deg_le s t _ (f.deg_le s t x hx)

@[simp] theorem id_col (T : Tower k) (s : ℕ) (x : T.E s) : (id T).col s x = x := rfl

@[simp] theorem comp_col {T₁ T₂ T₃ : Tower k} (g : TowerHom T₂ T₃) (f : TowerHom T₁ T₂)
    (s : ℕ) (x : T₁.E s) : (g.comp f).col s x = g.col s (f.col s x) := rfl

/-- The linear map induced by a tower morphism on product totalizations. -/
def totMap {T T' : Tower k} (f : TowerHom T T') : T.Tot →ₗ[k] T'.Tot where
  toFun φ s := f.col s (φ s)
  map_add' φ ψ := funext fun s => map_add (f.col s) (φ s) (ψ s)
  map_smul' c φ := funext fun s => map_smul (f.col s) c (φ s)

@[simp] theorem totMap_apply {T T' : Tower k} (f : TowerHom T T') (φ : T.Tot) (s : ℕ) :
    f.totMap φ s = f.col s (φ s) := rfl

theorem totMap_id (T : Tower k) : (id T).totMap = LinearMap.id := by
  ext φ s; rfl

theorem totMap_comp {T₁ T₂ T₃ : Tower k} (g : TowerHom T₂ T₃) (f : TowerHom T₁ T₂) :
    (g.comp f).totMap = g.totMap.comp f.totMap := by
  ext φ s; rfl

/-- The induced total map commutes with the total differential `D`. -/
theorem totMap_D {T T' : Tower k} (f : TowerHom T T') (φ : T.Tot) :
    T'.D (f.totMap φ) = f.totMap (T.D φ) := by
  funext s
  cases s with
  | zero =>
    rw [T'.D_zero, totMap_apply, totMap_apply, T.D_zero, f.comm_d]
  | succ s =>
    rw [T'.D_succ, totMap_apply, totMap_apply, totMap_apply, T.D_succ, map_add, map_smul,
      f.comm_d, f.comm_δ]

/-- The induced total map preserves total degree `n`. -/
theorem totMap_mem_totDeg {T T' : Tower k} (f : TowerHom T T') {n : ℤ} {φ : T.Tot}
    (hφ : φ ∈ T.totDeg n) : f.totMap φ ∈ T'.totDeg n :=
  fun s => f.deg_le s (n - s) (φ s) (hφ s)

/-- The induced total map sends `n`-cycles to `n`-cycles. -/
def mapCycles {T T' : Tower k} (f : TowerHom T T') (n : ℤ) :
    T.cycles n →ₗ[k] T'.cycles n where
  toFun φ := ⟨f.totMap φ.val, f.totMap_mem_totDeg φ.property.left, LinearMap.mem_ker.mpr (by
    rw [f.totMap_D, LinearMap.mem_ker.mp φ.property.right, map_zero])⟩
  map_add' _ _ := Subtype.ext (map_add f.totMap _ _)
  map_smul' _ _ := Subtype.ext (map_smul f.totMap _ _)

/-- The induced map on completed tower cohomology `T.Cohomology n →ₗ[k] T'.Cohomology n`. -/
def mapCohomology {T T' : Tower k} (f : TowerHom T T') (n : ℤ) :
    T.Cohomology n →ₗ[k] T'.Cohomology n :=
  Submodule.mapQ (T.boundaries n) (T'.boundaries n) (f.mapCycles n) (by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ, hDψ⟩
    refine ⟨f.totMap ψ, f.totMap_mem_totDeg hψ, ?_⟩
    exact (f.totMap_D ψ).trans (congrArg f.totMap hDψ))

@[simp] theorem mapCohomology_classOf {T T' : Tower k} (f : TowerHom T T') {n : ℤ}
    (φ : T.cycles n) :
    f.mapCohomology n (T.classOf φ) = T'.classOf (f.mapCycles n φ) := rfl

theorem mapCohomology_id (T : Tower k) (n : ℤ) :
    (id T).mapCohomology n = LinearMap.id := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rfl

theorem mapCohomology_comp {T₁ T₂ T₃ : Tower k} (g : TowerHom T₂ T₃) (f : TowerHom T₁ T₂)
    (n : ℤ) :
    (g.comp f).mapCohomology n = (g.mapCohomology n).comp (f.mapCohomology n) := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rfl

end TowerHom

/-- A homogeneous total chain homotopy between two tower morphisms `f g : TowerHom T T'`. -/
structure TowerHomotopy {T T' : Tower k} (f g : TowerHom T T') where
  /-- The degree-`-1` homotopy on product totalizations. -/
  H : T.Tot →ₗ[k] T'.Tot
  /-- `H` lowers total degree by one. -/
  deg_le : ∀ n φ, φ ∈ T.totDeg n → H φ ∈ T'.totDeg (n - 1)
  /-- Total chain homotopy identity `D' ∘ H + H ∘ D = f - g`. -/
  homotopy : ∀ φ, T'.D (H φ) + H (T.D φ) = f.totMap φ - g.totMap φ

/-- Homotopic tower morphisms induce identical maps on completed tower cohomology in every
degree. -/
theorem TowerHomotopy.mapCohomology_eq {T T' : Tower k} {f g : TowerHom T T'}
    (h : TowerHomotopy f g) (n : ℤ) :
    f.mapCohomology n = g.mapCohomology n := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  change T'.classOf (f.mapCycles n φ) = T'.classOf (g.mapCycles n φ)
  rw [T'.classOf_eq_iff]
  refine ⟨h.H φ.val, h.deg_le n φ.val φ.property.left, ?_⟩
  have hh := h.homotopy φ.val
  rw [LinearMap.mem_ker.mp φ.property.right, map_zero, add_zero] at hh
  exact hh

/-! ### Column-Zero Cohomology and the Edge Isomorphism -/

variable (T : Tower k)

/-- Homogeneous cocycles of degree `t` in column `s` of a tower. -/
def colCycles (s : ℕ) (t : ℤ) : Submodule k (T.E s) :=
  T.deg s t ⊓ LinearMap.ker (T.d s)

/-- Homogeneous coboundaries of degree `t` in column `s` of a tower. -/
def colBoundaries (s : ℕ) (t : ℤ) : Submodule k (colCycles T s t) :=
  ((T.deg s (t - 1)).map (T.d s)).comap (colCycles T s t).subtype

/-- Cohomology of column `s` in degree `t` of a tower. -/
abbrev ColCohomology (s : ℕ) (t : ℤ) : Type :=
  (colCycles T s t) ⧸ (colBoundaries T s t)

/-- The cohomology class of a homogeneous column cocycle. -/
def colClassOf {s : ℕ} {t : ℤ} (x : colCycles T s t) : ColCohomology T s t :=
  Submodule.Quotient.mk x

theorem colClassOf_eq_iff {s : ℕ} {t : ℤ} (x y : colCycles T s t) :
    colClassOf T x = colClassOf T y ↔
      ∃ z ∈ T.deg s (t - 1), T.d s z = (x : T.E s) - (y : T.E s) :=
  Submodule.Quotient.eq (colBoundaries T s t)

theorem colClassOf_eq_zero_iff {s : ℕ} {t : ℤ} (x : colCycles T s t) :
    colClassOf T x = 0 ↔ ∃ z ∈ T.deg s (t - 1), T.d s z = (x : T.E s) :=
  Submodule.Quotient.mk_eq_zero (colBoundaries T s t)

/-- The horizontal map `δ_s` induced on column cohomology `H^t(E_s) →ₗ[k] H^t(E_{s+1})`. -/
def colDeltaMap (s : ℕ) (t : ℤ) : ColCohomology T s t →ₗ[k] ColCohomology T (s + 1) t :=
  Submodule.mapQ (colBoundaries T s t) (colBoundaries T (s + 1) t)
    { toFun := fun x => ⟨T.δ s x.val, T.δ_deg s t x.val x.property.left, LinearMap.mem_ker.mpr (by
        rw [T.d_δ, LinearMap.mem_ker.mp x.property.right, map_zero])⟩
      map_add' := fun _ _ => Subtype.ext (map_add (T.δ s) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (T.δ s) _ _) }
    (by
      rintro ⟨x, hx⟩ ⟨z, hz, hdz⟩
      refine ⟨T.δ s z, T.δ_deg s (t - 1) z hz, ?_⟩
      exact (T.d_δ s z).trans (congrArg (T.δ s) hdz))

@[simp] theorem colDeltaMap_colClassOf {s : ℕ} {t : ℤ} (x : colCycles T s t) :
    colDeltaMap T s t (colClassOf T x) =
      colClassOf T ⟨T.δ s x.val, T.δ_deg s t x.val x.property.left, LinearMap.mem_ker.mpr (by
        rw [T.d_δ, LinearMap.mem_ker.mp x.property.right, map_zero])⟩ := rfl

/-- The kernel of `δ₀` on `H^0(E₀)`: degree-zero classes in column zero whose horizontal
differential vanishes in `H^0(E₁)`. -/
def col0KerDelta : Submodule k (ColCohomology T 0 0) :=
  LinearMap.ker (colDeltaMap T 0 0)

/-- The canonical edge map `H^0(Tot T) →ₗ[k] H^0(E₀)` extracting the column-zero component. -/
def edgeMap0 : T.H0 →ₗ[k] ColCohomology T 0 0 :=
  Submodule.mapQ (T.boundaries 0) (colBoundaries T 0 0)
    { toFun := fun φ => ⟨φ.val 0, by simpa using φ.property.left 0, LinearMap.mem_ker.mpr
        (T.zeroth_of_cocycle (LinearMap.mem_ker.mp φ.property.right)).left⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    (by
      rintro ⟨φ, hφ⟩ ⟨ψ, hψ, hDψ⟩
      refine ⟨ψ 0, by simpa using hψ 0, ?_⟩
      have h0 := congrFun hDψ 0
      simpa [Tower.D_zero] using h0)

@[simp] theorem edgeMap0_classOf (φ : T.cycles 0) :
    edgeMap0 T (T.classOf φ) =
      colClassOf T ⟨φ.val 0, by simpa using φ.property.left 0, LinearMap.mem_ker.mpr
        (T.zeroth_of_cocycle (LinearMap.mem_ker.mp φ.property.right)).left⟩ := rfl

/-- The edge map `H^0(Tot T) → H^0(E₀)` always lands inside `ker(δ₀ : H^0(E₀) → H^0(E₁))`. -/
theorem edgeMap0_mem_col0KerDelta (ξ : T.H0) :
    edgeMap0 T ξ ∈ col0KerDelta T := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  change colDeltaMap T 0 0 (edgeMap0 T (T.classOf φ)) = 0
  rw [edgeMap0_classOf, colDeltaMap_colClassOf, colClassOf_eq_zero_iff]
  refine ⟨φ.val 1, by simpa using φ.property.left 1, ?_⟩
  exact (T.zeroth_of_cocycle (LinearMap.mem_ker.mp φ.property.right)).right.symm

/-- Corestriction of the edge map to `ker(δ₀)`. -/
def edgeMap0ToKer : T.H0 →ₗ[k] col0KerDelta T :=
  (edgeMap0 T).codRestrict (col0KerDelta T) (edgeMap0_mem_col0KerDelta T)

/-- Negative-degree tower cohomology is subsingleton (zero) under `T.NegExact`. -/
theorem cohomology_subsingleton_of_negExact (h : T.NegExact) {n : ℤ} (hn : n < 0) :
    Subsingleton (T.Cohomology n) := by
  refine Subsingleton.intro fun ξ η => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  rw [show Submodule.Quotient.mk φ = T.classOf φ from rfl,
    show Submodule.Quotient.mk ψ = T.classOf ψ from rfl,
    T.classOf_eq_zero_of_neg h hn φ, T.classOf_eq_zero_of_neg h hn ψ]

/-- Injectivity of `edgeMap0` when `H^{-s}(E_s) = 0` for all `s ≥ 1`. -/
theorem edgeMap0_injective_of_colExact (hex : ∀ s : ℕ, 1 ≤ s → T.ColExact s (-s)) :
    Function.Injective (edgeMap0 T) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  change edgeMap0 T (T.classOf φ) = 0 at hξ
  rw [edgeMap0_classOf, colClassOf_eq_zero_iff] at hξ
  obtain ⟨y, hy, hdy⟩ := hξ
  have hy' : y ∈ T.deg 0 (-1) := by simpa using hy
  obtain ⟨ψ, hψ, hDψ, -⟩ :=
    T.exists_primitive_of_zeroth φ.property.left (LinearMap.mem_ker.mp φ.property.right) hex hy' hdy
  exact (T.classOf_eq_zero_iff φ).mpr ⟨ψ, hψ, hDψ⟩

/-- Surjectivity of `edgeMap0ToKer` when `H^{1-s}(E_s) = 0` for all `s ≥ 2`. -/
theorem edgeMap0ToKer_surjective_of_colExact (hex : ∀ s : ℕ, 2 ≤ s → T.ColExact s (1 - s)) :
    Function.Surjective (edgeMap0ToKer T) := by
  rintro ⟨η, hη⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  change colDeltaMap T 0 0 (colClassOf T x) = 0 at hη
  rw [colDeltaMap_colClassOf, colClassOf_eq_zero_iff] at hη
  obtain ⟨y, hy, hdy⟩ := hη
  have hy' : y ∈ T.deg 1 (-1) := by simpa using hy
  obtain ⟨φ, hφ, hDφ, hφ0⟩ :=
    T.exists_cocycle_extending hex x.property.left (LinearMap.mem_ker.mp x.property.right) hy'
      hdy.symm
  refine ⟨T.classOf ⟨φ, hφ, LinearMap.mem_ker.mpr hDφ⟩, Subtype.ext ?_⟩
  change edgeMap0 T (T.classOf ⟨φ, hφ, LinearMap.mem_ker.mpr hDφ⟩) = colClassOf T x
  rw [edgeMap0_classOf, colClassOf_eq_iff]
  refine ⟨0, zero_mem _, ?_⟩
  change T.d 0 0 = φ 0 - x.val
  rw [map_zero, hφ0, sub_self]

/-- The image of `edgeMap0` equals `col0KerDelta` whenever `H^{1-s}(E_s) = 0` for `s ≥ 2`. -/
theorem edgeMap0_range_eq_col0KerDelta (hex : ∀ s : ℕ, 2 ≤ s → T.ColExact s (1 - s)) :
    LinearMap.range (edgeMap0 T) = col0KerDelta T := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, rfl⟩
    exact edgeMap0_mem_col0KerDelta T ξ
  · intro η hη
    obtain ⟨ξ, hξ⟩ := edgeMap0ToKer_surjective_of_colExact T hex ⟨η, hη⟩
    exact ⟨ξ, congrArg Subtype.val hξ⟩

/-- Under `T.NegExact`, the edge homomorphism yields a canonical `k`-linear isomorphism
`T.H0 ≃ₗ[k] col0KerDelta T`. -/
def H0EquivCol0KerDelta (h : T.NegExact) : T.H0 ≃ₗ[k] col0KerDelta T :=
  LinearEquiv.ofBijective (edgeMap0ToKer T)
    ⟨fun _ _ hxy => edgeMap0_injective_of_colExact T (fun s hs => h s (-s) (by omega))
        (congrArg Subtype.val hxy),
      edgeMap0ToKer_surjective_of_colExact T (fun s hs => h s (1 - s) (by omega))⟩

@[simp] theorem H0EquivCol0KerDelta_apply_val (h : T.NegExact) (ξ : T.H0) :
    ((H0EquivCol0KerDelta T h ξ : col0KerDelta T) : ColCohomology T 0 0) = edgeMap0 T ξ := rfl

/-- Bundled cohomological rigidity package for a product totalization tower `T` satisfying
`T.NegExact` (`Cofree`, `Totalization`, `TowerCohomology`). -/
structure TowerCohomologyRigidityPackage (T : Tower k) where
  /-- Negative-degree column exactness. -/
  negExact : T.NegExact
  /-- Negative-degree total cohomology vanishes. -/
  neg_subsingleton : ∀ n : ℤ, n < 0 → Subsingleton (T.Cohomology n)
  /-- The edge map `H^0(Tot T) → H^0(E₀)` is injective. -/
  edge_injective : Function.Injective (edgeMap0 T)
  /-- The image of the edge map is precisely `ker(δ₀ : H^0(E₀) → H^0(E₁))`. -/
  edge_range : LinearMap.range (edgeMap0 T) = col0KerDelta T
  /-- Canonical linear equivalence `H^0(Tot T) ≃ₗ[k] ker(δ₀)`. -/
  h0Equiv : T.H0 ≃ₗ[k] col0KerDelta T

/-- Construct the canonical `TowerCohomologyRigidityPackage` from `T.NegExact`. -/
def TowerCohomologyRigidityPackage.ofNegExact (T : Tower k) (h : T.NegExact) :
    TowerCohomologyRigidityPackage T where
  negExact := h
  neg_subsingleton _ hn := cohomology_subsingleton_of_negExact T h hn
  edge_injective := edgeMap0_injective_of_colExact T (fun s hs => h s (-s) (by omega))
  edge_range := edgeMap0_range_eq_col0KerDelta T (fun s hs => h s (1 - s) (by omega))
  h0Equiv := H0EquivCol0KerDelta T h

end TowerMorphismsAndCohomology

/-! ## 2. Hochschild Cochains, Derived Natural Transformations, Q-Graded & Dot-Algebra Rigidity -/

section HochschildBimoduleFunctoriality

variable {k : Type} [CommRing k] {C : LinCat k}

/-- A strict morphism of `C`-`C`-bimodule complexes `Coeff C`. -/
structure CoeffHom (M M' : Coeff C) where
  /-- Family morphisms `M.B a → M'.B a` for each contravariant object `a`. -/
  app : ∀ a, Fam.Hom (M.B a) (M'.B a)
  /-- Compatibility with left `C`-actions. -/
  comm_l : ∀ a {b b'} (g : C.Hom b b') (x : (M.B a).X b),
    app a b' (M.l a g x) = M'.l a g (app a b x)
  /-- Compatibility with right `C`-actions. -/
  comm_r : ∀ {a a'} b (f : C.Hom a a') (x : (M.B a').X b),
    app a b (M.r b f x) = M'.r b f (app a' b x)
  /-- Compatibility with internal differentials. -/
  comm_d : ∀ a b (x : (M.B a).X b),
    M'.d a b (app a b x) = app a b (M.d a b x)
  /-- Preservation of homological degrees. -/
  deg_le : ∀ a b t x, x ∈ M.deg a b t → app a b x ∈ M'.deg a b t

namespace CoeffHom

/-- Identity morphism on a `Coeff C`. -/
def id (M : Coeff C) : CoeffHom M M where
  app a := famId (M.B a)
  comm_l _ {_ _} _ _ := rfl
  comm_r {_ _} _ _ _ := rfl
  comm_d _ _ _ := rfl
  deg_le _ _ _ _ hx := hx

/-- Composition of morphisms of `Coeff C`. -/
def comp {M₁ M₂ M₃ : Coeff C} (ψ : CoeffHom M₂ M₃) (φ : CoeffHom M₁ M₂) : CoeffHom M₁ M₃ where
  app a := famComp (ψ.app a) (φ.app a)
  comm_l a {_ _} g x := by
    change ψ.app a _ (φ.app a _ (M₁.l a g x)) = _
    rw [φ.comm_l, ψ.comm_l]; rfl
  comm_r {_ _} b f x := by
    change ψ.app _ b (φ.app _ b (M₁.r b f x)) = _
    rw [φ.comm_r, ψ.comm_r]; rfl
  comm_d a b x := by
    change M₃.d a b (ψ.app a b (φ.app a b x)) = ψ.app a b (φ.app a b (M₁.d a b x))
    rw [ψ.comm_d, φ.comm_d]
  deg_le a b t x hx := ψ.deg_le a b t _ (φ.deg_le a b t x hx)

private theorem comm_D0 {M M' : Coeff C} (φ : CoeffHom M M') (a b : C.Obj) (x : (M.B a).X b) :
    M'.D0 a b (φ.app a b x) = Fam.cofreeMap (φ.app a) b (M.D0 a b x) := by
  funext b'; ext g : 1
  change -M'.l a g (φ.app a b x) = φ.app a b' (-M.l a g x)
  rw [map_neg, φ.comm_l]

private theorem comm_Ds {M M' : Coeff C} (φ : CoeffHom M M') (a : C.Obj) (s : ℕ) :
    ∀ b (x : ((M.B a).iter s).X b),
      M'.Ds a s b (Fam.iterMap (φ.app a) s b x) =
        Fam.iterMap (φ.app a) (s + 1) b (M.Ds a s b x) := by
  induction s with
  | zero => exact φ.comm_D0 a
  | succ s ih =>
    intro b x
    exact Fam.next_cofreeMap (M.Ds a s) (M'.Ds a s) (Fam.iterMap (φ.app a) s) ih b x

/-- A bimodule morphism `CoeffHom M M'` induces a `TowerHom M.tower M'.tower`. -/
def toTowerHom {M M' : Coeff C} (φ : CoeffHom M M') : TowerHom M.tower M'.tower where
  col s :=
    { toFun := fun ψ a => Fam.iterMap (φ.app a) s a (ψ a)
      map_add' := fun ψ₁ ψ₂ => funext fun a => map_add (Fam.iterMap (φ.app a) s a) _ _
      map_smul' := fun c ψ => funext fun a => map_smul (Fam.iterMap (φ.app a) s a) c _ }
  comm_d s ψ := by
    funext a
    change Fam.iterMap (M'.d a) s a (Fam.iterMap (φ.app a) s a (ψ a)) =
      Fam.iterMap (φ.app a) s a (Fam.iterMap (M.d a) s a (ψ a))
    rw [Fam.iterMap_comp_apply, Fam.iterMap_comp_apply]
    congr 2
    funext b; ext x; exact φ.comm_d a b x
  comm_δ s ψ := by
    funext a
    have h0 : M'.δ0 s (fun a => Fam.iterMap (φ.app a) s a (ψ a)) a =
        Fam.iterMap (φ.app a) (s + 1) a (M.δ0 s ψ a) := by
      funext a'; ext f : 1
      change Fam.iterMap (M'.rho f) s a' (Fam.iterMap (φ.app a') s a' (ψ a')) =
        Fam.iterMap (φ.app a) s a' (Fam.iterMap (M.rho f) s a' (ψ a'))
      rw [Fam.iterMap_comp_apply, Fam.iterMap_comp_apply]
      congr 2
      funext b; ext x; exact (φ.comm_r b f x).symm
    have h1 : M'.δ1 s (fun a => Fam.iterMap (φ.app a) s a (ψ a)) a =
        Fam.iterMap (φ.app a) (s + 1) a (M.δ1 s ψ a) :=
      φ.comm_Ds a s a (ψ a)
    change M'.δ0 s (fun a => Fam.iterMap (φ.app a) s a (ψ a)) a +
        M'.δ1 s (fun a => Fam.iterMap (φ.app a) s a (ψ a)) a =
      Fam.iterMap (φ.app a) (s + 1) a (M.δ0 s ψ a + M.δ1 s ψ a)
    rw [map_add, h0, h1]
  deg_le s t ψ hψ a :=
    Fam.iterMap_mem (φ.app a) (fun b x hx => φ.deg_le a b t x hx) s a (ψ a) (hψ a)

/-- Functoriality of `CoeffHom.toTowerHom` on identities. -/
theorem toTowerHom_id (M : Coeff C) : (id M).toTowerHom = TowerHom.id M.tower := by
  cases h : (id M).toTowerHom with
  | mk col _ _ _ =>
    have hcol : col = (TowerHom.id M.tower).col := by
      funext s
      apply LinearMap.ext
      intro ψ
      funext a
      have hc := congrArg (fun th : TowerHom M.tower M.tower => th.col s ψ a) h
      simpa [toTowerHom, id, iterMap_id_apply] using hc.symm
    cases hcol; rfl

/-- Functoriality of `CoeffHom.toTowerHom` on compositions. -/
theorem toTowerHom_comp {M₁ M₂ M₃ : Coeff C} (ψ : CoeffHom M₂ M₃) (φ : CoeffHom M₁ M₂) :
    (ψ.comp φ).toTowerHom.totMap = ψ.toTowerHom.totMap.comp φ.toTowerHom.totMap := by
  apply LinearMap.ext
  intro θ
  funext s a
  rw [TowerHom.totMap_apply, LinearMap.comp_apply, TowerHom.totMap_apply, TowerHom.totMap_apply]
  change Fam.iterMap (famComp (ψ.app a) (φ.app a)) s a (θ s a) =
    Fam.iterMap (ψ.app a) s a (Fam.iterMap (φ.app a) s a (θ s a))
  exact (Fam.iterMap_comp_apply (ψ.app a) (φ.app a) s a (θ s a)).symm

/-- Induced linear map on Hochschild tower cohomology. -/
def mapCohomology {M M' : Coeff C} (φ : CoeffHom M M') (n : ℤ) :
    M.tower.Cohomology n →ₗ[k] M'.tower.Cohomology n :=
  φ.toTowerHom.mapCohomology n

theorem mapCohomology_comp {M₁ M₂ M₃ : Coeff C} (ψ : CoeffHom M₂ M₃) (φ : CoeffHom M₁ M₂)
    (n : ℤ) :
    (ψ.comp φ).mapCohomology n = (ψ.mapCohomology n).comp (φ.mapCohomology n) := by
  apply LinearMap.ext
  intro ξ
  obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  change M₃.tower.classOf ((ψ.comp φ).toTowerHom.mapCycles n θ) =
    M₃.tower.classOf (ψ.toTowerHom.mapCycles n (φ.toTowerHom.mapCycles n θ))
  congr 1
  apply Subtype.ext
  exact LinearMap.congr_fun (toTowerHom_comp ψ φ) θ.val

end CoeffHom

/-- Two degree-zero Hochschild cocycles represent the same class in `M.tower.H0` if and only if
their zeroth components differ objectwise by degree-`-1` coboundaries, under `M.NegExact` and
projectivity of arrow modules. -/
theorem coeff_classOf_eq_iff_zeroth [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (M : Coeff C) (h : M.NegExact) (φ ψ : M.tower.cycles 0) :
    M.tower.classOf φ = M.tower.classOf ψ ↔
      ∀ a, ∃ y ∈ M.deg a a (-1), M.d a a y = φ.val 0 a - ψ.val 0 a := by
  constructor
  · intro heq a
    obtain ⟨θ, hθ, hDθ⟩ := (M.tower.classOf_eq_iff φ ψ).mp heq
    refine ⟨θ 0 a, ?_, ?_⟩
    · have h0 : θ 0 a ∈ M.deg a a (0 - 1 - (0 : ℕ)) := hθ 0 a
      simpa only [Nat.cast_zero, sub_zero, zero_sub] using h0
    · have h0 := congrFun (congrFun hDθ 0) a
      rw [Tower.D_zero] at h0
      exact h0
  · intro h0
    rw [M.tower.classOf_eq_iff]
    exact M.exists_primitive_of_zeroth h (sub_mem φ.property.left ψ.property.left)
      (by simp [LinearMap.mem_ker.mp φ.property.right, LinearMap.mem_ker.mp ψ.property.right]) h0

/-- Bundled rigidity package for a Hochschild coefficient bimodule `M : Coeff C` with projective
arrow modules and negative-degree exactness (`Hochschild`, `TowerCohomology`). -/
structure HochschildRigidityPackage [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (M : Coeff C) where
  /-- Negative-degree exactness of `M`. -/
  negExact : M.NegExact
  /-- Tower-level cohomological rigidity package. -/
  towerRigidity : TowerCohomologyRigidityPackage M.tower
  /-- Objectwise coboundary criterion for equality in `M.tower.H0`. -/
  classOf_eq_iff : ∀ φ ψ : M.tower.cycles 0,
    M.tower.classOf φ = M.tower.classOf ψ ↔
      ∀ a, ∃ y ∈ M.deg a a (-1), M.d a a y = φ.val 0 a - ψ.val 0 a
  /-- Naturality up to coboundaries lifts to a degree-zero Hochschild cocycle. -/
  exists_cocycle_of_natural :
    ∀ (x : ∀ a, (M.B a).X a), (∀ a, x a ∈ M.deg a a 0) → (∀ a, M.d a a (x a) = 0) →
      (∀ a a' (f : C.Hom a a'),
        ∃ y ∈ M.deg a a' (-1), M.d a a' y = M.r a' f (x a') - M.l a f (x a)) →
      ∃ φ ∈ M.tower.totDeg 0, M.tower.D φ = 0 ∧ φ 0 = x

/-- Construct the canonical `HochschildRigidityPackage` from `M.NegExact`. -/
def HochschildRigidityPackage.ofNegExact [∀ a b : C.Obj, Module.Projective k (C.Hom a b)]
    (M : Coeff C) (h : M.NegExact) : HochschildRigidityPackage M where
  negExact := h
  towerRigidity := TowerCohomologyRigidityPackage.ofNegExact M.tower (M.tower_negExact h)
  classOf_eq_iff := coeff_classOf_eq_iff_zeroth M h
  exists_cocycle_of_natural := M.exists_cocycle_of_natural h

end HochschildBimoduleFunctoriality

section NatTransAndQGradedBridge

variable {k : Type} [CommRing k] {C C' : DGCat k}

/-- Projections outside homological degree `t` vanish on `A.hPart t`. -/
theorem proj_eq_zero_of_mem_hPart {A : GComplex k} {t s q : ℤ} (hne : s ≠ t) {x : A.V}
    (hx : x ∈ A.hPart t) : A.proj (s, q) x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => A.proj (s, q) x = 0) hx
    (fun q' y hy => A.proj_of_mem_ne (p := (s, q)) (r := (t, q'))
      (fun e => hne (congrArg Prod.fst e).symm) hy)
    (map_zero _) (fun y z hy hz => by rw [map_add, hy, hz, add_zero])

/-- **Bigraded-to-ungraded rigidity bridge**: the bigraded vanishing hypothesis `NoNegHomQ U V`
implies the ungraded vanishing hypothesis `NoNegHom U V`, by decomposing each element of
`hPart t` into finitely many homogeneous projections and lifting term-by-term. -/
theorem noNegHom_of_noNegHomQ {U V : DGFunctor C C'} (hQ : NoNegHomQ U V) :
    NoNegHom U V := by
  intro a b t ht x hx hdx
  let A := C'.Hom (U.obj a) (V.obj b)
  obtain ⟨S, hS⟩ := A.exists_sum_proj x
  have hterm : ∀ p : ℤ × ℤ, ∃ y ∈ A.hPart (t - 1), A.d y = A.proj p x := by
    intro p
    by_cases hp : p.fst = t
    · have hpx : A.proj p x ∈ A.deg t p.snd := hp ▸ A.proj_mem p x
      have hdpx : A.d (A.proj p x) = 0 := by
        rw [A.d_proj_shift, hdx, map_zero]
      obtain ⟨y, hy, hdy⟩ := hQ a b t p.snd ht (A.proj p x) hpx hdpx
      exact ⟨y, Submodule.mem_iSup_of_mem p.snd hy, hdy⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, proj_eq_zero_of_mem_hPart hp hx]
  choose y hy hdy using hterm
  refine ⟨∑ p ∈ S, y p, sum_mem fun p _ => hy p, ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun p _ => hdy p).trans hS.symm

/-- `QTransferData U V` supplies BOTH bigraded `NoNegHomQ U V` and ungraded `NoNegHom U V`. -/
theorem noNegHom_of_qTransferData {U V : DGFunctor C C'} (R : QTransferData U V) :
    NoNegHom U V :=
  noNegHom_of_noNegHomQ R.noNegHom

/-- Auxiliary recursive quantum-label shift on iterated cofree families of `qCoeff`. -/
def qShiftFam (hC : C.IsLinear) (U V : DGFunctor C C') (j : ℤ) (a : C.grLin.Obj) :
    ∀ (s : ℕ) (b : C.grLin.Obj),
      (((qCoeff hC U V).B (a.fst, a.snd + j)).iter s).X (b.fst, b.snd + j) →ₗ[k]
        (((qCoeff hC U V).B a).iter s).X b
  | 0, _ => LinearMap.id
  | s + 1, b =>
    { toFun := fun φ b' =>
        { toFun := fun f =>
            qShiftFam hC U V j a s b' (φ (b'.fst, b'.snd + j) ⟨f.val, by
              have hf := f.property
              change f.val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
              simpa only [add_sub_add_right_eq_sub] using hf⟩)
          map_add' := fun f g => by
            have hadd : (⟨(f + g).val, by
                have hfg := (f + g).property
                change (f + g).val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
                simpa only [add_sub_add_right_eq_sub] using hfg⟩ :
                C.grLin.Hom (b.fst, b.snd + j) (b'.fst, b'.snd + j)) =
              ⟨f.val, by
                change f.val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
                simpa only [add_sub_add_right_eq_sub] using f.property⟩ +
              ⟨g.val, by
                change g.val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
                simpa only [add_sub_add_right_eq_sub] using g.property⟩ := Subtype.ext rfl
            rw [hadd, map_add, map_add]
          map_smul' := fun c f => by
            have hsm : (⟨(c • f).val, by
                have hcf := (c • f).property
                change (c • f).val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
                simpa only [add_sub_add_right_eq_sub] using hcf⟩ :
                C.grLin.Hom (b.fst, b.snd + j) (b'.fst, b'.snd + j)) =
              c • ⟨f.val, by
                change f.val ∈ (C.Hom b.fst b'.fst).deg 0 ((b'.snd + j) - (b.snd + j))
                simpa only [add_sub_add_right_eq_sub] using f.property⟩ := Subtype.ext rfl
            rw [hsm, map_smul, map_smul, RingHom.id_apply] }
      map_add' := fun φ ψ => funext fun b' => LinearMap.ext fun f => by
        exact map_add (qShiftFam hC U V j a s b') _ _
      map_smul' := fun c φ => funext fun b' => LinearMap.ext fun f => by
        exact map_smul (qShiftFam hC U V j a s b') c _ }

/-- Shifting all formal quantum labels by `j : ℤ` on `qCoeff` induces an endomorphism of every
column of `(qCoeff hC U V).tower`. -/
def qShiftColumn (hC : C.IsLinear) (U V : DGFunctor C C') (j : ℤ) (s : ℕ) :
    (qCoeff hC U V).Col s →ₗ[k] (qCoeff hC U V).Col s where
  toFun φ a := qShiftFam hC U V j a s a (φ (a.fst, a.snd + j))
  map_add' _ _ := funext fun a => map_add (qShiftFam hC U V j a s a) _ _
  map_smul' c _ := funext fun a => map_smul (qShiftFam hC U V j a s a) c _

/-- On column `0`, `qShiftColumn` translates the formal quantum label by `+j`. -/
@[simp] theorem qShiftColumn_zero (hC : C.IsLinear) (U V : DGFunctor C C') (j : ℤ)
    (φ : (qCoeff hC U V).Col 0) (a : C.grLin.Obj) :
    qShiftColumn hC U V j 0 φ a = φ (a.fst, a.snd + j) := rfl

/-- Bundled quantum-graded and ungraded derived natural transformation rigidity package
for a pair of dg functors `U V : DGFunctor C C'` out of a linear dg category `C`
(`NatTrans`, `QGraded`, `Hochschild`, `TowerCohomology`). -/
structure QuantumGradedRigidityPackage (hC : C.IsLinear) (U V : DGFunctor C C')
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)] where
  /-- Bigraded negative-degree vanishing. -/
  noNegHomQ : NoNegHomQ U V
  /-- Derived ungraded negative-degree vanishing. -/
  noNegHom : NoNegHom U V
  /-- Full Hochschild rigidity for the ungraded transformation tower. -/
  ungradedRigidity : HochschildRigidityPackage (natCoeff hC U V)
  /-- Full Hochschild rigidity for the quantum-graded transformation tower. -/
  qGradedRigidity : HochschildRigidityPackage (qCoeff hC U V)
  /-- Quantum-graded uniqueness on `H^0`. -/
  qUnique : ∀ {φ : (qCoeff hC U V).tower.Tot},
    φ ∈ (qCoeff hC U V).tower.totDeg 0 → (qCoeff hC U V).tower.D φ = 0 →
    (∀ a : C.Obj × ℤ, ∃ y ∈ (C'.Hom (U.obj a.fst) (V.obj a.fst)).deg (-1) 0,
      (C'.Hom (U.obj a.fst) (V.obj a.fst)).d y = φ 0 a) →
    ∃ ψ ∈ (qCoeff hC U V).tower.totDeg (-1), (qCoeff hC U V).tower.D ψ = φ
  /-- Quantum-graded existence from homotopy-natural `(0,0)` components. -/
  qExists : ∀ (x : ∀ a : C.Obj × ℤ, (C'.Hom (U.obj a.fst) (V.obj a.fst)).V),
    (∀ a, x a ∈ (C'.Hom (U.obj a.fst) (V.obj a.fst)).deg 0 0) →
    (∀ a, (C'.Hom (U.obj a.fst) (V.obj a.fst)).d (x a) = 0) →
    (∀ (a a' : C.Obj × ℤ) (f : (C.Hom a.fst a'.fst).V),
      f ∈ (C.Hom a.fst a'.fst).deg 0 (a'.snd - a.snd) →
      ∃ y ∈ (C'.Hom (U.obj a.fst) (V.obj a'.fst)).deg (-1) (a'.snd - a.snd),
        (C'.Hom (U.obj a.fst) (V.obj a'.fst)).d y =
          (C'.comp _ _ _).f (x a' ⊗ₜ (U.map a.fst a'.fst).f f) -
            (C'.comp _ _ _).f ((V.map a.fst a'.fst).f f ⊗ₜ x a)) →
    ∃ φ ∈ (qCoeff hC U V).tower.totDeg 0, (qCoeff hC U V).tower.D φ = 0 ∧ φ 0 = x

/-- Construct `QuantumGradedRigidityPackage` solely from `NoNegHomQ U V`. -/
def QuantumGradedRigidityPackage.ofNoNegHomQ (hC : C.IsLinear) (U V : DGFunctor C C')
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (hQ : NoNegHomQ U V) : QuantumGradedRigidityPackage hC U V where
  noNegHomQ := hQ
  noNegHom := noNegHom_of_noNegHomQ hQ
  ungradedRigidity :=
    HochschildRigidityPackage.ofNegExact (natCoeff hC U V)
      (natCoeff_negExact hC (noNegHom_of_noNegHomQ hQ))
  qGradedRigidity :=
    HochschildRigidityPackage.ofNegExact (qCoeff hC U V) (qCoeff_negExact hC hQ)
  qUnique := qRigidity_unique hC hQ
  qExists := qRigidity_exists hC hQ

/-- Construct `QuantumGradedRigidityPackage` directly from `QTransferData U V`. -/
def QuantumGradedRigidityPackage.ofQTransferData (hC : C.IsLinear) (U V : DGFunctor C C')
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) : QuantumGradedRigidityPackage hC U V :=
  QuantumGradedRigidityPackage.ofNoNegHomQ hC U V R.noNegHom

end NatTransAndQGradedBridge

section DotAlgebraRigidity

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace DotAlgebraCalculus

variable {P : Pigments R} (hT : Transcendental k P.teeVal) (a b : Arc P k O)

/-- The `k`-module `Hom₀(a, b)` in Khovanov's arc category at `T = 0`. -/
abbrev ArcHom₀ : Type _ := (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b

/-- The lowest quantum degree `|O| - c(a, b)` of `Hom₀(a, b)`. -/
def lowestQDeg : ℤ := (Fintype.card O : ℤ) - Arc₀.circles a b

/-- The lowest-quantum-degree submodule of `Hom₀(a, b)`. -/
abbrev lowestSub : Submodule k (ArcHom₀ (P := P) (k := k) a b) :=
  Arc₀.homDeg hT a b (lowestQDeg a b)

/-- Postcomposition by a dot at `p` as a `k`-linear endomorphism of `Hom₀(a, b)`. -/
def dotOp (p : O) : Module.End k (ArcHom₀ (P := P) (k := k) a b) where
  toFun f := f ≫ Arc₀.dot₀ b p
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Linear.smul_comp _ _ _ _ _ _

@[simp] theorem dotOp_apply (p : O) (f : ArcHom₀ (P := P) (k := k) a b) :
    dotOp a b p f = f ≫ Arc₀.dot₀ b p := rfl

/-- Applying the same dot twice vanishes on every dotted basis generator at `T = 0`. -/
theorem dotted₀_comp_dot₀_twice
    (S : Finset (Quotient (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) (p : O) :
    Arc₀.dotted₀ hT a b S ≫ Arc₀.dot₀ b p ≫ Arc₀.dot₀ b p = 0 := by
  classical
  rw [← Category.assoc, Arc₀.dotted₀_comp_dot₀]
  split_ifs with h
  · rw [Limits.zero_comp]
  · rw [Arc₀.dotted₀_comp_dot₀, ite_eq_left (Finset.mem_insert_self _ _)]

include hT in
/-- Every dot operator `dotOp a b p` squares to zero at `T = 0`. -/
theorem dotOp_sq_eq_zero (p : O) :
    dotOp (P := P) (k := k) a b p * dotOp a b p = 0 := by
  refine (Arc₀.dotted₀Basis hT a b).ext fun S => ?_
  rw [Arc₀.dotted₀Basis, Module.Basis.mk_apply, mul_apply_eq_comp, LinearMap.zero_apply,
    dotOp_apply, dotOp_apply, Category.assoc]
  exact dotted₀_comp_dot₀_twice hT a b S p

include hT in
/-- Dot operators at any two points commute on `Hom₀(a, b)`. -/
theorem dotOp_comm (p q : O) :
    dotOp (P := P) (k := k) a b p * dotOp a b q = dotOp a b q * dotOp a b p := by
  classical
  refine (Arc₀.dotted₀Basis hT a b).ext fun S => ?_
  rw [Arc₀.dotted₀Basis, Module.Basis.mk_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    dotOp_apply, dotOp_apply, dotOp_apply, dotOp_apply,
    Arc₀.dotted₀_comp_dot₀, Arc₀.dotted₀_comp_dot₀]
  by_cases hq : Quotient.mk _ q ∈ S <;> by_cases hp : Quotient.mk _ p ∈ S
  · simp [hq, hp]
  · simp [hq, hp, Arc₀.dotted₀_comp_dot₀]
  · simp [hq, hp, Arc₀.dotted₀_comp_dot₀]
  · simp only [ite_eq_right hq, ite_eq_right hp, Arc₀.dotted₀_comp_dot₀]
    by_cases heq : (Quotient.mk (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)) p) =
        Quotient.mk _ q
    · simp [heq]
    · have h1 : Quotient.mk (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)) p ∉
          insert (Quotient.mk _ q) S := by
        simp [heq, hp]
      have h2 : Quotient.mk (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)) q ∉
          insert (Quotient.mk _ p) S := by
        simp [Ne.symm heq, hq]
      rw [ite_eq_right h1, ite_eq_right h2, Finset.insert_comm]

include hT in
/-- Dots on points belonging to the same circle of `a ∪ b̄` act identically on `Hom₀(a, b)`. -/
theorem dotOp_eq_of_sameCycle {p q : O}
    (hpq : (b.perm⁻¹ * a.perm).SameCycle p q) :
    dotOp (P := P) (k := k) a b p = dotOp a b q := by
  classical
  have hmk : (Quotient.mk (Equiv.Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)) p) =
      Quotient.mk _ q := Quotient.sound hpq
  refine (Arc₀.dotted₀Basis hT a b).ext fun S => ?_
  rw [Arc₀.dotted₀Basis, Module.Basis.mk_apply, dotOp_apply, dotOp_apply,
    Arc₀.dotted₀_comp_dot₀, Arc₀.dotted₀_comp_dot₀, hmk]

/-- Given `hT : Transcendental k P.teeVal`, the undotted basis generator `b_∅` is `k`-free
(`c • b_∅ = 0 → c = 0`, even without assuming `Nontrivial k`). -/
theorem scalar_eq_zero_of_smul_undotted {c : k}
    (hc : c • Arc₀.dotted₀ hT a b ∅ = 0) : c = 0 :=
  linearIndependent_iff'.mp (Arc₀.linearIndependent_dotted₀ hT a b) {∅} (fun _ => c)
    (by simpa using hc) ∅ (by simp)

include hT in
/-- Scalar action `c ↦ c • 1` on `Hom₀(a, b)` is injective. -/
theorem smul_id_injective {c₁ c₂ : k}
    (h : c₁ • (LinearMap.id : Module.End k (ArcHom₀ (P := P) (k := k) a b)) =
      c₂ • LinearMap.id) : c₁ = c₂ := by
  apply sub_eq_zero.mp
  apply scalar_eq_zero_of_smul_undotted hT a b
  rw [sub_smul]
  have h0 := LinearMap.congr_fun h (Arc₀.dotted₀ hT a b ∅)
  simpa using sub_eq_zero.mpr h0

/-- An endomorphism commuting with every dot is uniquely determined by its value on `b_∅`. -/
theorem eq_of_comm_dot_of_apply_empty
    (U V : Module.End k (ArcHom₀ (P := P) (k := k) a b))
    (hU : ∀ f p, U (f ≫ Arc₀.dot₀ b p) = U f ≫ Arc₀.dot₀ b p)
    (hV : ∀ f p, V (f ≫ Arc₀.dot₀ b p) = V f ≫ Arc₀.dot₀ b p)
    (h0 : U (Arc₀.dotted₀ hT a b ∅) = V (Arc₀.dotted₀ hT a b ∅)) : U = V := by
  have hUV : ∀ f p, (U - V) (f ≫ Arc₀.dot₀ b p) = (U - V) f ≫ Arc₀.dot₀ b p := by
    intro f p
    simp [hU, hV, Preadditive.sub_comp]
  have hzero : (U - V) (Arc₀.dotted₀ hT a b ∅) = (0 : k) • Arc₀.dotted₀ hT a b ∅ := by
    simp [h0]
  have hsub := Arc₀.eq_smul_of_comm_dot (hT := hT) (U - V) hUV hzero
  rw [zero_smul] at hsub
  exact sub_eq_zero.mp hsub

/-- Every dot-commuting endomorphism preserving the lowest quantum degree is a unique scalar
multiple of the identity. -/
theorem existsUnique_smul_of_comm_dot_of_lowest
    (U : Module.End k (ArcHom₀ (P := P) (k := k) a b))
    (hU : ∀ f p, U (f ≫ Arc₀.dot₀ b p) = U f ≫ Arc₀.dot₀ b p)
    (hdeg : ∀ f ∈ lowestSub hT a b, U f ∈ lowestSub hT a b) :
    ∃! c : k, U = c • LinearMap.id := by
  have hmem : U (Arc₀.dotted₀ hT a b ∅) ∈ Submodule.span k {Arc₀.dotted₀ hT a b ∅} := by
    rw [← Arc₀.homDeg_lowest (hT := hT)]
    exact hdeg _ (by
      change Arc₀.dotted₀ hT a b ∅ ∈ Arc₀.homDeg hT a b ((Fintype.card O : ℤ) - Arc₀.circles a b)
      rw [Arc₀.homDeg_lowest (hT := hT)]
      exact Submodule.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨c, Arc₀.eq_smul_of_comm_dot (hT := hT) U hU hc.symm, fun c' hc' => ?_⟩
  exact smul_id_injective hT a b (hc'.symm.trans
    (Arc₀.eq_smul_of_comm_dot (hT := hT) U hU hc.symm))

/-- Generalized unipotent dot-algebra rigidity: over a reduced ring `k`, if `U` and `V` both
commute with every dot, preserve the lowest quantum degree, and `U - V` is nilpotent, then
`U = V`. -/
theorem eq_of_comm_dot_of_sub_nilpotent [IsReduced k]
    (U V : Module.End k (ArcHom₀ (P := P) (k := k) a b))
    (hU : ∀ f p, U (f ≫ Arc₀.dot₀ b p) = U f ≫ Arc₀.dot₀ b p)
    (hV : ∀ f p, V (f ≫ Arc₀.dot₀ b p) = V f ≫ Arc₀.dot₀ b p)
    (hUdeg : ∀ f ∈ lowestSub hT a b, U f ∈ lowestSub hT a b)
    (hVdeg : ∀ f ∈ lowestSub hT a b, V f ∈ lowestSub hT a b)
    (hnil : IsNilpotent (U - V)) : U = V := by
  obtain ⟨c₁, hc₁, -⟩ := existsUnique_smul_of_comm_dot_of_lowest hT a b U hU hUdeg
  obtain ⟨c₂, hc₂, -⟩ := existsUnique_smul_of_comm_dot_of_lowest hT a b V hV hVdeg
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ (m : ℕ) (x : ArcHom₀ (P := P) (k := k) a b),
      ((U - V) ^ m) x = (c₁ - c₂) ^ m • x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_smul]
      congr 1
      rw [hc₁, hc₂, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_smul]
  have h1 : (c₁ - c₂) ^ n • Arc₀.dotted₀ hT a b ∅ = 0 := by
    rw [← hpow, hn]; rfl
  have h2 : (c₁ - c₂) ^ n = 0 := scalar_eq_zero_of_smul_undotted hT a b h1
  have h3 : c₁ = c₂ := sub_eq_zero.mp (IsReduced.eq_zero _ ⟨n, h2⟩)
  rw [hc₁, hc₂, h3]

/-- The `k`-submodule of `End_k(Hom₀(a, b))` consisting of endomorphisms that commute with every
dot and preserve the lowest quantum degree. -/
def lowestDotCommutant : Submodule k (Module.End k (ArcHom₀ (P := P) (k := k) a b)) where
  carrier := {U | (∀ f p, U (f ≫ Arc₀.dot₀ b p) = U f ≫ Arc₀.dot₀ b p) ∧
    (∀ f ∈ lowestSub hT a b, U f ∈ lowestSub hT a b)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => zero_mem _⟩
  add_mem' := fun hU hV =>
    ⟨fun f p => by simp [hU.left f p, hV.left f p, Preadditive.add_comp],
      fun f hf => add_mem (hU.right f hf) (hV.right f hf)⟩
  smul_mem' := fun c _ hU =>
    ⟨fun f p => by simp [hU.left f p, Linear.smul_comp],
      fun f hf => Submodule.smul_mem _ c (hU.right f hf)⟩

/-- Canonical `k`-linear equivalence `k ≃ₗ[k] lowestDotCommutant hT a b`: the lowest-degree-
preserving dot-commutant is strictly rank-1 scalar multiples of the identity. -/
def scalarEquivLowestDotCommutant :
    k ≃ₗ[k] lowestDotCommutant hT a b :=
  let toComm : k →ₗ[k] lowestDotCommutant hT a b :=
    { toFun := fun c => ⟨c • LinearMap.id,
        ⟨fun f p => by simp [Linear.smul_comp],
          fun f hf => Submodule.smul_mem _ c hf⟩⟩
      map_add' := fun c₁ c₂ => Subtype.ext (add_smul c₁ c₂ LinearMap.id)
      map_smul' := fun r c => Subtype.ext (by
        change (r • c) • (LinearMap.id : Module.End k (ArcHom₀ (P := P) (k := k) a b)) =
          r • (c • LinearMap.id)
        rw [smul_eq_mul, mul_smul]) }
  LinearEquiv.ofBijective toComm
    ⟨fun _ _ h => smul_id_injective hT a b (congrArg Subtype.val h),
      fun ⟨U, hU, hdeg⟩ => by
        obtain ⟨c, hc, -⟩ := existsUnique_smul_of_comm_dot_of_lowest hT a b U hU hdeg
        exact ⟨c, Subtype.ext hc.symm⟩⟩

/-- Bundled Khovanov `T = 0` dot-algebra rigidity package for a pair of arc objects `a, b`
(`DotAlgebra`). -/
structure DotAlgebraRigidityPackage [IsReduced k]
    {P : Pigments R} (hT : Transcendental k P.teeVal) (a b : Arc P k O) where
  /-- Every dot operator squares to zero. -/
  dot_sq_zero : ∀ p : O, dotOp (P := P) (k := k) a b p * dotOp a b p = 0
  /-- All dot operators pairwise commute. -/
  dot_comm : ∀ p q : O,
    dotOp (P := P) (k := k) a b p * dotOp a b q = dotOp a b q * dotOp a b p
  /-- Lowest quantum degree is spanned by the undotted generator `b_∅`. -/
  lowest_span : lowestSub hT a b = Submodule.span k {Arc₀.dotted₀ hT a b ∅}
  /-- Scalar identification of the lowest-degree dot-commutant. -/
  commutantEquiv : k ≃ₗ[k] lowestDotCommutant hT a b
  /-- Unipotent rigidity: dot-commuting, lowest-degree-preserving, unipotent implies identity. -/
  unipotent_eq_one : ∀ (U : Module.End k (ArcHom₀ (P := P) (k := k) a b)),
    (∀ f p, U (f ≫ Arc₀.dot₀ b p) = U f ≫ Arc₀.dot₀ b p) →
    (∀ f ∈ lowestSub hT a b, U f ∈ lowestSub hT a b) →
    IsNilpotent (U - 1) → U = 1

/-- Construct the canonical `DotAlgebraRigidityPackage` for any arc pair `(a, b)` over a
reduced base ring `k`. -/
def DotAlgebraRigidityPackage.mkCanonical [IsReduced k]
    {P : Pigments R} (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    DotAlgebraRigidityPackage hT a b where
  dot_sq_zero := dotOp_sq_eq_zero hT a b
  dot_comm := dotOp_comm hT a b
  lowest_span := Arc₀.homDeg_lowest (hT := hT)
  commutantEquiv := scalarEquivLowestDotCommutant hT a b
  unipotent_eq_one := Arc₀.eq_one_of_comm_dot_of_nilpotent (hT := hT)

end DotAlgebraCalculus

end DotAlgebraRigidity

/-! ## 3. Shifted Left-Bar Transfer Signs, Slide Operations & Normalized Endpoint Coherence -/

section BarTransferSignsAndSlideOperations

variable {k : Type} [CommRing k]

/-- Explicit values and algebraic laws for `EndpointBar.liftSign`. -/
@[simp] theorem liftSign_zero : (liftSign (k := k) 0) = 1 := rfl

@[simp] theorem liftSign_one : (liftSign (k := k) 1) = -1 := by
  simp [liftSign, Tower.sign]

@[simp] theorem liftSign_two : (liftSign (k := k) 2) = -1 := by
  simp [liftSign, Tower.sign]

@[simp] theorem liftSign_three : (liftSign (k := k) 3) = 1 := by
  norm_num [liftSign, Tower.sign]

@[simp] theorem liftSign_four : (liftSign (k := k) 4) = 1 := by
  norm_num [liftSign, Tower.sign]

/-- Every `liftSign n` is a sign (`±1`), so its square is `1`. -/
@[simp] theorem liftSign_mul_self (n : ℕ) : (liftSign (k := k) n) * liftSign n = 1 := by
  induction n with
  | zero => simp [liftSign]
  | succ n ih =>
    rw [liftSign]
    calc
      (Tower.sign (n + 1) : k) * liftSign n * (Tower.sign (n + 1) * liftSign n) =
          (Tower.sign (n + 1) * Tower.sign (n + 1)) * (liftSign n * liftSign n) := by ring
      _ = 1 := by rw [Tower.sign_mul_self, ih, mul_one]

/-- The ratio of consecutive `liftSign` values is `Tower.sign (n + 1)`. -/
theorem liftSign_succ_mul (n : ℕ) :
    (liftSign (k := k) (n + 1)) * liftSign n = Tower.sign (n + 1) := by
  rw [liftSign, mul_assoc, liftSign_mul_self, mul_one]

/-- Multiplying `liftSign (n + 1)` by `Tower.sign (n + 1)` recovers `liftSign n`. -/
theorem tower_sign_mul_liftSign (n : ℕ) :
    (Tower.sign (n + 1) : k) * liftSign (n + 1) = liftSign n := by
  rw [liftSign, ← mul_assoc, Tower.sign_mul_self, one_mul]

/-- `EndpointBar.liftSign` is 4-periodic: `liftSign (n + 4) = liftSign n`. -/
theorem liftSign_add_four (n : ℕ) : (liftSign (k := k) (n + 4)) = liftSign n := by
  rw [liftSign, liftSign, liftSign, liftSign]
  have h1 : (Tower.sign (n + 4) : k) * Tower.sign (n + 3) = -1 := by
    rw [show n + 4 = (n + 3) + 1 by omega, Tower.sign_succ, neg_mul, Tower.sign_mul_self]
  have h2 : (Tower.sign (n + 2) : k) * Tower.sign (n + 1) = -1 := by
    rw [show n + 2 = (n + 1) + 1 by omega, Tower.sign_succ, neg_mul, Tower.sign_mul_self]
  calc
    (Tower.sign (n + 4) : k) * (Tower.sign (n + 3) * (Tower.sign (n + 2) *
        (Tower.sign (n + 1) * liftSign n))) =
        ((Tower.sign (n + 4) : k) * Tower.sign (n + 3)) *
          ((Tower.sign (n + 2) : k) * Tower.sign (n + 1)) * liftSign n := by ring
    _ = (-1) * (-1) * liftSign n := by rw [h1, h2]
    _ = liftSign n := by ring

variable {C D : DGCat k} (U V : DGFunctor C D) (hC : C.IsLinear)

/-- Explicit formula for `Coeff.delta_one_apply` on the reversed transformation bimodule
`EndpointBar.coeff U V hC`, matching the shifted-bar arity-two sign convention. -/
theorem delta_one_endpointCoeff_apply (u : (EndpointBar.coeff U V hC).Col 1)
    {a b c : C.Obj} (f : (C.Hom a b).V) (g : (C.Hom b c).V) :
    (EndpointBar.coeff U V hC).δ 1 u c b g a f =
      D.compL (U.obj a) (V.obj b) (V.obj c) ((V.map b c).f g) (u b a f) -
        (show (D.Hom (U.obj a) (V.obj c)).V from u c a (C.compL a b c g f)) +
        D.compL (U.obj a) (U.obj b) (V.obj c) (u c b g) ((U.map a b).f f) := by
  exact Coeff.delta_one_apply (EndpointBar.coeff U V hC) u (a := c) (b := b) (c := a) g f

/-- Explicit evaluation of `EndpointBar.operations` in arity one on a bar generator. -/
theorem operations_one_gen (z : D.Obj) (φ : (EndpointBar.tower U V hC).Tot)
    (a b : C.Obj) (f : (C.Hom a b).V) (x : ((exteriorHom U z).obj a).V) :
    operations U V hC z φ 1 b (barGen C (exteriorHom U z).obj b a f x) =
      -D.compL z (U.obj a) (V.obj b) (φ 1 b a f) x := by
  change (liftSign 1 : k) • eval U V hC z b 1 b (φ 1 b)
      (barGen C (barT (exteriorHom U z) 0) b a f x) = _
  erw [eval_succ_gen U V hC z b 0 b a (φ 1 b) f x]
  change (liftSign 1 : k) • D.compL z (U.obj a) (V.obj b) (φ 1 b a f) x = _
  rw [liftSign_one, neg_one_smul]

/-- Explicit evaluation of `EndpointBar.operations` in arity two on a two-letter bar generator. -/
theorem operations_two_gen (z : D.Obj) (φ : (EndpointBar.tower U V hC).Tot)
    (a b c : C.Obj) (f : (C.Hom a b).V) (g : (C.Hom b c).V)
    (x : ((exteriorHom U z).obj a).V) :
    operations U V hC z φ 2 c
        (barGen C (barT (exteriorHom U z) 1) c b g (barGen C (exteriorHom U z).obj b a f x)) =
      -D.compL z (U.obj a) (V.obj c) (φ 2 c b g a f) x := by
  change (liftSign 2 : k) • eval U V hC z c 2 c (φ 2 c)
      (barGen C (barT (exteriorHom U z) 1) c b g
        (barGen C (barT (exteriorHom U z) 0) b a f x)) = _
  erw [eval_succ_gen U V hC z c 1 c b (φ 2 c) g _,
    eval_succ_gen U V hC z c 0 b a (φ 2 c b g) f x]
  change (liftSign 2 : k) • D.compL z (U.obj a) (V.obj c) (φ 2 c b g a f) x = _
  rw [liftSign_two, neg_one_smul]

/-- **Arity-Two Transfer Sign-Matching Theorem** (`BarTransferSigns` ↔ `SlideEndCoherence`):
evaluating `operations_endpoint` at `n = 1` on a two-letter bar generator recovers the exact
`BarHigher.endpointResidual_pair` formula for even arrows `f, g` of a linear dg category `C`. -/
theorem operations_endpoint_two_pair (z : D.Obj) {φ : (EndpointBar.tower U V hC).Tot}
    (hφ : φ ∈ (EndpointBar.tower U V hC).totDeg 0)
    (hD : (EndpointBar.tower U V hC).D φ = 0)
    {a b c : C.Obj} (f : (C.Hom a b).V) (g : (C.Hom b c).V)
    (x : ((exteriorHom U z).obj a).V) :
    let T := operations U V hC z φ
    let gen := barGen C (barT (exteriorHom U z) 1) c b g
      (barGen C (exteriorHom U z).obj b a f x)
    ((exteriorHom V z).obj c).d (T 2 c gen) -
      T 2 c ((barT (exteriorHom U z) 2 c).d gen) =
      T 1 c (barGen C (barT (exteriorHom U z) 0) c a (C.compL a b c g f) x) -
        T 1 c (barGen C (barT (exteriorHom U z) 0) c b g ((exteriorHom U z).actL a b f x)) -
        (exteriorHom V z).actL b c g (T 1 b (barGen C (barT (exteriorHom U z) 0) b a f x)) := by
  dsimp only
  have h1 := LinearMap.congr_fun (operations_endpoint U V hC z hφ hD 1 c)
    (barGen C (barT (exteriorHom U z) 1) c b g (barGen C (exteriorHom U z).obj b a f x))
  have hg : (C.Hom b c).sgn g = g :=
    GComplex.sgn_of_mem_hPart_zero _ (hC.mem_hPart b c g)
  exact h1.trans (BarHigher.endpointResidual_pair (operations U V hC z φ) f g hg x)

/-- Linearity of `EndpointBar.operations` in the cochain variable: zero cochain. -/
theorem operations_zero_cochain (z : D.Obj) (n : ℕ) (a : C.Obj) :
    operations U V hC z (0 : (EndpointBar.tower U V hC).Tot) n a = 0 := by
  change (liftSign n : k) • eval U V hC z a n a 0 = 0
  rw [map_zero, smul_zero]

/-- Linearity of `EndpointBar.operations` in the cochain variable: addition. -/
theorem operations_add (z : D.Obj) (φ ψ : (EndpointBar.tower U V hC).Tot) (n : ℕ) (a : C.Obj) :
    operations U V hC z (φ + ψ) n a =
      operations U V hC z φ n a + operations U V hC z ψ n a := by
  change (liftSign n : k) • eval U V hC z a n a (φ n a + ψ n a) =
    (liftSign n : k) • eval U V hC z a n a (φ n a) +
      (liftSign n : k) • eval U V hC z a n a (ψ n a)
  rw [map_add, smul_add]

/-- Linearity of `EndpointBar.operations` in the cochain variable: scalar multiplication. -/
theorem operations_smul (z : D.Obj) (r : k) (φ : (EndpointBar.tower U V hC).Tot)
    (n : ℕ) (a : C.Obj) :
    operations U V hC z (r • φ) n a = r • operations U V hC z φ n a := by
  change (liftSign n : k) • eval U V hC z a n a (r • φ n a) =
    r • ((liftSign n : k) • eval U V hC z a n a (φ n a))
  rw [map_smul, smul_comm]

/-- Linearity of `EndpointBar.operations` in the cochain variable: subtraction. -/
theorem operations_sub (z : D.Obj) (φ ψ : (EndpointBar.tower U V hC).Tot) (n : ℕ) (a : C.Obj) :
    operations U V hC z (φ - ψ) n a =
      operations U V hC z φ n a - operations U V hC z ψ n a := by
  change (liftSign n : k) • eval U V hC z a n a (φ n a - ψ n a) =
    (liftSign n : k) • eval U V hC z a n a (φ n a) -
      (liftSign n : k) • eval U V hC z a n a (ψ n a)
  rw [map_sub, smul_sub]

/-- Exterior naturality of `EndpointBar.operations` specializes cleanly on compositions
`g₁ : z'' → z'`, `g₂ : z' → z`. -/
theorem operations_exterior_comp {z z' z'' : D.Obj}
    (g₂ : (D.Hom z' z).V) (g₁ : (D.Hom z'' z').V)
    (φ : (EndpointBar.tower U V hC).Tot) (n : ℕ) (a : C.Obj)
    (x : (barT (exteriorHom U z) n a).V) :
    D.compL z'' z (V.obj a) (operations U V hC z φ n a x) (D.compL z'' z' z g₂ g₁) =
      operations U V hC z'' φ n a
        (mapT false (L := exteriorHom U z') (L' := exteriorHom U z'')
          (fun b => (D.compL z'' z' (U.obj b)).flip g₁) n a
          (mapT false (L := exteriorHom U z) (L' := exteriorHom U z')
            (fun b => (D.compL z' z (U.obj b)).flip g₂) n a x)) := by
  rw [← D.compL_assoc z'' z' z (V.obj a) g₁ g₂ (operations U V hC z φ n a x),
    operations_exterior U V hC z g₂ φ n a x,
    operations_exterior U V hC z' g₁ φ n a _]

/-- Sequential exterior precomposition law for `slideOperationsOfCochain` (`SlideOperations`). -/
theorem slideOperationsOfCochain_exterior_comp {e e' e'' : D.Obj}
    (g₂ : (D.Hom e' e).V) (g₁ : (D.Hom e'' e').V)
    (φ : (qCoeff hC U V).tower.Tot) (terminal : ℤ) (n : ℕ) (a : C.Obj)
    (x : (barT (exteriorHom U e) n a).V) :
    D.compL e'' e (V.obj a) (slideOperationsOfCochain hC U V e φ terminal n a x)
        (D.compL e'' e' e g₂ g₁) =
      slideOperationsOfCochain hC U V e'' φ terminal n a
        (mapT false (L := exteriorHom U e') (L' := exteriorHom U e'')
          (fun b => (D.compL e'' e' (U.obj b)).flip g₁) n a
          (mapT false (L := exteriorHom U e) (L' := exteriorHom U e')
            (fun b => (D.compL e' e (U.obj b)).flip g₂) n a x)) := by
  rw [← D.compL_assoc e'' e' e (V.obj a) g₁ g₂
      (slideOperationsOfCochain hC U V e φ terminal n a x),
    slideOperationsOfCochain_exterior hC U V φ terminal n a e e' g₂ x,
    slideOperationsOfCochain_exterior hC U V φ terminal n a e' e'' g₁ _]

/-- Direct arity-0 and arity-1 comparison between `slideOperationsOfCochain` (from `qCoeff`)
and `EndpointBar.operations` (from `EndpointBar.tower`): when their arity-0 and arity-1 values
agree at a quantum label `terminal`, `operations` agrees with `slideOperationsOfCochain` at
arity `0` and with its negative at arity `1`. -/
theorem operations_vs_slideOperations_arity_zero_one (z : D.Obj)
    (φ : (EndpointBar.tower U V hC).Tot) (ψ : (qCoeff hC U V).tower.Tot) (terminal : ℤ)
    (h0 : ∀ a, φ 0 a = ψ 0 (a, terminal))
    (h1 : ∀ (a b : C.Obj) (q : ℤ) (f : (C.Hom a b).V) (hf : f ∈ (C.Hom a b).deg 0 q),
      φ 1 b a f = ψ 1 (a, terminal - q) (b, terminal)
        (shiftLetter (b, terminal) a (0, q) rfl ⟨f, hf⟩)) :
    (∀ a (x : (D.Hom z (U.obj a)).V),
      operations U V hC z φ 0 a x = slideOperationsOfCochain hC U V z ψ terminal 0 a x) ∧
    (∀ (a b : C.Obj) {q : ℤ} {f : (C.Hom a b).V}, f ∈ (C.Hom a b).deg 0 q →
      ∀ (x : (D.Hom z (U.obj a)).V),
      operations U V hC z φ 1 b (barGen C (exteriorHom U z).obj b a f x) =
        -slideOperationsOfCochain hC U V z ψ terminal 1 b
          (barGen C (exteriorHom U z).obj b a f x)) := by
  refine ⟨fun a x => ?_, fun a b q f hf x => ?_⟩
  · rw [operations_zero, slideOperationsOfCochain_zero, h0]
  · rw [operations_one_gen, slideOperationsOfCochain_one hC U V z ψ terminal a b hf,
      h1 a b q f hf]

end BarTransferSignsAndSlideOperations

section NormalizedTowerAndPrefixCalculus

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- Canonical tower inclusion from `normalizedTower U V hC` into `EndpointBar.tower U V hC`. -/
def normalizedTowerIncl (U V : DGFunctor C D) (hC : C.IsLinear) :
    TowerHom (normalizedTower U V hC) (EndpointBar.tower U V hC) where
  col _ := LinearMap.id
  comm_d _ _ := rfl
  comm_δ _ _ := rfl
  deg_le _ _ _ hx := hx.left

@[simp] theorem normalizedTowerIncl_totMap (U V : DGFunctor C D) (hC : C.IsLinear) :
    (normalizedTowerIncl U V hC).totMap = LinearMap.id := by
  ext φ s; rfl

private theorem wordDeg_mem_hPart_local (U V : DGFunctor C D) (hC : C.IsLinear) (y : C.Obj) :
    ∀ n a r q (φ : (((EndpointBar.coeff U V hC).B y).iter n).X a),
      φ ∈ wordDeg U V hC y n a r q →
      φ ∈ Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart r) n a
  | 0, _, _, q, _, hφ => Submodule.mem_iSup_of_mem q hφ
  | n + 1, a, r, q, φ, hφ => by
    intro b f
    refine Submodule.iSup_induction _
      (motive := fun f => φ b f ∈
        Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart r) n b)
      (hC.mem_hPart b a f)
      (fun p g hg => wordDeg_mem_hPart_local U V hC y n b r (q + p) _ (hφ b g p hg))
      (by rw [map_zero]; exact zero_mem _)
      (fun g g' hg hg' => by rw [map_add]; exact add_mem hg hg')

private theorem word_primitive_local (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) (y : C.Obj) {t : ℤ} (ht : t ≠ 0) :
    ∀ n a (φ : (((EndpointBar.coeff U V hC).B y).iter n).X a),
      φ ∈ Fam.iterSub (fun b => (D.Hom (U.obj b) (V.obj y)).hPart t) n a →
      Fam.iterMap ((EndpointBar.coeff U V hC).d y) n a φ = 0 →
      Fam.iterMap ((EndpointBar.coeff U V hC).d y) n a
        (Fam.iterMap (EndpointBar.familyHomotopy U V hC R y) n a φ) = φ
  | 0, a, φ, hφ, hd => by
    let e := R.retract a y
    apply e.primitive hd
    refine Submodule.iSup_induction _ (motive := fun x => e.project.f x = 0) hφ
      (fun q x hx => ?_) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    have hm := e.project.deg_le t q hx
    change e.project.f x ∈ (R.model a y).deg t q at hm
    rwa [R.concentrated a y t q ht, Submodule.mem_bot] at hm
  | n + 1, a, φ, hφ, hd => by
    funext b
    exact LinearMap.ext fun f =>
      word_primitive_local U V hC R y ht n b (φ b f) (hφ b f)
        (LinearMap.congr_fun (congrFun hd b) f)

/-- Every column of `normalizedTower U V hC` is exact in every nonzero homological degree when
a `QTransferData U V` is supplied. -/
theorem normalizedTower_colExact (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) (n : ℕ) {t : ℤ} (ht : t ≠ 0) :
    (normalizedTower U V hC).ColExact n t := by
  intro φ hφ hd
  refine ⟨EndpointBar.columnHomotopy U V hC R n φ, ⟨?_, ?_⟩, ?_⟩
  · intro a _
    have hg := wordDeg_map U V hC (EndpointBar.familyHomotopy U V hC R a) (-1) 0
      (fun b j q x hx => by
        change (R.retract b a).homotopy x ∈ (D.Hom (U.obj b) (V.obj a)).deg (j + -1) (q + 0)
        rw [add_zero, ← sub_eq_add_neg]
        exact (R.retract b a).homotopy_deg hx)
      n a t 0 (φ a) (hφ.left a (Set.mem_univ a))
    change Fam.iterMap (EndpointBar.familyHomotopy U V hC R a) n a (φ a) ∈
      wordDeg U V hC a n a (t - 1) 0
    simpa only [sub_eq_add_neg, add_zero] using hg
  · exact fun a _ => normalized_iterMap U V hC (EndpointBar.familyHomotopy U V hC R a) n a _
      (hφ.right a (Set.mem_univ a))
  · exact funext fun a => word_primitive_local U V hC R a ht n a (φ a)
      (wordDeg_mem_hPart_local U V hC a n a t 0 (φ a) (hφ.left a (Set.mem_univ a)))
      (congrFun hd a)

/-- `QTransferData U V` implies negative-degree column exactness of `normalizedTower U V hC`. -/
theorem normalizedTower_negExact (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) : (normalizedTower U V hC).NegExact :=
  fun n _ ht => normalizedTower_colExact U V hC R n (ne_of_lt ht)

/-- Full tower cohomology rigidity package for `normalizedTower U V hC` under `QTransferData`. -/
def normalizedTowerRigidity (U V : DGFunctor C D) (hC : C.IsLinear) (R : QTransferData U V) :
    TowerCohomologyRigidityPackage (normalizedTower U V hC) :=
  TowerCohomologyRigidityPackage.ofNegExact (normalizedTower U V hC)
    (normalizedTower_negExact U V hC R)

/-- Negative-degree completed cohomology of `normalizedTower U V hC` vanishes under
`QTransferData U V`. -/
theorem normalizedTower_H_subsingleton_of_neg (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) {n : ℤ} (hn : n < 0) :
    Subsingleton ((normalizedTower U V hC).Cohomology n) :=
  (normalizedTowerRigidity U V hC R).neg_subsingleton n hn

/-- **Exact Cohomology Detection Theorem** (`TowerCohomology` + `SlideEndCoherence` +
`SlideMoviePrefix` + `SlideMarkedPrefix`): two normalized degree-zero cocycles represent the
same class in `(normalizedTower U V hC).H0` if and only if their projected object maps agree. -/
theorem normalized_classOf_eq_iff_project_eq (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) (φ ψ : (normalizedTower U V hC).cycles 0) :
    (normalizedTower U V hC).classOf φ = (normalizedTower U V hC).classOf ψ ↔
      ∀ a, (R.retract a a).project.f (φ.val 0 a) = (R.retract a a).project.f (ψ.val 0 a) := by
  constructor
  · intro heq a
    obtain ⟨h, _, hDh⟩ := ((normalizedTower U V hC).classOf_eq_iff φ ψ).mp heq
    have h0 : (D.Hom (U.obj a) (V.obj a)).d (h 0 a) = φ.val 0 a - ψ.val 0 a := by
      have hc := congrFun (congrFun hDh 0) a
      rw [Tower.D_zero] at hc
      exact hc
    apply sub_eq_zero.mp
    rw [← map_sub, ← h0, (R.retract a a).project.comm_apply, R.model_d_eq_zero a a,
      LinearMap.zero_apply]
  · exact normalized_classOf_eq_of_project_eq hC R φ ψ

/-- The canonical projection homomorphism from `(normalizedTower U V hC).H0` to the product of
degree-zero model modules `∀ a, (R.model a a).V`. -/
def normalizedH0Project (U V : DGFunctor C D) (hC : C.IsLinear) (R : QTransferData U V) :
    (normalizedTower U V hC).H0 →ₗ[k] (∀ a, (R.model a a).V) :=
  Submodule.liftQ ((normalizedTower U V hC).boundaries 0)
    { toFun := fun φ a => (R.retract a a).project.f (φ.val 0 a)
      map_add' := fun φ ψ => funext fun a => map_add (R.retract a a).project.f _ _
      map_smul' := fun c φ => funext fun a => map_smul (R.retract a a).project.f c _ }
    (by
      rintro ⟨φ, hφ⟩ ⟨h, _, hDh⟩
      rw [LinearMap.mem_ker]
      funext a
      have h0 : (D.Hom (U.obj a) (V.obj a)).d (h 0 a) = φ 0 a := by
        have hc := congrFun (congrFun hDh 0) a
        rw [Tower.D_zero] at hc
        exact hc
      change (R.retract a a).project.f (φ 0 a) = 0
      rw [← h0, (R.retract a a).project.comm_apply, R.model_d_eq_zero a a,
        LinearMap.zero_apply])

@[simp] theorem normalizedH0Project_classOf (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) (φ : (normalizedTower U V hC).cycles 0) (a : C.Obj) :
    normalizedH0Project U V hC R ((normalizedTower U V hC).classOf φ) a =
      (R.retract a a).project.f (φ.val 0 a) := rfl

/-- The model projection `normalizedH0Project : (normalizedTower U V hC).H0 →ₗ[k] Π a, M(a,a)`
is injective. -/
theorem normalizedH0Project_injective (U V : DGFunctor C D) (hC : C.IsLinear)
    (R : QTransferData U V) :
    Function.Injective (normalizedH0Project U V hC R) := by
  intro ξ η h
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ η
  exact (normalized_classOf_eq_iff_project_eq U V hC R φ ψ).mpr (fun a => congrFun h a)

/-! ### Additive and Compositional Calculus of `SignedObjectSlide` and `SignedMoviePrefix` -/

/-- The zero `SignedObjectSlide U V`. -/
def signedObjectSlideZero (U V : DGFunctor C D) : SignedObjectSlide U V where
  component _ := 0
  degree _ := zero_mem _
  closed _ := map_zero _

/-- Addition of `SignedObjectSlide U V`. -/
def signedObjectSlideAdd {U V : DGFunctor C D} (s₁ s₂ : SignedObjectSlide U V) :
    SignedObjectSlide U V where
  component a := s₁.component a + s₂.component a
  degree a := add_mem (s₁.degree a) (s₂.degree a)
  closed a := by rw [map_add, s₁.closed, s₂.closed, add_zero]

/-- Negation of `SignedObjectSlide U V`. -/
def signedObjectSlideNeg {U V : DGFunctor C D} (s : SignedObjectSlide U V) :
    SignedObjectSlide U V where
  component a := -s.component a
  degree a := neg_mem (s.degree a)
  closed a := by rw [map_neg, s.closed, neg_zero]

/-- Scalar multiplication of `SignedObjectSlide U V`. -/
def signedObjectSlideSmul {U V : DGFunctor C D} (c : k) (s : SignedObjectSlide U V) :
    SignedObjectSlide U V where
  component a := c • s.component a
  degree a := Submodule.smul_mem _ c (s.degree a)
  closed a := by rw [map_smul, s.closed, smul_zero]

/-- The identity `SignedObjectSlide U U` with component `D.id (U.obj a)`. -/
def signedObjectSlideId (U : DGFunctor C D) : SignedObjectSlide U U where
  component a := D.id (U.obj a)
  degree a := D.id_deg (U.obj a)
  closed a := D.id_closed (U.obj a)

/-- Vertical composition of `SignedObjectSlide`s for `U → V → W`. -/
def signedObjectSlideComp {U V W : DGFunctor C D}
    (t : SignedObjectSlide V W) (s : SignedObjectSlide U V) : SignedObjectSlide U W where
  component a := D.compL (U.obj a) (V.obj a) (W.obj a) (t.component a) (s.component a)
  degree a := D.compL_mem _ _ _ (t.degree a) (s.degree a) (zero_add 0) (zero_add 0)
  closed a := by
    rw [D.d_compL, t.closed, s.closed, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- Extract the underlying `SignedObjectSlide U V` from a `SignedMoviePrefix U V`. -/
def signedMoviePrefixToObjectSlide {U V : DGFunctor C D} (p : SignedMoviePrefix U V) :
    SignedObjectSlide U V where
  component := p.slide
  degree := p.slide_deg
  closed := p.slide_closed

/-- The zero `SignedMoviePrefix U V`. -/
def signedMoviePrefixZero (U V : DGFunctor C D) : SignedMoviePrefix U V where
  slide _ := 0
  homotopy _ _ := 0
  slide_deg _ := zero_mem _
  slide_closed _ := map_zero _
  homotopy_deg _ _ _ _ _ := zero_mem _
  homotopy_id _ := rfl
  homotopy_boundary _ _ _ := by simp

/-- Addition of `SignedMoviePrefix U V`. -/
def signedMoviePrefixAdd {U V : DGFunctor C D} (p q : SignedMoviePrefix U V) :
    SignedMoviePrefix U V where
  slide a := p.slide a + q.slide a
  homotopy a b := p.homotopy a b + q.homotopy a b
  slide_deg a := add_mem (p.slide_deg a) (q.slide_deg a)
  slide_closed a := by rw [map_add, p.slide_closed, q.slide_closed, add_zero]
  homotopy_deg a b r f hf := add_mem (p.homotopy_deg a b r f hf) (q.homotopy_deg a b r f hf)
  homotopy_id a := by simp [p.homotopy_id, q.homotopy_id]
  homotopy_boundary a b f := by
    simp only [LinearMap.add_apply, map_add, p.homotopy_boundary, q.homotopy_boundary]
    abel

/-- Negation of `SignedMoviePrefix U V`. -/
def signedMoviePrefixNeg {U V : DGFunctor C D} (p : SignedMoviePrefix U V) :
    SignedMoviePrefix U V where
  slide a := -p.slide a
  homotopy a b := -p.homotopy a b
  slide_deg a := neg_mem (p.slide_deg a)
  slide_closed a := by rw [map_neg, p.slide_closed, neg_zero]
  homotopy_deg a b r f hf := neg_mem (p.homotopy_deg a b r f hf)
  homotopy_id a := by simp [p.homotopy_id]
  homotopy_boundary a b f := by
    simp only [LinearMap.neg_apply, map_neg, p.homotopy_boundary]
    abel

/-- Scalar multiplication of `SignedMoviePrefix U V`. -/
def signedMoviePrefixSmul {U V : DGFunctor C D} (c : k) (p : SignedMoviePrefix U V) :
    SignedMoviePrefix U V where
  slide a := c • p.slide a
  homotopy a b := c • p.homotopy a b
  slide_deg a := Submodule.smul_mem _ c (p.slide_deg a)
  slide_closed a := by rw [map_smul, p.slide_closed, smul_zero]
  homotopy_deg a b r f hf := Submodule.smul_mem _ c (p.homotopy_deg a b r f hf)
  homotopy_id a := by simp [p.homotopy_id]
  homotopy_boundary a b f := by
    simp only [LinearMap.smul_apply, map_smul, p.homotopy_boundary, smul_sub]

/-- The identity `SignedMoviePrefix U U` with zero homotopy. -/
def signedMoviePrefixId (U : DGFunctor C D) : SignedMoviePrefix U U where
  slide a := D.id (U.obj a)
  homotopy _ _ := 0
  slide_deg a := D.id_deg (U.obj a)
  slide_closed a := D.id_closed (U.obj a)
  homotopy_deg _ _ _ _ _ := zero_mem _
  homotopy_id _ := rfl
  homotopy_boundary a b f := by
    simp [D.compL_id, D.id_compL]

/-- Vertical pasting composition of two `SignedMoviePrefix`es `p : U → V` and `q : V → W`:
the pasted homotopy is `q.homotopy(f) ∘ p.slide(a) + q.slide(b) ∘ p.homotopy(f)`, cancelling
the middle `q.slide(b) ∘ V(f) ∘ p.slide(a)` term in the boundary. -/
def signedMoviePrefixComp {U V W : DGFunctor C D}
    (q : SignedMoviePrefix V W) (p : SignedMoviePrefix U V) : SignedMoviePrefix U W where
  slide a := D.compL (U.obj a) (V.obj a) (W.obj a) (q.slide a) (p.slide a)
  homotopy a b :=
    ((D.compL (U.obj a) (V.obj a) (W.obj b)).flip (p.slide a)).comp (q.homotopy a b) +
      (D.compL (U.obj a) (V.obj b) (W.obj b) (q.slide b)).comp (p.homotopy a b)
  slide_deg a := D.compL_mem _ _ _ (q.slide_deg a) (p.slide_deg a) (zero_add 0) (zero_add 0)
  slide_closed a := by
    rw [D.d_compL, q.slide_closed, p.slide_closed, map_zero, LinearMap.zero_apply, map_zero,
      add_zero]
  homotopy_deg a b r f hf :=
    add_mem
      (D.compL_mem _ _ _ (q.homotopy_deg a b r f hf) (p.slide_deg a) (add_zero _) (add_zero _))
      (D.compL_mem _ _ _ (q.slide_deg b) (p.homotopy_deg a b r f hf) (zero_add _) (zero_add _))
  homotopy_id a := by
    simp [q.homotopy_id, p.homotopy_id]
  homotopy_boundary a b f := by
    have hq_sgn : (D.Hom (V.obj b) (W.obj b)).sgn (q.slide b) = q.slide b := by
      simpa using (D.Hom (V.obj b) (W.obj b)).sgn_deg 0 0 (q.slide b) (q.slide_deg b)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, map_add,
      D.d_compL, p.slide_closed, q.slide_closed, hq_sgn, map_zero, LinearMap.zero_apply,
      add_zero, zero_add, q.homotopy_boundary, p.homotopy_boundary, map_sub, LinearMap.sub_apply,
      D.compL_assoc]
    abel

/-- Two `SignedMoviePrefix`es sharing the same object slide extend to normalized cocycles that
define the EXACT same class in `(normalizedTower U V hC).H0`, and their one-arrow homotopies
differ on every homogeneous arrow by a `(-2, q)` primitive. -/
theorem signedMoviePrefix_same_slide_cohomology_and_diff (hC : C.IsLinear)
    {U V : DGFunctor C D} (R : QTransferData U V) (p p' : SignedMoviePrefix U V)
    (hobj : ∀ a, p.slide a = p'.slide a)
    {φ φ' : (normalizedTower U V hC).cycles 0}
    (hφ : ∀ a, φ.val 0 a = p.slide a) (hφ' : ∀ a, φ'.val 0 a = p'.slide a) :
    (normalizedTower U V hC).classOf φ = (normalizedTower U V hC).classOf φ' ∧
    ∀ {a b : C.Obj} {q : ℤ} {f : (C.Hom a b).V}, f ∈ (C.Hom a b).deg 0 q →
      ∃ H ∈ (D.Hom (U.obj a) (V.obj b)).deg (-2) q,
        (D.Hom (U.obj a) (V.obj b)).d H = p.homotopy a b f - p'.homotopy a b f := by
  refine ⟨normalized_classOf_eq_of_project_eq hC R φ φ' fun a => ?_,
    fun hf => p.primitive_oneArrow_difference R p' hobj hf⟩
  rw [hφ a, hφ' a, hobj a]

/-- Realization from a `SignedObjectSlide` with projected naturality on homogeneous arrows
(`hC`, `R`, `s`, `hproject`) to a `SignedMoviePrefix`, a normalized cocycle, and coherent
shifted-bar operations on every exterior `z : D.Obj`. -/
theorem signedObjectSlide_exists_coherent_of_projected (hC : C.IsLinear)
    {U V : DGFunctor C D} (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f))
    (z : D.Obj) :
    let p := s.toSignedMoviePrefix hC R hproject
    ∃ T : BarHigher.Operations (exteriorHom U z) (exteriorHom V z),
      BarHigher.DegreeZero T ∧ BarHigher.Normalized T ∧
      (∀ a x, T 0 a x = D.compL z (U.obj a) (V.obj a) (s.component a) x) ∧
      (∀ a b (f : (C.Hom a b).V) (x : (D.Hom z (U.obj a)).V),
        T 1 b (barGen C (exteriorHom U z).obj b a f x) =
          -D.compL z (U.obj a) (V.obj b) (p.homotopy a b f) x) ∧
      ∀ a, ∃ G : CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
          (BarHigher.leftData (exteriorHom V z) a),
        G.chainMap.f = BarHigher.realize T a :=
  (s.toSignedMoviePrefix hC R hproject).exists_coherent hC R z

/-- Bundled signed movie/marked prefix package for `(U, V, hC, R, s)` (`SlideMoviePrefix`,
`SlideMarkedPrefix`). -/
structure SignedSlidePrefixPackage (hC : C.IsLinear) {U V : DGFunctor C D}
    (R : QTransferData U V) (s : SignedObjectSlide U V) where
  /-- Projected equality of the two slide-square composites on homogeneous arrows. -/
  projected_naturality : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
    (R.retract a b).project.f (s.moveThenMap a b f) =
      (R.retract a b).project.f (s.mapThenMove a b f)
  /-- Constructed linear `SignedMoviePrefix` via the coefficient contraction. -/
  prefixData : SignedMoviePrefix U V
  /-- Agreement of the object slides. -/
  slide_eq : ∀ a, prefixData.slide a = s.component a
  /-- Existence of a normalized degree-zero cocycle extending `prefixData`. -/
  exists_cocycle : ∃ φ ∈ (normalizedTower U V hC).totDeg 0,
    (normalizedTower U V hC).D φ = 0 ∧
    (∀ a, φ 0 a = s.component a) ∧ ∀ a b, φ 1 b a = prefixData.homotopy a b
  /-- Coherent shifted-bar realization for every exterior object `z : D.Obj`. -/
  exists_coherent : ∀ z : D.Obj,
    ∃ T : BarHigher.Operations (exteriorHom U z) (exteriorHom V z),
      BarHigher.DegreeZero T ∧ BarHigher.Normalized T ∧
      (∀ a x, T 0 a x = D.compL z (U.obj a) (V.obj a) (s.component a) x) ∧
      (∀ a b (f : (C.Hom a b).V) (x : (D.Hom z (U.obj a)).V),
        T 1 b (barGen C (exteriorHom U z).obj b a f x) =
          -D.compL z (U.obj a) (V.obj b) (prefixData.homotopy a b f) x) ∧
      ∀ a, ∃ G : CoherentBar.Map (BarHigher.leftData (exteriorHom U z) a)
          (BarHigher.leftData (exteriorHom V z) a),
        G.chainMap.f = BarHigher.realize T a

/-- Construct the canonical `SignedSlidePrefixPackage` from a `SignedObjectSlide` and projected
naturality. -/
def SignedSlidePrefixPackage.ofProjected (hC : C.IsLinear) {U V : DGFunctor C D}
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f)) :
    SignedSlidePrefixPackage hC R s where
  projected_naturality := hproject
  prefixData := s.toSignedMoviePrefix hC R hproject
  slide_eq _ := rfl
  exists_cocycle := (s.toSignedMoviePrefix hC R hproject).exists_normalized_cocycle hC R
  exists_coherent z := (s.toSignedMoviePrefix hC R hproject).exists_coherent hC R z

/-- Bundled normalized endpoint coherence package uniting `BarTransferSigns`, `SlideOperations`,
`SlideEndCoherence`, `SlideMoviePrefix`, and `SlideMarkedPrefix`. -/
structure NormalizedEndpointCoherencePackage (hC : C.IsLinear) {U V : DGFunctor C D}
    (R : QTransferData U V) where
  /-- Tower inclusion from normalized to unnormalized endpoint tower. -/
  incl : TowerHom (normalizedTower U V hC) (EndpointBar.tower U V hC)
  /-- Full tower cohomology rigidity of `normalizedTower U V hC`. -/
  rigidity : TowerCohomologyRigidityPackage (normalizedTower U V hC)
  /-- Injective model-projection map on `(normalizedTower U V hC).H0`. -/
  h0Project : (normalizedTower U V hC).H0 →ₗ[k] (∀ a, (R.model a a).V)
  /-- Injectivity of `h0Project`. -/
  h0Project_injective : Function.Injective h0Project
  /-- Exact biconditional identifying `(normalizedTower U V hC).H0` classes via projection. -/
  classOf_eq_iff_project : ∀ φ ψ : (normalizedTower U V hC).cycles 0,
    (normalizedTower U V hC).classOf φ = (normalizedTower U V hC).classOf ψ ↔
      ∀ a, (R.retract a a).project.f (φ.val 0 a) = (R.retract a a).project.f (ψ.val 0 a)
  /-- Relative homotopy uniqueness for any nonempty prefix. -/
  primitive_rel_prefix : ∀ {φ : (normalizedTower U V hC).Tot},
    φ ∈ (normalizedTower U V hC).totDeg 0 → (normalizedTower U V hC).D φ = 0 →
    ∀ {m : ℕ}, 0 < m → (∀ s < m, φ s = 0) →
    ∃ ψ ∈ (normalizedTower U V hC).totDeg (-1),
      (normalizedTower U V hC).D ψ = φ ∧ ∀ s < m, ψ s = 0
  /-- Finite prefix extension for every length `m ≥ 2`. -/
  transfer_extension : ∀ {m : ℕ}, 2 ≤ m → ∀ (seed : (normalizedTower U V hC).Tot),
    (∀ s < m, seed s ∈ (normalizedTower U V hC).deg s (0 - (s : ℤ))) →
    (∀ s < m, (normalizedTower U V hC).D seed s = 0) →
    ∃ φ ∈ (normalizedTower U V hC).totDeg 0,
      (normalizedTower U V hC).D φ = 0 ∧ ∀ s < m, φ s = seed s

/-- Construct the canonical `NormalizedEndpointCoherencePackage` from `QTransferData U V`. -/
def NormalizedEndpointCoherencePackage.mkCanonical (hC : C.IsLinear) {U V : DGFunctor C D}
    (R : QTransferData U V) : NormalizedEndpointCoherencePackage hC R where
  incl := normalizedTowerIncl U V hC
  rigidity := normalizedTowerRigidity U V hC R
  h0Project := normalizedH0Project U V hC R
  h0Project_injective := normalizedH0Project_injective U V hC R
  classOf_eq_iff_project := normalized_classOf_eq_iff_project_eq U V hC R
  primitive_rel_prefix := normalized_exists_primitive_rel_prefix U V hC R
  transfer_extension := normalized_transfer_extension U V hC R

end NormalizedTowerAndPrefixCalculus

/-! ## 4. Cyclic Trace Slide Words, Tensor Passages, Layer Upper Bounds & Quantum Support -/

section FunctorPairTraceBridge

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The strict `C`-`C`-bimodule `D(U -, V -)` associated to any pair of dg functors
`U V : DGFunctor C D`, obtained by restricting the diagonal of `D` along `U` on the source and
`V` on the target. -/
def functorPairBimodule (U V : DGFunctor C D) : Bimodule C C :=
  ((Bimodule.diagonal D).restrictSource U).restrictTarget V

@[simp] theorem functorPairBimodule_obj (U V : DGFunctor C D) (a b : C.Obj) :
    (functorPairBimodule U V).obj a b = D.Hom (U.obj a) (V.obj b) := rfl

/-- Left action on `functorPairBimodule U V` is postcomposition with `V.map`. -/
theorem functorPairBimodule_actL (U V : DGFunctor C D) (a b c : C.Obj)
    (g : (C.Hom b c).V) (x : (D.Hom (U.obj a) (V.obj b)).V) :
    ((functorPairBimodule U V).left a).actL b c g x =
      D.compL (U.obj a) (V.obj b) (V.obj c) ((V.map b c).f g) x := by
  change (D.comp (U.obj a) (V.obj b) (V.obj c)).f
    (TensorProduct.map (V.map b c).f LinearMap.id (g ⊗ₜ x)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, D.compL_apply]

/-- Right action on `functorPairBimodule U V` is precomposition with `U.map`. -/
theorem functorPairBimodule_actR (U V : DGFunctor C D) (a b c : C.Obj)
    (x : (D.Hom (U.obj b) (V.obj c)).V) (f : (C.Hom a b).V) :
    ((functorPairBimodule U V).right c).actR a b x f =
      D.compL (U.obj a) (U.obj b) (V.obj c) x ((U.map a b).f f) := by
  change (D.comp (U.obj a) (U.obj b) (V.obj c)).f
    (TensorProduct.map LinearMap.id (U.map a b).f (x ⊗ₜ f)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, D.compL_apply]

/-- View any `SignedObjectSlide U V` (`SlideMarkedPrefix`) as a `Trace.DiskSlide` on
`functorPairBimodule U V` (`TraceSlideWords`). -/
def signedObjectSlideToDiskSlide {U V : DGFunctor C D} (s : SignedObjectSlide U V) :
    DiskSlide (functorPairBimodule U V) where
  app := s.component
  deg := s.degree
  closed := s.closed

/-- Inverse conversion from a `Trace.DiskSlide` on `functorPairBimodule U V` back to a
`SignedObjectSlide U V`. -/
def diskSlideToSignedObjectSlide {U V : DGFunctor C D}
    (S : DiskSlide (functorPairBimodule U V)) : SignedObjectSlide U V where
  component := S.app
  degree := S.deg
  closed := S.closed

@[simp] theorem diskSlide_signedObjectSlide_roundtrip {U V : DGFunctor C D}
    (s : SignedObjectSlide U V) :
    diskSlideToSignedObjectSlide (signedObjectSlideToDiskSlide s) = s := rfl

@[simp] theorem signedObjectSlide_diskSlide_roundtrip {U V : DGFunctor C D}
    (S : DiskSlide (functorPairBimodule U V)) :
    signedObjectSlideToDiskSlide (diskSlideToSignedObjectSlide S) = S := rfl

/-- The local `DiskSlide.defect` of `signedObjectSlideToDiskSlide s` on any `DiskArrow f`
coincides strictly with `s.moveThenMap a b f.val - s.mapThenMove a b f.val`. -/
theorem signedObjectSlideToDiskSlide_defect {U V : DGFunctor C D}
    (s : SignedObjectSlide U V) {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    (signedObjectSlideToDiskSlide s).defect f =
      s.moveThenMap a b f.val - s.mapThenMove a b f.val := by
  unfold DiskSlide.defect DiskSlide.returning
  have hL : (show (D.Hom (U.obj a) (V.obj b)).V from
      ((functorPairBimodule U V).left a).actL a b f.val (s.component a)) =
      s.moveThenMap a b f.val := functorPairBimodule_actL U V a a b f.val (s.component a)
  have hR : (show (D.Hom (U.obj a) (V.obj b)).V from
      ((functorPairBimodule U V).right b).actR a b (s.component b) f.val) =
      s.mapThenMove a b f.val := functorPairBimodule_actR U V a b b (s.component b) f.val
  exact congrArg₂ (fun x y : (D.Hom (U.obj a) (V.obj b)).V => x - y) hL hR

/-- Every `SignedMoviePrefix U V` (`SlideMoviePrefix`) supplies a `DiskSlide.Passage f`
(`TraceSlideWords`) for every `DiskArrow (C := C) a b q`. -/
def signedMoviePrefixToPassage {U V : DGFunctor C D} (p : SignedMoviePrefix U V)
    {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    (signedObjectSlideToDiskSlide (signedMoviePrefixToObjectSlide p)).Passage f where
  val := p.homotopy a b f.val
  deg := p.homotopy_deg a b q f.val f.deg
  boundary := by
    rw [signedObjectSlideToDiskSlide_defect]
    exact p.homotopy_boundary a b f.val

/-- When a `SignedMoviePrefix` is constructed via `SignedObjectSlide.toSignedMoviePrefix` from
a `QTransferData U V`, its induced `Passage` on any `DiskArrow f` agrees identically with
`DiskSlide.passageOfRetract`. -/
theorem toSignedMoviePrefix_passage_eq_passageOfRetract (hC : C.IsLinear)
    {U V : DGFunctor C D} (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f))
    {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    (signedMoviePrefixToPassage (s.toSignedMoviePrefix hC R hproject) f).val =
      ((signedObjectSlideToDiskSlide s).passageOfRetract f (R.retract a b) (by
        rw [signedObjectSlideToDiskSlide_defect, map_sub, sub_eq_zero]
        exact hproject a b q f.val f.deg)).val := by
  change (R.retract a b).homotopy (s.moveThenMap a b f.val - s.mapThenMove a b f.val) =
    (R.retract a b).homotopy ((signedObjectSlideToDiskSlide s).defect f)
  rw [signedObjectSlideToDiskSlide_defect]

end FunctorPairTraceBridge

section TraceSlideWordsAlgebra

variable {k : Type} [CommRing k] {C : DGCat k} {P : Bimodule C C}

/-- Extensionality for `DiskArrow`: two disk arrows of the same bidegree with equal underlying
morphisms are equal. -/
theorem diskArrow_ext {a b : C.Obj} {q : ℤ} {f g : DiskArrow (C := C) a b q}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

/-- Left unit law for `DiskArrow.comp` on underlying values. -/
theorem diskArrow_id_comp_val {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    ((DiskArrow.id b).comp f).val = f.val :=
  C.id_compL a b f.val

/-- Right unit law for `DiskArrow.comp` on underlying values. -/
theorem diskArrow_comp_id_val {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q) :
    (f.comp (DiskArrow.id a)).val = f.val :=
  C.compL_id a b f.val

/-- Associativity of `DiskArrow.comp` on underlying values. -/
theorem diskArrow_comp_assoc_val {a b c e : C.Obj} {q r u : ℤ}
    (h : DiskArrow (C := C) c e u) (g : DiskArrow (C := C) b c r)
    (f : DiskArrow (C := C) a b q) :
    ((h.comp g).comp f).val = (h.comp (g.comp f)).val :=
  C.compL_assoc a b c e f.val g.val h.val

/-- Two `DiskArrow a a` of possibly different index expressions with equal `.val` produce
identical cyclic readings and reading classes. -/
theorem reading_eq_of_val_eq (S : DiskSlide P) {a : C.Obj} {q₁ q₂ : ℤ}
    {f₁ : DiskArrow (C := C) a a q₁} {f₂ : DiskArrow (C := C) a a q₂}
    (h : f₁.val = f₂.val) :
    S.reading f₁ = S.reading f₂ := by
  unfold DiskSlide.reading DiskSlide.returning
  rw [h]

/-- Equality of cyclic reading classes for disk loops with equal underlying morphisms. -/
theorem readingClass_eq_of_val_eq (S : DiskSlide P) {a : C.Obj} {q₁ q₂ : ℤ}
    {f₁ : DiskArrow (C := C) a a q₁} {f₂ : DiskArrow (C := C) a a q₂}
    (h : f₁.val = f₂.val) :
    S.readingClass f₁ = S.readingClass f₂ := by
  unfold DiskSlide.readingClass
  congr 1
  exact reading_eq_of_val_eq S h

/-- Length (number of passage letters) of a `DiskSlide.Word`. -/
def wordLength {S : DiskSlide P} : {a b : C.Obj} → {q : ℤ} → S.Word a b q → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons _ tail => wordLength tail + 1

/-- Singleton word built from a single passage `H : S.Passage f`. -/
def wordSingleton {S : DiskSlide P} {a b : C.Obj} {q : ℤ} {f : DiskArrow (C := C) a b q}
    (H : S.Passage f) : S.Word a b (q + 0) :=
  DiskSlide.Word.cons H (DiskSlide.Word.nil b)

/-- A two-letter word built from two composable passages `Hf` and `Hg`. -/
def wordPair {S : DiskSlide P} {a b c : C.Obj} {q r : ℤ}
    {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := C) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) : S.Word a c (q + (r + 0)) :=
  DiskSlide.Word.cons Hf (DiskSlide.Word.cons Hg (DiskSlide.Word.nil c))

@[simp] theorem wordLength_nil (S : DiskSlide P) (a : C.Obj) :
    wordLength (DiskSlide.Word.nil (S := S) a) = 0 := rfl

@[simp] theorem wordLength_singleton {S : DiskSlide P} {a b : C.Obj} {q : ℤ}
    {f : DiskArrow (C := C) a b q} (H : S.Passage f) :
    wordLength (wordSingleton H) = 1 := rfl

@[simp] theorem wordLength_pair {S : DiskSlide P} {a b c : C.Obj} {q r : ℤ}
    {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := C) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) :
    wordLength (wordPair Hf Hg) = 2 := rfl

/-- The underlying morphism of a singleton word equals the original disk arrow. -/
theorem wordSingleton_arrow_val {S : DiskSlide P} {a b : C.Obj} {q : ℤ}
    {f : DiskArrow (C := C) a b q} (H : S.Passage f) :
    (wordSingleton H).arrow.val = f.val :=
  diskArrow_id_comp_val f

/-- The underlying morphism of a two-letter word equals `g.comp f`. -/
theorem wordPair_arrow_val {S : DiskSlide P} {a b c : C.Obj} {q r : ℤ}
    {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := C) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) :
    (wordPair Hf Hg).arrow.val = (g.comp f).val := by
  change C.compL a b c (C.compL b c c (C.id c) g.val) f.val = C.compL a b c g.val f.val
  rw [C.id_compL]

/-- **Three-Block Cyclic Rotation Invariance** (`TraceSlideWords`): splitting a cyclic trace
word into three consecutive blocks `x : a → b`, `y : b → c`, `z : c → a`, all three cyclic
rotations `z ∘ y ∘ x`, `x ∘ z ∘ y`, and `y ∘ x ∘ z` define the exact same homology class in
`H_*(complex P)`. -/
theorem word_three_block_cyclic_invariance (S : DiskSlide P)
    {a b c : C.Obj} {q r u : ℤ}
    (x : S.Word a b q) (y : S.Word b c r) (z : S.Word c a u) :
    S.readingClass ((z.arrow.comp y.arrow).comp x.arrow) =
      S.readingClass (x.arrow.comp (z.arrow.comp y.arrow)) ∧
    S.readingClass ((z.arrow.comp y.arrow).comp x.arrow) =
      S.readingClass ((y.arrow.comp x.arrow).comp z.arrow) := by
  constructor
  · exact (x.passage.cut_class (z.arrow.comp y.arrow)).symm
  · have hassoc : S.readingClass ((z.arrow.comp y.arrow).comp x.arrow) =
        S.readingClass (z.arrow.comp (y.arrow.comp x.arrow)) :=
      readingClass_eq_of_val_eq S (diskArrow_comp_assoc_val z.arrow y.arrow x.arrow)
    exact hassoc.trans ((x.passage.pasted y.passage).cut_class z.arrow).symm

/-- Uniqueness of retract-induced passages up to a degree `-2` primitive: if `P.obj a b`
retracts onto a degree-0 model `E`, any two `S.Passage f` differ by the boundary of a
degree `(-2, q)` element. -/
theorem passage_diff_primitive (S : DiskSlide P) {a b : C.Obj} {q : ℤ}
    {f : DiskArrow (C := C) a b q} (H₁ H₂ : S.Passage f)
    {E : GComplex k} (R : GComplex.DeformationRetract (P.obj a b) E)
    (support : ∀ i j : ℤ, i ≠ 0 → E.deg i j = ⊥) :
    R.homotopy (H₁.val - H₂.val) ∈ (P.obj a b).deg (-2) q ∧
      (P.obj a b).d (R.homotopy (H₁.val - H₂.val)) = H₁.val - H₂.val :=
  R.primitive_difference support (show (-1 : ℤ) ≠ 0 by decide)
    H₁.deg H₂.deg (H₁.boundary.trans H₂.boundary.symm)

/-- Tensor product of two independent `DiskSlide` passages induces cyclic cut invariance on
the product dg category `C.tensor D`. -/
theorem passage_tensor_cut_class {D : DGCat k} {Q : Bimodule D D}
    (S : DiskSlide P) (T : DiskSlide Q)
    {a b : C.Obj} {a' b' : D.Obj} {q r u v : ℤ}
    {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := D) a' b' r}
    (H : S.Passage f) (K : T.Passage g)
    (w : DiskArrow (C := C) b a u) (w' : DiskArrow (C := D) b' a' v) :
    (S.tensor T).readingClass ((f.tensor g).comp (w.tensor w')) =
      (S.tensor T).readingClass ((w.tensor w').comp (f.tensor g)) :=
  (DiskSlide.Passage.tensor (S := S) T H K).cut_class (w.tensor w')

/-- Bundled cyclic trace slide-word and retract-fusion package for a bimodule `P : Bimodule C C`
and a disk slide `S : DiskSlide P` (`TraceSlideWords`). -/
structure CyclicTraceSlideWordPackage (S : DiskSlide P) where
  /-- Every disk arrow's local defect lies in bidegree `(0, q)`. -/
  defect_deg : ∀ {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q),
    S.defect f ∈ (P.obj a b).deg 0 q
  /-- Two-block word cut boundary identity. -/
  cut_boundary : ∀ {a b : C.Obj} {q r : ℤ} (x : S.Word a b q) (y : S.Word b a r),
    (complex P).d (x.passage.cut y.arrow) =
      S.reading (x.arrow.comp y.arrow) - S.reading (y.arrow.comp x.arrow)
  /-- Two-block word cut class invariance. -/
  cut_class : ∀ {a b : C.Obj} {q r : ℤ} (x : S.Word a b q) (y : S.Word b a r),
    S.readingClass (x.arrow.comp y.arrow) = S.readingClass (y.arrow.comp x.arrow)
  /-- Three-block cyclic rotation invariance. -/
  three_block_rotate : ∀ {a b c : C.Obj} {q r u : ℤ}
    (x : S.Word a b q) (y : S.Word b c r) (z : S.Word c a u),
    S.readingClass ((z.arrow.comp y.arrow).comp x.arrow) =
      S.readingClass (x.arrow.comp (z.arrow.comp y.arrow)) ∧
    S.readingClass ((z.arrow.comp y.arrow).comp x.arrow) =
      S.readingClass ((y.arrow.comp x.arrow).comp z.arrow)
  /-- Degree `-2` fusion comparison from any degree-0 coefficient retract. -/
  fusion_of_retract : ∀ {a b c : C.Obj} {q r u : ℤ}
    {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := C) b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) (Hgf : S.Passage (g.comp f))
    (v : DiskArrow (C := C) c a u) {E : GComplex k}
    (R : GComplex.DeformationRetract (P.obj a c) E),
    (∀ i j : ℤ, i ≠ 0 → E.deg i j = ⊥) →
    let Q := R.homotopy (Hgf.val - (Hf.pasted Hg).val)
    Hf.fusion g v Q ∈ (complex P).deg (-2) (q + r + u) ∧
      (complex P).d (Hf.fusion g v Q) =
        Hgf.cut v - Hf.cut (v.comp g) - Hg.cut (f.comp v)

/-- Construct the canonical `CyclicTraceSlideWordPackage` for any `S : DiskSlide P`. -/
theorem CyclicTraceSlideWordPackage.mkCanonical (S : DiskSlide P) :
    CyclicTraceSlideWordPackage S where
  defect_deg f := S.defect_deg f
  cut_boundary x y := x.cut_boundary y
  cut_class x y := x.cut_class y
  three_block_rotate x y z := word_three_block_cyclic_invariance S x y z
  fusion_of_retract := by
    intro a b c q r u f g Hf Hg Hgf v E R hsup
    exact S.fusionOfRetract Hf Hg Hgf v R hsup

end TraceSlideWordsAlgebra

section TraceLayerBoundsAndQuantumSupport

variable {k : Type} [Field k] {C D : DGCat k}

/-- Removing scalar identities preserves quantum-degree-zero support on Hom cohomology. -/
theorem reduced_hdeg_eq_bot_of_q_ne_zero (a b : C.Obj)
    (support : ∀ h q : ℤ, q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (h q : ℤ) (hq : q ≠ 0) : (reducedComplex C a b).Hdeg h q = ⊥ := by
  apply GComplex.quotient_hdeg_eq_bot _ (support h q hq)
  rw [eq_bot_iff]
  intro x hx
  have ids : identities C a b ≤ (C.Hom a b).deg 0 0 := Submodule.span_le.mpr (by
    rintro f ⟨rfl, rfl⟩
    exact C.id_deg a)
  have hz := (C.Hom a b).proj_of_mem_ne (p := (h + 1, q)) (r := (0, 0))
    (fun e => hq (congrArg Prod.snd e).symm) (ids x.property)
  exact (Submodule.mem_bot k).mpr (Subtype.ext (((C.Hom a b).proj_of_mem _ hx).symm.trans hz))

/-- Generalized quantum-degree-zero support for normalized cyclic tails with arbitrary bimodule
coefficients `P : Bimodule C C`. -/
theorem tail_quantum_zero (P : Bimodule C C)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hPQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥)
    (a : C.Obj) (n : ℕ) (c : C.Obj) (h q : ℤ) (hq : q ≠ 0) :
    (tailComplex P a n c).Hdeg h q = ⊥ := by
  induction n generalizing c h q with
  | zero => exact hPQ a c h q hq
  | succ n ih =>
    apply GComplex.sum_hdeg_eq_bot
    intro b
    apply GComplex.tensor_hdeg_eq_bot
    intro h' q'
    by_cases hq' : q' = 0
    · exact Or.inr (ih b _ _ (by omega))
    · exact Or.inl (GComplex.shift_hdeg_eq_bot
        (reduced_hdeg_eq_bot_of_q_ne_zero b c (hHomQ b c) _ q' hq'))

/-- Generalized quantum-degree-zero support for each normalized cyclic layer of `P`. -/
theorem layer_quantum_zero (P : Bimodule C C)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hPQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥)
    (n : ℕ) (h q : ℤ) (hq : q ≠ 0) :
    (layerComplex P n).Hdeg h q = ⊥ := by
  apply GComplex.sum_hdeg_eq_bot
  intro a
  let e := tailEquiv P a n a
  let f := GComplex.transportInv (tailComplex P a n a) e
  exact GComplex.hdeg_eq_bot_of_injective f (f.quasiIso_of_bijective e.symm.bijective).left
    (tail_quantum_zero P hHomQ hPQ a n a h q hq)

/-- **Generalized Bimodule Quantum Support Theorem** (extending `TraceQuantumSupport` from the
diagonal to arbitrary bimodules `P : Bimodule C C`): if both the seam Homs and the bimodule
coefficients have cohomology supported in quantum degree `0`, then `(complex P).Hdeg h q = ⊥`
for every `q ≠ 0`. -/
theorem bimodule_quantum_zero (P : Bimodule C C)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hPQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥)
    (h q : ℤ) (hq : q ≠ 0) :
    (complex P).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_layers P fun n => layer_quantum_zero P hHomQ hPQ n h q hq

/-- **Twisted Diagonal Quantum Support Theorem**: if all Hom cohomology of `C` is supported in
quantum degree `0`, then for any endofunctor `T : DGFunctor C C`, the twisted diagonal cyclic
trace has cohomology supported in quantum degree `0`. -/
theorem twistedDiagonal_quantum_zero (T : DGFunctor C C)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (h q : ℤ) (hq : q ≠ 0) :
    (twistedComplex (Bimodule.diagonal C) T).Hdeg h q = ⊥ :=
  bimodule_quantum_zero ((Bimodule.diagonal C).twist T) hHomQ
    (fun a b => hHomQ a (T.obj b)) h q hq

/-- **Automatic Homological Upper Bound from `QTransferData`**: any `QTransferData U V`
forces `(D.Hom (U.obj a) (V.obj b)).CohHLE 0` for all `a, b : C.Obj`. -/
theorem cohHLE_zero_of_qTransferData {U V : DGFunctor C D} (R : QTransferData U V)
    (a b : C.Obj) : (D.Hom (U.obj a) (V.obj b)).CohHLE 0 :=
  fun _ _ hh => (R.retract a b).cohomology_eq_bot (R.concentrated a b) (ne_of_gt hh)

/-- **Automatic Quantum-Zero Support from `QTransferData`**: if every model `R.model a b` is
supported in quantum degree `0`, then `(D.Hom (U.obj a) (V.obj b)).Hdeg h q = ⊥` for `q ≠ 0`. -/
theorem hdeg_q_ne_zero_of_qTransferData {U V : DGFunctor C D} (R : QTransferData U V)
    (hModelQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (R.model a b).deg h q = ⊥)
    (a b : C.Obj) (h q : ℤ) (hq : q ≠ 0) :
    (D.Hom (U.obj a) (V.obj b)).Hdeg h q = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hd, hx, rfl⟩ := (D.Hom (U.obj a) (V.obj b)).exists_cls_of_mem_Hdeg hξ
  apply (Submodule.mem_bot k).mpr
  rw [(D.Hom (U.obj a) (V.obj b)).cls_eq_zero_iff_exists x hd]
  refine ⟨(R.retract a b).homotopy x, (R.retract a b).primitive hd ?_⟩
  have hp := (R.retract a b).project.deg_le h q hx
  change (R.retract a b).project.f x ∈ (R.model a b).deg h q at hp
  rwa [hModelQ a b h q hq, Submodule.mem_bot] at hp

/-- `QTransferData U V` automatically gives the `CohHLE 0` upper bound on the cyclic trace of
`functorPairBimodule U V`, provided the seam Homs of `C` satisfy `CohHLE 0`. -/
theorem functorPairBimodule_complexCohHLE_of_qTransferData {U V : DGFunctor C D}
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0) (R : QTransferData U V) :
    (complex (functorPairBimodule U V)).CohHLE 0 :=
  complexCohHLE (functorPairBimodule U V) hHom (cohHLE_zero_of_qTransferData R)

/-- `QTransferData` on `(id, id)` and `(id, T)` automatically implies the twisted diagonal
cyclic trace upper bound `twistedDiagonalCohHLE`. -/
theorem twistedDiagonalCohHLE_of_qTransferData (T : DGFunctor C C)
    (Qid : QTransferData (DGFunctor.id C) (DGFunctor.id C))
    (QT : QTransferData (DGFunctor.id C) T) :
    (twistedComplex (Bimodule.diagonal C) T).CohHLE 0 :=
  twistedDiagonalCohHLE T (cohHLE_zero_of_qTransferData Qid) (cohHLE_zero_of_qTransferData QT)

/-- **Joint Bidegree Support Theorem** (`TraceLayerUpperBound` + `TraceQuantumSupport`):
combining homological upper bounds and quantum-zero support forces `(complex P).Hdeg h q = ⊥`
whenever `bound < h ∨ q ≠ 0`. -/
theorem joint_bidegree_support_complex (P : Bimodule C C) {bound : ℤ}
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hP : ∀ a b, (P.obj a b).CohHLE bound)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hPQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥)
    (h q : ℤ) (hor : bound < h ∨ q ≠ 0) :
    (complex P).Hdeg h q = ⊥ := by
  rcases hor with hh | hq
  · exact complexCohHLE P hHom hP h q hh
  · exact bimodule_quantum_zero P hHomQ hPQ h q hq

/-- Joint bidegree support for the full diagonal trace: `(complex (Bimodule.diagonal C)).Hdeg h q
= ⊥` whenever `0 < h ∨ q ≠ 0`. -/
theorem joint_bidegree_support_diagonal
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (h q : ℤ) (hor : 0 < h ∨ q ≠ 0) :
    (complex (Bimodule.diagonal C)).Hdeg h q = ⊥ := by
  rcases hor with hh | hq
  · exact complexCohHLE (Bimodule.diagonal C) hHom hHom h q hh
  · exact diagonal_quantum_zero hHomQ h q hq

/-- Joint bidegree support for the twisted diagonal trace:
`(twistedComplex (Bimodule.diagonal C) T).Hdeg h q = ⊥` whenever `0 < h ∨ q ≠ 0`. -/
theorem joint_bidegree_support_twistedDiagonal (T : DGFunctor C C)
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (h q : ℤ) (hor : 0 < h ∨ q ≠ 0) :
    (twistedComplex (Bimodule.diagonal C) T).Hdeg h q = ⊥ := by
  rcases hor with hh | hq
  · exact twistedDiagonalCohHLE T hHom hTwisted h q hh
  · exact twistedDiagonal_quantum_zero T hHomQ h q hq

/-- Bundled cyclic trace homological upper-bound and quantum-support package for `(C, P, T)`
over a field `k` (`TraceLayerUpperBound`, `TraceQuantumSupport`). -/
structure TraceSupportBoundPackage (P : Bimodule C C) (T : DGFunctor C C) (bound : ℤ) where
  /-- Nonpositive Hom cohomology bound on `C`. -/
  hom_cohHLE : ∀ a b, (C.Hom a b).CohHLE 0
  /-- Uniform cohomology bound on `P`. -/
  bimodule_cohHLE : ∀ a b, (P.obj a b).CohHLE bound
  /-- Nonpositive twisted Hom cohomology bound for `T`. -/
  twisted_cohHLE : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0
  /-- Quantum-zero support on Hom cohomology of `C`. -/
  hom_quantum_zero : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥
  /-- Quantum-zero support on `P`. -/
  bimodule_quantum_zero : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥
  /-- Length-`n` layer upper bound `bound - n`. -/
  layer_bound : ∀ n : ℕ, (layerComplex P n).CohHLE (bound - n)
  /-- Full cyclic complex upper bound `bound`. -/
  complex_bound : (complex P).CohHLE bound
  /-- Full diagonal quantum-zero support. -/
  diag_quantum_zero : ∀ h q : ℤ, q ≠ 0 → (complex (Bimodule.diagonal C)).Hdeg h q = ⊥
  /-- Twisted diagonal cyclic upper bound `0`. -/
  twisted_bound : (twistedComplex (Bimodule.diagonal C) T).CohHLE 0
  /-- Joint bidegree support on `complex P`. -/
  joint_support : ∀ h q : ℤ, bound < h ∨ q ≠ 0 → (complex P).Hdeg h q = ⊥
  /-- Joint bidegree support on `twistedComplex (Bimodule.diagonal C) T`. -/
  twisted_joint_support : ∀ h q : ℤ, 0 < h ∨ q ≠ 0 →
    (twistedComplex (Bimodule.diagonal C) T).Hdeg h q = ⊥

/-- Construct the canonical `TraceSupportBoundPackage` from the Hom/bimodule bounds. -/
theorem TraceSupportBoundPackage.mkCanonical (P : Bimodule C C) (T : DGFunctor C C) {bound : ℤ}
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hP : ∀ a b, (P.obj a b).CohHLE bound)
    (hTwisted : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hPQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (P.obj a b).Hdeg h q = ⊥) :
    TraceSupportBoundPackage P T bound where
  hom_cohHLE := hHom
  bimodule_cohHLE := hP
  twisted_cohHLE := hTwisted
  hom_quantum_zero := hHomQ
  bimodule_quantum_zero := hPQ
  layer_bound := layerCohHLE P hHom hP
  complex_bound := complexCohHLE P hHom hP
  diag_quantum_zero := diagonal_quantum_zero hHomQ
  twisted_bound := twistedDiagonalCohHLE T hHom hTwisted
  joint_support := joint_bidegree_support_complex P hHom hP hHomQ hPQ
  twisted_joint_support := joint_bidegree_support_twistedDiagonal T hHom hTwisted hHomQ

end TraceLayerBoundsAndQuantumSupport

/-! ## 5. Master Hochschild, Slide-Prefix & Cyclic-Trace Rigidity Assembly -/

section MasterAssembly

/-- Combined summary structure collecting ungraded/quantum-graded Hochschild derived natural
transformation rigidity with normalized shifted-bar endpoint coherence and signed movie/marked
prefix calculus (modules 1–6 and 8–12). -/
structure HochschildSlidePrefixMaster {k : Type} [CommRing k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) (s : SignedObjectSlide U V) where
  /-- Ungraded and quantum-graded Hochschild rigidity derived from `R`. -/
  qGraded : QuantumGradedRigidityPackage hC U V
  /-- Normalized endpoint coherence and cohomology detection. -/
  endpoint : NormalizedEndpointCoherencePackage hC R
  /-- Signed movie/marked prefix extension and coherent shifted-bar realization. -/
  prefixPkg : SignedSlidePrefixPackage hC R s
  /-- Cyclic trace slide-word package on `functorPairBimodule U V`. -/
  traceWords : CyclicTraceSlideWordPackage (signedObjectSlideToDiskSlide s)

/-- Construct `HochschildSlidePrefixMaster` from a `QTransferData U V` and a `SignedObjectSlide`
whose two slide-square composites agree after projection on homogeneous arrows. -/
def HochschildSlidePrefixMaster.mkCanonical {k : Type} [CommRing k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f)) :
    HochschildSlidePrefixMaster hC U V R s where
  qGraded := QuantumGradedRigidityPackage.ofQTransferData hC U V R
  endpoint := NormalizedEndpointCoherencePackage.mkCanonical hC R
  prefixPkg := SignedSlidePrefixPackage.ofProjected hC R s hproject
  traceWords := CyclicTraceSlideWordPackage.mkCanonical (signedObjectSlideToDiskSlide s)

/-- Master cyclic-trace slide-word and bidegree-support package over a field `k`
(leaves 13–15, coupled with `QTransferData` from leaf 10/12). -/
structure CyclicTraceSlideSupportMaster {k : Type} [Field k] {C D : DGCat k}
    (U V : DGFunctor C D) (T : DGFunctor C C)
    (R : QTransferData U V) (s : SignedObjectSlide U V) where
  /-- Cyclic trace slide-word and retract-fusion package on `functorPairBimodule U V`. -/
  wordPkg : CyclicTraceSlideWordPackage (signedObjectSlideToDiskSlide s)
  /-- Full homological layer upper-bound and quantum-support package. -/
  supportPkg : TraceSupportBoundPackage (functorPairBimodule U V) T 0

/-- Construct `CyclicTraceSlideSupportMaster` from `QTransferData U V` plus Hom and model
quantum-zero support over a field `k`. -/
theorem CyclicTraceSlideSupportMaster.mkCanonical {k : Type} [Field k] {C D : DGCat k}
    (U V : DGFunctor C D) (T : DGFunctor C C)
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hModelQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (R.model a b).deg h q = ⊥) :
    CyclicTraceSlideSupportMaster U V T R s where
  wordPkg := CyclicTraceSlideWordPackage.mkCanonical (signedObjectSlideToDiskSlide s)
  supportPkg := TraceSupportBoundPackage.mkCanonical (functorPairBimodule U V) T
    hHom (cohHLE_zero_of_qTransferData R) hTwisted hHomQ
    (hdeg_q_ne_zero_of_qTransferData R hModelQ)

/-- **Grand Master Assembly** uniting all fifteen leaves of the Hochschild rigidity, Khovanov
dot-algebra rigidity, shifted left-bar slide-prefix coherence, and cyclic trace slide-word /
support-bound stack into a single interoperable structure. -/
structure HochschildSlidePrefixRigidityMaster
    {k : Type} [Field k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D) (T : DGFunctor C C)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    {O : Type*} [Fintype O] {A : Type*} [CommRing A] [Invertible (2 : A)] [Algebra k A]
    {P : Pigments A} (hT : Transcendental k P.teeVal) (a b : Arc P k O) where
  /-- Hochschild, q-graded rigidity, normalized endpoint coherence, and signed prefix master. -/
  hochschildPrefix : HochschildSlidePrefixMaster hC U V R s
  /-- Khovanov `T = 0` dot-algebra unipotent rigidity package. -/
  dotAlgebra : DotAlgebraCalculus.DotAlgebraRigidityPackage hT a b
  /-- Cyclic trace slide words, layer upper bounds, and quantum support master. -/
  cyclicTrace : CyclicTraceSlideSupportMaster U V T R s

/-- Construct the grand `HochschildSlidePrefixRigidityMaster` from all canonical hypotheses. -/
def HochschildSlidePrefixRigidityMaster.mkCanonical
    {k : Type} [Field k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D) (T : DGFunctor C C)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f))
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hModelQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (R.model a b).deg h q = ⊥)
    {O : Type*} [Fintype O] {A : Type*} [CommRing A] [Invertible (2 : A)] [Algebra k A]
    {P : Pigments A} (hT : Transcendental k P.teeVal) (a b : Arc P k O) :
    HochschildSlidePrefixRigidityMaster hC U V T R s hT a b where
  hochschildPrefix := HochschildSlidePrefixMaster.mkCanonical hC U V R s hproject
  dotAlgebra := DotAlgebraCalculus.DotAlgebraRigidityPackage.mkCanonical hT a b
  cyclicTrace :=
    CyclicTraceSlideSupportMaster.mkCanonical U V T R s hHom hTwisted hHomQ hModelQ

/-! ### Combined Cross-Module Synthesis Theorems -/

/-- **Combined Hochschild, Quantum-Graded & Normalized Endpoint Rigidity**:
given `QTransferData U V` over a linear dg category `C` (`hC`) with projective arrow modules and
a `SignedObjectSlide s` with projected naturality (`hproject`), derives:
1. negative-degree cohomology vanishing on all three towers (`natCoeff`, `qCoeff`, and
   `normalizedTower`),
2. exact `H^0` detection on `normalizedTower` via projected object maps (via `model_d_eq_zero`),
3. existence of a normalized degree-zero cocycle extending any projected-natural
   `SignedObjectSlide s`, and
4. sign-matched arity-two coherent realization on every exterior `z : D.Obj`. -/
theorem flagship_hochschild_qGraded_normalized_rigidity
    {k : Type} [CommRing k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D)
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f)) :
    (∀ n : ℤ, n < 0 →
      Subsingleton ((natCoeff hC U V).tower.Cohomology n) ∧
      Subsingleton ((qCoeff hC U V).tower.Cohomology n) ∧
      Subsingleton ((normalizedTower U V hC).Cohomology n)) ∧
    (∀ φ ψ : (normalizedTower U V hC).cycles 0,
      (normalizedTower U V hC).classOf φ = (normalizedTower U V hC).classOf ψ ↔
        ∀ a, (R.retract a a).project.f (φ.val 0 a) = (R.retract a a).project.f (ψ.val 0 a)) ∧
    ∃ φ ∈ (normalizedTower U V hC).totDeg 0, (normalizedTower U V hC).D φ = 0 ∧
      (∀ a, φ 0 a = s.component a) ∧
      (∀ z : D.Obj, ∀ {a b c : C.Obj} (f : (C.Hom a b).V) (g : (C.Hom b c).V)
          (x : ((exteriorHom U z).obj a).V),
        let T := operations U V hC z φ
        let gen := barGen C (barT (exteriorHom U z) 1) c b g
          (barGen C (exteriorHom U z).obj b a f x)
        ((exteriorHom V z).obj c).d (T 2 c gen) -
          T 2 c ((barT (exteriorHom U z) 2 c).d gen) =
          T 1 c (barGen C (barT (exteriorHom U z) 0) c a (C.compL a b c g f) x) -
            T 1 c (barGen C (barT (exteriorHom U z) 0) c b g ((exteriorHom U z).actL a b f x)) -
            (exteriorHom V z).actL b c g
              (T 1 b (barGen C (barT (exteriorHom U z) 0) b a f x))) := by
  let M := HochschildSlidePrefixMaster.mkCanonical hC U V R s hproject
  refine ⟨fun n hn =>
    ⟨M.qGraded.ungradedRigidity.towerRigidity.neg_subsingleton n hn,
      M.qGraded.qGradedRigidity.towerRigidity.neg_subsingleton n hn,
      M.endpoint.rigidity.neg_subsingleton n hn⟩,
    M.endpoint.classOf_eq_iff_project, ?_⟩
  obtain ⟨φ, hφ, hD, h0, _⟩ := M.prefixPkg.exists_cocycle
  have hφ_tot : φ ∈ (EndpointBar.tower U V hC).totDeg 0 := fun n => (hφ n).left
  refine ⟨φ, hφ, hD, h0, fun z a b c f g x => ?_⟩
  exact operations_endpoint_two_pair U V hC z hφ_tot hD f g x

/-- **Marked Slide Prefix to Cyclic Trace Words, Fusion & Support Bounds**:
given a field `k`, a linear dg category `C` (`hC`), `QTransferData U V`, a `SignedObjectSlide U V`
with projected naturality (`hproject`), and the homological/quantum vanishing hypotheses
(`hHom`, `hHomQ`, `hModelQ`), obtains:
1. a `SignedMoviePrefix` supplying `Trace.DiskSlide.Passage f` for every `DiskArrow f` on
   `P := functorPairBimodule U V`,
2. agreement of its passage values with `DiskSlide.passageOfRetract`,
3. two-block and three-block cyclic cut invariance for all words built from those passages,
4. explicit degree `-2` retract fusion primitives in `complex P`, and
5. complete bidegree vanishing `(complex P).Hdeg h q = ⊥` whenever `0 < h ∨ q ≠ 0` (together
   with the same support bound on `complex (Bimodule.diagonal C)`). -/
theorem flagship_marked_prefix_to_cyclic_trace_words
    {k : Type} [Field k] {C D : DGCat k}
    (hC : C.IsLinear) (U V : DGFunctor C D)
    (R : QTransferData U V) (s : SignedObjectSlide U V)
    (hproject : ∀ a b q (f : (C.Hom a b).V), f ∈ (C.Hom a b).deg 0 q →
      (R.retract a b).project.f (s.moveThenMap a b f) =
        (R.retract a b).project.f (s.mapThenMove a b f))
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hHomQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (C.Hom a b).Hdeg h q = ⊥)
    (hModelQ : ∀ (a b : C.Obj) (h q : ℤ), q ≠ 0 → (R.model a b).deg h q = ⊥) :
    let P := functorPairBimodule U V
    let S := signedObjectSlideToDiskSlide s
    let p := s.toSignedMoviePrefix hC R hproject
    (∀ {a b : C.Obj} {q : ℤ} (f : DiskArrow (C := C) a b q),
      (signedMoviePrefixToPassage p f).val =
        (S.passageOfRetract f (R.retract a b) (by
          rw [signedObjectSlideToDiskSlide_defect, map_sub, sub_eq_zero]
          exact hproject a b q f.val f.deg)).val) ∧
    (∀ {a b c : C.Obj} {q r u : ℤ}
        (f : DiskArrow (C := C) a b q) (g : DiskArrow (C := C) b c r)
        (v : DiskArrow (C := C) c a u),
      let Hf := signedMoviePrefixToPassage p f
      let Hg := signedMoviePrefixToPassage p g
      let Hgf := signedMoviePrefixToPassage p (g.comp f)
      let Q := (R.retract a c).homotopy (Hgf.val - (Hf.pasted Hg).val)
      S.readingClass ((g.comp f).comp v) = S.readingClass (v.comp (g.comp f)) ∧
      Hf.fusion g v Q ∈ (complex P).deg (-2) (q + r + u) ∧
      (complex P).d (Hf.fusion g v Q) =
        Hgf.cut v - Hf.cut (v.comp g) - Hg.cut (f.comp v)) ∧
    (∀ h q : ℤ, 0 < h ∨ q ≠ 0 →
      (complex P).Hdeg h q = ⊥ ∧ (complex (Bimodule.diagonal C)).Hdeg h q = ⊥) := by
  dsimp only
  refine ⟨fun f => toSignedMoviePrefix_passage_eq_passageOfRetract hC R s hproject f,
    fun f g v => ?_, fun h q hor => ?_⟩
  · let p := s.toSignedMoviePrefix hC R hproject
    let Hf := signedMoviePrefixToPassage p f
    let Hg := signedMoviePrefixToPassage p g
    let Hgf := signedMoviePrefixToPassage p (g.comp f)
    have hfus := (signedObjectSlideToDiskSlide s).fusionOfRetract Hf Hg Hgf v
      (R.retract _ _) (R.concentrated _ _)
    exact ⟨Hgf.cut_class v, hfus.left, hfus.right⟩
  · exact ⟨joint_bidegree_support_complex (functorPairBimodule U V) hHom
      (cohHLE_zero_of_qTransferData R) hHomQ (hdeg_q_ne_zero_of_qTransferData R hModelQ) h q hor,
      joint_bidegree_support_diagonal hHom hHomQ h q hor⟩

/-- **Combined Fifteen-Module Rigidity Synthesis**: given
`M : HochschildSlidePrefixRigidityMaster hC U V T R s hT a b`, extracts:
1. the canonical `H^0` isomorphism on `natCoeff`, `qCoeff`, and `normalizedTower`,
2. Khovanov `T = 0` dot-algebra unipotent rigidity (`U = 1`),
3. coherent shifted-bar realization of the marked slide prefix on every exterior `z`,
4. cyclic trace word cut invariance on `functorPairBimodule U V`, and
5. simultaneous bidegree support vanishing on both `complex (functorPairBimodule U V)` and
   `twistedComplex (Bimodule.diagonal C) T`. -/
theorem flagship_complete_rigidity_synthesis
    {k : Type} [Field k] {C D : DGCat k}
    {hC : C.IsLinear} {U V : DGFunctor C D} {T : DGFunctor C C}
    [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]
    [∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]
    {R : QTransferData U V} {s : SignedObjectSlide U V}
    {O : Type*} [Fintype O] {A : Type*} [CommRing A] [Invertible (2 : A)] [Algebra k A]
    {P : Pigments A} {hT : Transcendental k P.teeVal} {a b : Arc P k O}
    (M : HochschildSlidePrefixRigidityMaster hC U V T R s hT a b) :
    (Function.Injective (edgeMap0 (natCoeff hC U V).tower) ∧
      Function.Injective (edgeMap0 (qCoeff hC U V).tower) ∧
      Function.Injective M.hochschildPrefix.endpoint.h0Project) ∧
    (∀ (E : Module.End k (DotAlgebraCalculus.ArcHom₀ (P := P) (k := k) a b)),
      (∀ f p, E (f ≫ Arc₀.dot₀ b p) = E f ≫ Arc₀.dot₀ b p) →
      (∀ f ∈ DotAlgebraCalculus.lowestSub hT a b, E f ∈ DotAlgebraCalculus.lowestSub hT a b) →
      IsNilpotent (E - 1) → E = 1) ∧
    (∀ z : D.Obj,
      ∃ F : BarHigher.Operations (exteriorHom U z) (exteriorHom V z),
        BarHigher.DegreeZero F ∧ BarHigher.Normalized F ∧
        (∀ x t, F 0 x t = D.compL z (U.obj x) (V.obj x) (s.component x) t)) ∧
    (∀ {x y : C.Obj} {q r : ℤ}
        (w₁ : (signedObjectSlideToDiskSlide s).Word x y q)
        (w₂ : (signedObjectSlideToDiskSlide s).Word y x r),
      (signedObjectSlideToDiskSlide s).readingClass (w₁.arrow.comp w₂.arrow) =
        (signedObjectSlideToDiskSlide s).readingClass (w₂.arrow.comp w₁.arrow)) ∧
    (∀ h q : ℤ, 0 < h ∨ q ≠ 0 →
      (complex (functorPairBimodule U V)).Hdeg h q = ⊥ ∧
      (twistedComplex (Bimodule.diagonal C) T).Hdeg h q = ⊥) := by
  refine ⟨⟨M.hochschildPrefix.qGraded.ungradedRigidity.towerRigidity.edge_injective,
      M.hochschildPrefix.qGraded.qGradedRigidity.towerRigidity.edge_injective,
      M.hochschildPrefix.endpoint.h0Project_injective⟩,
    M.dotAlgebra.unipotent_eq_one,
    fun z => ?_,
    fun w₁ w₂ => M.cyclicTrace.wordPkg.cut_class w₁ w₂,
    fun h q hor => ⟨M.cyclicTrace.supportPkg.joint_support h q hor,
      M.cyclicTrace.supportPkg.twisted_joint_support h q hor⟩⟩
  obtain ⟨F, hdeg, hnorm, h0, _, _⟩ := M.hochschildPrefix.prefixPkg.exists_coherent z
  exact ⟨F, hdeg, hnorm, h0⟩

end MasterAssembly

end ExoticS4.Lib.Strict.HochschildSlidePrefixRigidityAssembly
