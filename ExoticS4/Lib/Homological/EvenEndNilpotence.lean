module

public import ExoticS4.Lib.Homological.TensorEndHomotopy

/-!
# Shifted end actions on sewn strings

`TensorEndNilpotence` and `TensorEndHomotopy` pass local nilpotence of an end
action from one string factor to a tensor product (F l.2773–2782), but only for
chain endomorphisms of bidegree zero. The end actions of F l.2770–2786 are
built from sweep symbols, which shift the bidegree, and their sums mix several
bidegrees. This file removes the bidegree restriction.

* **Even operators.** The *even operators* of a bigraded complex `A` are the
  linear endomorphisms of `A.V` commuting with the differential and with the
  parity operator: the centralizer `evenEnds A` of `{d, sgn}`, a subalgebra.
  A linear map commuting with `d` and shifting the bidegree by `(2a, b)` is
  even (`mem_evenEnds_of_shift`), every chain endomorphism of bidegree zero is
  even, and sums, products and scalar multiples of even operators are even.
* **Cohomology.** An even operator acts on total cohomology (`evenMapH`), and
  this action is a `k`-algebra homomorphism `evenMapHAlg` that agrees with
  `Hom.mapH` on chain endomorphisms.
* **Tensor steps.** `f ⊗ 1` and `1 ⊗ g` are even operators on `A ⊗ B`. Over a
  field they correspond under the Künneth isomorphism to the tensors of the
  actions on cohomology, so local nilpotence on either factor passes to the
  tensor and two independent slot actions have a locally nilpotent sum. Over
  any commutative ring a null homotopy of a power, odd for the parity
  operator, passes through `s ⊗ 1` and `sgn ⊗ s`, and two slot actions with
  null-homotopic powers of exponents `m` and `n` have a sum whose
  `(m + n - 1)`-th power vanishes on tensor cohomology.

Even homological shifts are essential: an operator of odd homological degree
anticommutes with `sgn`, and then `f ⊗ 1` is not a chain map for the Koszul
differential `d ⊗ 1 + sgn ⊗ d`. The comparison of the actual sweep end actions
on the bar with these string actions remains open, as does the bar length
descent of `BarLength` for non-zero bidegrees.
-/

@[expose] public section

namespace ExoticS4.GComplex

open TensorProduct

section Ring

variable {k : Type} [CommRing k] {A B : GComplex k}

/-! ### Even operators -/

/-- The even operators on a bigraded complex: the linear endomorphisms of the
total module commuting with the differential and the parity operator. -/
def evenEnds (A : GComplex k) : Subalgebra k (Module.End k A.V) :=
  Subalgebra.centralizer k {A.d, A.sgn}

theorem mem_evenEnds_iff {f : Module.End k A.V} :
    f ∈ evenEnds A ↔ (∀ x, f (A.d x) = A.d (f x)) ∧ ∀ x, f (A.sgn x) = A.sgn (f x) := by
  rw [evenEnds, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun x => (LinearMap.congr_fun (h A.d (by simp)) x).symm,
      fun x => (LinearMap.congr_fun (h A.sgn (by simp)) x).symm⟩
  · rintro ⟨hd, hs⟩ g hg
    rcases hg with rfl | hg
    · exact LinearMap.ext fun x => (hd x).symm
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact LinearMap.ext fun x => (hs x).symm

theorem mem_evenEnds {f : Module.End k A.V} (hd : ∀ x, f (A.d x) = A.d (f x))
    (hs : ∀ x, f (A.sgn x) = A.sgn (f x)) : f ∈ evenEnds A :=
  mem_evenEnds_iff.2 ⟨hd, hs⟩

theorem evenEnds_d {f : Module.End k A.V} (hf : f ∈ evenEnds A) (x : A.V) :
    f (A.d x) = A.d (f x) :=
  (mem_evenEnds_iff.1 hf).1 x

theorem evenEnds_sgn {f : Module.End k A.V} (hf : f ∈ evenEnds A) (x : A.V) :
    f (A.sgn x) = A.sgn (f x) :=
  (mem_evenEnds_iff.1 hf).2 x

/-- A linear map commuting with the differential and shifting the bidegree by
`(2a, b)` is an even operator. This covers the shifted end actions. -/
theorem mem_evenEnds_of_shift {f : Module.End k A.V} (a b : ℤ)
    (hdeg : ∀ h q x, x ∈ A.deg h q → f x ∈ A.deg (h + 2 * a) (q + b))
    (hd : ∀ x, f (A.d x) = A.d (f x)) : f ∈ evenEnds A := by
  refine mem_evenEnds hd fun x => ?_
  have e : f ∘ₗ A.sgn = A.sgn ∘ₗ f := A.hom_ext fun h q x hx => by
    simp only [LinearMap.comp_apply]
    rw [A.sgn_deg h q x hx, map_zsmul, A.sgn_deg _ _ _ (hdeg h q x hx), Int.negOnePow_add,
      Int.negOnePow_two_mul, mul_one]
  exact LinearMap.congr_fun e x

/-- A chain endomorphism of bidegree zero is an even operator. -/
theorem Hom.f_mem_evenEnds (φ : Hom A A) : φ.f ∈ evenEnds A :=
  mem_evenEnds (fun x => φ.comm_apply x) (fun x => φ.sgn_apply x)

/-! ### The action on cohomology -/

theorem evenEnds_map_closed {f : Module.End k A.V} (hf : f ∈ evenEnds A) {x : A.V}
    (hx : A.d x = 0) : A.d (f x) = 0 := by
  rw [← evenEnds_d hf, hx, map_zero]

/-- The action of an even operator on total cohomology. -/
def evenMapH (f : Module.End k A.V) (hf : f ∈ evenEnds A) : Module.End k A.H :=
  Submodule.mapQ _ _
    (f.restrict (p := A.cocycles) (q := A.cocycles) fun x hx => by
      simp only [cocycles, LinearMap.mem_ker] at hx ⊢
      exact evenEnds_map_closed hf hx)
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨f y, ?_⟩
      simp only [Submodule.coe_subtype] at hy
      simp [← evenEnds_d hf, hy])

theorem evenMapH_cls {f : Module.End k A.V} (hf : f ∈ evenEnds A) (x : A.V)
    (hx : A.d x = 0) : evenMapH f hf (A.cls x hx) = A.cls (f x) (evenEnds_map_closed hf hx) :=
  rfl

theorem cls_add' (x y : A.V) (hx : A.d x = 0) (hy : A.d y = 0) :
    A.cls (x + y) (by rw [map_add, hx, hy, add_zero]) = A.cls x hx + A.cls y hy :=
  rfl

theorem cls_smul' (c : k) (x : A.V) (hx : A.d x = 0) :
    A.cls (c • x) (by rw [map_smul, hx, smul_zero]) = c • A.cls x hx :=
  rfl

/-- The action on cohomology depends only on the operator. -/
theorem evenMapH_congr {f g : Module.End k A.V} (hf : f ∈ evenEnds A) (hg : g ∈ evenEnds A)
    (h : f = g) : evenMapH f hf = evenMapH g hg := by
  subst h
  rfl

/-- On chain endomorphisms of bidegree zero the action is `Hom.mapH`. -/
theorem evenMapH_hom (φ : Hom A A) : evenMapH φ.f φ.f_mem_evenEnds = φ.mapH :=
  rfl

theorem evenMapH_one : evenMapH (1 : Module.End k A.V) (evenEnds A).one_mem = 1 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

theorem evenMapH_mul {f g : Module.End k A.V} (hf : f ∈ evenEnds A) (hg : g ∈ evenEnds A) :
    evenMapH (f * g) ((evenEnds A).mul_mem hf hg) = evenMapH f hf * evenMapH g hg := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rfl

theorem evenMapH_add {f g : Module.End k A.V} (hf : f ∈ evenEnds A) (hg : g ∈ evenEnds A) :
    evenMapH (f + g) ((evenEnds A).add_mem hf hg) = evenMapH f hf + evenMapH g hg := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact cls_add' (f x) (g x) _ _

theorem evenMapH_smul (c : k) {f : Module.End k A.V} (hf : f ∈ evenEnds A) :
    evenMapH (c • f) ((evenEnds A).smul_mem hf c) = c • evenMapH f hf := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact cls_smul' c (f x) _

theorem evenMapH_pow {f : Module.End k A.V} (hf : f ∈ evenEnds A) (n : ℕ) :
    evenMapH (f ^ n) ((evenEnds A).pow_mem hf n) = evenMapH f hf ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using evenMapH_one
  | succ n ih =>
    rw [evenMapH_congr _ ((evenEnds A).mul_mem ((evenEnds A).pow_mem hf n) hf) (pow_succ f n),
      evenMapH_mul ((evenEnds A).pow_mem hf n) hf, ih, pow_succ]

/-- The action of even operators on cohomology is a homomorphism of
`k`-algebras. -/
def evenMapHAlg (A : GComplex k) : evenEnds A →ₐ[k] Module.End k A.H where
  toFun f := evenMapH f.val f.property
  map_one' := evenMapH_one
  map_mul' f g := evenMapH_mul f.property g.property
  map_zero' := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    exact (A.cls_eq_zero_iff_exists _ _).2 ⟨0, by simp⟩
  map_add' f g := evenMapH_add f.property g.property
  commutes' c := by
    refine LinearMap.ext fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := exists_cls ξ
    exact cls_smul' c x hx

theorem evenMapHAlg_apply (f : evenEnds A) : evenMapHAlg A f = evenMapH f.val f.property :=
  rfl

/-! ### Tensor steps -/

/-- An even operator on the left factor, tensored with the identity, is an
even operator on the tensor product. -/
theorem rTensor_mem_evenEnds {f : Module.End k A.V} (hf : f ∈ evenEnds A) (B : GComplex k) :
    (TensorProduct.map f LinearMap.id : Module.End k (A.tensor B).V) ∈
      evenEnds (A.tensor B) := by
  refine mem_evenEnds (fun x => ?_) (fun x => ?_)
  · have e : (TensorProduct.map f LinearMap.id : Module.End k (A.tensor B).V) ∘ₗ
        (A.tensor B).d = (A.tensor B).d ∘ₗ TensorProduct.map f LinearMap.id :=
      TensorProduct.ext' fun a b => by
        change TensorProduct.map f LinearMap.id (A.d a ⊗ₜ[k] b + A.sgn a ⊗ₜ[k] B.d b) =
          A.d (f a) ⊗ₜ[k] b + A.sgn (f a) ⊗ₜ[k] B.d b
        rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, evenEnds_d hf,
          evenEnds_sgn hf]
        rfl
    exact LinearMap.congr_fun e x
  · have e : (TensorProduct.map f LinearMap.id : Module.End k (A.tensor B).V) ∘ₗ
        (A.tensor B).sgn = (A.tensor B).sgn ∘ₗ TensorProduct.map f LinearMap.id :=
      TensorProduct.ext' fun a b => by
        change TensorProduct.map f LinearMap.id (A.sgn a ⊗ₜ[k] B.sgn b) =
          A.sgn (f a) ⊗ₜ[k] B.sgn b
        rw [TensorProduct.map_tmul, evenEnds_sgn hf]
        rfl
    exact LinearMap.congr_fun e x

/-- The identity tensored with an even operator on the right factor is an even
operator on the tensor product. -/
theorem lTensor_mem_evenEnds (A : GComplex k) {g : Module.End k B.V} (hg : g ∈ evenEnds B) :
    (TensorProduct.map LinearMap.id g : Module.End k (A.tensor B).V) ∈
      evenEnds (A.tensor B) := by
  refine mem_evenEnds (fun x => ?_) (fun x => ?_)
  · have e : (TensorProduct.map LinearMap.id g : Module.End k (A.tensor B).V) ∘ₗ
        (A.tensor B).d = (A.tensor B).d ∘ₗ TensorProduct.map LinearMap.id g :=
      TensorProduct.ext' fun a b => by
        change TensorProduct.map LinearMap.id g (A.d a ⊗ₜ[k] b + A.sgn a ⊗ₜ[k] B.d b) =
          A.d a ⊗ₜ[k] g b + A.sgn a ⊗ₜ[k] B.d (g b)
        rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, evenEnds_d hg]
        rfl
    exact LinearMap.congr_fun e x
  · have e : (TensorProduct.map LinearMap.id g : Module.End k (A.tensor B).V) ∘ₗ
        (A.tensor B).sgn = (A.tensor B).sgn ∘ₗ TensorProduct.map LinearMap.id g :=
      TensorProduct.ext' fun a b => by
        change TensorProduct.map LinearMap.id g (A.sgn a ⊗ₜ[k] B.sgn b) =
          A.sgn a ⊗ₜ[k] B.sgn (g b)
        rw [TensorProduct.map_tmul, evenEnds_sgn hg]
        rfl
    exact LinearMap.congr_fun e x

/-- The two slot actions commute already on the tensor product. -/
theorem commute_rTensor_lTensor (f : Module.End k A.V) (g : Module.End k B.V) :
    Commute (TensorProduct.map f LinearMap.id : Module.End k (A.V ⊗[k] B.V))
      (TensorProduct.map LinearMap.id g) := by
  change _ * _ = _ * _
  rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]
  rfl

/-- The two slot actions commute on tensor cohomology. -/
theorem commute_evenMapH_rTensor_lTensor {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B) :
    Commute (evenMapH _ (rTensor_mem_evenEnds hf B)) (evenMapH _ (lTensor_mem_evenEnds A hg)) := by
  change _ * _ = _ * _
  exact (evenMapH_mul _ _).symm.trans
    ((evenMapH_congr _ _ (commute_rTensor_lTensor f g).eq).trans (evenMapH_mul _ _))


/-! ### Over a general ring: null-homotopic powers -/

/-- A null homotopy of an even operator: an operator anticommuting with the
parity operator whose graded commutator with the differential is the given
operator. No bidegree is asked of it, so it can null-homotope sums of shifted
operators. -/
structure EvenNullHomotopy (A : GComplex k) (f : Module.End k A.V) where
  /-- The homotopy. -/
  homotopy : Module.End k A.V
  /-- The homotopy is odd for the parity operator. -/
  homotopy_sgn : ∀ x, homotopy (A.sgn x) = -A.sgn (homotopy x)
  /-- The commutator with the differential. -/
  contract : ∀ x, A.d (homotopy x) + homotopy (A.d x) = f x

namespace EvenNullHomotopy

variable {f : Module.End k A.V}

/-- A null-homotopic even operator is zero on cohomology. -/
theorem evenMapH_eq_zero (s : EvenNullHomotopy A f) (hf : f ∈ evenEnds A) :
    evenMapH f hf = 0 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [evenMapH_cls, LinearMap.zero_apply, cls_eq_zero_iff_exists]
  exact ⟨s.homotopy x, by rw [← s.contract x, hx, map_zero, add_zero]⟩

/-- A null homotopy of bidegree `(-1, 0)` of a bidegree-zero chain map is an
even null homotopy. -/
def ofNullHomotopy {φ : Hom A A} (s : φ.NullHomotopy) : EvenNullHomotopy A φ.f where
  homotopy := s.homotopy
  homotopy_sgn := s.homotopy_sgn
  contract := s.contract

/-- Tensoring with the identity on the right: the homotopy `s ⊗ 1`
(F l.2773–2779). -/
def rTensor (s : EvenNullHomotopy A f) (B : GComplex k) :
    EvenNullHomotopy (A.tensor B) (TensorProduct.map f LinearMap.id) where
  homotopy := TensorProduct.map s.homotopy LinearMap.id
  homotopy_sgn x := by
    have e : (TensorProduct.map s.homotopy LinearMap.id : Module.End k (A.tensor B).V) ∘ₗ
        (A.tensor B).sgn = -((A.tensor B).sgn ∘ₗ TensorProduct.map s.homotopy LinearMap.id) :=
      TensorProduct.ext' fun a b => by
        change TensorProduct.map s.homotopy LinearMap.id (A.sgn a ⊗ₜ[k] B.sgn b) =
          -(A.sgn (s.homotopy a) ⊗ₜ[k] B.sgn b)
        rw [TensorProduct.map_tmul, s.homotopy_sgn, TensorProduct.neg_tmul]
        rfl
    exact LinearMap.congr_fun e x
  contract x := by
    let S : Module.End k (A.tensor B).V := TensorProduct.map s.homotopy LinearMap.id
    have e : (A.tensor B).d ∘ₗ S + S ∘ₗ (A.tensor B).d = TensorProduct.map f LinearMap.id :=
      TensorProduct.ext' fun a c => by
        change (A.tensor B).d (s.homotopy a ⊗ₜ[k] c) + S (A.d a ⊗ₜ[k] c + A.sgn a ⊗ₜ[k] B.d c) =
          f a ⊗ₜ[k] c
        rw [tensor_d_tmul]
        erw [map_add]
        change A.d (s.homotopy a) ⊗ₜ[k] c + A.sgn (s.homotopy a) ⊗ₜ[k] B.d c +
            (s.homotopy (A.d a) ⊗ₜ[k] c + s.homotopy (A.sgn a) ⊗ₜ[k] B.d c) = f a ⊗ₜ[k] c
        rw [s.homotopy_sgn, TensorProduct.neg_tmul, ← s.contract a, TensorProduct.add_tmul]
        abel
    exact LinearMap.congr_fun e x

/-- Tensoring with the identity on the left: the homotopy `sgn ⊗ s` carries the
Koszul sign (F l.2773–2779). -/
def lTensor (C : GComplex k) (s : EvenNullHomotopy A f) :
    EvenNullHomotopy (C.tensor A) (TensorProduct.map LinearMap.id f) where
  homotopy := TensorProduct.map C.sgn s.homotopy
  homotopy_sgn x := by
    have e : (TensorProduct.map C.sgn s.homotopy : Module.End k (C.tensor A).V) ∘ₗ
        (C.tensor A).sgn = -((C.tensor A).sgn ∘ₗ TensorProduct.map C.sgn s.homotopy) :=
      TensorProduct.ext' fun c a => by
        change TensorProduct.map C.sgn s.homotopy (C.sgn c ⊗ₜ[k] A.sgn a) =
          -(C.sgn (C.sgn c) ⊗ₜ[k] A.sgn (s.homotopy a))
        rw [TensorProduct.map_tmul, s.homotopy_sgn, TensorProduct.tmul_neg]
    exact LinearMap.congr_fun e x
  contract x := by
    let S : Module.End k (C.tensor A).V := TensorProduct.map C.sgn s.homotopy
    have e : (C.tensor A).d ∘ₗ S + S ∘ₗ (C.tensor A).d = TensorProduct.map LinearMap.id f :=
      TensorProduct.ext' fun c a => by
        change (C.tensor A).d (C.sgn c ⊗ₜ[k] s.homotopy a) +
            S (C.d c ⊗ₜ[k] a + C.sgn c ⊗ₜ[k] A.d a) = c ⊗ₜ[k] f a
        rw [tensor_d_tmul]
        erw [map_add]
        change C.d (C.sgn c) ⊗ₜ[k] s.homotopy a + C.sgn (C.sgn c) ⊗ₜ[k] A.d (s.homotopy a) +
            (C.sgn (C.d c) ⊗ₜ[k] s.homotopy a + C.sgn (C.sgn c) ⊗ₜ[k] s.homotopy (A.d a)) =
          c ⊗ₜ[k] f a
        rw [C.d_sgn, sgn_sgn, TensorProduct.neg_tmul, ← s.contract a, TensorProduct.tmul_add]
        abel
    exact LinearMap.congr_fun e x

end EvenNullHomotopy

theorem rTensor_pow (f : Module.End k A.V) (n : ℕ) :
    (TensorProduct.map f LinearMap.id : Module.End k (A.tensor B).V) ^ n =
      TensorProduct.map (f ^ n) LinearMap.id := by
  rw [TensorProduct.map_pow, ← Module.End.one_eq_id, one_pow]

theorem lTensor_pow (g : Module.End k B.V) (n : ℕ) :
    (TensorProduct.map LinearMap.id g : Module.End k (A.tensor B).V) ^ n =
      TensorProduct.map LinearMap.id (g ^ n) := by
  rw [TensorProduct.map_pow, ← Module.End.one_eq_id, one_pow]

/-- If the `n`-th power of an even operator `f` is null-homotopic, then the
`n`-th power of the action of `f ⊗ 1` on the cohomology of `A ⊗ B` vanishes,
over any commutative ring and for every complex `B` (F l.2773–2779). -/
theorem evenMapH_rTensor_pow_eq_zero {f : Module.End k A.V} (hf : f ∈ evenEnds A) {n : ℕ}
    (s : EvenNullHomotopy A (f ^ n)) (B : GComplex k) :
    evenMapH _ (rTensor_mem_evenEnds hf B) ^ n = 0 := by
  exact (evenMapH_pow _ n).symm.trans
    ((evenMapH_congr _ (rTensor_mem_evenEnds ((evenEnds A).pow_mem hf n) B)
      (rTensor_pow f n)).trans ((s.rTensor B).evenMapH_eq_zero _))

/-- The right-factor version of `evenMapH_rTensor_pow_eq_zero`. -/
theorem evenMapH_lTensor_pow_eq_zero {g : Module.End k B.V} (hg : g ∈ evenEnds B) {n : ℕ}
    (s : EvenNullHomotopy B (g ^ n)) (A : GComplex k) :
    evenMapH _ (lTensor_mem_evenEnds A hg) ^ n = 0 := by
  exact (evenMapH_pow _ n).symm.trans
    ((evenMapH_congr _ (lTensor_mem_evenEnds A ((evenEnds B).pow_mem hg n))
      (lTensor_pow g n)).trans ((s.lTensor A).evenMapH_eq_zero _))

/-- Two independently acting shifted end actions, with null-homotopic powers of
exponents `m` and `n`, have a sum whose `(m + n - 1)`-th power vanishes on the
cohomology of the tensor product, over any commutative ring (F l.2779–2782). -/
theorem evenTensorSlotSum_pow_eq_zero {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B) {m n : ℕ}
    (sf : EvenNullHomotopy A (f ^ m)) (sg : EvenNullHomotopy B (g ^ n)) :
    (evenMapH _ (rTensor_mem_evenEnds hf B) + evenMapH _ (lTensor_mem_evenEnds A hg)) ^
      (m + n - 1) = 0 := by
  rcases Nat.eq_zero_or_pos (m + n) with hmn | hmn
  · obtain rfl : m = 0 := by omega
    have h1 : (1 : Module.End k (A.tensor B).H) = 0 := by
      simpa using evenMapH_rTensor_pow_eq_zero hf sf B
    have := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      (commute_evenMapH_rTensor_lTensor hf hg) (evenMapH_rTensor_pow_eq_zero hf sf B)
      (evenMapH_lTensor_pow_eq_zero hg sg A) (by omega)

/-- The slot sum is locally nilpotent with a single exponent for every class. -/
theorem evenTensorSlotSum_locallyNilpotent_of_nullHomotopy {f : Module.End k A.V}
    (hf : f ∈ evenEnds A) {g : Module.End k B.V} (hg : g ∈ evenEnds B) {m n : ℕ}
    (sf : EvenNullHomotopy A (f ^ m)) (sg : EvenNullHomotopy B (g ^ n)) :
    ∀ z, ∃ j : ℕ, ((evenMapH _ (rTensor_mem_evenEnds hf B) +
      evenMapH _ (lTensor_mem_evenEnds A hg)) ^ j) z = 0 :=
  fun z => ⟨m + n - 1, by rw [evenTensorSlotSum_pow_eq_zero hf hg sf sg, LinearMap.zero_apply]⟩

end Ring

/-! ### Over a field -/

section Field

variable {k : Type} [Field k] {A B : GComplex k}

/-- Under the Künneth isomorphism the action of `f ⊗ 1` is the tensor of the
action of `f` with the identity. -/
theorem kunnethMap_rTensor {f : Module.End k A.V} (hf : f ∈ evenEnds A) :
    evenMapH _ (rTensor_mem_evenEnds hf B) ∘ₗ kunnethMap A B =
      kunnethMap A B ∘ₗ TensorProduct.map (evenMapH f hf) LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨a, ha, rfl⟩ := A.exists_cls x
  obtain ⟨b, hb, rfl⟩ := B.exists_cls y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, evenMapH_cls,
    kunnethMap_cls]
  rfl

/-- Under the Künneth isomorphism the action of `1 ⊗ g` is the tensor of the
identity with the action of `g`. -/
theorem kunnethMap_lTensor {g : Module.End k B.V} (hg : g ∈ evenEnds B) :
    evenMapH _ (lTensor_mem_evenEnds A hg) ∘ₗ kunnethMap A B =
      kunnethMap A B ∘ₗ TensorProduct.map LinearMap.id (evenMapH g hg) := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨a, ha, rfl⟩ := A.exists_cls x
  obtain ⟨b, hb, rfl⟩ := B.exists_cls y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, evenMapH_cls,
    kunnethMap_cls]
  rfl

/-- A shifted end action that is locally nilpotent on the cohomology of the
left factor stays locally nilpotent after tensoring over a field
(F l.2773–2779). -/
theorem evenMapH_rTensor_locallyNilpotent {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    (h : ∀ x, ∃ n : ℕ, (evenMapH f hf ^ n) x = 0) :
    ∀ z, ∃ n : ℕ, (evenMapH _ (rTensor_mem_evenEnds hf B) ^ n) z = 0 :=
  locallyNilpotent_of_semiconj (kunnethMap A B) (kunnethMap_bijective A B).2
    (fun x => (LinearMap.congr_fun (kunnethMap_rTensor hf) x).symm)
    (tensorMap_locallyNilpotent _ LinearMap.id (.inl h))

/-- The right-factor version of `evenMapH_rTensor_locallyNilpotent`. -/
theorem evenMapH_lTensor_locallyNilpotent {g : Module.End k B.V} (hg : g ∈ evenEnds B)
    (h : ∀ y, ∃ n : ℕ, (evenMapH g hg ^ n) y = 0) :
    ∀ z, ∃ n : ℕ, (evenMapH _ (lTensor_mem_evenEnds A hg) ^ n) z = 0 :=
  locallyNilpotent_of_semiconj (kunnethMap A B) (kunnethMap_bijective A B).2
    (fun x => (LinearMap.congr_fun (kunnethMap_lTensor hg) x).symm)
    (tensorMap_locallyNilpotent LinearMap.id _ (.inr h))

/-- Two independently acting shifted end actions, locally nilpotent on the
cohomology of their factors, have a locally nilpotent sum on the cohomology of
the tensor product over a field (F l.2779–2782). -/
theorem evenTensorSlotSum_locallyNilpotent {f : Module.End k A.V} (hf : f ∈ evenEnds A)
    {g : Module.End k B.V} (hg : g ∈ evenEnds B)
    (hnf : ∀ x, ∃ n : ℕ, (evenMapH f hf ^ n) x = 0)
    (hng : ∀ y, ∃ n : ℕ, (evenMapH g hg ^ n) y = 0) :
    ∀ z, ∃ n : ℕ, ((evenMapH _ (rTensor_mem_evenEnds hf B) +
      evenMapH _ (lTensor_mem_evenEnds A hg)) ^ n) z = 0 :=
  locallyNilpotent_add _ _ (commute_evenMapH_rTensor_lTensor hf hg)
    (evenMapH_rTensor_locallyNilpotent hf hnf) (evenMapH_lTensor_locallyNilpotent hg hng)

end Field

end ExoticS4.GComplex
