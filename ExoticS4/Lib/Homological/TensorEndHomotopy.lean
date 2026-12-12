module

public import ExoticS4.Lib.Homological.DirectedComplex
public import ExoticS4.Lib.Homological.RelativeBound
public import ExoticS4.Lib.Homological.TensorEndNilpotence

/-!
# Sewn end nilpotence over a general ring

Over a field, `TensorEndNilpotence` passes local nilpotence of an end action
from one string factor to a tensor product through the Künneth isomorphism
(F l.2773–2782). Over a general commutative ring that isomorphism is not
available. This file supplies the two replacements used for the general ring.

* **Uniform null-homotopic powers.** If some power of a bidegree-zero chain
  endomorphism admits a null homotopy of bidegree `(-1, 0)`, then the same
  power of its tensor with any identity is null-homotopic. The Koszul signs
  of `d ⊗ 1 + sgn ⊗ d` are absorbed by the homotopy `s ⊗ 1` on the left
  factor and `sgn ⊗ s` on the right factor. Two independent slot actions then
  have a nilpotent sum on tensor cohomology, with the explicit exponent
  `m + n - 1` (F l.2779–2782).
* **The endomorphism telescope.** For any chain endomorphism `f`, the filtered
  colimit of `A → A → ⋯` along `f` is acyclic exactly when `f` is locally
  nilpotent on cohomology. This holds over every commutative ring, because
  cohomology commutes with filtered colimits (F l.3155–3179). In particular a
  null-homotopic power on one factor makes the telescope of the tensored end
  action acyclic.
-/

@[expose] public section

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k] {A B C : GComplex k}

/-! ### Iterates -/

/-- The `n`-fold composite of a bidegree-zero chain endomorphism. -/
def Hom.iter (f : Hom A A) : ℕ → Hom A A
  | 0 => Hom.id A
  | n + 1 => f.comp (f.iter n)

theorem Hom.iter_f (f : Hom A A) (n : ℕ) : (f.iter n).f = f.f ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f.f ∘ₗ (f.iter n).f = f.f ^ (n + 1)
    rw [ih, pow_succ', Module.End.mul_eq_comp]

theorem Hom.iter_apply (f : Hom A A) (n : ℕ) (x : A.V) : (f.iter n).f x = (f.f ^ n) x := by
  rw [f.iter_f]

/-- Iteration commutes with passing to cohomology. -/
theorem Hom.iter_mapH (f : Hom A A) (n : ℕ) : (f.iter n).mapH = f.mapH ^ n := by
  induction n with
  | zero => exact LinearMap.ext fun ξ => Hom.mapH_id A ξ
  | succ n ih =>
    refine LinearMap.ext fun ξ => ?_
    change (f.comp (f.iter n)).mapH ξ = (f.mapH ^ (n + 1)) ξ
    rw [Hom.mapH_comp, ih, pow_succ']
    rfl

/-- The iterates of `f ⊗ 1` are the tensors of the iterates of `f` with `1`. -/
theorem Hom.iter_tensorMap_id (f : Hom A A) (C : GComplex k) (n : ℕ) (x : (A.tensor C).V) :
    ((f.tensorMap (Hom.id C)).iter n).f x = ((f.iter n).tensorMap (Hom.id C)).f x := by
  rw [Hom.iter_f]
  change (TensorProduct.map f.f LinearMap.id ^ n) x =
    TensorProduct.map (f.iter n).f LinearMap.id x
  rw [Hom.iter_f, TensorProduct.map_pow, ← Module.End.one_eq_id, one_pow]

/-- The iterates of `1 ⊗ g` are the tensors of `1` with the iterates of `g`. -/
theorem Hom.iter_id_tensorMap (g : Hom B B) (C : GComplex k) (n : ℕ) (x : (C.tensor B).V) :
    (((Hom.id C).tensorMap g).iter n).f x = ((Hom.id C).tensorMap (g.iter n)).f x := by
  rw [Hom.iter_f]
  change (TensorProduct.map LinearMap.id g.f ^ n) x =
    TensorProduct.map LinearMap.id (g.iter n).f x
  rw [Hom.iter_f, TensorProduct.map_pow, ← Module.End.one_eq_id, one_pow]

/-! ### Null homotopies -/

/-- A null homotopy of a bidegree-zero chain map: a linear map of bidegree
`(-1, 0)` whose graded commutator with the differentials is the given map. -/
structure Hom.NullHomotopy (φ : Hom A B) where
  /-- The homotopy. -/
  homotopy : A.V →ₗ[k] B.V
  /-- The homotopy lowers the homological degree and preserves the quantum degree. -/
  homotopy_deg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → homotopy x ∈ B.deg (h - 1) q
  /-- The commutator with the differentials. -/
  contract : ∀ x, B.d (homotopy x) + homotopy (A.d x) = φ.f x

namespace Hom.NullHomotopy

variable {φ : Hom A B} (s : φ.NullHomotopy)

/-- A homotopy of odd homological degree anticommutes with the parity operators. -/
theorem homotopy_sgn (x : A.V) : s.homotopy (A.sgn x) = -B.sgn (s.homotopy x) := by
  have e : s.homotopy ∘ₗ A.sgn = -(B.sgn ∘ₗ s.homotopy) := A.hom_ext fun h q x hx => by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    rw [A.sgn_deg h q x hx, map_zsmul, B.sgn_deg (h - 1) q _ (s.homotopy_deg hx),
      negOnePow_pred_val, neg_smul, neg_neg]
  exact LinearMap.congr_fun e x

include s in
/-- A null-homotopic chain map is zero on cohomology. -/
theorem mapH_eq_zero : φ.mapH = 0 := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, LinearMap.zero_apply, cls_eq_zero_iff_exists]
  exact ⟨s.homotopy x, by rw [← s.contract x, hx, map_zero, add_zero]⟩

/-- Tensoring a null homotopy on the left factor with the identity: the
homotopy `s ⊗ 1` (F l.2773–2779). -/
def tensorRight (C : GComplex k) : (φ.tensorMap (Hom.id C)).NullHomotopy where
  homotopy := TensorProduct.map s.homotopy LinearMap.id
  homotopy_deg {h q _} hx := by
    refine (tensorDeg_le A C (h := h) (q := q)
      (S := (tensorDeg B C (h - 1) q).comap (TensorProduct.map s.homotopy LinearMap.id))
      (fun a b x y hx hy => ?_)) hx
    simp only [Submodule.mem_comap, TensorProduct.map_tmul, LinearMap.id_apply]
    exact tmul_mem_tensorDeg B C (s.homotopy_deg hx) hy (by ring) (by ring)
  contract x := by
    let S : (A.tensor C).V →ₗ[k] (B.tensor C).V := TensorProduct.map s.homotopy LinearMap.id
    have e : (B.tensor C).d ∘ₗ S + S ∘ₗ (A.tensor C).d =
          (φ.tensorMap (Hom.id C)).f := by
      refine TensorProduct.ext' fun a c => ?_
      change (B.tensor C).d (s.homotopy a ⊗ₜ[k] c) + S (A.d a ⊗ₜ[k] c + A.sgn a ⊗ₜ[k] C.d c) =
        φ.f a ⊗ₜ[k] c
      rw [tensor_d_tmul]
      erw [map_add]
      change B.d (s.homotopy a) ⊗ₜ[k] c + B.sgn (s.homotopy a) ⊗ₜ[k] C.d c +
          (s.homotopy (A.d a) ⊗ₜ[k] c + s.homotopy (A.sgn a) ⊗ₜ[k] C.d c) = φ.f a ⊗ₜ[k] c
      rw [s.homotopy_sgn, TensorProduct.neg_tmul, ← s.contract a, TensorProduct.add_tmul]
      abel
    exact LinearMap.congr_fun e x

/-- Tensoring a null homotopy on the right factor with the identity: the
homotopy `sgn ⊗ s` carries the Koszul sign (F l.2773–2779). -/
def tensorLeft (C : GComplex k) : ((Hom.id C).tensorMap φ).NullHomotopy where
  homotopy := TensorProduct.map C.sgn s.homotopy
  homotopy_deg {h q _} hx := by
    refine (tensorDeg_le C A (h := h) (q := q)
      (S := (tensorDeg C B (h - 1) q).comap (TensorProduct.map C.sgn s.homotopy))
      (fun a b x y hx hy => ?_)) hx
    simp only [Submodule.mem_comap, TensorProduct.map_tmul]
    exact tmul_mem_tensorDeg C B (C.sgn_mem hx) (s.homotopy_deg hy) (by ring) (by ring)
  contract x := by
    let S : (C.tensor A).V →ₗ[k] (C.tensor B).V := TensorProduct.map C.sgn s.homotopy
    have e : (C.tensor B).d ∘ₗ S + S ∘ₗ (C.tensor A).d =
          ((Hom.id C).tensorMap φ).f := by
      refine TensorProduct.ext' fun c a => ?_
      change (C.tensor B).d (C.sgn c ⊗ₜ[k] s.homotopy a) +
          S (C.d c ⊗ₜ[k] a + C.sgn c ⊗ₜ[k] A.d a) = c ⊗ₜ[k] φ.f a
      rw [tensor_d_tmul]
      erw [map_add]
      change C.d (C.sgn c) ⊗ₜ[k] s.homotopy a + C.sgn (C.sgn c) ⊗ₜ[k] B.d (s.homotopy a) +
          (C.sgn (C.d c) ⊗ₜ[k] s.homotopy a + C.sgn (C.sgn c) ⊗ₜ[k] s.homotopy (A.d a)) =
        c ⊗ₜ[k] φ.f a
      rw [C.d_sgn, sgn_sgn, TensorProduct.neg_tmul, ← s.contract a, TensorProduct.tmul_add]
      abel
    exact LinearMap.congr_fun e x

end Hom.NullHomotopy

/-! ### Nilpotent slot actions on tensor cohomology -/

/-- If the `n`-th power of `f` is null-homotopic, then the `n`-th power of the
action of `f ⊗ 1` on the cohomology of `A ⊗ C` vanishes, over any commutative
ring and for every complex `C` (F l.2773–2779). -/
theorem Hom.tensorMap_id_mapH_pow_eq_zero (f : Hom A A) {n : ℕ}
    (s : (f.iter n).NullHomotopy) (C : GComplex k) :
    (f.tensorMap (Hom.id C)).mapH ^ n = 0 := by
  rw [← Hom.iter_mapH]
  refine LinearMap.ext fun ξ => ?_
  rw [Hom.mapH_congr (Hom.iter_tensorMap_id f C n) ξ, (s.tensorRight C).mapH_eq_zero]

/-- The right-factor version of `Hom.tensorMap_id_mapH_pow_eq_zero`. -/
theorem Hom.id_tensorMap_mapH_pow_eq_zero (g : Hom B B) {n : ℕ}
    (s : (g.iter n).NullHomotopy) (C : GComplex k) :
    ((Hom.id C).tensorMap g).mapH ^ n = 0 := by
  rw [← Hom.iter_mapH]
  refine LinearMap.ext fun ξ => ?_
  rw [Hom.mapH_congr (Hom.iter_id_tensorMap g C n) ξ, (s.tensorLeft C).mapH_eq_zero]

/-- The two slot actions commute on tensor cohomology. -/
theorem Hom.commute_tensorMap_id_id_tensorMap (f : Hom A A) (g : Hom B B) :
    Commute (f.tensorMap (Hom.id B)).mapH ((Hom.id A).tensorMap g).mapH := by
  have e : ∀ x, ((f.tensorMap (Hom.id B)).comp ((Hom.id A).tensorMap g)).f x =
      (((Hom.id A).tensorMap g).comp (f.tensorMap (Hom.id B))).f x := by
    have e' : ((f.tensorMap (Hom.id B)).comp ((Hom.id A).tensorMap g)).f =
        (((Hom.id A).tensorMap g).comp (f.tensorMap (Hom.id B))).f :=
      TensorProduct.ext' fun a b => rfl
    exact LinearMap.congr_fun e'
  refine LinearMap.ext fun ξ => ?_
  change (f.tensorMap (Hom.id B)).mapH (((Hom.id A).tensorMap g).mapH ξ) =
    ((Hom.id A).tensorMap g).mapH ((f.tensorMap (Hom.id B)).mapH ξ)
  rw [← Hom.mapH_comp, ← Hom.mapH_comp]
  exact Hom.mapH_congr e ξ

/-- Two independently acting end differences, with null-homotopic powers of
exponents `m` and `n`, have a sum whose `(m + n - 1)`-th power vanishes on the
cohomology of the tensor product, over any commutative ring (F l.2779–2782). -/
theorem tensorSlotSum_mapH_pow_eq_zero (f : Hom A A) (g : Hom B B) {m n : ℕ}
    (sf : (f.iter m).NullHomotopy) (sg : (g.iter n).NullHomotopy) :
    ((f.tensorMap (Hom.id B)).mapH + ((Hom.id A).tensorMap g).mapH) ^ (m + n - 1) = 0 := by
  rcases Nat.eq_zero_or_pos (m + n) with hmn | hmn
  · obtain rfl : m = 0 := by omega
    have h1 : (1 : Module.End k (A.tensor B).H) = 0 := by
      simpa using f.tensorMap_id_mapH_pow_eq_zero sf B
    have := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · exact Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero
      (f.commute_tensorMap_id_id_tensorMap g) (f.tensorMap_id_mapH_pow_eq_zero sf B)
      (g.id_tensorMap_mapH_pow_eq_zero sg A) (by omega)

/-- The slot sum is locally nilpotent with a single exponent for every class. -/
theorem tensorSlotSum_mapH_locallyNilpotent_of_nullHomotopy (f : Hom A A) (g : Hom B B)
    {m n : ℕ} (sf : (f.iter m).NullHomotopy) (sg : (g.iter n).NullHomotopy) :
    ∀ z, ∃ j : ℕ, (((f.tensorMap (Hom.id B)).mapH + ((Hom.id A).tensorMap g).mapH) ^ j) z = 0 :=
  fun z => ⟨m + n - 1, by rw [tensorSlotSum_mapH_pow_eq_zero f g sf sg, LinearMap.zero_apply]⟩

/-! ### The endomorphism telescope -/

/-- The directed system `A → A → ⋯` whose transitions are the iterates of `f`
(F l.3155–3166). -/
def endTelescope (f : Hom A A) : DirectedComplex k ℕ where
  stage _ := A
  transition i j _ := f.iter (j - i)
  directedSystem :=
    { map_self := fun {i} x => by
        rw [Nat.sub_self]
        rfl
      map_map := fun {t s r} hrs hst x => by
        rw [Hom.iter_apply, Hom.iter_apply, Hom.iter_apply,
          show t - r = (t - s) + (s - r) by omega, pow_add]
        rfl }

theorem endTelescope_transition (f : Hom A A) {i j : ℕ} (h : i ≤ j) :
    (endTelescope f).transition i j h = f.iter (j - i) :=
  rfl

private instance (f : Hom A A) :
    DirectedSystem (fun i => ((endTelescope f).stage i).H)
      (fun {i j} h => ((endTelescope f).transition i j h).mapH) where
  map_self {i} ξ := by
    change (f.iter (i - i)).mapH ξ = ξ
    rw [Nat.sub_self]
    exact Hom.mapH_id A ξ
  map_map {t s r} hrs hst ξ := by
    change (f.iter (t - s)).mapH ((f.iter (s - r)).mapH ξ) = (f.iter (t - r)).mapH ξ
    rw [Hom.iter_mapH, Hom.iter_mapH, Hom.iter_mapH,
      show t - r = (t - s) + (s - r) by omega, pow_add]
    rfl

/-- The telescope of `f` is acyclic exactly when `f` acts locally nilpotently
on cohomology. This holds over every commutative ring (F l.3155–3179). -/
theorem endTelescope_subsingleton_iff (f : Hom A A) :
    Subsingleton (endTelescope f).colimit.H ↔ ∀ ξ : A.H, ∃ n : ℕ, (f.mapH ^ n) ξ = 0 := by
  let P := endTelescope f
  have hP := P.cohomologyMap_bijective
  constructor
  · intro hs ξ
    have h0 : Module.DirectLimit.of k ℕ (fun i => (P.stage i).H)
        (fun i j h => (P.transition i j h).mapH) 0 ξ = 0 :=
      hP.1 (Subsingleton.elim _ _)
    obtain ⟨j, _, hj⟩ := Module.DirectLimit.of.zero_exact h0
    refine ⟨j, ?_⟩
    change (f.iter (j - 0)).mapH ξ = 0 at hj
    rwa [Nat.sub_zero, Hom.iter_mapH] at hj
  · intro hnil
    have hzero : ∀ z : P.colimit.H, z = 0 := fun z => by
      obtain ⟨w, rfl⟩ := hP.2 z
      obtain ⟨i, ξ, rfl⟩ := Module.DirectLimit.exists_of w
      obtain ⟨n, hn⟩ := hnil ξ
      have hle : i ≤ i + n := Nat.le_add_right i n
      have hstep : (P.transition i (i + n) hle).mapH ξ = 0 := by
        change (f.iter (i + n - i)).mapH ξ = 0
        rwa [Nat.add_sub_cancel_left, Hom.iter_mapH]
      rw [← Module.DirectLimit.of_f (hij := hle), hstep, map_zero, map_zero]
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

/-- A null-homotopic power of `f` makes the telescope of `f ⊗ 1` acyclic for
every complex `C`, over any commutative ring (F l.2773–2779, 3155–3179). -/
theorem endTelescope_tensorMap_id_subsingleton (f : Hom A A) {n : ℕ}
    (s : (f.iter n).NullHomotopy) (C : GComplex k) :
    Subsingleton (endTelescope (f.tensorMap (Hom.id C))).colimit.H :=
  (endTelescope_subsingleton_iff _).2 fun ξ =>
    ⟨n, by rw [f.tensorMap_id_mapH_pow_eq_zero s C, LinearMap.zero_apply]⟩

end ExoticS4.GComplex
