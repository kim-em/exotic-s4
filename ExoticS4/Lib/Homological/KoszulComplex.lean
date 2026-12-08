module

public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Homological.DirectedComplex
public import ExoticS4.Lib.Homological.DGCat.OrderGraded
public import ExoticS4.Lib.Homological.RelativeBound
public import Mathlib.Algebra.Polynomial.Div
import all ExoticS4.Lib.Homological.DirectedComplex

/-!
# Bigraded Koszul complexes, tensor contractions, and homogeneous telescopes

Over an arbitrary commutative ring `k`, we construct:
1. The bigraded 1-variable Koszul complex `GComplex.koszul1` for a homogeneous element `x` of
   weight `m` (`e` in bidegree `(-2m - 1, 2m)`, `d e = x`).
2. An explicit bigraded deformation retract `GComplex.koszul1PolyRetract` onto `S` when `x = X`
   in `Polynomial S`.
3. Tensoring of bigraded deformation retracts over any commutative ring and iteration via
   `GComplex.tensor` over finitely many independent weighted variables (`GComplex.iterKoszul`).
4. Induced maps on `DirectedComplex.colimit` preserving quasi-isomorphisms, and homogeneous
   multiplication telescopes (`GComplex.mulTelescope`) showing quasi-isomorphisms survive
   homogeneous localization (X l.6147–6163, 6421–6445).
-/

public noncomputable section

namespace ExoticS4.GComplex

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

/-! ### Diagonal bidegree shift `(-2m, 2m)` -/

/-- Shift a bigraded complex by `(-2m, 2m)` along the diagonal `δ = 0`:
an element of bidegree `(h, q)` in `A` sits in bidegree `(h - 2m, q + 2m)` of `A.orderShift m`. -/
@[expose, reducible] def orderShift (A : GComplex k) (m : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h + 2 * m) (q - 2 * m)
  d := A.d
  sgn := A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + 2 * m, p.2 - 2 * m), fun p => (p.1 - 2 * m, p.2 + 2 * m),
      fun p => by ext <;> simp, fun p => by ext <;> simp⟩
  d_sq := A.d_sq
  d_deg h q x hx := by
    have := A.d_deg (h + 2 * m) (q - 2 * m) x hx
    rwa [show h + 2 * m + 1 = h + 1 + 2 * m by ring] at this
  sgn_deg h q x hx := by
    rw [A.sgn_deg (h + 2 * m) (q - 2 * m) x hx, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

@[simp] theorem orderShift_deg (A : GComplex k) (m h q : ℤ) :
    (A.orderShift m).deg h q = A.deg (h + 2 * m) (q - 2 * m) := rfl

/-- A chain map induces the same underlying map on diagonal shifts. -/
@[expose] def Hom.orderShift {A B : GComplex k} (φ : Hom A B) (m : ℤ) :
    Hom (A.orderShift m) (B.orderShift m) where
  f := φ.f
  comm := φ.comm
  deg_le h q := φ.deg_le (h + 2 * m) (q - 2 * m)

/-- Diagonal shifts preserve quasi-isomorphisms. -/
theorem Hom.orderShift_quasiIso {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso) (m : ℤ) :
    (φ.orderShift m).QuasiIso := hφ

/-- Composition of quasi-isomorphisms is a quasi-isomorphism. -/
theorem Hom.QuasiIso.comp {A B C : GComplex k} {ψ : Hom B C} {φ : Hom A B}
    (hψ : ψ.QuasiIso) (hφ : φ.QuasiIso) : (ψ.comp φ).QuasiIso := by
  have heq : (⇑(ψ.comp φ).mapH : A.H → C.H) = ⇑ψ.mapH ∘ ⇑φ.mapH :=
    funext fun ξ => Hom.mapH_comp ψ φ ξ
  rw [Hom.QuasiIso, heq]
  exact Function.Bijective.comp hψ hφ

/-! ### Diagonal cohomology transfer along quasi-isomorphisms -/

/-- A quasi-isomorphism transfers vanishing of diagonal cohomology `H_δ^n`. -/
theorem Hom.QuasiIso.Hδ_eq_bot {A B : GComplex k} {φ : Hom A B} (hφ : φ.QuasiIso) {n : ℤ}
    (hB : B.Hδ n = ⊥) : A.Hδ n = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  have h := φ.mapH_mem_Hδ hξ
  rw [hB, Submodule.mem_bot] at h
  exact (Submodule.mem_bot k).mpr (hφ.1 (h.trans (map_zero φ.mapH).symm))

/-- If all nonzero diagonal degrees vanish, then `H_δ^0 = ⊤`. -/
theorem Hδ_zero_eq_top_of_ne_zero {A : GComplex k} (h : ∀ n : ℤ, n ≠ 0 → A.Hδ n = ⊥) :
    A.Hδ 0 = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
  rw [hs]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.1 + p.2 = 0
  · exact Hdeg_le_Hδ A hp (A.HProj_mem p ξ)
  · have hmem : A.HProj p ξ ∈ A.Hδ (p.1 + p.2) := Hdeg_le_Hδ A rfl (A.HProj_mem p ξ)
    rw [h _ hp, Submodule.mem_bot] at hmem
    rw [hmem]
    exact zero_mem _

/-- Every nonzero diagonal cohomology of a zero-differential order-graded complex vanishes. -/
theorem ofOrderGrading_Hδ_eq_bot {A : Type} [Ring A] [Algebra k A]
    (grade : ℤ → Submodule k A) (internal : DirectSum.IsInternal grade) {n : ℤ} (hn : n ≠ 0) :
    (ofOrderGrading grade internal).Hδ n = ⊥ := by
  let C := ofOrderGrading grade internal
  apply bot_unique
  refine iSup_le fun h => ?_
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := exists_cls_of_mem_Hdeg C hξ
  rw [ofOrderGrading_deg_eq_bot grade internal (by omega), Submodule.mem_bot] at hdeg
  exact (Submodule.mem_bot k).mpr ((C.cls_eq_zero_iff_exists x hx).2 ⟨0, hdeg.symm⟩)

/-- For a zero-differential order-graded complex, `ofOrderGradingClass` is a linear equivalence
onto total cohomology (and onto `H_δ^0`). -/
@[expose] def ofOrderGradingClassEquiv {A : Type} [Ring A] [Algebra k A]
    (grade : ℤ → Submodule k A) (internal : DirectSum.IsInternal grade) :
    A ≃ₗ[k] (ofOrderGrading grade internal).H :=
  LinearEquiv.ofBijective (ofOrderGradingClass grade internal)
    ⟨ofOrderGradingClass_injective grade internal, fun ξ => by
      obtain ⟨x, _, rfl⟩ := (ofOrderGrading grade internal).exists_cls ξ
      exact ⟨x, rfl⟩⟩

/-! ### Bigraded deformation retracts: composition, tensoring, and units -/

namespace DeformationRetract

variable {A A' B B' C : GComplex k}

/-- Identity deformation retract. -/
@[expose] def id (A : GComplex k) : DeformationRetract A A where
  project := Hom.id A
  embed := Hom.id A
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include _ := rfl
  contract x := by simp [Hom.id]

/-- Compose two bigraded deformation retracts. -/
@[expose] def trans (r : DeformationRetract A B) (s : DeformationRetract B C) :
    DeformationRetract A C where
  project := s.project.comp r.project
  embed := r.embed.comp s.embed
  homotopy := r.homotopy + r.embed.f ∘ₗ s.homotopy ∘ₗ r.project.f
  homotopy_deg hx := add_mem (r.homotopy_deg hx)
    (r.embed.map_mem_deg (s.homotopy_deg (r.project.map_mem_deg hx)))
  project_include x := by
    change s.project.f (r.project.f (r.embed.f (s.embed.f x))) = x
    rw [r.project_include, s.project_include]
  contract x := by
    change A.d (r.homotopy x + r.embed.f (s.homotopy (r.project.f x))) +
        (r.homotopy (A.d x) + r.embed.f (s.homotopy (r.project.f (A.d x)))) =
      x - r.embed.f (s.embed.f (s.project.f (r.project.f x)))
    rw [map_add, ← r.embed.comm_apply, r.project.comm_apply]
    have h1 := r.contract x
    have h2 := congrArg r.embed.f (s.contract (r.project.f x))
    rw [map_add, map_sub] at h2
    calc
      A.d (r.homotopy x) + r.embed.f (B.d (s.homotopy (r.project.f x))) +
          (r.homotopy (A.d x) + r.embed.f (s.homotopy (B.d (r.project.f x))))
        = (A.d (r.homotopy x) + r.homotopy (A.d x)) +
          (r.embed.f (B.d (s.homotopy (r.project.f x))) +
            r.embed.f (s.homotopy (B.d (r.project.f x)))) := by abel
      _ = (x - r.embed.f (r.project.f x)) +
          (r.embed.f (r.project.f x) - r.embed.f (s.embed.f (s.project.f (r.project.f x)))) := by
        rw [h1, h2]
      _ = x - r.embed.f (s.embed.f (s.project.f (r.project.f x))) := by abel

private theorem homotopy_sgn (r : DeformationRetract A A') (x : A.V) :
    A.sgn (r.homotopy x) = -r.homotopy (A.sgn x) := by
  suffices h : A.sgn ∘ₗ r.homotopy = -(r.homotopy ∘ₗ A.sgn) from LinearMap.congr_fun h x
  refine A.hom_ext fun h q y hy => ?_
  change A.sgn (r.homotopy y) = -r.homotopy (A.sgn y)
  rw [A.sgn_deg _ _ _ (r.homotopy_deg hy), A.sgn_deg _ _ _ hy, map_zsmul,
    negOnePow_pred_val, neg_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor product of two bigraded deformation retracts over any commutative ring `k`. -/
@[expose] def tensor (r : DeformationRetract A A') (s : DeformationRetract B B') :
    DeformationRetract (A.tensor B) (A'.tensor B') where
  project := r.project.tensorMap s.project
  embed := r.embed.tensorMap s.embed
  homotopy := TensorProduct.map r.homotopy LinearMap.id +
    TensorProduct.map (A.sgn ∘ₗ (r.embed.comp r.project).f) s.homotopy
  homotopy_deg {h q z} hz := by
    refine (tensorDeg_le A B
      (S := ((A.tensor B).deg (h - 1) q).comap
        (TensorProduct.map r.homotopy LinearMap.id +
          TensorProduct.map (A.sgn ∘ₗ (r.embed.comp r.project).f) s.homotopy)) ?_) hz
    intro a b x y hx hy
    change r.homotopy x ⊗ₜ[k] y + A.sgn ((r.embed.comp r.project).f x) ⊗ₜ[k] s.homotopy y ∈
      (A.tensor B).deg (h - 1) q
    refine add_mem
      (tmul_mem_tensorDeg A B (r.homotopy_deg hx) hy (by ring) (by ring))
      (tmul_mem_tensorDeg A B (A.sgn_mem ((r.embed.comp r.project).map_mem_deg hx))
        (s.homotopy_deg hy) (by ring) (by ring))
  project_include z := by
    suffices h : (r.project.tensorMap s.project).f ∘ₗ (r.embed.tensorMap s.embed).f = LinearMap.id
      from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r.project.f (r.embed.f x) ⊗ₜ[k] s.project.f (s.embed.f y) = x ⊗ₜ[k] y
    rw [r.project_include, s.project_include]
  contract z := by
    let H : (A.tensor B).V →ₗ[k] (A.tensor B).V :=
      TensorProduct.map r.homotopy LinearMap.id +
        TensorProduct.map (A.sgn ∘ₗ (r.embed.comp r.project).f) s.homotopy
    suffices h : (A.tensor B).d ∘ₗ H + H ∘ₗ (A.tensor B).d =
        LinearMap.id - (r.embed.tensorMap s.embed).f ∘ₗ (r.project.tensorMap s.project).f from
      LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    let p := r.embed.comp r.project
    have hH (u : A.V) (v : B.V) :
        H (u ⊗ₜ[k] v) = (r.homotopy u ⊗ₜ[k] v : A.V ⊗[k] B.V) +
          (A.sgn (p.f u) ⊗ₜ[k] s.homotopy v : A.V ⊗[k] B.V) := rfl
    have h1 : (A.tensor B).d (H (x ⊗ₜ[k] y)) + H ((A.tensor B).d (x ⊗ₜ[k] y)) =
        ((A.d (r.homotopy x) + r.homotopy (A.d x)) ⊗ₜ[k] y : A.V ⊗[k] B.V) +
          (p.f x ⊗ₜ[k] (B.d (s.homotopy y) + s.homotopy (B.d y)) : A.V ⊗[k] B.V) := by
      rw [hH, map_add (A.tensor B).d, tensor_d_tmul, tensor_d_tmul, tensor_d_tmul,
        map_add H, hH, hH, homotopy_sgn, A.d_sgn, ← p.comm_apply, p.sgn_apply, A.sgn_sgn,
        neg_tmul, neg_tmul, add_tmul, tmul_add]
      abel
    have h2 : ((A.d (r.homotopy x) + r.homotopy (A.d x)) ⊗ₜ[k] y : A.V ⊗[k] B.V) +
        (p.f x ⊗ₜ[k] (B.d (s.homotopy y) + s.homotopy (B.d y)) : A.V ⊗[k] B.V) =
        (x ⊗ₜ[k] y : A.V ⊗[k] B.V) -
          (r.embed.f (r.project.f x) ⊗ₜ[k] s.embed.f (s.project.f y) : A.V ⊗[k] B.V) := by
      rw [r.contract, s.contract, sub_tmul, tmul_sub]
      change (x ⊗ₜ[k] y - p.f x ⊗ₜ[k] y) +
          (p.f x ⊗ₜ[k] y - p.f x ⊗ₜ[k] s.embed.f (s.project.f y)) =
        x ⊗ₜ[k] y - p.f x ⊗ₜ[k] s.embed.f (s.project.f y)
      abel
    exact h1.trans h2

/-- Contracting `A ⊗ unit k` onto `A`. -/
@[expose] def unitRight (A : GComplex k) : DeformationRetract (A.tensor (GComplex.unit k)) A where
  project :=
    { f := (TensorProduct.rid k A.V).toLinearMap
      comm := TensorProduct.ext' fun x (c : k) => by
        change (TensorProduct.rid k A.V)
            (A.d x ⊗ₜ[k] c + A.sgn x ⊗ₜ[k] (0 : k)) =
          A.d ((TensorProduct.rid k A.V) (x ⊗ₜ[k] c))
        simp [map_smul]
      deg_le h q _ hz := (tensorDeg_le A (GComplex.unit k)
        (S := (A.deg h q).comap (TensorProduct.rid k A.V).toLinearMap)
        (fun a b x (c : k) hx hc => by
          by_cases h0 : h - a = 0 ∧ q - b = 0
          · have ha : a = h := by omega
            have hb : b = q := by omega
            subst ha; subst hb
            change c • x ∈ A.deg a b
            exact Submodule.smul_mem _ c hx
          · have hc' : c = 0 := by
              change c ∈ (if h - a = 0 ∧ q - b = 0 then ⊤ else ⊥ : Submodule k k) at hc
              rwa [ite_eq_right h0, Submodule.mem_bot] at hc
            change c • x ∈ A.deg h q
            rw [hc', zero_smul]
            exact zero_mem _)) hz }
  embed :=
    { f := (TensorProduct.rid k A.V).symm.toLinearMap
      comm := LinearMap.ext fun x => by
        change A.d x ⊗ₜ[k] (1 : k) = A.d x ⊗ₜ[k] (1 : k) + A.sgn x ⊗ₜ[k] (0 : k)
        simp
      deg_le h q x hx := by
        change x ⊗ₜ[k] (1 : k) ∈ (A.tensor (GComplex.unit k)).deg h q
        exact tmul_mem_tensorDeg A (GComplex.unit k) hx
          (show (1 : k) ∈ (GComplex.unit k).deg 0 0 by
            change (1 : k) ∈ (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k)
            simp only [and_self, ↓reduceIte, Submodule.mem_top])
          (add_zero h) (add_zero q) }
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include x := by
    change (TensorProduct.rid k A.V) (x ⊗ₜ[k] (1 : k)) = x
    simp
  contract (z : A.V ⊗[k] k) := by
    change (A.tensor (GComplex.unit k)).d 0 + 0 =
      z - (TensorProduct.rid k A.V).symm ((TensorProduct.rid k A.V) z)
    simp only [map_zero, add_zero, LinearEquiv.symm_apply_apply, sub_self]
    rfl

end DeformationRetract

/-! ### Bigraded 1-variable Koszul complex `Koszul₁` and contraction for `x = X` in `S[X]` -/

section Koszul1

variable (S : Type) [CommRing S] [Algebra k S]
  (grade : ℤ → Submodule k S) [GradedAlgebra grade]

/-- Multiplication by a weight-`m` element `x ∈ grade m` as a bidegree-`(0, 0)` chain map
on the zero-differential order-graded complex of `S`. -/
@[expose] def mulByHom (m : ℤ) (x : S) (hx : x ∈ grade m) :
    Hom ((ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)).orderShift m)
      (ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)) where
  f := LinearMap.mulRight k x
  comm := by
    ext a
    change (0 : S) * x = (0 : S)
    exact zero_mul x
  deg_le h q a ha := by
    change a * x ∈ orderDeg grade h q
    change a ∈ orderDeg grade (h + 2 * m) (q - 2 * m) at ha
    unfold orderDeg at ha ⊢
    split at ha
    · rename_i hp
      have hdiv : (q - 2 * m) / 2 = q / 2 - m := by omega
      have hcond : h = -2 * (q / 2) ∧ q = 2 * (q / 2) := by omega
      rw [ite_eq_left hcond]
      have hmem : a * x ∈ grade ((q - 2 * m) / 2 + m) := SetLike.mul_mem_graded ha hx
      rwa [show (q - 2 * m) / 2 + m = q / 2 by omega] at hmem
    · rw [(Submodule.mem_bot k).mp ha, zero_mul]
      exact zero_mem _

/-- The bigraded 1-variable Koszul complex `Koszul₁ S x` for `x ∈ grade m`:
`S · e ⊕ S` with exterior generator `e = (1, 0)` in bidegree `(-2m - 1, 2m)` and
differential `d (a, b) = (0, a * x)` (X l.6147–6163). -/
@[expose, reducible] def koszul1 (m : ℤ) (x : S) (hx : x ∈ grade m) : GComplex k :=
  GComplex.cone (mulByHom S grade m x hx)

/-- The exterior generator `e = (1, 0)` sits in bidegree `(-2m - 1, 2m)`. -/
theorem koszul1_e_mem (m : ℤ) (x : S) (hx : x ∈ grade m) :
    (((1 : S), (0 : S)) : S × S) ∈ (koszul1 S grade m x hx).deg (-2 * m - 1) (2 * m) := by
  refine ⟨?_, zero_mem _⟩
  change (1 : S) ∈ orderDeg grade (-2 * m - 1 + 1 + 2 * m) (2 * m - 2 * m)
  rw [show -2 * m - 1 + 1 + 2 * m = -2 * (0 : ℤ) by ring,
    show 2 * m - 2 * m = 2 * (0 : ℤ) by ring]
  change (1 : S) ∈ (ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)).deg
    (-2 * (0 : ℤ)) (2 * (0 : ℤ))
  rw [ofOrderGrading_deg]
  exact SetLike.one_mem_graded grade

/-- The differential sends `(a, b)` to `(0, a * x)`. -/
theorem koszul1_d_apply (m : ℤ) (x : S) (hx : x ∈ grade m) (a b : S) :
    (koszul1 S grade m x hx).d ((a, b) : S × S) = ((0 : S), a * x) := by
  have h := cone_d_apply (mulByHom S grade m x hx) a b
  exact h.trans (by simp [mulByHom, ofOrderGrading])

/-- The differential sends the exterior generator `e` to `x`. -/
theorem koszul1_d_e (m : ℤ) (x : S) (hx : x ∈ grade m) :
    (koszul1 S grade m x hx).d (((1 : S), (0 : S)) : S × S) = ((0 : S), x) := by
  rw [koszul1_d_apply, one_mul]

/-! ### Polynomial grading extending `grade` by a variable `X` of weight `m` -/

/-- Weight-`r` homogeneous polynomials in `Polynomial S` when `Polynomial.X` has weight `m`. -/
@[expose] def polyGrade (m : ℤ) (r : ℤ) : Submodule k (Polynomial S) where
  carrier := {p | ∀ j : ℕ, p.coeff j ∈ grade (r - (j : ℤ) * m)}
  add_mem' ha hb j := by
    rw [Polynomial.coeff_add]
    exact add_mem (ha j) (hb j)
  zero_mem' j := by
    rw [Polynomial.coeff_zero]
    exact zero_mem _
  smul_mem' c p hp j := by
    change c • p.coeff j ∈ grade (r - (j : ℤ) * m)
    exact Submodule.smul_mem _ c (hp j)

private def coeffProj (r : ℤ) : S →ₗ[k] S :=
  (grade r).subtype ∘ₗ
    DirectSum.component k ℤ (fun i => grade i) r ∘ₗ
    (DirectSum.decomposeLinearEquiv grade).toLinearMap

private theorem coeffProj_of_mem_ne {r t : ℤ} (hne : t ≠ r) {s : S} (hs : s ∈ grade t) :
    coeffProj S grade r s = 0 := by
  change ((DirectSum.decompose grade s r : grade r) : S) = 0
  rw [DirectSum.decompose_of_mem grade hs, DirectSum.of_eq_of_ne _ _ _ hne.symm]
  rfl

private theorem eq_zero_of_coeffProj (s : S) (h : ∀ r, coeffProj S grade r s = 0) : s = 0 := by
  have h0 : DirectSum.decomposeLinearEquiv grade s = 0 := by
    refine DFinsupp.ext fun r => ?_
    have := h r
    simp only [coeffProj, LinearMap.comp_apply, Submodule.subtype_apply,
      ZeroMemClass.coe_eq_zero, LinearEquiv.coe_toLinearMap] at this
    exact this
  exact (DirectSum.decomposeLinearEquiv grade).injective (h0.trans (map_zero _).symm)

theorem polyGrade_isInternal (m : ℤ) : DirectSum.IsInternal (polyGrade S grade m) := by
  classical
  refine isInternal_of_proj (polyGrade S grade m)
    (fun _ : ℕ × ℤ => S) (fun p => p.2 + (p.1 : ℤ) * m)
    (fun p => coeffProj S grade p.2 ∘ₗ (Polynomial.lcoeff S p.1).restrictScalars k) ?_ ?_ ?_
  · rw [eq_top_iff]
    intro p _
    rw [p.as_sum_support]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hdec : p.coeff j = ∑ r ∈ (DirectSum.decompose grade (p.coeff j)).support,
        ((DirectSum.decompose grade (p.coeff j) r : grade r) : S) := by
      have h := (DirectSum.decompose grade).left_inv (p.coeff j)
      conv_lhs => rw [← h]
      change DirectSum.coeAddMonoidHom grade (DirectSum.decompose grade (p.coeff j)) = _
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      rfl
    rw [hdec, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    refine Submodule.mem_iSup_of_mem (r + (j : ℤ) * m) ?_
    intro n
    by_cases hjn : j = n
    · subst hjn
      simpa only [Polynomial.coeff_monomial, Finsupp.single_eq_same, add_sub_cancel_right] using
        (DirectSum.decompose grade (p.coeff j) r).property
    · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hjn)]
      exact zero_mem _
  · intro r p hne q hq
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply]
    refine coeffProj_of_mem_ne S grade (t := r - (p.1 : ℤ) * m) ?_ (hq p.1)
    intro heq
    exact hne (by omega)
  · intro p hp
    ext j
    rw [Polynomial.coeff_zero]
    exact eq_zero_of_coeffProj S grade (p.coeff j) fun r => hp (j, r)

/-- `Polynomial S` is `ℤ`-graded with `C s` of the weight of `s` and `X` of weight `m`. -/
@[expose, instance_reducible] def polyGradedAlgebra (m : ℤ) :
    GradedAlgebra (polyGrade S grade m) where
  toDecomposition := (polyGrade_isInternal S grade m).chooseDecomposition
  one_mem j := by
    rw [Polynomial.coeff_one]
    split_ifs with hj
    · subst hj
      simpa using SetLike.one_mem_graded grade
    · exact zero_mem _
  mul_mem i j p q hp hq n := by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ab hab => ?_
    have hsum : ab.1 + ab.2 = n := by simpa using hab
    have hmem := SetLike.mul_mem_graded (hp ab.1) (hq ab.2)
    have heq : (i - (ab.1 : ℤ) * m) + (j - (ab.2 : ℤ) * m) = (i + j) - (n : ℤ) * m := by
      have : (ab.1 : ℤ) + (ab.2 : ℤ) = (n : ℤ) := by exact_mod_cast hsum
      rw [← this]
      ring
    rwa [heq] at hmem

omit [GradedAlgebra grade] in
theorem polyGrade_C (m r : ℤ) {s : S} (hs : s ∈ grade r) :
    Polynomial.C s ∈ polyGrade S grade m r := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs with hj
  · subst hj
    simpa using hs
  · exact zero_mem _

theorem polyGrade_X (m : ℤ) : Polynomial.X ∈ polyGrade S grade m m := by
  intro j
  rw [Polynomial.coeff_X]
  split_ifs with hj
  · subst hj
    simpa using SetLike.one_mem_graded grade
  · exact zero_mem _

/-- Explicit bigraded deformation retract of `Koszul₁ (Polynomial S) X` onto `S`:
`project (a, b) = b.coeff 0`, `embed s = (0, C s)`, `homotopy (a, b) = (b.divX, 0)`. -/
@[expose] def koszul1PolyRetract (m : ℤ) :
    letI := polyGradedAlgebra S grade m
    DeformationRetract
      (koszul1 (Polynomial S) (polyGrade S grade m) m Polynomial.X (polyGrade_X S grade m))
      (ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)) := by
  letI := polyGradedAlgebra S grade m
  let divXLin : Polynomial S →ₗ[k] Polynomial S :=
    { toFun := Polynomial.divX
      map_add' := fun p q => by ext j; simp [Polynomial.coeff_divX]
      map_smul' := fun c p => by
        ext j
        rw [Polynomial.coeff_divX, RingHom.id_apply]
        change c • p.coeff (j + 1) = c • p.divX.coeff j
        rw [Polynomial.coeff_divX] }
  refine
    { project :=
        { f := (Polynomial.lcoeff S 0).restrictScalars k ∘ₗ
            LinearMap.snd k (Polynomial S) (Polynomial S)
          comm := LinearMap.ext fun p => by
            obtain ⟨a, b⟩ := p
            change ((koszul1 (Polynomial S) (polyGrade S grade m) m Polynomial.X
              (polyGrade_X S grade m)).d (a, b)).2.coeff 0 = (0 : S)
            rw [koszul1_d_apply]
            exact Polynomial.coeff_mul_X_zero a
          deg_le h q p hp := by
            obtain ⟨a, b⟩ := p
            obtain ⟨_, hb⟩ := hp
            change b.coeff 0 ∈ orderDeg grade h q
            change b ∈ orderDeg (polyGrade S grade m) h q at hb
            unfold orderDeg at hb ⊢
            split at hb
            · rename_i hcond
              rw [ite_eq_left hcond]
              simpa using hb 0
            · rw [(Submodule.mem_bot k).mp hb, Polynomial.coeff_zero]
              exact zero_mem _ }
      embed :=
        { f := LinearMap.inr k (Polynomial S) (Polynomial S) ∘ₗ
            (Polynomial.CAlgHom (R := S)).toLinearMap.restrictScalars k
          comm := LinearMap.ext fun s => by
            change ((0 : Polynomial S), Polynomial.C (0 : S)) =
              (koszul1 (Polynomial S) (polyGrade S grade m) m Polynomial.X
                (polyGrade_X S grade m)).d ((0 : Polynomial S), Polynomial.C s)
            rw [koszul1_d_apply, zero_mul, map_zero]
          deg_le h q s hs := by
            refine ⟨zero_mem _, ?_⟩
            change Polynomial.C s ∈ orderDeg (polyGrade S grade m) h q
            change s ∈ orderDeg grade h q at hs
            unfold orderDeg at hs ⊢
            split at hs
            · rename_i hcond
              rw [ite_eq_left hcond]
              exact polyGrade_C S grade m (q / 2) hs
            · rw [(Submodule.mem_bot k).mp hs, map_zero]
              exact zero_mem _ }
      homotopy := LinearMap.inl k (Polynomial S) (Polynomial S) ∘ₗ
        divXLin ∘ₗ LinearMap.snd k (Polynomial S) (Polynomial S)
      homotopy_deg := fun {h q p} hp => by
        obtain ⟨a, b⟩ := p
        obtain ⟨_, hb⟩ := hp
        refine ⟨?_, zero_mem _⟩
        change b.divX ∈ orderDeg (polyGrade S grade m) (h - 1 + 1 + 2 * m) (q - 2 * m)
        change b ∈ orderDeg (polyGrade S grade m) h q at hb
        unfold orderDeg at hb ⊢
        split at hb
        · rename_i hcond
          have hcond' : h - 1 + 1 + 2 * m = -2 * ((q - 2 * m) / 2) ∧
              q - 2 * m = 2 * ((q - 2 * m) / 2) := by omega
          rw [ite_eq_left hcond']
          intro j
          rw [Polynomial.coeff_divX]
          have hmem := hb (j + 1)
          have heq : q / 2 - ((j + 1 : ℕ) : ℤ) * m = (q - 2 * m) / 2 - (j : ℤ) * m := by
            have hq : (q - 2 * m) / 2 = q / 2 - m := by omega
            rw [hq]
            push_cast
            ring
          rwa [heq] at hmem
        · rw [(Submodule.mem_bot k).mp hb, Polynomial.divX_zero]
          exact zero_mem _
      project_include := fun s => by
        change (Polynomial.C s).coeff 0 = s
        simp
      contract := fun p => by
        obtain ⟨a, b⟩ := p
        let K := koszul1 (Polynomial S) (polyGrade S grade m) m Polynomial.X
          (polyGrade_X S grade m)
        change K.d (b.divX, 0) + ((K.d (a, b)).2.divX, 0) = (a, b) - (0, Polynomial.C (b.coeff 0))
        rw [koszul1_d_apply, koszul1_d_apply]
        apply Prod.ext
        · change (0 : Polynomial S) + (a * Polynomial.X).divX = a - 0
          rw [zero_add, sub_zero]
          ext j
          rw [Polynomial.coeff_divX, Polynomial.coeff_mul_X]
        · change b.divX * Polynomial.X + 0 = b - Polynomial.C (b.coeff 0)
          rw [add_zero]
          exact eq_sub_of_add_eq (Polynomial.divX_mul_X_add b) }

end Koszul1

/-! ### Iterated Koszul complex over `r` independent weighted variables -/

/-- The trivial weight-0 grading on the ground ring `k`. -/
@[expose] def trivialGrade (k : Type) [CommRing k] (n : ℤ) : Submodule k k :=
  if n = 0 then ⊤ else ⊥

theorem trivialGrade_isInternal (k : Type) [CommRing k] :
    DirectSum.IsInternal (trivialGrade k) := by
  refine isInternal_of_proj (trivialGrade k) (fun _ : Unit => k) (fun _ => (0 : ℤ))
    (fun _ => LinearMap.id) ?_ ?_ ?_
  · rw [eq_top_iff]
    refine le_trans ?_ (le_iSup (trivialGrade k) 0)
    simp [trivialGrade]
  · intro i _ hne
    simp [trivialGrade, Ne.symm hne]
  · intro x hx
    exact hx ()

/-- `k` as a `ℤ`-graded `k`-algebra concentrated in weight `0`. -/
@[expose, instance_reducible] def trivialGradedAlgebra (k : Type) [CommRing k] :
    GradedAlgebra (trivialGrade k) where
  toDecomposition := (trivialGrade_isInternal k).chooseDecomposition
  one_mem := by simp [trivialGrade]
  mul_mem i j x y hx hy := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; simp [trivialGrade]
      · simp only [trivialGrade, ite_eq_right hj, Submodule.mem_bot] at hy
        rw [hy, mul_zero]
        exact zero_mem _
    · simp only [trivialGrade, ite_eq_right hi, Submodule.mem_bot] at hx
      rw [hx, zero_mul]
      exact zero_mem _

/-- The 1-variable bigraded Koszul complex `Koszul₁ (Polynomial k) X` with `X` of weight `m`. -/
@[expose, reducible] def koszul1Var (k : Type) [CommRing k] (m : ℤ) : GComplex k :=
  letI := trivialGradedAlgebra k
  letI := polyGradedAlgebra k (trivialGrade k) m
  koszul1 (Polynomial k) (polyGrade k (trivialGrade k) m) m Polynomial.X
    (polyGrade_X k (trivialGrade k) m)

/-- The order-graded complex of `k` with trivial grading is isomorphic to `GComplex.unit k`. -/
@[expose] def trivialOrderEquivUnit (k : Type) [CommRing k] :
    letI := trivialGradedAlgebra k
    DeformationRetract
      (ofOrderGrading (trivialGrade k) (DirectSum.Decomposition.isInternal (trivialGrade k)))
      (GComplex.unit k) := by
  letI := trivialGradedAlgebra k
  refine
    { project :=
        { f := LinearMap.id
          comm := rfl
          deg_le h q (x : k) hx := by
            change x ∈ orderDeg (trivialGrade k) h q at hx
            change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k)
            unfold orderDeg at hx
            split at hx
            · rename_i hcond
              by_cases hq : q / 2 = 0
              · have h0 : h = 0 ∧ q = 0 := by omega
                simp [h0]
              · simp only [trivialGrade, ite_eq_right hq, Submodule.mem_bot] at hx
                rw [hx]
                exact zero_mem _
            · rw [(Submodule.mem_bot k).mp hx]
              exact zero_mem _ }
      embed :=
        { f := LinearMap.id
          comm := rfl
          deg_le h q (x : k) hx := by
            change x ∈ (if h = 0 ∧ q = 0 then ⊤ else ⊥ : Submodule k k) at hx
            change x ∈ orderDeg (trivialGrade k) h q
            by_cases h0 : h = 0 ∧ q = 0
            · rcases h0 with ⟨rfl, rfl⟩
              simp [orderDeg, trivialGrade]
            · rw [ite_eq_right h0, Submodule.mem_bot] at hx
              rw [hx]
              exact zero_mem _ }
      homotopy := 0
      homotopy_deg _ := zero_mem _
      project_include _ := rfl
      contract (x : k) := by
        change (0 : k) + (0 : k) = x - x
        simp }

/-- Explicit deformation retract of `koszul1Var k m` onto `GComplex.unit k`. -/
@[expose] def koszul1VarRetract (k : Type) [CommRing k] (m : ℤ) :
    DeformationRetract (koszul1Var k m) (GComplex.unit k) :=
  letI := trivialGradedAlgebra k
  (koszul1PolyRetract k (trivialGrade k) m).trans (trivialOrderEquivUnit k)

/-- Iterated `GComplex.tensor` of `r` independent 1-variable Koszul complexes with weights `w`. -/
@[expose] def iterKoszul (k : Type) [CommRing k] : ∀ {r : ℕ}, (Fin r → ℤ) → GComplex k
  | 0, _ => GComplex.unit k
  | _ + 1, w => (iterKoszul k (Fin.init w)).tensor (koszul1Var k (w (Fin.last _)))

/-- Explicit deformation retract of `iterKoszul k w` onto `GComplex.unit k`. -/
@[expose] def iterKoszulRetract (k : Type) [CommRing k] :
    ∀ {r : ℕ} (w : Fin r → ℤ), DeformationRetract (iterKoszul k w) (GComplex.unit k)
  | 0, _ => DeformationRetract.id (GComplex.unit k)
  | _ + 1, w =>
    ((iterKoszulRetract k (Fin.init w)).tensor (koszul1VarRetract k (w (Fin.last _)))).trans
      (DeformationRetract.unitRight (GComplex.unit k))

/-- The bidegree-`(0, 0)` closed unit element `1` in `iterKoszul k w`. -/
@[expose] def iterKoszulUnit (k : Type) [CommRing k] {r : ℕ} (w : Fin r → ℤ) :
    (iterKoszul k w).V :=
  (iterKoszulRetract k w).embed.f (1 : k)

theorem iterKoszulUnit_closed (k : Type) [CommRing k] {r : ℕ} (w : Fin r → ℤ) :
    (iterKoszul k w).d (iterKoszulUnit k w) = 0 :=
  (iterKoszulRetract k w).embed.map_closed rfl

theorem iterKoszulUnit_mem (k : Type) [CommRing k] {r : ℕ} (w : Fin r → ℤ) :
    iterKoszulUnit k w ∈ (iterKoszul k w).deg 0 0 :=
  (iterKoszulRetract k w).embed.map_mem_deg (by
    change (1 : k) ∈ (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k)
    simp only [and_self, ↓reduceIte, Submodule.mem_top])

theorem iterKoszulRetract_project_unit (k : Type) [CommRing k] {r : ℕ} (w : Fin r → ℤ) :
    (iterKoszulRetract k w).project.f (iterKoszulUnit k w) = (1 : k) :=
  (iterKoszulRetract k w).project_include (1 : k)

/-! ### Maps on directed colimits and homogeneous multiplication telescopes -/

namespace DirectedComplex

open Module.DirectLimit

variable {ι : Type} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]

omit [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι] in
private theorem cohomologyDirectedSystem (P : DirectedComplex k ι) :
    DirectedSystem (fun i => (P.stage i).H) (fun {i j} h => (P.transition i j h).mapH) where
  map_self i ξ := by
    refine (Hom.mapH_congr (ψ := Hom.id (P.stage i)) ?_ ξ).trans (Hom.mapH_id _ ξ)
    exact fun x => P.directedSystem.map_self x
  map_map := fun {i j l} hij hjl ξ => by
    rw [← Hom.mapH_comp]
    exact Hom.mapH_congr (fun x => P.directedSystem.map_map hij hjl x) ξ

private def mapColimitLin (P Q : DirectedComplex k ι) (φ : ∀ i, Hom (P.stage i) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x)) :
    P.colimit.V →ₗ[k] Q.colimit.V :=
  letI := P.directedSystem
  letI := Q.directedSystem
  Module.DirectLimit.lift k ι (fun i => (P.stage i).V) P.step
    (fun i => (Q.intoColimit i).f ∘ₗ (φ i).f) fun i j h x => by
      simp only [LinearMap.comp_apply, hcomm i j h x]
      exact Q.intoColimit_transition h ((φ i).f x)

private theorem mapColimitLin_incl (P Q : DirectedComplex k ι)
    (φ : ∀ i, Hom (P.stage i) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x))
    (i : ι) (x : (P.stage i).V) :
    mapColimitLin P Q φ hcomm ((P.intoColimit i).f x) = (Q.intoColimit i).f ((φ i).f x) := by
  let _ := P.directedSystem
  let _ := Q.directedSystem
  exact Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
    (fun j => (Q.intoColimit j).f ∘ₗ (φ j).f) _ x

/-- A compatible family of chain maps between directed systems induces a chain map on colimits. -/
def mapColimit (P Q : DirectedComplex k ι) (φ : ∀ i, Hom (P.stage i) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x)) :
    Hom P.colimit Q.colimit where
  f := mapColimitLin P Q φ hcomm
  comm := by
    let _ := P.directedSystem
    let _ := Q.directedSystem
    refine Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => ?_
    change mapColimitLin P Q φ hcomm (P.colimit.d ((P.intoColimit i).f x)) =
      Q.colimit.d (mapColimitLin P Q φ hcomm ((P.intoColimit i).f x))
    rw [← (P.intoColimit i).comm_apply, mapColimitLin_incl, mapColimitLin_incl, (φ i).comm_apply,
      ← (Q.intoColimit i).comm_apply]
  deg_le h q _ hz := by
    let _ := P.directedSystem
    let _ := Q.directedSystem
    refine iSup_le (fun i => Submodule.map_le_iff_le_comap.mpr fun x hx => ?_) hz
    change mapColimitLin P Q φ hcomm ((P.intoColimit i).f x) ∈ Q.colimit.deg h q
    rw [mapColimitLin_incl]
    exact (Q.intoColimit i).map_mem_deg ((φ i).map_mem_deg hx)

theorem mapColimit_incl (P Q : DirectedComplex k ι) (φ : ∀ i, Hom (P.stage i) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x))
    (i : ι) (x : (P.stage i).V) :
    (mapColimit P Q φ hcomm).f ((P.intoColimit i).f x) = (Q.intoColimit i).f ((φ i).f x) :=
  mapColimitLin_incl P Q φ hcomm i x

private def mapColimitShiftLin (P Q : DirectedComplex k ι) (m : ℤ)
    (φ : ∀ i, Hom ((P.stage i).orderShift m) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x)) :
    P.colimit.V →ₗ[k] Q.colimit.V :=
  letI := P.directedSystem
  letI := Q.directedSystem
  Module.DirectLimit.lift k ι (fun i => (P.stage i).V) P.step
    (fun i => (Q.intoColimit i).f ∘ₗ (φ i).f) fun i j h x => by
      simp only [LinearMap.comp_apply, hcomm i j h x]
      exact Q.intoColimit_transition h ((φ i).f x)

private theorem mapColimitShiftLin_incl (P Q : DirectedComplex k ι) (m : ℤ)
    (φ : ∀ i, Hom ((P.stage i).orderShift m) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x))
    (i : ι) (x : (P.stage i).V) :
    mapColimitShiftLin P Q m φ hcomm ((P.intoColimit i).f x) =
      (Q.intoColimit i).f ((φ i).f x) := by
  let _ := P.directedSystem
  let _ := Q.directedSystem
  exact Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
    (fun j => (Q.intoColimit j).f ∘ₗ (φ j).f) _ x

/-- A compatible family of shifted chain maps `(P.stage i).orderShift m → Q.stage i` induces a
chain map `P.colimit.orderShift m → Q.colimit`. -/
def mapColimitShift (P Q : DirectedComplex k ι) (m : ℤ)
    (φ : ∀ i, Hom ((P.stage i).orderShift m) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x)) :
    Hom (P.colimit.orderShift m) Q.colimit where
  f := mapColimitShiftLin P Q m φ hcomm
  comm := by
    let _ := P.directedSystem
    let _ := Q.directedSystem
    refine Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => ?_
    change mapColimitShiftLin P Q m φ hcomm (P.colimit.d ((P.intoColimit i).f x)) =
      Q.colimit.d (mapColimitShiftLin P Q m φ hcomm ((P.intoColimit i).f x))
    rw [← (P.intoColimit i).comm_apply, mapColimitShiftLin_incl, mapColimitShiftLin_incl,
      (φ i).comm_apply, ← (Q.intoColimit i).comm_apply]
  deg_le h q _ hz := by
    let _ := P.directedSystem
    let _ := Q.directedSystem
    refine iSup_le (fun i => Submodule.map_le_iff_le_comap.mpr fun x hx => ?_) hz
    change mapColimitShiftLin P Q m φ hcomm ((P.intoColimit i).f x) ∈ Q.colimit.deg h q
    rw [mapColimitShiftLin_incl]
    exact (Q.intoColimit i).map_mem_deg ((φ i).map_mem_deg hx)

theorem mapColimitShift_incl (P Q : DirectedComplex k ι) (m : ℤ)
    (φ : ∀ i, Hom ((P.stage i).orderShift m) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x))
    (i : ι) (x : (P.stage i).V) :
    (mapColimitShift P Q m φ hcomm).f ((P.intoColimit i).f x) =
      (Q.intoColimit i).f ((φ i).f x) :=
  mapColimitShiftLin_incl P Q m φ hcomm i x

/-- If every stage map is a quasi-isomorphism, then the induced map on filtered colimits is
a quasi-isomorphism (X l.6157–6163). -/
theorem mapColimit_quasiIso (P Q : DirectedComplex k ι) (φ : ∀ i, Hom (P.stage i) (Q.stage i))
    (hcomm : ∀ i j (h : i ≤ j) x,
      (φ j).f ((P.transition i j h).f x) = (Q.transition i j h).f ((φ i).f x))
    (hqi : ∀ i, (φ i).QuasiIso) :
    (mapColimit P Q φ hcomm).QuasiIso := by
  let _ := P.directedSystem
  let _ := Q.directedSystem
  let _ := P.cohomologyDirectedSystem
  let _ := Q.cohomologyDirectedSystem
  have hsq : ∀ i ξ, (mapColimit P Q φ hcomm).mapH ((P.intoColimit i).mapH ξ) =
      (Q.intoColimit i).mapH ((φ i).mapH ξ) := fun i ξ => by
    obtain ⟨x, hx, rfl⟩ := (P.stage i).exists_cls ξ
    rw [Hom.mapH_cls, Hom.mapH_cls, Hom.mapH_cls, Hom.mapH_cls]
    exact Q.colimit.cls_congr _ _ (mapColimit_incl P Q φ hcomm i x)
  have hHcomm : ∀ i j (h : i ≤ j) ξ,
      (φ j).mapH ((P.transition i j h).mapH ξ) = (Q.transition i j h).mapH ((φ i).mapH ξ) :=
    fun i j h ξ => by
      rw [← Hom.mapH_comp, ← Hom.mapH_comp]
      exact Hom.mapH_congr (hcomm i j h) ξ
  let Hmap : Module.DirectLimit (fun i => (P.stage i).H) P.cohomologyStep →ₗ[k]
      Module.DirectLimit (fun i => (Q.stage i).H) Q.cohomologyStep :=
    Module.DirectLimit.lift k ι (fun i => (P.stage i).H) P.cohomologyStep
      (fun i => of k ι (fun j => (Q.stage j).H) Q.cohomologyStep i ∘ₗ (φ i).mapH)
      fun i j h ξ => by
        simp only [LinearMap.comp_apply, hHcomm i j h ξ]
        exact of_f
  have hcomp : (mapColimit P Q φ hcomm).mapH ∘ₗ P.cohomologyMap = Q.cohomologyMap ∘ₗ Hmap := by
    refine Module.DirectLimit.hom_ext fun i => LinearMap.ext fun ξ => ?_
    simp only [LinearMap.comp_apply, Hmap, cohomologyMap, Module.DirectLimit.lift_of, hsq i ξ]
  have hHbij : Function.Bijective Hmap := by
    constructor
    · intro x y hxy
      suffices h0 : ∀ z, Hmap z = 0 → z = 0 by
        exact sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, hxy, sub_self]))
      intro z hz
      obtain ⟨i, ξ, rfl⟩ := exists_of z
      simp only [Hmap, Module.DirectLimit.lift_of, LinearMap.comp_apply] at hz
      obtain ⟨j, hij, hj⟩ := of.zero_exact hz
      rw [← hHcomm i j hij ξ] at hj
      have h0 : (P.transition i j hij).mapH ξ = 0 :=
        (hqi j).1 (hj.trans (map_zero (φ j).mapH).symm)
      rw [← of_f (hij := hij), h0, map_zero]
    · intro y
      obtain ⟨i, η, rfl⟩ := exists_of y
      obtain ⟨ξ, hξ⟩ := (hqi i).2 η
      refine ⟨of k ι (fun j => (P.stage j).H) P.cohomologyStep i ξ, ?_⟩
      simp only [Hmap, Module.DirectLimit.lift_of, LinearMap.comp_apply, hξ]
  have hcbij : Function.Bijective ((mapColimit P Q φ hcomm).mapH ∘ₗ P.cohomologyMap) := by
    rw [hcomp]
    exact Q.cohomologyMap_bijective.comp hHbij
  exact (Function.Bijective.of_comp_iff (mapColimit P Q φ hcomm).mapH P.cohomologyMap_bijective).mp
    hcbij

private def liftColimitLin (P : DirectedComplex k ι) (C : GComplex k)
    (ψ : ∀ i, Hom (P.stage i) C)
    (hcomm : ∀ i j (h : i ≤ j) x, (ψ j).f ((P.transition i j h).f x) = (ψ i).f x) :
    P.colimit.V →ₗ[k] C.V :=
  letI := P.directedSystem
  Module.DirectLimit.lift k ι (fun i => (P.stage i).V) P.step (fun i => (ψ i).f) hcomm

/-- A compatible family of chain maps out of the stages induces a chain map out of the colimit. -/
def liftColimit (P : DirectedComplex k ι) (C : GComplex k) (ψ : ∀ i, Hom (P.stage i) C)
    (hcomm : ∀ i j (h : i ≤ j) x, (ψ j).f ((P.transition i j h).f x) = (ψ i).f x) :
    Hom P.colimit C where
  f := liftColimitLin P C ψ hcomm
  comm := by
    let _ := P.directedSystem
    refine Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => ?_
    change liftColimitLin P C ψ hcomm (P.colimit.d ((P.intoColimit i).f x)) =
      C.d (liftColimitLin P C ψ hcomm ((P.intoColimit i).f x))
    rw [← (P.intoColimit i).comm_apply]
    have h1 : liftColimitLin P C ψ hcomm ((P.intoColimit i).f ((P.stage i).d x)) =
        (ψ i).f ((P.stage i).d x) :=
      Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
        (fun j => (ψ j).f) hcomm ((P.stage i).d x)
    have h2 : liftColimitLin P C ψ hcomm ((P.intoColimit i).f x) = (ψ i).f x :=
      Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
        (fun j => (ψ j).f) hcomm x
    rw [h1, h2, (ψ i).comm_apply]
  deg_le h q _ hz := by
    let _ := P.directedSystem
    refine iSup_le (fun i => Submodule.map_le_iff_le_comap.mpr fun x hx => ?_) hz
    change liftColimitLin P C ψ hcomm ((P.intoColimit i).f x) ∈ C.deg h q
    have h2 : liftColimitLin P C ψ hcomm ((P.intoColimit i).f x) = (ψ i).f x :=
      Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
        (fun j => (ψ j).f) hcomm x
    rw [h2]
    exact (ψ i).map_mem_deg hx

theorem liftColimit_incl (P : DirectedComplex k ι) (C : GComplex k) (ψ : ∀ i, Hom (P.stage i) C)
    (hcomm : ∀ i j (h : i ≤ j) x, (ψ j).f ((P.transition i j h).f x) = (ψ i).f x)
    (i : ι) (x : (P.stage i).V) :
    (liftColimit P C ψ hcomm).f ((P.intoColimit i).f x) = (ψ i).f x := by
  let _ := P.directedSystem
  exact Module.DirectLimit.lift_of (G := fun j => (P.stage j).V) (f := P.step)
    (fun j => (ψ j).f) hcomm x

theorem exists_intoColimit (P : DirectedComplex k ι) (z : P.colimit.V) :
    ∃ (i : ι) (x : (P.stage i).V), (P.intoColimit i).f x = z := by
  let _ := P.directedSystem
  exact Module.DirectLimit.exists_of z

theorem intoColimit_eq_zero_iff (P : DirectedComplex k ι) (i : ι) (x : (P.stage i).V) :
    (P.intoColimit i).f x = 0 ↔ ∃ (j : ι) (h : i ≤ j), (P.transition i j h).f x = 0 := by
  let _ := P.directedSystem
  constructor
  · intro hx
    exact Module.DirectLimit.of.zero_exact hx
  · rintro ⟨j, h, hj⟩
    rw [← P.intoColimit_transition h x, hj, map_zero]

theorem colimit_d_eq_zero (P : DirectedComplex k ι) (hd : ∀ i, (P.stage i).d = 0) :
    P.colimit.d = 0 := by
  let _ := P.directedSystem
  refine Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => ?_
  change P.colimit.d ((P.intoColimit i).f x) = 0
  rw [← (P.intoColimit i).comm_apply, hd i, LinearMap.zero_apply, map_zero]

end DirectedComplex

/-- A chain map between zero-differential complexes is a quasi-isomorphism if it is bijective. -/
theorem Hom.quasiIso_of_bijective_of_d_zero {A B : GComplex k} (φ : Hom A B)
    (hA : A.d = 0) (hB : B.d = 0) (hbij : Function.Bijective φ.f) : φ.QuasiIso := by
  constructor
  · intro ξ η h
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := A.exists_cls η
    rw [φ.mapH_cls, φ.mapH_cls] at h
    have hsub : B.cls (φ.f x - φ.f y) (by simp [hB]) = 0 := by
      rw [← sub_eq_zero] at h
      exact h
    obtain ⟨w, hw⟩ := (B.cls_eq_zero_iff_exists _ _).mp hsub
    rw [hB, LinearMap.zero_apply] at hw
    have hxy : x = y := hbij.1 (sub_eq_zero.mp hw.symm)
    subst hxy
    rfl
  · intro η
    obtain ⟨y, _, rfl⟩ := B.exists_cls η
    obtain ⟨x, rfl⟩ := hbij.2 y
    exact ⟨A.cls x (by simp [hA]), rfl⟩

/-! ### Homogeneous multiplication telescope (localization at a weight-`m` element) -/

/-- Iterated application of a diagonal-degree-0 endomorphism `μ : A.orderShift m → A`. -/
@[expose] def mulIter (A : GComplex k) (m : ℤ) (μ : Hom (A.orderShift m) A)
    (r s : ℕ) (h : r ≤ s) :
    Hom (A.orderShift (-m * (r : ℤ))) (A.orderShift (-m * (s : ℤ))) where
  f := ((μ.f : Module.End k A.V) ^ (s - r) : Module.End k A.V)
  comm := by
    have hpow : ∀ n : ℕ, ((μ.f : Module.End k A.V) ^ n : Module.End k A.V) ∘ₗ A.d =
        A.d ∘ₗ ((μ.f : Module.End k A.V) ^ n : Module.End k A.V) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih,
          ← LinearMap.comp_assoc, μ.comm, LinearMap.comp_assoc]
    exact hpow (s - r)
  deg_le := fun h0 q0 x hx => by
    have hpow : ∀ (n : ℕ) (a b : ℤ) (y : A.V),
        y ∈ A.deg a b → ((μ.f : Module.End k A.V) ^ n : Module.End k A.V) y ∈
          A.deg (a - 2 * m * (n : ℤ)) (b + 2 * m * (n : ℤ)) := by
      intro n
      induction n with
      | zero =>
        intro a b y hy
        simpa using hy
      | succ n ih =>
        intro a b y hy
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
        have h1 := ih a b y hy
        refine μ.deg_le (a - 2 * m * ((n + 1 : ℕ) : ℤ)) (b + 2 * m * ((n + 1 : ℕ) : ℤ)) ?_
        change ((μ.f : Module.End k A.V) ^ n : Module.End k A.V) y ∈
          A.deg (a - 2 * m * ((n + 1 : ℕ) : ℤ) + 2 * m)
            (b + 2 * m * ((n + 1 : ℕ) : ℤ) - 2 * m)
        have he1 : a - 2 * m * ((n + 1 : ℕ) : ℤ) + 2 * m = a - 2 * m * (n : ℤ) := by
          push_cast; ring
        have he2 : b + 2 * m * ((n + 1 : ℕ) : ℤ) - 2 * m = b + 2 * m * (n : ℤ) := by
          push_cast; ring
        rwa [he1, he2]
    have hmem := hpow (s - r) (h0 + 2 * (-m * (r : ℤ))) (q0 - 2 * (-m * (r : ℤ))) x hx
    have hsr : ((s - r : ℕ) : ℤ) = (s : ℤ) - (r : ℤ) := Int.ofNat_sub h
    have he1 : h0 + 2 * (-m * (r : ℤ)) - 2 * m * ((s - r : ℕ) : ℤ) =
        h0 + 2 * (-m * (s : ℤ)) := by rw [hsr]; ring
    have he2 : q0 - 2 * (-m * (r : ℤ)) + 2 * m * ((s - r : ℕ) : ℤ) =
        q0 - 2 * (-m * (s : ℤ)) := by rw [hsr]; ring
    rwa [he1, he2] at hmem

/-- The homogeneous multiplication telescope inverting a weight-`m` endomorphism `μ`
(X l.6157–6163, 8003–8014). -/
@[expose] def mulTelescope (A : GComplex k) (m : ℤ) (μ : Hom (A.orderShift m) A) :
    DirectedComplex k ℕ where
  stage r := A.orderShift (-m * (r : ℤ))
  transition := mulIter A m μ
  directedSystem :=
    { map_self := fun r x => by
        change ((μ.f : Module.End k A.V) ^ (r - r) : Module.End k A.V) x = x
        simp
      map_map := fun {r s t} hrs hst x => by
        change ((μ.f : Module.End k A.V) ^ (r - s) : Module.End k A.V)
            (((μ.f : Module.End k A.V) ^ (s - t) : Module.End k A.V) x) =
          ((μ.f : Module.End k A.V) ^ (r - t) : Module.End k A.V) x
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_add,
          show (r - s) + (s - t) = r - t by omega] }

/-- A chain map intertwining homogeneous multiplication maps induces a map on telescopes. -/
def mulTelescopeMap {A B : GComplex k} (m : ℤ) (μA : Hom (A.orderShift m) A)
    (μB : Hom (B.orderShift m) B) (φ : Hom A B)
    (hμ : ∀ x, φ.f (μA.f x) = μB.f (φ.f x)) :
    Hom (mulTelescope A m μA).colimit (mulTelescope B m μB).colimit :=
  DirectedComplex.mapColimit (mulTelescope A m μA) (mulTelescope B m μB)
    (fun r => φ.orderShift (-m * (r : ℤ)))
    (fun r s _ x => by
      change φ.f (((μA.f : Module.End k A.V) ^ (s - r) : Module.End k A.V) x) =
        ((μB.f : Module.End k B.V) ^ (s - r) : Module.End k B.V) (φ.f x)
      have hpow : ∀ (n : ℕ) (y : A.V),
          φ.f (((μA.f : Module.End k A.V) ^ n : Module.End k A.V) y) =
            ((μB.f : Module.End k B.V) ^ n : Module.End k B.V) (φ.f y) := by
        intro n
        induction n with
        | zero => intro y; rfl
        | succ n ih =>
          intro y
          rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
            LinearMap.comp_apply, LinearMap.comp_apply, hμ, ih]
      exact hpow (s - r) x)

/-- Quasi-isomorphisms survive homogeneous localization along multiplication telescopes. -/
theorem mulTelescopeMap_quasiIso {A B : GComplex k} (m : ℤ) (μA : Hom (A.orderShift m) A)
    (μB : Hom (B.orderShift m) B) (φ : Hom A B)
    (hμ : ∀ x, φ.f (μA.f x) = μB.f (φ.f x)) (hφ : φ.QuasiIso) :
    (mulTelescopeMap m μA μB φ hμ).QuasiIso :=
  DirectedComplex.mapColimit_quasiIso _ _ _ _ fun r => Hom.orderShift_quasiIso hφ (-m * (r : ℤ))

end ExoticS4.GComplex
