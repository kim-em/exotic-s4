import ExoticS4.Paper.PlanarHom.AnnularBound
import ExoticS4.Paper.PlanarHom.BottomKunneth
import ExoticS4.Lib.Homological.Survival

/-!
# The Brundan-Stroppel bound for a tensor product of annular complexes

"Recovery of the annular Homs" (paper X, lines 4115-4127) compares the track-respecting part `A`
of the cut complex with "the tensor product of the annular Hom complexes of its nonempty tracks"
and concludes that "The `δ = 0` cohomology of `A` therefore has Euler degree zero".  For the
tensor product itself this is the statement proved here: if two complexes have chains only in
`δ ≥ 0` and both satisfy the Brundan-Stroppel bound (`GComplex.BrundanStroppelBound`: no nonzero
cocycle on `δ = 0` in `h < 0`), then so does their tensor product
(`GComplex.BrundanStroppelBound.tensor`).

The proof is the Künneth formula in the lowest degree
(`PlanarHom.ker_rTensor_inf_ker_lTensor`).  A cocycle `x` of `A ⊗ B` on `δ = 0` is a sum of
tensors of chains with `δ = 0`.  The two terms `(d ⊗ 1) x` and `(σ ⊗ d) x` of its differential
lie in different bidegrees of the pair, so both vanish, and `x` is a sum of tensors of cocycles
with `δ = 0`.  By the bound on the factors those live in `h ≥ 0`, so `x` vanishes if its total
`h` is negative.

Together with `PlanarHom.CutComplexTensorModel.brundanStroppelBound` this discharges the field
`bs` of `CutComplexTensorModel` when `P` is an iterated tensor product of annular cut complexes.
-/

namespace ExoticS4

open TensorProduct

namespace GComplex

variable {k : Type} [Field k]

/-- The projection of the total module of a bigraded complex onto the sum of the homogeneous
parts whose bidegree satisfies `P`. -/
noncomputable def res (A : GComplex k) (P : ℤ × ℤ → Prop) [DecidablePred P] : A.V →ₗ[k] A.V :=
  A.decomp.toLinearMap ∘ₗ
    DFinsupp.mapRange.linearMap
      (fun p => if P p then (LinearMap.id : A.deg p.1 p.2 →ₗ[k] A.deg p.1 p.2) else 0) ∘ₗ
    A.decomp.symm.toLinearMap

theorem res_of_mem (A : GComplex k) (P : ℤ × ℤ → Prop) [DecidablePred P] {p : ℤ × ℤ} {x : A.V}
    (hx : x ∈ A.deg p.1 p.2) (hP : P p) : A.res P x = x := by
  have h1 : A.decomp (DirectSum.lof k (ℤ × ℤ) (fun p => A.deg p.1 p.2) p ⟨x, hx⟩) = x :=
    DirectSum.coeLinearMap_of _ p ⟨x, hx⟩
  simp only [res, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, A.decomp_symm_of_mem p hx]
  rw [DirectSum.lof_eq_of, DirectSum.of, DFinsupp.singleAddHom_apply,
    DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]
  simp only [hP, ↓reduceIte]
  exact h1

theorem res_of_not (A : GComplex k) (P : ℤ × ℤ → Prop) [DecidablePred P] {p : ℤ × ℤ} {x : A.V}
    (hx : x ∈ A.deg p.1 p.2) (hP : ¬ P p) : A.res P x = 0 := by
  simp only [res, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, A.decomp_symm_of_mem p hx]
  rw [DirectSum.lof_eq_of, DirectSum.of, DFinsupp.singleAddHom_apply,
    DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]
  simp [hP]

theorem proj_res (A : GComplex k) (P : ℤ × ℤ → Prop) [DecidablePred P] (p : ℤ × ℤ) (x : A.V) :
    A.proj p (A.res P x) = if P p then A.proj p x else 0 := by
  suffices h : A.proj p ∘ₗ A.res P = if P p then A.proj p else 0 by
    have := LinearMap.congr_fun h x
    split_ifs at this ⊢ with hP <;> simpa using this
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply]
  by_cases hr : P (h, q)
  · rw [A.res_of_mem P (p := (h, q)) hx hr]
    by_cases hp : (h, q) = p
    · subst hp
      simp only [hr, ↓reduceIte]
    · rw [A.proj_of_mem_ne (r := (h, q)) hp hx]
      split_ifs
      · rw [A.proj_of_mem_ne (r := (h, q)) hp hx]
      · rfl
  · rw [A.res_of_not P (p := (h, q)) hx hr, map_zero]
    split_ifs with hP
    · have hp : (h, q) ≠ p := fun e => hr (e ▸ hP)
      rw [A.proj_of_mem_ne (r := (h, q)) hp hx]
    · rfl

/-- **The Brundan-Stroppel bound passes to tensor products** of complexes with chains in
`δ ≥ 0` (paper X, lines 4115-4127: "The `δ = 0` cohomology of `A` therefore has Euler degree
zero", for the tensor product of the annular complexes of the tracks).  By the Künneth formula
in the lowest degree, a cocycle on `δ = 0` is a sum of tensors of cocycles on `δ = 0`. -/
theorem BrundanStroppelBound.tensor {A B : GComplex k} (hA : A.BrundanStroppelBound)
    (hB : B.BrundanStroppelBound) (hAδ : ∀ h q : ℤ, h + q < 0 → A.deg h q = ⊥)
    (hBδ : ∀ h q : ℤ, h + q < 0 → B.deg h q = ⊥) : (A.tensor B).BrundanStroppelBound := by
  intro h q hq hh x hx hd
  rw [tensor_deg] at hx
  revert x
  suffices H : ∀ x : A.V ⊗[k] B.V, x ∈ tensorDeg A B h q →
      TensorProduct.map A.d LinearMap.id x + TensorProduct.map A.sgn B.d x = 0 → x = 0 from
    fun x hx hd => H x hx hd
  intro x hx hd
  -- the projections to `δ = 0` and to `δ = 0`, `h ≥ 0`
  let Z : ℤ × ℤ → Prop := fun p => p.1 + p.2 = 0
  let N : ℤ × ℤ → Prop := fun p => p.1 + p.2 = 0 ∧ 0 ≤ p.1
  -- a pure tensor of homogeneous elements on `δ = 0` vanishes or has both factors on `δ = 0`
  have key : ∀ a b (u : A.V) (v : B.V), u ∈ A.deg a b → v ∈ B.deg (h - a) (q - b) →
      u ⊗ₜ[k] v = 0 ∨ (a + b = 0 ∧ (h - a) + (q - b) = 0) := by
    intro a b u v hu hv
    rcases lt_trichotomy (a + b) 0 with hlt | heq | hgt
    · left
      rw [hAδ a b hlt, Submodule.mem_bot] at hu
      rw [hu, TensorProduct.zero_tmul]
    · exact Or.inr ⟨heq, by omega⟩
    · left
      rw [hBδ (h - a) (q - b) (by omega), Submodule.mem_bot] at hv
      rw [hv, TensorProduct.tmul_zero]
  have hπ : ∀ x ∈ tensorDeg A B h q, TensorProduct.map (A.res Z) LinearMap.id x = x := by
    intro x hx
    refine (tensorDeg_le A B (h := h) (q := q)
      (S := LinearMap.eqLocus (TensorProduct.map (A.res Z) LinearMap.id) LinearMap.id) ?_) hx
    intro a b u v hu hv
    rcases key a b u v hu hv with h0 | ⟨h1, -⟩
    · rw [h0]; exact zero_mem _
    · simp only [LinearMap.mem_eqLocus, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [A.res_of_mem Z (p := (a, b)) hu h1]
  have hππ : ∀ x ∈ tensorDeg A B h q, TensorProduct.map (A.res Z) (B.res Z) x = x := by
    intro x hx
    refine (tensorDeg_le A B (h := h) (q := q)
      (S := LinearMap.eqLocus (TensorProduct.map (A.res Z) (B.res Z)) LinearMap.id) ?_) hx
    intro a b u v hu hv
    rcases key a b u v hu hv with h0 | ⟨h1, h2⟩
    · rw [h0]; exact zero_mem _
    · simp only [LinearMap.mem_eqLocus, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [A.res_of_mem Z (p := (a, b)) hu h1, B.res_of_mem Z (p := (h - a, q - b)) hv h2]
  have hQQ : ∀ x ∈ tensorDeg A B h q, TensorProduct.map (A.res N) (B.res N) x = 0 := by
    intro x hx
    refine (tensorDeg_le A B (h := h) (q := q)
      (S := LinearMap.ker (TensorProduct.map (A.res N) (B.res N))) ?_) hx
    intro a b u v hu hv
    simp only [LinearMap.mem_ker, TensorProduct.map_tmul]
    by_cases ha : 0 ≤ a
    · have hn : ¬ N (h - a, q - b) := fun hn => by have := hn.2; simp only at this; omega
      rw [B.res_of_not N (p := (h - a, q - b)) hv hn, TensorProduct.tmul_zero]
    · rw [A.res_of_not N (p := (a, b)) hu (fun hn => ha hn.2), TensorProduct.zero_tmul]
  -- the differential and the sign against the projection to `δ = 0`
  have h1 : A.res Z ∘ₗ A.d ∘ₗ A.res Z = 0 := by
    refine A.hom_ext fun a b u hu => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hz : Z (a, b)
    · rw [A.res_of_mem Z (p := (a, b)) hu hz]
      exact A.res_of_not Z (p := (a + 1, b)) (A.d_deg a b u hu)
        (fun hn => by simp only [Z] at hz hn; omega)
    · rw [A.res_of_not Z (p := (a, b)) hu hz, map_zero, map_zero]
  have h2 : A.res Z ∘ₗ A.sgn = A.sgn ∘ₗ A.res Z := by
    refine A.hom_ext fun a b u hu => ?_
    simp only [LinearMap.comp_apply]
    by_cases hz : Z (a, b)
    · rw [A.res_of_mem Z (p := (a, b)) hu hz, A.res_of_mem Z (p := (a, b)) (A.sgn_mem hu) hz]
    · rw [A.res_of_not Z (p := (a, b)) hu hz, A.res_of_not Z (p := (a, b)) (A.sgn_mem hu) hz,
        map_zero]
  -- the two terms of the differential vanish separately
  have E1 : TensorProduct.map (A.res Z) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
      TensorProduct.map A.d LinearMap.id ∘ₗ TensorProduct.map (A.res Z) LinearMap.id = 0 := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, h1]
    simp
  have E2 : TensorProduct.map (A.res Z) (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
      TensorProduct.map A.sgn B.d = TensorProduct.map A.sgn B.d ∘ₗ
        TensorProduct.map (A.res Z) LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, h2, LinearMap.id_comp,
      LinearMap.comp_id]
  have e1 : TensorProduct.map (A.res Z) LinearMap.id
      (TensorProduct.map A.d LinearMap.id x) = 0 := by
    conv_lhs => rw [← hπ x hx]
    exact LinearMap.congr_fun E1 x
  have e2 : TensorProduct.map (A.res Z) LinearMap.id (TensorProduct.map A.sgn B.d x) =
      TensorProduct.map A.sgn B.d x := by
    conv_rhs => rw [← hπ x hx]
    exact LinearMap.congr_fun E2 x
  have d2 : TensorProduct.map A.sgn B.d x = 0 := by
    have := congrArg (TensorProduct.map (A.res Z) LinearMap.id) hd
    rwa [map_add, e1, e2, zero_add, map_zero] at this
  have d1 : TensorProduct.map A.d LinearMap.id x = 0 := by rwa [d2, add_zero] at hd
  have d2' : TensorProduct.map LinearMap.id B.d x = 0 := by
    have e : TensorProduct.map A.sgn (LinearMap.id : B.V →ₗ[k] B.V) ∘ₗ
        TensorProduct.map A.sgn B.d = TensorProduct.map LinearMap.id B.d := by
      rw [← TensorProduct.map_comp, A.sgn_comp_sgn, LinearMap.id_comp]
    rw [← e, LinearMap.comp_apply, d2, map_zero]
  -- Künneth in the lowest degree
  have hk : x ∈ LinearMap.ker (A.d.rTensor B.V) ⊓ LinearMap.ker (B.d.lTensor A.V) := ⟨d1, d2'⟩
  rw [PlanarHom.ker_rTensor_inf_ker_lTensor] at hk
  obtain ⟨y, rfl⟩ := hk
  -- on cocycles the two projections agree
  have hcoc : ∀ (C : GComplex k), C.BrundanStroppelBound →
      C.res Z ∘ₗ (LinearMap.ker C.d).subtype = C.res N ∘ₗ (LinearMap.ker C.d).subtype := by
    intro C hC
    ext ⟨z, hz⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    refine sub_eq_zero.1 (C.eq_zero_of_proj _ fun p => ?_)
    rw [map_sub, C.proj_res, C.proj_res]
    by_cases hp : p.1 + p.2 = 0
    · by_cases hp' : 0 ≤ p.1
      · simp [Z, N, hp, hp']
      · have : C.proj p z = 0 :=
          hC p.1 p.2 hp (by omega) _ (C.proj_mem p z) (by rw [C.d_proj_shift, hz, map_zero])
        rw [this]
        simp
    · simp [Z, N, hp]
  have e : TensorProduct.map (A.res Z) (B.res Z) ∘ₗ
      TensorProduct.map (LinearMap.ker A.d).subtype (LinearMap.ker B.d).subtype =
      TensorProduct.map (A.res N) (B.res N) ∘ₗ
        TensorProduct.map (LinearMap.ker A.d).subtype (LinearMap.ker B.d).subtype := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hcoc A hA, hcoc B hB]
  have := hππ _ hx
  rw [← LinearMap.comp_apply, e, LinearMap.comp_apply, hQQ _ hx] at this
  exact this.symm

end GComplex

end ExoticS4
