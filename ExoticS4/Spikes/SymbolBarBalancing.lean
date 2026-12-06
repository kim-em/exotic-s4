module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Lib.Homological.DGCat.BarLength

/-!
# A Tor class at a symbol vertex

The two caps are the residue module at `t = 0` over `k[t]`. The degree minus
one bar word with letter `t` survives, detected by its linear coefficient.
This is the extra cohomology retained by derived balancing (F l.3014–3016,
3027–3033).
-/

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Spikes.SymbolBarBalancing

open DGCat DirectSum TensorProduct Polynomial

variable (k : Type) [Field k]

private abbrev PolyCategory := DGCat.ofAlgebra (k := k) (Polynomial k)

private def residueFunctor : DGFunctor (PolyCategory k) (DGCat.ofAlgebra k) where
  obj _ := ()
  map _ _ :=
    { f := Polynomial.lcoeff k 0
      comm := (LinearMap.comp_zero _).trans (LinearMap.zero_comp _).symm
      deg_le h q p hp := by
        change Polynomial.lcoeff k 0 p ∈ (GComplex.ofModule (k := k) k).deg h q
        by_cases hq : h = 0 ∧ q = 0
        · obtain ⟨rfl, rfl⟩ := hq
          exact GComplex.mem_ofModule_deg_zero (k := k) k (Polynomial.lcoeff k 0 p)
        · exact (GComplex.eq_zero_of_mem_ofModule_deg (Polynomial k) hq hp).symm ▸ zero_mem _ }
  map_id _ := show (1 : Polynomial k).coeff 0 = 1 by simp
  map_comp _ _ _ := by
    change ∀ p q : Polynomial k, (q * p).coeff 0 = q.coeff 0 * p.coeff 0
    exact fun p q => map_mul (Polynomial.constantCoeff (R := k)) q p

private abbrev residueLeft := (residueFunctor k).restrictLeft ((DGCat.ofAlgebra k).yoneda ())
private abbrev residueRight := (residueFunctor k).restrictRight ((DGCat.ofAlgebra k).coyoneda ())

private theorem actLeft (a b : Unit) (p : Polynomial k) (x : k) :
    (residueLeft k).actL a b p x = p.coeff 0 * x := by
  change LinearMap.mul' k k
    (TensorProduct.map (Polynomial.lcoeff k 0) LinearMap.id (p ⊗ₜ[k] x)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
  rfl

private theorem actRight (a b : Unit) (x : k) (p : Polynomial k) :
    (residueRight k).actR a b x p = x * p.coeff 0 := by
  change LinearMap.mul' k k
    (TensorProduct.map LinearMap.id (Polynomial.lcoeff k 0) (x ⊗ₜ[k] p)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply]
  rfl

private theorem barTail_d : ∀ (n : ℕ) (a : Unit), (barT (residueLeft k) n a).d = 0
  | 0, _ => rfl
  | n + 1, _ => GComplex.sum_d_eq_zero _ fun b =>
      GComplex.tensor_d_eq_zero _ _ (neg_zero : -(0 : Module.End k _) = 0) (barTail_d n b)

private theorem layer_d (n : ℕ) : (barLayer (residueRight k) (residueLeft k) n).d = 0 :=
  GComplex.sum_d_eq_zero _ fun a => GComplex.tensor_d_eq_zero _ _ rfl (barTail_d k n a)

open Classical in
private noncomputable def linearTail (a : Unit) : (barT (residueLeft k) 1 a).V →ₗ[k] k :=
  DirectSum.toModule k Unit k fun _ =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map (Polynomial.lcoeff k 1) LinearMap.id

open Classical in
private noncomputable def linearLayer : (barLayer (residueRight k) (residueLeft k) 1).V →ₗ[k] k :=
  DirectSum.toModule k Unit k fun a =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map LinearMap.id (linearTail k a)

private theorem linearTail_word (a b : Unit) (p : Polynomial k) (z : k) :
    linearTail k a (barGen (PolyCategory k) (residueLeft k).obj a b p z) = p.coeff 1 * z := by
  classical
  rw [barGen_apply]
  unfold linearTail
  erw [DirectSum.toModule_lof]
  rfl

private theorem linearLayer_word (a b : Unit) (m : k) (p : Polynomial k) (z : k) :
    linearLayer k (layerGen (residueRight k) (barT (residueLeft k) 1) a m
      (barGen (PolyCategory k) (residueLeft k).obj a b p z)) = m * (p.coeff 1 * z) := by
  classical
  simp only [linearLayer, layerGen, LinearMap.compr₂_apply]
  erw [DirectSum.toModule_lof]
  exact congrArg (m * ·) (linearTail_word k a b p z)

private theorem linearLayer_faces :
    linearLayer k ∘ₗ barOuter (residueRight k) (residueLeft k) 1 = 0 := by
  refine layerW_ext₃ fun c c' c'' (m : k) (a b : Polynomial k) (y : k) => ?_
  let W := (residueLeft k).obj
  let W₁ := barStep (PolyCategory k) W
  change linearLayer k (barOuterW (residueRight k) W₁
    (barFaceStep (PolyCategory k) W (barFaceZero (residueLeft k)))
    (layerGen (residueRight k) (barStep (PolyCategory k) W₁) c m
      (barGen (PolyCategory k) W₁ c c' a
        (barGen (PolyCategory k) (residueLeft k).obj c' c'' b y)))) = 0
  rw [barOuterW_gen]
  rw [barFaceStep_gen, barActRightL_gen, barMulL_gen, barFaceZero_gen]
  change linearLayer k
    (layerGen (residueRight k) W₁ c m
      (barGen (PolyCategory k) W c c'' (a * b) y -
        barGen (PolyCategory k) W c c' a (b.coeff 0 * y)) -
      layerGen (residueRight k) W₁ c' (m * a.coeff 0)
        (barGen (PolyCategory k) W c' c'' b y)) = 0
  simp only [map_sub]
  erw [linearLayer_word, linearLayer_word, linearLayer_word, Polynomial.mul_coeff_one]
  ring

/-- Ground-field bar of the two residue caps over the polynomial symbol ring
(F l.3014–3019, 3027–3029). -/
noncomputable def residueBar : GComplex k := barTensor (residueRight k) (residueLeft k)

private noncomputable def linearCoefficient : (residueBar k).V →ₗ[k] k :=
  linearLayer k ∘ₗ barLayerProj (residueRight k) (residueLeft k) 1

private theorem linearCoefficient_d : linearCoefficient k ∘ₗ (residueBar k).d = 0 := by
  apply barTensor_ext
  rintro (_ | n) x
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, residueBar,
      barTensor_d_layerIncl_zero, layer_d, map_zero]
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, residueBar,
      barTensor_d_layerIncl_succ, layer_d, map_zero, zero_add]
    by_cases hn : n = 1
    · subst n
      simpa only [linearCoefficient, LinearMap.comp_apply, barLayerProj_incl,
        LinearMap.zero_apply] using LinearMap.congr_fun (linearLayer_faces k) x
    · simp only [linearCoefficient, LinearMap.comp_apply, barLayerProj_incl_ne _ _ hn, map_zero]

private noncomputable def symbolWord : (barLayer (residueRight k) (residueLeft k) 1).V :=
  layerGen (residueRight k) (barT (residueLeft k) 1) () (1 : k)
    (barGen (PolyCategory k) (residueLeft k).obj () () (X : Polynomial k) (1 : k))

private theorem symbolWord_faces :
    barOuter (residueRight k) (residueLeft k) 0 (symbolWord k) = 0 := by
  let W := (residueLeft k).obj
  change barOuterW (residueRight k) W (barFaceZero (residueLeft k))
    (layerGen (residueRight k) (barStep (PolyCategory k) W) () (1 : k)
      (barGen (PolyCategory k) W () () (X : Polynomial k) (1 : k))) = 0
  rw [barOuterW_gen, barFaceZero_gen, barActRightL_gen]
  simp only [actLeft, actRight, coeff_X_zero, zero_mul, mul_zero, map_zero,
    LinearMap.zero_apply, sub_self]

private noncomputable def symbolCycle : (residueBar k).V :=
  barLayerIncl (residueRight k) (residueLeft k) 1 (symbolWord k)

private theorem symbolCycle_closed : (residueBar k).d (symbolCycle k) = 0 := by
  simp only [residueBar, symbolCycle, barTensor_d_layerIncl_succ, layer_d, symbolWord_faces,
    LinearMap.zero_apply, map_zero, add_zero]

private theorem symbolCycle_degree : symbolCycle k ∈ (residueBar k).deg (-1) 0 := by
  apply barLayerIncl_mem
  refine layerGen_mem (residueRight k) (barT (residueLeft k) 1) ()
    (h₁ := 0) (q₁ := 0) (h₂ := -1) (q₂ := 0)
    (GComplex.mem_ofModule_deg_zero k (1 : k)) ?_ (zero_add _) (zero_add _)
  exact barGen_mem (C := PolyCategory k) (residueLeft k).obj () ()
    (h₁ := -1) (q₁ := 0) (h₂ := 0) (q₂ := 0)
    (by
      change (X : Polynomial k) ∈ (GComplex.ofModule (k := k) (Polynomial k)).deg (-1 + 1) 0
      simpa only [neg_add_cancel] using GComplex.mem_ofModule_deg_zero (k := k) (Polynomial k) X)
    (GComplex.mem_ofModule_deg_zero k (1 : k)) (add_zero _) (add_zero _)

/-- The word `1 ⊗ X ⊗ 1` gives a nonzero class in bidegree `(-1, 0)` of the
derived residue pairing (F l.3014–3019, 3027–3029). -/
theorem residueBar_degree_neg_one :
    ∃ x : (residueBar k).H, x ∈ (residueBar k).Hdeg (-1) 0 ∧ x ≠ 0 := by
  refine ⟨_, (residueBar k).cls_mem_Hdeg (symbolCycle_closed k) (symbolCycle_degree k), ?_⟩
  intro h
  obtain ⟨b, hb⟩ := ((residueBar k).cls_eq_zero_iff_exists _ (symbolCycle_closed k)).mp h
  have hc : linearCoefficient k (symbolCycle k) = 1 := by
    change linearLayer k (barLayerProj (residueRight k) (residueLeft k) 1
      (barLayerIncl (residueRight k) (residueLeft k) 1 (symbolWord k))) = 1
    rw [barLayerProj_incl, symbolWord, linearLayer_word, coeff_X_one]
    simp only [mul_one]
  have hz := LinearMap.congr_fun (linearCoefficient_d k) b
  exact one_ne_zero (hc.symm.trans ((congrArg (linearCoefficient k) hb.symm).trans hz))

end ExoticS4.Spikes.SymbolBarBalancing
