module
public import ExoticS4.Lib.Homological.Hochschild.Descent

/-!
# The internal bigrading of positive cyclic tensors

Tensor relations are homogeneous. Projections onto word bidegrees therefore descend
to the tensor quotient, separate its homogeneous pieces, and give an internal direct
sum. Parity is constructed from this decomposition. This proves the grading required
for the normalized positive Hochschild complex of X:3980–3984, without assuming the
separate identification with normalization relative to object identities.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Hochschild
variable {k : Type} [CommRing k] {C : DGCat k}
open DirectSum
/-- Projection of formal words to one bidegree. -/
def rawProject (d : ℤ × ℤ) : Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Raw C)
    (if w.degree = d then Finsupp.single w 1 else 0)
@[simp] theorem rawProject_single (d : ℤ × ℤ) (w : Word C) (r : k) :
    rawProject d (Finsupp.single w r) = if w.degree = d then Finsupp.single w r else 0 := by
  simp [rawProject, smul_ite]

/-- The three words in an additive tensor relation have the same bidegree. -/
theorem rawProject_addRel (d : ℤ × ℤ) (u v w : Word C)
    (huv : u.degree = v.degree) (huw : u.degree = w.degree) :
    rawProject d (Finsupp.single u 1 - (Finsupp.single v 1 + Finsupp.single w 1)) =
      if u.degree = d then
        Finsupp.single u 1 - (Finsupp.single v 1 + Finsupp.single w 1) else 0 := by
  split_ifs <;> simp_all

/-- A scalar tensor relation is homogeneous. -/
theorem rawProject_smulRel (d : ℤ × ℤ) (r : k) (u v : Word C)
    (huv : u.degree = v.degree) :
    rawProject d (Finsupp.single u 1 - r • Finsupp.single v 1) =
      if u.degree = d then Finsupp.single u 1 - r • Finsupp.single v 1 else 0 := by
  split_ifs <;> simp_all

/-- The multilinearity presentation is homogeneous in both gradings. -/
theorem relation_homogeneous {x : Raw C} (hx : Relation C x) :
    ∃ e : ℤ × ℤ, ∀ d, rawProject d x = if e = d then x else 0 := by
  cases hx with
  | coeff_add f g hq p =>
    exact ⟨(cyclic C (f.add g hq) p).degree, fun d =>
      rawProject_addRel d _ _ _ rfl (by
        simp [cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight, Arrow.add, hq])⟩
  | coeff_smul r f p =>
    exact ⟨(cyclic C (f.smul r) p).degree, fun d => rawProject_smulRel d r _ _ rfl⟩
  | bar_add g p f f' hq hf hf' s =>
    exact ⟨(barSlot C g p (f.add f' hq) hf s).degree, fun d =>
      rawProject_addRel d _ _ _ (by
        simp [barSlot, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
          Path.length, Path.weight, Arrow.add]) (by
        simp [barSlot, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
          Path.length, Path.weight, Arrow.add, hq])⟩
  | bar_smul r g p f hf s =>
    exact ⟨(barSlot C g p (f.smul r) hf s).degree, fun d => rawProject_smulRel d r _ _ (by
      simp [barSlot, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
        Path.length, Path.weight, Arrow.smul])⟩
theorem project_relation_zero (d : ℤ × ℤ) {x : Raw C} (hx : Relation C x) :
    (relations C).mkQ (rawProject d x) = 0 := by
  exact (relation_homogeneous hx).elim fun e he => by
    simp only [he d, apply_ite, relation_zero C hx, map_zero, ite_self]

/-- Projection onto one homogeneous component of cyclic tensors. -/
def project (d : ℤ × ℤ) : Chains C →ₗ[k] Chains C :=
  lift C ((relations C).mkQ ∘ₗ rawProject d) (fun _ hx => project_relation_zero d hx)

@[simp] theorem project_mkQ (d : ℤ × ℤ) (x : Raw C) :
    project d ((relations C).mkQ x) = (relations C).mkQ (rawProject d x) := rfl

@[simp] theorem project_tensor (d : ℤ × ℤ) (w : Word C) :
    project d (tensor C w) = if w.degree = d then tensor C w else 0 := by
  simpa only [tensor, rawProject_single, apply_ite, map_zero] using
    project_mkQ d (Finsupp.single w 1)

/-- A degree is spanned by tensors of words of that degree. -/
theorem degree_le {h q : ℤ} {S : Submodule k (Chains C)}
    (hS : ∀ w : Word C, w.degree = (h, q) → tensor C w ∈ S) : degree C h q ≤ S :=
  Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun _ ⟨w, hw, he⟩ => he ▸ hS w hw)

/-- Every word tensor belongs to its actual bidegree. -/
theorem tensor_mem_degree (w : Word C) : tensor C w ∈ degree C w.degree.1 w.degree.2 :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨w, rfl, rfl⟩)

/-- Projections act as identity or zero on a homogeneous piece. -/
theorem project_of_mem (d e : ℤ × ℤ) {x : Chains C} (hx : x ∈ degree C d.1 d.2) :
    project e x = if d = e then x else 0 := by
  by_cases h : d = e
  · simpa only [LinearMap.mem_eqLocus, LinearMap.id_apply, ite_eq_left h] using
      (degree_le (S := LinearMap.eqLocus (project e) LinearMap.id) fun w hw => by
        simp only [LinearMap.mem_eqLocus, project_tensor, hw, Prod.eta, ite_eq_left h,
          LinearMap.id_apply]) hx
  · simpa only [LinearMap.mem_ker, ite_eq_right h] using
      (degree_le (S := LinearMap.ker (project e)) fun w hw => by
        simp only [LinearMap.mem_ker, project_tensor, hw, Prod.eta, ite_eq_right h]) hx

/-- Cyclic tensors generate the whole quotient module. -/
theorem mem_of_tensors (S : Submodule k (Chains C)) (hS : ∀ w : Word C, tensor C w ∈ S) :
    ∀ x : Chains C, x ∈ S := by
  refine (relations C).mkQ_surjective.forall.2 ?_
  exact fun x => Finsupp.induction_linear x (by simp)
    (fun x y hx hy => by simpa only [map_add] using S.add_mem hx hy)
    (fun w r => by
      simpa only [tensor, ← map_smul, Finsupp.smul_single_one] using S.smul_mem r (hS w))

/-- The homogeneous pieces span all cyclic tensors. -/
theorem iSup_degree : (⨆ d : ℤ × ℤ, degree C d.1 d.2) = ⊤ := by
  exact eq_top_iff.2 fun x _ => mem_of_tensors _
    (fun w => Submodule.mem_iSup_of_mem w.degree (tensor_mem_degree w)) x

/-- Tensor multilinearity does not identify different bidegrees. -/
theorem degree_isInternal : DirectSum.IsInternal (fun d : ℤ × ℤ => degree C d.1 d.2) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun d => Submodule.disjoint_def.2 fun x hx hy => by
    simpa only [LinearMap.mem_ker, project_of_mem d d hx, ite_eq_left rfl, ite_true] using
      (show (⨆ e : ℤ × ℤ, ⨆ (_ : e ≠ d), degree C e.1 e.2) ≤ LinearMap.ker (project d) from
        iSup₂_le fun e he => degree_le fun w hw => by
          simp only [LinearMap.mem_ker, project_tensor, hw, Prod.eta, ite_eq_right he]) hy,
    iSup_degree⟩
/-- The total tensor module is the internal direct sum of its bidegrees. -/
def chainDecomp : (⨁ d : ℤ × ℤ, degree C d.1 d.2) ≃ₗ[k] Chains C :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap _) degree_isInternal

theorem chainDecomp_symm_of_mem (d : ℤ × ℤ) {x : Chains C} (hx : x ∈ degree C d.1 d.2) :
    chainDecomp.symm x = DirectSum.lof k (ℤ × ℤ) (fun d => degree C d.1 d.2) d ⟨x, hx⟩ := by
  exact (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_of _ d ⟨x, hx⟩).symm

/-- The parity operator determined by the homological grading. -/
def parity : Chains C →ₗ[k] Chains C :=
  DirectSum.toModule k (ℤ × ℤ) (Chains C)
      (fun d => (((Int.negOnePow d.1 : ℤ) : k) • (degree C d.1 d.2).subtype)) ∘ₗ
    chainDecomp.symm.toLinearMap

theorem parity_of_mem {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    parity x = (Int.negOnePow h : ℤ) • x := by
  simp only [parity, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    chainDecomp_symm_of_mem (h, q) hx, DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.subtype_apply, Int.cast_smul_eq_zsmul]
@[simp] theorem Path.append_nil {a b : C.Obj} (p : Path C a b) :
    p.append (.nil b) = p := by
  induction p <;> simp_all [Path.append]

/-- The leading contraction preserves quantum weight and removes one bar. -/
theorem headTensor_mem {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    headTensor g p f hf s ∈
      degree C (-((p.length + s.length + 1 : ℕ) : ℤ) + 1)
        ((g.weight + p.weight + f.weight + s.weight : ℕ) : ℤ) := by
  cases s with
  | nil =>
    simpa [headTensor, OpenWord.contract, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
      Path.length, Path.weight, neg_add_rev, add_comm, add_left_comm, add_assoc] using
      tensor_mem_degree (cyclic C (f.comp g) p)
  | cons y hy s =>
    simpa [headTensor, OpenWord.contract, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
      Path.length, Path.weight, neg_add_rev, add_comm, add_left_comm, add_assoc] using
      tensor_mem_degree (cyclic C g (p.append (.cons (f.comp y) (Nat.add_pos_left hf _) s)))
/-- The noncyclic faces have bidegree `(1,0)` even with a closing prefix. -/
theorem tailEval_mem {a b e : C.Obj} (g : Arrow C e a) (p : Path C a b) (s : Path C b e) :
    tailEval g p s ∈ degree C (-((p.length + s.length : ℕ) : ℤ) + 1)
      ((g.weight + p.weight + s.weight : ℕ) : ℤ) := by
  induction s generalizing a with
  | nil => simp
  | cons f hf s ih =>
    exact (tailEval_cons g p f hf s).symm ▸ sub_mem
      (by simpa [Path.length, Path.weight, add_comm, add_left_comm, add_assoc] using
        headTensor_mem g p f hf s)
      (by simpa [Path.length, Path.weight, add_comm, add_left_comm, add_assoc] using
        ih g (p.append (.cons f hf (.nil _))))
/-- The cyclic first face has the same bidegree as the other faces. -/
theorem firstEval_mem {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    firstEval (cyclic C g p) ∈ degree C (-(p.length : ℤ) + 1)
      ((g.weight + p.weight : ℕ) : ℤ) := by
  cases p with
  | nil => simp [firstEval, firstFace, cyclic]
  | cons f hf p =>
    simpa [firstEval, firstFace, tensor, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
      Path.length, Path.weight, neg_add_rev, add_assoc] using
      tensor_mem_degree (cyclic C (g.comp f) p)
end ExoticS4.Hochschild
