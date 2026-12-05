module

public import ExoticS4.Lib.Homological.Hochschild.Unreduced

/-!
# Relative normalization of homogeneous cyclic tensors

We identify the quotient of unreduced tensors by tensors containing a degree-zero
bar letter with positive cyclic tensors (paper X, lines 3980–3984). In particular,
normalization is an actual idempotent operator on unreduced tensor chains, whose
kernel is exactly the degenerate submodule. No unnormalized-bar contraction or
geometric annular comparison is assumed here.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Evaluate an unreduced word by discarding it if any bar weight is zero. -/
def evaluate {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) : Hochschild.Chains C :=
  if hp : p.Positive then Hochschild.tensor C (Hochschild.cyclic C g (p.reduce hp)) else 0

@[simp] theorem evaluate_positive {a b : C.Obj} (g : Arrow C b a) (p : Path C a b)
    (hp : p.Positive) :
    evaluate g p = Hochschild.tensor C (Hochschild.cyclic C g (p.reduce hp)) := dite_eq_left hp

@[simp] theorem evaluate_degenerate {a b : C.Obj} (g : Arrow C b a) (p : Path C a b)
    (hp : ¬ p.Positive) : evaluate g p = 0 := dite_eq_right hp

/-- Positive words survive unchanged. -/
@[simp] theorem evaluate_forget {a b : C.Obj} (g : Arrow C b a) (p : Hochschild.Path C a b) :
    evaluate g (Path.forget p) = Hochschild.tensor C (Hochschild.cyclic C g p) := by
  simp [evaluate]

/-- Normalization respects coefficient addition before taking the tensor quotient. -/
theorem evaluate_coeff_add {a b : C.Obj} (g g' : Arrow C b a)
    (hq : g.weight = g'.weight) (p : Path C a b) :
    evaluate (g.add g' hq) p = evaluate g p + evaluate g' p := by
  by_cases hp : p.Positive <;> simp [hp, Hochschild.tensor_coeff_add]

/-- Normalization respects coefficient scalar multiplication. -/
theorem evaluate_coeff_smul {a b : C.Obj} (r : k) (g : Arrow C b a) (p : Path C a b) :
    evaluate (g.smul r) p = r • evaluate g p := by
  by_cases hp : p.Positive <;> simp [hp, Hochschild.tensor_coeff_smul]

@[simp] private theorem add_weight {a b : C.Obj} (f f' : Arrow C a b)
    (hq : f.weight = f'.weight) : (f.add f' hq).weight = f.weight := rfl

@[simp] private theorem smul_weight {a b : C.Obj} (r : k) (f : Arrow C a b) :
    (f.smul r).weight = f.weight := rfl

private theorem positive_tensor_add {a b c e : C.Obj} (g : Arrow C e a)
    (p : Hochschild.Path C a b) (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Hochschild.Path C c e) :
    Hochschild.tensor C (Hochschild.cyclic C g (p.append (.cons (f.add f' hq) hf s))) =
      Hochschild.tensor C (Hochschild.cyclic C g (p.append (.cons f hf s))) +
        Hochschild.tensor C (Hochschild.cyclic C g (p.append (.cons f' hf' s))) :=
  Hochschild.tensor_bar_add C g p f f' hq hf hf' s

/-- Normalization respects addition at every unreduced bar position. -/
theorem evaluate_bar_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight) (s : Path C c e) :
    evaluate g (p.append (.cons (f.add f' hq) s)) =
      evaluate g (p.append (.cons f s)) + evaluate g (p.append (.cons f' s)) := by
  by_cases hp : p.Positive <;> by_cases hf : 0 < f.weight <;> by_cases hs : s.Positive <;>
    simp only [evaluate, Path.positive_append, Path.Positive, add_weight, ← hq,
      hp, hf, hs, and_self, and_true, and_false, ↓reduceDIte,
      Path.reduce_append, Path.reduce, add_zero];
    exact positive_tensor_add g (p.reduce hp) f f' hq hf (hq ▸ hf) (s.reduce hs)

private theorem positive_tensor_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a)
    (p : Hochschild.Path C a b) (f : Arrow C b c) (hf : 0 < f.weight)
    (s : Hochschild.Path C c e) :
    Hochschild.tensor C (Hochschild.cyclic C g (p.append (.cons (f.smul r) hf s))) =
      r • Hochschild.tensor C (Hochschild.cyclic C g (p.append (.cons f hf s))) :=
  Hochschild.tensor_bar_smul C r g p f hf s

/-- Normalization respects scalars at every unreduced bar position. -/
theorem evaluate_bar_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (s : Path C c e) :
    evaluate g (p.append (.cons (f.smul r) s)) = r • evaluate g (p.append (.cons f s)) := by
  by_cases hp : p.Positive <;> by_cases hf : 0 < f.weight <;> by_cases hs : s.Positive <;>
    simp only [evaluate, Path.positive_append, Path.Positive, smul_weight,
      hp, hf, hs, and_self, and_true, and_false, ↓reduceDIte,
      Path.reduce_append, Path.reduce, smul_zero];
    exact positive_tensor_smul r g (p.reduce hp) f hf (s.reduce hs)

variable (C)

/-- Normalization on formal sums, before imposing multilinearity. -/
def projectRaw : Raw C →ₗ[k] Hochschild.Chains C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _ (evaluate w.coeff w.path)

@[simp] theorem projectRaw_single (w : Word C) (r : k) :
    projectRaw C (Finsupp.single w r) = r • evaluate w.coeff w.path :=
  Finsupp.lsum_single k _ w r

/-- Every unreduced multilinearity relation is killed by positive normalization. -/
theorem projectRaw_relation {x : Raw C} (hx : Relation C x) : projectRaw C x = 0 := by
  cases hx <;> simp [cyclic, barSlot,
    evaluate_coeff_add, evaluate_coeff_smul, evaluate_bar_add, evaluate_bar_smul]

/-- Normalization descends to actual unreduced tensor chains. -/
def project : Chains C →ₗ[k] Hochschild.Chains C :=
  (relations C).liftQ (projectRaw C) (Submodule.span_le.2 fun _ hx => projectRaw_relation C hx)

@[simp] theorem project_mkQ (x : Raw C) :
    project C ((relations C).mkQ x) = projectRaw C x := rfl

@[simp] theorem project_tensor (w : Word C) :
    project C (tensor C w) = evaluate w.coeff w.path := by
  simp only [tensor, project_mkQ, projectRaw_single, one_smul]

/-- Retain positive words in unreduced tensor chains. -/
def insertRaw : Hochschild.Raw C →ₗ[k] Chains C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _ (tensor C (forget w))

@[simp] theorem insertRaw_single (w : Hochschild.Word C) (r : k) :
    insertRaw C (Finsupp.single w r) = r • tensor C (forget w) :=
  Finsupp.lsum_single k _ w r

/-- The inclusion of positive words respects every tensor relation. -/
theorem insertRaw_relation {x : Hochschild.Raw C} (hx : Hochschild.Relation C x) :
    insertRaw C x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simpa only [map_sub, map_smul, map_add, insertRaw_single, one_smul,
      forget, Hochschild.cyclic, cyclic, tensor] using
      relation_zero C (Relation.coeff_add f g hq (Path.forget p))
  | coeff_smul r f p =>
    simpa only [map_sub, map_smul, map_add, insertRaw_single, one_smul,
      forget, Hochschild.cyclic, cyclic, tensor] using
      relation_zero C (Relation.coeff_smul r f (Path.forget p))
  | bar_add g p f f' hq hf hf' s =>
    simpa only [map_sub, map_smul, map_add, insertRaw_single, one_smul,
      forget, Hochschild.barSlot, Hochschild.cyclic, barSlot, cyclic, tensor,
      Path.forget, Path.forget_append] using
      relation_zero C (Relation.bar_add g (Path.forget p) f f' hq (Path.forget s))
  | bar_smul r g p f hf s =>
    simpa only [map_sub, map_smul, map_add, insertRaw_single, one_smul,
      forget, Hochschild.barSlot, Hochschild.cyclic, barSlot, cyclic, tensor,
      Path.forget, Path.forget_append] using
      relation_zero C (Relation.bar_smul r g (Path.forget p) f (Path.forget s))

/-- The inclusion of positive tensor chains. -/
def insert : Hochschild.Chains C →ₗ[k] Chains C :=
  Hochschild.lift C (insertRaw C) (fun _ hx => insertRaw_relation C hx)

@[simp] theorem insert_mkQ (x : Hochschild.Raw C) :
    insert C ((Hochschild.relations C).mkQ x) = insertRaw C x := rfl

@[simp] theorem insert_tensor (w : Hochschild.Word C) :
    insert C (Hochschild.tensor C w) = tensor C (forget w) := by
  simp only [Hochschild.tensor, insert_mkQ, insertRaw_single, one_smul]

/-- Including positive words and then normalizing is the identity. -/
theorem project_insert : project C ∘ₗ insert C = LinearMap.id := by
  exact (Hochschild.relations C).linearMap_qext <| Finsupp.lhom_ext fun w r => by
    rw [← Finsupp.smul_single_one w r];
      simp only [map_smul, LinearMap.comp_apply, insert_mkQ, insertRaw_single, one_smul,
        project_tensor, forget, evaluate_forget, Hochschild.cyclic, LinearMap.id_apply,
        Hochschild.tensor]

/-- Normalization as an endomorphism of unreduced tensor chains. -/
def normalize : Chains C →ₗ[k] Chains C := insert C ∘ₗ project C

/-- Normalization discards exactly the words with a zero-weight bar letter. -/
@[simp] theorem normalize_tensor (w : Word C) :
    normalize C (tensor C w) = if w.path.Positive then tensor C w else 0 := by
  by_cases hp : w.path.Positive <;>
    simp [normalize, evaluate, hp, forget, Hochschild.cyclic]

/-- The normalization endomorphism is idempotent. -/
theorem normalize_idempotent : normalize C ∘ₗ normalize C = normalize C := by
  simpa only [normalize, LinearMap.comp_assoc, LinearMap.id_comp] using
    congrArg (fun f => insert C ∘ₗ f ∘ₗ project C) (project_insert C)

/-- Every degenerate tensor is annihilated by normalization. -/
theorem degenerates_le_ker_project : degenerates C ≤ LinearMap.ker (project C) := by
  exact Submodule.span_le.2 fun _ ⟨w, hp, he⟩ => he ▸
    (show project C (tensor C w) = 0 by simp [hp])

/-- The projection from relative normalized tensors to positive tensors. -/
def normalizedProject : Normalized C →ₗ[k] Hochschild.Chains C :=
  (degenerates C).liftQ (project C) (degenerates_le_ker_project C)

@[simp] theorem normalizedProject_mkQ (x : Chains C) :
    normalizedProject C ((degenerates C).mkQ x) = project C x := rfl

/-- Include positive chains into the relative quotient. -/
def normalizedInsert : Hochschild.Chains C →ₗ[k] Normalized C :=
  (degenerates C).mkQ ∘ₗ insert C

/-- One inverse law already holds before quotienting out degeneracies. -/
theorem normalizedProject_insert :
    normalizedProject C ∘ₗ normalizedInsert C = LinearMap.id := by
  simpa only [normalizedInsert, ← LinearMap.comp_assoc, Submodule.liftQ_mkQ,
    normalizedProject] using project_insert C

/-- Normalizing an unreduced tensor does not change its class modulo degeneracies. -/
theorem normalized_normalize_tensor (w : Word C) :
    (degenerates C).mkQ (normalize C (tensor C w)) = normalizedTensor C w := by
  by_cases hp : w.path.Positive
  · simp only [normalize_tensor, ite_eq_left hp, normalizedTensor]
  · simpa only [normalize_tensor, ite_eq_right hp, map_zero] using
      (normalizedTensor_degenerate C w hp).symm

/-- The quotient map is unchanged by normalization. -/
theorem mkQ_normalize :
    (degenerates C).mkQ ∘ₗ normalize C = (degenerates C).mkQ := by
  exact (relations C).linearMap_qext <| Finsupp.lhom_ext fun w r => by
    rw [← Finsupp.smul_single_one w r];
    simpa only [map_smul, LinearMap.comp_apply, tensor, normalizedTensor] using
      congrArg (r • ·) (normalized_normalize_tensor C w)

/-- The other inverse law uses precisely the degenerate quotient. -/
theorem normalizedInsert_project :
    normalizedInsert C ∘ₗ normalizedProject C = LinearMap.id := by
  exact (degenerates C).linearMap_qext <| by
    simpa only [normalizedInsert, normalizedProject, LinearMap.comp_assoc,
      Submodule.liftQ_mkQ, normalize, LinearMap.id_comp] using mkQ_normalize C

/-- Relative normalized cyclic tensors are exactly the positive cyclic tensors.
The quotient is formed from unreduced multilinear tensors, not postulated. -/
def normalizationEquiv : Normalized C ≃ₗ[k] Hochschild.Chains C :=
  LinearEquiv.ofLinearMap (normalizedProject C) (normalizedInsert C)
    (normalizedProject_insert C) (normalizedInsert_project C)

/-- The projection kills exactly the degenerate tensor submodule. -/
theorem ker_project : LinearMap.ker (project C) = degenerates C := by
  exact le_antisymm (fun x hx => (Submodule.Quotient.mk_eq_zero _).1 <|
    (LinearMap.congr_fun (mkQ_normalize C) x).symm.trans (by
      simp only [normalize, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]))
    (degenerates_le_ker_project C)

/-- The normalization operator kills exactly the degenerate tensor submodule. -/
theorem ker_normalize : LinearMap.ker (normalize C) = degenerates C := by
  exact le_antisymm (fun x hx => (Submodule.Quotient.mk_eq_zero _).1 <|
    (LinearMap.congr_fun (mkQ_normalize C) x).symm.trans (by
      simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]))
    (fun x hx => by
      simpa only [normalize, LinearMap.mem_ker, LinearMap.comp_apply, map_zero] using
        congrArg (insert C) (degenerates_le_ker_project C hx))

end ExoticS4.Hochschild.Unreduced
