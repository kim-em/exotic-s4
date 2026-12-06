module

public import ExoticS4.Lib.Homological.Hochschild.UnreducedGrading
public import ExoticS4.Lib.Homological.Hochschild.UnreducedUnits
public import ExoticS4.Lib.Homological.Hochschild.RelativeComplex

/-!
# Contraction of the cyclic degenerate subcomplex

When the degree-zero arrows of `C` consist of scalar object identities (`ScalarWeightZero C`),
we construct an explicit contracting homotopy `homotopy C` on unreduced cyclic tensors
(paper X, lines 3980–3984; Loday, *Cyclic Homology*, Proposition 1.6.5). On any degenerate
word it inserts an identity immediately before the first zero-weight bar slot, with alternating
sign, and vanishes on positive words.

We prove the strong deformation retraction identity
`boundary C ∘ₗ homotopy C + homotopy C ∘ₗ boundary C = LinearMap.id - normalize C`
over any commutative ring `k`. From `boundary_sq` alone this immediately implies:
1. `degenerates C` is preserved by `Unreduced.boundary C` and is contracted by `homotopy C`;
2. `Unreduced.project` and `(degenerates C).mkQ` commute with the cyclic differentials;
3. `insertHom C`, `projectHom C`, and `mkQHom C` are chain homotopy equivalences, hence
   bigraded quasi-isomorphisms (`GComplex.Hom.QuasiIso`).
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Every weight-zero homogeneous arrow of `C` vanishes off the diagonal and is a scalar
multiple of the object identity on the diagonal (X l.3980–3984). -/
class ScalarWeightZero (C : DGCat k) : Prop where
  zero_of_ne : ∀ {a b : C.Obj}, a ≠ b → ∀ (f : Arrow C a b), f.weight = 0 → f.val = 0
  exists_smul_id : ∀ {a : C.Obj} (f : Arrow C a a), f.weight = 0 → ∃ t : k, f.val = t • C.id a

private theorem negOnePow_nat_succ (n : ℕ) :
    (Int.negOnePow ((n + 1 : ℕ) : ℤ) : ℤ) = -(Int.negOnePow (n : ℤ) : ℤ) := by
  push_cast
  rw [Int.negOnePow_add, Int.negOnePow_one]
  simp

/-- Every non-positive path splits uniquely at its first weight-zero bar letter. -/
theorem Path.exists_first_zero {a e : C.Obj} (s : Path C a e) (hs : ¬ s.Positive) :
    ∃ (b c : C.Obj) (p : Hochschild.Path C a b) (f : Arrow C b c) (t : Path C c e),
      f.weight = 0 ∧ s = (Path.forget p).append (.cons f t) := by
  induction s with
  | nil a => exact (hs trivial).elim
  | @cons a b₀ e f t ih =>
    by_cases hf : 0 < f.weight
    · have ht : ¬ t.Positive := fun ht => hs ⟨hf, ht⟩
      obtain ⟨b, c, p, f₀, t₀, hf₀, rfl⟩ := ih ht
      exact ⟨b, c, .cons f hf p, f₀, t₀, hf₀, rfl⟩
    · exact ⟨a, b₀, .nil a, f, t, Nat.eq_zero_of_not_pos hf, rfl⟩

/-! ### The cyclic degenerate homotopy on `Chains C` -/

/-- Insert `Arrow.unit` immediately before the first weight-zero bar letter of the suffix,
with alternating sign across positive prefix steps. -/
def homotopySuffix {a b e : C.Obj} (g : Arrow C e a) (p : Path C a b) : Path C b e → Chains C
  | .nil _ => 0
  | .cons f s =>
      if f.weight = 0 then
        tensor C (cyclic C g (p.append (.cons (Arrow.unit C b) (.cons f s))))
      else
        -homotopySuffix g (p.append (.cons f (.nil _))) s

/-- Action of the degenerate homotopy on a single unreduced cyclic word. -/
def homotopyEval (w : Word C) : Chains C :=
  homotopySuffix w.coeff (.nil w.base) w.path

theorem homotopySuffix_positive {a b e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (s : Path C b e) (hs : s.Positive) : homotopySuffix g p s = 0 := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    rcases hs with ⟨hf, hs⟩
    simp [homotopySuffix, Nat.ne_of_gt hf, ih g _ hs]

theorem homotopySuffix_append_pos {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (q : Path C b c) (hq : q.Positive) (s : Path C c e) :
    homotopySuffix g p (q.append s) =
      (Int.negOnePow (q.length : ℤ) : ℤ) • homotopySuffix g (p.append q) s := by
  induction q with
  | nil => simp [Path.append, Path.length]
  | cons f q ih =>
    rcases hq with ⟨hf, hq⟩
    have hstep := ih (p.append (.cons f (.nil _))) hq s
    simp only [Path.append, homotopySuffix, Nat.ne_of_gt hf, ↓reduceIte,
      Path.append_assoc, hstep, Path.length, negOnePow_nat_succ, neg_smul]

theorem homotopySuffix_coeff_add {a b e : C.Obj} (g g' : Arrow C e a)
    (hq : g.weight = g'.weight) (p : Path C a b) (s : Path C b e) :
    homotopySuffix (g.add g' hq) p s = homotopySuffix g p s + homotopySuffix g' p s := by
  induction s with
  | nil => simp [homotopySuffix]
  | cons f s ih =>
    by_cases hf : f.weight = 0
    · simp [homotopySuffix, hf, tensor_coeff_add]
    · have hrec := ih g g' hq (p.append (.cons f (.nil _)))
      simpa only [homotopySuffix, hf, ↓reduceIte, neg_add] using congrArg Neg.neg hrec

theorem homotopySuffix_coeff_smul {a b e : C.Obj} (r : k) (g : Arrow C e a)
    (p : Path C a b) (s : Path C b e) :
    homotopySuffix (g.smul r) p s = r • homotopySuffix g p s := by
  induction s with
  | nil => simp [homotopySuffix]
  | cons f s ih =>
    by_cases hf : f.weight = 0
    · simp [homotopySuffix, hf, tensor_coeff_smul]
    · have hrec := ih g (p.append (.cons f (.nil _)))
      simpa only [homotopySuffix, hf, ↓reduceIte, smul_neg] using congrArg Neg.neg hrec

theorem homotopySuffix_prefix_add {a b c d e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight) (r : Path C c d) (s : Path C d e) :
    homotopySuffix g (p.append (.cons (f.add f' hq) r)) s =
      homotopySuffix g (p.append (.cons f r)) s +
        homotopySuffix g (p.append (.cons f' r)) s := by
  induction s with
  | nil => simp [homotopySuffix]
  | @cons d₁ d₂ e y s ih =>
    by_cases hy : y.weight = 0
    · simpa only [homotopySuffix, hy, ↓reduceIte, Path.append_assoc, Path.append, barSlot] using
        tensor_bar_add C g p f f' hq (r.append (.cons (Arrow.unit C d₁) (.cons y s)))
    · have hrec := ih g (r.append (.cons y (.nil d₂)))
      simpa only [homotopySuffix, hy, ↓reduceIte, Path.append_assoc, Path.append, neg_add] using
        congrArg Neg.neg hrec

theorem homotopySuffix_prefix_smul {a b c d e : C.Obj} (t : k) (g : Arrow C e a)
    (p : Path C a b) (f : Arrow C b c) (r : Path C c d) (s : Path C d e) :
    homotopySuffix g (p.append (.cons (f.smul t) r)) s =
      t • homotopySuffix g (p.append (.cons f r)) s := by
  induction s with
  | nil => simp [homotopySuffix]
  | @cons d₁ d₂ e y s ih =>
    by_cases hy : y.weight = 0
    · simpa only [homotopySuffix, hy, ↓reduceIte, Path.append_assoc, Path.append, barSlot] using
        tensor_bar_smul C t g p f (r.append (.cons (Arrow.unit C d₁) (.cons y s)))
    · have hrec := ih g (r.append (.cons y (.nil d₂)))
      simpa only [homotopySuffix, hy, ↓reduceIte, Path.append_assoc, Path.append, smul_neg] using
        congrArg Neg.neg hrec

theorem homotopySuffix_slot_add {a a₀ b c e : C.Obj} (g : Arrow C e a) (q : Path C a a₀)
    (p : Path C a₀ b) (f f' : Arrow C b c) (hq : f.weight = f'.weight) (s : Path C c e) :
    homotopySuffix g q (p.append (.cons (f.add f' hq) s)) =
      homotopySuffix g q (p.append (.cons f s)) +
        homotopySuffix g q (p.append (.cons f' s)) := by
  induction p with
  | @nil b =>
    have hw : (f.add f' hq).weight = f.weight := rfl
    by_cases hf : f.weight = 0
    · have hf' : f'.weight = 0 := hq.symm.trans hf
      simpa only [Path.append, homotopySuffix, hw, hf, hf', ↓reduceIte,
        barSlot, Path.append_assoc] using
        tensor_bar_add C g (q.append (.cons (Arrow.unit C b) (.nil b))) f f' hq s
    · have hf' : f'.weight ≠ 0 := hq ▸ hf
      simpa only [Path.append, homotopySuffix, hw, hf, hf', ↓reduceIte, neg_add] using
        congrArg Neg.neg (homotopySuffix_prefix_add g q f f' hq (.nil c) s)
  | @cons a₀ a₁ b x p ih =>
    by_cases hx : x.weight = 0
    · simpa only [Path.append, homotopySuffix, hx, ↓reduceIte,
        barSlot, Path.append_assoc] using
        tensor_bar_add C g
          (q.append (.cons (Arrow.unit C a₀) (.cons x p))) f f' hq s
    · have hrec := ih (q.append (.cons x (.nil a₁))) f f' hq
      simpa only [Path.append, homotopySuffix, hx, ↓reduceIte, neg_add] using
        congrArg Neg.neg hrec

theorem homotopySuffix_slot_smul {a a₀ b c e : C.Obj} (t : k) (g : Arrow C e a)
    (q : Path C a a₀) (p : Path C a₀ b) (f : Arrow C b c) (s : Path C c e) :
    homotopySuffix g q (p.append (.cons (f.smul t) s)) =
      t • homotopySuffix g q (p.append (.cons f s)) := by
  induction p with
  | @nil b =>
    have hw : (f.smul t).weight = f.weight := rfl
    by_cases hf : f.weight = 0
    · simpa only [Path.append, homotopySuffix, hw, hf, ↓reduceIte,
        barSlot, Path.append_assoc] using
        tensor_bar_smul C t g (q.append (.cons (Arrow.unit C b) (.nil b))) f s
    · simpa only [Path.append, homotopySuffix, hw, hf, ↓reduceIte, smul_neg] using
        congrArg Neg.neg (homotopySuffix_prefix_smul t g q f (.nil c) s)
  | @cons a₀ a₁ b x p ih =>
    by_cases hx : x.weight = 0
    · simpa only [Path.append, homotopySuffix, hx, ↓reduceIte,
        barSlot, Path.append_assoc] using
        tensor_bar_smul C t g
          (q.append (.cons (Arrow.unit C a₀) (.cons x p))) f s
    · have hrec := ih (q.append (.cons x (.nil a₁))) f
      simpa only [Path.append, homotopySuffix, hx, ↓reduceIte, smul_neg] using
        congrArg Neg.neg hrec

variable (C) in
/-- Formal extension of the cyclic degenerate homotopy before tensor multilinearity. -/
def rawHomotopy : Raw C →ₗ[k] Chains C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains C) (homotopyEval w)

@[simp] theorem rawHomotopy_single (w : Word C) (r : k) :
    rawHomotopy C (Finsupp.single w r) = r • homotopyEval w :=
  Finsupp.lsum_single k _ w r

theorem rawHomotopy_relation {x : Raw C} (hx : Relation C x) : rawHomotopy C x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simpa [homotopyEval, cyclic, sub_eq_zero] using
      homotopySuffix_coeff_add f g hq (.nil _) p
  | coeff_smul r f p =>
    simpa [homotopyEval, cyclic, sub_eq_zero] using
      homotopySuffix_coeff_smul r f (.nil _) p
  | bar_add g p f f' hq s =>
    simpa [homotopyEval, barSlot, cyclic, sub_eq_zero] using
      homotopySuffix_slot_add g (.nil _) p f f' hq s
  | bar_smul r g p f s =>
    simpa [homotopyEval, barSlot, cyclic, sub_eq_zero] using
      homotopySuffix_slot_smul r g (.nil _) p f s

variable (C) in
/-- The cyclic degenerate contracting homotopy on unreduced tensor chains. -/
def homotopy : Chains C →ₗ[k] Chains C :=
  lift C (rawHomotopy C) (fun _ hx => rawHomotopy_relation hx)

@[simp] theorem homotopy_tensor (w : Word C) :
    homotopy C (tensor C w) = homotopyEval w := by
  change rawHomotopy C (Finsupp.single w 1) = _
  simp

theorem homotopySuffix_mem_degenerates {a b e : C.Obj} (g : Arrow C e a)
    (p : Path C a b) (s : Path C b e) : homotopySuffix g p s ∈ degenerates C := by
  induction s with
  | nil => exact zero_mem _
  | @cons b₁ b₂ e f s ih =>
    by_cases hf : f.weight = 0
    · simp only [homotopySuffix, hf, ↓reduceIte]
      refine Submodule.subset_span ⟨_, ?_, rfl⟩
      simp [cyclic, Path.positive_append, Path.Positive, Arrow.unit]
    · simpa [homotopySuffix, hf] using neg_mem (ih g (p.append (.cons f (.nil b₂))))

/-- Every value of `homotopy C` lies in the degenerate tensor submodule. -/
theorem homotopy_mem_degenerates (x : Chains C) : homotopy C x ∈ degenerates C :=
  mem_of_tensors ((degenerates C).comap (homotopy C))
    (fun w => by
      simpa [Submodule.mem_comap, homotopyEval] using
        homotopySuffix_mem_degenerates w.coeff (.nil w.base) w.path) x

theorem homotopySuffix_mem_degree {a b e : C.Obj} (g : Arrow C e a)
    (p : Path C a b) (s : Path C b e) :
    homotopySuffix g p s ∈
      degree C (-((p.length + s.length : ℕ) : ℤ) - 1)
        ((g.weight + p.weight + s.weight : ℕ) : ℤ) := by
  induction s with
  | nil => exact zero_mem _
  | @cons b₁ b₂ e f s ih =>
    by_cases hf : f.weight = 0
    · simp only [homotopySuffix, hf, ↓reduceIte]
      have hmem := tensor_mem_degree (cyclic C g (p.append (.cons (Arrow.unit C b₁) (.cons f s))))
      have hh : -((p.append (.cons (Arrow.unit C b₁) (.cons f s))).length : ℤ) =
          -((p.length + (Path.cons f s).length : ℕ) : ℤ) - 1 := by
        simp [Path.length]; omega
      have hq : ((g.weight + (p.append (.cons (Arrow.unit C b₁) (.cons f s))).weight : ℕ) : ℤ) =
          ((g.weight + p.weight + (Path.cons f s).weight : ℕ) : ℤ) := by
        simp [Path.weight, Arrow.unit, hf]; omega
      change tensor C _ ∈ _
      rw [← hh, ← hq]
      exact hmem
    · simp only [homotopySuffix, hf, ↓reduceIte]
      have hrec := ih g (p.append (.cons f (.nil b₂)))
      have hh : -(((p.append (.cons f (.nil b₂))).length + s.length : ℕ) : ℤ) - 1 =
          -((p.length + (Path.cons f s).length : ℕ) : ℤ) - 1 := by
        simp [Path.length]; omega
      have hq : ((g.weight + (p.append (.cons f (.nil b₂))).weight + s.weight : ℕ) : ℤ) =
          ((g.weight + p.weight + (Path.cons f s).weight : ℕ) : ℤ) := by
        simp [Path.weight]; omega
      rw [hh, hq] at hrec
      exact neg_mem hrec

/-- `homotopy C` has bidegree `(-1, 0)`. -/
theorem homotopy_mem_degree {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    homotopy C x ∈ degree C (h - 1) q := by
  refine (degree_le (S := (degree C (h - 1) q).comap (homotopy C)) ?_) hx
  rintro ⟨a, e, g, s⟩ hw
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  simpa [Submodule.mem_comap, homotopyEval, Word.degree, Path.length, Path.weight] using
    homotopySuffix_mem_degree g (.nil a) s

@[simp] theorem homotopy_comp_insert : homotopy C ∘ₗ insert C = 0 := by
  apply (Hochschild.relations C).linearMap_qext
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply,
    ← Finsupp.smul_single_one w r, map_smul, insert_mkQ, insertRaw_single,
    one_smul, homotopy_tensor, homotopyEval, forget,
    homotopySuffix_positive _ _ _ (Path.positive_forget w.2.path), smul_zero]

@[simp] theorem project_comp_homotopy : project C ∘ₗ homotopy C = 0 := by
  refine LinearMap.ext fun x => ?_
  simpa using LinearMap.mem_ker.mp ((ker_project C).symm ▸ homotopy_mem_degenerates x)

/-! ### Strong deformation retraction identity -/

theorem homotopy_pos_unit {a b e : C.Obj} (g : Arrow C e a)
    (q : Path C a b) (hq : q.Positive) (t : Path C b e) :
    homotopy C (tensor C (cyclic C g (q.append (.cons (Arrow.unit C b) t)))) =
      (Int.negOnePow (q.length : ℤ) : ℤ) •
        tensor C (cyclic C g (q.append (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) := by
  rw [homotopy_tensor, homotopyEval, cyclic, homotopySuffix_append_pos g (.nil a) q hq]
  simp [Path.append, homotopySuffix, Arrow.unit]

theorem homotopy_evalPrefix_unit {a b : C.Obj} (q : Path C a b) (hq : q.Positive)
    (z : OpenWord (C := C) a b →₀ k) :
    homotopy C (evalPrefix (q.append (.cons (Arrow.unit C b) (.nil b))) z) =
      (Int.negOnePow (q.length : ℤ) : ℤ) •
        evalPrefix (q.append (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) (.nil b)))) z := by
  refine Finsupp.induction_linear z (by simp)
    (fun x y hx hy => by simp [map_add, hx, hy, smul_add]) fun w r => ?_
  simp only [evalPrefix_single_smul, map_smul, Path.append_assoc, Path.append,
    homotopy_pos_unit w.coeff q hq w.path, smul_comm r]

private theorem headTensor_unit_eq {a b e : C.Obj} (g : Arrow C e a)
    (q : Path C a b) (t : Path C b e) :
    headTensor g (q.append (.cons (Arrow.unit C b) (.nil b))) (Arrow.unit C b) t =
      tensor C (cyclic C g (q.append (.cons (Arrow.unit C b) t))) := by
  cases t <;> simp [headTensor, OpenWord.contract, Path.append_assoc, Path.append]

private theorem headTensor_comp_unit_eq {a b c e : C.Obj} (g : Arrow C e a)
    (q : Path C a b) (f : Arrow C b c) (t : Path C c e) :
    headTensor g (q.append (.cons f (.nil c))) (Arrow.unit C c) t =
      tensor C (cyclic C g (q.append (.cons f t))) := by
  cases t <;> simp [headTensor, OpenWord.contract, Path.append_assoc, Path.append]

private theorem tailSum_nil {a b e : C.Obj} (g : Arrow C e a)
    (q : Path C a b) (hq : q.Positive) (t : Path C b e) :
    (Int.negOnePow (q.length : ℤ) : ℤ) •
        tailEval g q (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)) +
      homotopy C (tailEval g q (.cons (Arrow.unit C b) t)) =
      homotopy C (headTensor g q (Arrow.unit C b) t) := by
  have h1 : headTensor g q (Arrow.unit C b) (.cons (Arrow.unit C b) t) =
      tensor C (cyclic C g (q.append (.cons (Arrow.unit C b) t))) := by
    simp [headTensor, OpenWord.contract]
  have h2 := headTensor_unit_eq g q t
  have ht2 : tailEval g q (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)) =
      tailEval g (q.append (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) (.nil b)))) t := by
    rw [tailEval_cons, tailEval_cons, h1, h2, Path.append_assoc, Path.append]
    abel
  rw [ht2, tailEval_cons, map_sub]
  rw [show tailEval g (q.append (.cons (Arrow.unit C b) (.nil b))) t =
      evalPrefix (q.append (.cons (Arrow.unit C b) (.nil b))) (OpenWord.tailBoundary g t) from rfl,
    homotopy_evalPrefix_unit q hq, ← tailEval]
  abel

private theorem tailSum_cons {a a₀ c b e : C.Obj} (g : Arrow C e a)
    (q : Path C a a₀) (hq : q.Positive) (f : Arrow C a₀ c) (hf : 0 < f.weight)
    (p : Hochschild.Path C c b) (t : Path C b e) :
    (Int.negOnePow (((q.length + (p.length + 1) : ℕ) : ℤ)) : ℤ) •
        tailEval g q (.cons f ((Path.forget p).append (.cons (Arrow.unit C b)
          (.cons (Arrow.unit C b) t)))) +
      homotopy C (tailEval g q (.cons f ((Path.forget p).append (.cons (Arrow.unit C b) t)))) =
      -((Int.negOnePow (q.length : ℤ) : ℤ) •
        tensor C (cyclic C g (q.append (.cons f
          ((Path.forget p).append (.cons (Arrow.unit C b) t)))))) := by
  induction p generalizing a₀ q with
  | @nil c =>
    simp only [Hochschild.Path.length, zero_add, Path.forget, Path.append,
      negOnePow_nat_succ, neg_smul]
    have ht_left := tailEval_cons g q f (.cons (Arrow.unit C c) (.cons (Arrow.unit C c) t))
    have ht_right := tailEval_cons g q f (.cons (Arrow.unit C c) t)
    rw [ht_left, ht_right]
    simp only [smul_sub, map_sub, neg_sub]
    have hq' : (q.append (.cons f (.nil c))).Positive := by
      simp [Path.positive_append, Path.Positive, hq, hf]
    have hrec := tailSum_nil g (q.append (.cons f (.nil c))) hq' t
    have hlen : (q.append (.cons f (.nil c))).length = q.length + 1 := by simp [Path.length]
    rw [hlen, negOnePow_nat_succ, neg_smul] at hrec
    have hh1 : headTensor g q f (.cons (Arrow.unit C c) (.cons (Arrow.unit C c) t)) =
        tensor C (cyclic C g (q.append (.cons f (.cons (Arrow.unit C c) t)))) := by
      simp [headTensor, OpenWord.contract]
    have hh2 : headTensor g q f (.cons (Arrow.unit C c) t) =
        tensor C (cyclic C g (q.append (.cons f t))) := by
      simp [headTensor, OpenWord.contract]
    rw [hh1, hh2, ← headTensor_comp_unit_eq g q f t, ← hrec]
    abel
  | @cons c d b f₂ hf₂ p ih =>
    have hq' : (q.append (.cons f (.nil c))).Positive := by
      simp [Path.positive_append, Path.Positive, hq, hf]
    have hrec := ih (q.append (.cons f (.nil c))) hq' f₂ hf₂ t
    have hlen : (q.append (.cons f (.nil c))).length = q.length + 1 := by simp [Path.length]
    rw [hlen] at hrec
    have hstep_len : q.length + ((Hochschild.Path.cons f₂ hf₂ p).length + 1) =
        (q.length + (p.length + 1)) + 1 := by
      simp [Hochschild.Path.length, add_assoc]
    have hrec_len : (q.length + 1) + (p.length + 1) =
        (q.length + (p.length + 1)) + 1 := by omega
    rw [hstep_len, negOnePow_nat_succ, neg_smul]
    simp only [Path.forget, Path.append]
    have ht_left := tailEval_cons g q f (.cons f₂ ((Path.forget p).append
      (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t))))
    have ht_right := tailEval_cons g q f (.cons f₂ ((Path.forget p).append
      (.cons (Arrow.unit C b) t)))
    rw [ht_left, ht_right]
    simp only [smul_sub, map_sub, neg_sub]
    have hf12 : 0 < (f.comp f₂).weight := Nat.add_pos_left hf _
    have hh1 : headTensor g q f (.cons f₂ ((Path.forget p).append
          (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) =
        tensor C (cyclic C g ((q.append (Path.forget (.cons (f.comp f₂) hf12 p))).append
          (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) := by
      simp [headTensor, OpenWord.contract, Path.forget, Path.append_assoc, Path.append]
    have hh2 : homotopy C (headTensor g q f (.cons f₂ ((Path.forget p).append
          (.cons (Arrow.unit C b) t)))) =
        (Int.negOnePow (((q.length + (p.length + 1) : ℕ) : ℤ)) : ℤ) •
          tensor C (cyclic C g ((q.append (Path.forget (.cons (f.comp f₂) hf12 p))).append
            (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) := by
      have hp12 : (q.append (Path.forget (.cons (f.comp f₂) hf12 p))).Positive := by
        simp [Path.positive_append, hq]
      have hlen12 : (q.append (Path.forget (.cons (f.comp f₂) hf12 p))).length =
          q.length + (p.length + 1) := by
        simp [Path.forget, Path.length]
      have hht : headTensor g q f (.cons f₂ ((Path.forget p).append (.cons (Arrow.unit C b) t))) =
          tensor C (cyclic C g ((q.append (Path.forget (.cons (f.comp f₂) hf12 p))).append
            (.cons (Arrow.unit C b) t))) := by
        simp [headTensor, OpenWord.contract, Path.forget, Path.append_assoc, Path.append]
      rw [hht, homotopy_pos_unit g _ hp12 t, hlen12]
    rw [hh1, hh2]
    rw [hrec_len, negOnePow_nat_succ, neg_smul, negOnePow_nat_succ, neg_smul, neg_neg] at hrec
    simp only [Path.append_assoc, Path.append] at hrec
    rw [← hrec]
    abel

/-- Exact contracting identity on any cyclic word whose first zero-weight slot is `Arrow.unit`. -/
theorem boundary_homotopy_unit {a b e : C.Obj} (g : Arrow C e a)
    (p : Hochschild.Path C a b) (t : Path C b e) :
    boundary C (homotopy C (tensor C
        (cyclic C g ((Path.forget p).append (.cons (Arrow.unit C b) t))))) +
      homotopy C (boundary C (tensor C
        (cyclic C g ((Path.forget p).append (.cons (Arrow.unit C b) t))))) =
      tensor C (cyclic C g ((Path.forget p).append (.cons (Arrow.unit C b) t))) := by
  rw [homotopy_pos_unit g (Path.forget p) (Path.positive_forget p) t, Path.length_forget]
  cases p with
  | nil =>
    simp only [Hochschild.Path.length, Nat.cast_zero, Int.negOnePow_zero, Units.val_one,
      one_smul, Path.forget, Path.append, boundary_tensor, boundaryEval_eq, map_sub]
    have hfirst2 : firstEval (cyclic C g (.cons (Arrow.unit C a) (.cons (Arrow.unit C a) t))) =
        tensor C (cyclic C g (.cons (Arrow.unit C a) t)) := by
      simp [firstEval, firstFace, cyclic, tensor]
    have hfirst1 : firstEval (cyclic C g (.cons (Arrow.unit C a) t)) =
        headTensor g (.nil a) (Arrow.unit C a) t := by
      cases t <;> simp [firstEval, firstFace, headTensor, OpenWord.contract, cyclic,
        Path.append, tensor]
    have htail := tailSum_nil g (.nil a) (by simp [Path.Positive]) t
    simp only [Path.length, Nat.cast_zero, Int.negOnePow_zero, Units.val_one, one_smul] at htail
    rw [hfirst2, hfirst1, ← htail]
    abel
  | @cons a c b f hf p =>
    simp only [Hochschild.Path.length, Path.forget, Path.append,
      boundary_tensor, map_zsmul, boundaryEval_eq, zsmul_sub, map_sub]
    have hf1 : firstEval (cyclic C g (.cons f ((Path.forget p).append
          (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t))))) =
        tensor C (cyclic C (g.comp f) ((Path.forget p).append
          (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) := rfl
    have hf2 : homotopy C (firstEval (cyclic C g (.cons f
          ((Path.forget p).append (.cons (Arrow.unit C b) t))))) =
        (Int.negOnePow (p.length : ℤ) : ℤ) •
          tensor C (cyclic C (g.comp f) ((Path.forget p).append
            (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) :=
      (homotopy_pos_unit (g.comp f) (Path.forget p) (Path.positive_forget p) t).trans
        (by rw [Path.length_forget])
    have htail := tailSum_cons g (.nil a) (by simp [Path.Positive]) f hf p t
    simp only [Path.length, zero_add, Nat.cast_zero, Int.negOnePow_zero,
      Units.val_one, one_smul, Path.append] at htail
    rw [hf1, hf2]
    rw [show ((p.length + 1 : ℕ) : ℤ) = (p.length : ℤ) + 1 by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_one] at htail ⊢
    simp only [Units.val_neg, mul_neg, mul_one, neg_smul] at htail ⊢
    have htail' :
        homotopy C (tailEval g (.nil a)
          (.cons f ((Path.forget p).append (.cons (Arrow.unit C b) t)))) =
        (Int.negOnePow (p.length : ℤ) : ℤ) •
          tailEval g (.nil a) (.cons f ((Path.forget p).append
            (.cons (Arrow.unit C b) (.cons (Arrow.unit C b) t)))) -
        tensor C (cyclic C g (.cons f ((Path.forget p).append (.cons (Arrow.unit C b) t)))) := by
      rw [sub_eq_add_neg, ← htail]; abel
    rw [htail']
    abel

section ScalarWeightZero

variable [ScalarWeightZero C]

/-- Strong deformation retraction of unreduced cyclic tensors onto positive cyclic tensors. -/
theorem boundary_homotopy_add (x : Chains C) :
    boundary C (homotopy C x) + homotopy C (boundary C x) = x - normalize C x := by
  refine mem_of_tensors (LinearMap.eqLocus
      (boundary C ∘ₗ homotopy C + homotopy C ∘ₗ boundary C)
      (LinearMap.id - normalize C)) (fun w => ?_) x
  simp only [LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  rcases w with ⟨a, e, g, s⟩
  by_cases hs : s.Positive
  · have hw : tensor C ⟨a, e, g, s⟩ =
        insert C (Hochschild.tensor C (Hochschild.cyclic C g (s.reduce hs))) := by
      simp [insert_tensor, forget, Hochschild.cyclic, Path.forget_reduce]
    have hnorm : normalize C (tensor C ⟨a, e, g, s⟩) = tensor C ⟨a, e, g, s⟩ := by
      simp [normalize_tensor, hs]
    rw [hnorm, sub_self, hw, ← LinearMap.comp_apply (homotopy C) (insert C),
      homotopy_comp_insert, LinearMap.zero_apply, map_zero, zero_add,
      ← LinearMap.comp_apply (boundary C) (insert C), boundary_insert,
      LinearMap.comp_apply, ← LinearMap.comp_apply (homotopy C) (insert C),
      homotopy_comp_insert, LinearMap.zero_apply]
  · have hnorm : normalize C (tensor C ⟨a, e, g, s⟩) = 0 := by
      simp [normalize_tensor, hs]
    rw [hnorm, sub_zero]
    obtain ⟨b, c, p, f, t, hf, rfl⟩ := Path.exists_first_zero s hs
    by_cases hbc : b = c
    · subst hbc
      obtain ⟨r, hr⟩ := ScalarWeightZero.exists_smul_id f hf
      have hf_eq : f = (Arrow.unit C b).smul r := Arrow.ext hf hr
      have hsmul : tensor C ⟨a, e, g, (Path.forget p).append (.cons f t)⟩ =
          r • tensor C (cyclic C g ((Path.forget p).append (.cons (Arrow.unit C b) t))) := by
        simpa only [hf_eq, barSlot, cyclic] using
          tensor_bar_smul C r g (Path.forget p) (Arrow.unit C b) t
      rw [hsmul, map_smul, map_smul, map_smul, map_smul, ← smul_add,
        boundary_homotopy_unit g p t]
    · have hf_eq : f = f.smul 0 :=
        Arrow.ext rfl ((ScalarWeightZero.zero_of_ne hbc f hf).trans (zero_smul k f.val).symm)
      have hzero : tensor C ⟨a, e, g, (Path.forget p).append (.cons f t)⟩ = 0 := by
        conv_lhs => rw [hf_eq]
        simpa only [zero_smul, barSlot, cyclic] using
          tensor_bar_smul C (0 : k) g (Path.forget p) f t
      rw [hzero]
      simp only [map_zero, add_zero]

variable (C)

/-- Operator form of the cyclic degenerate contraction. -/
theorem boundary_comp_homotopy_add :
    boundary C ∘ₗ homotopy C + homotopy C ∘ₗ boundary C = LinearMap.id - normalize C :=
  LinearMap.ext (boundary_homotopy_add (C := C))

/-- On the degenerate submodule itself, `homotopy C` is an exact chain contraction to zero. -/
theorem boundary_homotopy_of_mem_degenerates {x : Chains C} (hx : x ∈ degenerates C) :
    boundary C (homotopy C x) + homotopy C (boundary C x) = x := by
  have h0 : normalize C x = 0 := LinearMap.mem_ker.mp ((ker_normalize C).symm ▸ hx)
  simpa [h0] using boundary_homotopy_add (C := C) x

/-- Every closed degenerate chain is the boundary of `homotopy C x ∈ degenerates C`. -/
theorem degenerates_acyclic {x : Chains C} (hx : x ∈ degenerates C)
    (hclosed : boundary C x = 0) :
    homotopy C x ∈ degenerates C ∧ boundary C (homotopy C x) = x :=
  ⟨homotopy_mem_degenerates x, by
    simpa [hclosed] using boundary_homotopy_of_mem_degenerates C hx⟩

/-- The unreduced cyclic differential preserves the degenerate submodule (`d² = 0` + SDR). -/
theorem boundary_mem_degenerates {x : Chains C} (hx : x ∈ degenerates C) :
    boundary C x ∈ degenerates C := by
  have h1 := congrArg (boundary C) (boundary_homotopy_of_mem_degenerates C hx)
  have hsq : ∀ z, boundary C (boundary C z) = 0 :=
    fun z => LinearMap.congr_fun (boundary_sq C) z
  rw [map_add, hsq, zero_add] at h1
  have h2 := boundary_homotopy_add (C := C) (boundary C x)
  rw [hsq, map_zero, add_zero, h1] at h2
  have hnorm : normalize C (boundary C x) = 0 := sub_eq_self.mp h2.symm
  rwa [← ker_normalize C, LinearMap.mem_ker]

/-- Normalization commutes with the cyclic boundary. -/
theorem project_comp_boundary :
    project C ∘ₗ boundary C = Hochschild.boundary C ∘ₗ project C := by
  refine LinearMap.ext fun x => ?_
  have hdiff : x - normalize C x ∈ degenerates C := by
    rw [← ker_normalize C, LinearMap.mem_ker, map_sub,
      ← LinearMap.comp_apply (normalize C), normalize_idempotent]
    exact sub_self _
  have hd : project C (boundary C (x - normalize C x)) = 0 :=
    LinearMap.mem_ker.mp ((ker_project C).symm ▸ boundary_mem_degenerates C hdiff)
  rw [map_sub, map_sub, sub_eq_zero] at hd
  rw [LinearMap.comp_apply, hd, normalize, LinearMap.comp_apply,
    ← LinearMap.comp_apply (boundary C) (insert C), boundary_insert,
    LinearMap.comp_apply, ← LinearMap.comp_apply (project C) (insert C),
    project_insert, LinearMap.id_apply, LinearMap.comp_apply]

/-- Normalization to positive cyclic tensors as a degree-preserving chain map. -/
def projectHom : GComplex.Hom (complex C) (Hochschild.complex C) where
  f := project C
  comm := project_comp_boundary C
  deg_le _ _ _ hx := project_mem_degree hx

/-- Quotienting out `degenerates C` as a degree-preserving chain map onto `relativeComplex C`. -/
def mkQHom : GComplex.Hom (complex C) (relativeComplex C) :=
  (relativeInsert C).comp (projectHom C)

@[simp] theorem mkQHom_f : (mkQHom C).f = (degenerates C).mkQ :=
  mkQ_normalize C

end ScalarWeightZero

/-! ### General quasi-isomorphism transfer from chain homotopy equivalence -/

section HomotopyEquiv

variable {A B D : GComplex k}

theorem mapH_comp (g : GComplex.Hom B D) (f : GComplex.Hom A B) :
    (g.comp f).mapH = g.mapH ∘ₗ f.mapH :=
  LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun _ => rfl

/-- Two chain maps that are mutually inverse up to chain homotopy are both quasi-isomorphisms. -/
theorem quasiIso_of_homotopyEquiv (φ : GComplex.Hom A B) (ψ : GComplex.Hom B A)
    (K : B.V →ₗ[k] B.V)
    (hψφ : ψ.f ∘ₗ φ.f = LinearMap.id)
    (hφψ : B.d ∘ₗ K + K ∘ₗ B.d = LinearMap.id - φ.f ∘ₗ ψ.f) :
    φ.QuasiIso ∧ ψ.QuasiIso := by
  have hleft : ψ.mapH ∘ₗ φ.mapH = LinearMap.id := by
    rw [← mapH_comp]
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun ⟨a, ha⟩ => ?_
    change (Submodule.Quotient.mk ⟨(ψ.f ∘ₗ φ.f) a, _⟩ : A.H) = Submodule.Quotient.mk ⟨a, ha⟩
    congr 1
    exact Subtype.ext (LinearMap.congr_fun hψφ a)
  have hright : φ.mapH ∘ₗ ψ.mapH = LinearMap.id := by
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun ⟨b, hb⟩ => ?_
    have hb' : B.d b = 0 := LinearMap.mem_ker.mp hb
    have hcommφ : φ.f (ψ.f b) ∈ B.cocycles := by
      rw [GComplex.cocycles, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun φ.comm (ψ.f b)
      have h2 := LinearMap.congr_fun ψ.comm b
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, hb', map_zero, map_zero]
    change (Submodule.Quotient.mk ⟨φ.f (ψ.f b), hcommφ⟩ : B.H) = Submodule.Quotient.mk ⟨b, hb⟩
    symm
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine ⟨K b, ?_⟩
    have hk := LinearMap.congr_fun hφψ b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hb', map_zero, add_zero] at hk
    exact hk
  have hbijφ : Function.Bijective φ.mapH :=
    ⟨Function.LeftInverse.injective (LinearMap.congr_fun hleft),
      Function.RightInverse.surjective (LinearMap.congr_fun hright)⟩
  have hbijψ : Function.Bijective ψ.mapH :=
    ⟨Function.LeftInverse.injective (LinearMap.congr_fun hright),
      Function.RightInverse.surjective (LinearMap.congr_fun hleft)⟩
  exact ⟨hbijφ, hbijψ⟩

end HomotopyEquiv

section QuasiIso

variable (C) [ScalarWeightZero C]

/-- `insertHom C` is a quasi-isomorphism over any commutative ring. -/
theorem insertHom_quasiIso : (insertHom C).QuasiIso :=
  (quasiIso_of_homotopyEquiv (insertHom C) (projectHom C) (homotopy C)
    (project_insert C) (boundary_comp_homotopy_add C)).1

/-- `projectHom C` is a quasi-isomorphism over any commutative ring. -/
theorem projectHom_quasiIso : (projectHom C).QuasiIso :=
  (quasiIso_of_homotopyEquiv (insertHom C) (projectHom C) (homotopy C)
    (project_insert C) (boundary_comp_homotopy_add C)).2

/-- Quotienting unreduced cyclic tensors by `degenerates C` is a quasi-isomorphism. -/
theorem mkQHom_quasiIso : (mkQHom C).QuasiIso := by
  have hrel : (relativeInsert C).QuasiIso :=
    (quasiIso_of_homotopyEquiv (relativeInsert C) (relativeProject C) 0
      (relativeProject_insert C)
      (by simp [relativeInsert_project])).1
  change Function.Bijective ((relativeInsert C).comp (projectHom C)).mapH
  rw [mapH_comp]
  exact ⟨(hrel.1).comp (projectHom_quasiIso C).1, (hrel.2).comp (projectHom_quasiIso C).2⟩

end QuasiIso

end ExoticS4.Hochschild.Unreduced
