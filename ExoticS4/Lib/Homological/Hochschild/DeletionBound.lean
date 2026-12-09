import ExoticS4.Lib.Homological.Hochschild.Functoriality
import ExoticS4.Lib.Homological.Hochschild.TensorCoordinates
import ExoticS4.Paper.PlanarHom.AnnularBound

/-!
# Maximal-length cyclic injectivity via maximal-idempotent deletion ideals

This file proves all-arity maximal-length injectivity of the positive cyclic Hochschild
differential via a sequence of maximal-idempotent deletion ideals `J = L e_μ L`
(blueprint `U14.md`, steps 1–4; paper X, lines 3997–4007):

1. A quotient dg functor `L → L / J` induces a chain map on positive cyclic chains. By
   induction a maximal-length cycle maps to zero in `L / J`, hence has support only on cyclic
   object strings visiting `μ`. In particular length `1` vanishes since `Hom₁(μ, μ) = 0`.
2. In length `r ≥ 2`, the weight-`(1, …, 1)` endpoint faces enforce cyclic-rotation
   invariance of the support over the ordered slot decomposition.
3. Among nonzero components, pick one minimizing visits to `μ`, rotate a visit into the first
   internal vertex, and project the boundary onto the merged weight-`2` first internal face
   (`first_internal_face`). Any other insertion at that vertex has fewer visits to `μ` and
   vanishes.
4. Injectivity of composition through `μ` over the field `k` supplies a linear left inverse to
   the merged internal face, forcing the chosen component to vanish — contradiction.
-/

noncomputable section

namespace ExoticS4.Hochschild

open DGCat DirectSum TensorProduct

variable {k : Type} [Field k]

/-! ### Composition through an object and deletion hypotheses -/

/-- Bilinear composition through an intermediate object `μ` in quantum degrees `p` and `q`:
`Hom_p(a, μ) ⊗_k Hom_q(μ, c) → Hom(a, c)`, sending `f ⊗ g ↦ g ∘ f`. -/
def compThrough (C : DGCat k) (a μ c : C.Obj) (p q : ℕ) :
    (C.Hom a μ).deg 0 p ⊗[k] (C.Hom μ c).deg 0 q →ₗ[k] (C.Hom a c).V :=
  TensorProduct.lift <|
    LinearMap.mk₂ k (fun f g => C.compL a μ c g.val f.val)
      (fun f₁ f₂ g => map_add (C.compL a μ c g.val) f₁.val f₂.val)
      (fun r f g => map_smul (C.compL a μ c g.val) r f.val)
      (fun f g₁ g₂ => by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
      (fun r f g => by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply])

@[simp] theorem compThrough_tmul (C : DGCat k) (a μ c : C.Obj) (p q : ℕ)
    (f : (C.Hom a μ).deg 0 p) (g : (C.Hom μ c).deg 0 q) :
    compThrough C a μ c p q (f ⊗ₜ[k] g) = C.compL a μ c g.val f.val := rfl

/-- One maximal-idempotent deletion step `L → Q` removing an object `μ` via the ideal
`J = L e_μ L` (blueprint `U14.md`, steps 1–4). -/
structure DeletionStep (L Q : DGCat k) where
  /-- The maximal object deleted in this step. -/
  obj : L.Obj
  /-- The quotient dg functor `L → Q`. -/
  quot : DGFunctor L Q
  /-- Off-diagonal degree-0 Homs vanish in `L`. -/
  deg_zero_off_diag : ∀ a b : L.Obj, a ≠ b → (L.Hom a b).deg 0 0 = ⊥
  /-- Degree-0 endomorphisms in `L` are scalar multiples of the identity. -/
  deg_zero_diag : ∀ a : L.Obj, (L.Hom a a).deg 0 0 ≤ Submodule.span k {L.id a}
  /-- No degree-1 endomorphisms at the deleted object `μ`. -/
  deg_one_self : (L.Hom obj obj).deg 0 1 = ⊥
  /-- The quotient functor separates surviving objects `≠ μ`. -/
  quot_obj_inj : ∀ a b : L.Obj, a ≠ obj → b ≠ obj → quot.obj a = quot.obj b → a = b
  /-- Arrows entering `μ` of weight `0` or `1` are killed by the quotient functor. -/
  quot_kill_target : ∀ a : L.Obj, ∀ q : ℕ, q ≤ 1 →
    ∀ f ∈ (L.Hom a obj).deg 0 q, (quot.map a obj).f f = 0
  /-- On surviving objects `≠ μ`, the quotient functor is injective in weights `0` and `1`. -/
  quot_inj_low : ∀ a b : L.Obj, a ≠ obj → b ≠ obj → ∀ q : ℕ, q ≤ 1 →
    ∀ f ∈ (L.Hom a b).deg 0 q, (quot.map a b).f f = 0 → f = 0
  /-- Multiplication through `μ` in degree `(1, 1)` is injective over `k`. -/
  comp_inj : ∀ a c : L.Obj, Function.Injective (compThrough L a obj c 1 1)

/-- If self-composition at `μ` is injective on `Hom(μ, μ) ⊗_k Hom(μ, μ)`, then `μ` has no
degree-1 endomorphisms. -/
theorem deg_one_self_of_comp_inj {L : DGCat k} {μ : L.Obj}
    (hinj : Function.Injective (L.comp μ μ μ).f) :
    (L.Hom μ μ).deg 0 1 = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hne
  have heq : f ⊗ₜ[k] L.id μ = L.id μ ⊗ₜ[k] f := hinj <| by
    change L.compL μ μ μ f (L.id μ) = L.compL μ μ μ (L.id μ) f
    rw [L.compL_id, L.id_compL]
  have hid : L.id μ ≠ 0 := fun hz => hne <| by
    have h := L.compL_id μ μ f
    rw [hz, map_zero] at h
    exact h.symm
  have hzero : f ⊗ₜ[k] L.id μ = 0 := by
    have hmap := congrArg (TensorProduct.map ((L.Hom μ μ).proj (0, 1))
      ((L.Hom μ μ).proj (0, 0))) heq
    have h10 : ((0 : ℤ), (1 : ℤ)) ≠ (0, 0) := by decide
    have h01 : ((0 : ℤ), (0 : ℤ)) ≠ (0, 1) := by decide
    simpa only [TensorProduct.map_tmul, (L.Hom μ μ).proj_of_mem (0, 1) hf,
      (L.Hom μ μ).proj_of_mem (0, 0) (L.id_deg μ),
      (L.Hom μ μ).proj_of_mem_ne h01 (L.id_deg μ),
      (L.Hom μ μ).proj_of_mem_ne h10 hf, TensorProduct.zero_tmul] using hmap
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hne
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hid
  let bil : (L.Hom μ μ).V →ₗ[k] (L.Hom μ μ).V →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y => φ x * ψ y)
      (fun x₁ x₂ y => by simp [map_add, add_mul])
      (fun r x y => by simp [map_smul, mul_assoc])
      (fun x y₁ y₂ => by simp [map_add, mul_add])
      (fun r x y => by simp [map_smul]; ring)
  have hmul : φ f * ψ (L.id μ) = 0 := by
    have h := congrArg (TensorProduct.lift bil) hzero
    simpa only [TensorProduct.lift.tmul, map_zero, bil, LinearMap.mk₂_apply] using h
  exact mul_ne_zero hφ hψ hmul

/-- Injectivity of full composition through `μ` implies injectivity on each homogeneous
degree `(p, q)` summand over the field `k`. -/
theorem compThrough_inj_of_comp_inj {L : DGCat k} {a μ c : L.Obj} (p q : ℕ)
    (hinj : Function.Injective (L.comp a μ c).f) :
    Function.Injective (compThrough L a μ c p q) := by
  obtain ⟨l₁, hl₁⟩ := ((L.Hom a μ).deg 0 p).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨l₂, hl₂⟩ := ((L.Hom μ c).deg 0 q).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hsub : Function.Injective
      (TensorProduct.map ((L.Hom a μ).deg 0 p).subtype ((L.Hom μ c).deg 0 q).subtype) := by
    refine Function.LeftInverse.injective (g := TensorProduct.map l₁ l₂) fun t => ?_
    have hcomp : (TensorProduct.map l₁ l₂).comp
        (TensorProduct.map ((L.Hom a μ).deg 0 p).subtype ((L.Hom μ c).deg 0 q).subtype) =
        LinearMap.id := by
      rw [← TensorProduct.map_comp, hl₁, hl₂, TensorProduct.map_id]
    exact LinearMap.congr_fun hcomp t
  have hfac : compThrough L a μ c p q =
      ((L.comp a μ c).f.comp (TensorProduct.comm k (L.Hom a μ).V (L.Hom μ c).V).toLinearMap).comp
        (TensorProduct.map ((L.Hom a μ).deg 0 p).subtype ((L.Hom μ c).deg 0 q).subtype) :=
    TensorProduct.ext' fun _ _ => rfl
  rw [hfac]
  exact (hinj.comp (TensorProduct.comm k _ _).injective).comp hsub

/-- If `L` is positively graded in `h = 0` with vanishing off-diagonal degree-0 Homs and
`ker (F.map a b) ≤ range (L.comp a μ b)`, then `F` is injective in weights `0` and `1`
between objects `a, b ≠ μ`. -/
theorem quot_inj_low_of_ker_le {L Q : DGCat k} {μ : L.Obj} (F : DGFunctor L Q)
    (h_zero : ∀ a b h q, h ≠ 0 → (L.Hom a b).deg h q = ⊥)
    (q_nonneg : ∀ a b (q : ℤ), q < 0 → (L.Hom a b).deg 0 q = ⊥)
    (deg_zero_off_diag : ∀ a b, a ≠ b → (L.Hom a b).deg 0 0 = ⊥)
    (hker : ∀ a b, LinearMap.ker (F.map a b).f ≤ LinearMap.range (L.comp a μ b).f)
    {a b : L.Obj} (ha : a ≠ μ) (hb : b ≠ μ) {q : ℕ} (hq : q ≤ 1)
    {f : (L.Hom a b).V} (hf : f ∈ (L.Hom a b).deg 0 q) (hmap : (F.map a b).f f = 0) :
    f = 0 := by
  obtain ⟨z, hz⟩ := hker a b hmap
  have hproj : ((L.Hom a b).proj (0, (q : ℤ))).comp (L.comp a μ b).f = 0 := by
    refine TensorProduct.ext' fun u v => ?_
    change (L.Hom a b).proj (0, (q : ℤ)) (L.compL a μ b u v) = 0
    have hinner : ∀ (u : (L.Hom μ b).V),
        (L.Hom a b).proj (0, (q : ℤ)) (L.compL a μ b u v) = 0 := by
      intro u
      refine (L.Hom μ b).mem_of_deg_le
        (LinearMap.ker (((L.Hom a b).proj (0, (q : ℤ))).comp
          ((L.compL a μ b).flip v))) (fun h₁ q₁ u hu => ?_) u
      refine (L.Hom a μ).mem_of_deg_le
        (LinearMap.ker (((L.Hom a b).proj (0, (q : ℤ))).comp (L.compL a μ b u)))
        (fun h₂ q₂ v hv => ?_) v
      change (L.Hom a b).proj (0, (q : ℤ)) (L.compL a μ b u v) = 0
      by_cases hh₁ : h₁ = 0
      · subst hh₁
        by_cases hq₁ : q₁ ≤ 0
        · rcases lt_or_eq_of_le hq₁ with hlt | rfl
          · rw [q_nonneg μ b q₁ hlt, Submodule.mem_bot] at hu
            simp [hu]
          · rw [deg_zero_off_diag μ b hb.symm, Submodule.mem_bot] at hu
            simp [hu]
        · by_cases hh₂ : h₂ = 0
          · subst hh₂
            by_cases hq₂ : q₂ ≤ 0
            · rcases lt_or_eq_of_le hq₂ with hlt | rfl
              · rw [q_nonneg a μ q₂ hlt, Submodule.mem_bot] at hv
                simp [hv]
              · rw [deg_zero_off_diag a μ ha, Submodule.mem_bot] at hv
                simp [hv]
            · have hmem := L.compL_mem a μ b hu hv (h := 0) (q := q₁ + q₂) (by omega) rfl
              have hq' : (q : ℤ) ≤ 1 := by exact_mod_cast hq
              have hne : ((0 : ℤ), q₁ + q₂) ≠ (0, (q : ℤ)) := by
                intro he
                have h2 := congrArg Prod.snd he
                dsimp only at h2
                omega
              exact (L.Hom a b).proj_of_mem_ne hne hmem
          · rw [h_zero a μ h₂ q₂ hh₂, Submodule.mem_bot] at hv
            simp [hv]
      · rw [h_zero μ b h₁ q₁ hh₁, Submodule.mem_bot] at hu
        simp [hu]
    exact hinner u
  have h0 := LinearMap.congr_fun hproj z
  rw [LinearMap.comp_apply, hz, (L.Hom a b).proj_of_mem (0, (q : ℤ)) hf] at h0
  exact h0

/-- Construct a `DeletionStep` from the ideal-theoretic hypotheses of `U14.md` (lines 116–128):
positively graded `h = 0`, scalar diagonal degree-0 Homs, vanishing off-diagonal degree-0 Homs,
a quotient functor killing `μ` whose kernel lies in the two-sided ideal `J = L e_μ L`, and
injective multiplication `L e_μ ⊗_k e_μ L → J` over `k`. -/
def DeletionStep.ofIdeal {L Q : DGCat k} (μ : L.Obj) (quot : DGFunctor L Q)
    (h_zero : ∀ a b h q, h ≠ 0 → (L.Hom a b).deg h q = ⊥)
    (q_nonneg : ∀ a b (q : ℤ), q < 0 → (L.Hom a b).deg 0 q = ⊥)
    (deg_zero_off_diag : ∀ a b, a ≠ b → (L.Hom a b).deg 0 0 = ⊥)
    (deg_zero_diag : ∀ a, (L.Hom a a).deg 0 0 ≤ Submodule.span k {L.id a})
    (quot_obj_inj : ∀ a b, a ≠ μ → b ≠ μ → quot.obj a = quot.obj b → a = b)
    (quot_kill_target : ∀ a f, (quot.map a μ).f f = 0)
    (quot_ker_le : ∀ a b, LinearMap.ker (quot.map a b).f ≤ LinearMap.range (L.comp a μ b).f)
    (comp_inj_full : ∀ a c, Function.Injective (L.comp a μ c).f) :
    DeletionStep L Q where
  obj := μ
  quot := quot
  deg_zero_off_diag := deg_zero_off_diag
  deg_zero_diag := deg_zero_diag
  deg_one_self := deg_one_self_of_comp_inj (comp_inj_full μ μ)
  quot_obj_inj := quot_obj_inj
  quot_kill_target := fun a _ _ f _ => quot_kill_target a f
  quot_inj_low := fun _ _ ha hb _ hq _ hf hmap =>
    quot_inj_low_of_ker_le quot h_zero q_nonneg deg_zero_off_diag quot_ker_le ha hb hq hf hmap
  comp_inj := fun a c => compThrough_inj_of_comp_inj 1 1 (comp_inj_full a c)

/-- A `DGCat k` admits a maximal-idempotent deletion sequence if a finite sequence of
`DeletionStep` quotients reduces it to a category with no degree-1 morphisms (such as the empty
category or the zero category). -/
inductive HasDeletionSequence : DGCat k → Prop
  | base {L : DGCat k} (h : ∀ a b : L.Obj, (L.Hom a b).deg 0 1 = ⊥) : HasDeletionSequence L
  | step {L Q : DGCat k} (S : DeletionStep L Q) (hQ : HasDeletionSequence Q) : HasDeletionSequence L

/-- Any empty-object `DGCat k` trivially satisfies `HasDeletionSequence`. -/
theorem HasDeletionSequence.of_isEmpty {L : DGCat k} [IsEmpty L.Obj] : HasDeletionSequence L :=
  .base fun a => isEmptyElim a

/-- Any `DGCat k` with trivial Hom modules satisfies `HasDeletionSequence`. -/
theorem HasDeletionSequence.of_subsingleton {L : DGCat k}
    (h : ∀ a b : L.Obj, Subsingleton (L.Hom a b).V) : HasDeletionSequence L :=
  .base fun a b => eq_bot_iff.2 fun x _ =>
    (Submodule.mem_bot k).2 (@Subsingleton.elim _ (h a b) x 0)

/-! ### Cyclic rotations, slot projections, and maximal-length words -/

/-- Left cyclic rotation of a list by one position. -/
def rotLeft {α : Type*} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

private theorem rotLeft_length {α : Type*} (l : List α) : (rotLeft l).length = l.length := by
  cases l <;> simp [rotLeft]

private theorem rotLeft_iterate_length {α : Type*} (n : ℕ) (l : List α) :
    (rotLeft^[n] l).length = l.length := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using (ih (rotLeft l)).trans (rotLeft_length l)

private theorem rotLeft_count {α : Type*} [BEq α] (a : α) (l : List α) :
    (rotLeft l).count a = l.count a := by
  cases l with
  | nil => rfl
  | cons x xs => simp [rotLeft, List.count_append, List.count_cons]

private theorem rotLeft_iterate_count {α : Type*} [BEq α] (a : α) (n : ℕ) (l : List α) :
    (rotLeft^[n] l).count a = l.count a := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using (ih (rotLeft l)).trans (rotLeft_count a l)

private theorem rotLeft_injective {α : Type*} : Function.Injective (rotLeft (α := α)) := by
  intro l₁ l₂ h
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => simp [rotLeft] at h
  | cons x xs =>
    cases l₂ with
    | nil => simp [rotLeft] at h
    | cons y ys =>
      simp only [rotLeft] at h
      have hxs : xs = ys := List.append_inj_left' h (by simp)
      have hx : x = y := by simpa using List.append_inj_right' h (by simp)
      subst hxs hx
      rfl

private theorem rotLeft_append {α : Type*} (u v : List α) :
    rotLeft^[u.length] (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.cons_append, rotLeft]
    simpa only [List.append_assoc, List.singleton_append] using ih (v ++ [x])

private theorem exists_rotLeft_second {α : Type*} {μ : α} {a : List α}
    (hmem : μ ∈ a) (hlen : 2 ≤ a.length) :
    ∃ n a₀ rest, rotLeft^[n] a = a₀ :: μ :: rest := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
  have hne : v ++ u ≠ [] := by
    intro h
    have hlen' : (v ++ u).length = 0 := by simp [h]
    simp only [List.length_append, List.length_cons] at hlen hlen'
    omega
  let w := (v ++ u).dropLast
  let a₀ := (v ++ u).getLast hne
  have hw : v ++ u = w ++ [a₀] := (List.dropLast_append_getLast hne).symm
  have h1 : rotLeft^[u.length] (u ++ μ :: v) = (μ :: w) ++ [a₀] := by
    rw [rotLeft_append, List.cons_append, hw, List.cons_append]
  have h2 : rotLeft^[(μ :: w).length] ((μ :: w) ++ [a₀]) = a₀ :: μ :: w := by
    rw [rotLeft_append]
    rfl
  refine ⟨(μ :: w).length + u.length, a₀, w, ?_⟩
  rw [Function.iterate_add_apply, h1, h2]

/-- The ordered slot list `(a₀, 0), (a₁, 1), …, (aᵣ₋₁, 1), (a₀, 1)` of a maximal-length
cyclic word with vertex list `a = [a₀, …, aᵣ₋₁]`. -/
def maxSlots {C : DGCat k} : List C.Obj → List (C.Obj × ℕ)
  | [] => []
  | a₀ :: rest => (a₀, 0) :: (rest ++ [a₀]).map (·, 1)

private theorem maxSlots_injective {C : DGCat k} : Function.Injective (maxSlots (C := C)) := by
  intro a b h
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [maxSlots] at h
  | cons x xs =>
    cases b with
    | nil => simp [maxSlots] at h
    | cons y ys =>
      simp only [maxSlots, List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, hmap⟩ := h
      have happ : xs ++ [x] = ys ++ [x] :=
        List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) hmap
      exact congrArg (x :: ·) (List.append_cancel_right happ)

private theorem projectSlots_congr {C : DGCat k} {P Q : List (C.Obj × ℕ) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ s, P s ↔ Q s) :
    projectSlots (C := C) P = projectSlots Q := by
  refine LinearMap.ext fun x => mem_of_tensors
    (LinearMap.eqLocus (projectSlots P) (projectSlots Q)) (fun w => ?_) x
  change projectSlots P (tensor C w) = projectSlots Q (tensor C w)
  by_cases hP : P w.slots
  · simp [hP, (h w.slots).1 hP]
  · simp [hP, mt (h w.slots).2 hP]

private theorem projectSlots_comp {C : DGCat k}
    (P Q : List (C.Obj × ℕ) → Prop) [DecidablePred P] [DecidablePred Q] :
    projectSlots (C := C) P ∘ₗ projectSlots Q = projectSlots (fun s => P s ∧ Q s) := by
  refine LinearMap.ext fun x => mem_of_tensors
    (LinearMap.eqLocus (projectSlots P ∘ₗ projectSlots Q) (projectSlots fun s => P s ∧ Q s))
    (fun w => ?_) x
  change projectSlots P (projectSlots Q (tensor C w)) =
    projectSlots (fun s => P s ∧ Q s) (tensor C w)
  by_cases hQ : Q w.slots <;> by_cases hP : P w.slots <;> simp [hP, hQ]

private theorem projectSlots_comp_eq {C : DGCat k}
    (P Q R : List (C.Obj × ℕ) → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ s, (P s ∧ Q s) ↔ R s) :
    projectSlots (C := C) P ∘ₗ projectSlots Q = projectSlots R :=
  (projectSlots_comp P Q).trans (projectSlots_congr h)

private theorem projectSlots_add_not {C : DGCat k}
    (P : List (C.Obj × ℕ) → Prop) [DecidablePred P] (x : Chains C) :
    projectSlots P x + projectSlots (fun s => ¬ P s) x = x := by
  refine mem_of_tensors
    (LinearMap.eqLocus (projectSlots P + projectSlots fun s => ¬ P s) LinearMap.id)
    (fun w => ?_) x
  change projectSlots P (tensor C w) + projectSlots (fun s => ¬ P s) (tensor C w) = tensor C w
  by_cases hP : P w.slots <;> simp [hP]

private theorem eq_zero_of_forall_projectSlots_eq_zero {C : DGCat k} [DecidableEq C.Obj]
    {x : Chains C} (hx : ∀ s : List (C.Obj × ℕ), projectSlots (· = s) x = 0) : x = 0 := by
  let e : (⨁ s : List (C.Obj × ℕ), slotComponent (C := C) s) ≃ₗ[k] Chains C :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) slotComponent_isInternal
  suffices h : e.symm x = 0 by
    simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e h
  refine DFinsupp.ext fun s => ?_
  apply Subtype.ext
  have hproj : projectSlots (· = s) (e (e.symm x)) = ((e.symm x) s : Chains C) := by
    have hsum : ∀ d : ⨁ s : List (C.Obj × ℕ), slotComponent (C := C) s,
        projectSlots (· = s) (e d) = (d s : Chains C) := by
      intro d
      induction d using DirectSum.induction_on with
      | zero => simp
      | of t y =>
        have he : e (DirectSum.of (fun s => slotComponent (C := C) s) t y) = (y : Chains C) :=
          DirectSum.coeLinearMap_of (fun s => slotComponent (C := C) s) t y
        rw [he, projectSlots_of_mem (· = s) y.property]
        by_cases hts : t = s
        · subst hts
          simp
        · rw [ite_eq_right hts, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hts)]
          rfl
      | add d₁ d₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    exact hsum (e.symm x)
  rw [LinearEquiv.apply_symm_apply, hx s] at hproj
  exact hproj.symm

private theorem tensor_eq_zero_of_coeff_zero {C : DGCat k} {a b : C.Obj}
    {g : Arrow C b a} (hg : g.val = 0) (p : Path C a b) :
    tensor C (cyclic C g p) = 0 := by
  have hsmul : g = g.smul (0 : k) := Arrow.ext rfl (by simp [Arrow.smul, hg])
  rw [hsmul, tensor_coeff_smul, zero_smul]

private theorem tensor_eq_zero_of_path_zero {C : DGCat k} {a b c e : C.Obj}
    (g : Arrow C e a) (p : Path C a b) {f : Arrow C b c} (hf : 0 < f.weight)
    (h0 : f.val = 0) (s : Path C c e) :
    tensor C (cyclic C g (p.append (.cons f hf s))) = 0 := by
  have hsmul : f = f.smul (0 : k) := Arrow.ext rfl (by simp [Arrow.smul, h0])
  have h := tensor_bar_smul C (0 : k) g p f hf s
  rw [zero_smul] at h
  change tensor C (barSlot C g p f hf s) = 0
  have hsub : (⟨f.smul (0 : k), hf⟩ : {u : Arrow C b c // 0 < u.weight}) = ⟨f, hf⟩ :=
    Subtype.ext hsmul.symm
  exact (congrArg (fun u : {u : Arrow C b c // 0 < u.weight} =>
    tensor C (barSlot C g p u.val u.property s)) hsub).symm.trans h

private theorem Path.weight_eq_length_iff {C : DGCat k} {a b : C.Obj} (p : Path C a b) :
    p.weight = p.length ↔ ∀ s ∈ p.slots, s.2 = 1 := by
  induction p with
  | nil => simp [Path.weight, Path.length, Path.slots]
  | cons f hf p ih =>
    have hle := p.length_le_weight
    simp only [Path.weight, Path.length, Path.slots, List.mem_cons, forall_eq_or_imp, ← ih]
    constructor
    · intro he
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      omega

private theorem Path.slots_eq_append_end {C : DGCat k} {a b : C.Obj} (p : Path C a b)
    (hlen : 0 < p.length) (hw : p.weight = p.length) :
    ∃ xs : List C.Obj, xs.length + 1 = p.length ∧ p.slots = (xs ++ [b]).map (·, 1) := by
  induction p with
  | nil => simp [Path.length] at hlen
  | @cons _ b' _ f hf p ih =>
    have hle := p.length_le_weight
    simp only [Path.weight, Path.length] at hw
    have hf1 : f.weight = 1 := by omega
    have hpw : p.weight = p.length := by omega
    cases p with
    | nil => exact ⟨[], rfl, by simp [Path.slots, hf1]⟩
    | cons f' hf' p' =>
      obtain ⟨xs, hxs, hslots⟩ := ih (Nat.zero_lt_succ _) hpw
      refine ⟨b' :: xs, ?_, ?_⟩
      · simp only [List.length_cons, Path.length] at hxs ⊢
        omega
      · simp only [Path.slots, hf1, List.cons_append, List.map_cons]
        exact congrArg ((b', 1) :: ·) hslots

private theorem Word.maximal_weights {C : DGCat k} {r : ℕ} {w : Word C}
    (hw : w.degree = (-(r : ℤ), (r : ℤ))) :
    w.2.path.length = r ∧ w.2.coeff.weight = 0 ∧ w.2.path.weight = r ∧
      ∀ s ∈ w.2.path.slots, s.2 = 1 := by
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only [Word.degree, OpenWord.hdeg, OpenWord.weight] at h1 h2
  have hlen : w.2.path.length = r := by omega
  have hle := w.2.path.length_le_weight
  have hc0 : w.2.coeff.weight = 0 := by omega
  have hpw : w.2.path.weight = r := by omega
  exact ⟨hlen, hc0, hpw, (Path.weight_eq_length_iff w.2.path).1 (hpw.trans hlen.symm)⟩

private theorem Word.maximal_slots_or_zero {L : DGCat k}
    (hoff : ∀ a b : L.Obj, a ≠ b → (L.Hom a b).deg 0 0 = ⊥)
    {r : ℕ} (hr : 0 < r) {w : Word L} (hw : w.degree = (-(r : ℤ), (r : ℤ))) :
    tensor L w = 0 ∨ ∃ a : List L.Obj, a.length = r ∧ w.slots = maxSlots a := by
  obtain ⟨hlen, hc0, hpw, _⟩ := Word.maximal_weights hw
  rcases w with ⟨a₀, ⟨b, g, p⟩⟩
  dsimp only at hlen hc0 hpw
  by_cases hab : b = a₀
  · subst b
    obtain ⟨xs, hxs, hslots⟩ := Path.slots_eq_append_end p (hlen ▸ hr) (hpw.trans hlen.symm)
    right
    refine ⟨a₀ :: xs, by simp [hxs, hlen], ?_⟩
    simp [Word.slots, hc0, hslots, maxSlots]
  · left
    have hval := g.homogeneous
    rw [hc0, Nat.cast_zero, hoff b a₀ hab, Submodule.mem_bot] at hval
    exact tensor_eq_zero_of_coeff_zero hval p

private theorem eq_zero_of_forall_maxSlots_eq_zero {L : DGCat k} [DecidableEq L.Obj]
    (hoff : ∀ a b : L.Obj, a ≠ b → (L.Hom a b).deg 0 0 = ⊥)
    {r : ℕ} (hr : 0 < r) {x : Chains L} (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ))
    (hmax : ∀ a : List L.Obj, a.length = r → projectSlots (· = maxSlots a) x = 0) : x = 0 := by
  refine eq_zero_of_forall_projectSlots_eq_zero fun s => ?_
  by_cases hs : ∃ a : List L.Obj, a.length = r ∧ s = maxSlots a
  · obtain ⟨a, ha, rfl⟩ := hs
    exact hmax a ha
  · refine degree_le (S := LinearMap.ker (projectSlots (· = s))) (fun w hw => ?_) hx
    change projectSlots (· = s) (tensor L w) = 0
    rcases Word.maximal_slots_or_zero hoff hr hw with hz | ⟨a, ha, hslots⟩
    · rw [hz, map_zero]
    · rw [projectSlots_tensor, ite_eq_right]
      intro he
      exact hs ⟨a, ha, he.symm.trans hslots⟩

/-! ### Base case: vanishing degree-1 morphisms -/

/-- If a `DGCat k` has no degree-1 morphisms, then every positive maximal-length chain space
vanishes, so the differential is trivially injective on `δ = 0, h < 0`. -/
theorem maximal_boundary_injective_of_deg_one_eq_bot {L : DGCat k}
    (hdeg : ∀ a b : L.Obj, (L.Hom a b).deg 0 1 = ⊥) :
    ∀ h q : ℤ, h + q = 0 → h < 0 → ∀ x ∈ degree L h q, boundary L x = 0 → x = 0 := by
  intro h q hδ hh x hx _
  have hbot : degree L h q = ⊥ := eq_bot_iff.2 <| degree_le fun w hw => by
    rw [Submodule.mem_bot]
    have hq_eq : h = -(q.toNat : ℤ) ∧ q = (q.toNat : ℤ) := by omega
    rw [hq_eq.1, hq_eq.2] at hw
    obtain ⟨hlen, _, _, hones⟩ := Word.maximal_weights hw
    rcases w with ⟨a, ⟨b, g, p⟩⟩
    dsimp only at hlen hones
    cases p with
    | nil =>
      simp only [Path.length] at hlen
      omega
    | @cons _ b' _ f hf p' =>
      have hf1 : f.weight = 1 := hones (b', f.weight) (by simp [Path.slots])
      have hval := f.homogeneous
      rw [hf1, Nat.cast_one, hdeg _ _, Submodule.mem_bot] at hval
      exact tensor_eq_zero_of_path_zero g (.nil a) hf hval p'
  rwa [hbot, Submodule.mem_bot] at hx

/-! ### Step 1: quotient retraction and support on strings visiting `μ` -/

section Step1

variable {L Q : DGCat k} (S : DeletionStep L Q)

private def quotPre (q : Q.Obj) : L.Obj := by
  classical
  exact if h : ∃ u : L.Obj, u ≠ S.obj ∧ S.quot.obj u = q then Classical.choose h else S.obj

private theorem quotPre_quot {u : L.Obj} (hu : u ≠ S.obj) :
    quotPre S (S.quot.obj u) = u := by
  classical
  have h : ∃ v : L.Obj, v ≠ S.obj ∧ S.quot.obj v = S.quot.obj u := ⟨u, hu, rfl⟩
  simp only [quotPre, dite_eq_left h]
  exact S.quot_obj_inj _ u (Classical.choose_spec h).1 hu (Classical.choose_spec h).2

private theorem quot_quotPre {q : Q.Obj} (hq : ∃ u : L.Obj, u ≠ S.obj ∧ S.quot.obj u = q) :
    S.quot.obj (quotPre S q) = q := by
  classical
  simp only [quotPre, dite_eq_left hq]
  exact (Classical.choose_spec hq).2

private def invHomLow (u v : L.Obj) (m : ℕ) (hm : m ≤ 1) :
    (Q.Hom (S.quot.obj u) (S.quot.obj v)).V →ₗ[k] (L.Hom u v).deg 0 m := by
  classical
  exact if h : u ≠ S.obj ∧ v ≠ S.obj then
    Classical.choose <|
      (((S.quot.map u v).f.comp ((L.Hom u v).deg 0 m).subtype).exists_leftInverse_of_injective <|
        LinearMap.ker_eq_bot.2 fun x y hxy => Subtype.ext <| sub_eq_zero.1 <|
          S.quot_inj_low u v h.1 h.2 m hm (x.val - y.val) (sub_mem x.property y.property) <| by
            simpa only [LinearMap.comp_apply, Submodule.subtype_apply, map_sub, sub_eq_zero]
              using hxy)
  else 0

private theorem invHomLow_map {u v : L.Obj} (hu : u ≠ S.obj) (hv : v ≠ S.obj)
    (m : ℕ) (hm : m ≤ 1) (x : (L.Hom u v).deg 0 m) :
    invHomLow S u v m hm ((S.quot.map u v).f x.val) = x := by
  classical
  have h : u ≠ S.obj ∧ v ≠ S.obj := ⟨hu, hv⟩
  simp only [invHomLow, dite_eq_left h]
  have hspec := Classical.choose_spec <|
    (((S.quot.map u v).f.comp ((L.Hom u v).deg 0 m).subtype).exists_leftInverse_of_injective <|
      LinearMap.ker_eq_bot.2 fun x y hxy => Subtype.ext <| sub_eq_zero.1 <|
        S.quot_inj_low u v h.1 h.2 m hm (x.val - y.val) (sub_mem x.property y.property) <| by
          simpa only [LinearMap.comp_apply, Submodule.subtype_apply, map_sub, sub_eq_zero]
            using hxy)
  exact LinearMap.congr_fun hspec x

private def homCast {Q : DGCat k} {a₁ a₂ b₁ b₂ : Q.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (Q.Hom a₁ b₁).V →ₗ[k] (Q.Hom a₂ b₂).V := by
  subst ha hb
  exact LinearMap.id

private def pullHomLow (q₁ q₂ : Q.Obj) (m : ℕ) (hm : m ≤ 1) :
    (Q.Hom q₁ q₂).V →ₗ[k] (L.Hom (quotPre S q₁) (quotPre S q₂)).deg 0 m := by
  classical
  exact if h : (∃ u, u ≠ S.obj ∧ S.quot.obj u = q₁) ∧ (∃ v, v ≠ S.obj ∧ S.quot.obj v = q₂) then
    (invHomLow S (quotPre S q₁) (quotPre S q₂) m hm).comp
      (homCast (quot_quotPre S h.1).symm (quot_quotPre S h.2).symm)
  else 0

private def liftArrowLow {q₁ q₂ : Q.Obj} (m : ℕ) (hm : m ≤ 1) (h : Arrow Q q₁ q₂) :
    Arrow L (quotPre S q₁) (quotPre S q₂) :=
  ⟨m, (pullHomLow S q₁ q₂ m hm h.val).val, (pullHomLow S q₁ q₂ m hm h.val).property⟩

private theorem liftArrowLow_add {q₁ q₂ : Q.Obj} (m : ℕ) (hm : m ≤ 1)
    (f g : Arrow Q q₁ q₂) (hq : f.weight = g.weight) :
    liftArrowLow S m hm (f.add g hq) =
      (liftArrowLow S m hm f).add (liftArrowLow S m hm g) rfl :=
  Arrow.ext rfl (by simp [liftArrowLow, Arrow.add, map_add])

private theorem liftArrowLow_smul {q₁ q₂ : Q.Obj} (m : ℕ) (hm : m ≤ 1)
    (r : k) (f : Arrow Q q₁ q₂) :
    liftArrowLow S m hm (f.smul r) = (liftArrowLow S m hm f).smul r :=
  Arrow.ext rfl (by simp [liftArrowLow, Arrow.smul, map_smul])

private def liftPathOne : {q₁ q₂ : Q.Obj} → Path Q q₁ q₂ → Path L (quotPre S q₁) (quotPre S q₂)
  | _, _, .nil q => .nil (quotPre S q)
  | _, _, .cons f _ p => .cons (liftArrowLow S 1 le_rfl f) (Nat.zero_lt_succ 0) (liftPathOne p)

private theorem liftPathOne_append {q₁ q₂ q₃ : Q.Obj} (p : Path Q q₁ q₂) (s : Path Q q₂ q₃) :
    liftPathOne S (p.append s) = (liftPathOne S p).append (liftPathOne S s) := by
  induction p with
  | nil => rfl
  | cons f hf p ih => simp only [Path.append, liftPathOne, ih]

private def lowKeep (slots : List (Q.Obj × ℕ)) : Prop :=
  match slots with
  | [] => False
  | (q₀, w₀) :: tail =>
      (∃ u, u ≠ S.obj ∧ S.quot.obj u = q₀) ∧ w₀ = 0 ∧
        ∀ p ∈ tail, (∃ u, u ≠ S.obj ∧ S.quot.obj u = p.1) ∧ p.2 = 1

private def unmapRaw : Raw Q →ₗ[k] Chains L := by
  classical
  exact Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains L) <|
    if lowKeep S w.slots then
      tensor L (cyclic L (liftArrowLow S 0 (Nat.zero_le 1) w.2.coeff) (liftPathOne S w.2.path))
    else 0

private theorem unmapRaw_relation {x : Raw Q} (hx : Relation Q x) : unmapRaw S x = 0 := by
  classical
  cases hx with
  | coeff_add f g hq p =>
    simp only [unmapRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
    have hs1 : (cyclic Q (f.add g hq) p).slots = (cyclic Q f p).slots := rfl
    have hs2 : (cyclic Q g p).slots = (cyclic Q f p).slots := by
      simp [cyclic, Word.slots, hq]
    rw [hs1, hs2]
    split_ifs
    · dsimp only [cyclic]
      rw [liftArrowLow_add]
      exact sub_eq_zero.2 (tensor_coeff_add L (liftArrowLow S 0 (Nat.zero_le 1) f)
        (liftArrowLow S 0 (Nat.zero_le 1) g) rfl (liftPathOne S p))
    · simp
  | coeff_smul r f p =>
    simp only [unmapRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
    have hs : (cyclic Q (f.smul r) p).slots = (cyclic Q f p).slots := rfl
    rw [hs]
    split_ifs
    · dsimp only [cyclic]
      rw [liftArrowLow_smul]
      exact sub_eq_zero.2 (tensor_coeff_smul L r _ _)
    · simp
  | bar_add g p f f' hq hf hf' s =>
    simp only [unmapRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
    have hs1 : (barSlot Q g p (f.add f' hq) hf s).slots = (barSlot Q g p f hf s).slots := by
      simp [barSlot, cyclic, Word.slots, Path.slots, Arrow.add]
    have hs2 : (barSlot Q g p f' hf' s).slots = (barSlot Q g p f hf s).slots := by
      simp [barSlot, cyclic, Word.slots, Path.slots, hq]
    rw [hs1, hs2]
    split_ifs
    · dsimp only [barSlot, cyclic]
      simp only [liftPathOne_append, liftPathOne, liftArrowLow_add]
      exact sub_eq_zero.2 (tensor_bar_add L (liftArrowLow S 0 (Nat.zero_le 1) g)
        (liftPathOne S p) (liftArrowLow S 1 le_rfl f) (liftArrowLow S 1 le_rfl f')
        rfl (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) (liftPathOne S s))
    · simp
  | bar_smul r g p f hf s =>
    simp only [unmapRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
    have hs : (barSlot Q g p (f.smul r) hf s).slots = (barSlot Q g p f hf s).slots := by
      simp [barSlot, cyclic, Word.slots, Path.slots, Arrow.smul]
    rw [hs]
    split_ifs
    · dsimp only [barSlot, cyclic]
      simp only [liftPathOne_append, liftPathOne, liftArrowLow_smul]
      exact sub_eq_zero.2 (tensor_bar_smul L r (liftArrowLow S 0 (Nat.zero_le 1) g)
        (liftPathOne S p) (liftArrowLow S 1 le_rfl f) (Nat.zero_lt_succ 0) (liftPathOne S s))
    · simp

private def unmapLow : Chains Q →ₗ[k] Chains L :=
  lift Q (unmapRaw S) (fun _ hx => unmapRaw_relation S hx)

private theorem pullHomLow_map_val {u v : L.Obj} (hu : u ≠ S.obj) (hv : v ≠ S.obj)
    (m : ℕ) (hm : m ≤ 1) (x : (L.Hom u v).deg 0 m) :
    HEq (pullHomLow S (S.quot.obj u) (S.quot.obj v) m hm ((S.quot.map u v).f x.val)).val x.val := by
  classical
  have hpre : (∃ a, a ≠ S.obj ∧ S.quot.obj a = S.quot.obj u) ∧
      (∃ b, b ≠ S.obj ∧ S.quot.obj b = S.quot.obj v) := ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  have heu : quotPre S (S.quot.obj u) = u := quotPre_quot S hu
  have hev : quotPre S (S.quot.obj v) = v := quotPre_quot S hv
  unfold pullHomLow
  rw [dite_eq_left hpre]
  dsimp only [LinearMap.comp_apply]
  have hcast : ∀ {u' v' : L.Obj} (h₁ : u' = u) (h₂ : v' = v)
      (hq₁ : S.quot.obj u = S.quot.obj u') (hq₂ : S.quot.obj v = S.quot.obj v'),
      HEq (invHomLow S u' v' m hm (homCast hq₁ hq₂ ((S.quot.map u v).f x.val))).val x.val := by
    intro u' v' h₁ h₂ hq₁ hq₂
    subst h₁ h₂
    simpa only [homCast, LinearMap.id_apply, invHomLow_map S hu hv m hm x] using HEq.rfl
  exact hcast heu hev _ _

private theorem liftArrowLow_map_eq {u v : L.Obj} (hu : u ≠ S.obj) (hv : v ≠ S.obj)
    (m : ℕ) (hm : m ≤ 1) (f : Arrow L u v) (hfw : f.weight = m) :
    HEq (liftArrowLow S m hm (f.map S.quot)) f := by
  have heu : quotPre S (S.quot.obj u) = u := quotPre_quot S hu
  have hev : quotPre S (S.quot.obj v) = v := quotPre_quot S hv
  have hval := pullHomLow_map_val S hu hv m hm ⟨f.val, hfw ▸ f.homogeneous⟩
  cases hfw
  have hval' : HEq (liftArrowLow S f.weight hm (f.map S.quot)).val f.val := hval
  have hlw : (liftArrowLow S f.weight hm (f.map S.quot)).weight = f.weight := rfl
  generalize liftArrowLow S f.weight hm (f.map S.quot) = lhs at hval' hlw ⊢
  rcases lhs with ⟨lw, lval, lhom⟩
  rcases f with ⟨fw, fval, fhom⟩
  dsimp only at hval' hlw
  revert lval lhom hval'
  rw [heu, hev, hlw]
  intro lval lhom hval'
  cases eq_of_heq hval'
  rfl

private theorem path_end_ne_of_slots {a b : L.Obj} (p : Path L a b)
    (ha : a ≠ S.obj) (hp : ∀ s ∈ p.slots, s.1 ≠ S.obj) : b ≠ S.obj := by
  induction p with
  | nil => exact ha
  | @cons _ b' _ f hf p ih =>
    exact ih (hp (b', f.weight) (by simp [Path.slots]))
      (fun s hs => hp s (List.mem_cons_of_mem _ hs))

private theorem liftPathOne_map_eq {a b : L.Obj} (p : Path L a b)
    (ha : a ≠ S.obj) (hp : ∀ s ∈ p.slots, s.1 ≠ S.obj ∧ s.2 = 1) :
    HEq (liftPathOne S (p.map S.quot)) p := by
  induction p with
  | nil a =>
    have hea : quotPre S (S.quot.obj a) = a := quotPre_quot S ha
    change HEq (Path.nil (quotPre S (S.quot.obj a))) (Path.nil a)
    rw [hea]
  | @cons a₁ b' c₁ f hf p ih =>
    have hb : b' ≠ S.obj := (hp (b', f.weight) (by simp [Path.slots])).1
    have hfw : f.weight = 1 := (hp (b', f.weight) (by simp [Path.slots])).2
    have htail : ∀ s ∈ p.slots, s.1 ≠ S.obj ∧ s.2 = 1 := fun s hs =>
      hp s (List.mem_cons_of_mem _ hs)
    have h1 := liftArrowLow_map_eq S ha hb 1 le_rfl f hfw
    have h2 := ih hb htail
    have hea := quotPre_quot S ha
    have heb := quotPre_quot S hb
    have hc : c₁ ≠ S.obj := path_end_ne_of_slots S p hb (fun s hs => (htail s hs).1)
    have hec := quotPre_quot S hc
    have hcons : ∀ {a' b₂ c' : L.Obj} (ha' : a' = a₁) (hb' : b₂ = b') (hc' : c' = c₁)
        (f' : Arrow L a' b₂) (hf' : 0 < f'.weight) (p' : Path L b₂ c'),
        HEq f' f → HEq p' p → HEq (Path.cons f' hf' p') (Path.cons f hf p) := by
      intro a' b₂ c' ha' hb' hc' f' hf' p' h1' h2'
      subst ha' hb' hc'
      cases eq_of_heq h1'
      cases eq_of_heq h2'
      rfl
    exact hcons hea heb hec _ _ _ h1 h2

private theorem mapChains_path_eq_zero_of_visit {a u b : L.Obj} (g : Arrow L b a)
    (pre : Path L a u) (q : Path L u b)
    (hq1 : ∀ t ∈ q.slots, t.2 = 1) (hq : ∃ t ∈ q.slots, t.1 = S.obj) :
    tensor Q (cyclic Q (g.map S.quot) ((pre.map S.quot).append (q.map S.quot))) = 0 := by
  induction q with
  | nil => simp [Path.slots] at hq
  | @cons _ b' _ f hf q ih =>
    simp only [Path.slots, List.mem_cons] at hq
    rcases hq with ⟨t, rfl | ht, hto⟩
    · dsimp only at hto
      subst hto
      have hfw : f.weight = 1 := hq1 (S.obj, f.weight) (by simp [Path.slots])
      exact tensor_eq_zero_of_path_zero (g.map S.quot) (pre.map S.quot) hf
        (S.quot_kill_target _ f.weight (by omega) f.val f.homogeneous) (q.map S.quot)
    · have hstep := ih g (pre.append (.cons f hf (.nil _)))
        (fun t' ht' => hq1 t' (List.mem_cons_of_mem _ ht')) ⟨t, ht, hto⟩
      simpa only [Path.map_append, Path.map, Path.append_assoc, Path.append] using hstep

private theorem mapChains_tensor_eq_zero_of_visit {w : Word L}
    (h0 : w.2.coeff.weight = 0) (h1 : ∀ s ∈ w.2.path.slots, s.2 = 1)
    (hvisit : ∃ s ∈ w.slots, s.1 = S.obj) :
    mapChains S.quot (tensor L w) = 0 := by
  rw [mapChains_tensor]
  rcases w with ⟨a, ⟨b, g, p⟩⟩
  dsimp only at h0 h1
  simp only [Word.slots, List.mem_cons] at hvisit
  rcases hvisit with ⟨s, rfl | hs, hso⟩
  · dsimp only at hso
    subst hso
    refine tensor_eq_zero_of_coeff_zero ?_ (p.map S.quot)
    exact S.quot_kill_target b g.weight (by omega) g.val g.homogeneous
  · exact mapChains_path_eq_zero_of_visit S g (.nil a) p h1 ⟨s, hs, hso⟩

private theorem unmapLow_mapChains_tensor
    [DecidablePred (fun slots : List (L.Obj × ℕ) => ∀ p ∈ slots, p.1 ≠ S.obj)]
    (w : Word L) (h0 : w.2.coeff.weight = 0) (h1 : ∀ s ∈ w.2.path.slots, s.2 = 1) :
    unmapLow S (mapChains S.quot (tensor L w)) =
      projectSlots (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) (tensor L w) := by
  classical
  rcases w with ⟨a, ⟨b, g, p⟩⟩
  dsimp only at h0 h1
  rw [projectSlots_tensor]
  by_cases havoid : ∀ s ∈ Word.slots (⟨a, ⟨b, g, p⟩⟩ : Word L), s.1 ≠ S.obj
  · rw [ite_eq_left havoid, mapChains_tensor]
    have ha : a ≠ S.obj := havoid (a, g.weight) (by simp [Word.slots])
    have hp_ne : ∀ s ∈ p.slots, s.1 ≠ S.obj := fun s hs =>
      havoid s (List.mem_cons_of_mem _ hs)
    have hb : b ≠ S.obj := path_end_ne_of_slots S p ha hp_ne
    have hkeep : lowKeep S (Word.slots (Word.map S.quot (⟨a, ⟨b, g, p⟩⟩ : Word L))) := by
      have hps : ∀ {u v : L.Obj} (q : Path L u v),
          (q.map S.quot).slots = q.slots.map (fun t => (S.quot.obj t.1, t.2)) := by
        intro u v q
        induction q with
        | nil => rfl
        | cons f hf q ih => simp [Path.map, Path.slots, ih]
      change lowKeep S ((S.quot.obj a, g.weight) :: (p.map S.quot).slots)
      rw [hps]
      refine ⟨⟨a, ha, rfl⟩, h0, ?_⟩
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact ⟨⟨s.1, hp_ne s hs, rfl⟩, h1 s hs⟩
    change unmapRaw S (Finsupp.single (Word.map S.quot (⟨a, ⟨b, g, p⟩⟩ : Word L)) 1) = _
    simp only [unmapRaw, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
      ite_eq_left hkeep]
    congr 1
    have hge := liftArrowLow_map_eq S hb ha 0 (Nat.zero_le 1) g h0
    have hpe := liftPathOne_map_eq S p ha (fun s hs => ⟨hp_ne s hs, h1 s hs⟩)
    have hea := quotPre_quot S ha
    have heb := quotPre_quot S hb
    have hword : ∀ {a' b' : L.Obj} (ha' : a' = a) (hb' : b' = b)
        (g' : Arrow L b' a') (p' : Path L a' b'),
        HEq g' g → HEq p' p →
        (⟨a', ⟨b', g', p'⟩⟩ : Word L) = ⟨a, ⟨b, g, p⟩⟩ := by
      intro a' b' ha' hb' g' p' h1' h2'
      subst ha' hb'
      cases eq_of_heq h1'
      cases eq_of_heq h2'
      rfl
    exact hword hea heb _ _ hge hpe
  · rw [ite_eq_right havoid]
    push Not at havoid
    rw [mapChains_tensor_eq_zero_of_visit S h0 h1 havoid, map_zero]

/-- Step 1 of `U14.md`: a maximal-length cycle that maps to zero in the quotient `Q` has
vanishing projection on every slot string avoiding `S.obj`. -/
theorem DeletionStep.projectSlots_avoid_eq_zero
    [DecidablePred (fun slots : List (L.Obj × ℕ) => ∀ p ∈ slots, p.1 ≠ S.obj)]
    {r : ℕ} {x : Chains L}
    (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ)) (hmap : mapChains S.quot x = 0) :
    projectSlots (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) x = 0 := by
  have heq : unmapLow S (mapChains S.quot x) =
      projectSlots (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) x := by
    refine degree_le (S := LinearMap.eqLocus ((unmapLow S).comp (mapChains S.quot))
      (projectSlots fun slots => ∀ p ∈ slots, p.1 ≠ S.obj)) (fun w hw => ?_) hx
    obtain ⟨_, h0, _, h1⟩ := Word.maximal_weights hw
    exact unmapLow_mapChains_tensor S w h0 h1
  rw [← heq, hmap, map_zero]

private theorem DeletionStep.maximal_length_one_eq_zero {x : Chains L}
    (hx : x ∈ degree L (-1) 1) (hmap : mapChains S.quot x = 0) : x = 0 := by
  classical
  refine eq_zero_of_forall_maxSlots_eq_zero S.deg_zero_off_diag (r := 1) (by omega) hx
    fun a ha => ?_
  cases a with
  | nil => simp at ha
  | cons a₀ rest =>
    cases rest with
    | cons _ _ => simp at ha
    | nil =>
      by_cases hμ : a₀ = S.obj
      · subst hμ
        refine degree_le (S := LinearMap.ker (projectSlots (· = maxSlots [S.obj])))
          (fun w hw => ?_) hx
        change projectSlots (· = maxSlots [S.obj]) (tensor L w) = 0
        rw [projectSlots_tensor]
        split_ifs with hslots
        · rcases w with ⟨u, ⟨v, g, p⟩⟩
          cases p with
          | nil => simp [Word.slots, Path.slots, maxSlots] at hslots
          | cons f hf p' =>
            cases p' with
            | cons _ _ _ => simp [Word.slots, Path.slots, maxSlots] at hslots
            | nil =>
              simp only [Word.slots, Path.slots, maxSlots, List.nil_append, List.map_cons,
                List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hslots
              obtain ⟨⟨rfl, _⟩, rfl, hf1⟩ := hslots
              have hval := f.homogeneous
              rw [hf1, Nat.cast_one, S.deg_one_self, Submodule.mem_bot] at hval
              exact tensor_eq_zero_of_path_zero g (.nil _) hf hval (.nil _)
        · rfl
      · have havoid : ∀ p ∈ maxSlots (C := L) [a₀], p.1 ≠ S.obj := by
          simp [maxSlots, hμ]
        have hcomp : projectSlots (· = maxSlots [a₀]) x =
            projectSlots (· = maxSlots [a₀])
              (projectSlots (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) x) :=
          (LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = maxSlots [a₀])
            (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) (· = maxSlots [a₀])
            (fun s => ⟨And.left, fun he => ⟨he, he ▸ havoid⟩⟩)) x).symm
        rw [hcomp, S.projectSlots_avoid_eq_zero (r := 1) hx hmap, map_zero]

end Step1

/-! ### Step 2: weight-`(1, …, 1)` endpoint faces and cyclic rotation invariance -/

section Step2

private def unfirstRaw (C : DGCat k) : Raw C →ₗ[k] Chains C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains C) <|
    if hg : 0 < w.2.coeff.weight then
      tensor C (cyclic C (identityArrow C w.2.endObj) (.cons w.2.coeff hg w.2.path))
    else 0

private theorem unfirstRaw_relation (C : DGCat k) {x : Raw C} (hx : Relation C x) :
    unfirstRaw C x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simp only [unfirstRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic, Arrow.add]
    by_cases hf : 0 < f.weight
    · have hg : 0 < g.weight := hq ▸ hf
      simp only [dite_eq_left hf, dite_eq_left hg]
      exact sub_eq_zero.2 (tensor_bar_add C (identityArrow C _) (.nil _) f g hq hf hg p)
    · have hg : ¬ 0 < g.weight := hq ▸ hf
      simp [hf, hg]
  | coeff_smul r f p =>
    simp only [unfirstRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic, Arrow.smul]
    by_cases hf : 0 < f.weight
    · simp only [dite_eq_left hf]
      exact sub_eq_zero.2 (tensor_bar_smul C r (identityArrow C _) (.nil _) f hf p)
    · simp [hf]
  | bar_add g p f f' hq hf hf' s =>
    simp only [unfirstRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    by_cases hg : 0 < g.weight
    · simp only [dite_eq_left hg]
      exact sub_eq_zero.2
        (tensor_bar_add C (identityArrow C _) (.cons g hg p) f f' hq hf hf' s)
    · simp [hg]
  | bar_smul r g p f hf s =>
    simp only [unfirstRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    by_cases hg : 0 < g.weight
    · simp only [dite_eq_left hg]
      exact sub_eq_zero.2 (tensor_bar_smul C r (identityArrow C _) (.cons g hg p) f hf s)
    · simp [hg]

private def unfirst (C : DGCat k) : Chains C →ₗ[k] Chains C :=
  lift C (unfirstRaw C) (fun _ hx => unfirstRaw_relation C hx)

private theorem unfirst_tensor_pos {C : DGCat k} {a b : C.Obj} (g : Arrow C b a)
    (hg : 0 < g.weight) (p : Path C a b) :
    unfirst C (tensor C (cyclic C g p)) =
      tensor C (cyclic C (identityArrow C b) (.cons g hg p)) := by
  change unfirstRaw C (Finsupp.single (cyclic C g p) 1) = _
  simp [unfirstRaw, cyclic, dite_eq_left hg]

private def unlastRaw (C : DGCat k) : Raw C →ₗ[k] Chains C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains C) <|
    if hg : 0 < w.2.coeff.weight then
      tensor C (cyclic C (identityArrow C w.1) (w.2.path.append (.cons w.2.coeff hg (.nil w.1))))
    else 0

private theorem unlastRaw_relation (C : DGCat k) {x : Raw C} (hx : Relation C x) :
    unlastRaw C x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simp only [unlastRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic, Arrow.add]
    by_cases hf : 0 < f.weight
    · have hg : 0 < g.weight := hq ▸ hf
      simp only [dite_eq_left hf, dite_eq_left hg]
      exact sub_eq_zero.2 (tensor_bar_add C (identityArrow C _) p f g hq hf hg (.nil _))
    · have hg : ¬ 0 < g.weight := hq ▸ hf
      simp [hf, hg]
  | coeff_smul r f p =>
    simp only [unlastRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic, Arrow.smul]
    by_cases hf : 0 < f.weight
    · simp only [dite_eq_left hf]
      exact sub_eq_zero.2 (tensor_bar_smul C r (identityArrow C _) p f hf (.nil _))
    · simp [hf]
  | bar_add g p f f' hq hf hf' s =>
    simp only [unlastRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    by_cases hg : 0 < g.weight
    · simp only [dite_eq_left hg, Path.append_assoc, Path.append]
      exact sub_eq_zero.2
        (tensor_bar_add C (identityArrow C _) p f f' hq hf hf' (s.append (.cons g hg (.nil _))))
    · simp [hg]
  | bar_smul r g p f hf s =>
    simp only [unlastRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    by_cases hg : 0 < g.weight
    · simp only [dite_eq_left hg, Path.append_assoc, Path.append]
      exact sub_eq_zero.2
        (tensor_bar_smul C r (identityArrow C _) p f hf (s.append (.cons g hg (.nil _))))
    · simp [hg]

private def unlast (C : DGCat k) : Chains C →ₗ[k] Chains C :=
  lift C (unlastRaw C) (fun _ hx => unlastRaw_relation C hx)

private theorem unlast_tensor_pos {C : DGCat k} {a b : C.Obj} (g : Arrow C b a)
    (hg : 0 < g.weight) (p : Path C a b) :
    unlast C (tensor C (cyclic C g p)) =
      tensor C (cyclic C (identityArrow C a) (p.append (.cons g hg (.nil a)))) := by
  change unlastRaw C (Finsupp.single (cyclic C g p) 1) = _
  simp [unlastRaw, cyclic, dite_eq_left hg]

private theorem Path.exists_append_last {C : DGCat k} {a b : C.Obj} (p : Path C a b)
    (hlen : 0 < p.length) :
    ∃ (c : C.Obj) (init : Path C a c) (last : Arrow C c b) (hl : 0 < last.weight),
      p = init.append (.cons last hl (.nil b)) := by
  induction p with
  | nil => simp [Path.length] at hlen
  | cons f hf p ih =>
    cases p with
    | nil => exact ⟨_, .nil _, f, hf, rfl⟩
    | cons f' hf' p' =>
      obtain ⟨c, init, last, hl, he⟩ := ih (Nat.zero_lt_succ _)
      exact ⟨c, .cons f hf init, last, hl, by simp [Path.append, he]⟩

private theorem projectSlots_allOnes_tailEval {C : DGCat k}
    [DecidablePred (fun slots : List (C.Obj × ℕ) => ∀ t ∈ slots, t.2 = 1)]
    {a b e d : C.Obj} (g : Arrow C d a) (hg : g.weight = 0)
    (pre : Path C a b) (hpre : ∀ t ∈ pre.slots, t.2 = 1)
    (s : Path C b e) (hs : ∀ t ∈ s.slots, t.2 = 1)
    (f : Arrow C e d) (hf : f.weight = 1) :
    projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1)
        (tailEval g pre (s.append (.cons f (by omega) (.nil d)))) =
      ((-1 : k) ^ s.length) • tensor C (cyclic C (f.comp g) (pre.append s)) := by
  induction s with
  | nil =>
    simp only [Path.append, tailEval_cons, tailEval_nil, sub_zero, headTensor, OpenWord.contract,
      evalPrefix_single, Path.length, pow_zero, one_smul, projectSlots_tensor, Path.append_nil]
    rw [ite_eq_left]
    intro t ht
    simp only [Word.slots, cyclic, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [hf, hg]
    · exact hpre t ht
  | @cons _ b' _ u hu s ih =>
    have hu1 : u.weight = 1 := hs (b', u.weight) (by simp [Path.slots])
    have hs' : ∀ t ∈ s.slots, t.2 = 1 := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    have hpre' : ∀ t ∈ (pre.append (.cons u hu (.nil _))).slots, t.2 = 1 := by
      intro t ht
      simp only [Path.slots_append, Path.slots, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with ht | rfl
      · exact hpre t ht
      · exact hu1
    have hhead : projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1)
        (headTensor g pre u hu (s.append (.cons f (by omega) (.nil d)))) = 0 := by
      cases hs_eq : s.append (.cons f (by omega) (.nil d)) with
      | nil =>
        exfalso
        have h := congrArg Path.length hs_eq
        simp [Path.length] at h
      | cons v hv t =>
        simp only [headTensor, OpenWord.contract, evalPrefix_single, projectSlots_tensor]
        rw [ite_eq_right]
        intro hall
        have h := hall (a, g.weight) (by simp [Word.slots, cyclic])
        omega
    simp only [Path.append, tailEval_cons, map_sub, hhead, zero_sub]
    rw [ih (pre.append (.cons u hu (.nil _))) hpre' hs' f hf]
    simp only [Path.length, pow_succ, mul_neg_one, neg_smul, Path.append_assoc, Path.append]

private theorem projectSlots_allOnes_boundary {C : DGCat k}
    [DecidablePred (fun slots : List (C.Obj × ℕ) => ∀ t ∈ slots, t.2 = 1)]
    {a b c e : C.Obj} (g : Arrow C b a) (hg : g.weight = 0)
    (f₁ : Arrow C a c) (hf₁ : 0 < f₁.weight) (p_tail : Path C c b)
    (p_init : Path C a e) (f_last : Arrow C e b) (hf_last : 0 < f_last.weight)
    (heq : Path.cons f₁ hf₁ p_tail = p_init.append (.cons f_last hf_last (.nil b)))
    (hones : ∀ t ∈ (Path.cons f₁ hf₁ p_tail).slots, t.2 = 1) :
    projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1)
        (boundary C (tensor C (cyclic C g (.cons f₁ hf₁ p_tail)))) =
      tensor C (cyclic C (g.comp f₁) p_tail) +
        ((-1 : k) ^ (Path.cons f₁ hf₁ p_tail).length) •
          tensor C (cyclic C (f_last.comp g) p_init) := by
  have hf₁1 : f₁.weight = 1 := hones (c, f₁.weight) (by simp [Path.slots])
  have htail1 : ∀ t ∈ p_tail.slots, t.2 = 1 := fun t ht => hones t (List.mem_cons_of_mem _ ht)
  have hones' : ∀ t ∈ (p_init.append (.cons f_last hf_last (.nil b))).slots, t.2 = 1 :=
    heq ▸ hones
  have hinit1 : ∀ t ∈ p_init.slots, t.2 = 1 := fun t ht =>
    hones' t (by simp [Path.slots_append, ht])
  have hlast1 : f_last.weight = 1 :=
    hones' (b, f_last.weight) (by simp [Path.slots_append, Path.slots])
  rw [boundary_tensor, boundaryEval_eq, map_sub]
  have hfirst : projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1)
      (firstEval (cyclic C g (.cons f₁ hf₁ p_tail))) =
      tensor C (cyclic C (g.comp f₁) p_tail) := by
    change projectSlots _ (tensor C (cyclic C (g.comp f₁) p_tail)) = _
    rw [projectSlots_tensor, ite_eq_left]
    intro t ht
    simp only [Word.slots, cyclic, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [hg, hf₁1]
    · exact htail1 t ht
  have htail : projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1)
      (tailEval g (.nil a) (.cons f₁ hf₁ p_tail)) =
      ((-1 : k) ^ p_init.length) • tensor C (cyclic C (f_last.comp g) p_init) := by
    rw [heq]
    simpa [Path.append] using projectSlots_allOnes_tailEval g hg (.nil a) (by simp [Path.slots])
      p_init hinit1 f_last hlast1
  have hlen : (Path.cons f₁ hf₁ p_tail).length = p_init.length + 1 := by
    rw [heq, Path.length_append]
    rfl
  rw [hfirst, htail, hlen, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]

private theorem arrow_id_comp {C : DGCat k} {a b : C.Obj} (f : Arrow C a b) :
    (identityArrow C a).comp f = f :=
  Arrow.ext (Nat.zero_add f.weight) (C.compL_id a b f.val)

private theorem arrow_comp_id {C : DGCat k} {a b : C.Obj} (f : Arrow C a b) :
    f.comp (identityArrow C b) = f :=
  Arrow.ext (Nat.add_zero f.weight) (C.id_compL a b f.val)

private theorem word_maxSlots_faces {L Q : DGCat k} (S : DeletionStep L Q)
    [DecidablePred (fun slots : List (L.Obj × ℕ) => ∀ t ∈ slots, t.2 = 1)]
    {r : ℕ} (hr : 2 ≤ r) {w : Word L} (hw : w.degree = (-(r : ℤ), (r : ℤ)))
    {a : List L.Obj} (ha : a.length = r) (hslots : w.slots = maxSlots a) :
    ∃ z₁ z₂ : Chains L,
      projectSlots (fun slots => ∀ t ∈ slots, t.2 = 1) (boundary L (tensor L w)) = z₁ + z₂ ∧
      z₁ ∈ slotComponent ((rotLeft a).map (·, 1)) ∧
      z₂ ∈ slotComponent (a.map (·, 1)) ∧
      unfirst L z₁ = tensor L w ∧
      unlast L z₂ = ((-1 : k) ^ r) • tensor L w := by
  obtain ⟨hlen, hc0, hpw, hones⟩ := Word.maximal_weights hw
  rcases w with ⟨a₀, ⟨b, g, p⟩⟩
  dsimp only at hlen hc0 hpw hones
  cases a with
  | nil => simp at ha; omega
  | cons x rest =>
    have hx : a₀ = x := by
      have h := congrArg List.head? hslots
      exact (by simpa [Word.slots, maxSlots] using h : a₀ = x ∧ g.weight = 0).1
    subst x
    have hpslots : p.slots = (rest ++ [a₀]).map (·, 1) := by
      have h := congrArg List.tail hslots
      simpa [Word.slots, maxSlots] using h
    have hb : b = a₀ := by
      obtain ⟨xs, _, hxs⟩ := Path.slots_eq_append_end p (by omega) (hpw.trans hlen.symm)
      have hmap : xs ++ [b] = rest ++ [a₀] :=
        List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) (hxs.symm.trans hpslots)
      have hlast : (xs ++ [b]).getLast (by simp) = (rest ++ [a₀]).getLast (by simp) := by
        simp [hmap]
      simpa using hlast
    subst b
    obtain ⟨c, hcg⟩ : ∃ c : k, g = (identityArrow L a₀).smul c := by
      have hv := g.homogeneous
      rw [hc0, Nat.cast_zero] at hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (S.deg_zero_diag a₀ hv)
      exact ⟨c, Arrow.ext hc0 hc.symm⟩
    subst g
    cases p with
    | nil => simp [Path.length] at hlen; omega
    | @cons _ b₁ _ f₁ hf₁ p_tail =>
      obtain ⟨e, p_init, f_last, hf_last, heq⟩ := Path.exists_append_last (.cons f₁ hf₁ p_tail)
        (by omega)
      have hbound := projectSlots_allOnes_boundary ((identityArrow L a₀).smul c) rfl
        f₁ hf₁ p_tail p_init f_last hf_last heq hones
      have hf₁1 : f₁.weight = 1 := hones (b₁, f₁.weight) (by simp [Path.slots])
      have hlast1 : f_last.weight = 1 := by
        have h' := heq ▸ hones
        exact h' (a₀, f_last.weight) (by simp [Path.slots_append, Path.slots])
      refine ⟨tensor L (cyclic L (((identityArrow L a₀).smul c).comp f₁) p_tail),
        ((-1 : k) ^ r) • tensor L (cyclic L (f_last.comp ((identityArrow L a₀).smul c)) p_init),
        ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [cyclic, hlen] using hbound
      · refine Submodule.subset_span
          ⟨cyclic L (((identityArrow L a₀).smul c).comp f₁) p_tail, ?_, rfl⟩
        simp only [Word.slots, cyclic, Arrow.comp_weight, Arrow.smul, identityArrow, zero_add, hf₁1]
        simpa [Path.slots, rotLeft, hf₁1] using hpslots
      · refine Submodule.smul_mem _ _
          (Submodule.subset_span
            ⟨cyclic L (f_last.comp ((identityArrow L a₀).smul c)) p_init, ?_, rfl⟩)
        have hinit : p_init.slots = rest.map (·, 1) := by
          have hs := congrArg Path.slots heq
          rw [hpslots, Path.slots_append] at hs
          simp only [Path.slots, hlast1, List.map_append, List.map_cons, List.map_nil] at hs
          exact List.append_cancel_right hs.symm
        simp [Word.slots, cyclic, Arrow.smul, identityArrow, hlast1, hinit]
      · have hcomp1 : ((identityArrow L a₀).smul c).comp f₁ = f₁.smul c := by
          rw [Arrow.smul_comp, arrow_id_comp]
        rw [unfirst_tensor_pos _ (by simp [Arrow.smul, identityArrow, hf₁1]) p_tail]
        have hpos : (⟨((identityArrow L a₀).smul c).comp f₁,
              by simp [Arrow.smul, identityArrow, hf₁1]⟩ :
            {u : Arrow L a₀ b₁ // 0 < u.weight}) = ⟨f₁.smul c, hf₁⟩ := Subtype.ext hcomp1
        have he1 := congrArg (fun u : {u : Arrow L a₀ b₁ // 0 < u.weight} =>
            tensor L (cyclic L (identityArrow L a₀) (.cons u.val u.property p_tail))) hpos
        refine he1.trans ?_
        change tensor L (barSlot L (identityArrow L a₀) (.nil a₀) (f₁.smul c) hf₁ p_tail) = _
        rw [tensor_bar_smul]
        exact (tensor_coeff_smul L c (identityArrow L a₀) (.cons f₁ hf₁ p_tail)).symm
      · have hcomp2 : f_last.comp ((identityArrow L a₀).smul c) = f_last.smul c := by
          rw [Arrow.comp_smul, arrow_comp_id]
        rw [map_smul, unlast_tensor_pos _ (by simp [Arrow.smul, identityArrow, hlast1]) p_init]
        have hpos : (⟨f_last.comp ((identityArrow L a₀).smul c),
              by simp [Arrow.smul, identityArrow, hlast1]⟩ :
            {u : Arrow L e a₀ // 0 < u.weight}) = ⟨f_last.smul c, hf_last⟩ := Subtype.ext hcomp2
        have he2 := congrArg (fun u : {u : Arrow L e a₀ // 0 < u.weight} =>
            ((-1 : k) ^ r) • tensor L (cyclic L (identityArrow L a₀)
              (p_init.append (.cons u.val u.property (.nil a₀))))) hpos
        refine he2.trans ?_
        change ((-1 : k) ^ r) •
            tensor L (barSlot L (identityArrow L a₀) p_init (f_last.smul c) hf_last (.nil a₀)) = _
        rw [tensor_bar_smul]
        refine congrArg (((-1 : k) ^ r) • ·) ?_
        change c • tensor L (cyclic L (identityArrow L a₀)
            (p_init.append (.cons f_last hf_last (.nil a₀)))) = _
        rw [← heq]
        exact (tensor_coeff_smul L c (identityArrow L a₀) (.cons f₁ hf₁ p_tail)).symm

/-- Step 2 of `U14.md`: in length `r ≥ 2`, the support of a maximal-length cycle is invariant
under left cyclic rotation of the object string. -/
theorem DeletionStep.projectSlots_maxSlots_rotLeft_iff {L Q : DGCat k} (S : DeletionStep L Q)
    [DecidableEq L.Obj]
    {r : ℕ} (hr : 2 ≤ r) {x : Chains L} (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ))
    (hd : boundary L x = 0) {a : List L.Obj} (ha : a.length = r) :
    projectSlots (· = maxSlots a) x = 0 ↔ projectSlots (· = maxSlots (rotLeft a)) x = 0 := by
  classical
  by_cases hrot : a = rotLeft a
  · rw [← hrot]
  let b := rotLeft a
  let target := b.map (·, 1)
  have hne_ab : maxSlots (C := L) a ≠ maxSlots b := fun h => hrot (maxSlots_injective h)
  have hrot_b : rotLeft b ≠ b := fun h => hrot (rotLeft_injective h).symm
  have ht_all : ∀ t ∈ target, t.2 = 1 := by
    intro t ht
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 ht
    rfl
  have hproj_all : ∀ z : Chains L,
      projectSlots (· = target) z =
        projectSlots (· = target) (projectSlots (fun s => ∀ t ∈ s, t.2 = 1) z) := fun z =>
    (LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = target)
      (fun s => ∀ t ∈ s, t.2 = 1) (· = target)
      (fun s => ⟨And.left, fun he => ⟨he, he ▸ ht_all⟩⟩)) z).symm
  let xa := projectSlots (· = maxSlots a) x
  let xb := projectSlots (· = maxSlots b) x
  let xrest := projectSlots (fun s => s ≠ maxSlots a ∧ s ≠ maxSlots b) x
  have hdecomp : x = xa + xb + xrest := by
    have h1 := projectSlots_add_not (· = maxSlots a) x
    have h2 := projectSlots_add_not (· = maxSlots b) (projectSlots (fun s => s ≠ maxSlots a) x)
    have hcomp_b : projectSlots (· = maxSlots b)
        (projectSlots (fun s => s ≠ maxSlots a) x) = xb :=
      LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = maxSlots b)
        (fun s => s ≠ maxSlots a) (· = maxSlots b)
        (fun s => ⟨And.left, fun he => ⟨he, he ▸ hne_ab.symm⟩⟩)) x
    have hcomp_r : projectSlots (fun s => s ≠ maxSlots b)
        (projectSlots (fun s => s ≠ maxSlots a) x) = xrest :=
      LinearMap.congr_fun (projectSlots_comp_eq (C := L) (fun s => s ≠ maxSlots b)
        (fun s => s ≠ maxSlots a) (fun s => s ≠ maxSlots a ∧ s ≠ maxSlots b)
        (fun _ => and_comm)) x
    rw [hcomp_b, hcomp_r] at h2
    rw [← h1, ← h2, add_assoc]
  have hrest_zero : projectSlots (· = target) (boundary L xrest) = 0 := by
    refine degree_le (S := LinearMap.ker ((projectSlots (· = target)).comp
      ((boundary L).comp (projectSlots fun s => s ≠ maxSlots a ∧ s ≠ maxSlots b))))
      (fun w hw => ?_) hx
    change projectSlots (· = target) (boundary L
      (projectSlots (fun s => s ≠ maxSlots a ∧ s ≠ maxSlots b) (tensor L w))) = 0
    rw [projectSlots_tensor]
    split_ifs with hne
    · rcases Word.maximal_slots_or_zero S.deg_zero_off_diag (by omega) hw with hz | ⟨c, hc, hcs⟩
      · rw [hz, map_zero, map_zero]
      · obtain ⟨z₁, z₂, hfaces, hz₁, hz₂, _, _⟩ := word_maxSlots_faces S hr hw hc hcs
        rw [hproj_all, hfaces, map_add, projectSlots_of_mem (· = target) hz₁,
          projectSlots_of_mem (· = target) hz₂]
        have h1 : (rotLeft c).map (·, 1) ≠ target := fun h => hne.1 <| by
          have hc_eq : rotLeft c = rotLeft a :=
            List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) h
          rw [hcs, rotLeft_injective hc_eq]
        have h2 : c.map (·, 1) ≠ target := fun h => hne.2 <| by
          have hc_eq : c = b :=
            List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) h
          rw [hcs, hc_eq]
        simp [h1, h2]
    · simp
  have hunfirst_xa : unfirst L (projectSlots (· = target) (boundary L xa)) = xa := by
    refine degree_le (S := LinearMap.eqLocus
      ((unfirst L).comp ((projectSlots (· = target)).comp
        ((boundary L).comp (projectSlots (· = maxSlots a)))))
      (projectSlots (· = maxSlots a))) (fun w hw => ?_) hx
    change unfirst L (projectSlots (· = target) (boundary L
      (projectSlots (· = maxSlots a) (tensor L w)))) = projectSlots (· = maxSlots a) (tensor L w)
    rw [projectSlots_tensor]
    split_ifs with hslots
    · obtain ⟨z₁, z₂, hfaces, hz₁, hz₂, huf, _⟩ := word_maxSlots_faces S hr hw ha hslots
      rw [hproj_all, hfaces, map_add, projectSlots_of_mem (· = target) hz₁,
        projectSlots_of_mem (· = target) hz₂, ite_eq_left rfl, ite_eq_right, add_zero, huf]
      intro h
      exact hrot (List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) h)
    · simp
  have hunlast_xb : unlast L (projectSlots (· = target) (boundary L xb)) = ((-1 : k) ^ r) • xb := by
    refine degree_le (S := LinearMap.eqLocus
      ((unlast L).comp ((projectSlots (· = target)).comp
        ((boundary L).comp (projectSlots (· = maxSlots b)))))
      (((-1 : k) ^ r) • projectSlots (· = maxSlots b))) (fun w hw => ?_) hx
    change unlast L (projectSlots (· = target) (boundary L
      (projectSlots (· = maxSlots b) (tensor L w)))) =
      ((-1 : k) ^ r) • projectSlots (· = maxSlots b) (tensor L w)
    rw [projectSlots_tensor]
    split_ifs with hslots
    · obtain ⟨z₁, z₂, hfaces, hz₁, hz₂, _, hul⟩ :=
        word_maxSlots_faces S hr hw (by simp [b, rotLeft_length, ha]) hslots
      rw [hproj_all, hfaces, map_add, projectSlots_of_mem (· = target) hz₁,
        projectSlots_of_mem (· = target) hz₂, ite_eq_right, ite_eq_left rfl, zero_add, hul]
      intro h
      exact hrot_b (List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) h)
    · simp
  have hsum : projectSlots (· = target) (boundary L xa) +
      projectSlots (· = target) (boundary L xb) = 0 := by
    have h0 := congrArg (projectSlots (· = target)) hd
    rw [hdecomp] at h0
    simp only [map_add, hrest_zero, add_zero, map_zero] at h0
    exact h0
  change xa = 0 ↔ xb = 0
  constructor
  · intro hxa
    have hxb_eq : projectSlots (· = target) (boundary L xb) = 0 := by
      simpa only [hxa, map_zero, zero_add] using hsum
    have hsmul : ((-1 : k) ^ r) • xb = 0 := by
      rw [← hunlast_xb, hxb_eq, map_zero]
    exact (smul_eq_zero.1 hsmul).resolve_left (pow_ne_zero r (neg_ne_zero.2 one_ne_zero))
  · intro hxb
    have hxa_eq : projectSlots (· = target) (boundary L xa) = 0 := by
      simpa only [hxb, map_zero, add_zero] using hsum
    rw [← hunfirst_xa, hxa_eq, map_zero]

private theorem DeletionStep.projectSlots_maxSlots_rotLeft_iterate_iff {L Q : DGCat k}
    (S : DeletionStep L Q) [DecidableEq L.Obj] {r : ℕ} (hr : 2 ≤ r) {x : Chains L}
    (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ)) (hd : boundary L x = 0)
    (n : ℕ) {a : List L.Obj} (ha : a.length = r) :
    projectSlots (· = maxSlots a) x = 0 ↔ projectSlots (· = maxSlots (rotLeft^[n] a)) x = 0 := by
  induction n generalizing a with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (S.projectSlots_maxSlots_rotLeft_iff hr hx hd ha).trans
      (ih (by rw [rotLeft_length, ha]))

end Step2

/-! ### Steps 3 and 4: first internal face inversion and contradiction -/

section Step34

private def insertPair (L : DGCat k) (a₀ μ a₂ e : L.Obj) (g : Arrow L e a₀) (s : Path L a₂ e) :
    (L.Hom a₀ μ).deg 0 1 →ₗ[k] (L.Hom μ a₂).deg 0 1 →ₗ[k] Chains L :=
  LinearMap.mk₂ k
    (fun u v => tensor L (cyclic L g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
      (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s))))
    (fun u₁ u₂ v =>
      tensor_bar_add L g (.nil a₀) ⟨1, u₁.val, u₁.property⟩ ⟨1, u₂.val, u₂.property⟩ rfl
        (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
        (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s))
    (fun r u v =>
      tensor_bar_smul L r g (.nil a₀) ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
        (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s))
    (fun u v₁ v₂ =>
      tensor_bar_add L g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0) (.nil μ))
        ⟨1, v₁.val, v₁.property⟩ ⟨1, v₂.val, v₂.property⟩ rfl
        (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) s)
    (fun r u v =>
      tensor_bar_smul L r g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0) (.nil μ))
        ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s)

private theorem insertPair_coeff_add (L : DGCat k) (a₀ μ a₂ e : L.Obj)
    (g₁ g₂ : Arrow L e a₀) (hq : g₁.weight = g₂.weight) (s : Path L a₂ e)
    (t : (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    TensorProduct.lift (insertPair L a₀ μ a₂ e (g₁.add g₂ hq) s) t =
      TensorProduct.lift (insertPair L a₀ μ a₂ e g₁ s) t +
        TensorProduct.lift (insertPair L a₀ μ a₂ e g₂ s) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact tensor_coeff_add L g₁ g₂ hq _
  | add x y ihx ihy => simp only [map_add, ihx, ihy]; abel

private theorem insertPair_coeff_smul (L : DGCat k) (a₀ μ a₂ e : L.Obj)
    (r : k) (g : Arrow L e a₀) (s : Path L a₂ e)
    (t : (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    TensorProduct.lift (insertPair L a₀ μ a₂ e (g.smul r) s) t =
      r • TensorProduct.lift (insertPair L a₀ μ a₂ e g s) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact tensor_coeff_smul L r g _
  | add x y ihx ihy => simp only [map_add, smul_add, ihx, ihy]

private theorem insertPair_tail_add (L : DGCat k) (a₀ μ a₂ b c e : L.Obj)
    (g : Arrow L e a₀) (p : Path L a₂ b) (f f' : Arrow L b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path L c e)
    (t : (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    TensorProduct.lift (insertPair L a₀ μ a₂ e g (p.append (.cons (f.add f' hq) hf s))) t =
      TensorProduct.lift (insertPair L a₀ μ a₂ e g (p.append (.cons f hf s))) t +
        TensorProduct.lift (insertPair L a₀ μ a₂ e g (p.append (.cons f' hf' s))) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    exact tensor_bar_add L g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
      (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) p)) f f' hq hf hf' s
  | add x y ihx ihy => simp only [map_add, ihx, ihy]; abel

private theorem insertPair_tail_smul (L : DGCat k) (a₀ μ a₂ b c e : L.Obj)
    (r : k) (g : Arrow L e a₀) (p : Path L a₂ b) (f : Arrow L b c) (hf : 0 < f.weight)
    (s : Path L c e) (t : (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    TensorProduct.lift (insertPair L a₀ μ a₂ e g (p.append (.cons (f.smul r) hf s))) t =
      r • TensorProduct.lift (insertPair L a₀ μ a₂ e g (p.append (.cons f hf s))) t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    exact tensor_bar_smul L r g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
      (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) p)) f hf s
  | add x y ihx ihy => simp only [map_add, smul_add, ihx, ihy]

private def uncomposeWord (L : DGCat k) (a₀ μ a₂ : L.Obj)
    (ψ : (L.Hom a₀ a₂).V →ₗ[k] (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    Word L → Chains L
  | ⟨_, ⟨_, _, .nil _⟩⟩ => 0
  | ⟨a, ⟨e, g, .cons (b := c) h _ s⟩⟩ => by
      classical
      exact if ha : a = a₀ then
        if hc : c = a₂ then
          if h.weight = 2 then
            TensorProduct.lift
              (insertPair L a₀ μ a₂ e (ha ▸ g) (hc ▸ s))
              (ψ (ha ▸ hc ▸ h.val))
          else 0
        else 0
      else 0

private def uncomposeRaw (L : DGCat k) (a₀ μ a₂ : L.Obj)
    (ψ : (L.Hom a₀ a₂).V →ₗ[k] (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    Raw L →ₗ[k] Chains L :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains L) (uncomposeWord L a₀ μ a₂ ψ w)

private theorem uncomposeRaw_relation (L : DGCat k) (a₀ μ a₂ : L.Obj)
    (ψ : (L.Hom a₀ a₂).V →ₗ[k] (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1)
    {x : Raw L} (hx : Relation L x) : uncomposeRaw L a₀ μ a₂ ψ x = 0 := by
  classical
  cases hx with
  | coeff_add f g hq p =>
    simp only [uncomposeRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic]
    cases p with
    | nil => simp [uncomposeWord]
    | cons h hh s =>
      simp only [uncomposeWord]
      split_ifs with ha hc hw
      · subst ha hc
        rw [insertPair_coeff_add, sub_self]
      · simp
      · simp
      · simp
  | coeff_smul r f p =>
    simp only [uncomposeRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, cyclic]
    cases p with
    | nil => simp [uncomposeWord]
    | cons h hh s =>
      simp only [uncomposeWord]
      split_ifs with ha hc hw
      · subst ha hc
        rw [insertPair_coeff_smul, sub_self]
      · simp
      · simp
      · simp
  | bar_add g p f f' hq hf hf' s =>
    simp only [uncomposeRaw, map_sub, map_add, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    cases p with
    | nil =>
      simp only [Path.append, uncomposeWord, Arrow.add, hq]
      split_ifs with ha hc hw
      · subst ha hc
        simp only [map_add, sub_self]
      · simp
      · simp
      · simp
    | cons h hh p' =>
      simp only [Path.append, uncomposeWord]
      split_ifs with ha hc hw
      · subst ha hc
        rw [insertPair_tail_add (hf' := hf'), sub_self]
      · simp
      · simp
      · simp
  | bar_smul r g p f hf s =>
    simp only [uncomposeRaw, map_sub, map_smul, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, barSlot, cyclic]
    cases p with
    | nil =>
      simp only [Path.append, uncomposeWord, Arrow.smul]
      split_ifs with ha hc hw
      · subst ha hc
        simp only [map_smul, sub_self]
      · simp
      · simp
      · simp
    | cons h hh p' =>
      simp only [Path.append, uncomposeWord]
      split_ifs with ha hc hw
      · subst ha hc
        rw [insertPair_tail_smul, sub_self]
      · simp
      · simp
      · simp

private def uncomposeFirst (L : DGCat k) (a₀ μ a₂ : L.Obj)
    (ψ : (L.Hom a₀ a₂).V →ₗ[k] (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1) :
    Chains L →ₗ[k] Chains L :=
  lift L (uncomposeRaw L a₀ μ a₂ ψ) (fun _ hx => uncomposeRaw_relation L a₀ μ a₂ ψ hx)

private theorem uncomposeFirst_comp (L : DGCat k) {a₀ μ a₂ e : L.Obj}
    (ψ : (L.Hom a₀ a₂).V →ₗ[k] (L.Hom a₀ μ).deg 0 1 ⊗[k] (L.Hom μ a₂).deg 0 1)
    (hψ : ψ.comp (compThrough L a₀ μ a₂ 1 1) = LinearMap.id)
    (g : Arrow L e a₀) (f : Arrow L a₀ μ) (hf : f.weight = 1)
    (f' : Arrow L μ a₂) (hf' : f'.weight = 1) (s : Path L a₂ e) :
    uncomposeFirst L a₀ μ a₂ ψ
        (tensor L (cyclic L g (.cons (f.comp f') (by simp [hf, hf']) s))) =
      tensor L (cyclic L g (.cons f (by omega) (.cons f' (by omega) s))) := by
  classical
  change uncomposeRaw L a₀ μ a₂ ψ (Finsupp.single _ 1) = _
  simp only [uncomposeRaw, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    cyclic, uncomposeWord, dite_true, Arrow.comp_weight, hf, hf', ite_true]
  let u : (L.Hom a₀ μ).deg 0 1 := ⟨f.val, by simpa [hf] using f.homogeneous⟩
  let v : (L.Hom μ a₂).deg 0 1 := ⟨f'.val, by simpa [hf'] using f'.homogeneous⟩
  have hval : ψ (f.comp f').val = u ⊗ₜ[k] v := by
    have h := LinearMap.congr_fun hψ (u ⊗ₜ[k] v)
    simpa only [LinearMap.comp_apply, compThrough_tmul, LinearMap.id_apply, Arrow.comp_val]
      using h
  rw [hval, TensorProduct.lift.tmul]
  change tensor L (cyclic L g (.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
      (.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s))) = _
  have hpath : Path.cons ⟨1, u.val, u.property⟩ (Nat.zero_lt_succ 0)
      (Path.cons ⟨1, v.val, v.property⟩ (Nat.zero_lt_succ 0) s) =
      Path.cons f (by omega) (Path.cons f' (by omega) s) := by
    congr 1
    · exact Arrow.ext hf.symm rfl
    · congr 1
      exact Arrow.ext hf'.symm rfl
  exact congrArg (fun p => tensor L (cyclic L g p)) hpath

private theorem mergedSlots_eq_iff {L : DGCat k} {a₀ c₀ : L.Obj} {rest c_rest : List L.Obj} :
    ((c₀, 0) :: ((c_rest ++ [c₀]).head (by simp), 2) ::
        (c_rest ++ [c₀]).tail.map (·, 1)) =
      ((a₀, 0) :: ((rest ++ [a₀]).head (by simp), 2) ::
        (rest ++ [a₀]).tail.map (·, 1)) ↔
    c₀ = a₀ ∧ c_rest = rest := by
  constructor
  · intro h
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, hhead, htail⟩ := h
    have htail' : (c_rest ++ [c₀]).tail = (rest ++ [c₀]).tail :=
      List.map_injective_iff.2 (fun _ _ e => (Prod.mk.inj e).1) htail
    have hfull : c_rest ++ [c₀] = rest ++ [c₀] := by
      rw [← List.cons_head_tail (l := c_rest ++ [c₀]) (by simp),
        ← List.cons_head_tail (l := rest ++ [c₀]) (by simp), hhead, htail']
    exact ⟨rfl, List.append_cancel_right hfull⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem first_internal_face_maxSlots {L : DGCat k}
    [DecidablePred (fun slots : List (L.Obj × ℕ) => (slots.take 2).map Prod.snd = [0, 2])]
    {w : Word L} {c₀ c₁ : L.Obj} {c_rest : List L.Obj}
    (hslots : w.slots = maxSlots (c₀ :: c₁ :: c_rest)) :
    ∃ (e : L.Obj) (g : Arrow L e c₀) (f : Arrow L c₀ c₁) (hf : f.weight = 1)
      (f' : Arrow L c₁ ((c_rest ++ [c₀]).head (by simp))) (hf' : f'.weight = 1)
      (s : Path L ((c_rest ++ [c₀]).head (by simp)) e),
      w = cyclic L g (.cons f (by omega) (.cons f' (by omega) s)) ∧
      projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
          (boundary L (tensor L w)) =
        -tensor L (cyclic L g (.cons (f.comp f') (by simp [hf, hf']) s)) ∧
      (cyclic L g (.cons (f.comp f') (by simp [hf, hf']) s)).slots =
        (c₀, 0) :: ((c_rest ++ [c₀]).head (by simp), 2) :: (c_rest ++ [c₀]).tail.map (·, 1) := by
  rcases w with ⟨a, ⟨e, g, p⟩⟩
  cases p with
  | nil => simp [Word.slots, Path.slots, maxSlots] at hslots
  | cons f hf p₁ =>
    cases p₁ with
    | nil => simp [Word.slots, Path.slots, maxSlots] at hslots
    | cons f' hf' s =>
      have hne : c_rest ++ [c₀] ≠ [] := by simp
      have hsplit : c_rest ++ [c₀] = (c_rest ++ [c₀]).head hne :: (c_rest ++ [c₀]).tail :=
        (List.cons_head_tail hne).symm
      simp only [Word.slots, Path.slots, maxSlots, List.cons_append] at hslots
      rw [hsplit] at hslots
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hslots
      obtain ⟨⟨rfl, hg0⟩, ⟨rfl, hf1⟩, ⟨rfl, hf'1⟩, hs_slots⟩ := hslots
      refine ⟨e, g, f, hf1, f', hf'1, s, rfl, ?_, ?_⟩
      · exact (LinearMap.congr_fun
            (@projectSlots_congr k _ L _ _ _ (fun a => instDecidableEqList _ _)
              (fun _ => Iff.rfl)) _).trans
          (first_internal_face g hg0 f hf1 f' hf'1 s)
      · simp [Word.slots, cyclic, Path.slots, hg0, hf1, hf'1, hs_slots]

private theorem DeletionStep.projectSlots_maxSlots_second_eq_zero {L Q : DGCat k}
    (S : DeletionStep L Q) [DecidableEq L.Obj] {r : ℕ} (hr : 2 ≤ r) {x : Chains L}
    (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ)) (hd : boundary L x = 0)
    (a₀ : L.Obj) (rest : List L.Obj)
    (hother_lt : ∀ ν : L.Obj, ν ≠ S.obj →
      projectSlots (· = maxSlots (a₀ :: ν :: rest)) x = 0) :
    projectSlots (· = maxSlots (a₀ :: S.obj :: rest)) x = 0 := by
  classical
  let b : List L.Obj := a₀ :: S.obj :: rest
  let a₂ : L.Obj := (rest ++ [a₀]).head (by simp)
  let merged : List (L.Obj × ℕ) := (a₀, 0) :: (a₂, 2) :: (rest ++ [a₀]).tail.map (·, 1)
  have hmerged_take : (merged.take 2).map Prod.snd = [0, 2] := rfl
  have hproj_merged : ∀ z : Chains L,
      projectSlots (· = merged) z =
        projectSlots (· = merged)
          (projectSlots (fun s => (s.take 2).map Prod.snd = [0, 2]) z) := fun z =>
    (LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = merged)
      (fun s => (s.take 2).map Prod.snd = [0, 2]) (· = merged)
      (fun s => ⟨And.left, fun he => ⟨he, he ▸ hmerged_take⟩⟩)) z).symm
  obtain ⟨ψ, hψ⟩ := (compThrough L a₀ S.obj a₂ 1 1).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (S.comp_inj a₀ a₂))
  let xb := projectSlots (· = maxSlots b) x
  let xless := projectSlots (fun s => ∃ ν : L.Obj, ν ≠ S.obj ∧ s = maxSlots (a₀ :: ν :: rest)) x
  let xother := projectSlots (fun s => ∀ ν : L.Obj, s ≠ maxSlots (a₀ :: ν :: rest)) x
  have hxless_zero : xless = 0 := by
    refine eq_zero_of_forall_projectSlots_eq_zero fun s => ?_
    change projectSlots (· = s) xless = 0
    by_cases hs : ∃ ν : L.Obj, ν ≠ S.obj ∧ s = maxSlots (a₀ :: ν :: rest)
    · obtain ⟨ν, hν, rfl⟩ := hs
      have h := LinearMap.congr_fun (projectSlots_comp_eq (C := L)
        (· = maxSlots (a₀ :: ν :: rest))
        (fun s' => ∃ ν' : L.Obj, ν' ≠ S.obj ∧ s' = maxSlots (a₀ :: ν' :: rest))
        (· = maxSlots (a₀ :: ν :: rest))
        (fun s' => ⟨And.left, fun he => ⟨he, ν, hν, he⟩⟩)) x
      exact h.trans (hother_lt ν hν)
    · have h := LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = s)
        (fun s' => ∃ ν : L.Obj, ν ≠ S.obj ∧ s' = maxSlots (a₀ :: ν :: rest)) (fun _ => False)
        (fun s' => ⟨fun ⟨he, hex⟩ => hs (he ▸ hex), False.elim⟩)) x
      exact h.trans (mem_of_tensors (LinearMap.ker (projectSlots fun _ => False))
        (fun w => by simp) x)
  have hdecomp : x = xb + xother := by
    have h1 := projectSlots_add_not (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) x
    have h2 := projectSlots_add_not (· = maxSlots b)
      (projectSlots (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) x)
    have hcomp_b : projectSlots (· = maxSlots b)
        (projectSlots (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) x) = xb :=
      LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = maxSlots b)
        (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) (· = maxSlots b)
        (fun s => ⟨And.left, fun he => ⟨he, S.obj, he⟩⟩)) x
    have hcomp_l : projectSlots (fun s => s ≠ maxSlots b)
        (projectSlots (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) x) = xless :=
      LinearMap.congr_fun (projectSlots_comp_eq (C := L) (fun s => s ≠ maxSlots b)
        (fun s => ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest))
        (fun s => ∃ ν : L.Obj, ν ≠ S.obj ∧ s = maxSlots (a₀ :: ν :: rest))
        (fun s => ⟨fun ⟨hne_b, ν, h⟩ => ⟨ν, fun he => hne_b (by rw [h, he]), h⟩,
          fun ⟨ν, hν, h⟩ => ⟨fun he => hν (by
            have := maxSlots_injective (h.symm.trans he)
            simpa [b] using this), ν, h⟩⟩)) x
    have hnot : projectSlots (fun s => ¬ ∃ ν : L.Obj, s = maxSlots (a₀ :: ν :: rest)) x =
        xother :=
      LinearMap.congr_fun (projectSlots_congr fun s => by simp) x
    rw [hcomp_b, hcomp_l, hxless_zero, add_zero] at h2
    rw [← h1, ← h2, hnot]
  have hother_zero : projectSlots (· = merged) (boundary L xother) = 0 := by
    refine degree_le (S := LinearMap.ker ((projectSlots (· = merged)).comp
      ((boundary L).comp (projectSlots fun s => ∀ ν : L.Obj, s ≠ maxSlots (a₀ :: ν :: rest)))))
      (fun w hw => ?_) hx
    change projectSlots (· = merged) (boundary L
      (projectSlots (fun s => ∀ ν : L.Obj, s ≠ maxSlots (a₀ :: ν :: rest)) (tensor L w))) = 0
    rw [projectSlots_tensor]
    split_ifs with hne_all
    · rcases Word.maximal_slots_or_zero S.deg_zero_off_diag (by omega) hw with hz | ⟨c, hc, hcs⟩
      · rw [hz, map_zero, map_zero]
      · cases c with
        | nil => simp at hc; omega
        | cons c₀ c₁_rest =>
          cases c₁_rest with
          | nil => simp at hc; omega
          | cons c₁ c_rest =>
            obtain ⟨e, g, f, hf1, f', hf'1, s, _, hface, hmslots⟩ :=
              first_internal_face_maxSlots hcs
            rw [hproj_merged, hface, map_neg, projectSlots_tensor, hmslots, ite_eq_right, neg_zero]
            intro hmeq
            obtain ⟨rfl, rfl⟩ := mergedSlots_eq_iff.1 hmeq
            exact hne_all c₁ hcs
    · simp
  have hinv_xb : uncomposeFirst L a₀ S.obj a₂ ψ
      (projectSlots (· = merged) (boundary L xb)) = -xb := by
    refine degree_le (S := LinearMap.eqLocus
      ((uncomposeFirst L a₀ S.obj a₂ ψ).comp ((projectSlots (· = merged)).comp
        ((boundary L).comp (projectSlots (· = maxSlots b)))))
      (-(projectSlots (· = maxSlots b)))) (fun w hw => ?_) hx
    change uncomposeFirst L a₀ S.obj a₂ ψ (projectSlots (· = merged) (boundary L
      (projectSlots (· = maxSlots b) (tensor L w)))) = -projectSlots (· = maxSlots b) (tensor L w)
    rw [projectSlots_tensor]
    split_ifs with hslots
    · obtain ⟨e, g, f, hf1, f', hf'1, s, hw_eq, hface, hmslots⟩ :=
        first_internal_face_maxSlots hslots
      rw [hproj_merged, hface, map_neg, projectSlots_tensor, hmslots, ite_eq_left rfl, map_neg,
        uncomposeFirst_comp L ψ hψ g f hf1 f' hf'1 s, ← hw_eq]
    · simp
  have hneg : -xb = 0 := by
    have h0 := congrArg (fun z => uncomposeFirst L a₀ S.obj a₂ ψ (projectSlots (· = merged) z)) hd
    rw [hdecomp] at h0
    simp only [map_add, hother_zero, add_zero, hinv_xb, map_zero] at h0
    exact h0
  exact neg_eq_zero.1 hneg

private theorem DeletionStep.maximal_length_ge_two_eq_zero {L Q : DGCat k} (S : DeletionStep L Q)
    {r : ℕ} (hr : 2 ≤ r) {x : Chains L} (hx : x ∈ degree L (-(r : ℤ)) (r : ℤ))
    (hd : boundary L x = 0) (hmap : mapChains S.quot x = 0) : x = 0 := by
  classical
  by_contra hne
  have hex_nonempty : ∃ m : ℕ, ∃ a : List L.Obj,
      a.length = r ∧ a.count S.obj = m ∧ projectSlots (· = maxSlots a) x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hne <| eq_zero_of_forall_maxSlots_eq_zero S.deg_zero_off_diag (by omega) hx
      fun a ha => hnone (a.count S.obj) a ha rfl
  let m := Nat.find hex_nonempty
  obtain ⟨a, ha_len, ha_cnt, ha_nz⟩ := Nat.find_spec hex_nonempty
  have hmin : ∀ c : List L.Obj, c.length = r → c.count S.obj < m →
      projectSlots (· = maxSlots c) x = 0 := by
    intro c hc hlt
    by_contra hcz
    exact Nat.find_min hex_nonempty hlt ⟨c, hc, rfl, hcz⟩
  have hmem : S.obj ∈ a := by
    by_contra hnot
    have havoid : ∀ p ∈ maxSlots (C := L) a, p.1 ≠ S.obj := by
      cases a with
      | nil => simp at ha_len; omega
      | cons a₀ rest =>
        intro p hp
        simp only [maxSlots, List.mem_cons, List.mem_map, List.mem_append] at hp
        rcases hp with rfl | ⟨o, ho, rfl⟩
        · exact fun he => hnot (he ▸ List.mem_cons_self)
        · rcases ho with ho | ho
          · exact fun he => hnot (he ▸ List.mem_cons_of_mem _ ho)
          · rcases ho with rfl | hfalse
            · exact fun he => hnot (he ▸ List.mem_cons_self)
            · exact False.elim (List.not_mem_nil hfalse)
    have hcomp : projectSlots (· = maxSlots a) x =
        projectSlots (· = maxSlots a)
          (projectSlots (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) x) :=
      (LinearMap.congr_fun (projectSlots_comp_eq (C := L) (· = maxSlots a)
        (fun slots => ∀ p ∈ slots, p.1 ≠ S.obj) (· = maxSlots a)
        (fun s => ⟨And.left, fun he => ⟨he, he ▸ havoid⟩⟩)) x).symm
    rw [hcomp, S.projectSlots_avoid_eq_zero hx hmap, map_zero] at ha_nz
    exact ha_nz rfl
  obtain ⟨n, a₀, rest, hb_eq⟩ := exists_rotLeft_second hmem (ha_len.symm ▸ hr)
  let b : List L.Obj := a₀ :: S.obj :: rest
  have hb_len : b.length = r := by
    simpa only [b, ← hb_eq] using (rotLeft_iterate_length n a).trans ha_len
  have hb_cnt : b.count S.obj = m := by
    simpa only [b, ← hb_eq] using (rotLeft_iterate_count S.obj n a).trans ha_cnt
  have hb_nz : projectSlots (· = maxSlots b) x ≠ 0 := by
    intro hz
    have h := (S.projectSlots_maxSlots_rotLeft_iterate_iff hr hx hd n ha_len).2
      (by simpa only [hb_eq] using hz)
    exact ha_nz h
  exact hb_nz <| S.projectSlots_maxSlots_second_eq_zero hr hx hd a₀ rest fun ν hν => by
    refine hmin (a₀ :: ν :: rest) (by simpa [b] using hb_len) ?_
    have hcnt : (a₀ :: ν :: rest).count S.obj + 1 = b.count S.obj := by
      simp [b, List.count_cons, beq_iff_eq, hν]
      omega
    omega

end Step34

/-! ### Main inductive maximal-length injectivity theorems -/

/-- One deletion step transfers maximal-length cyclic injectivity from the quotient `Q` back
to `L` (blueprint `U14.md`, steps 1–4). -/
theorem DeletionStep.maximal_boundary_injective {L Q : DGCat k} (S : DeletionStep L Q)
    (hQ : ∀ h q : ℤ, h + q = 0 → h < 0 → ∀ x ∈ degree Q h q, boundary Q x = 0 → x = 0) :
    ∀ h q : ℤ, h + q = 0 → h < 0 → ∀ x ∈ degree L h q, boundary L x = 0 → x = 0 := by
  intro h q hδ hh x hx hd
  have hq_pos : 0 < q := by omega
  let r : ℕ := q.toNat
  have hr_pos : 1 ≤ r := by omega
  have hr_eq : h = -(r : ℤ) ∧ q = (r : ℤ) := by omega
  rw [hr_eq.1, hr_eq.2] at hx
  have hmap : mapChains S.quot x = 0 := by
    refine hQ (-(r : ℤ)) (r : ℤ) (by omega) (by omega) (mapChains S.quot x)
      ((mapHom S.quot).deg_le _ _ hx) ?_
    have hcomm := LinearMap.congr_fun (mapHom S.quot).comm x
    change mapChains S.quot (boundary L x) = boundary Q (mapChains S.quot x) at hcomm
    rw [← hcomm, hd, map_zero]
  by_cases hr2 : 2 ≤ r
  · exact S.maximal_length_ge_two_eq_zero hr2 hx hd hmap
  · have hr1 : r = 1 := by omega
    rw [hr1] at hx
    exact S.maximal_length_one_eq_zero (by simpa using hx) hmap

/-- One deletion step transfers `GComplex.BrundanStroppelBound` from `complex Q` to
`complex L`. -/
theorem DeletionStep.brundanStroppelBound {L Q : DGCat k} (S : DeletionStep L Q)
    (hQ : (complex Q).BrundanStroppelBound) : (complex L).BrundanStroppelBound :=
  S.maximal_boundary_injective hQ

/-- **All-arity maximal-length cyclic injectivity** via a maximal-idempotent deletion sequence
(blueprint `U14.md`, steps 1–4; paper X, lines 3997–4007). -/
theorem HasDeletionSequence.maximal_boundary_injective {L : DGCat k}
    (h : HasDeletionSequence L) :
    ∀ h q : ℤ, h + q = 0 → h < 0 → ∀ x ∈ degree L h q, boundary L x = 0 → x = 0 := by
  induction h with
  | base hdeg => exact maximal_boundary_injective_of_deg_one_eq_bot hdeg
  | step S _ ih => exact S.maximal_boundary_injective ih

/-- **The Brundan–Stroppel bound** for the positive cyclic Hochschild complex of any dg category
admitting a maximal-idempotent deletion sequence (paper X, lines 3997–4007). -/
theorem HasDeletionSequence.brundanStroppelBound {L : DGCat k}
    (h : HasDeletionSequence L) : (complex L).BrundanStroppelBound :=
  h.maximal_boundary_injective

end ExoticS4.Hochschild
