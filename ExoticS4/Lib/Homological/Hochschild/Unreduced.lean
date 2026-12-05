module

public import ExoticS4.Lib.Homological.Hochschild.Chains

/-!
# Unreduced homogeneous cyclic tensors

For relative idempotent normalization (X:3980–3984), this presentation permits
weight-zero bar letters as well as positive ones. Tensor multilinearity is imposed
before quotienting out the degenerate tensors. It uses actual arrows, not a new
multiplication or assumed chain comparison. All arrows have homological degree zero.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] {C : DGCat k}

/-- A composable path permitting nonnegative, including zero, bar weights. -/
inductive Path (C : DGCat k) : C.Obj → C.Obj → Type
  | nil (a : C.Obj) : Path C a a
  | cons {a b c : C.Obj} (f : Arrow C a b) (tail : Path C b c) : Path C a c

namespace Path

/-- Concatenation retains all bar positions, including degenerate ones. -/
def append {a b c : C.Obj} : Path C a b → Path C b c → Path C a c
  | .nil _, s => s
  | .cons f p, s => .cons f (p.append s)

/-- A path survives relative normalization exactly when every bar weight is positive. -/
def Positive {a b : C.Obj} : Path C a b → Prop
  | .nil _ => True
  | .cons f p => 0 < f.weight ∧ p.Positive

instance {a b : C.Obj} (p : Path C a b) : Decidable p.Positive := by
  induction p <;> unfold Positive <;> infer_instance

@[simp] theorem positive_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).Positive ↔ p.Positive ∧ s.Positive := by
  induction p <;> simp_all [append, Positive, and_assoc]

/-- Retain a positive path in the unreduced presentation. -/
def forget {a b : C.Obj} : Hochschild.Path C a b → Path C a b
  | .nil a => .nil a
  | .cons f _ p => .cons f (forget p)

@[simp] theorem positive_forget {a b : C.Obj} (p : Hochschild.Path C a b) :
    (forget p).Positive := by
  induction p <;> simp_all [forget, Positive]

/-- Recover the actual positive path after checking its weights. -/
def reduce {a b : C.Obj} (p : Path C a b) (hp : p.Positive) : Hochschild.Path C a b :=
  match p with
  | .nil a => .nil a
  | .cons f s => .cons f hp.1 (s.reduce hp.2)

@[simp] theorem reduce_forget {a b : C.Obj} (p : Hochschild.Path C a b)
    (hp : (forget p).Positive) : (forget p).reduce hp = p := by
  induction p <;> simp_all [forget, reduce]

@[simp] theorem forget_reduce {a b : C.Obj} (p : Path C a b) (hp : p.Positive) :
    forget (p.reduce hp) = p := by
  induction p <;> simp_all [forget, reduce]

@[simp] theorem forget_append {a b c : C.Obj} (p : Hochschild.Path C a b)
    (s : Hochschild.Path C b c) : forget (p.append s) = (forget p).append (forget s) := by
  induction p <;> simp_all [forget, append, Hochschild.Path.append]

theorem reduce_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c)
    (h : (p.append s).Positive) :
    (p.append s).reduce h =
      (p.reduce ((positive_append p s).1 h).1).append
        (s.reduce ((positive_append p s).1 h).2) := by
  induction p with
  | nil => rfl
  | cons f p ih =>
      exact congrArg (Hochschild.Path.cons f ((positive_append _ _).1 h).1.1) (ih s h.2)

end Path

/-- An unreduced cyclic word, with the source and target of every actual arrow retained. -/
structure Word (C : DGCat k) where
  /-- The object at which the cyclic tensor is based. -/
  base : C.Obj
  /-- The target of the bar path and source of the closing coefficient. -/
  endObj : C.Obj
  /-- The unrestricted homogeneous cyclic coefficient. -/
  coeff : Arrow C endObj base
  /-- The ordered bar letters, including possible weight-zero letters. -/
  path : Path C base endObj

/-- The unreduced word corresponding to a positive cyclic word. -/
def forget (w : Hochschild.Word C) : Word C :=
  ⟨w.1, w.2.endObj, w.2.coeff, Path.forget w.2.path⟩

variable (C)

/-- Formal sums before tensor relations. -/
abbrev Raw := Word C →₀ k

/-- A cyclic tensor generator with unreduced bar letters. -/
def cyclic {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) : Word C := ⟨a, b, g, p⟩

/-- A selected unreduced bar position. -/
def barSlot {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (s : Path C c e) : Word C := cyclic C g (p.append (.cons f s))

/-- Ordinary tensor multilinearity, before degeneracies are killed. -/
inductive Relation : Raw C → Prop
  | coeff_add {a b : C.Obj} (f g : Arrow C b a) (hq : f.weight = g.weight)
      (p : Path C a b) :
      Relation (Finsupp.single (cyclic C (f.add g hq) p) 1 -
        (Finsupp.single (cyclic C f p) 1 + Finsupp.single (cyclic C g p) 1))
  | coeff_smul {a b : C.Obj} (r : k) (f : Arrow C b a) (p : Path C a b) :
      Relation (Finsupp.single (cyclic C (f.smul r) p) 1 -
        r • Finsupp.single (cyclic C f p) 1)
  | bar_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
      (f f' : Arrow C b c) (hq : f.weight = f'.weight) (s : Path C c e) :
      Relation (Finsupp.single (barSlot C g p (f.add f' hq) s) 1 -
        (Finsupp.single (barSlot C g p f s) 1 + Finsupp.single (barSlot C g p f' s) 1))
  | bar_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
      (f : Arrow C b c) (s : Path C c e) :
      Relation (Finsupp.single (barSlot C g p (f.smul r) s) 1 -
        r • Finsupp.single (barSlot C g p f s) 1)

/-- The unreduced tensor relation submodule. -/
def relations : Submodule k (Raw C) := Submodule.span k {x | Relation C x}

/-- Unreduced homogeneous cyclic tensors. -/
abbrev Chains := Raw C ⧸ relations C

/-- The universal unreduced cyclic tensor. -/
def tensor (w : Word C) : Chains C := (relations C).mkQ (Finsupp.single w 1)

/-- Degenerate tensors have at least one bar letter of weight zero. -/
def degenerates : Submodule k (Chains C) :=
  Submodule.span k {x | ∃ w : Word C, ¬ w.path.Positive ∧ x = tensor C w}

/-- Relative normalization by the degree-zero bar-letter module. -/
abbrev Normalized := Chains C ⧸ degenerates C

/-- The normalized class of an unreduced word. -/
def normalizedTensor (w : Word C) : Normalized C := (degenerates C).mkQ (tensor C w)

/-- A degenerate word is zero in relative normalized chains. -/
theorem normalizedTensor_degenerate (w : Word C) (hp : ¬ w.path.Positive) :
    normalizedTensor C w = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨w, hp, rfl⟩)

/-- Relations vanish before normalization. -/
theorem relation_zero {x : Raw C} (hx : Relation C x) : (relations C).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- Tensor relations also vanish in normalized chains. -/
theorem normalized_relation_zero {x : Raw C} (hx : Relation C x) :
    ((degenerates C).mkQ ∘ₗ (relations C).mkQ) x = 0 := by
  simp [LinearMap.comp_apply, relation_zero C hx]

end ExoticS4.Hochschild.Unreduced
