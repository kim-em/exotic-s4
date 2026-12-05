module

public import ExoticS4.Lib.Homological.Hochschild.Evaluation

/-!
# Strict balanced disk insertions

F l.2591–2595: a strictly balanced, homogeneous closed evaluation on disk
endomorphisms extends to the positive cyclic chain complex. Its positive-length
values are zero; the length-one boundary vanishes by cyclic balance, and every
higher boundary has positive length. Thus the construction checks all lengths.

This is a strict algebraic specialization. A derived balanced insertion can require
nonzero higher values, provided by `Evaluation`, and the full enhanced disk coend
and geometric slide are still separate construction obligations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k} {V : GComplex k}

/-- A strict cyclic evaluation on the disk endomorphisms. The named insertion at
`a` is `trace a (C.id a)`. These are local algebraic hypotheses, not a claimed
geometric realization. -/
structure BalancedInsertion (C : DGCat k) (V : GComplex k) where
  /-- The endomorphism evaluation at each specified disk object. -/
  trace : ∀ a, (C.Hom a a).V →ₗ[k] V.V
  closed : ∀ a (g : Arrow C a a), V.d (trace a g.val) = 0
  homogeneous : ∀ a (g : Arrow C a a), trace a g.val ∈ V.deg 0 g.weight
  balance : ∀ a b (g : Arrow C b a) (f : Arrow C a b),
    trace b (g.comp f).val = trace a (f.comp g).val

namespace BalancedInsertion

variable (T : BalancedInsertion C V)

/-- Length-zero insertion and zero higher values for strict balance. -/
def value : Word C → V.V
  | ⟨a, ⟨_, g, .nil _⟩⟩ => T.trace a g.val
  | ⟨_, ⟨_, _, .cons _ _ _⟩⟩ => 0

/-- Linear extension on finite formal cyclic chains. -/
def raw : Raw C →ₗ[k] V.V :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k V.V (T.value w)

@[simp] theorem raw_single (w : Word C) (r : k) :
    T.raw (Finsupp.single w r) = r • T.value w :=
  Finsupp.lsum_single k _ w r

theorem value_coeff_add {a b : C.Obj} (f g : Arrow C b a)
    (hq : f.weight = g.weight) (p : Path C a b) :
    T.value (cyclic C (f.add g hq) p) =
      T.value (cyclic C f p) + T.value (cyclic C g p) := by
  cases p <;> simp [value, cyclic, Arrow.add]

theorem value_coeff_smul {a b : C.Obj} (r : k) (g : Arrow C b a) (p : Path C a b) :
    T.value (cyclic C (g.smul r) p) = r • T.value (cyclic C g p) := by
  cases p <;> simp [value, cyclic, Arrow.smul]

theorem value_barSlot {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    T.value (barSlot C g p f hf s) = 0 := by
  cases p <;> rfl

theorem multilinear (x : Raw C) (hx : Relation C x) : T.raw x = 0 := by
  cases hx <;> simp only [map_sub, map_add, map_smul, raw_single, one_smul,
    value_coeff_add, value_coeff_smul, value_barSlot, smul_zero, add_zero, sub_self, sub_zero]
  all_goals exact T.value_barSlot _ _ _ _ _

/-- The insertion on the actual tensor quotient. -/
def linearMap : Chains C →ₗ[k] V.V := lift C T.raw T.multilinear

@[simp] theorem linearMap_tensor (w : Word C) :
    T.linearMap (tensor C w) = T.value w := by
  exact (T.raw_single w 1).trans (one_smul k _)

/-- The strict specialization kills every nonzero homological chain degree. -/
theorem kills_degree {h q : ℤ} (hh : h ≠ 0) {x : Chains C} (hx : x ∈ degree C h q) :
    T.linearMap x = 0 := by
  exact degree_le (S := LinearMap.ker T.linearMap)
    (fun ⟨a, _, g, p⟩ hw => by
      cases p with
      | nil => exact (hh (congrArg Prod.fst hw).symm).elim
      | cons f hf p => exact T.linearMap_tensor ⟨a, ⟨_, g, .cons f hf p⟩⟩) hx

theorem value_homogeneous (w : Word C) : T.value w ∈ V.deg w.degree.1 w.degree.2 := by
  exact match w with
    | ⟨a, ⟨_, g, .nil _⟩⟩ => T.homogeneous a g
    | ⟨_, ⟨_, _, .cons _ _ _⟩⟩ => zero_mem _

theorem value_closed (w : Word C) : V.d (T.value w) = 0 := by
  exact match w with
    | ⟨a, ⟨_, g, .nil _⟩⟩ => T.closed a g
    | ⟨_, ⟨_, _, .cons _ _ _⟩⟩ => map_zero V.d

/-- Cyclic balance kills the length-one boundary, and positive-length support kills
all the higher boundaries. -/
theorem raw_boundary (w : Word C) : T.raw w.boundary = 0 := by
  rcases w with ⟨a, b, g, p⟩
  cases p with
  | nil => exact map_zero T.raw
  | cons f hf p =>
    cases p with
    | nil =>
      simpa only [boundary_one, map_sub, raw_single, one_smul, value] using
        sub_eq_zero.mpr (T.balance a _ g f)
    | cons f' hf' p =>
      exact T.kills_degree
        (show -(((p.length + 1 + 1 : ℕ) : ℤ)) + 1 ≠ 0 by omega)
        (boundaryEval_mem g (.cons f hf (.cons f' hf' p)))

/-- Strict cyclic balance supplies all the word-component equations, rather than
assuming a map on Hochschild chains. -/
def evaluation : Evaluation C V where
  raw := T.raw
  multilinear := T.multilinear
  homogeneous w := by
    simpa only [raw_single, one_smul] using T.value_homogeneous w
  equation w := by
    simpa only [raw_single, one_smul] using (T.raw_boundary w).trans (T.value_closed w).symm

/-- The balanced disk insertion as an actual chain map. -/
def chainMap : GComplex.Hom (complex C) V := T.evaluation.chainMap

/-- F l.2591–2595 for the strict balanced specialization: the identity class maps
to the prescribed disk insertion, evaluated at that very identity. -/
theorem mapH_identityClass (a : C.Obj) :
    T.chainMap.mapH (identityClass C a) =
      V.cls (T.trace a (C.id a)) (T.closed a (identityArrow C a)) := by
  simpa only [chainMap, evaluation, raw_single, one_smul, identityWord, cyclic,
    value, identityArrow] using T.evaluation.mapH_identityClass a

/-- Identify the image with a separately prescribed marked insertion by checking
the trace on the identity at chain level. -/
theorem mapH_identityClass_of_marking (a : C.Obj) (insertion : V.V)
    (hi : V.d insertion = 0) (hmark : T.trace a (C.id a) = insertion) :
    T.chainMap.mapH (identityClass C a) = V.cls insertion hi :=
  (T.mapH_identityClass a).trans (V.cls_congr (T.closed a (identityArrow C a)) hi hmark)

end BalancedInsertion

end ExoticS4.Hochschild
