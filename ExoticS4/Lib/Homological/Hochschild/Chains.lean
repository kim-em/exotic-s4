module

public import ExoticS4.Lib.Homological.Hochschild.Boundary

/-!
# Relative positive Hochschild chain modules

We impose multilinearity in the cyclic coefficient and in every bar position. The resulting
module is the sum over cyclic strings of objects of the tensors of homogeneous morphism
spaces, with strictly positive bar letters. For a nonnegative category whose degree-zero
part consists of scalar object identities, this is precisely normalization relative to those
idempotents (paper X, lines 3980-3984). No normalization theorem for a general dg category is
asserted here.

This constructs chain *modules*. Square-zero of `rawBoundary` in all lengths is proved in
`Differential.lean`. Descent through multilinearity is proved in `Descent.lean`; assembly into a
`GComplex` remains a separate obligation; this file postulates neither those obligations nor a geometric comparison.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] (C : DGCat k)

/-- Make a cyclic word from a coefficient and a positive path. -/
def cyclic {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) : Word C :=
  ⟨a, ⟨b, g, p⟩⟩

/-- Make a cyclic word with one specified bar slot and fixed prefix and suffix. -/
def barSlot {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) : Word C :=
  cyclic C g (p.append (.cons f hf s))

/-- The ordinary tensor multilinearity relations, with the grading of every arrow retained.
No cyclic trace relation is imposed: that is a boundary, not a tensor relation. -/
inductive Relation : Raw C → Prop
  | coeff_add {a b : C.Obj} (f g : Arrow C b a) (hq : f.weight = g.weight)
      (p : Path C a b) :
      Relation (Finsupp.single (cyclic C (f.add g hq) p) 1 -
        (Finsupp.single (cyclic C f p) 1 + Finsupp.single (cyclic C g p) 1))
  | coeff_smul {a b : C.Obj} (r : k) (f : Arrow C b a) (p : Path C a b) :
      Relation (Finsupp.single (cyclic C (f.smul r) p) 1 -
        r • Finsupp.single (cyclic C f p) 1)
  | bar_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
      (f f' : Arrow C b c) (hq : f.weight = f'.weight)
      (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
      Relation (Finsupp.single (barSlot C g p (f.add f' hq) hf s) 1 -
        (Finsupp.single (barSlot C g p f hf s) 1 +
          Finsupp.single (barSlot C g p f' hf' s) 1))
  | bar_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
      (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
      Relation (Finsupp.single (barSlot C g p (f.smul r) hf s) 1 -
        r • Finsupp.single (barSlot C g p f hf s) 1)

/-- The submodule of tensor relations. -/
def relations : Submodule k (Raw C) := Submodule.span k {x | Relation C x}

/-- Normalized positive cyclic tensors. No homological differential is bundled yet. -/
abbrev Chains := Raw C ⧸ relations C

/-- The universal multilinear cyclic tensor of a word. -/
def tensor (w : Word C) : Chains C := (relations C).mkQ (Finsupp.single w 1)

/-- A multilinearity generator is zero in the quotient. -/
theorem relation_zero {x : Raw C} (hx : Relation C x) : (relations C).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hx)

/-- Linearity in the cyclic coefficient. -/
theorem tensor_coeff_add {a b : C.Obj} (f g : Arrow C b a)
    (hq : f.weight = g.weight) (p : Path C a b) :
    tensor C (cyclic C (f.add g hq) p) =
      tensor C (cyclic C f p) + tensor C (cyclic C g p) := by
  simpa only [tensor, map_sub, map_add, sub_eq_zero] using
    (relation_zero C (Relation.coeff_add f g hq p))

/-- Scalar linearity in the cyclic coefficient. -/
theorem tensor_coeff_smul {a b : C.Obj} (r : k) (f : Arrow C b a) (p : Path C a b) :
    tensor C (cyclic C (f.smul r) p) = r • tensor C (cyclic C f p) := by
  simpa only [tensor, map_sub, map_smul, sub_eq_zero] using
    (relation_zero C (Relation.coeff_smul r f p))

/-- Linearity at any reduced bar position. -/
theorem tensor_bar_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
    tensor C (barSlot C g p (f.add f' hq) hf s) =
      tensor C (barSlot C g p f hf s) + tensor C (barSlot C g p f' hf' s) := by
  simpa only [tensor, map_sub, map_add, sub_eq_zero] using
    (relation_zero C (Relation.bar_add g p f f' hq hf hf' s))

/-- Scalar linearity at any reduced bar position. -/
theorem tensor_bar_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a)
    (p : Path C a b) (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    tensor C (barSlot C g p (f.smul r) hf s) =
      r • tensor C (barSlot C g p f hf s) := by
  simpa only [tensor, map_sub, map_smul, sub_eq_zero] using
    (relation_zero C (Relation.bar_smul r g p f hf s))

/-- A map out of normalized chains is specified by a linear map on formal words which
kills tensor relations. This is the usual tensor universal property in presentation form. -/
def lift {M : Type} [AddCommGroup M] [Module k M] (f : Raw C →ₗ[k] M)
    (hf : ∀ x, Relation C x → f x = 0) : Chains C →ₗ[k] M :=
  (relations C).liftQ f (Submodule.span_le.2 hf)

/-- The degree `(h,q)` submodule before imposing multilinearity. -/
def rawDegree (h q : ℤ) : Submodule k (Raw C) :=
  Submodule.span k {x | ∃ w : Word C, w.degree = (h, q) ∧ x = Finsupp.single w 1}

/-- The induced homogeneous piece of the normalized cyclic tensors. -/
def degree (h q : ℤ) : Submodule k (Chains C) :=
  (rawDegree C h q).map (relations C).mkQ

/-- An empty homogeneous set of generators spans the zero submodule. -/
theorem rawDegree_eq_bot {h q : ℤ} (hw : ∀ w : Word C, w.degree ≠ (h, q)) :
    rawDegree C h q = ⊥ := by
  exact le_antisymm (Submodule.span_le.2 fun _ ⟨w, hd, _⟩ => (hw w hd).elim) bot_le

/-- Positive homological degrees have no normalized cyclic tensors. -/
theorem degree_h {h q : ℤ} (hh : 0 < h) : degree C h q = ⊥ := by
  suffices rawDegree C h q = ⊥ by simp [degree, this]
  apply rawDegree_eq_bot C
  exact fun w hw => (not_lt_of_ge (by simpa only [hw] using w.h_nonpos)) hh

/-- Negative combined degrees have no normalized cyclic tensors. -/
theorem degree_delta {h q : ℤ} (hq : h + q < 0) : degree C h q = ⊥ := by
  suffices rawDegree C h q = ⊥ by simp [degree, this]
  apply rawDegree_eq_bot C
  exact fun w hw => (not_lt_of_ge (by simpa only [hw] using w.delta_nonneg)) hq

end ExoticS4.Hochschild
