module

public import ExoticS4.Lib.Homological.Hochschild.Evaluation

/-!
# Separating length-zero cyclic tensors

A functional on each diagonal coefficient space separates the object labels of
length-zero words. Positive-length words map to zero. This retraction respects tensor
multilinearity, before taking cohomology; it imposes no cyclic trace relation.
For the annular matching category its functionals are the undotted disk coordinates
(X lines 3980–3984). It is not an annular stacking operation.
-/

@[expose] public section
noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}
  (τ : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)

/-- Retain the diagonal coefficient of an empty bar, with its object label. -/
def lengthZeroValue : Word C → (C.Obj →₀ k)
  | ⟨a, _, g, .nil _⟩ => Finsupp.single a (τ a g.val)
  | ⟨_, _, _, .cons _ _ _⟩ => 0

/-- Linear extension of the length-zero coefficient values. -/
def rawLengthZero : Raw C →ₗ[k] (C.Obj →₀ k) :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _ (lengthZeroValue τ w)

@[simp] theorem rawLengthZero_single (w : Word C) (r : k) :
    rawLengthZero τ (Finsupp.single w r) = r • lengthZeroValue τ w := by
  simp [rawLengthZero]

/-- Coefficient extraction kills every multilinearity relation. -/
theorem rawLengthZero_relation {x : Raw C} (hx : Relation C x) :
    rawLengthZero τ x = 0 := by
  cases hx with
  | coeff_add f g hq p => cases p <;> simp [cyclic, lengthZeroValue, Arrow.add, Finsupp.single_add]
  | coeff_smul r f p => cases p <;> simp [cyclic, lengthZeroValue, Arrow.smul]
  | bar_add g p f f' hq hf hf' s => cases p <;> simp [barSlot, cyclic, Path.append, lengthZeroValue]
  | bar_smul r g p f hf s => cases p <;> simp [barSlot, cyclic, Path.append, lengthZeroValue]

/-- Extract length-zero coefficient coordinates on the actual tensor quotient. -/
def lengthZero : Chains C →ₗ[k] (C.Obj →₀ k) :=
  lift C (rawLengthZero τ) (fun _ hx => rawLengthZero_relation τ hx)

@[simp] theorem lengthZero_tensor (w : Word C) :
    lengthZero τ (tensor C w) = lengthZeroValue τ w := by
  exact (rawLengthZero_single τ w 1).trans (one_smul k _)

/-- Include the named object identities as length-zero tensors. -/
def identityInsert (C : DGCat k) : (C.Obj →₀ k) →ₗ[k] Chains C :=
  Finsupp.linearCombination k (fun a => tensor C (identityWord C a))

@[simp] theorem identityInsert_single (a : C.Obj) (r : k) :
    identityInsert C (Finsupp.single a r) = r • tensor C (identityWord C a) := by
  simp [identityInsert]

/-- Normalized diagonal functionals split the identity inclusion on chains. -/
theorem lengthZero_identityInsert (hτ : ∀ a, τ a (C.id a) = 1) :
    lengthZero τ ∘ₗ identityInsert C = LinearMap.id := by
  exact Finsupp.lhom_ext' fun a => LinearMap.ext fun r => by
    simp [identityWord, cyclic, lengthZeroValue, identityArrow, hτ]

/-- The named identity tensors are linearly independent whenever the functionals split. -/
theorem identityInsert_injective (hτ : ∀ a, τ a (C.id a) = 1) :
    Function.Injective (identityInsert C) := by
  exact Function.LeftInverse.injective (fun x =>
    LinearMap.congr_fun (lengthZero_identityInsert τ hτ) x)

/-- An object identity tensor belongs to bidegree `(0,0)`. -/
theorem identityTensor_mem_degree (a : C.Obj) :
    tensor C (identityWord C a) ∈ degree C 0 0 := by
  simpa only [identityWord, cyclic, Word.degree, OpenWord.hdeg, Path.length,
    OpenWord.weight, identityArrow, Path.weight, Nat.cast_zero, neg_zero, zero_add] using
    tensor_mem_degree (identityWord C a)

end ExoticS4.Hochschild
