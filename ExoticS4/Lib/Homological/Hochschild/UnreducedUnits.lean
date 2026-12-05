module

public import ExoticS4.Lib.Homological.Hochschild.UnreducedDescent

/-!
# Unit insertion and the open unreduced bar contraction

Inserting an identity contracts the internal/last-face complex of open words,
by the actual categorical unit laws (X l.3980–3984). This is the open bar
contraction. The cyclic boundary has an additional first face; its degenerate
subcomplex needs a separate contraction and is not claimed to be acyclic here.
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The actual object identity, regarded as a homogeneous weight-zero arrow. -/
def Arrow.unit (C : DGCat k) (a : C.Obj) : Arrow C a a :=
  ⟨0, C.id a, C.id_deg a⟩

/-- Identity insertion uses the source unit of the original dg category. -/
@[simp] theorem Arrow.unit_comp {a b : C.Obj} (f : Arrow C a b) :
    (Arrow.unit C a).comp f = f :=
  Arrow.ext (Nat.zero_add _) (C.compL_id a b f.val)

/-- The target unit, including its specified quantum weight. -/
@[simp] theorem Arrow.comp_unit {a b : C.Obj} (f : Arrow C a b) :
    f.comp (Arrow.unit C b) = f :=
  Arrow.ext (Nat.add_zero _) (C.id_compL a b f.val)

namespace Unreduced.OpenWord

/-- Contracting an inserted identity recovers the original open word. -/
@[simp] theorem contract_unit {a b : C.Obj} (w : OpenWord (C := C) a b) :
    contract (Arrow.unit C b) w = w := by
  cases w with
  | mk e g p => cases p <;> simp [contract]

/-- Inserting a weight-zero identity is the extra degeneracy of the open bar. -/
def unitInsertion (a b : C.Obj) :
    (OpenWord (C := C) a b →₀ k) →ₗ[k] (OpenWord (C := C) a b →₀ k) :=
  prependMap (Arrow.unit C b)

/-- The open unreduced bar is contracted in every length by identity insertion.
This identity is before tensor multilinearity, so it also retains all object indices. -/
theorem unitInsertion_contraction (a b : C.Obj) :
    tailMap a b ∘ₗ unitInsertion a b + unitInsertion a b ∘ₗ tailMap a b = LinearMap.id := by
  rw [unitInsertion, tailMap_prepend, sub_add_cancel]
  exact Finsupp.lhom_ext fun w r => by simp [contractMap]

end Unreduced.OpenWord

end ExoticS4.Hochschild
