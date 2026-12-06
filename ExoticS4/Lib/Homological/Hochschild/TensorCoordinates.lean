module

public import ExoticS4.Lib.Homological.Hochschild.SlotProjection

/-!
# Linear coordinates of cyclic tensors

A linear functional in each ordered slot determines a scalar functional on the cyclic
chain module. Slot zero is the full coefficient. Over a field, a pure cyclic tensor is
nonzero if its coefficient and all of its suspended letters are nonzero. This permits
coordinate detection of the internal faces in X 4001–4007.
-/

public noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- A linear reader depending on the slot index, the seam objects, and the weight. -/
abbrev SlotReader (C : DGCat k) :=
  (i : ℕ) → (a b : C.Obj) → (q : ℕ) → (C.Hom a b).V →ₗ[k] k

/-- Multiply the linear readings of the suspended letters, starting at slot zero. -/
@[expose] def Path.read {a b : C.Obj} (p : Path C a b) (f : SlotReader C) : k :=
  match p with
  | .nil _ => 1
  | .cons (a := a) (b := b) g _ p =>
    f 0 a b g.weight g.val * p.read (fun i => f (i + 1))

theorem Path.read_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) (f : SlotReader C) :
    (p.append s).read f = p.read f * s.read (fun i => f (i + p.length)) := by
  induction p generalizing f with
  | nil => simp [Path.append, Path.read, Path.length]
  | cons g hg p ih =>
    simp only [Path.append, Path.read, ih, Path.length, ← mul_assoc, Nat.add_assoc]

/-- Read the cyclic coefficient in slot zero before evaluating the suspended path. -/
@[expose] def Word.read (w : Word C) (f : SlotReader C) : k :=
  f 0 w.2.1 w.1 w.2.coeff.weight w.2.coeff.val * w.2.path.read (fun i => f (i + 1))

private def readRaw (f : SlotReader C) : Raw C →ₗ[k] k :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k k (w.read f)

@[simp] private theorem readRaw_single (f : SlotReader C) (w : Word C) (r : k) :
    readRaw f (Finsupp.single w r) = r * w.read f := by
  simp [readRaw]

private theorem readRaw_relation (f : SlotReader C) {x : Raw C} (hx : Relation C x) :
    readRaw f x = 0 := by
  cases hx with
  | coeff_add g g' hq p =>
    simp [Word.read, cyclic, Arrow.add, hq, add_mul]
  | coeff_smul r g p =>
    simp [Word.read, cyclic, Arrow.smul, mul_assoc]
  | bar_add g p u u' hq hu hu' s =>
    simp [Word.read, barSlot, cyclic, Path.read_append, Path.read, Arrow.add, hq]
    ring
  | bar_smul r g p u hu s =>
    simp [Word.read, barSlot, cyclic, Path.read_append, Path.read, Arrow.smul]
    ring

/-- Products of slot coordinates descend through multilinearity, including in the cyclic
coefficient (X 4005–4007). -/
def readTensor (f : SlotReader C) : Chains C →ₗ[k] k :=
  lift C (readRaw f) (fun _ => readRaw_relation f)

@[simp] theorem readTensor_tensor (f : SlotReader C) (w : Word C) :
    readTensor f (tensor C w) = w.read f := by
  change readRaw f (Finsupp.single w 1) = _
  simp

/-- Each suspended bar letter is nonzero in its actual Hom. -/
@[expose] def Path.Nonzero {a b : C.Obj} : Path C a b → Prop
  | .nil _ => True
  | .cons g _ p => g.val ≠ 0 ∧ p.Nonzero

end ExoticS4.Hochschild

public noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [Field k] {C : DGCat k}

open Classical in
private theorem exists_arrow_reader {a b : C.Obj} (g : Arrow C a b) (hg : g.val ≠ 0) :
    ∃ f : (a b : C.Obj) → ℕ → (C.Hom a b).V →ₗ[k] k, f a b g.weight g.val = 1 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hg
  let φ' : (C.Hom a b).V →ₗ[k] k := (φ g.val)⁻¹ • φ
  let f (u v : C.Obj) (_ : ℕ) : (C.Hom u v).V →ₗ[k] k :=
    if ha : u = a then
      if hb : v = b then ha.symm ▸ hb.symm ▸ φ' else 0
    else 0
  refine ⟨f, ?_⟩
  simp [f, φ', hφ]

private theorem Path.exists_reader {a b : C.Obj} (p : Path C a b) (hp : p.Nonzero) :
    ∃ f : SlotReader C, p.read f = 1 := by
  induction p with
  | nil a => exact ⟨fun _ _ _ _ => 0, rfl⟩
  | cons g hq p ih =>
    obtain ⟨head, hhead⟩ := exists_arrow_reader g hp.1
    obtain ⟨tail, htail⟩ := ih hp.2
    let f : SlotReader C := fun i => match i with
      | 0 => head
      | j + 1 => tail j
    exact ⟨f, (congrArg₂ (· * ·) hhead htail).trans (one_mul _)⟩

/-- A cyclic pure tensor with nonzero coefficient and nonzero bar letters survives the
multilinearity quotient. No rotation relation is imposed on the coefficient (X 4005–4007). -/
theorem tensor_ne_zero (w : Word C) (hc : w.2.coeff.val ≠ 0) (hp : w.2.path.Nonzero) :
    tensor C w ≠ 0 := by
  obtain ⟨head, hhead⟩ := exists_arrow_reader w.2.coeff hc
  obtain ⟨tail, htail⟩ := w.2.path.exists_reader hp
  let f : SlotReader C := fun i => match i with
    | 0 => head
    | j + 1 => tail j
  have hr : w.read f = 1 := (congrArg₂ (· * ·) hhead htail).trans (one_mul _)
  intro h
  have a := readTensor_tensor f w
  rw [h, map_zero, hr] at a
  exact zero_ne_one a

/-- Nonzero pure tensors in distinct ordered slots cannot cancel. In particular, the same
alternating bar based at two different matching idempotents has two separate coordinates
(X 4005–4007). -/
theorem smul_tensor_add_eq_zero {w v : Word C} (hne : w.slots ≠ v.slots)
    (hw : tensor C w ≠ 0) (hv : tensor C v ≠ 0) {r s : k}
    (h : r • tensor C w + s • tensor C v = 0) : r = 0 ∧ s = 0 := by
  classical
  have single {a b : Word C} {c d : k} (hab : a.slots ≠ b.slots) (ha : tensor C a ≠ 0)
      (hcd : c • tensor C a + d • tensor C b = 0) : c = 0 := by
    have e := congrArg (projectSlots (· = a.slots)) hcd
    simp only [map_add, map_smul, projectSlots_tensor,
      ite_eq_right (Ne.symm hab), smul_zero, add_zero, map_zero] at e
    exact (smul_eq_zero.1 e).resolve_right ha
  exact ⟨single hne hw h, single (Ne.symm hne) hv (by rwa [add_comm])⟩

end ExoticS4.Hochschild
