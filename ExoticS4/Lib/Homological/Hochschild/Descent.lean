module

public import ExoticS4.Lib.Homological.Hochschild.Chains
public import ExoticS4.Lib.Homological.Hochschild.Differential

/-!
# Descent of the cyclic boundary through tensor multilinearity

The faces in X:3980–3984 use bilinear categorical composition. This file checks
multilinearity in the cyclic coefficient and every positive bar slot before passing
the raw, square-zero boundary to the tensor quotient.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

namespace Arrow

@[simp] theorem add_comp {a b c : C.Obj} (f f' : Arrow C a b)
    (hq : f.weight = f'.weight) (g : Arrow C b c) :
    (f.add f' hq).comp g = (f.comp g).add (f'.comp g) (by simp [hq]) := by
  exact Arrow.ext rfl (by simp [comp, add])

@[simp] theorem comp_add {a b c : C.Obj} (f : Arrow C a b)
    (g g' : Arrow C b c) (hq : g.weight = g'.weight) :
    f.comp (g.add g' hq) = (f.comp g).add (f.comp g') (by simp [hq]) := by
  exact Arrow.ext rfl (by simp [comp, add])

@[simp] theorem smul_comp {a b c : C.Obj} (r : k) (f : Arrow C a b)
    (g : Arrow C b c) : (f.smul r).comp g = (f.comp g).smul r := by
  exact Arrow.ext rfl (by simp [comp, smul])

@[simp] theorem comp_smul {a b c : C.Obj} (r : k) (f : Arrow C a b)
    (g : Arrow C b c) : f.comp (g.smul r) = (f.comp g).smul r := by
  exact Arrow.ext rfl (by simp [comp, smul])

end Arrow

theorem Path.append_assoc {a b c e : C.Obj} (p : Path C a b)
    (s : Path C b c) (t : Path C c e) : (p.append s).append t = p.append (s.append t) := by
  induction p <;> simp_all [Path.append]

/-- Evaluate an open formal chain after closing it with a fixed positive prefix. -/
def evalPrefix {a b : C.Obj} (p : Path C a b) :
    (OpenWord C a b →₀ k) →ₗ[k] Chains C :=
  (relations C).mkQ ∘ₗ Finsupp.lmapDomain k k
    (fun w : OpenWord C a b => cyclic C w.coeff (p.append w.path))

@[simp] theorem evalPrefix_single {a b : C.Obj} (p : Path C a b)
    (w : OpenWord C a b) :
    evalPrefix p (Finsupp.single w 1) = tensor C (cyclic C w.coeff (p.append w.path)) := by
  simp [evalPrefix, tensor]

@[simp] theorem evalPrefix_single_smul {a b : C.Obj} (p : Path C a b)
    (w : OpenWord C a b) (r : k) :
    evalPrefix p (Finsupp.single w r) = r • tensor C (cyclic C w.coeff (p.append w.path)) := by
  rw [← Finsupp.smul_single_one w r, map_smul, evalPrefix_single]

/-- The noncyclic boundary, evaluated in cyclic tensors after a fixed prefix. -/
def tailEval {a b e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (s : Path C b e) : Chains C := evalPrefix p (OpenWord.tailBoundary g s)

@[simp] theorem tailEval_nil {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    tailEval g p (.nil b) = 0 := by
  simp [tailEval, OpenWord.tailBoundary]

/-- Moving an inserted letter to the closing prefix changes no tensor. -/
theorem evalPrefix_prepend {a b c : C.Obj} (p : Path C a b) (f : Arrow C b c)
    (hf : 0 < f.weight) :
    evalPrefix p ∘ₗ OpenWord.prependMap f hf =
      evalPrefix (p.append (.cons f hf (.nil c))) := by
  exact Finsupp.lhom_ext fun w r => by
    simp [evalPrefix, OpenWord.prependMap, OpenWord.prepend, Path.append_assoc,
      Path.append]

/-- The first noncyclic contraction after closing with a prefix. -/
def headTensor {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) : Chains C :=
  evalPrefix p (Finsupp.single (OpenWord.contract f hf ⟨e, g, s⟩) 1)

/-- Recursion for the evaluated noncyclic faces. -/
theorem tailEval_cons {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    tailEval g p (.cons f hf s) = headTensor g p f hf s -
      tailEval g (p.append (.cons f hf (.nil c))) s := by
  simpa only [tailEval, headTensor, OpenWord.prepend, map_sub,
    ← LinearMap.comp_apply, evalPrefix_prepend] using
    congrArg (evalPrefix p) (OpenWord.tail_prepend f hf (⟨e, g, s⟩ : OpenWord C a c))

theorem headTensor_coeff_add {a b c e : C.Obj} (g g' : Arrow C e a)
    (hq : g.weight = g'.weight) (p : Path C a b) (f : Arrow C b c)
    (hf : 0 < f.weight) (s : Path C c e) :
    headTensor (g.add g' hq) p f hf s = headTensor g p f hf s + headTensor g' p f hf s := by
  cases s <;> simp [headTensor, OpenWord.contract, tensor_coeff_add]

theorem headTensor_coeff_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a)
    (p : Path C a b) (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    headTensor (g.smul r) p f hf s = r • headTensor g p f hf s := by
  cases s <;> simp [headTensor, OpenWord.contract, tensor_coeff_smul]

/-- Closing with a prefix is linear in any one of the prefix letters. -/
theorem evalPrefix_slot_add {a b c e : C.Obj} (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
    evalPrefix (p.append (.cons (f.add f' hq) hf s)) =
      evalPrefix (p.append (.cons f hf s)) + evalPrefix (p.append (.cons f' hf' s)) := by
  exact Finsupp.lhom_ext fun w r => by
    simpa only [LinearMap.add_apply, evalPrefix_single_smul, barSlot,
      Path.append_assoc, Path.append, smul_add] using
      congrArg (r • ·) (tensor_bar_add C w.coeff p f f' hq hf hf' (s.append w.path))

/-- Scalar linearity in any prefix letter. -/
theorem evalPrefix_slot_smul {a b c e : C.Obj} (r : k) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    evalPrefix (p.append (.cons (f.smul r) hf s)) =
      r • evalPrefix (p.append (.cons f hf s)) := by
  exact Finsupp.lhom_ext fun w t => by
    simpa only [LinearMap.smul_apply, evalPrefix_single_smul, barSlot,
      Path.append_assoc, Path.append, smul_smul, mul_comm] using
      congrArg (t • ·) (tensor_bar_smul C r w.coeff p f hf (s.append w.path))

theorem tailEval_coeff_add {a b e : C.Obj} (g g' : Arrow C e a)
    (hq : g.weight = g'.weight) (p : Path C a b) (s : Path C b e) :
    tailEval (g.add g' hq) p s = tailEval g p s + tailEval g' p s := by
  induction s generalizing a with
  | nil => simp
  | cons f hf s ih => simp only [tailEval_cons, headTensor_coeff_add, ih]; abel

theorem tailEval_coeff_smul {a b e : C.Obj} (r : k) (g : Arrow C e a)
    (p : Path C a b) (s : Path C b e) :
    tailEval (g.smul r) p s = r • tailEval g p s := by
  induction s generalizing a with
  | nil => simp
  | cons f hf s ih => simp only [tailEval_cons, headTensor_coeff_smul, ih, smul_sub]

/-- Bilinearity of the leading contraction in its first bar letter. -/
theorem headTensor_bar_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
    headTensor g p (f.add f' hq) hf s = headTensor g p f hf s + headTensor g p f' hf' s := by
  cases s with
  | nil => simp [headTensor, OpenWord.contract, tensor_coeff_add]
  | cons y hy s =>
    simpa only [headTensor, OpenWord.contract, evalPrefix_single, Arrow.add_comp, barSlot] using
      tensor_bar_add C g p (f.comp y) (f'.comp y) (by simp [hq])
        (Nat.add_pos_left hf _) (Nat.add_pos_left hf' _) s

theorem headTensor_bar_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    headTensor g p (f.smul r) hf s = r • headTensor g p f hf s := by
  cases s with
  | nil => simp [headTensor, OpenWord.contract, tensor_coeff_smul]
  | cons y hy s =>
    simpa only [headTensor, OpenWord.contract, evalPrefix_single, Arrow.smul_comp, barSlot] using
      tensor_bar_smul C r g p (f.comp y) (Nat.add_pos_left hf _) s

/-- A later bar slot is linear in the leading contraction. -/
theorem headTensor_slot_add {a b c e i j : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (x : Arrow C b c) (hx : 0 < x.weight) (s : Path C c i)
    (f f' : Arrow C i j) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (t : Path C j e) :
    headTensor g p x hx (s.append (.cons (f.add f' hq) hf t)) =
      headTensor g p x hx (s.append (.cons f hf t)) +
        headTensor g p x hx (s.append (.cons f' hf' t)) := by
  cases s with
  | nil =>
    simpa only [headTensor, Path.append, OpenWord.contract, evalPrefix_single, Arrow.comp_add,
      barSlot] using tensor_bar_add C g p (x.comp f) (x.comp f') (by simp [hq])
        (Nat.add_pos_left hx _) (Nat.add_pos_left hx _) t
  | cons y hy s =>
    simpa only [headTensor, Path.append, OpenWord.contract, evalPrefix_single,
      barSlot, Path.append_assoc] using
      tensor_bar_add C g (p.append (.cons (x.comp y) (Nat.add_pos_left hx _) s))
        f f' hq hf hf' t

theorem headTensor_slot_smul {a b c e i j : C.Obj} (r : k) (g : Arrow C e a)
    (p : Path C a b) (x : Arrow C b c) (hx : 0 < x.weight) (s : Path C c i)
    (f : Arrow C i j) (hf : 0 < f.weight) (t : Path C j e) :
    headTensor g p x hx (s.append (.cons (f.smul r) hf t)) =
      r • headTensor g p x hx (s.append (.cons f hf t)) := by
  cases s with
  | nil =>
    simpa only [headTensor, Path.append, OpenWord.contract, evalPrefix_single, Arrow.comp_smul,
      barSlot] using tensor_bar_smul C r g p (x.comp f) (Nat.add_pos_left hx _) t
  | cons y hy s =>
    simpa only [headTensor, Path.append, OpenWord.contract, evalPrefix_single,
      barSlot, Path.append_assoc] using
      tensor_bar_smul C r g (p.append (.cons (x.comp y) (Nat.add_pos_left hx _) s)) f hf t

theorem tailEval_prefix_add {a b c e i : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c i) (t : Path C i e) :
    tailEval g (p.append (.cons (f.add f' hq) hf s)) t =
      tailEval g (p.append (.cons f hf s)) t + tailEval g (p.append (.cons f' hf' s)) t :=
  LinearMap.congr_fun (evalPrefix_slot_add p f f' hq hf hf' s) (OpenWord.tailBoundary g t)

theorem tailEval_prefix_smul {a b c e i : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c i) (t : Path C i e) :
    tailEval g (p.append (.cons (f.smul r) hf s)) t =
      r • tailEval g (p.append (.cons f hf s)) t :=
  LinearMap.congr_fun (evalPrefix_slot_smul r p f hf s) (OpenWord.tailBoundary g t)

/-- Additivity at an arbitrary later bar position in the noncyclic faces. -/
theorem tailEval_slot_add {a b c e i : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (s : Path C b c) (f f' : Arrow C c i) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (t : Path C i e) :
    tailEval g p (s.append (.cons (f.add f' hq) hf t)) =
      tailEval g p (s.append (.cons f hf t)) +
        tailEval g p (s.append (.cons f' hf' t)) := by
  induction s with
  | nil =>
    simp only [Path.append, tailEval_cons g p (f.add f' hq) hf t, tailEval_cons,
      headTensor_bar_add g p f f' hq hf hf' t,
      tailEval_prefix_add g p f f' hq hf hf' (.nil _) t, add_sub_add_comm]
  | cons x hx s ih =>
    simp only [Path.append, tailEval_cons, headTensor_slot_add g p x hx s f f' hq hf hf' t,
      ih (p.append (.cons x hx (.nil _))) f f' hq hf hf', add_sub_add_comm]

/-- Scalar linearity at an arbitrary bar position in the noncyclic faces. -/
theorem tailEval_slot_smul {a b c e i : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (s : Path C b c) (f : Arrow C c i) (hf : 0 < f.weight) (t : Path C i e) :
    tailEval g p (s.append (.cons (f.smul r) hf t)) =
      r • tailEval g p (s.append (.cons f hf t)) := by
  induction s with
  | nil =>
    simp only [Path.append, tailEval_cons g p (f.smul r) hf t, tailEval_cons,
      headTensor_bar_smul, tailEval_prefix_smul, smul_sub]
  | cons x hx s ih =>
    simp only [Path.append, tailEval_cons, headTensor_slot_smul, ih, smul_sub]

/-- The cyclic first face evaluated in the tensor quotient. -/
def firstEval (w : Word C) : Chains C := (relations C).mkQ (firstFace w)

/-- The full boundary evaluated in the tensor quotient, before proving descent. -/
def boundaryEval (w : Word C) : Chains C := (relations C).mkQ w.boundary

/-- The evaluated boundary is the cyclic face minus the noncyclic faces. -/
theorem boundaryEval_eq {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    boundaryEval (cyclic C g p) = firstEval (cyclic C g p) - tailEval g (.nil a) p := by
  cases p <;> simp [boundaryEval, firstEval, cyclic, Word.boundary, firstFace,
    tailEval, evalPrefix, Path.append, OpenWord.tailBoundary]

theorem firstEval_coeff_add {a b : C.Obj} (g g' : Arrow C b a)
    (hq : g.weight = g'.weight) (p : Path C a b) :
    firstEval (cyclic C (g.add g' hq) p) =
      firstEval (cyclic C g p) + firstEval (cyclic C g' p) := by
  cases p with
  | nil => simp [firstEval, cyclic, firstFace]
  | cons f hf p =>
    simpa only [firstEval, tensor, cyclic, firstFace, Arrow.add_comp] using
      tensor_coeff_add C (g.comp f) (g'.comp f) (by simp [hq]) p

theorem firstEval_coeff_smul {a b : C.Obj} (r : k) (g : Arrow C b a) (p : Path C a b) :
    firstEval (cyclic C (g.smul r) p) = r • firstEval (cyclic C g p) := by
  cases p with
  | nil => simp [firstEval, cyclic, firstFace]
  | cons f hf p =>
    simpa only [firstEval, tensor, cyclic, firstFace, Arrow.smul_comp] using
      tensor_coeff_smul C r (g.comp f) p

theorem firstEval_slot_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
    firstEval (barSlot C g p (f.add f' hq) hf s) =
      firstEval (barSlot C g p f hf s) + firstEval (barSlot C g p f' hf' s) := by
  cases p with
  | nil =>
    simpa only [firstEval, tensor, barSlot, cyclic, Path.append, firstFace, Arrow.comp_add] using
      tensor_coeff_add C (g.comp f) (g.comp f') (by simp [hq]) s
  | cons x hx p =>
    simpa only [firstEval, tensor, barSlot, cyclic, Path.append, firstFace] using
      tensor_bar_add C (g.comp x) p f f' hq hf hf' s

theorem firstEval_slot_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    firstEval (barSlot C g p (f.smul r) hf s) = r • firstEval (barSlot C g p f hf s) := by
  cases p with
  | nil =>
    simpa only [firstEval, tensor, barSlot, cyclic, Path.append, firstFace, Arrow.comp_smul] using
      tensor_coeff_smul C r (g.comp f) s
  | cons x hx p =>
    simpa only [firstEval, tensor, barSlot, cyclic, Path.append, firstFace] using
      tensor_bar_smul C r (g.comp x) p f hf s

theorem boundaryEval_coeff_add {a b : C.Obj} (g g' : Arrow C b a)
    (hq : g.weight = g'.weight) (p : Path C a b) :
    boundaryEval (cyclic C (g.add g' hq) p) =
      boundaryEval (cyclic C g p) + boundaryEval (cyclic C g' p) := by
  simp only [boundaryEval_eq, firstEval_coeff_add, tailEval_coeff_add, add_sub_add_comm]

theorem boundaryEval_coeff_smul {a b : C.Obj} (r : k) (g : Arrow C b a) (p : Path C a b) :
    boundaryEval (cyclic C (g.smul r) p) = r • boundaryEval (cyclic C g p) := by
  simp only [boundaryEval_eq, firstEval_coeff_smul, tailEval_coeff_smul, smul_sub]

theorem boundaryEval_slot_add {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f f' : Arrow C b c) (hq : f.weight = f'.weight)
    (hf : 0 < f.weight) (hf' : 0 < f'.weight) (s : Path C c e) :
    boundaryEval (barSlot C g p (f.add f' hq) hf s) =
      boundaryEval (barSlot C g p f hf s) + boundaryEval (barSlot C g p f' hf' s) := by
  simpa only [barSlot, Path.append, boundaryEval_eq, add_sub_add_comm] using
    congrArg₂ (· - ·) (firstEval_slot_add g p f f' hq hf hf' s)
      (tailEval_slot_add g (.nil a) p f f' hq hf hf' s)

theorem boundaryEval_slot_smul {a b c e : C.Obj} (r : k) (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    boundaryEval (barSlot C g p (f.smul r) hf s) = r • boundaryEval (barSlot C g p f hf s) := by
  simpa only [barSlot, Path.append, boundaryEval_eq, smul_sub] using
    congrArg₂ (· - ·) (firstEval_slot_smul r g p f hf s)
      (tailEval_slot_smul r g (.nil a) p f hf s)

/-- Every tensor multilinearity relation is killed by the evaluated raw boundary. -/
theorem boundary_relation_zero {x : Raw C} (hx : Relation C x) :
    ((relations C).mkQ ∘ₗ rawBoundary C) x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    simpa only [LinearMap.comp_apply, map_sub, map_add, rawBoundary_single,
      one_smul, boundaryEval] using sub_eq_zero.mpr (boundaryEval_coeff_add f g hq p)
  | coeff_smul r f p =>
    simpa only [LinearMap.comp_apply, map_sub, map_smul, rawBoundary_single,
      one_smul, boundaryEval] using sub_eq_zero.mpr (boundaryEval_coeff_smul r f p)
  | bar_add g p f f' hq hf hf' s =>
    simpa only [LinearMap.comp_apply, map_sub, map_add, rawBoundary_single,
      one_smul, boundaryEval] using sub_eq_zero.mpr (boundaryEval_slot_add g p f f' hq hf hf' s)
  | bar_smul r g p f hf s =>
    simpa only [LinearMap.comp_apply, map_sub, map_smul, rawBoundary_single,
      one_smul, boundaryEval] using sub_eq_zero.mpr (boundaryEval_slot_smul r g p f hf s)

/-- The cyclic Hochschild differential on actual positive cyclic tensor chains. -/
def boundary (C : DGCat k) : Chains C →ₗ[k] Chains C :=
  lift C ((relations C).mkQ ∘ₗ rawBoundary C) (fun _ hx => boundary_relation_zero hx)

@[simp] theorem boundary_mkQ (x : Raw C) :
    boundary C ((relations C).mkQ x) = (relations C).mkQ (rawBoundary C x) := rfl

@[simp] theorem boundary_tensor (w : Word C) : boundary C (tensor C w) = boundaryEval w := by
  simpa only [tensor, boundaryEval, rawBoundary_single, one_smul] using
    boundary_mkQ (Finsupp.single w 1)

/-- Square-zero survives the tensor quotient in every bar length. -/
theorem boundary_sq (C : DGCat k) : boundary C ∘ₗ boundary C = 0 := by
  exact LinearMap.ext <| (relations C).mkQ_surjective.forall.2 fun x => by
    simpa only [LinearMap.comp_apply, boundary_mkQ, LinearMap.zero_apply, map_zero] using
      congrArg (relations C).mkQ (LinearMap.congr_fun (rawBoundary_sq (C := C)) x)

end ExoticS4.Hochschild
