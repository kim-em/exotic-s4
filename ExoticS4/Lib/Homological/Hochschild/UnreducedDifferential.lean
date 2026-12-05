module

public import ExoticS4.Lib.Homological.Hochschild.UnreducedBoundary

/-!
# Square-zero of the unreduced cyclic bar boundary

The all-length face-cancellation proof also works for zero-weight letters. This
uses no scalar-identity hypothesis: it is raw categorical associativity, before
tensor multilinearity and before the degenerate contraction (X l.3980–3984).
-/

@[expose] public section

namespace ExoticS4.Hochschild.Unreduced.OpenWord

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Linear extension of the internal and last faces. -/
noncomputable def tailMap (a b : C.Obj) :
    (OpenWord (C := C) a b →₀ k) →ₗ[k] (OpenWord (C := C) a b →₀ k) :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _ (tailBoundary w.coeff w.path)

/-- Insert a fixed positive arrow before every open word. -/
noncomputable def prependMap {a b c : C.Obj} (f : Arrow C b c) :
    (OpenWord (C := C) a c →₀ k) →ₗ[k] (OpenWord (C := C) a b →₀ k) :=
  Finsupp.lmapDomain k k (prepend f)

/-- Contract the inserted arrow with the next bar letter, or with the coefficient. -/
noncomputable def contract {a b c : C.Obj} (f : Arrow C b c)
    (w : OpenWord (C := C) a c) : OpenWord (C := C) a b :=
  match w with
  | ⟨_, g, .nil _⟩ => ⟨_, f.comp g, .nil _⟩
  | ⟨_, g, .cons f' p⟩ => ⟨_, g, .cons (f.comp f') p⟩

/-- Linear extension of first-letter contraction. -/
noncomputable def contractMap {a b c : C.Obj} (f : Arrow C b c) :
    (OpenWord (C := C) a c →₀ k) →ₗ[k] (OpenWord (C := C) a b →₀ k) :=
  Finsupp.lmapDomain k k (contract f)

/-- The internal boundary on a formal generator. -/
@[simp] theorem tailMap_single {a b : C.Obj} (w : OpenWord (C := C) a b) (r : k) :
    tailMap a b (Finsupp.single w r) = r • tailBoundary w.coeff w.path :=
  Finsupp.lsum_single k _ w r

/-- Insertion on a formal generator. -/
@[simp] theorem prependMap_single {a b c : C.Obj} (f : Arrow C b c)
    (w : OpenWord (C := C) a c) (r : k) :
    prependMap f (Finsupp.single w r) = Finsupp.single (prepend f w) r := by
  simp [prependMap]

/-- Contraction on a formal generator. -/
@[simp] theorem contractMap_single {a b c : C.Obj} (f : Arrow C b c)
    (w : OpenWord (C := C) a c) (r : k) :
    contractMap f (Finsupp.single w r) = Finsupp.single (contract f w) r := by
  simp [contractMap]

/-- The internal boundary of an inserted letter: contract it, then subtract the remaining faces. -/
theorem tail_prepend {a b c : C.Obj} (f : Arrow C b c)
    (w : OpenWord (C := C) a c) :
    tailBoundary (prepend f w).coeff (prepend f w).path =
      Finsupp.single (contract f w) 1 - prependMap f (tailBoundary w.coeff w.path) := by
  cases w with
  | mk e g p => cases p <;> simp [prepend, contract, tailBoundary, prependMap]

/-- Contracting an inserted letter multiplies the first two actual arrows. -/
@[simp] theorem contract_prepend {a b c e : C.Obj} (f : Arrow C b c) (f' : Arrow C c e)
    (w : OpenWord (C := C) a e) :
    contract f (prepend f' w) =
      prepend (f.comp f') w := rfl

/-- The insertion-boundary identity, extended linearly. -/
theorem tailMap_prepend {a b c : C.Obj} (f : Arrow C b c) :
    tailMap a b ∘ₗ prependMap f =
      contractMap f - prependMap f ∘ₗ tailMap a c := by
  exact Finsupp.lhom_ext fun w r => by
    simp [LinearMap.comp_apply, tail_prepend, smul_sub]

/-- Contraction after insertion is insertion of the product. -/
theorem contractMap_prepend {a b c e : C.Obj} (f : Arrow C b c) (f' : Arrow C c e) :
    (contractMap f : (OpenWord (C := C) a c →₀ k) →ₗ[k] _) ∘ₗ prependMap f' =
      prependMap (f.comp f') := by
  exact Finsupp.lhom_ext fun w r => by simp [LinearMap.comp_apply, prependMap]

/-- The internal boundary commutes with contraction, by associativity. -/
theorem tail_contract {a b c : C.Obj} (f : Arrow C b c)
    (w : OpenWord (C := C) a c) :
    tailBoundary (contract f w).coeff (contract f w).path =
      contractMap f (tailBoundary w.coeff w.path) := by
  cases w with
  | mk e g p => cases p with
    | nil => simp [contract, tailBoundary, contractMap]
    | cons f' p =>
      cases p with
      | nil => simp [contract, tailBoundary, Arrow.comp_assoc, contractMap]
      | cons f'' p =>
        simp only [contract, tailBoundary, Arrow.comp_assoc, Finsupp.lmapDomain_apply,
          prepend, contractMap, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, sub_right_inj]
        rw [← Finsupp.mapDomain_comp]
        rfl

/-- The internal and last faces square to zero on every open word. -/
theorem tail_sq {a b c : C.Obj} (g : Arrow C c a) (p : Path C b c) :
    tailMap a b (tailBoundary g p) = 0 := by
  induction p with
  | nil => simp [tailBoundary]
  | cons f p ih =>
    have h := tail_prepend f (⟨_, g, p⟩ : OpenWord (C := C) a _)
    dsimp only [prepend] at h
    rw [h, map_sub, tailMap_single, one_smul, tail_contract]
    have hd := LinearMap.congr_fun (tailMap_prepend (a := a) f) (tailBoundary g p)
    dsimp only [LinearMap.comp_apply, LinearMap.sub_apply] at hd
    rw [hd, ih, map_zero, sub_zero, sub_self]

/-- Postcompose the cyclic coefficient with a fixed arrow. -/
noncomputable def postCoeff {a b c : C.Obj} (f : Arrow C a b)
    (w : OpenWord (C := C) a c) : OpenWord (C := C) b c := ⟨_, w.coeff.comp f, w.path⟩

/-- Linear extension of postcomposition on the coefficient. -/
noncomputable def postMap {a b c : C.Obj} (f : Arrow C a b) :
    (OpenWord (C := C) a c →₀ k) →ₗ[k] (OpenWord (C := C) b c →₀ k) :=
  Finsupp.lmapDomain k k (postCoeff f)

/-- Postcomposition on a formal generator. -/
@[simp] theorem postMap_single {a b c : C.Obj} (f : Arrow C a b)
    (w : OpenWord (C := C) a c) (r : k) :
    postMap f (Finsupp.single w r) = Finsupp.single (postCoeff f w) r := by
  simp [postMap]

/-- Postcomposing the coefficient commutes with inserting a bar letter. -/
theorem postMap_prepend {a b c e : C.Obj} (f : Arrow C a b)
    (g : Arrow C c e) :
    postMap f ∘ₗ prependMap g = prependMap g ∘ₗ postMap (c := e) f := by
  exact Finsupp.lhom_ext fun w r => by simp [LinearMap.comp_apply, postCoeff, prepend]

/-- The internal boundary commutes with postcomposition on the coefficient. -/
theorem tail_post {a b c e : C.Obj} (g : Arrow C e a) (f : Arrow C a b)
    (p : Path C c e) :
    tailBoundary (g.comp f) p = postMap f (tailBoundary g p) := by
  induction p with
  | nil => simp [tailBoundary]
  | cons f' p ih =>
    cases p with
    | nil => simp [tailBoundary, postCoeff, Arrow.comp_assoc]
    | cons f'' p =>
      simp only [tailBoundary, ih, Finsupp.lmapDomain_apply, map_sub, postMap_single,
        postCoeff, sub_right_inj]
      exact (LinearMap.congr_fun (postMap_prepend f f') _).symm

end ExoticS4.Hochschild.Unreduced.OpenWord

namespace ExoticS4.Hochschild.Unreduced

open _root_.ExoticS4.Hochschild.Unreduced.OpenWord
variable {k : Type} [CommRing k] {C : DGCat k}

/-- Regard an open word with equal endpoints as a based cyclic word. -/
noncomputable def closeMap (a : C.Obj) : (OpenWord (C := C) a a →₀ k) →ₗ[k] Raw C :=
  Finsupp.lmapDomain k k (fun w => w.close)

/-- The cyclic first face, which changes the base object. -/
noncomputable def firstFace : Word C → Raw C
  | ⟨_, _, _, .nil _⟩ => 0
  | ⟨_, _, g, .cons f p⟩ => Finsupp.single ⟨_, _, g.comp f, p⟩ 1

/-- Linear extension of the cyclic first face. -/
noncomputable def firstMap (C : DGCat k) : Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _ (firstFace w)

/-- The cyclic first face on a formal generator. -/
@[simp] theorem firstMap_single (w : Word C) (r : k) :
    firstMap C (Finsupp.single w r) = r • firstFace w := Finsupp.lsum_single k _ w r

/-- Closure on a formal generator. -/
@[simp] theorem closeMap_single {a : C.Obj} (w : OpenWord (C := C) a a) (r : k) :
    closeMap a (Finsupp.single w r) = Finsupp.single w.close r := by simp [closeMap]

/-- The cyclic boundary is the first face minus the internal and last faces. -/
theorem boundary_close (a : C.Obj) :
    rawBoundary C ∘ₗ closeMap a = firstMap C ∘ₗ closeMap a - closeMap a ∘ₗ tailMap a a := by
  refine Finsupp.lhom_ext fun w r => ?_
  cases w with
  | mk e g p => cases p <;>
      simp [LinearMap.comp_apply, firstFace, OpenWord.close, Word.boundary, tailBoundary, closeMap,
        map_smul, smul_sub]

/-- Closing the first inserted arrow postcomposes the cyclic coefficient. -/
theorem first_prepend {a b : C.Obj} (f : Arrow C a b) :
    firstMap C ∘ₗ closeMap a ∘ₗ prependMap f = closeMap b ∘ₗ postMap f := by
  exact Finsupp.lhom_ext fun w r => by
    simp [LinearMap.comp_apply, firstFace, OpenWord.close, prepend, postCoeff]

/-- Contraction before closure agrees with closure followed by contraction. -/
theorem first_contract {a b : C.Obj} (f : Arrow C a b) :
    firstMap C ∘ₗ closeMap a ∘ₗ contractMap f =
      firstMap C ∘ₗ closeMap b ∘ₗ postMap f := by
  refine Finsupp.lhom_ext fun w r => ?_
  cases w with
  | mk e g p => cases p <;>
      simp [LinearMap.comp_apply, firstFace, OpenWord.close, contract, postCoeff, Arrow.comp_assoc]

/-- The internal and last faces on based cyclic words. -/
noncomputable def totalTail (C : DGCat k) : Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k _
    (closeMap w.base (tailBoundary w.coeff w.path))

/-- The noncyclic faces on a formal cyclic generator. -/
@[simp] theorem totalTail_single (w : Word C) (r : k) :
    totalTail C (Finsupp.single w r) = r • closeMap w.base (tailBoundary w.coeff w.path) :=
  Finsupp.lsum_single k _ w r

/-- Closure commutes with the internal and last faces. -/
theorem totalTail_close (a : C.Obj) :
    totalTail C ∘ₗ closeMap a = closeMap a ∘ₗ tailMap a a := by
  exact Finsupp.lhom_ext fun w r => by simp [LinearMap.comp_apply, OpenWord.close]

/-- The cyclic face identity on a word with a first bar letter. -/
theorem first_identity_cons {a b c : C.Obj} (g : Arrow C c a) (f : Arrow C a b) (p : Path C b c) :
    firstMap C (firstFace (⟨a, c, g, .cons f p⟩ : Word C)) =
      firstMap C (closeMap a (tailBoundary g (.cons f p))) +
        totalTail C (firstFace (⟨a, c, g, .cons f p⟩ : Word C)) := by
  have ht := tail_prepend f (⟨c, g, p⟩ : OpenWord (C := C) a b)
  dsimp only [prepend] at ht
  rw [ht, map_sub]
  have hc := LinearMap.congr_fun (first_contract f)
    (Finsupp.single (⟨c, g, p⟩ : OpenWord (C := C) a b) (1 : k))
  have hp := LinearMap.congr_fun (first_prepend f) (tailBoundary g p)
  simp only [LinearMap.comp_apply, contractMap_single, postMap_single, closeMap_single] at hc
  dsimp only [LinearMap.comp_apply] at hp
  simp only [map_sub, firstFace, OpenWord.close, totalTail_single, one_smul, closeMap_single]
  dsimp only [OpenWord.close] at hc
  rw [hc, hp, tail_post, sub_add_cancel]
  rfl

/-- Decompose the Hochschild boundary into cyclic and noncyclic faces. -/
theorem rawBoundary_eq : rawBoundary C = firstMap C - totalTail C := by
  refine Finsupp.lhom_ext fun w r => ?_
  rcases w with ⟨a, e, g, p⟩
  cases p <;> simp [Word.boundary, firstFace, OpenWord.close, closeMap, smul_sub, tailBoundary]

/-- The noncyclic face map squares to zero on formal cyclic chains. -/
theorem totalTail_sq : totalTail C ∘ₗ totalTail C = 0 := by
  refine Finsupp.lhom_ext fun w r => ?_
  rcases w with ⟨a, e, g, p⟩
  have h := LinearMap.congr_fun (totalTail_close a) (tailBoundary g p)
  simp only [LinearMap.comp_apply, tail_sq, map_zero] at h
  simp only [LinearMap.comp_apply, totalTail_single, map_smul, h, smul_zero,
    LinearMap.zero_apply]

/-- The face cancellation identity `F² = FT + TF` in every length. -/
theorem first_identity : firstMap C ∘ₗ firstMap C =
    firstMap C ∘ₗ totalTail C + totalTail C ∘ₗ firstMap C := by
  refine Finsupp.lhom_ext fun w r => ?_
  suffices h : firstMap C (firstFace w) =
      firstMap C (closeMap w.base (tailBoundary w.coeff w.path)) +
        totalTail C (firstFace w) by
    simpa only [LinearMap.comp_apply, LinearMap.add_apply, firstMap_single,
      totalTail_single, map_smul, smul_add] using congrArg (fun x => r • x) h
  rcases w with ⟨a, e, g, p⟩
  cases p with
  | nil => simp [firstFace, tailBoundary]
  | cons f p => exact first_identity_cons g f p

/-- The actual cyclic bar boundary squares to zero in every bar length. -/
theorem rawBoundary_sq : rawBoundary C ∘ₗ rawBoundary C = 0 := by
  simp only [rawBoundary_eq, LinearMap.sub_comp, LinearMap.comp_sub,
    first_identity, totalTail_sq]
  abel

end ExoticS4.Hochschild.Unreduced
