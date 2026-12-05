module

public import ExoticS4.Lib.Homological.Hochschild.Unreduced

/-!
# Unreduced cyclic bar faces

The cyclic boundary of X l.3980–3984 before relative normalization. Bar letters may
have weight zero. The products are the original category's products. This file
constructs the raw faces; tensor descent and contraction are separate results.
-/

@[expose] public section

namespace ExoticS4.Hochschild.Unreduced

variable {k : Type} [CommRing k] {C : DGCat k}

/-- An open unreduced word, used to recurse before closing the cyclic base. -/
structure OpenWord (a b : C.Obj) where
  /-- The target of its bar path. -/
  endObj : C.Obj
  /-- The actual closing coefficient. -/
  coeff : Arrow C endObj a
  /-- The unreduced bar path. -/
  path : Path C b endObj

/-- Insert a bar arrow without requiring positive weight. -/
def OpenWord.prepend {a b c : C.Obj} (f : Arrow C b c) (w : OpenWord a c) : OpenWord a b :=
  ⟨w.endObj, w.coeff, .cons f w.path⟩

/-- Close an open word at its marked base object. -/
def OpenWord.close {a : C.Obj} (w : OpenWord a a) : Word C :=
  ⟨a, w.endObj, w.coeff, w.path⟩

namespace OpenWord

/-- The noncyclic faces: compose adjacent bar arrows and finally the last arrow with the
coefficient. The initial sign is positive. The cyclic first face is added separately. -/
noncomputable def tailBoundary {a b c : C.Obj} (g : Arrow C c a) :
    Path C b c → (OpenWord (C := C) a b →₀ k)
  | .nil _ => 0
  | .cons f (.nil _) => Finsupp.single ⟨_, f.comp g, .nil _⟩ 1
  | .cons f (.cons f' p) =>
      Finsupp.single ⟨_, g, .cons (f.comp f') p⟩ 1 -
        Finsupp.lmapDomain k k (prepend f) (tailBoundary g (.cons f' p))

end OpenWord

namespace Word

/-- The Hochschild boundary of one cyclic word, with its actual categorical products. -/
noncomputable def boundary : Word C → Raw C
  | ⟨_, _, _, .nil _⟩ => 0
  | ⟨a, _, g, .cons f p⟩ =>
      Finsupp.single ⟨_, _, g.comp f, p⟩ 1 -
        Finsupp.lmapDomain k k (fun w : OpenWord (C := C) a a => w.close)
          (OpenWord.tailBoundary g (.cons f p))

end Word

/-- The linear extension of the cyclic bar boundary. -/
noncomputable def rawBoundary (C : DGCat k) : Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Raw C) w.boundary

@[simp]
theorem rawBoundary_single (w : Word C) (r : k) :
    rawBoundary C (Finsupp.single w r) = r • w.boundary :=
  Finsupp.lsum_single k _ w r

/-- There are no faces in bar length zero. -/
@[simp]
theorem boundary_nil {a : C.Obj} (g : Arrow C a a) :
    Word.boundary (⟨a, a, g, .nil a⟩ : Word C) = (0 : Raw C) := rfl

/-- The length-one boundary is the coend relation `gf - fg`, with the two different
base objects retained. This is the chain-level source of the closure trace relation. -/
theorem boundary_one {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b) :
    Word.boundary (⟨a, b, g, .cons f (.nil b)⟩ : Word C) =
      Finsupp.single ⟨b, b, g.comp f, .nil b⟩ 1 -
        Finsupp.single ⟨a, a, f.comp g, .nil a⟩ 1 := by
  simp [Word.boundary, OpenWord.tailBoundary, OpenWord.close]

end ExoticS4.Hochschild.Unreduced
