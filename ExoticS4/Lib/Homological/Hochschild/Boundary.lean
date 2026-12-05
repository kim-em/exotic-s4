module

public import ExoticS4.Lib.Homological.Hochschild.Words

/-!
# The cyclic bar boundary on actual morphisms

For `g [f₁|…|fᵣ]`, the first face composes `g` with `f₁`, the internal faces compose
adjacent bar arrows, and the last face composes `fᵣ` with `g`. The signs are
`+, -, …, (-1)^r`. All input morphisms have homological degree zero, so there are no
additional Koszul signs (paper X, lines 3980-3984).

`rawBoundary` acts on formal sums of words. The normalized Hochschild chain module must
also impose multilinearity in each arrow; formal sums alone are not tensor products.
-/

@[expose] public section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Formal linear combinations of cyclic words, prior to multilinearity. -/
abbrev Raw (C : DGCat k) := Word C →₀ k

namespace OpenWord

/-- The noncyclic faces: compose adjacent bar arrows and finally the last arrow with the
coefficient. The initial sign is positive. The cyclic first face is added separately. -/
noncomputable def tailBoundary {a b c : C.Obj} (g : Arrow C c a) :
    Path C b c → (OpenWord C a b →₀ k)
  | .nil _ => 0
  | .cons f _ (.nil _) => Finsupp.single ⟨_, f.comp g, .nil _⟩ 1
  | .cons f hf (.cons f' hf' p) =>
      Finsupp.single ⟨_, g, .cons (f.comp f') (Nat.add_pos_left hf _) p⟩ 1 -
        Finsupp.lmapDomain k k (prepend f hf) (tailBoundary g (.cons f' hf' p))

end OpenWord

namespace Word

/-- The Hochschild boundary of one cyclic word, with its actual categorical products. -/
noncomputable def boundary : Word C → Raw C
  | ⟨_, ⟨_, _, .nil _⟩⟩ => 0
  | ⟨a, ⟨_, g, .cons f hf p⟩⟩ =>
      Finsupp.single ⟨_, ⟨_, g.comp f, p⟩⟩ 1 -
        Finsupp.lmapDomain k k (fun w : OpenWord C a a => ⟨a, w⟩)
          (OpenWord.tailBoundary g (.cons f hf p))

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
    Word.boundary (⟨a, ⟨a, g, .nil a⟩⟩ : Word C) = (0 : Raw C) := rfl

/-- The length-one boundary is the coend relation `gf - fg`, with the two different
base objects retained. This is the chain-level source of the closure trace relation. -/
theorem boundary_one {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b)
    (hf : 0 < f.weight) :
    Word.boundary (⟨a, ⟨b, g, .cons f hf (.nil b)⟩⟩ : Word C) =
      Finsupp.single ⟨b, ⟨b, g.comp f, .nil b⟩⟩ 1 -
        Finsupp.single ⟨a, ⟨a, f.comp g, .nil a⟩⟩ 1 := by
  simp [Word.boundary, OpenWord.tailBoundary]

end ExoticS4.Hochschild
