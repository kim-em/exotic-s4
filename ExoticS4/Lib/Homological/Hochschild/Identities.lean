module

public import ExoticS4.Lib.Homological.Hochschild.Boundary

/-!
# Checks on the cyclic bar signs

These are equalities of formal sums, before imposing tensor relations. In particular the
length-two square-zero check uses associativity of the *input* category, rather than
relations which impose square-zero by definition (paper X, lines 3980-3984).
-/

@[expose] public section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The three faces in bar length two, with their alternating signs. -/
theorem boundary_two {a b c : C.Obj} (g : Arrow C c a) (f : Arrow C a b)
    (hf : 0 < f.weight) (f' : Arrow C b c) (hf' : 0 < f'.weight) :
    Word.boundary (⟨a, ⟨c, g, .cons f hf (.cons f' hf' (.nil c))⟩⟩ : Word C) =
      Finsupp.single ⟨b, ⟨c, g.comp f, .cons f' hf' (.nil c)⟩⟩ 1 -
        Finsupp.single ⟨a, ⟨c, g, .cons (f.comp f') (Nat.add_pos_left hf _) (.nil c)⟩⟩ 1 +
          Finsupp.single ⟨a, ⟨b, f'.comp g, .cons f hf (.nil b)⟩⟩ 1 := by
  simp [Word.boundary, OpenWord.tailBoundary, OpenWord.prepend, Finsupp.mapDomain_sub,
    sub_sub_eq_add_sub, sub_add]

/-- The cyclic bar boundary squares to zero on a length-two word. -/
theorem boundary_sq_two {a b c : C.Obj} (g : Arrow C c a) (f : Arrow C a b)
    (hf : 0 < f.weight) (f' : Arrow C b c) (hf' : 0 < f'.weight) :
    rawBoundary C (Word.boundary
      (⟨a, ⟨c, g, .cons f hf (.cons f' hf' (.nil c))⟩⟩ : Word C)) = 0 := by
  simp [boundary_two, rawBoundary_single, boundary_one, Arrow.comp_assoc]
  simp only [Word.boundary, OpenWord.tailBoundary, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Arrow.comp_assoc]
  abel

end ExoticS4.Hochschild
