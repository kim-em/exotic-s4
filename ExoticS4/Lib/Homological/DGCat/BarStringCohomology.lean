module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar

/-!
# A fixed object string on the first bar page

The ordered word places each arrow in its suspended position before applying the
field Künneth equivalence of F l.3017–3019.
-/

@[expose] public section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k} (L : C.LeftModule)

/-- Insert the ordered arrow classes of a fixed object string. The last cap
remains a linear input. -/
noncomputable def stringTail : ∀ {m : ℕ} (a : Fin (m + 1) → C.Obj)
    (_ : ∀ j : Fin m, (C.Hom (a j.succ) (a j.castSucc)).H),
    (L.obj (a (Fin.last m))).H →ₗ[k] (barT L.cohomology m (a 0)).V
  | 0, _, _ => LinearMap.id
  | m + 1, a, x =>
    (barGen C.cohomologyCategory (barT L.cohomology m) (a 0) (a 1) (x 0)).comp
      (stringTail (Fin.tail a) (Fin.tail x))

/-- With the other classes fixed, each arrow contributes linearly to the ordered
bar word. This includes the first arrow and arbitrary later positions. -/
theorem exists_stringTail_slot {m : ℕ} (a : Fin (m + 1) → C.Obj)
    (x : ∀ j : Fin m, (C.Hom (a j.succ) (a j.castSucc)).H)
    (z : (L.obj (a (Fin.last m))).H) (j : Fin m) :
    ∃ ℓ : (C.Hom (a j.succ) (a j.castSucc)).H →ₗ[k] (barT L.cohomology m (a 0)).V,
      ∀ y, ℓ y = stringTail L a (Function.update x j y) z := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨(barGen C.cohomologyCategory (barT L.cohomology m) (a 0) (a 1)).flip
        (stringTail L (Fin.tail a) (Fin.tail x) z), fun y => ?_⟩
      simp only [stringTail, Function.update_self, Fin.tail_update_zero]
      rfl
    · obtain ⟨ℓ, hℓ⟩ := ih (Fin.tail a) (Fin.tail x) z j
      refine ⟨(barGen C.cohomologyCategory (barT L.cohomology m) (a 0) (a 1) (x 0)).comp ℓ,
        fun y => ?_⟩
      simp only [stringTail, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      exact congrArg (barGen C.cohomologyCategory (barT L.cohomology m) (a 0) (a 1) (x 0)) (hℓ y)

/-- Linear maps out of a length-`m` cohomology tail are determined by the pure
ordered words through all choices of the remaining `m` objects. -/
theorem stringTail_ext {m : ℕ} (c : C.Obj) {U : Type} [AddCommGroup U] [Module k U]
    {f g : (barT L.cohomology m c).V →ₗ[k] U}
    (h : ∀ (b : Fin m → C.Obj) x z, f (stringTail L (Fin.cons c b) x z) =
      g (stringTail L (Fin.cons c b) x z)) : f = g := by
  induction m generalizing c with
  | zero =>
    ext z
    exact h Fin.elim0 (fun j => Fin.elim0 j) z
  | succ m ih =>
    apply barStep_ext
    intro d u t
    let ins := barGen C.cohomologyCategory (barT L.cohomology m) c d u
    have eq : f.comp ins = g.comp ins := by
      apply ih d
      intro b x z
      exact h (Fin.cons d b) (Fin.cons u x) z
    exact LinearMap.congr_fun eq t

end ExoticS4.DGCat
