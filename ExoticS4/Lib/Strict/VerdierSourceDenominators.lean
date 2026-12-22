module

public import ExoticS4.Lib.Strict.VerdierEndComparison

/-! # Source fractions in the same completed page quotient

F 3163–3177. An ordinary denominator on the target can be moved to the
source after taking a power that depends on the numerator. Repeating this
operation clears any finite product without a uniform nilpotence bound.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.LowerWidth

open CategoryTheory Category Preadditive Limits

variable {C : Type*} [Category* C] [Preadditive C] {A B : C}

/-- Modulo postcomposition by the target arrow, the source acts by the
negative of the end difference (F 3163–3174). The chosen power therefore
factors through the target arrow in the ordinary category. -/
private theorem source_power_factor (u : End A) (v : End B) (n : ℕ) (x : A ⟶ B)
    (h : (endDifference u v)^[n] x = 0) :
    ∃ y : A ⟶ B, (u ^ n).asHom ≫ x = y ≫ v.asHom :=
  match n with
  | 0 => ⟨0, by simpa using h⟩
  | n + 1 =>
    let ⟨y, hy⟩ := source_power_factor u v n (endDifference u v x)
      (Function.iterate_succ_apply _ n x ▸ h)
    have eqn : ((u ^ n).asHom ≫ x) ≫ v.asHom - (u ^ (n + 1)).asHom ≫ x = y ≫ v.asHom := by
      simpa only [endDifference, comp_sub, pow_succ', End.mul_asHom, assoc] using hy
    ⟨(u ^ n).asHom ≫ x - y, by rw [sub_comp, ← eqn, sub_sub_cancel]⟩

private theorem source_power_kills (u : End A) (v : End B) (n : ℕ) (x : A ⟶ B)
    (h : (endDifference u v)^[n] x = 0) (hx : x ≫ v.asHom = 0) :
    (u ^ n).asHom ≫ x = 0 :=
  match n with
  | 0 => by simpa using h
  | n + 1 =>
    have hδ : endDifference u v x = -(u.asHom ≫ x) := by simp [endDifference, hx]
    have ih := source_power_kills u v n (endDifference u v x)
      (Function.iterate_succ_apply _ n x ▸ h) (by simp [hδ, assoc, hx])
    by simpa [hδ, pow_succ', assoc] using ih

/-- For a finite product of target tests, a source product clears a
numerator, and a numerator killed at the target is already source torsion
(F 3170–3177). The proof only compares each matching pair of end actions. -/
theorem move_targetDenominators {I : Type*} (u : I → End A) (v : I → End B)
    (h : ∀ i, NilpotentEndDifference (u i) (v i))
    (d : Submonoid.closure (Set.range v)) :
    let U := Submonoid.closure (Set.range u)
    (∀ x : A ⟶ B, ∃ (s : U) (y : A ⟶ B), s.val.asHom ≫ x = y ≫ d.val.asHom) ∧
    (∀ x : A ⟶ B, x ≫ d.val.asHom = 0 → ∃ s : U, s.val.asHom ≫ x = 0) :=
  let U := Submonoid.closure (Set.range u)
  let Test (e : End B) := (∀ x : A ⟶ B, ∃ (s : U) (y : A ⟶ B),
    s.val.asHom ≫ x = y ≫ e.asHom) ∧
    (∀ x : A ⟶ B, x ≫ e.asHom = 0 → ∃ s : U, s.val.asHom ≫ x = 0)
  have one : Test 1 := ⟨fun x => ⟨1, x, by simp⟩, fun x hx => ⟨1, by simpa using hx⟩⟩
  have single (i : I) : Test (v i) :=
    let s : U := ⟨u i, Submonoid.subset_closure (Set.mem_range_self i)⟩
    ⟨fun x =>
      let ⟨n, hn⟩ := h i x
      let ⟨y, hy⟩ := source_power_factor (u i) (v i) n x hn
      ⟨s ^ n, y, hy⟩,
     fun x hx =>
      let ⟨n, hn⟩ := h i x
      ⟨s ^ n, source_power_kills (u i) (v i) n x hn hx⟩⟩
  have product (e f : End B) (he : Test e) (hf : Test f) : Test (e * f) :=
    ⟨fun x =>
      let ⟨s, y, hs⟩ := he.1 x
      let ⟨t, z, ht⟩ := hf.1 y
      ⟨s * t, z, calc
        (t.val.asHom ≫ s.val.asHom) ≫ x = t.val.asHom ≫ y ≫ e.asHom := by rw [assoc, hs]
        _ = z ≫ f.asHom ≫ e.asHom := by rw [← assoc, ht, assoc]⟩,
     fun x hx =>
      let ⟨s, hs⟩ := he.2 (x ≫ f.asHom) (by simpa [assoc] using hx)
      let ⟨t, ht⟩ := hf.2 (s.val.asHom ≫ x) (by simpa [assoc] using hs)
      ⟨s * t, by simpa [assoc] using ht⟩⟩
  Submonoid.closure_induction (motive := fun e _ => Test e) (s := Set.range v)
    (fun _ ⟨i, hi⟩ => hi ▸ single i) one (fun e f _ _ => product e f) d.property

/-- Transport local nilpotence back along an intertwining target
isomorphism, in particular the canonical zero shift (F 3161–3164). -/
theorem nilpotentEndDifference_of_targetIso {B' : C} (u : End A) (v : End B) (w : End B')
    (e : B ≅ B') (hv : v.asHom ≫ e.hom = e.hom ≫ w.asHom) (h : NilpotentEndDifference u w) :
    NilpotentEndDifference u v := fun x =>
  have step (y : A ⟶ B) : endDifference u v y ≫ e.hom = endDifference u w (y ≫ e.hom) := by
    simp [endDifference, sub_comp, assoc, hv]
  have commute : Function.Semiconj (fun y => y ≫ e.hom) (endDifference u v) (endDifference u w) :=
    step
  let ⟨n, hn⟩ := h (x ≫ e.hom)
  ⟨n, (cancel_mono e.hom).mp (by simpa only [zero_comp] using (commute.iterate_right n x).trans hn)⟩

end ExoticS4.Strict.LowerWidth
