import ExoticS4.Paper.PlanarHom.TensorModel

/-!
# The empty-spine regression for U14

The legacy interface accepted a vanishing cut with a nonzero formal Alexander–Whitney value.
For the repaired interpretation the empty basis word gives a nonzero cohomology class.
See X, lines 4039–4057 and 4115–4127.
-/

namespace ExoticS4.PlanarHom

open ExoticS4

noncomputable section

private def emptySpine : Spine PEmpty where
  k := PEmpty.elim
  ι x := PEmpty.elim x.1.1
  ι_ι x := PEmpty.elim x.1.1
  ι_edge x := PEmpty.elim x.1.1

private def emptyWord : emptySpine.Word where
  bar e := PEmpty.elim e
  ne_nil e := PEmpty.elim e
  chain e := PEmpty.elim e
  digon x := PEmpty.elim x.1.1

private theorem eq_emptyWord (w : emptySpine.Word) : w = emptyWord :=
  Spine.Word.ext (funext fun e => PEmpty.elim e)

private abbrev zeroComplex (k : Type) [Field k] : GComplex k :=
  GComplex.ofModule (Fin 0 → k)

private theorem zeroComplex_eq (k : Type) [Field k] (x y : (zeroComplex k).V) : x = y :=
  funext fun i => Fin.elim0 i

private theorem zeroComplex_deg (k : Type) [Field k] (h q : ℤ) :
    (zeroComplex k).deg h q = ⊥ := by
  ext x
  rw [zeroComplex_eq k x 0]
  simp

-- The fields of the pre-repair interfaces are frozen here for the regression.
private structure LegacyCutComplexModel (k : Type) [Field k] {E : Type} [Fintype E] [DecidableEq E]
    (S : Spine E) where
  C : GComplex k
  A : GComplex k
  incl : GComplex.Hom A C
  incl_injective : Function.Injective incl.f
  incl_deg : ∀ h q a, incl.f a ∈ C.deg h q → a ∈ A.deg h q
  deg_neg : ∀ h q : ℤ, h + q < 0 → C.deg h q = ⊥
  zero : (S.Word →₀ k) →ₗ[k] C.V
  deg_zero : ∀ h q : ℤ, h + q = 0 → ∀ x ∈ C.deg h q, ∃ z, zero z = x
  sign : S.Word → E × Bool → kˣ
  face : C.V →ₗ[k] (S.Bars →₀ k)
  face_d : ∀ z, face (C.d (zero z)) = Spine.endBoundary (fun w P => (sign w P : k)) z
  face_incl : ∀ a F, ¬ S.Respects F → face (incl.f a) F = 0
  word_mem : ∀ w : S.Word, S.Respects w.bar → zero (Finsupp.single w 1) ∈ LinearMap.range incl.f

private structure LegacyCutComplexTensorModel (k : Type) [Field k] {E : Type} [Fintype E] [DecidableEq E]
    (S : Spine E) extends LegacyCutComplexModel k S where
  τ : ∀ e, Fin (S.k e) → ℕ
  nonInterleaving : ∀ e, NonInterleaving (τ e)
  respects_iff : ∀ w : S.Word, S.Respects w.bar ↔ w.Preserves τ
  zero_deg : ∀ w : S.Word, zero (Finsupp.single w 1) ∈ C.deg (-w.len) w.len
  crossSign : S.Word → E → ℕ → kˣ
  cross : C.V →ₗ[k] ((S.Bars × E × ℕ) →₀ k)
  cross_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) →
    cross (C.d (zero z)) = Spine.crossBoundary τ (fun w e i => (crossSign w e i : k)) z
  P : GComplex k
  aw : (S.Word →₀ k) →ₗ[k] P.V
  aw_d : ∀ z : S.Word →₀ k, (∀ w ∈ z.support, w.Preserves τ) → C.d (zero z) = 0 →
    P.d (aw z) = 0
  aw_unsorted : ∀ w : S.Word, w.Preserves τ → ¬ w.Sorted τ → aw (Finsupp.single w 1) = 0
  aw_deg : ∀ w : S.Word, aw (Finsupp.single w 1) ∈ P.deg (-w.len) w.len
  aw_indep : ∀ c : S.Word →₀ k, (∀ w ∈ c.support, w.Sorted τ ∧ w.Preserves τ) → aw c = 0 →
    c = 0
  bs : P.BrundanStroppelBound

/-- The old statement holds with zero chain complexes and scalar target. The formal
comparison sees the empty word, even though both of its source complexes are zero. -/
private def legacyVacuumErasure (k : Type) [Field k] :
    LegacyCutComplexTensorModel k emptySpine where
  C := zeroComplex k
  A := zeroComplex k
  incl := GComplex.Hom.id _
  incl_injective := fun _ _ h => h
  incl_deg := fun _ _ _ h => h
  deg_neg h q _ := zeroComplex_deg k h q
  zero := 0
  deg_zero _ _ _ x _ := ⟨0, zeroComplex_eq k _ x⟩
  sign _ P := PEmpty.elim P.1
  face := 0
  face_d z := by classical simp [Spine.endBoundary]
  face_incl := fun _ _ _ => rfl
  word_mem := fun _ _ => ⟨0, zeroComplex_eq k _ _⟩
  τ e := PEmpty.elim e
  nonInterleaving e := PEmpty.elim e
  respects_iff _ := ⟨fun _ e => PEmpty.elim e, fun _ e => PEmpty.elim e⟩
  zero_deg w := Submodule.zero_mem _
  crossSign _ := PEmpty.elim
  cross := 0
  cross_d z _ := by classical simp [Spine.crossBoundary]
  P := GComplex.unit k
  aw := Finsupp.lapply emptyWord
  aw_d := fun _ _ _ => rfl
  aw_unsorted w _ hn := (hn fun e => PEmpty.elim e).elim
  aw_deg w := by
    simp only [Spine.Word.len, Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
    exact trivial
  aw_indep c _ hc := Finsupp.ext fun w => by
    change c emptyWord = (0 : k) at hc
    rwa [eq_emptyWord w]
  bs _ _ _ hh x hx _ :=
    GComplex.eq_zero_of_mem_ofModule_deg (k := k) k (fun hq => (ne_of_lt hh) hq.1) hx

/-- The legacy model assigns the value one to the formal vacuum while the cut erases it. -/
example (k : Type) [Field k] :
    let M := legacyVacuumErasure k
    M.zero (Finsupp.single emptyWord 1) = 0 ∧ M.aw (Finsupp.single emptyWord 1) ≠ 0 := by
  refine ⟨rfl, ?_⟩
  change (Finsupp.single emptyWord (1 : k)) emptyWord ≠ 0
  rw [Finsupp.single_eq_same]
  exact one_ne_zero

/-- The same zero cut cannot supply the new word realization. -/
example (k : Type) [Field k] :
    IsEmpty (CutComplexModel k emptySpine (zeroComplex k) (zeroComplex k)) :=
  ⟨fun M => (show (1 : k) ≠ 0 from one_ne_zero) (by
    have hz : M.zero (Finsupp.single emptyWord 1) = M.zero 0 := zeroComplex_eq k _ _
    simpa using congrArg (fun x => x emptyWord) (M.zero_injective hz))⟩

/-- The repaired comparison keeps the empty word as a nonzero class in the marked cut. -/
example {k : Type} [Field k] {C A : GComplex k}
    (M : CutComplexTensorModel k emptySpine C A []) :
    C.Hdeg 0 0 ≠ ⊥ := by
  let z : emptySpine.Word →₀ k := Finsupp.single emptyWord 1
  have hne : M.zero z ≠ 0 := by
    intro hz
    have hz' := M.zero_injective (hz.trans (map_zero M.zero).symm)
    simpa [z] using congrArg (fun x => x emptyWord) hz'
  have hdeg : M.zero z ∈ C.deg 0 0 := by
    simpa [z, Spine.Word.len] using M.zero_deg emptyWord
  have hd : C.d (M.zero z) = 0 := by
    have h := C.d_deg _ _ _ hdeg
    rwa [M.deg_h _ _ (by omega), Submodule.mem_bot] at h
  intro hvanish
  have hcls : C.cls (M.zero z) hd ∈ C.Hdeg 0 0 :=
    GComplex.mem_Hdeg.2 ⟨_, hd, hdeg, rfl⟩
  rw [hvanish, Submodule.mem_bot] at hcls
  obtain ⟨y, hy⟩ := (GComplex.cls_eq_zero_iff hd).1 hcls
  obtain ⟨y', hy', hdy'⟩ := GComplex.exists_homogeneous_primitive hdeg y hy
  rw [M.deg_neg _ _ (by omega), Submodule.mem_bot] at hy'
  rw [hy', map_zero] at hdy'
  exact hne hdy'.symm

end

end ExoticS4.PlanarHom
