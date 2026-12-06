module

public import ExoticS4.Lib.Homological.Hochschild.Grading

/-!
# Ordered slot projections on positive cyclic chains

The maximal-length argument in X 4001–4007 uses the cyclic coefficient and the
weight of each bar slot separately. Projecting onto an ordered object string and
its slot weights respects multilinearity before taking homology.
-/

public noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The successive targets and weights of a positive bar path. -/
@[expose] def Path.slots {a b : C.Obj} : Path C a b → List (C.Obj × ℕ)
  | .nil _ => []
  | .cons (b := b) f _ p => (b, f.weight) :: p.slots

@[simp] theorem Path.slots_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).slots = p.slots ++ s.slots := by
  induction p <;> simp_all [Path.append, Path.slots]

/-- A based cyclic word records its base and cyclic coefficient weight first. -/
@[expose] def Word.slots (w : Word C) : List (C.Obj × ℕ) :=
  (w.1, w.2.coeff.weight) :: w.2.path.slots

private def rawSlotProject (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep] :
    Raw C →ₗ[k] Raw C :=
  Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Raw C)
    (if keep w.slots then Finsupp.single w 1 else 0)

@[simp] private theorem rawSlotProject_single (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep]
    (w : Word C) (r : k) :
    rawSlotProject keep (Finsupp.single w r) = if keep w.slots then Finsupp.single w r else 0 := by
  simp [rawSlotProject, smul_ite]

private theorem rawSlotProject_relation (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep]
    {x : Raw C} (hx : Relation C x) :
    ∃ slots, rawSlotProject keep x = if keep slots then x else 0 := by
  cases hx with
  | coeff_add f g hq p =>
    refine ⟨(cyclic C g p).slots, ?_⟩
    by_cases h : keep (cyclic C g p).slots <;>
      simp_all [Word.slots, cyclic, Arrow.add]
  | coeff_smul r f p =>
    refine ⟨(cyclic C f p).slots, ?_⟩
    by_cases h : keep (cyclic C f p).slots <;>
      simp_all [Word.slots, cyclic, Arrow.smul]
  | bar_add g p f f' hq hf hf' s =>
    refine ⟨(barSlot C g p f' hf' s).slots, ?_⟩
    by_cases h : keep (barSlot C g p f' hf' s).slots <;>
      simp_all [Word.slots, barSlot, cyclic, Path.slots, Arrow.add]
  | bar_smul r g p f hf s =>
    refine ⟨(barSlot C g p f hf s).slots, ?_⟩
    by_cases h : keep (barSlot C g p f hf s).slots <;>
      simp_all [Word.slots, barSlot, cyclic, Path.slots, Arrow.smul]

/-- Select the cyclic tensors with the indicated ordered slots, before taking homology. -/
def projectSlots (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep] :
    Chains C →ₗ[k] Chains C :=
  lift C ((relations C).mkQ ∘ₗ rawSlotProject keep) fun _ hx =>
    (rawSlotProject_relation keep hx).elim fun slots h => by
      simp only [LinearMap.comp_apply, h, apply_ite, relation_zero C hx, map_zero, ite_self]

@[simp] theorem projectSlots_tensor (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep]
    (w : Word C) :
    projectSlots keep (tensor C w) = if keep w.slots then tensor C w else 0 := by
  change (relations C).mkQ (rawSlotProject keep (Finsupp.single w 1)) = _
  by_cases h : keep w.slots <;> simp [h, tensor]

/-- The span of the tensors with one ordered sequence of objects and weights. -/
def slotComponent (slots : List (C.Obj × ℕ)) : Submodule k (Chains C) :=
  Submodule.span k {x | ∃ w : Word C, w.slots = slots ∧ tensor C w = x}

theorem projectSlots_of_mem (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep]
    {slots : List (C.Obj × ℕ)} {x : Chains C} (hx : x ∈ slotComponent slots) :
    projectSlots keep x = if keep slots then x else 0 := by
  by_cases h : keep slots
  · simpa only [ite_eq_left h, LinearMap.mem_eqLocus, LinearMap.id_apply] using
      (show slotComponent slots ≤ LinearMap.eqLocus (projectSlots keep) LinearMap.id from
        Submodule.span_le.2 fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          simp [hw, h]) hx
  · simpa only [ite_eq_right h, LinearMap.mem_ker] using
      (show slotComponent slots ≤ LinearMap.ker (projectSlots keep) from
        Submodule.span_le.2 fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          simp [hw, h]) hx

/-- Different ordered slot indices give an internal direct sum on cyclic chains. -/
theorem slotComponent_isInternal [DecidableEq C.Obj] :
    DirectSum.IsInternal (fun slots : List (C.Obj × ℕ) => slotComponent (C := C) slots) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro slots
    refine Submodule.disjoint_def.2 fun x hx hy => ?_
    have hker : (⨆ j, ⨆ (_ : j ≠ slots), slotComponent (C := C) j) ≤
        LinearMap.ker (projectSlots (· = slots)) :=
      iSup₂_le fun j hj y hy' => by
        simpa only [LinearMap.mem_ker, ite_eq_right hj] using projectSlots_of_mem (· = slots) hy'
    simpa only [LinearMap.mem_ker, projectSlots_of_mem (· = slots) hx, ite_true] using hker hy
  · exact eq_top_iff.2 fun x _ => mem_of_tensors _
      (fun w => Submodule.mem_iSup_of_mem w.slots
        (show tensor C w ∈ slotComponent w.slots from Submodule.subset_span ⟨w, rfl, rfl⟩)) x

/-- In maximal length, the component with coefficient weight zero and first bar
weight two is exactly the first internal face of the boundary (X 4001–4007).
This separates it from both cyclic endpoints and all later internal faces. -/
theorem first_internal_face {a b c e : C.Obj} (g : Arrow C e a) (hg : g.weight = 0)
    (f : Arrow C a b) (hf : f.weight = 1) (f' : Arrow C b c) (hf' : f'.weight = 1)
    (s : Path C c e) :
    projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
      (boundary C (tensor C (cyclic C g (.cons f (by omega) (.cons f' (by omega) s))))) =
    -tensor C (cyclic C g (.cons (f.comp f') (by simp [hf, hf']) s)) := by
  let keep : List (C.Obj × ℕ) → Prop := fun slots => (slots.take 2).map Prod.snd = [0, 2]
  have htail : (projectSlots keep).comp (evalPrefix (.cons f (by omega) (.nil b))) = 0 :=
    Finsupp.lhom_ext fun w r => by
      simp [keep, Word.slots, cyclic, Path.append, Path.slots, hf]
  have hz : projectSlots keep
      (tailEval g (.cons f (by omega) (.nil b)) (.cons f' (by omega) s)) = 0 :=
    LinearMap.congr_fun htail (OpenWord.tailBoundary g (.cons f' (by omega) s))
  change projectSlots keep (boundary C _) = _
  rw [boundary_tensor, boundaryEval_eq, tailEval_cons]
  simp only [map_sub, Path.append, hz, sub_zero]
  have hfirst : firstEval (cyclic C g (.cons f (by omega) (.cons f' (by omega) s))) =
      tensor C (cyclic C (g.comp f) (.cons f' (by omega) s)) := rfl
  rw [hfirst]
  simp [keep, headTensor, OpenWord.contract, Word.slots, cyclic, Path.append, Path.slots,
    hg, hf, hf']

end ExoticS4.Hochschild
