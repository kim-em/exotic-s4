/- Reordering a finite collection of planar pieces (F l.1195–1196, 1274–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramReorder
public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration
public import ExoticS4.Lib.Movie.FiniteDiagramTensor

/-! # Reordering finite tensor products with fixed physical labels -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Equiv Gl2.Tangle

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- The arcs of the first smoothing retain their original piece and arc labels
(F l.1195–1196, 1274–1283). -/
def tensorArcEquiv : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (tensorDiagrams d).smoothing.E ≃ Σ i, (d i).smoothing.E
  | 0, _, d => equivOfIsEmpty Empty (Σ i : Fin 0, (d i).smoothing.E)
  | _ + 1, _, d => (sumCongr (Equiv.refl _) (tensorArcEquiv (fun i => d i.succ))).trans
      (finSigmaSucc (fun i => (d i).smoothing.E))

/-- The crossings retain their original piece and crossing labels (F l.1274–1283). -/
def tensorCrossingIndex : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (tensorDiagrams d).Crossing ≃ Σ i, (d i).Crossing
  | 0, _, d => equivOfIsEmpty Empty (Σ i : Fin 0, (d i).Crossing)
  | _ + 1, _, d => (sumCongr (Equiv.refl _) (tensorCrossingIndex (fun i => d i.succ))).trans
      (finSigmaSucc (fun i => (d i).Crossing))

/-- In the first smoothing each successor is the successor in its original piece
(F l.1195–1196). -/
theorem tensorArcEquiv_next : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (a : (tensorDiagrams d).smoothing.E) →
    tensorArcEquiv d ((tensorDiagrams d).smoothing.web.next a) =
      ⟨(tensorArcEquiv d a).1, (d (tensorArcEquiv d a).1).smoothing.web.next (tensorArcEquiv d a).2⟩
  | 0, _, _, a => a.elim
  | _ + 1, _, d, a => by
    change (d 0).smoothing.E ⊕ (tensorDiagrams (fun i => d i.succ)).smoothing.E at a
    rcases a with a | a
    · rfl
    · exact congrArg (fun s => (⟨s.1.succ, s.2⟩ : Σ i, (d i).smoothing.E))
        (tensorArcEquiv_next (fun i => d i.succ) a)

/-- Every outgoing end is at the original arc of its piece (F l.1195–1196). -/
theorem tensorArcEquiv_out : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (c : tensorBoundary C) →
    tensorArcEquiv d ((tensorDiagrams d).smoothing.web.out c) =
      ⟨(tensorBoundaryEquiv C c).1,
        (d (tensorBoundaryEquiv C c).1).smoothing.web.out (tensorBoundaryEquiv C c).2⟩
  | 0, _, _, c => c.elim
  | _ + 1, _, _, Sum.inl _ => rfl
  | _ + 1, _, d, Sum.inr c =>
      congrArg (fun s => (⟨s.1.succ, s.2⟩ : Σ i, (d i).smoothing.E))
        (tensorArcEquiv_out (fun i => d i.succ) c)

/-- The two arcs at a crossing remain the two arcs of the original piece
(F l.1274–1283). -/
theorem tensorArcEquiv_pair : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (c : (tensorDiagrams d).Crossing) →
    let q := tensorCrossingIndex d c
    Prod.map (tensorArcEquiv d) (tensorArcEquiv d) ((tensorDiagrams d).pair c) =
      Prod.map (Sigma.mk q.1) (Sigma.mk q.1) ((d q.1).pair q.2)
  | 0, _, _, c => c.elim
  | n + 1, _, d, c => by
    change (d 0).Crossing ⊕ (tensorDiagrams (fun i => d i.succ)).Crossing at c
    rcases c with c | c
    · rfl
    · let g (s : Σ i : Fin n, (d i.succ).smoothing.E) : Σ i, (d i).smoothing.E := ⟨s.1.succ, s.2⟩
      exact congrArg (Prod.map g g) (tensorArcEquiv_pair (fun i => d i.succ) c)

/-- The base homological degree of each original crossing (F l.1281–1283). -/
theorem tensorCrossingIndex_base : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (c : (tensorDiagrams d).Crossing) →
    let q := tensorCrossingIndex d c
    (tensorDiagrams d).base c = (d q.1).base q.2
  | 0, _, _, c => c.elim
  | _ + 1, _, d, c => by
    change (d 0).Crossing ⊕ (tensorDiagrams (fun i => d i.succ)).Crossing at c
    rcases c with c | c
    · rfl
    · exact tensorCrossingIndex_base (fun i => d i.succ) c

/-- The tensor adds the stored shifts of the same original pieces (F l.1276–1283). -/
theorem tensorSmoothing_shift : {n : ℕ} → {C : Fin n → Type} → (d : ∀ i, Diagram P k (C i)) →
    (tensorDiagrams d).smoothing.shift = ∑ i, (d i).smoothing.shift
  | 0, _, _ => (Fin.sum_univ_zero _).symm
  | _ + 1, _, d => (congrArg ((d 0).smoothing.shift + ·)
      (tensorSmoothing_shift (fun i => d i.succ))).trans
        (Fin.sum_univ_succ (fun i => (d i).smoothing.shift)).symm

open Classical in
/-- Plugging a local diagram substitutes exactly its factor in the finite tensor
(F l.1195–1196, 1274–1275). -/
theorem tensorDiagramContext_plug_update : {n : ℕ} → {C : Fin n → Type} →
    (d : ∀ i, Diagram P k (C i)) → (i : Fin n) → (X : Diagram P k (C i)) →
    (tensorDiagramContext d i).plug X = tensorDiagrams (Function.update d i X)
  | 0, _, _, i, _ => i.elim0
  | n + 1, C, d, i, X => by
    revert X
    refine Fin.cases (motive := fun j => ∀ X, (tensorDiagramContext d j).plug X =
      tensorDiagrams (Function.update d j X)) ?_ (fun j => ?_) i
    · intro X
      rfl
    · intro X
      change Diagram.tensor (d 0) ((tensorDiagramContext (fun a => d a.succ) j).plug X) =
        Diagram.tensor (Function.update d j.succ X 0)
          (tensorDiagrams (fun a => Function.update d j.succ X a.succ))
      congr 1
      rw [tensorDiagramContext_plug_update]
      apply congrArg tensorDiagrams
      funext a
      by_cases h : a = j
      · subst a
        exact (Function.update_self j X (fun a : Fin n => d a.succ)).trans
          (Function.update_self j.succ X d).symm
      · exact (Function.update_of_ne h X (fun z : Fin n => d z.succ)).trans
          (Function.update_of_ne ((Fin.succ_injective n).ne h) X d).symm

section OrderedTensor

variable {ι : Type} {C : ι → Type} {n m : ℕ} (d : ∀ i, Diagram P k (C i))

/-- Tensor in a specified order, retaining the original indexed boundary labels
(F l.1195–1196, 1274–1283). -/
def tensorInOrder (e : Fin n ≃ ι) : Diagram P k (Σ i, C i) :=
  .close ((tensorBoundaryEquiv (fun i => C (e i))).trans (sigmaCongrLeft e)).symm.toEmbedding
    (tensorDiagrams (fun i => d (e i)))

/-- The original arc labels, independent of the chosen tensor order (F l.1195–1196). -/
def tensorInOrderArc (e : Fin n ≃ ι) : (tensorInOrder d e).smoothing.E ≃ Σ i, (d i).smoothing.E :=
  (tensorArcEquiv (fun i => d (e i))).trans (sigmaCongrLeft (β := fun i => (d i).smoothing.E) e)

/-- The original crossing labels, independent of the chosen tensor order
(F l.1274–1283). -/
def tensorInOrderCrossing (e : Fin n ≃ ι) : (tensorInOrder d e).Crossing ≃ Σ i, (d i).Crossing :=
  (tensorCrossingIndex (fun i => d (e i))).trans (sigmaCongrLeft (β := fun i => (d i).Crossing) e)

open Classical in
/-- The same substitution statement with the original physical boundary kept as an indexed
sum (F l.1195–1196, 1274–1275). -/
theorem indexedTensorContext_plug_update {ι : Type} [Finite ι] {C : ι → Type}
    (d : ∀ i, Diagram P k (C i)) (i : Fin (Nat.card ι))
    (X : Diagram P k (C ((Finite.equivFin ι).symm i))) :
    (indexedTensorContext d i).plug X =
      tensorInOrder (Function.update d ((Finite.equivFin ι).symm i) X)
        (Finite.equivFin ι).symm := by
  let e := (Finite.equivFin ι).symm
  have h : Function.update (fun j => d (e j)) i X =
      (fun j => Function.update d (e i) X (e j)) := by
    funext j
    by_cases he : j = i
    · subst j
      exact (Function.update_self i X (fun j => d (e j))).trans
        (Function.update_self (e i) X d).symm
    · exact (Function.update_of_ne he X (fun j => d (e j))).trans
        (Function.update_of_ne (e.injective.ne he) X d).symm
  let f := ((tensorBoundaryEquiv (fun j => C (e j))).trans (sigmaCongrLeft e)).symm.toEmbedding
  exact congrArg (Diagram.close f)
    ((tensorDiagramContext_plug_update (fun j => d (e j)) i X).trans (congrArg tensorDiagrams h))

private theorem tensorInOrder_next (e : Fin n ≃ ι) (a : (tensorInOrder d e).smoothing.E) :
    let b := tensorInOrderArc d e a
    tensorInOrderArc d e ((tensorInOrder d e).smoothing.web.next a) =
      ⟨b.1, (d b.1).smoothing.web.next b.2⟩ :=
  congrArg (sigmaCongrLeft (β := fun i => (d i).smoothing.E) e)
    (tensorArcEquiv_next (fun i => d (e i)) a)

private theorem tensorInOrder_out (e : Fin n ≃ ι) (c : Σ i, C i) :
    tensorInOrderArc d e ((tensorInOrder d e).smoothing.web.out c) =
      ⟨c.1, (d c.1).smoothing.web.out c.2⟩ := by
  let b := (tensorBoundaryEquiv (fun i => C (e i))).trans (sigmaCongrLeft e)
  have h := congrArg (sigmaCongrLeft (β := fun i => (d i).smoothing.E) e)
    (tensorArcEquiv_out (fun i => d (e i)) (b.symm c))
  exact h.trans (congrArg (fun s : Σ i, C i =>
    (⟨s.1, (d s.1).smoothing.web.out s.2⟩ : Σ i, (d i).smoothing.E))
    (b.apply_symm_apply c))

private theorem tensorInOrder_pair (e : Fin n ≃ ι) (c : (tensorInOrder d e).Crossing) :
    let q := tensorInOrderCrossing d e c
    Prod.map (tensorInOrderArc d e) (tensorInOrderArc d e) ((tensorInOrder d e).pair c) =
      Prod.map (Sigma.mk q.1) (Sigma.mk q.1) ((d q.1).pair q.2) :=
  congrArg (Prod.map (sigmaCongrLeft (β := fun i => (d i).smoothing.E) e)
    (sigmaCongrLeft (β := fun i => (d i).smoothing.E) e))
    (tensorArcEquiv_pair (fun i => d (e i)) c)

private theorem tensorInOrder_base (e : Fin n ≃ ι) (c : (tensorInOrder d e).Crossing) :
    let q := tensorInOrderCrossing d e c
    (tensorInOrder d e).base c = (d q.1).base q.2 := tensorCrossingIndex_base (fun i => d (e i)) c

/-- The first smoothings agree in the physical labels (F l.1195–1196, 1274–1283). -/
theorem tensorInOrder_relabel (e : Fin n ≃ ι) (e' : Fin m ≃ ι) :
    (tensorInOrder d e).smoothing.relabel
        ((tensorInOrderArc d e).trans (tensorInOrderArc d e').symm) =
      (tensorInOrder d e').smoothing := by
  let a := tensorInOrderArc d e
  let b := tensorInOrderArc d e'
  refine (Diagram.relabel_eq_iff _).mpr ⟨fun s => b.injective ?_, fun c => b.injective ?_, ?_⟩
  · simp only [Equiv.trans_apply, b, tensorInOrder_next, Equiv.apply_symm_apply]
    exact congrArg (fun q : Σ i, (d i).smoothing.E =>
      (⟨q.1, (d q.1).smoothing.web.next q.2⟩ : Σ i, (d i).smoothing.E))
      (b.apply_symm_apply (a s))
  · simp only [Equiv.trans_apply, Equiv.apply_symm_apply, b, tensorInOrder_out]
  · change (tensorDiagrams (fun i => d (e i))).smoothing.shift =
      (tensorDiagrams (fun i => d (e' i))).smoothing.shift
    rw [tensorSmoothing_shift, tensorSmoothing_shift]
    exact Fintype.sum_equiv (e.trans e'.symm) _ _ (fun x =>
      congrArg (fun i => (d i).smoothing.shift) (e'.apply_symm_apply (e x)).symm)

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Reorder the vertex factors without changing the exterior or the retained physical
boundary labels. The resulting `Reordering.iso` uses the inversion sign of the two
orders at every smoothing (F l.1195–1196, 1274–1283). -/
def tensorInOrderReordering {B E : Type} (e : Fin n ≃ ι) (e' : Fin m ≃ ι)
    (θ : Perm ((Σ i, C i) ⊕ E)) (f : B ↪ (Σ i, C i) ⊕ E) (X : FoamCat P k E) :
    (Diagram.compose θ f (tensorInOrder d e) (.flat X)).Reordering
      (Diagram.compose θ f (tensorInOrder d e') (.flat X)) :=
  let D := tensorInOrder d e
  let D' := tensorInOrder d e'
  let a := (tensorInOrderArc d e).trans (tensorInOrderArc d e').symm
  let c := (tensorInOrderCrossing d e).trans (tensorInOrderCrossing d e').symm
  { left := .refl _
    right := .refl _
    arc := sumCongr a (Equiv.refl X.E)
    smoothing := by
      have h := (Diagram.relabel_eq_iff a).mp (tensorInOrder_relabel d e e')
      have hw : D.smoothing.web.relabel a = D'.smoothing.web :=
        Web.ext (Equiv.ext fun x => (h.1 (a.symm x)).symm.trans
          (congrArg D'.smoothing.web.next (a.apply_symm_apply x)))
          (Function.Embedding.ext fun b => (h.2.1 b).symm)
      have hq := h.2.2
      change (⟨_, (((D.smoothing.web.tensor X.web).reglue θ).reindex f).relabel
        (sumCongr a (Equiv.refl X.E)), D.smoothing.shift + X.shift⟩ : FoamCat P k B) =
          ⟨_, ((D'.smoothing.web.tensor X.web).reglue θ).reindex f, D'.smoothing.shift + X.shift⟩
      rw [← Web.reindex_relabel, ← Web.reglue_relabel, Web.tensor_relabel_left, hw, hq]
    crossing := sumCongr c (Equiv.refl Empty)
    pair := by
      rintro (j | j)
      · let b := tensorInOrderArc d e'
        have hpair : Prod.map a a (D.pair j) = D'.pair (c j) := by
          apply b.injective.prodMap b.injective
          have h := tensorInOrder_pair d e j
          have h' := tensorInOrder_pair d e' (c j)
          have hc : tensorInOrderCrossing d e' (c j) = tensorInOrderCrossing d e j :=
            (tensorInOrderCrossing d e').apply_symm_apply _
          dsimp only at h h'
          rw [hc] at h'
          simpa only [Prod.map_map, Function.comp_def, a, b, Equiv.trans_apply,
            Equiv.apply_symm_apply] using h.trans h'.symm
        exact congrArg (fun p => s(Sum.inl p.1, Sum.inl p.2)) hpair.symm
      · exact j.elim
    base := by
      rintro (j | j)
      · have h := tensorInOrder_base d e j
        have h' := tensorInOrder_base d e' (c j)
        have hc : tensorInOrderCrossing d e' (c j) = tensorInOrderCrossing d e j :=
          (tensorInOrderCrossing d e').apply_symm_apply _
        dsimp only at h h'
        rw [hc] at h'
        exact h'.trans h.symm
      · exact j.elim }

end OrderedTensor

end ExoticS4.Movie
