module

public import ExoticS4.Lib.Movie.FramedDiagram

/-! # Finite tensors of diagrams -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle

/-- The boundary type of a right-associated finite tensor (F l.1195–1196). -/
def tensorBoundary : {n : ℕ} → (Fin n → Type) → Type
  | 0, _ => Empty
  | _ + 1, C => C 0 ⊕ tensorBoundary (fun i => C i.succ)

/-- Separate the first member of a finite dependent family (F l.1195–1196). -/
def finSigmaSucc {n : ℕ} (C : Fin (n + 1) → Type) :
    C 0 ⊕ (Σ i : Fin n, C i.succ) ≃ Σ i, C i where
  toFun := Sum.elim (fun x => ⟨0, x⟩) (fun x => ⟨x.1.succ, x.2⟩)
  invFun := fun ⟨i, x⟩ => Fin.cases (fun x => Sum.inl x)
    (fun j x => Sum.inr ⟨j, x⟩) i x
  left_inv := by rintro (x | ⟨i, x⟩) <;> rfl
  right_inv := fun ⟨i, x⟩ => Fin.cases (fun _ => rfl) (fun _ _ => rfl) i x

/-- Identify every tensor boundary label with its original piece and local
label, without choosing a new port permutation (F l.1195–1196). -/
def tensorBoundaryEquiv : {n : ℕ} → (C : Fin n → Type) → tensorBoundary C ≃ Σ i, C i
  | 0, C => Equiv.equivOfIsEmpty Empty (Σ i : Fin 0, C i)
  | _ + 1, C => (Equiv.sumCongr (Equiv.refl _) (tensorBoundaryEquiv _)).trans
      (finSigmaSucc C)

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- The empty flat leaf starts the finite tensor. Its web has no arcs
and no ends (F l.1190–1196). -/
def emptyFlatDiagram (P : Gl2.Pigments R) (k : Type) : Diagram P k Empty :=
  .flat { E := Empty, web := ⟨Equiv.refl _, Function.Embedding.refl _⟩, shift := 0 }

/-- Tensor all pieces with their dependent boundary types (F l.1195–1196, 1283). -/
def tensorDiagrams : {n : ℕ} → {C : Fin n → Type} →
    ((i : Fin n) → Diagram P k (C i)) → Diagram P k (tensorBoundary C)
  | 0, _, _ => emptyFlatDiagram P k
  | _ + 1, _, D => .tensor (D 0) (tensorDiagrams (fun i => D i.succ))

/-- Present the same tensor with labels indexed by the original finite
family. The bijective reindexing closes no physical end (F l.1195–1196). -/
def indexedTensor {ι : Type} [Finite ι] {C : ι → Type}
    (D : (i : ι) → Diagram P k (C i)) : Diagram P k (Σ i, C i) :=
  let e := (Finite.equivFin ι).symm
  .close ((tensorBoundaryEquiv (fun i => C (e i))).trans
    (Equiv.sigmaCongrLeft e)).symm.toEmbedding (tensorDiagrams (fun i => D (e i)))

/-- Keep all but one tensor factor as the exterior of a local movie (F l.1195–1196, 1274–1275). -/
def tensorDiagramContext : {n : ℕ} → {C : Fin n → Type} →
    ((i : Fin n) → Diagram P k (C i)) → (i : Fin n) →
      DiagramContext P k (C i) (tensorBoundary C)
  | 0, _, _, i => i.elim0
  | _ + 1, C, D, i => Fin.cases (motive := fun j =>
      DiagramContext P k (C j) (tensorBoundary C))
    (.left .hole (tensorDiagrams (fun i => D i.succ)))
    (fun i => .right (D 0) (tensorDiagramContext (fun j => D j.succ) i)) i

/-- Inserting the original factor recovers the entire tensor (F l.1195–1196, 1274–1275). -/
theorem tensorDiagramContext_plug : {n : ℕ} → {C : Fin n → Type} →
    (D : (i : Fin n) → Diagram P k (C i)) → (i : Fin n) →
      (tensorDiagramContext D i).plug (D i) = tensorDiagrams D
  | 0, _, _, i => i.elim0
  | _ + 1, _, D, i => Fin.cases (motive := fun i =>
      (tensorDiagramContext D i).plug (D i) = tensorDiagrams D)
    rfl (fun i => congrArg (Diagram.tensor (D 0))
      (tensorDiagramContext_plug (fun j => D j.succ) i)) i

/-- The exterior of a local piece, including the bijective relabeling of the tensor boundary
(F l.1195–1196, 1274–1275). -/
def indexedTensorContext {ι : Type} [Finite ι] {C : ι → Type}
    (D : (i : ι) → Diagram P k (C i)) (i : Fin (Nat.card ι)) :
    DiagramContext P k (C ((Finite.equivFin ι).symm i)) (Σ j, C j) :=
  let e := (Finite.equivFin ι).symm
  .close ((tensorBoundaryEquiv (fun i => C (e i))).trans
    (Equiv.sigmaCongrLeft e)).symm.toEmbedding (tensorDiagramContext (fun j => D (e j)) i)

/-- Insertion into the indexed context recovers the original finite tensor
(F l.1195–1196, 1274–1275). -/
theorem indexedTensorContext_plug {ι : Type} [Finite ι] {C : ι → Type}
    (D : (i : ι) → Diagram P k (C i)) (i : Fin (Nat.card ι)) :
    (indexedTensorContext D i).plug (D ((Finite.equivFin ι).symm i)) = indexedTensor D :=
  let e := (Finite.equivFin ι).symm
  congrArg (Diagram.close ((tensorBoundaryEquiv (fun i => C (e i))).trans
    (Equiv.sigmaCongrLeft e)).symm.toEmbedding) (tensorDiagramContext_plug (fun j => D (e j)) i)

/-- The crossing indices of the finite tensor are the original leaf indices
(F l.1195–1196, 1283). -/
def tensorCrossingEquiv : {n : ℕ} → {C : Fin n → Type} →
    (D : (i : Fin n) → Diagram P k (C i)) →
    Fin (tensorDiagrams D).crossings ≃ Σ i, Fin (D i).crossings
  | 0, _, _ => Equiv.equivOfIsEmpty (Fin 0) _
  | _ + 1, _, D => finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl _) (tensorCrossingEquiv (fun i => D i.succ))).trans
        (finSigmaSucc (fun i => Fin (D i).crossings)))

/-- The tensor keeps the sign at every local crossing leaf (F l.1272–1283). -/
theorem crossingSign_tensorDiagrams : {n : ℕ} → {C : Fin n → Type} →
    (D : (i : Fin n) → Diagram P k (C i)) → (j : Σ i, Fin (D i).crossings) →
    Diagram.crossingSign (tensorDiagrams D) ((tensorCrossingEquiv D).symm j) =
      Diagram.crossingSign (D j.1) j.2
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | _ + 1, _, D, ⟨i, j⟩ =>
    Fin.cases (motive := fun i => ∀ j : Fin (D i).crossings,
      Diagram.crossingSign (tensorDiagrams D) ((tensorCrossingEquiv D).symm ⟨i, j⟩) =
        Diagram.crossingSign (D i) j)
      (fun j => by
        change Fin.addCases (motive := fun _ => CrossingSign) (Diagram.crossingSign (D 0))
          (Diagram.crossingSign (tensorDiagrams (fun i => D i.succ))) (Fin.castAdd _ j) = _
        exact Fin.addCases_left j)
      (fun i j => by
        change Fin.addCases (motive := fun _ => CrossingSign) (Diagram.crossingSign (D 0))
          (Diagram.crossingSign (tensorDiagrams (fun i => D i.succ)))
            (Fin.natAdd _ ((tensorCrossingEquiv (fun i => D i.succ)).symm ⟨i, j⟩)) = _
        rw [Fin.addCases_right]
        exact crossingSign_tensorDiagrams (fun i => D i.succ) ⟨i, j⟩) i j

/-- Index crossings of a finite tensor by the original pieces (F l.1195–1196, 1283). -/
def indexedTensorCrossingEquiv {ι : Type} [Finite ι] {C : ι → Type}
    (D : (i : ι) → Diagram P k (C i)) :
    Fin (indexedTensor D).crossings ≃ Σ i, Fin (D i).crossings :=
  let e := (Finite.equivFin ι).symm
  (tensorCrossingEquiv (fun i => D (e i))).trans
    (Equiv.sigmaCongrLeft e (β := fun i => Fin (D i).crossings))

/-- Reindexing the cuts of the tensor preserves its local crossing signs (F l.1272–1283). -/
theorem crossingSign_indexedTensor {ι : Type} [Finite ι] {C : ι → Type}
    (D : (i : ι) → Diagram P k (C i)) (j : Σ i, Fin (D i).crossings) :
    Diagram.crossingSign (indexedTensor D) ((indexedTensorCrossingEquiv D).symm j) =
      Diagram.crossingSign (D j.1) j.2 := by
  let e := (Finite.equivFin ι).symm
  let E := Equiv.sigmaCongrLeft e (β := fun i => Fin (D i).crossings)
  obtain ⟨i, rfl⟩ := E.surjective j
  change Diagram.crossingSign (tensorDiagrams (fun i => D (e i)))
    ((tensorCrossingEquiv (fun i => D (e i))).symm (E.symm (E i))) = _
  rw [E.symm_apply_apply]
  exact crossingSign_tensorDiagrams (fun i => D (e i)) i

end ExoticS4.Movie
