module

public import ExoticS4.Lib.Strict.TraceSlide
public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Strict.TracePushforward

/-!
# Finite words of disk passages

F l.1334–1340, 2564–2574. A path retains the specified primitive of each
letter and can be cut at any two marked gaps. For independent input
categories, the tensor passage uses the two original bank actions with
their Koszul signs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.Trace

open DGCat TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option allowUnsafeReducibility true in
attribute [local reducible] Bimodule.left

variable {k : Type} [CommRing k] {C : DGCat k} {P : Bimodule C C}

namespace DiskSlide

variable (S : DiskSlide P) {a b : C.Obj} {q : ℤ}

/-- A word of closed passages, with all intervening objects and total quantum
degree (F l.1334–1340). -/
inductive Word : C.Obj → C.Obj → ℤ → Type
  | nil (a : C.Obj) : Word a a 0
  | cons {a b c : C.Obj} {q r : ℤ} {f : DiskArrow a b q}
      (H : S.Passage f) (tail : Word b c r) : Word a c (q + r)

namespace Word

variable {S}

/-- Compose the coupons of the word in their original order (F l.1334–1340). -/
def arrow : {a b : C.Obj} → {q : ℤ} → S.Word a b q → DiskArrow a b q
  | _, _, _, .nil a => DiskArrow.id a
  | _, _, _, .cons (f := f) _ tail => tail.arrow.comp f

/-- Paste the Hom primitives of all the letters (F l.1334–1340, 1355–1361). -/
def passage : {a b : C.Obj} → {q : ℤ} → (w : S.Word a b q) → S.Passage w.arrow
  | _, _, _, .nil a => Passage.id a
  | _, _, _, .cons H tail => H.pasted tail.passage

/-- The two gaps that split a cyclic word into the indicated two paths give
the same class, with an explicit primitive in the original exterior (F l.2564–2574). -/
theorem cut_boundary (x : S.Word a b q) {r : ℤ} (y : S.Word b a r) :
    (complex P).d (x.passage.cut y.arrow) =
      S.reading (x.arrow.comp y.arrow) - S.reading (y.arrow.comp x.arrow) :=
  x.passage.cut_boundary y.arrow

/-- The class is invariant under rotating an arbitrary block of consecutive
letters, retaining the return word (F l.2564–2574). -/
theorem cut_class (x : S.Word a b q) {r : ℤ} (y : S.Word b a r) :
    S.readingClass (x.arrow.comp y.arrow) = S.readingClass (y.arrow.comp x.arrow) :=
  x.passage.cut_class y.arrow

end Word

/-- The local slide defect has the degree of the disk letter (F l.1337–1340). -/
theorem defect_deg (f : DiskArrow (C := C) a b q) : S.defect f ∈ (P.obj a b).deg 0 q :=
  sub_mem ((P.left a).actL_mem a b f.deg (S.deg a) (by omega) (by omega)) (S.returning_deg f)

/-- After a marked contraction, a zero projected defect yields the local
primitive over the same coefficient ring (F l.1337–1340, 1346–1350). -/
def passageOfRetract (f : DiskArrow (C := C) a b q) {E : GComplex k}
    (r : GComplex.DeformationRetract (P.obj a b) E) (h : r.project.f (S.defect f) = 0) :
    S.Passage f where
  val := r.homotopy (S.defect f)
  deg := r.homotopy_deg (S.defect_deg f)
  boundary := r.primitive (S.defect_closed f) h

/-- When the mixed coefficient retract has only degree-zero cohomology,
two choices for the fused Hom homotopy differ by the explicit degree-minus-two
contraction (F l.1337–1340, 1355–1361). -/
theorem fusionOfRetract {c : C.Obj} {r u : ℤ} {f : DiskArrow a b q} {g : DiskArrow b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) (Hgf : S.Passage (g.comp f))
    (v : DiskArrow c a u) {E : GComplex k} (R : GComplex.DeformationRetract (P.obj a c) E)
    (support : ∀ i j : ℤ, i ≠ 0 → E.deg i j = ⊥) :
    let Q := R.homotopy (Hgf.val - (Hf.pasted Hg).val)
    Hf.fusion g v Q ∈ (complex P).deg (-2) (q + r + u) ∧
      (complex P).d (Hf.fusion g v Q) =
        Hgf.cut v - Hf.cut (v.comp g) - Hg.cut (f.comp v) := by
  have h := R.primitive_difference support (show (-1 : ℤ) ≠ 0 by decide)
    Hgf.deg (Hf.pasted Hg).deg (Hgf.boundary.trans (Hf.pasted Hg).boundary.symm)
  exact ⟨Hf.fusion_deg g v h.1, Hf.fusion_boundary Hg Hgf v _ h.2⟩

section Product

variable {D : DGCat k} {Q : Bimodule D D} (T : DiskSlide Q)
  {a' b' : D.Obj} {r : ℤ}

/-- A disk letter supplied by two independent diagrams of possibly different
colours (F l.1283, 1334–1340). -/
def _root_.ExoticS4.Strict.Trace.DiskArrow.tensor
    (f : DiskArrow (C := C) a b q) (g : DiskArrow (C := D) a' b' r) :
    DiskArrow (C := C.tensor D) (a, a') (b, b') (q + r) where
  val := f.val ⊗ₜ[k] g.val
  deg := GComplex.tmul_mem_tensorDeg _ _ f.deg g.deg (by omega) rfl
  closed := by
    change ((C.Hom a b).tensor (D.Hom a' b')).d (f.val ⊗ₜ[k] g.val) = 0
    simp [GComplex.tensor_d_tmul, f.closed, g.closed]

/-- Independent exteriors are tensored before computing the cyclic word
(F l.1283, 1334–1340). -/
def tensor : DiskSlide (P.boxtimes Q) where
  app a := S.app a.1 ⊗ₜ[k] T.app a.2
  deg a := GComplex.tmul_mem_tensorDeg _ _ (S.deg a.1) (T.deg a.2) (by omega) (by omega)
  closed a := by
    change ((P.obj a.1 a.1).tensor (Q.obj a.2 a.2)).d (S.app a.1 ⊗ₜ[k] T.app a.2) = 0
    simp [GComplex.tensor_d_tmul, S.closed, T.closed]

/-- Paste two simultaneous passages on independent charts. The two summands
use the outgoing action on the second chart and the incoming action on the
first chart, respectively (F l.1283, 1334–1340). -/
def Passage.tensor {f : DiskArrow (C := C) a b q} {g : DiskArrow (C := D) a' b' r}
    (H : S.Passage f) (K : T.Passage g) : (S.tensor T).Passage (f.tensor g) := by
  let v := (Q.left a').actL a' b' g.val (T.app a')
  have hv : v ∈ (Q.obj a' b').deg 0 r :=
    (Q.left a').actL_mem a' b' g.deg (T.deg a') (by omega) (by omega)
  have hdv : (Q.obj a' b').d v = 0 := by
    simp [v, (Q.left a').d_actL, g.closed, T.closed, LinearMap.zero_apply]
  refine ⟨H.val ⊗ₜ[k] v + S.returning f ⊗ₜ[k] K.val, ?_, ?_⟩
  · exact add_mem (GComplex.tmul_mem_tensorDeg _ _ H.deg hv (by omega) rfl)
      (GComplex.tmul_mem_tensorDeg _ _ (S.returning_deg f) K.deg (by omega) rfl)
  · change ((P.obj a b).tensor (Q.obj a' b')).d
      (H.val ⊗ₜ[k] v + S.returning f ⊗ₜ[k] K.val) = _
    rw [map_add, GComplex.tensor_d_tmul, GComplex.tensor_d_tmul, hdv, S.returning_closed,
      (P.obj a b).sgn_deg 0 q _ (S.returning_deg f), H.boundary, K.boundary]
    change _ = (boxtimesActHom (P.left a) (Q.left a') (a, a') (b, b')).f
      ((f.val ⊗ₜ[k] g.val) ⊗ₜ[k] (S.app a ⊗ₜ[k] T.app a')) -
      (boxtimesRightActHom (P.right b) (Q.right b') (a, a') (b, b')).f
        ((S.app b ⊗ₜ[k] T.app b') ⊗ₜ[k] (f.val ⊗ₜ[k] g.val))
    erw [boxtimesActHom_tmul (P.left a) (Q.left a') (a, a') (b, b')
      f.val (T.app a') g.deg (S.deg a),
      boxtimesRightActHom_tmul (P.right b) (Q.right b') (a, a') (b, b')
        (S.app b) g.val (T.deg b') f.deg]
    simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul, tmul_zero, zero_tmul,
      add_zero, zero_add, DiskSlide.defect, sub_tmul, tmul_sub]
    change _ = ((P.left a).actL a b f.val (S.app a)) ⊗ₜ[k] v -
      S.returning f ⊗ₜ[k] T.returning g
    dsimp only [v]
    abel

end Product
end DiskSlide
end ExoticS4.Strict.Trace
