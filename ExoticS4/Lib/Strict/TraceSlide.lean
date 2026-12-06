module

public import ExoticS4.Lib.Strict.TraceMap

/-!
# Sliding closed words in the normalized cyclic complex

F l.1334–1340, 2564–2574, 2590–2598. A slide at each object and its
naturality homotopy on a closed disk letter give a primitive for changing
the cut. The primitive comparing fusion with two successive cut changes
retains both the length-two cyclic face and the Hom primitive of the paste.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.Trace

open DGCat TensorProduct

set_option allowUnsafeReducibility true in
attribute [local reducible] Bimodule.left

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C : DGCat k} (P : Bimodule C C)

private theorem sign_zero {A : GComplex k} {q : ℤ} {f : A.V} (hf : f ∈ A.deg 0 q) :
    A.sgn f = f := by
  simpa using A.sgn_deg 0 q f hf

/-- The homogeneous degree-zero bar slot has no Koszul sign in the cyclic
face, even when the coefficient is a homotopy (F l.2564–2574). -/
theorem d_insertOne_even (a b : C.Obj) {q j r : ℤ}
    {f : (C.Hom b a).V} {x : (P.obj a b).V}
    (hf : f ∈ (C.Hom b a).deg 0 q) (hdf : (C.Hom b a).d f = 0)
    (hx : x ∈ (P.obj a b).deg j r) :
    (complex P).d (insertOne P a b f x) =
      -insertOne P a b f ((P.obj a b).d x) +
        (insertZero P a ((P.left a).actL b a f x) -
          insertZero P b ((P.right b).actR b a x f)) := by
  rw [complex_d_insertOne P a b hf hx, hdf, sign_zero hf]
  simp [insertOne, prepend]

private theorem insertOne_sub (a b : C.Obj) (f : (C.Hom b a).V)
    (x y : (P.obj a b).V) :
    insertOne P a b f (x - y) = insertOne P a b f x - insertOne P a b f y := by
  simp [insertOne, prepend, tmul_sub, map_sub]

private theorem insertOne_zero (a b : C.Obj) (f : (C.Hom b a).V) :
    insertOne P a b f 0 = 0 := by
  simp [insertOne, prepend]

/-- The normalized length-two chain `[f|g;x]` at base `a` (F l.2564–2574). -/
def insertTwo (a b c : C.Obj) (f : (C.Hom b a).V) (g : (C.Hom c b).V)
    (x : (P.obj a c).V) : Chains P :=
  normalize P (GComplex.sumIncl (rawLayerComplex P) 2
    (rawGen P 1 a b f (barGen C (P.left a).obj b c g x)))

/-- A degree-zero arrow contributes one suspension to a cyclic tensor
(F l.1334–1340, 2564–2574). -/
theorem insertOne_mem_even (a b : C.Obj) {q j r : ℤ} {f : (C.Hom b a).V}
    {x : (P.obj a b).V} (hf : f ∈ (C.Hom b a).deg 0 q)
    (hx : x ∈ (P.obj a b).deg j r) :
    insertOne P a b f x ∈ (complex P).deg (j - 1) (q + r) := by
  have h : (normalizeChainHom P).f (GComplex.sumIncl (rawLayerComplex P) 1
      (rawGen P 0 a b f x)) = insertOne P a b f x := by
    change normalize P (GComplex.sumIncl _ 1 (rawGen P 0 a b f x)) = _
    rw [normalize_incl, normalizeLayer_rawGen]
    rfl
  rw [← h]
  exact (normalizeChainHom P).deg_le _ _ (GComplex.sumIncl_mem _ 1
    (GComplex.sumIncl_mem (fun a => barT (P.left a) 1 a) a
      (barGen_mem (barT (P.left a) 0) a b (h₁ := -1)
        (by simpa using hf) hx (by omega) rfl)))

/-- A pair of degree-zero arrows contributes two suspensions
(F l.1334–1340, 2564–2574). -/
theorem insertTwo_mem_even (a b c : C.Obj) {q r j u : ℤ}
    {f : (C.Hom b a).V} {g : (C.Hom c b).V} {x : (P.obj a c).V}
    (hf : f ∈ (C.Hom b a).deg 0 q) (hg : g ∈ (C.Hom c b).deg 0 r)
    (hx : x ∈ (P.obj a c).deg j u) :
    insertTwo P a b c f g x ∈ (complex P).deg (j - 2) (q + r + u) := by
  have ht : barGen C (P.left a).obj b c g x ∈ (barT (P.left a) 1 b).deg (j - 1) (r + u) :=
    barGen_mem (P.left a).obj b c (h₁ := -1) (by simpa using hg) hx (by omega) rfl
  exact (normalizeChainHom P).deg_le _ _ (GComplex.sumIncl_mem _ 2
    (GComplex.sumIncl_mem (fun a => barT (P.left a) 2 a) a
      (barGen_mem (barT (P.left a) 1) a b (h₁ := -1)
        (by simpa using hf) ht (by omega) (by omega))))

/-- The three signed faces for two closed homological degree-zero arrows
and a closed coefficient (F l.2564–2574). -/
theorem d_insertTwo_even (a b c : C.Obj) {q r j u : ℤ}
    {f : (C.Hom b a).V} {g : (C.Hom c b).V} {x : (P.obj a c).V}
    (hf : f ∈ (C.Hom b a).deg 0 q) (hg : g ∈ (C.Hom c b).deg 0 r)
    (hx : x ∈ (P.obj a c).deg j u)
    (hdf : (C.Hom b a).d f = 0) (hdg : (C.Hom c b).d g = 0)
    (hdx : (P.obj a c).d x = 0) :
    (complex P).d (insertTwo P a b c f g x) =
      insertOne P a c (C.compL c b a f g) x -
        insertOne P a b f ((P.left a).actL c b g x) -
        insertOne P b c g ((P.right c).actR b a x f) := by
  let t := barGen C (P.left a).obj b c g x
  have ht : t ∈ (barT (P.left a) 1 b).deg (j - 1) (r + u) :=
    barGen_mem (P.left a).obj b c (h₁ := -1) (by simpa using hg) hx (by omega) rfl
  have hdt : (barT (P.left a) 1 b).d t = 0 := by
    change (barStep C (P.left a).obj b).d t = _
    erw [barStep_d_gen, hdg, hdx]
    simp [barGen]
  have hface : barFace (P.left a) 1 a (barGen C (barT (P.left a) 1) a b f t) =
      barGen C (P.left a).obj a c (C.compL c b a f g) x -
        barGen C (P.left a).obj a b f ((P.left a).actL c b g x) := by
    change barFaceStep C (P.left a).obj (barFaceZero (P.left a)) a
      (barGen C (barStep C (P.left a).obj) a b f (barGen C (P.left a).obj b c g x)) = _
    erw [barFaceStep_gen, barMulL_gen, barFaceZero_gen, sign_zero hf]
  change (complex P).d ((normalizeChainHom P).f
    (GComplex.sumIncl (rawLayerComplex P) 2 (rawGen P 1 a b f t))) = _
  rw [← (normalizeChainHom P).comm_apply]
  change normalize P ((rawInternalComplex P).d (GComplex.sumIncl _ 2 (rawGen P 1 a b f t)) +
    rawBoundary P (GComplex.sumIncl _ 2 (rawGen P 1 a b f t))) = _
  rw [GComplex.sum_d_incl, rawGen_d, hdf, hdt]
  simp only [rawGen, map_zero, LinearMap.zero_apply, neg_zero, sub_zero, barGen, zero_add]
  change normalize P (rawBoundary P (GComplex.sumIncl _ 2 (rawGen P 1 a b f t))) = _
  rw [rawBoundary_incl_succ]
  change normalize P (GComplex.sumIncl _ 1
    (rawNoncyclic P 1 (rawGen P 1 a b f t) + rawCyclic P 1 (rawGen P 1 a b f t))) = _
  rw [rawNoncyclic_gen, hface, rawCyclic_gen, rawRotate_tmul P 1 a b hf ht]
  simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  rw [show t = barGen C (barT (P.left a) 0) b c g x from rfl, rawRightTail_gen]
  change normalize P (GComplex.sumIncl _ 1
    (GComplex.sumIncl (fun d => barT (P.left d) 1 d) a
      (barGen C (P.left a).obj a c (C.compL c b a f g) x -
      barGen C (P.left a).obj a b f ((P.left a).actL c b g x)) +
      -(rawGen P 0 b c g ((P.right c).actR b a x f)))) = _
  simp only [← sub_eq_add_neg, map_sub]
  change normalize P (GComplex.sumIncl _ 1 (rawGen P 0 a c (C.compL c b a f g) x)) -
    normalize P (GComplex.sumIncl _ 1 (rawGen P 0 a b f ((P.left a).actL c b g x))) -
    normalize P (GComplex.sumIncl _ 1 (rawGen P 0 b c g ((P.right c).actR b a x f))) = _
  simp only [normalize_incl, normalizeLayer_rawGen]
  rfl

/-- Normalization kills an identity bar letter while leaving the marked
coefficient in length zero (F l.1370–1371, 2593–2595). -/
@[simp] theorem insertOne_id (a : C.Obj) (x : (P.obj a a).V) :
    insertOne P a a (C.id a) x = 0 := by
  simp [insertOne]

/-- A disk arrow of homological degree zero, retaining its quantum degree
(F l.1334–1340). -/
structure DiskArrow (a b : C.Obj) (q : ℤ) where
  /-- The underlying disk morphism. -/
  val : (C.Hom a b).V
  deg : val ∈ (C.Hom a b).deg 0 q
  closed : (C.Hom a b).d val = 0

namespace DiskArrow

variable {a b c : C.Obj} {q r : ℤ}

/-- The straight coupon in a gap (F l.1370–1371). -/
def id (a : C.Obj) : DiskArrow (C := C) a a 0 where
  val := C.id a
  deg := C.id_deg a
  closed := C.id_closed a

/-- Fusion in the disk, with the sum of the two quantum degrees (F l.1355–1361). -/
def comp (g : DiskArrow (C := C) b c r) (f : DiskArrow a b q) : DiskArrow a c (q + r) where
  val := C.compL a b c g.val f.val
  deg := C.compL_mem a b c g.deg f.deg (by omega) (by omega)
  closed := by
    simp [C.d_compL, f.closed, g.closed, LinearMap.zero_apply]

end DiskArrow

/-- Closed slide components in the marked exterior (F l.1334–1340, 2590–2595). -/
structure DiskSlide where
  /-- The morphism between the incoming and outgoing placements of each disk object. -/
  app : ∀ a, (P.obj a a).V
  deg : ∀ a, app a ∈ (P.obj a a).deg 0 0
  closed : ∀ a, (P.obj a a).d (app a) = 0

namespace DiskSlide

variable {P} (S : DiskSlide P)


variable {a b c : C.Obj} {q r u : ℤ}

/-- The transported slide with a disk return arrow on its incoming bank
(F l.2564–2574, 2590–2595). -/
def returning (f : DiskArrow (C := C) b a q) : (P.obj b a).V :=
  (P.right a).actR b a (S.app a) f.val

/-- A return preserves its original quantum degree (F l.2564–2574). -/
theorem returning_deg (f : DiskArrow (C := C) b a q) :
    S.returning f ∈ (P.obj b a).deg 0 q :=
  (P.right a).actR_mem b a (S.deg a) f.deg (by omega) (by omega)

private theorem d_pre (f : DiskArrow (C := C) a b q) (x : (P.obj b c).V) :
    (P.obj a c).d ((P.right c).actR a b x f.val) =
      (P.right c).actR a b ((P.obj b c).d x) f.val := by
  simp [(P.right c).d_actR, f.closed]

private theorem d_post (f : DiskArrow (C := C) b c q) (x : (P.obj a b).V) :
    (P.obj a c).d ((P.left a).actL b c f.val x) = (P.left a).actL b c f.val ((P.obj a b).d x) := by
  simp [(P.left a).d_actL, f.closed, sign_zero f.deg, LinearMap.zero_apply]

theorem returning_closed (f : DiskArrow (C := C) b a q) :
    (P.obj b a).d (S.returning f) = 0 := by
  simp [returning, d_pre f, S.closed, LinearMap.zero_apply]

/-- The length-zero reading based at the given cut (F l.2564–2574). -/
def reading (f : DiskArrow (C := C) a a q) : Chains P :=
  insertZero P a (S.returning f)

theorem reading_closed (f : DiskArrow (C := C) a a q) :
    (complex P).d (S.reading f) = 0 := by
  simp [reading, complex_d_insertZero, S.returning_closed]

theorem reading_deg (f : DiskArrow (C := C) a a q) : S.reading f ∈ (complex P).deg 0 q :=
  insertZero_mem P a (S.returning_deg f)

/-- The closed cyclic reading at the marked cut (F l.2564–2574). -/
def readingClass (f : DiskArrow (C := C) a a q) : (complex P).H :=
  (complex P).cls (S.reading f) (S.reading_closed f)

@[simp] theorem reading_id (a : C.Obj) :
    S.reading (DiskArrow.id a) = insertZero P a (S.app a) := by
  simp [reading, returning, DiskArrow.id, (P.right a).actR_id]

/-- The failure of strict naturality before passing to the cyclic bar (F l.1346–1354). -/
def defect (f : DiskArrow (C := C) a b q) : (P.obj a b).V :=
  (P.left a).actL a b f.val (S.app a) - S.returning f

theorem defect_closed (f : DiskArrow (C := C) a b q) : (P.obj a b).d (S.defect f) = 0 := by
  simp [defect, d_post f, S.closed, S.returning_closed]

/-- An actual Hom primitive of the local slide defect (F l.1346–1354). -/
structure Passage (f : DiskArrow (C := C) a b q) where
  /-- The cochain whose differential is the slide defect. -/
  val : (P.obj a b).V
  deg : val ∈ (P.obj a b).deg (-1) q
  boundary : (P.obj a b).d val = S.defect f

namespace Passage

variable {S}

/-- The straight identity coupon has zero slide homotopy (F l.1370–1371). -/
def id (a : C.Obj) : S.Passage (DiskArrow.id a) where
  val := 0
  deg := zero_mem _
  boundary := by
    simp [defect, returning, DiskArrow.id, (P.left a).id_actL, (P.right a).actR_id]

/-- The primitive `K_f(u)` for a cut change through the letter
`f`, with the return `u` still present (F l.2564–2574). -/
def cut {f : DiskArrow (C := C) a b q} (H : S.Passage f)
    (u : DiskArrow b a r) : Chains P :=
  insertOne P b a f.val (S.returning u) -
    insertZero P b ((P.right b).actR b a H.val u.val)

/-- A cut-change primitive has homological degree minus one and full word
weight (F l.2564–2574). -/
theorem cut_deg {f : DiskArrow (C := C) a b q} (H : S.Passage f)
    (u : DiskArrow b a r) : H.cut u ∈ (complex P).deg (-1) (q + r) := by
  change insertOne P b a f.val (S.returning u) -
    insertZero P b ((P.right b).actR b a H.val u.val) ∈ (complex P).deg (-1) (q + r)
  apply Submodule.sub_mem
  · simpa only [zero_sub] using insertOne_mem_even P b a f.deg (S.returning_deg u)
  · exact insertZero_mem P b ((P.right b).actR_mem b a H.deg u.deg (by omega) rfl)

private theorem pre_post {d : C.Obj}
    (f : (C.Hom a b).V) (g : (C.Hom c d).V) (x : (P.obj b c).V) :
    (P.left a).actL c d g ((P.right c).actR a b x f) =
      (P.right d).actR a b ((P.left b).actL c d g x) f :=
  P.commute a b c d g x f

theorem cut_boundary {f : DiskArrow (C := C) a b q} (H : S.Passage f)
    (u : DiskArrow b a r) :
    (complex P).d (H.cut u) = S.reading (f.comp u) - S.reading (u.comp f) := by
  rw [cut, map_sub, d_insertOne_even P b a f.deg f.closed (S.returning_deg u),
    S.returning_closed u, insertOne_zero, neg_zero, zero_add,
    complex_d_insertZero, d_pre u, H.boundary]
  simp only [defect, reading, returning, DiskArrow.comp, map_sub, LinearMap.sub_apply,
    RightModule.actR_actR]
  rw [pre_post (P := P) (a := b) (b := a) (c := a) (d := b) u.val f.val (S.app a)]
  abel

/-- The adjacent cuts read the same cyclic class (F l.2564–2574). -/
theorem cut_class {f : DiskArrow (C := C) a b q} (H : S.Passage f)
    (u : DiskArrow b a r) :
    S.readingClass (f.comp u) = S.readingClass (u.comp f) :=
  (complex P).cls_eq_of_sub_eq_d (S.reading_closed _) (S.reading_closed _) _ (H.cut_boundary u)

/-- The Hom part of the comparison between the independent fused passage and
the pasted passages (F l.1355–1361). -/
def pasted {f : DiskArrow (C := C) a b q} {g : DiskArrow b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) : S.Passage (g.comp f) where
  val := (P.left a).actL b c g.val Hf.val + (P.right c).actR a b Hg.val f.val
  deg := Submodule.add_mem _
    ((P.left a).actL_mem b c g.deg Hf.deg (by omega) (by omega))
    ((P.right c).actR_mem a b Hg.deg f.deg (by omega) (by omega))
  boundary := by
    simp only [map_add, d_post g, d_pre f, Hf.boundary, Hg.boundary, defect, returning,
      map_sub, LinearMap.sub_apply, RightModule.actR_actR, DiskArrow.comp]
    rw [pre_post (P := P) (a := a) (b := b) (c := b) (d := c) f.val g.val (S.app b),
      (P.left a).actL_actL a b c f.val g.val (S.app a)]
    abel

/-- The two-letter primitive in the normalized bar. Its middle term replaces
the length-one outgoing face by the reading after the saddle passage (F l.1355–1361,
2564–2574). -/
def fusion {f : DiskArrow (C := C) a b q}
    (Hf : S.Passage f) (g : DiskArrow b c r) (v : DiskArrow c a u) (Q : (P.obj a c).V) : Chains P :=
  insertTwo P c b a g.val f.val (S.returning v) -
    insertOne P c b g.val ((P.right b).actR c a Hf.val v.val) -
    insertZero P c ((P.right c).actR c a Q v.val)

/-- The fusion comparison has homological degree minus two and full word
weight (F l.1355–1361, 2564–2574). -/
theorem fusion_deg {f : DiskArrow (C := C) a b q} (Hf : S.Passage f)
    (g : DiskArrow b c r) (v : DiskArrow c a u) {Q : (P.obj a c).V}
    (hQ : Q ∈ (P.obj a c).deg (-2) (q + r)) :
    Hf.fusion g v Q ∈ (complex P).deg (-2) (q + r + u) := by
  have hx := (P.right b).actR_mem c a Hf.deg v.deg (h := -1) (q := q + u) (by omega) rfl
  have htwo := insertTwo_mem_even P c b a g.deg f.deg (S.returning_deg v)
  have hone := insertOne_mem_even P c b g.deg hx
  rw [show r + q + u = q + r + u by omega] at htwo
  rw [show r + (q + u) = q + r + u by omega] at hone
  exact sub_mem (sub_mem htwo hone)
    (insertZero_mem P c ((P.right c).actR_mem c a hQ v.deg (by omega) rfl))

/-- The fused cut-change primitive differs from the sum of the two separate
ones by the differential of the explicit length-two correction (F l.1355–1361,
2564–2574). -/
theorem fusion_boundary {f : DiskArrow (C := C) a b q} {g : DiskArrow b c r}
    (Hf : S.Passage f) (Hg : S.Passage g) (Hgf : S.Passage (g.comp f))
    (v : DiskArrow c a u) (Q : (P.obj a c).V)
    (hQ : (P.obj a c).d Q = Hgf.val - (Hf.pasted Hg).val) :
    (complex P).d (Hf.fusion g v Q) =
      Hgf.cut v - Hf.cut (v.comp g) - Hg.cut (f.comp v) := by
  have hx := (P.right b).actR_mem c a Hf.deg v.deg (h := -1) (q := q + u) (by omega) rfl
  rw [fusion, map_sub, map_sub,
    d_insertTwo_even P c b a g.deg f.deg (S.returning_deg v) g.closed f.closed
      (S.returning_closed v),
    d_insertOne_even P c b g.deg g.closed hx, complex_d_insertZero,
    d_pre v, d_pre v, Hf.boundary, hQ]
  simp only [cut, pasted, defect, returning, DiskArrow.comp, insertOne_sub,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, RightModule.actR_actR]
  rw [pre_post (P := P) (a := c) (b := a) (c := a) (d := b) v.val f.val (S.app a),
    pre_post (P := P) (a := c) (b := a) (c := b) (d := c) v.val g.val Hf.val]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  abel

end Passage
end DiskSlide
end ExoticS4.Strict.Trace
