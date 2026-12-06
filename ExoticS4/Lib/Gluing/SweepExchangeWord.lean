module

public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import ExoticS4.Lib.Gluing.SweepSegmentReading

/-!
# Regularized words of graded exchanges at a moving cut

In a chart with variable of degree (2,−2), the differential is the old
differential plus the variable times a degree-(−1,2) reverse arrow
(F 1628–1651). Individual Laurent coefficients of a passage need not be
closed at moving ends. The three coefficient equations for a linear exchange
suffice to compose a finite word and recover cycles at the fixed old ends
(F 1741–1745, 2515–2523). Marked bar readings place those cycles in the
independently specified face Hom (F 561–576).
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepExchange

open DGCat

variable {k : Type} [Field k] {C : DGCat k}

/-- The reverse differential coefficient before multiplication by the variable
of degree (2,−2) (F 1628–1634, 1646–1651). -/
abbrev Perturbation (a : C.Obj) := ((C.Hom a a).deg (-1) 2)

variable {a b c : C.Obj} {A : Perturbation a} {B : Perturbation b} {D : Perturbation c}

/-- A Laurent expansion satisfying the chain equation in the moving disk
chart. The index counts powers after clearing the pole (F 2515–2523). -/
structure Expansion (A : Perturbation a) (B : Perturbation b) (lower : ℤ) where
  /-- Coefficients are extended by zero to negative regularized indices. -/
  coeff : ℤ → (C.Hom a b).V
  below : ∀ j < 0, coeff j = 0
  degree : ∀ j, coeff j ∈ (C.Hom a b).deg (-2 * (lower + j)) (2 * (lower + j))
  boundary : ∀ j, (C.Hom a b).d (coeff j) =
    C.compL a a b (coeff (j - 1)) A.val - C.compL a b b B.val (coeff (j - 1))

/-- The constant and linear terms of one cleared passage. The three
equations are the coefficients of the intertwining identity, including
the quadratic term (F 1741–1745). -/
structure Exchange (B : Perturbation b) (D : Perturbation c) (lower : ℤ) where
  /-- Constant coefficient after the prescribed clearing. -/
  base : (C.Hom b c).V
  /-- Coefficient of one further power. -/
  slope : (C.Hom b c).V
  base_deg : base ∈ (C.Hom b c).deg (-2 * lower) (2 * lower)
  slope_deg : slope ∈ (C.Hom b c).deg (-2 * (lower + 1)) (2 * (lower + 1))
  closed : (C.Hom b c).d base = 0
  linear : (C.Hom b c).d slope = C.compL b b c base B.val - C.compL b c c D.val base
  quadratic : C.compL b b c slope B.val = C.compL b c c D.val slope

private theorem even_coeff {H : GComplex k} {n : ℤ} {v : H.V}
    (h : v ∈ H.deg (-2 * n) (2 * n)) : H.sgn v = v := by
  simp [H.sgn_deg _ _ _ h]

variable {l m : ℤ}

private theorem append_boundary (g : Exchange B D m) (f : Expansion A B l) (j : ℤ) :
    let product := fun i => C.compL a b c g.base (f.coeff i) +
      C.compL a b c g.slope (f.coeff (i - 1))
    (C.Hom a c).d (product j) =
      C.compL a a c (product (j - 1)) A.val - C.compL a c c D.val (product (j - 1)) := by
  simp only [map_add, C.d_compL, g.closed, g.linear, even_coeff g.base_deg,
    even_coeff g.slope_deg, f.boundary, map_zero, LinearMap.zero_apply, zero_add,
    map_sub, LinearMap.sub_apply, LinearMap.add_apply, ← C.compL_assoc, g.quadratic]
  abel

/-- Append a regularized linear exchange at a possibly perturbed middle
object. Its perturbation cancels from every coefficient (F 2515–2523). -/
def Expansion.append (f : Expansion A B l) (g : Exchange B D m) : Expansion A D (m + l) where
  coeff j := C.compL a b c g.base (f.coeff j) + C.compL a b c g.slope (f.coeff (j - 1))
  below j hj := by simp [f.below j hj, f.below (j - 1) (by omega : j - 1 < 0)]
  degree j := add_mem (C.compL_mem _ _ _ g.base_deg (f.degree j) (by omega) (by omega))
    (C.compL_mem _ _ _ g.slope_deg (f.degree (j - 1)) (by omega) (by omega))
  boundary := by exact append_boundary g f

/-- A stationary chart has the identity cylinder at order zero, even when
the differential at that chart is perturbed (F 2515–2522). -/
def Expansion.unit (A : Perturbation a) : Expansion A A 0 where
  coeff j := if j = 0 then C.id a else 0
  below j hj := ite_eq_right (by omega)
  degree j := by split_ifs with h <;> simp_all [C.id_deg]
  boundary j := by
    split_ifs <;> simp [C.id_closed, C.id_compL, C.compL_id]

/-- A finite, composable sequence of exchanges on a single weighted chart.
Its index is the sum of the permitted lowest orders (F 2515–2523). -/
inductive Word {a : C.Obj} (A : Perturbation a) :
    {b : C.Obj} → Perturbation b → ℤ → Type where
  | nil : Word A A 0
  | snoc {b c : C.Obj} {B : Perturbation b} {D : Perturbation c} {l m : ℤ} :
      Word A B l → Exchange B D m → Word A D (m + l)

/-- Multiply the local regularized passages in time order (F 2515–2523). -/
def Word.expand : {b : C.Obj} → {B : Perturbation b} → {l : ℤ} → Word A B l → Expansion A B l
  | _, _, _, .nil => Expansion.unit A
  | _, _, _, .snoc w g => w.expand.append g

/-- The composite of the regularized constant blocks in their geometric
order (F 2515–2522, 2920–2927). It may vanish. -/
def Word.lowest : {b : C.Obj} → {B : Perturbation b} → {l : ℤ} → Word A B l → (C.Hom a b).V
  | _, _, _, .nil => C.id a
  | _, _, _, .snoc w g => C.compL _ _ _ g.base w.lowest

theorem Word.expand_zero (w : Word A B l) : w.expand.coeff 0 = w.lowest := by
  induction w with
  | nil => simp [expand, Expansion.unit, lowest]
  | snoc w g ih =>
    exact (congrArg₂ (· + ·) (congrArg _ ih)
      ((congrArg _ (w.expand.below (0 - 1) (by decide))).trans (map_zero _))).trans (add_zero _)

/-- At fixed old ends the recurrence gives a genuine cycle at every order,
even when intermediate coefficients were nonclosed (F 2524–2546). -/
def Word.segment {a b : C.Obj} (w : Word (0 : Perturbation a) (0 : Perturbation b) l) :
    SignedSweepReading.Segment (C.Hom a b) where
  lower := l
  term j := ⟨w.expand.coeff j, by
    change (C.Hom a b).d _ = 0
    simpa using w.expand.boundary j⟩
  homogeneous j := w.expand.degree j

variable {E : DGCat k} (H : DGFunctor C E)

/-- Place the reverse differential at the marked end (F 1628–1634). -/
def Perturbation.map (A : Perturbation a) : Perturbation (H.obj a) :=
  ⟨(H.map a a).f A.val, (H.map a a).deg_le _ _ A.property⟩

/-- The marked functor respects the three coefficient equations before
the two old ends are fixed (F 561–576, 2515–2523). -/
def Exchange.map (g : Exchange B D m) :
    Exchange (Perturbation.map H B) (Perturbation.map H D) m where
  base := (H.map b c).f g.base
  slope := (H.map b c).f g.slope
  base_deg := (H.map b c).deg_le _ _ g.base_deg
  slope_deg := (H.map b c).deg_le _ _ g.slope_deg
  closed := (H.map b c).map_closed g.closed
  linear := ((H.map b c).comm_apply _).symm.trans ((congrArg _ g.linear).trans
    ((map_sub _ _ _).trans (congrArg₂ (· - ·) (H.map_comp _ _ _ _ _) (H.map_comp _ _ _ _ _))))
  quadratic := (H.map_comp _ _ _ _ _).symm.trans
    ((congrArg (H.map b c).f g.quadratic).trans (H.map_comp _ _ _ _ _))

/-- Read each exchange in the target before composing the movie (F 561–576). -/
def Word.map : {b : C.Obj} → {B : Perturbation b} → {l : ℤ} → Word A B l →
    Word (Perturbation.map H A) (Perturbation.map H B) l
  | _, _, _, .nil => .nil
  | _, _, _, .snoc w g => .snoc (map w) (g.map H)

/-- Reading the elementary exchanges and multiplying there agrees at every
order with reading the product, even at perturbed ends (F 2515–2523). -/
theorem Word.map_coeff (w : Word A B l) (j : ℤ) :
    (w.map H).expand.coeff j = (H.map a b).f (w.expand.coeff j) := by
  induction w generalizing j with
  | nil => simp only [Word.map, expand, Expansion.unit]; split_ifs <;> simp [H.map_id]
  | snoc w g ih =>
    simp only [Word.map, expand, Expansion.append, Exchange.map, ih, map_add,
      C.compL_apply, E.compL_apply, H.map_comp]

end ExoticS4.SweepExchange

namespace ExoticS4.MarkedBanks.Reading

open SweepExchange SignedSweepReading DGCat Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}
  {B : MarkedBanks k T C} {F : FaceTheory k o cut T} (r : B.Reading F)

variable {a b : (B.bands.relTensor B.negative B.positive).Obj} {l : ℤ}
  (w : Word (C := B.bands.relTensor B.negative B.positive)
    (0 : Perturbation a) (0 : Perturbation b) l)

/-- Regularized segment in the independent Hom of the read ends. Its
coefficients are obtained from the finite exchange word (F 2515–2546). -/
def segment : Segment (F.C.Hom (r.obj a) (r.obj b)) where
  lower := l
  term j := ⟨(r.functor.map a b).f (w.expand.coeff j),
    (r.functor.map a b).map_closed (w.segment.term j).property⟩
  homogeneous j := (r.functor.map a b).deg_le _ _ (w.expand.degree j)

/-- Comparing in the independent Hom can be done exchange by exchange,
including when there are positive-length signed bar chains (F 561–576). -/
theorem segment_term (j : ℕ) :
    ((r.segment w).term j).val = (w.map r.functor).expand.coeff j :=
  (w.map_coeff r.functor j).symm

variable (P : Bimodule F.C F.C) (x : Segment (P.obj (r.obj b) (r.obj a)))
  {E : GComplex k} (close : GComplex.Hom (Strict.Trace.complex P) E)

/-- Close the placed disk movie against an independently specified return
at either marked cut (F 2564–2574). -/
def sweep (first : Bool) : SignedSweepReading E :=
  reading P (r.segment w) x close first

/-- The first permitted coefficient on the first bank is the placed product
of the local constant blocks acting on the constant return. The lower bound
counts only the clearing factors of the two segments (F 2515–2523, 2920–2927). -/
theorem sweep_first :
    ((r.sweep w P x close true).cycle (l + x.lower)).val =
      Strict.Trace.insertZero P (r.obj b) ((P.left (r.obj b)).actL _ _
        ((r.functor.map a b).f w.lowest) (x.term 0).val) := by
  change (closeSegments P (r.segment w) x true ((r.segment w).lower + x.lower)).val = _
  rw [closeSegments_first]
  exact congrArg (fun v => Strict.Trace.insertZero P _ ((P.left _).actL _ _ v (x.term 0).val))
    (congrArg (r.functor.map a b).f w.expand_zero)

theorem sweep_coeff_recut (n : ℤ) :
    (r.sweep w P x close true).coeff n = (r.sweep w P x close false).coeff n :=
  coeff_change_cut P (r.segment w) x close n

end ExoticS4.MarkedBanks.Reading
