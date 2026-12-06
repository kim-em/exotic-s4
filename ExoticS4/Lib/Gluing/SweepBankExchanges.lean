module

public import ExoticS4.Lib.Gluing.SweepExchangeWord
public import ExoticS4.Lib.Gluing.MarkedBankSewing
public import ExoticS4.Lib.Strict.BarShuffleCore

/-!
# Graded exchanges on the two meridional banks

At a product seam the two bank perturbations add. When a crossing on one
bank switches, the reverse differential on the other bank remains present.
Both coefficients of the regularized exchange have even homological degree,
so signed interchange cancels the spectator terms (F 1628–1634, 2515–2523,
2564–2576). The joint functor can be the product-band sewing followed by
the marked reading in the independent Hom.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SweepExchange

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {C D E : DGCat k}

private theorem across (J : DGFunctor (C.tensor D) E) {a b : C.Obj} {u v : D.Obj}
    {f : (C.Hom a b).V} {g : (D.Hom u v).V} {i j h q : ℤ}
    (hf : f ∈ (C.Hom a b).deg i j) (hg : g ∈ (D.Hom u v).deg h q) (he : Even (h * i)) :
    E.compL (J.obj (a,u)) (J.obj (b,u)) (J.obj (b,v)) ((((inlFunctor C D b).comp J).map u v).f g)
        ((((inrFunctor C D u).comp J).map a b).f f) =
      E.compL (J.obj (a,u)) (J.obj (a,v)) (J.obj (b,v)) ((((inrFunctor C D v).comp J).map a b).f f)
        ((((inlFunctor C D a).comp J).map u v).f g) := by
  have hfg := fill_orders_agree J hf hg
  rw [Int.negOnePow_even _ he, Units.val_one, one_smul] at hfg
  exact hfg

/-- Perturb a source and target by a second term which commutes across
both coefficients of an exchange (F 1628–1634). -/
def Exchange.addPerturbation {a b : C.Obj} {A : Perturbation a} {B : Perturbation b} {l : ℤ}
    (g : Exchange A B l) (X : Perturbation a) (Y : Perturbation b)
    (h₀ : C.compL a a b g.base X.val = C.compL a b b Y.val g.base)
    (h₁ : C.compL a a b g.slope X.val = C.compL a b b Y.val g.slope) :
    Exchange (A + X) (B + Y) l where
  __ := g
  linear := by simpa only [Submodule.coe_add, map_add, LinearMap.add_apply, h₀,
    add_sub_add_right_eq_sub] using g.linear
  quadratic := by simp only [Submodule.coe_add, map_add, LinearMap.add_apply, g.quadratic, h₁]

variable (J : DGFunctor (C.tensor D) E) {a b : C.Obj} {u v : D.Obj}

/-- The sum of the two disk perturbations in the independently placed
product (F 1628–1634). -/
def jointPerturbation (A : Perturbation a) (U : Perturbation u) : Perturbation (J.obj (a,u)) :=
  (show Perturbation (J.obj (a,u)) from Perturbation.map ((inrFunctor C D u).comp J) A) +
    (show Perturbation (J.obj (a,u)) from Perturbation.map ((inlFunctor C D a).comp J) U)

/-- Switch the first bank with an arbitrary perturbed spectator on the
other bank (F 2515–2523, 2564–2574). -/
def Exchange.firstBank {A : Perturbation a} {B : Perturbation b} {l : ℤ}
    (g : Exchange A B l) (U : Perturbation u) :
    Exchange (jointPerturbation J A U) (jointPerturbation J B U) l :=
  (g.map ((inrFunctor C D u).comp J)).addPerturbation _ _
    (by exact (across J g.base_deg U.property ⟨l, by ring⟩).symm)
    (by exact (across J g.slope_deg U.property ⟨l + 1, by ring⟩).symm)

/-- Switch the second bank while retaining the perturbation on the first
bank. Both rules use the same ordered sum at a shared end (F 2515–2523,
2564–2574). -/
def Exchange.secondBank {U : Perturbation u} {V : Perturbation v} {l : ℤ}
    (g : Exchange U V l) (A : Perturbation a) :
    Exchange (jointPerturbation J A U) (jointPerturbation J A V) l :=
  let z := g.map ((inlFunctor C D a).comp J)
  let e := z.addPerturbation (Perturbation.map ((inrFunctor C D u).comp J) A)
    (Perturbation.map ((inrFunctor C D v).comp J) A)
    (by exact across J A.property g.base_deg ⟨l, by ring⟩)
    (by exact across J A.property g.slope_deg ⟨l + 1, by ring⟩)
  { z with
    linear := by
      simp only [jointPerturbation, add_comm (Perturbation.map _ A)]
      exact e.linear
    quadratic := by
      simp only [jointPerturbation, add_comm (Perturbation.map _ A)]
      exact e.quadratic }

/-- Exchanging neighbouring passages on independent banks preserves
every coefficient, with an arbitrary preceding expansion at moving ends.
The four products involve the two base and slope cylinders separately
(F 1631–1634, 2515–2523, 2564–2574). -/
theorem exchange_order {A : Perturbation a} {B : Perturbation b} {U : Perturbation u}
    {V : Perturbation v} {i l m : ℤ} {source : E.Obj} {S : Perturbation source}
    (z : Expansion S (jointPerturbation J A U) i) (f : Exchange A B l) (g : Exchange U V m)
    (j : ℤ) :
    ((z.append (f.firstBank J U)).append (g.secondBank J B)).coeff j =
      ((z.append (g.secondBank J A)).append (f.firstBank J V)).coeff j := by
  have swap {x : (C.Hom a b).V} {y : (D.Hom u v).V} {r s : ℤ}
      (hx : x ∈ (C.Hom a b).deg (-2 * r) (2 * r))
      (hy : y ∈ (D.Hom u v).deg (-2 * s) (2 * s)) := across J hx hy ⟨2 * s * r, by ring⟩
  simp only [Expansion.append, Exchange.firstBank, Exchange.secondBank, Exchange.addPerturbation,
    Exchange.map, map_add, ← E.compL_assoc, swap f.base_deg g.base_deg,
    swap f.base_deg g.slope_deg, swap f.slope_deg g.base_deg, swap f.slope_deg g.slope_deg]
  abel

/-- A movie whose successive exchanges can act on either bank of the same
product profile. The other bank keeps its current perturbation
(F 2515–2523, 2564–2574). -/
inductive BankMovie {a : C.Obj} {u : D.Obj} (A : Perturbation a) (U : Perturbation u) :
    {b : C.Obj} → {v : D.Obj} → Perturbation b → Perturbation v → ℤ → Type where
  | nil : BankMovie A U A U 0
  | first {b c : C.Obj} {v : D.Obj} {B : Perturbation b} {T : Perturbation c}
      {V : Perturbation v} {l m : ℤ} :
      BankMovie A U B V l → Exchange B T m → BankMovie A U T V (m + l)
  | second {b : C.Obj} {v w : D.Obj} {B : Perturbation b} {V : Perturbation v}
      {W : Perturbation w} {l m : ℤ} :
      BankMovie A U B V l → Exchange V W m → BankMovie A U B W (m + l)

/-- Place an interleaved movie by the signed joint functor. The sum of both
perturbations is retained at every intermediate object (F 1628–1634, 2515–2523). -/
def BankMovie.place {A : Perturbation a} {U : Perturbation u} :
    {b : C.Obj} → {v : D.Obj} → {B : Perturbation b} → {V : Perturbation v} → {l : ℤ} →
      BankMovie A U B V l → Word (jointPerturbation J A U) (jointPerturbation J B V) l
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .first w g => .snoc (place w) (g.firstBank J _)
  | _, _, _, _, _, .second w g => .snoc (place w) (g.secondBank J _)

theorem jointPerturbation_zero (a : C.Obj) (u : D.Obj) :
    jointPerturbation J (0 : Perturbation a) (0 : Perturbation u) = 0 :=
  Subtype.ext (by simp [jointPerturbation, Perturbation.map])

end ExoticS4.SweepExchange

namespace ExoticS4.MarkedBanks.Reading

open DGCat Strict SweepExchange

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}
  {B : MarkedBanks k T C} {F : FaceTheory k o cut T} (r : B.Reading F)
  {p : B.bands.Conf} {a b : (B.negative.Cat p).Obj} {u v : (B.positive.Cat p).Obj}
  {l : ℤ} (movie : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
    (0 : Perturbation a) (0 : Perturbation u) (0 : Perturbation b) (0 : Perturbation v) l)

/-- A finite movie at the actual fixed profile gives the segment between
the two read links. The product-band sewing puts both bank inputs in the
relative Hom, and the supplied marked reading places its coefficients
in the independent face (F 561–576, 2515–2546). -/
def bankSegment : SignedSweepReading.Segment
    (F.C.Hom (r.obj ⟨p, a, u⟩) (r.obj ⟨p, b, v⟩)) := by
  let J := (B.bands.bankSewing B.negative B.positive p).comp r.functor
  have w := movie.place J
  rw [jointPerturbation_zero, jointPerturbation_zero] at w
  exact w.segment

/-- Use the two actual collar identifications to place the exchange movie
between the original lifted links (F 254–266, 2524–2546). -/
def linkSegment {t t' : F.Link} {x x' : S.PieceTangle .neg (B.profile p)}
    {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l) :
    SignedSweepReading.Segment (F.C.Hom (F.obj t) (F.obj t')) :=
  let φ := F.C.castHom (r.atEnds t p x y old) (r.atEnds t' p x' y' newEnd)
  let s := r.bankSegment w
  { lower := s.lower
    term j := ⟨φ.f (s.term j).val, φ.map_closed (s.term j).property⟩
    homogeneous j := φ.deg_le _ _ (s.homogeneous j) }

end ExoticS4.MarkedBanks.Reading
