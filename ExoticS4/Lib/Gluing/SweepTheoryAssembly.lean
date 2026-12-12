module

public import ExoticS4.Lib.Gluing.Sweep
public import ExoticS4.Lib.Gluing.SweepBarAction
public import ExoticS4.Lib.Gluing.SweepLeadingCone
public import ExoticS4.Lib.Gluing.SweepBankExchanges
public import ExoticS4.Lib.Gluing.SweepBankRecut
public import ExoticS4.Lib.Gluing.SweepCyclicPlacement
public import ExoticS4.Lib.Gluing.SweepAlgebra.SweepDescentRealization
public import ExoticS4.Lib.Homological.DGCat.TranslatedBar

/-!
# C4/C8 sweep-theory assembly and leading-cone width discharge

Bridges the geometric sweep-exchange, cut-segment, braid-recut, cyclic-placement,
leading-cone, and algebraic trace modules of `ExoticS4/Lib/Gluing/` into a unified
assembly for Paper F Sections 3–4 (blueprint nodes F.13–F.25, C4/C8):

1. **`BankMovie` → `SignedSweepReading` & exchange-order / braid-recut invariance**:
   Assembles regularized `SignedSweepReading`s from interleaved two-bank `BankMovie`
   expansions, `Segment.compose`, `closeSegments`, and `MarkedBanks.Reading.linkSegment`,
   proving cut-change invariance (`coeff_change_cut` / `evaluate_cut`), bank-commutation
   invariance (`exchange_order`), and simultaneous braid-reduction bank recutting on
   closed coupons and regularized segments (`BraidReduction.recut_banks`).
2. **`SweepWidthClause.ofPairedQuotient` & two-corner mixed-resolution discharge**:
   Wires `SweepPerfectPage.mixedResolution_mem`, `SweepPerfectPage.adjacentPassageIso`,
   and `SweepPerfectPage.leading_of_paired_quotient` into constructive builders for
   `SweepWidthClause`, discharging Verdier invertibility of `P.leadingArrow` from
   two-corner lower-width resolutions and finite chains of adjacent crossing passages.
3. **Vacuum trace & paired-sweep realization (`SweepTheory.ofExchangeReadings`)**:
   Constructs a full `SweepTheory k F G` from regularized `SignedSweepReading` families
   and a vacuum `CyclicSkeinTrace`, automatically discharging `laurent`, `vac_regular`,
   `vacValue`, `vacT_one`, `vacT_conj`, `vacT_comm`, `vacT_trace`, and `vacValue_paired`.
   Also supplies segment-based and `CyclicSweepFamily`-based specializations.
4. **SL₂ vacuum-point transfer**:
   Extracts the commutative vacuum trace algebra and its `RankTwoTrace` /
   `CyclicSkeinTrace` from any `SweepTheory k F G` and connects them to
   `CyclicSkeinTrace.exists_specialLinearRep_of_freeGroup_point` (and `detRootCover`),
   producing semisimple `SL₂(AlgebraicClosure K)` realizations on free-group lifts.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SweepTheoryAssembly

open CategoryTheory Limits Pretriangulated TensorProduct
open DGCat Strict Strict.LowerWidth SweepExchange SignedSweepReading SweepAlgebra

/-! ## Section 1: `BankMovie` → `SignedSweepReading`, exchange order, and braid recutting -/

section SegmentCongruence

variable {k : Type} [Field k]

/-- Two regularized segments with matching lower bounds and terms yield identical
closed cyclic terms. -/
theorem closeTerm_congr {C : DGCat k} (P : Bimodule C C) {a b : C.Obj}
    {f₁ f₂ : Segment (C.Hom b a)} (hf : ∀ j, f₁.term j = f₂.term j)
    (x : Segment (P.obj a b)) (first : Bool) (j l : ℕ) :
    closeTerm P f₁ x first j l = closeTerm P f₂ x first j l := by
  cases first <;> simp [closeTerm, hf j]

/-- Two regularized segments with matching lower bounds and terms yield identical
closed cyclic expansions at every Laurent order. -/
theorem closeSegments_congr {C : DGCat k} (P : Bimodule C C) {a b : C.Obj}
    {f₁ f₂ : Segment (C.Hom b a)} (hlow : f₁.lower = f₂.lower)
    (hf : ∀ j, f₁.term j = f₂.term j) (x : Segment (P.obj a b)) (first : Bool) (n : ℤ) :
    closeSegments P f₁ x first n = closeSegments P f₂ x first n := by
  unfold closeSegments
  rw [hlow]
  split_ifs with hn
  · refine Finset.sum_congr rfl fun u _ => closeTerm_congr P hf x first u.1 u.2
  · rfl

/-- Matching lower bounds and terms on the right factor preserve `Segment.compose`
coefficients. -/
theorem segment_compose_congr_right {C : DGCat k} {a b c : C.Obj}
    (g : Segment (C.Hom b c)) {f₁ f₂ : Segment (C.Hom a b)}
    (hf : ∀ j, f₁.term j = f₂.term j) (n : ℕ) :
    (g.compose f₁).term n = (g.compose f₂).term n := by
  simp only [Segment.compose]
  refine Finset.sum_congr rfl fun u _ => Subtype.ext ?_
  simp [hf u.2]

/-- Matching lower bounds and terms on the left factor preserve `Segment.compose`
coefficients. -/
theorem segment_compose_congr_left {C : DGCat k} {a b c : C.Obj}
    {g₁ g₂ : Segment (C.Hom b c)} (hg : ∀ j, g₁.term j = g₂.term j)
    (f : Segment (C.Hom a b)) (n : ℕ) :
    (g₁.compose f).term n = (g₂.compose f).term n := by
  simp only [Segment.compose]
  refine Finset.sum_congr rfl fun u _ => Subtype.ext ?_
  simp [hg u.1]

/-- Matching lower bounds and terms yield identical evaluated sweep coefficients. -/
theorem reading_coeff_congr {C : DGCat k} (P : Bimodule C C) {a b : C.Obj}
    {f₁ f₂ : Segment (C.Hom b a)} (hlow : f₁.lower = f₂.lower)
    (hf : ∀ j, f₁.term j = f₂.term j) (x : Segment (P.obj a b))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E)
    (first : Bool) (n : ℤ) :
    (SignedSweepReading.reading P f₁ x place first).coeff n =
      (SignedSweepReading.reading P f₂ x place first).coeff n := by
  change place.mapH ((Strict.Trace.complex P).cls (closeSegments P f₁ x first n).val _) =
    place.mapH ((Strict.Trace.complex P).cls (closeSegments P f₂ x first n).val _)
  exact congrArg place.mapH
    (GComplex.cls_congr _ _ _ (congrArg Subtype.val (closeSegments_congr P hlow hf x first n)))

end SegmentCongruence

section BankMovieReading

variable {k : Type} [Field k] {C D E : DGCat k} (J : DGFunctor (C.tensor D) E)

/-- Extract the regularized `SignedSweepReading.Segment` directly from an interleaved
two-bank `BankMovie` with zero end perturbations (F l.1628–1634, 2515–2546). -/
def bankMovieSegment {a b : C.Obj} {u v : D.Obj} {l : ℤ}
    (movie : BankMovie (0 : Perturbation a) (0 : Perturbation u)
      (0 : Perturbation b) (0 : Perturbation v) l) :
    Segment (E.Hom (J.obj (a, u)) (J.obj (b, v))) where
  lower := l
  term j := ⟨(movie.place J).expand.coeff j, by
    change (E.Hom (J.obj (a, u)) (J.obj (b, v))).d _ = 0
    have hb := (movie.place J).expand.boundary j
    have hz₁ : (jointPerturbation J (0 : Perturbation a) (0 : Perturbation u)).val = 0 :=
      congrArg Subtype.val (jointPerturbation_zero J a u)
    have hz₂ : (jointPerturbation J (0 : Perturbation b) (0 : Perturbation v)).val = 0 :=
      congrArg Subtype.val (jointPerturbation_zero J b v)
    rw [hz₁, hz₂] at hb
    simpa using hb⟩
  homogeneous j := (movie.place J).expand.degree j

/-- The constant regularized term of a placed `BankMovie` is the lowest-order product
of its constant exchange blocks (F l.2515–2522, 2920–2927). -/
theorem bankMovieSegment_first {a b : C.Obj} {u v : D.Obj} {l : ℤ}
    (movie : BankMovie (0 : Perturbation a) (0 : Perturbation u)
      (0 : Perturbation b) (0 : Perturbation v) l) :
    ((bankMovieSegment J movie).term 0).val = (movie.place J).lowest :=
  (movie.place J).expand_zero

/-- Assemble a `SignedSweepReading` by closing a placed two-bank `BankMovie` against
a returning segment in an exterior bimodule `P` at either cut (F l.2515–2574). -/
def bankMovieReading {a b : C.Obj} {u v : D.Obj} {l : ℤ}
    (movie : BankMovie (0 : Perturbation a) (0 : Perturbation u)
      (0 : Perturbation b) (0 : Perturbation v) l)
    (P : Bimodule E E) (x : Segment (P.obj (J.obj (b, v)) (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T) (first : Bool) :
    SignedSweepReading T :=
  SignedSweepReading.reading P (bankMovieSegment J movie) x place first

/-- A `BankMovie` reading vanishes strictly below the sum of the movie and return
clearing bounds (F l.2516–2522, 2544–2546). -/
theorem bankMovieReading_coeff_below {a b : C.Obj} {u v : D.Obj} {l : ℤ}
    (movie : BankMovie (0 : Perturbation a) (0 : Perturbation u)
      (0 : Perturbation b) (0 : Perturbation v) l)
    (P : Bimodule E E) (x : Segment (P.obj (J.obj (b, v)) (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T) (first : Bool)
    {n : ℤ} (hn : n < l + x.lower) :
    (bankMovieReading J movie P x place first).coeff n = 0 :=
  SignedSweepReading.coeff_below P (bankMovieSegment J movie) x place first hn

/-- Cut-change invariance for a `BankMovie` sweep reading: closing at the first or
second bank cut yields the same cohomology coefficient at every order (F l.2564–2574). -/
theorem bankMovieReading_change_cut {a b : C.Obj} {u v : D.Obj} {l : ℤ}
    (movie : BankMovie (0 : Perturbation a) (0 : Perturbation u)
      (0 : Perturbation b) (0 : Perturbation v) l)
    (P : Bimodule E E) (x : Segment (P.obj (J.obj (b, v)) (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T) (n : ℤ) :
    (bankMovieReading J movie P x place true).coeff n =
      (bankMovieReading J movie P x place false).coeff n :=
  SignedSweepReading.coeff_change_cut P (bankMovieSegment J movie) x place n

/-- Bank-commutation invariance on `bankMovieSegment`: swapping adjacent exchanges on
independent banks preserves every regularized coefficient (F l.1631–1634, 2515–2523). -/
theorem bankMovieSegment_exchange_order {a b c : C.Obj} {u v w' : D.Obj}
    {B : Perturbation b} {V : Perturbation v} {l m₁ m₂ : ℤ}
    (w : BankMovie (0 : Perturbation a) (0 : Perturbation u) B V l)
    (f : Exchange B (0 : Perturbation c) m₁) (g : Exchange V (0 : Perturbation w') m₂)
    (j : ℕ) :
    (bankMovieSegment J ((w.first f).second g)).term j =
      (bankMovieSegment J ((w.second g).first f)).term j :=
  Subtype.ext (SweepExchange.exchange_order J (w.place J).expand f g j)

/-- Bank-commutation invariance for `SignedSweepReading`: swapping adjacent exchanges on
the two independent banks preserves every Laurent coefficient of the closed reading
(F l.2515–2523, 2564–2574). -/
theorem bankMovieReading_exchange_order {a b c : C.Obj} {u v w' : D.Obj}
    {B : Perturbation b} {V : Perturbation v} {l m₁ m₂ : ℤ}
    (w : BankMovie (0 : Perturbation a) (0 : Perturbation u) B V l)
    (f : Exchange B (0 : Perturbation c) m₁) (g : Exchange V (0 : Perturbation w') m₂)
    (P : Bimodule E E) (x : Segment (P.obj (J.obj (c, w')) (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T)
    (first : Bool) (n : ℤ) :
    (bankMovieReading J ((w.first f).second g) P x place first).coeff n =
      (bankMovieReading J ((w.second g).first f) P x place first).coeff n :=
  reading_coeff_congr P (by simp only [bankMovieSegment]; omega)
    (bankMovieSegment_exchange_order J w f g) x place first n

/-- Bank-commutation invariance followed by `Segment.compose` with an arbitrary subsequent
segment and closure against `x` at either cut (F l.2515–2574). -/
theorem bankMovieComposeReading_exchange_order {a b c : C.Obj} {u v w' : D.Obj}
    {d : E.Obj} {B : Perturbation b} {V : Perturbation v} {l m₁ m₂ : ℤ}
    (w : BankMovie (0 : Perturbation a) (0 : Perturbation u) B V l)
    (f : Exchange B (0 : Perturbation c) m₁) (g : Exchange V (0 : Perturbation w') m₂)
    (tail : Segment (E.Hom (J.obj (c, w')) d))
    (P : Bimodule E E) (x : Segment (P.obj d (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T)
    (first : Bool) (n : ℤ) :
    (SignedSweepReading.reading P (tail.compose (bankMovieSegment J ((w.first f).second g)))
        x place first).coeff n =
      (SignedSweepReading.reading P (tail.compose (bankMovieSegment J ((w.second g).first f)))
        x place first).coeff n :=
  reading_coeff_congr P (by simp [Segment.compose, bankMovieSegment]; omega)
    (segment_compose_congr_right tail (bankMovieSegment_exchange_order J w f g))
    x place first n

/-- Simultaneous cut-change and bank-commutation invariance for a composed `BankMovie`
reading (F l.2515–2574). -/
theorem bankMovieComposeReading_exchange_order_change_cut {a b c : C.Obj} {u v w' : D.Obj}
    {d : E.Obj} {B : Perturbation b} {V : Perturbation v} {l m₁ m₂ : ℤ}
    (w : BankMovie (0 : Perturbation a) (0 : Perturbation u) B V l)
    (f : Exchange B (0 : Perturbation c) m₁) (g : Exchange V (0 : Perturbation w') m₂)
    (tail : Segment (E.Hom (J.obj (c, w')) d))
    (P : Bimodule E E) (x : Segment (P.obj d (J.obj (a, u))))
    {T : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) T) (n : ℤ) :
    (SignedSweepReading.reading P (tail.compose (bankMovieSegment J ((w.first f).second g)))
        x place true).coeff n =
      (SignedSweepReading.reading P (tail.compose (bankMovieSegment J ((w.second g).first f)))
        x place false).coeff n :=
  (bankMovieComposeReading_exchange_order J w f g tail P x place true n).trans
    (SignedSweepReading.coeff_change_cut P
      (tail.compose (bankMovieSegment J ((w.second g).first f))) x place n)

end BankMovieReading

section MarkedBankLinkReading

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}
  {B : MarkedBanks k T C} {F : FaceTheory k o cut T} (r : B.Reading F)

/-- Close a collar-identified `MarkedBanks.Reading.linkSegment` against an exterior
return segment to obtain a `SignedSweepReading` (F l.254–266, 2524–2574). -/
def markedLinkReading {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {l : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool) :
    SignedSweepReading E :=
  SignedSweepReading.reading P (r.linkSegment old newEnd w) ret place first

/-- Cut-change invariance for a placed marked-link reading (F l.2564–2574). -/
theorem markedLinkReading_change_cut {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {l : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (n : ℤ) :
    (markedLinkReading r old newEnd w P ret place true).coeff n =
      (markedLinkReading r old newEnd w P ret place false).coeff n :=
  SignedSweepReading.coeff_change_cut P (r.linkSegment old newEnd w) ret place n

/-- Pole bound for a placed marked-link reading (F l.2516–2522, 2544–2546). -/
theorem markedLinkReading_coeff_below {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {l : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool)
    {n : ℤ} (hn : n < (r.linkSegment old newEnd w).lower + ret.lower) :
    (markedLinkReading r old newEnd w P ret place first).coeff n = 0 :=
  SignedSweepReading.coeff_below P (r.linkSegment old newEnd w) ret place first hn

/-- Disk-slide cut invariance applied to a placed marked-link reading
(F l.1337–1340, 2485–2496). -/
theorem markedLinkReading_evaluate_cut {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {l : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E) (first : Bool)
    (slide : Strict.Trace.DiskSlide P) {a b : F.C.Obj} {q₁ q₂ : ℤ}
    {f : Strict.Trace.DiskArrow a b q₁} (H : slide.Passage f)
    (v : Strict.Trace.DiskArrow b a q₂) :
    (markedLinkReading r old newEnd w P ret place first).evaluate
        ⟨slide.reading (f.comp v), slide.reading_closed _⟩ =
      (markedLinkReading r old newEnd w P ret place first).evaluate
        ⟨slide.reading (v.comp f), slide.reading_closed _⟩ :=
  SignedSweepReading.evaluate_cut (markedLinkReading r old newEnd w P ret place first) slide H v

private theorem word_mp_mp_segment {k : Type} [Field k] {C : DGCat k} {a b : C.Obj}
    {A : Perturbation a} {B : Perturbation b} {l : ℤ}
    (hA : A = 0) (hB : B = 0) (w : Word A B l)
    (h₁ : Word A B l = Word (0 : Perturbation a) B l)
    (h₂ : Word (0 : Perturbation a) B l = Word (0 : Perturbation a) (0 : Perturbation b) l) :
    (h₂.mp (h₁.mp w)).segment.lower = l ∧
      ∀ j : ℕ, ((h₂.mp (h₁.mp w)).segment.term j).val = w.expand.coeff j := by
  subst hA hB
  exact ⟨rfl, fun _ => rfl⟩

/-- Bank-commutation invariance for a placed marked-link reading: swapping adjacent
exchanges on the negative and positive banks preserves every evaluated coefficient
(F l.2515–2546, 2564–2574). -/
theorem markedLinkReading_exchange_order {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {b : (B.negative.Cat p).Obj} {v : (B.positive.Cat p).Obj}
    {Bp : Perturbation b} {Vp : Perturbation v} {l m₁ m₂ : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y)) Bp Vp l)
    (f : Exchange Bp (0 : Perturbation (B.negObj p x')) m₁)
    (g : Exchange Vp (0 : Perturbation (B.posObj p y')) m₂)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    {E : GComplex k} (place : GComplex.Hom (Strict.Trace.complex P) E)
    (first : Bool) (n : ℤ) :
    (markedLinkReading r old newEnd ((w.first f).second g) P ret place first).coeff n =
      (markedLinkReading r old newEnd ((w.second g).first f) P ret place first).coeff n := by
  let J := (B.bands.bankSewing B.negative B.positive p).comp r.functor
  have hbank : ∀ {l' : ℤ}
      (mv : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
        (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
        (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l'),
      (r.bankSegment mv).lower = l' ∧
        ∀ j : ℕ, ((r.bankSegment mv).term j).val = (mv.place J).expand.coeff j := by
    intro l' mv
    exact word_mp_mp_segment (jointPerturbation_zero J (B.negObj p x) (B.posObj p y))
      (jointPerturbation_zero J (B.negObj p x') (B.posObj p y')) (mv.place J) _ _
  have hterm : ∀ j, (r.linkSegment old newEnd ((w.first f).second g)).term j =
      (r.linkSegment old newEnd ((w.second g).first f)).term j := by
    intro j
    apply Subtype.ext
    change (F.C.castHom _ _).f ((r.bankSegment ((w.first f).second g)).term j).val =
      (F.C.castHom _ _).f ((r.bankSegment ((w.second g).first f)).term j).val
    rw [(hbank ((w.first f).second g)).2 j, (hbank ((w.second g).first f)).2 j]
    exact congrArg _ (SweepExchange.exchange_order J (w.place J).expand f g j)
  have hlow : (r.linkSegment old newEnd ((w.first f).second g)).lower =
      (r.linkSegment old newEnd ((w.second g).first f)).lower := by
    change (r.bankSegment ((w.first f).second g)).lower =
      (r.bankSegment ((w.second g).first f)).lower
    rw [(hbank ((w.first f).second g)).1, (hbank ((w.second g).first f)).1]
    omega
  exact reading_coeff_congr P hlow hterm ret place first n

/-- Recutting a marked-link reading preserves the shifted leading arrow on the
specified perfect page (F l.2564–2574, 2971–2976). -/
theorem markedLinkReading_leadingArrow_change_cut (page : SweepPerfectPage (F := F))
    (G : SweepFaceGeometry F) (q : G.geometry.AdaptedPresentation)
    (cutIdx : Fin G.geometry.numCuts) (colIdx : Fin G.geometry.numColors)
    {p : B.bands.Conf} {t t' : F.Link}
    {x x' : S.PieceTangle .neg (B.profile p)} {y y' : S.PieceTangle .pos (B.profile p)}
    (old : C.Reading t (B.profile p) x y) (newEnd : C.Reading t' (B.profile p) x' y')
    {l : ℤ}
    (w : BankMovie (C := B.negative.Cat p) (D := B.positive.Cat p)
      (0 : Perturbation (B.negObj p x)) (0 : Perturbation (B.posObj p y))
      (0 : Perturbation (B.negObj p x')) (0 : Perturbation (B.posObj p y')) l)
    (P : Bimodule F.C F.C) (ret : Segment (P.obj (F.obj t') (F.obj t)))
    (place : GComplex.Hom (Strict.Trace.complex P) (G.endComplex q)) :
    page.leadingArrow G q cutIdx colIdx
        (markedLinkReading r old newEnd w P ret place true) =
      page.leadingArrow G q cutIdx colIdx
        (markedLinkReading r old newEnd w P ret place false) :=
  SweepPerfectPage.leadingArrow_change_cut page G q cutIdx colIdx P
    (r.linkSegment old newEnd w) ret place

end MarkedBankLinkReading

section BraidRecutInvariance

open Gl2 Gl2.Tangle FoamCat

variable {R k : Type} [CommRing R] [Field k] [Algebra k R]
  [Invertible (2 : R)] {P : Pigments R} {B I : Type}
  (F : I → Diagram P k B) {i j : I}

local notation "𝒟" => dgCatOn (fun t => Diagram.complex (F t))

/-- Simultaneous braid-reduction bank recutting preserves the bar-tensor cohomology
class of any pair of closed bank coupons (F l.1346–1359, 2564–2574). -/
theorem braidReduction_recut_banks_cohomologous
    (r : BraidReduction (F i) (F j)) (M : (𝒟).RightModule) (L : (𝒟).LeftModule)
    {m : (M.obj i).V} {x : (L.obj i).V}
    (hm : (M.obj i).d m = 0) (hx : (L.obj i).d x = 0) :
    let e : ((𝒟).Hom i j).V := matrixIncl _ _ r.equiv.hom.f
    let v : ((𝒟).Hom j i).V := matrixIncl _ _ r.equiv.inv.f
    let de : ((𝒟).Hom i j).d e = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.hom.closed).trans (map_zero _))
    let dv : ((𝒟).Hom j i).d v = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.inv.closed).trans (map_zero _))
    let hm' : (M.obj j).d (M.actR j i m v) = 0 := by
      rw [M.d_actR, hm, dv]; simp
    let hx' : (L.obj j).d (L.actL i j e x) = 0 := by
      rw [L.d_actL, de, hx]; simp
    (barTensor M L).cls ((barPair M L j).f (M.actR j i m v ⊗ₜ[k] L.actL i j e x))
        ((barPair M L j).map_closed (GComplex.tensor_closed hm' hx')) =
      (barTensor M L).cls ((barPair M L i).f (m ⊗ₜ[k] x))
        ((barPair M L i).map_closed (GComplex.tensor_closed hm hx)) := by
  intro e v de dv hm' hx'
  obtain ⟨h, hh⟩ := r.recut_banks F M L
  have hrec := hh m x
  rw [hm, hx] at hrec
  have hzero₁ : recutPrimitive M L e v h 0 x = 0 := by
    simp [recutPrimitive, crossingWord]
  have hzero₂ : recutPrimitive M L e v h ((M.obj i).sgn m) 0 = 0 := by
    simp [recutPrimitive, crossingWord]
  rw [hzero₁, hzero₂, add_zero, add_zero] at hrec
  exact (barTensor M L).cls_eq_of_sub_eq_d _ _ (recutPrimitive M L e v h m x) hrec

/-- Pushing forward a simultaneous braid-reduction bank recut along any chain map
(such as old-end evaluation into a page Hom) preserves the cohomology class
(F l.1346–1359, 2564–2574). -/
theorem braidReduction_recut_banks_placed
    (r : BraidReduction (F i) (F j)) (M : (𝒟).RightModule) (L : (𝒟).LeftModule)
    {E : GComplex k} (place : GComplex.Hom (barTensor M L) E)
    {m : (M.obj i).V} {x : (L.obj i).V}
    (hm : (M.obj i).d m = 0) (hx : (L.obj i).d x = 0) :
    let e : ((𝒟).Hom i j).V := matrixIncl _ _ r.equiv.hom.f
    let v : ((𝒟).Hom j i).V := matrixIncl _ _ r.equiv.inv.f
    let de : ((𝒟).Hom i j).d e = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.hom.closed).trans (map_zero _))
    let dv : ((𝒟).Hom j i).d v = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.inv.closed).trans (map_zero _))
    let hm' : (M.obj j).d (M.actR j i m v) = 0 := by
      rw [M.d_actR, hm, dv]; simp
    let hx' : (L.obj j).d (L.actL i j e x) = 0 := by
      rw [L.d_actL, de, hx]; simp
    place.mapH ((barTensor M L).cls ((barPair M L j).f (M.actR j i m v ⊗ₜ[k] L.actL i j e x))
        ((barPair M L j).map_closed (GComplex.tensor_closed hm' hx'))) =
      place.mapH ((barTensor M L).cls ((barPair M L i).f (m ⊗ₜ[k] x))
        ((barPair M L i).map_closed (GComplex.tensor_closed hm hx))) :=
  congrArg place.mapH (braidReduction_recut_banks_cohomologous F r M L hm hx)

/-- The finite antidiagonal bar-paired cocycle of two regularized bank segments
at Laurent order `n` (F l.2515–2523, 2564–2574). -/
def barPairSegment {C : DGCat k} (M : C.RightModule) (L : C.LeftModule) {a : C.Obj}
    (m : Segment (M.obj a)) (x : Segment (L.obj a)) (n : ℤ) : (barTensor M L).cocycles :=
  if m.lower + x.lower ≤ n then
    ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (n - (m.lower + x.lower)).toNat,
      ⟨(barPair M L a).f ((m.term u.1).val ⊗ₜ[k] (x.term u.2).val),
        (barPair M L a).map_closed (GComplex.tensor_closed (m.term u.1).property
          (x.term u.2).property)⟩
  else 0

/-- Act on a regularized right-module segment by a closed degree-`(0,0)` morphism. -/
def rightSegmentAct {C : DGCat k} (M : C.RightModule) {a b : C.Obj}
    (m : Segment (M.obj b)) (v : (C.Hom a b).V)
    (dv : (C.Hom a b).d v = 0) (hv : v ∈ (C.Hom a b).deg 0 0) :
    Segment (M.obj a) where
  lower := m.lower
  term n := ⟨M.actR a b (m.term n).val v, by
    change (M.obj a).d (M.actR a b (m.term n).val v) = 0
    rw [M.d_actR, (m.term n).property, dv]
    simp⟩
  homogeneous n := M.actR_mem a b (m.homogeneous n) hv (add_zero _) (add_zero _)

/-- Act on a regularized left-module segment by a closed degree-`(0,0)` morphism. -/
def leftSegmentAct {C : DGCat k} (L : C.LeftModule) {a b : C.Obj}
    (e : (C.Hom a b).V) (de : (C.Hom a b).d e = 0) (he : e ∈ (C.Hom a b).deg 0 0)
    (x : Segment (L.obj a)) :
    Segment (L.obj b) where
  lower := x.lower
  term n := ⟨L.actL a b e (x.term n).val, by
    change (L.obj b).d (L.actL a b e (x.term n).val) = 0
    rw [L.d_actL, de, (x.term n).property]
    simp⟩
  homogeneous n := L.actL_mem a b he (x.homogeneous n) (zero_add _) (zero_add _)

/-- Simultaneous braid-reduction bank recutting preserves the placed bar-paired
cohomology class of two regularized bank segments at every Laurent order `n : ℤ`
(F l.1346–1359, 2564–2574). -/
theorem braidReduction_recut_banks_segment
    (r : BraidReduction (F i) (F j)) (M : (𝒟).RightModule) (L : (𝒟).LeftModule)
    {E : GComplex k} (place : GComplex.Hom (barTensor M L) E)
    (m : Segment (M.obj i)) (x : Segment (L.obj i)) (n : ℤ) :
    let e : ((𝒟).Hom i j).V := matrixIncl _ _ r.equiv.hom.f
    let v : ((𝒟).Hom j i).V := matrixIncl _ _ r.equiv.inv.f
    let de : ((𝒟).Hom i j).d e = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.hom.closed).trans (map_zero _))
    let dv : ((𝒟).Hom j i).d v = 0 :=
      (matrixIncl_d _ _ _).trans
        ((congrArg (matrixIncl _ _) r.equiv.inv.closed).trans (map_zero _))
    let he : e ∈ ((𝒟).Hom i j).deg 0 0 := matrixIncl_homog _ _ _ _ r.equiv.hom.deg
    let hv : v ∈ ((𝒟).Hom j i).deg 0 0 := matrixIncl_homog _ _ _ _ r.equiv.inv.deg
    let c' := barPairSegment M L (rightSegmentAct M m v dv hv) (leftSegmentAct L e de he x) n
    let c := barPairSegment M L m x n
    place.mapH ((barTensor M L).cls c'.val c'.property) =
      place.mapH ((barTensor M L).cls c.val c.property) := by
  intro e v de dv he hv c' c
  apply congrArg place.mapH
  obtain ⟨h, hh⟩ := r.recut_banks F M L
  by_cases hn : m.lower + x.lower ≤ n
  · refine (barTensor M L).cls_eq_of_sub_eq_d c'.property c.property
      (∑ u ∈ Finset.HasAntidiagonal.antidiagonal (n - (m.lower + x.lower)).toNat,
        recutPrimitive M L e v h (m.term u.1).val (x.term u.2).val) ?_
    rw [map_sum]
    change ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (n - (m.lower + x.lower)).toNat,
        (barTensor M L).d (recutPrimitive M L e v h (m.term u.1).val (x.term u.2).val) =
      (barPairSegment M L (rightSegmentAct M m v dv hv) (leftSegmentAct L e de he x) n).val -
        (barPairSegment M L m x n).val
    simp only [barPairSegment, rightSegmentAct, leftSegmentAct, hn, ite_true, Submodule.coe_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrec := hh (m.term u.1).val (x.term u.2).val
    rw [(m.term u.1).property, (x.term u.2).property] at hrec
    have hz₁ : recutPrimitive M L e v h 0 (x.term u.2).val = 0 := by
      simp [recutPrimitive, crossingWord]
    have hz₂ : recutPrimitive M L e v h ((M.obj i).sgn (m.term u.1).val) 0 = 0 := by
      simp [recutPrimitive, crossingWord]
    rw [hz₁, hz₂, add_zero, add_zero] at hrec
    exact hrec
  · apply GComplex.cls_congr
    simp [c', c, barPairSegment, rightSegmentAct, leftSegmentAct, hn]

end BraidRecutInvariance

/-! ## Section 2: `SweepWidthClause.ofPairedQuotient` and mixed-resolution discharge -/

section WidthClauseAssembly

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {F : FaceTheory k o cut T}

/-- A geometric lower-width mixed resolution supported inside the open collar band
at cut `t`, removing two feet of color `i` without increasing any spectator width
(F l.2874–2878, 2917–2923, 2954–2961). -/
structure MixedResolutionWitness (G : SweepFaceGeometry F)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) where
  /-- The replacement adapted presentation. -/
  replacement : G.geometry.AdaptedPresentation
  /-- The transverse middle height of the replacement inside `(-1/2, 1/2)`. -/
  level : ℝ
  /-- Agreement with `p` outside the open collar band interior. -/
  outside : replacement.toLiftedPresentation.AgreeOutside p.toLiftedPresentation
    (G.geometry.bandInterior t)
  /-- Transversality and interiority at the middle level. -/
  middle : replacement.toLiftedPresentation.FactorizationAt t level
  /-- Two feet of color `i` are removed at the middle level. -/
  throughs : p.toLiftedPresentation.configuration (G.geometry.slice t 0) i ≃
    (replacement.toLiftedPresentation.configuration (G.geometry.slice t level) i ⊕ Fin 2)
  /-- Spectator colors embed into the original feet at the middle level. -/
  spectators : ∀ j, j ≠ i →
    (replacement.toLiftedPresentation.configuration (G.geometry.slice t level) j) ↪
      (p.toLiftedPresentation.configuration (G.geometry.slice t 0) j)

/-- Every supported mixed resolution belongs to the thick lower-width subcategory
on the specified perfect page (F l.2874–2878, 2954–2961). -/
theorem MixedResolutionWitness.mem_thick (P : SweepPerfectPage (F := F))
    {G : SweepFaceGeometry F} {p : G.geometry.AdaptedPresentation}
    {t : Fin G.geometry.numCuts} {i : Fin G.geometry.numColors}
    (w : MixedResolutionWitness G p t i) :
    thick (P.generators G p t i) (P.obj (F.obj (G.link w.replacement))) :=
  P.mixedResolution_mem G p t i w.replacement w.outside w.middle w.throughs w.spectators

/-- One adjacent crossing passage homotopy square whose two mixed corners `A` and `E`
are identified with supported lower-width resolutions (F l.2864–2873, 2920–2927). -/
structure AdjacentPassageStep (P : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) where
  /-- The underlying preadditive category with binary biproducts for the cochain square. -/
  Cat : Type
  /-- Category structure on `Cat`. -/
  [cat : Category Cat]
  /-- Preadditive structure on `Cat`. -/
  [preadditive : Preadditive Cat]
  /-- Zero object in `Cat`. -/
  [zero : HasZeroObject Cat]
  /-- Binary biproducts in `Cat`. -/
  [biproducts : HasBinaryBiproducts Cat]
  /-- First mixed corner complex. -/
  A : CochainComplex Cat ℤ
  /-- Upper-right corner complex. -/
  B : CochainComplex Cat ℤ
  /-- Lower-left corner complex. -/
  D : CochainComplex Cat ℤ
  /-- Second mixed corner complex. -/
  E : CochainComplex Cat ℤ
  /-- Left vertical arrow of the square. -/
  v : A ⟶ D
  /-- Right vertical arrow of the square. -/
  w : B ⟶ E
  /-- Top horizontal arrow of the square. -/
  a : A ⟶ B
  /-- Bottom horizontal arrow of the square. -/
  b : D ⟶ E
  /-- Homotopy witnessing commutativity of the crossing square. -/
  homotopy : Homotopy (v ≫ b) (a ≫ w)
  /-- Exact triangulated placement from the homotopy category to the perfect page. -/
  place : HomotopyCategory Cat (.up ℤ) ⥤ P.Cat
  /-- Shift commutation of `place`. -/
  [commShift : place.CommShift ℤ]
  /-- Triangulatedness of `place`. -/
  [triangulated : place.IsTriangulated]
  /-- Lower-width mixed resolution witness for the first mixed corner `A`. -/
  cornerA : MixedResolutionWitness G p t i
  /-- Lower-width mixed resolution witness for the second mixed corner `E`. -/
  cornerE : MixedResolutionWitness G p t i
  /-- Identification of placed `A` with the first lower-width resolution. -/
  isoA : place.obj ((HomotopyCategory.quotient Cat (.up ℤ)).obj A) ≅
    P.obj (F.obj (G.link cornerA.replacement))
  /-- Identification of placed `E` with the second lower-width resolution. -/
  isoE : place.obj ((HomotopyCategory.quotient Cat (.up ℤ)).obj E) ≅
    P.obj (F.obj (G.link cornerE.replacement))

attribute [instance] AdjacentPassageStep.cat AdjacentPassageStep.preadditive
  AdjacentPassageStep.zero AdjacentPassageStep.biproducts AdjacentPassageStep.commShift
  AdjacentPassageStep.triangulated

/-- The upper route of an `AdjacentPassageStep` becomes an isomorphism in the
lower-width Verdier quotient, discharged directly from its two mixed-resolution
corners (F l.2868–2873, 2920–2927). -/
def AdjacentPassageStep.quotientIso {P : SweepPerfectPage (F := F)}
    {G : SweepFaceGeometry F} {p : G.geometry.AdaptedPresentation}
    {t : Fin G.geometry.numCuts} {i : Fin G.geometry.numColors}
    (step : AdjacentPassageStep P G p t i) :
    let I := thick (P.generators G p t i)
    let Q := HomotopyCategory.quotient step.Cat (.up ℤ)
    I.trW.Q.obj (step.place.obj (Q.obj (CochainComplex.mappingCone step.w))) ≅
      I.trW.Q.obj (step.place.obj (Q.obj (CochainComplex.mappingCone (step.a⟦(1 : ℤ)⟧')))) :=
  P.adjacentPassageIso G p t i step.homotopy step.place
    ((thick (P.generators G p t i)).prop_of_iso step.isoA.symm (step.cornerA.mem_thick P))
    ((thick (P.generators G p t i)).prop_of_iso step.isoE.symm (step.cornerE.mem_thick P))

/-- A finite composable chain of adjacent crossing passages in the lower-width
Verdier quotient, gluing consecutive `AdjacentPassageStep`s by quotient
identifications (F l.2864–2873, 2920–2933). -/
inductive PassageChain (P : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) :
    (thick (P.generators G p t i)).trW.Localization →
      (thick (P.generators G p t i)).trW.Localization → Type 1 where
  /-- A direct quotient isomorphism with zero passage steps. -/
  | base {X Y : (thick (P.generators G p t i)).trW.Localization} (e : X ≅ Y) :
      PassageChain P G p t i X Y
  /-- Prepend one adjacent crossing passage step with two lower-width corners. -/
  | step {X Z : (thick (P.generators G p t i)).trW.Localization}
      (s : AdjacentPassageStep P G p t i)
      (enter : X ≅ (thick (P.generators G p t i)).trW.Q.obj
        (s.place.obj ((HomotopyCategory.quotient s.Cat (.up ℤ)).obj
          (CochainComplex.mappingCone s.w))))
      (rest : PassageChain P G p t i
        ((thick (P.generators G p t i)).trW.Q.obj
          (s.place.obj ((HomotopyCategory.quotient s.Cat (.up ℤ)).obj
            (CochainComplex.mappingCone (s.a⟦(1 : ℤ)⟧'))))) Z) :
      PassageChain P G p t i X Z

/-- Compose all adjacent passage steps in a `PassageChain` into a single isomorphism
in the lower-width Verdier quotient (F l.2920–2933). -/
def PassageChain.toIso {P : SweepPerfectPage (F := F)} {G : SweepFaceGeometry F}
    {p : G.geometry.AdaptedPresentation} {t : Fin G.geometry.numCuts}
    {i : Fin G.geometry.numColors}
    {X Y : (thick (P.generators G p t i)).trW.Localization} :
    PassageChain P G p t i X Y → (X ≅ Y)
  | .base e => e
  | .step s enter rest => enter ≪≫ s.quotientIso ≪≫ rest.toIso

/-- A paired-quotient certificate for the leading arrow of a signed sweep reading at
cut `t`, color `i`: an outward quotient isomorphism and a returning quotient
isomorphism whose composite equals `Q.map (P.leadingArrow G p t i R)`
(F l.2925–2933, 2965–2976). -/
structure PairedQuotientWitness (P : SweepPerfectPage (F := F)) (G : SweepFaceGeometry F)
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts)
    (i : Fin G.geometry.numColors) (R : SignedSweepReading (G.endComplex p)) where
  /-- The intermediate object in the lower-width Verdier quotient. -/
  middle : (thick (P.generators G p t i)).trW.Localization
  /-- The outward sweep isomorphism in the Verdier quotient. -/
  outward : (thick (P.generators G p t i)).trW.Q.obj (P.obj (F.obj (G.link p))) ≅ middle
  /-- The returning sweep isomorphism in the Verdier quotient. -/
  returning : middle ≅ (thick (P.generators G p t i)).trW.Q.obj
    ((shiftFunctor P.Cat (2 * (p.width t i : ℤ))).obj
      ((P.quantumShift (-(2 * (p.width t i : ℤ)))).obj (P.obj (F.obj (G.link p)))))
  /-- The quotient image of the actual leading arrow factors as `outward ≫ returning`. -/
  reading : (thick (P.generators G p t i)).trW.Q.map (P.leadingArrow G p t i R) =
    outward.hom ≫ returning.hom

/-- Discharge Verdier invertibility of `P.leadingArrow` from a `PairedQuotientWitness`
via `SweepPerfectPage.leading_of_paired_quotient` (F l.2925–2933, 2965–2976). -/
theorem PairedQuotientWitness.leading_trW {P : SweepPerfectPage (F := F)}
    {G : SweepFaceGeometry F} {p : G.geometry.AdaptedPresentation}
    {t : Fin G.geometry.numCuts} {i : Fin G.geometry.numColors}
    {R : SignedSweepReading (G.endComplex p)}
    (w : PairedQuotientWitness P G p t i R) :
    (thick (P.generators G p t i)).trW (P.leadingArrow G p t i R) :=
  P.leading_of_paired_quotient G p t i R w.outward w.returning w.reading

/-- Build a `PairedQuotientWitness` from two finite chains of adjacent crossing passages
(outward and returning) whose composite in the Verdier quotient matches the leading
arrow (F l.2864–2873, 2920–2976). -/
def PairedQuotientWitness.ofPassageChains {P : SweepPerfectPage (F := F)}
    {G : SweepFaceGeometry F} {p : G.geometry.AdaptedPresentation}
    {t : Fin G.geometry.numCuts} {i : Fin G.geometry.numColors}
    {R : SignedSweepReading (G.endComplex p)}
    {middle : (thick (P.generators G p t i)).trW.Localization}
    (outChain : PassageChain P G p t i
      ((thick (P.generators G p t i)).trW.Q.obj (P.obj (F.obj (G.link p)))) middle)
    (retChain : PassageChain P G p t i middle
      ((thick (P.generators G p t i)).trW.Q.obj
        ((shiftFunctor P.Cat (2 * (p.width t i : ℤ))).obj
          ((P.quantumShift (-(2 * (p.width t i : ℤ)))).obj (P.obj (F.obj (G.link p)))))))
    (hread : (thick (P.generators G p t i)).trW.Q.map (P.leadingArrow G p t i R) =
      outChain.toIso.hom ≫ retChain.toIso.hom) :
    PairedQuotientWitness P G p t i R where
  middle := middle
  outward := outChain.toIso
  returning := retChain.toIso
  reading := hread

/-- Constructive builder for `SweepWidthClause` from a family of `PairedQuotientWitness`
certificates (discharging the positive-width Verdier invertibility clause via
`leading_of_paired_quotient`, F l.2485–2496, 2925–2976). -/
theorem _root_.ExoticS4.SweepWidthClause.ofPairedQuotient
    {G : SweepFaceGeometry F} {P : SweepPerfectPage (F := F)}
    {read : ∀ (p : G.geometry.AdaptedPresentation) (_ : Fin G.geometry.numCuts)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p)}
    {torus : ∀ p t i, (Strict.Trace.complex (read p t i).exterior).cocycles}
    (regular : ∀ p t i, (∀ j, p.width t j = 0) → ∀ n < 0, (read p t i).coeff n = 0)
    (specialize : ∀ p t i, (∀ j, p.width t j = 0) →
      (read p t i).coeff 0 = (read p t i).evaluate (torus p t i))
    (poleBound : ∀ p t i, p.toLiftedPresentation.IdentityBand t →
      p.toLiftedPresentation.Balanced t 0 → ∀ n < -(p.width t i : ℤ), (read p t i).coeff n = 0)
    (witness : ∀ p t i, p.toLiftedPresentation.IdentityBand t →
      p.toLiftedPresentation.Balanced t 0 → 0 < p.width t i →
      PairedQuotientWitness P G p t i (read p t i)) :
    SweepWidthClause G P read torus where
  regular := regular
  specialize := specialize
  pole_bound := poleBound
  leading p t i hwire hbal hpos := (witness p t i hwire hbal hpos).leading_trW

/-- Constructive builder for `SweepWidthClause` when each collar reading is built from
two regularized segments: both `regular` and `pole_bound` are automatically discharged
from the segment clearing bounds via `SignedSweepReading.coeff_below`, and `leading`
is discharged from `PairedQuotientWitness` (F l.2485–2496, 2515–2546, 2920–2976). -/
theorem sweepWidthClause_of_segmentReadings
    {G : SweepFaceGeometry F} {P : SweepPerfectPage (F := F)}
    (cutCat : G.geometry.AdaptedPresentation → Fin G.geometry.numCuts →
      Fin G.geometry.numColors → DGCat k)
    (Pext : ∀ p t i, Bimodule (cutCat p t i) (cutCat p t i))
    (srcObj dstObj : ∀ p t i, (cutCat p t i).Obj)
    (segF : ∀ p t i, Segment ((cutCat p t i).Hom (dstObj p t i) (srcObj p t i)))
    (segX : ∀ p t i, Segment ((Pext p t i).obj (srcObj p t i) (dstObj p t i)))
    (place : ∀ p t i, GComplex.Hom (Strict.Trace.complex (Pext p t i)) (G.endComplex p))
    (first : G.geometry.AdaptedPresentation → Fin G.geometry.numCuts →
      Fin G.geometry.numColors → Bool)
    (torus : ∀ p t i, (Strict.Trace.complex (Pext p t i)).cocycles)
    (hreg : ∀ p t i, (∀ j, p.width t j = 0) → 0 ≤ (segF p t i).lower + (segX p t i).lower)
    (hspec : ∀ p t i, (∀ j, p.width t j = 0) →
      (SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
          (place p t i) (first p t i)).coeff 0 =
        (SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
          (place p t i) (first p t i)).evaluate (torus p t i))
    (hpole : ∀ p t i, p.toLiftedPresentation.IdentityBand t →
      p.toLiftedPresentation.Balanced t 0 →
      -(p.width t i : ℤ) ≤ (segF p t i).lower + (segX p t i).lower)
    (witness : ∀ p t i, p.toLiftedPresentation.IdentityBand t →
      p.toLiftedPresentation.Balanced t 0 → 0 < p.width t i →
      PairedQuotientWitness P G p t i
        (SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
          (place p t i) (first p t i))) :
    SweepWidthClause G P
      (fun p t i => SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
        (place p t i) (first p t i))
      torus :=
  SweepWidthClause.ofPairedQuotient
    (fun p t i hw _ hn =>
      SignedSweepReading.coeff_below _ _ _ _ _ (lt_of_lt_of_le hn (hreg p t i hw)))
    hspec
    (fun p t i hwire hbal _ hn =>
      SignedSweepReading.coeff_below _ _ _ _ _ (lt_of_lt_of_le hn (hpole p t i hwire hbal)))
    witness

/-- Recutting a segment-assembled collar reading (`true` ↔ `false`) preserves the
entire `SweepWidthClause` (F l.2564–2574, 2971–2976). -/
theorem sweepWidthClause_change_cut
    {G : SweepFaceGeometry F} {P : SweepPerfectPage (F := F)}
    (cutCat : G.geometry.AdaptedPresentation → Fin G.geometry.numCuts →
      Fin G.geometry.numColors → DGCat k)
    (Pext : ∀ p t i, Bimodule (cutCat p t i) (cutCat p t i))
    (srcObj dstObj : ∀ p t i, (cutCat p t i).Obj)
    (segF : ∀ p t i, Segment ((cutCat p t i).Hom (dstObj p t i) (srcObj p t i)))
    (segX : ∀ p t i, Segment ((Pext p t i).obj (srcObj p t i) (dstObj p t i)))
    (place : ∀ p t i, GComplex.Hom (Strict.Trace.complex (Pext p t i)) (G.endComplex p))
    (torus : ∀ p t i, (Strict.Trace.complex (Pext p t i)).cocycles)
    (h : SweepWidthClause G P
      (fun p t i => SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
        (place p t i) true)
      torus) :
    SweepWidthClause G P
      (fun p t i => SignedSweepReading.reading (Pext p t i) (segF p t i) (segX p t i)
        (place p t i) false)
      torus where
  regular p t i hw n hn := by
    rw [← SignedSweepReading.coeff_change_cut]
    exact h.regular p t i hw n hn
  specialize p t i hw := by
    rw [← SignedSweepReading.coeff_change_cut]
    exact h.specialize p t i hw
  pole_bound p t i hwire hbal n hn := by
    rw [← SignedSweepReading.coeff_change_cut]
    exact h.pole_bound p t i hwire hbal n hn
  leading p t i hwire hbal hpos := by
    rw [← SweepPerfectPage.leadingArrow_change_cut]
    exact h.leading p t i hwire hbal hpos

end WidthClauseAssembly

/-! ## Section 3: Vacuum cohomology algebra and `SweepTheory.ofExchangeReadings` -/

section VacuumAlgebra

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel}

/-- The `k`-algebra structure on the cohomological endomorphism ring of any object
in a dg category over `k`. -/
@[instance_reducible]
def cohEndAlgebra (C : DGCat k) (a : C.Obj) :
    letI := DGCat.cohEndRing C a
    Algebra k (C.Hom a a).H :=
  letI := DGCat.cohEndRing C a
  Algebra.ofModule (fun c x y => by
    rw [DGCat.cohEnd_mul, DGCat.cohEnd_mul]
    exact LinearMap.map_smul₂ (C.comp a a a).mapH₂ c x y)
    (fun c x y => by
      rw [DGCat.cohEnd_mul, DGCat.cohEnd_mul]
      exact map_smul ((C.comp a a a).mapH₂ x) c y)

/-- Two closed vacuum endomorphisms are cohomologous if and only if they have the
same cohomology class in `H*(End(vacObj))`. -/
theorem vacCohomologous_iff_cls_eq (F : FaceTheory k o cut T)
    {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0) :
    F.VacCohomologous a b ↔
      (F.C.Hom F.vacObj F.vacObj).cls a ha = (F.C.Hom F.vacObj F.vacObj).cls b hb := by
  constructor
  · rintro ⟨z, hz⟩
    exact (F.C.Hom F.vacObj F.vacObj).cls_eq_of_sub_eq_d ha hb z hz.symm
  · intro h
    change Submodule.Quotient.mk (p := (F.C.Hom F.vacObj F.vacObj).coboundaries.comap
        (F.C.Hom F.vacObj F.vacObj).cocycles.subtype)
      (⟨a, ha⟩ : (F.C.Hom F.vacObj F.vacObj).cocycles) =
      Submodule.Quotient.mk (⟨b, hb⟩ : (F.C.Hom F.vacObj F.vacObj).cocycles) at h
    rw [Submodule.Quotient.eq] at h
    obtain ⟨z, hz⟩ := h
    exact ⟨z, hz.symm⟩

/-- The product of two closed vacuum endomorphisms is closed. -/
theorem vacMul_closed (F : FaceTheory k o cut T)
    {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0) :
    (F.C.Hom F.vacObj F.vacObj).d (F.vacMul a b) = 0 :=
  (F.C.comp F.vacObj F.vacObj F.vacObj).map_closed (GComplex.tensor_closed ha hb)

/-- Passing to cohomology carries `FaceTheory.vacMul` to multiplication in
`DGCat.cohEndRing F.C F.vacObj`. -/
theorem cls_vacMul (F : FaceTheory k o cut T)
    {a b : (F.C.Hom F.vacObj F.vacObj).V}
    (ha : (F.C.Hom F.vacObj F.vacObj).d a = 0)
    (hb : (F.C.Hom F.vacObj F.vacObj).d b = 0) :
    letI := DGCat.cohEndRing F.C F.vacObj
    (F.C.Hom F.vacObj F.vacObj).cls (F.vacMul a b) (vacMul_closed F ha hb) =
      (F.C.Hom F.vacObj F.vacObj).cls a ha * (F.C.Hom F.vacObj F.vacObj).cls b hb := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  rw [DGCat.cohEnd_mul, GComplex.Hom.mapH₂_cls]
  rfl

/-- Addition of cocycle classes in any `GComplex`. -/
theorem cls_add_eq {A : GComplex k} {a b : A.V} (ha : A.d a = 0) (hb : A.d b = 0) :
    A.cls (a + b) (by rw [map_add, ha, hb, add_zero]) = A.cls a ha + A.cls b hb :=
  rfl

/-- The class of `2 • id` equals `2` in `DGCat.cohEndRing F.C F.vacObj`. -/
theorem cls_two_smul_id (F : FaceTheory k o cut T) :
    letI := DGCat.cohEndRing F.C F.vacObj
    (F.C.Hom F.vacObj F.vacObj).cls ((2 : k) • F.C.id F.vacObj)
        (by rw [map_smul, F.C.id_closed, smul_zero]) = 2 := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  have h1 : (F.C.Hom F.vacObj F.vacObj).cls (F.C.id F.vacObj) (F.C.id_closed F.vacObj) = 1 :=
    rfl
  change (2 : k) • (F.C.Hom F.vacObj F.vacObj).cls (F.C.id F.vacObj) (F.C.id_closed F.vacObj) = 2
  rw [h1, two_smul, one_add_one_eq_two]

/-- Extract the order-zero chain representative on `F.vacObj` from a `SignedSweepReading`
on `G.endComplex G.vacuum` by transporting along `G.vacuumEnd_eq` (F l.2465–2468). -/
def vacValueOfReading {F : FaceTheory k o cut T} (G : SweepFaceGeometry F)
    (R : SignedSweepReading (G.endComplex G.vacuum)) :
    (F.C.Hom F.vacObj F.vacObj).V :=
  cast (congrArg GComplex.V G.vacuumEnd_eq) (R.chainCoeff 0)

private theorem vacValueOfReading_closed_aux {A B : GComplex k} (h : A = B)
    {x : A.V} (hx : A.d x = 0) :
    B.d (cast (congrArg GComplex.V h) x) = 0 := by
  subst h
  exact hx

private theorem vacValueOfReading_class_aux {A B : GComplex k} (h : A = B)
    {x : A.V} (hx : A.d x = 0) :
    B.cls (cast (congrArg GComplex.V h) x) (vacValueOfReading_closed_aux h hx) =
      cast (congrArg GComplex.H h) (A.cls x hx) := by
  subst h
  rfl

/-- The transported order-zero chain representative is closed. -/
theorem vacValueOfReading_closed {F : FaceTheory k o cut T} (G : SweepFaceGeometry F)
    (R : SignedSweepReading (G.endComplex G.vacuum)) :
    (F.C.Hom F.vacObj F.vacObj).d (vacValueOfReading G R) = 0 :=
  vacValueOfReading_closed_aux G.vacuumEnd_eq (R.chainCoeff_closed 0)

/-- The cohomology class of `vacValueOfReading` agrees with the transported order-zero
sweep coefficient (F l.2465–2468). -/
theorem vacValueOfReading_class {F : FaceTheory k o cut T} (G : SweepFaceGeometry F)
    (R : SignedSweepReading (G.endComplex G.vacuum)) :
    (F.C.Hom F.vacObj F.vacObj).cls (vacValueOfReading G R) (vacValueOfReading_closed G R) =
      cast (congrArg GComplex.H G.vacuumEnd_eq) (R.coeff 0) :=
  (vacValueOfReading_class_aux G.vacuumEnd_eq (R.chainCoeff_closed 0)).trans
    (congrArg (cast (congrArg GComplex.H G.vacuumEnd_eq)) (R.coeff_eq_chainCoeff 0).symm)

/-- **Assembly of `SweepTheory k F G` from regularized `SignedSweepReading` families
and a vacuum `CyclicSkeinTrace` (Paper F §§3–4, F.13–F.25):**
automatically discharges `laurent`, `vac_regular`, `vacValue`, `vacValue_closed`,
`vacValue_class`, `vacT_one`, `vacT_conj`, `vacT_comm`, `vacT_trace`, and
`vacValue_paired` (`P_g = T_g T_{g⁻¹}`). -/
def _root_.ExoticS4.SweepTheory.ofExchangeReadings
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (reading : ∀ (_ : G.Word) (p : G.geometry.AdaptedPresentation)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p))
    (poleBound : G.Word → G.geometry.AdaptedPresentation → Fin G.geometry.numColors → ℤ)
    (readingBelow : ∀ g p i n, n < poleBound g p i → (reading g p i).coeff n = 0)
    (vacRegularBound : ∀ g i, 0 ≤ poleBound g G.vacuum i)
    (coeffInv : ∀ g p i n, (reading g⁻¹ p i).coeff n = (reading g p i).coeff n)
    (coeffConj : ∀ g h p i n, (reading (h * g * h⁻¹) p i).coeff n = (reading g p i).coeff n)
    (coeffOne : ∀ p i (n : ℤ), (reading 1 p i).coeff n =
      if n = 0 then (4 : k) • (G.endComplex p).cls (F.C.id _) (F.C.id_closed _) else 0)
    (collarReading : ∀ (p : G.geometry.AdaptedPresentation) (_ : Fin G.geometry.numCuts)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p))
    (collarReadingClass : ∀ p t i n,
      (collarReading p t i).coeff n = (reading (G.cutWord t) p i).coeff n)
    (torusPair : ∀ p t i, (Strict.Trace.complex (collarReading p t i).exterior).cocycles)
    (perfectPage : SweepPerfectPage (F := F))
    (atCuts : SweepWidthClause G perfectPage collarReading torusPair)
    (Lift : Type) [Group Lift] (proj : Lift →* G.Word) (projSurj : Function.Surjective proj)
    {A : Type*} [CommRing A] (S : CyclicSkeinTrace Lift A)
    (ι : letI := DGCat.cohEndRing F.C F.vacObj
      A →+* (F.C.Hom F.vacObj F.vacObj).H)
    (vacT : Lift → (F.C.Hom F.vacObj F.vacObj).V)
    (vacTClosed : ∀ g, (F.C.Hom F.vacObj F.vacObj).d (vacT g) = 0)
    (vacTDeg : ∀ g, vacT g ∈ (F.C.Hom F.vacObj F.vacObj).deg 0 0)
    (vacTClass : ∀ g, (F.C.Hom F.vacObj F.vacObj).cls (vacT g) (vacTClosed g) = ι (S.trace g))
    (vacPairedClass : ∀ g,
      cast (congrArg GComplex.H G.vacuumEnd_eq)
          ((reading (proj g) G.vacuum G.vacuumColor).coeff 0) =
        ι (S.trace g * S.trace g⁻¹)) :
    SweepTheory k F G :=
  letI := DGCat.cohEndRing F.C F.vacObj
  { reading := reading
    laurent := fun g p i => ⟨poleBound g p i, fun n hn => readingBelow g p i n hn⟩
    coeff_inv := coeffInv
    coeff_conj := coeffConj
    coeff_one := coeffOne
    vac_regular := fun g i n hn =>
      readingBelow g G.vacuum i n (lt_of_lt_of_le hn (vacRegularBound g i))
    collarReading := collarReading
    collarReading_class := collarReadingClass
    torusPair := torusPair
    perfectPage := perfectPage
    atCuts := atCuts
    vacValue := fun g => vacValueOfReading G (reading g G.vacuum G.vacuumColor)
    vacValue_closed := fun g => vacValueOfReading_closed G (reading g G.vacuum G.vacuumColor)
    vacValue_class := fun g => vacValueOfReading_class G (reading g G.vacuum G.vacuumColor)
    Lift := Lift
    proj := proj
    proj_surjective := projSurj
    vacT := vacT
    vacT_closed := vacTClosed
    vacT_deg := vacTDeg
    vacT_one := by
      refine (vacCohomologous_iff_cls_eq F (vacTClosed 1)
        (by rw [map_smul, F.C.id_closed, smul_zero])).2 ?_
      rw [vacTClass 1, S.one, map_ofNat, cls_two_smul_id F]
    vacT_conj := fun g h => by
      refine (vacCohomologous_iff_cls_eq F (vacTClosed (h * g * h⁻¹)) (vacTClosed g)).2 ?_
      rw [vacTClass, vacTClass, S.conj]
    vacT_comm := fun g h => by
      refine (vacCohomologous_iff_cls_eq F (vacMul_closed F (vacTClosed g) (vacTClosed h))
        (vacMul_closed F (vacTClosed h) (vacTClosed g))).2 ?_
      rw [cls_vacMul F (vacTClosed g) (vacTClosed h), cls_vacMul F (vacTClosed h) (vacTClosed g),
        vacTClass, vacTClass, ← map_mul, ← map_mul, mul_comm]
    vacT_trace := fun g h j => by
      have hgh := vacMul_closed F (vacTClosed g) (vacTClosed h)
      have hghj := vacMul_closed F hgh (vacTClosed j)
      have hhj := vacMul_closed F (vacTClosed g) (vacTClosed (h * j))
      have hjg := vacMul_closed F (vacTClosed h) (vacTClosed (j * g))
      have hgh' := vacMul_closed F (vacTClosed j) (vacTClosed (g * h))
      have hL₁ : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (F.vacMul (vacT g) (vacT h)) (vacT j) + vacT (g * h * j)) = 0 := by
        rw [map_add, hghj, vacTClosed, add_zero]
      have hL : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (F.vacMul (vacT g) (vacT h)) (vacT j) +
            vacT (g * h * j) + vacT (g * j * h)) = 0 := by
        rw [map_add, hL₁, vacTClosed, add_zero]
      have hR₁ : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (vacT g) (vacT (h * j)) + F.vacMul (vacT h) (vacT (j * g))) = 0 := by
        rw [map_add, hhj, hjg, add_zero]
      have hR : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (vacT g) (vacT (h * j)) + F.vacMul (vacT h) (vacT (j * g)) +
            F.vacMul (vacT j) (vacT (g * h))) = 0 := by
        rw [map_add, hR₁, hgh', add_zero]
      refine (vacCohomologous_iff_cls_eq F hL hR).2 ?_
      have hpol : S.trace g * S.trace h * S.trace j + S.trace (g * h * j) + S.trace (g * j * h) =
          S.trace g * S.trace (h * j) + S.trace h * S.trace (j * g) +
            S.trace j * S.trace (g * h) := by
        linear_combination S.polarized g h j
      have hmap := congrArg ι hpol
      simp only [map_add, map_mul] at hmap
      have hclsL :
          (F.C.Hom F.vacObj F.vacObj).cls
              (F.vacMul (F.vacMul (vacT g) (vacT h)) (vacT j) +
                vacT (g * h * j) + vacT (g * j * h)) hL =
            ι (S.trace g) * ι (S.trace h) * ι (S.trace j) +
              ι (S.trace (g * h * j)) + ι (S.trace (g * j * h)) := by
        rw [cls_add_eq hL₁ (vacTClosed _), cls_add_eq hghj (vacTClosed _),
          cls_vacMul F hgh (vacTClosed j), cls_vacMul F (vacTClosed g) (vacTClosed h),
          vacTClass, vacTClass, vacTClass, vacTClass, vacTClass]
      have hclsR :
          (F.C.Hom F.vacObj F.vacObj).cls
              (F.vacMul (vacT g) (vacT (h * j)) + F.vacMul (vacT h) (vacT (j * g)) +
                F.vacMul (vacT j) (vacT (g * h))) hR =
            ι (S.trace g) * ι (S.trace (h * j)) + ι (S.trace h) * ι (S.trace (j * g)) +
              ι (S.trace j) * ι (S.trace (g * h)) := by
        rw [cls_add_eq hR₁ hgh', cls_add_eq hhj hjg,
          cls_vacMul F (vacTClosed g) (vacTClosed (h * j)),
          cls_vacMul F (vacTClosed h) (vacTClosed (j * g)),
          cls_vacMul F (vacTClosed j) (vacTClosed (g * h)),
          vacTClass, vacTClass, vacTClass, vacTClass, vacTClass, vacTClass]
      exact hclsL.trans (hmap.trans hclsR.symm)
    vacValue_paired := fun g => by
      refine (vacCohomologous_iff_cls_eq F
        (vacValueOfReading_closed G (reading (proj g) G.vacuum G.vacuumColor))
        (vacMul_closed F (vacTClosed g) (vacTClosed g⁻¹))).2 ?_
      rw [vacValueOfReading_class, vacPairedClass g, map_mul,
        cls_vacMul F (vacTClosed g) (vacTClosed g⁻¹), vacTClass, vacTClass] }

/-- Conditional assembly of `SweepTheory k F G`, given a `CyclicSweepFamily` of commuting
regularized vacuum sweep operators together with sweep evaluation, pole-bound, exchange, and
vacuum compatibility hypotheses (connecting `CyclicSweepTrace.lean` with `Sweep.lean`,
F l.2500–2619). -/
def sweepTheoryOfCyclicSweepFamily
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (reading : ∀ (_ : G.Word) (p : G.geometry.AdaptedPresentation)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p))
    (poleBound : G.Word → G.geometry.AdaptedPresentation → Fin G.geometry.numColors → ℤ)
    (readingBelow : ∀ g p i n, n < poleBound g p i → (reading g p i).coeff n = 0)
    (vacRegularBound : ∀ g i, 0 ≤ poleBound g G.vacuum i)
    (coeffInv : ∀ g p i n, (reading g⁻¹ p i).coeff n = (reading g p i).coeff n)
    (coeffConj : ∀ g h p i n, (reading (h * g * h⁻¹) p i).coeff n = (reading g p i).coeff n)
    (coeffOne : ∀ p i (n : ℤ), (reading 1 p i).coeff n =
      if n = 0 then (4 : k) • (G.endComplex p).cls (F.C.id _) (F.C.id_closed _) else 0)
    (collarReading : ∀ (p : G.geometry.AdaptedPresentation) (_ : Fin G.geometry.numCuts)
      (_ : Fin G.geometry.numColors), SignedSweepReading (G.endComplex p))
    (collarReadingClass : ∀ p t i n,
      (collarReading p t i).coeff n = (reading (G.cutWord t) p i).coeff n)
    (torusPair : ∀ p t i, (Strict.Trace.complex (collarReading p t i).exterior).cocycles)
    (perfectPage : SweepPerfectPage (F := F))
    (atCuts : SweepWidthClause G perfectPage collarReading torusPair)
    (Lift : Type) [Group Lift] (proj : Lift →* G.Word) (projSurj : Function.Surjective proj)
    {E : Type*} [Ring E] [Algebra k E] (fam : CyclicSweepFamily k E Lift)
    (hreg : ∀ g, fam.poleBound g = 0)
    (ι : letI := DGCat.cohEndRing F.C F.vacObj
      letI := fam.coeffCommRing
      @RingHom fam.CoeffAlgebra (F.C.Hom F.vacObj F.vacObj).H
        fam.coeffCommRing.toNonAssocSemiring _)
    (vacT : Lift → (F.C.Hom F.vacObj F.vacObj).V)
    (vacTClosed : ∀ g, (F.C.Hom F.vacObj F.vacObj).d (vacT g) = 0)
    (vacTDeg : ∀ g, vacT g ∈ (F.C.Hom F.vacObj F.vacObj).deg 0 0)
    (vacTClass : ∀ g,
      (F.C.Hom F.vacObj F.vacObj).cls (vacT g) (vacTClosed g) =
        ι (sweepCoeffVal k fam.op g 0))
    (vacPairedClass : ∀ g,
      cast (congrArg GComplex.H G.vacuumEnd_eq)
          ((reading (proj g) G.vacuum G.vacuumColor).coeff 0) =
        ι ⟨(pairedSweep fam.op g).coeff 0, by
          rw [pairedSweep_coeff_zero_of_regular fam.op g (hreg g) (hreg g⁻¹)]
          exact Subalgebra.mul_mem _ (sweepCoeffVal k fam.op g 0).property
            (sweepCoeffVal k fam.op g⁻¹ 0).property⟩) :
    SweepTheory k F G :=
  letI : CommRing fam.CoeffAlgebra := fam.coeffCommRing
  SweepTheory.ofExchangeReadings reading poleBound readingBelow vacRegularBound
    coeffInv coeffConj coeffOne collarReading collarReadingClass torusPair
    perfectPage atCuts Lift proj projSurj fam.toCyclicSkeinTrace ι
    vacT vacTClosed vacTDeg vacTClass (fun g => by
      rw [vacPairedClass g]
      refine congrArg ι (Subtype.ext ?_)
      exact pairedSweep_coeff_zero_of_regular fam.op g (hreg g) (hreg g⁻¹))

end VacuumAlgebra

/-! ## Section 4: `SL₂` vacuum-point transfer from `SweepTheory` -/

section SL2VacuumTransfer

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel}

/-- Promote any `RankTwoTrace Γ A` over a commutative ring with `2` invertible to a
`CyclicSkeinTrace Γ A` using `RankTwoTrace.det` and `RankTwoTrace.recurrence`
(F l.2581–2619). -/
def rankTwoTraceToCyclicSkeinTrace {Γ A : Type*} [Group Γ] [CommRing A] [Invertible (2 : A)]
    (tr : RankTwoTrace Γ A) : CyclicSkeinTrace Γ A where
  trace := tr.trace
  detChar :=
    { toFun := tr.det
      map_one' := tr.det_one
      map_mul' := tr.det_mul }
  one := tr.one
  conj g h := tr.conjugate h g
  skein g h := by
    have hrec := tr.recurrence (g * h⁻¹) h
    have h1 : g * h⁻¹ * h = g := inv_mul_cancel_right g h
    rw [h1] at hrec
    linear_combination -hrec

/-- The cohomology class of the unlifted vacuum sweep `W.vacT g` in `H*(End(vacObj))`. -/
def vacTraceClass {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) (g : W.Lift) : (F.C.Hom F.vacObj F.vacObj).H :=
  (F.C.Hom F.vacObj F.vacObj).cls (W.vacT g) (W.vacT_closed g)

/-- The `k`-subalgebra of `H*(End(vacObj))` generated by the unlifted vacuum sweep
classes `W.vacT g` (F l.2460–2468). -/
def vacSweepAlgebra {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) :
    letI := DGCat.cohEndRing F.C F.vacObj
    letI := cohEndAlgebra F.C F.vacObj
    Subalgebra k (F.C.Hom F.vacObj F.vacObj).H :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  Algebra.adjoin k (Set.range (vacTraceClass W))

/-- Commutativity of multiplication on `vacSweepAlgebra W`, discharged from
`SweepTheory.vacT_comm` (F l.2460). -/
theorem vacSweepAlgebra_mul_comm {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) :
    letI := DGCat.cohEndRing F.C F.vacObj
    letI := cohEndAlgebra F.C F.vacObj
    ∀ x y : vacSweepAlgebra W, x * y = y * x := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  let _ := cohEndAlgebra F.C F.vacObj
  have hgen : ∀ g h : W.Lift, vacTraceClass W g * vacTraceClass W h =
      vacTraceClass W h * vacTraceClass W g := by
    intro g h
    simp only [vacTraceClass]
    rw [← cls_vacMul F (W.vacT_closed g) (W.vacT_closed h),
      ← cls_vacMul F (W.vacT_closed h) (W.vacT_closed g)]
    exact (vacCohomologous_iff_cls_eq F _ _).1 (W.vacT_comm g h)
  have hcomm : ∀ x ∈ vacSweepAlgebra W, ∀ y ∈ vacSweepAlgebra W, x * y = y * x := by
    intro x hx
    refine Algebra.adjoin_induction (hx := hx)
      (mem := ?_) (algebraMap := ?_) (add := ?_) (mul := ?_)
    · rintro _ ⟨g, rfl⟩ y hy
      refine Algebra.adjoin_induction (hx := hy)
        (mem := ?_) (algebraMap := ?_) (add := ?_) (mul := ?_)
      · rintro _ ⟨h, rfl⟩
        exact hgen g h
      · intro r
        exact (Algebra.commutes r _).symm
      · intro u v _ _ hu hv
        rw [mul_add, add_mul, hu, hv]
      · intro u v _ _ hu hv
        rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
    · intro r y _
      exact Algebra.commutes r y
    · intro u v _ _ hu hv y hy
      rw [add_mul, mul_add, hu y hy, hv y hy]
    · intro u v _ _ hu hv y hy
      rw [mul_assoc, hv y hy, ← mul_assoc, hu y hy, mul_assoc]
  intro x y
  exact Subtype.ext (hcomm x.val x.property y.val y.property)

/-- The commutative ring structure on `vacSweepAlgebra W` (F l.2460). -/
@[instance_reducible]
def vacSweepCommRing {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) :
    letI := DGCat.cohEndRing F.C F.vacObj
    letI := cohEndAlgebra F.C F.vacObj
    CommRing (vacSweepAlgebra W) :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  { (inferInstance : Ring (vacSweepAlgebra W)) with
    mul_comm := vacSweepAlgebra_mul_comm W }

/-- The unlifted vacuum trace generator `T_g` viewed inside `vacSweepAlgebra W`. -/
def vacSweepGen {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) (g : W.Lift) : vacSweepAlgebra W :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  ⟨vacTraceClass W g, Algebra.subset_adjoin ⟨g, rfl⟩⟩

/-- The paired vacuum sweep `T_g * T_{g⁻¹}` inside `vacSweepAlgebra W`. -/
def vacSweepPaired {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) (g : W.Lift) : vacSweepAlgebra W :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  vacSweepGen W g * vacSweepGen W g⁻¹

/-- The paired element `vacSweepPaired W g` has underlying cohomology class equal to
the centered order-zero vacuum coefficient `W.vacuumCoeff (W.proj g) 0` (F l.2468). -/
theorem vacSweepPaired_val {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) (g : W.Lift) :
    (vacSweepPaired W g).val = W.vacuumCoeff (W.proj g) 0 := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  let _ := cohEndAlgebra F.C F.vacObj
  change vacTraceClass W g * vacTraceClass W g⁻¹ = W.vacuumCoeff (W.proj g) 0
  simp only [vacTraceClass]
  rw [← cls_vacMul F (W.vacT_closed g) (W.vacT_closed g⁻¹)]
  exact ((vacCohomologous_iff_cls_eq F (W.vacValue_closed (W.proj g))
      (vacMul_closed F (W.vacT_closed g) (W.vacT_closed g⁻¹))).1
    (W.vacValue_paired g)).symm.trans (W.vacValue_class (W.proj g))

/-- The canonical `RankTwoTrace` extracted from any `SweepTheory k F G` on its
commutative vacuum trace algebra (F l.2457–2468, 2609–2619). -/
def vacSweepRankTwoTrace {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) :
    letI := DGCat.cohEndRing F.C F.vacObj
    letI := cohEndAlgebra F.C F.vacObj
    letI := vacSweepCommRing W
    RankTwoTrace W.Lift (vacSweepAlgebra W) :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  letI := vacSweepCommRing W
  { trace := vacSweepGen W
    one := Subtype.ext <| by
      change vacTraceClass W 1 = 2
      have h1 := (vacCohomologous_iff_cls_eq F (W.vacT_closed 1)
        (by rw [map_smul, F.C.id_closed, smul_zero])).1 W.vacT_one
      exact h1.trans (cls_two_smul_id F)
    cyclic := fun a b => Subtype.ext <| by
      have hc := (vacCohomologous_iff_cls_eq F (W.vacT_closed (b * (a * b) * b⁻¹))
        (W.vacT_closed (a * b))).1 (W.vacT_conj (a * b) b)
      have hba : b * (a * b) * b⁻¹ = b * a := by
        rw [mul_assoc, mul_inv_cancel_right]
      exact hc.symm.trans (GComplex.cls_congr _ _ _ (congrArg W.vacT hba))
    polarized := fun a b c => Subtype.ext <| by
      have hab := vacMul_closed F (W.vacT_closed a) (W.vacT_closed b)
      have habc := vacMul_closed F hab (W.vacT_closed c)
      have hbc := vacMul_closed F (W.vacT_closed a) (W.vacT_closed (b * c))
      have hca := vacMul_closed F (W.vacT_closed b) (W.vacT_closed (c * a))
      have hab' := vacMul_closed F (W.vacT_closed c) (W.vacT_closed (a * b))
      have hL₁ : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c) + W.vacT (a * b * c)) = 0 := by
        rw [map_add, habc, W.vacT_closed, add_zero]
      have hL : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (F.vacMul (W.vacT a) (W.vacT b)) (W.vacT c) +
            W.vacT (a * b * c) + W.vacT (a * c * b)) = 0 := by
        rw [map_add, hL₁, W.vacT_closed, add_zero]
      have hR₁ : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (W.vacT a) (W.vacT (b * c)) + F.vacMul (W.vacT b) (W.vacT (c * a))) = 0 := by
        rw [map_add, hbc, hca, add_zero]
      have hR : (F.C.Hom F.vacObj F.vacObj).d
          (F.vacMul (W.vacT a) (W.vacT (b * c)) + F.vacMul (W.vacT b) (W.vacT (c * a)) +
            F.vacMul (W.vacT c) (W.vacT (a * b))) = 0 := by
        rw [map_add, hR₁, hab', add_zero]
      have heq := (vacCohomologous_iff_cls_eq F hL hR).1 (W.vacT_trace a b c)
      rw [cls_add_eq hL₁ (W.vacT_closed _), cls_add_eq habc (W.vacT_closed _),
        cls_add_eq hR₁ hab', cls_add_eq hbc hca,
        cls_vacMul F hab (W.vacT_closed c), cls_vacMul F (W.vacT_closed a) (W.vacT_closed b),
        cls_vacMul F (W.vacT_closed a) (W.vacT_closed (b * c)),
        cls_vacMul F (W.vacT_closed b) (W.vacT_closed (c * a)),
        cls_vacMul F (W.vacT_closed c) (W.vacT_closed (a * b))] at heq
      change vacTraceClass W a * vacTraceClass W b * vacTraceClass W c -
          vacTraceClass W a * vacTraceClass W (b * c) -
          vacTraceClass W b * vacTraceClass W (c * a) -
          vacTraceClass W c * vacTraceClass W (a * b) +
          vacTraceClass W (a * b * c) + vacTraceClass W (a * c * b) = 0
      simp only [vacTraceClass] at *
      have hrearr :
          vacTraceClass W a * vacTraceClass W b * vacTraceClass W c -
            vacTraceClass W a * vacTraceClass W (b * c) -
            vacTraceClass W b * vacTraceClass W (c * a) -
            vacTraceClass W c * vacTraceClass W (a * b) +
            vacTraceClass W (a * b * c) + vacTraceClass W (a * c * b) =
          (vacTraceClass W a * vacTraceClass W b * vacTraceClass W c +
            vacTraceClass W (a * b * c) + vacTraceClass W (a * c * b)) -
          (vacTraceClass W a * vacTraceClass W (b * c) +
            vacTraceClass W b * vacTraceClass W (c * a) +
            vacTraceClass W c * vacTraceClass W (a * b)) := by abel
      simp only [vacTraceClass] at hrearr
      rw [hrearr, heq, sub_self] }

/-- When `2` is invertible in `k`, the vacuum trace algebra of any `SweepTheory k F G`
carries a canonical `CyclicSkeinTrace` (F l.2581–2619). -/
def vacSweepCyclicSkeinTrace [Invertible (2 : k)] {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} (W : SweepTheory k F G) :
    letI := DGCat.cohEndRing F.C F.vacObj
    letI := cohEndAlgebra F.C F.vacObj
    letI := vacSweepCommRing W
    CyclicSkeinTrace W.Lift (vacSweepAlgebra W) :=
  letI := DGCat.cohEndRing F.C F.vacObj
  letI := cohEndAlgebra F.C F.vacObj
  letI := vacSweepCommRing W
  letI : Invertible (2 : vacSweepAlgebra W) := by
    simpa [map_ofNat] using Invertible.map (algebraMap k (vacSweepAlgebra W)) (2 : k)
  rankTwoTraceToCyclicSkeinTrace (vacSweepRankTwoTrace W)

/-- **SL₂ vacuum-point transfer on free-group lifts (Paper F §§4.4, 5.2):**
for any `SweepTheory k F G` (with `2` invertible in `k`), any free-group lift
`φ : FreeGroup S_gen →* W.Lift`, any characteristic-zero field `K`, and any point
`ψ : vacSweepAlgebra W →+* K`, `CyclicSkeinTrace.exists_specialLinearRep_of_freeGroup_point`
yields a unit character `α` and a semisimple `SL₂(AlgebraicClosure K)` representation `ρ`
matching the unlifted vacuum traces `vacT` and the paired vacuum sweep coefficients
`P_g = T_g T_{g⁻¹}`. -/
theorem exists_specialLinearRep_of_freeGroup_lift [Invertible (2 : k)]
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) {S_gen K : Type*} [Field K] [CharZero K]
    (φ : FreeGroup S_gen →* W.Lift)
    (ψ : letI := DGCat.cohEndRing F.C F.vacObj
      letI := cohEndAlgebra F.C F.vacObj
      letI := vacSweepCommRing W
      vacSweepAlgebra W →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    ∃ (α : FreeGroup S_gen →* (AlgebraicClosure K)ˣ)
      (ρ : FreeGroup S_gen →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ w, (ρ w).val.trace = (α w : AlgebraicClosure K) * ιK (ψ (vacSweepGen W (φ w)))) ∧
      (∀ w, (adRep ρ).character w = ιK (ψ (vacSweepPaired W (φ w)))) := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  let _ := cohEndAlgebra F.C F.vacObj
  let _ := vacSweepCommRing W
  simpa [vacSweepCyclicSkeinTrace, rankTwoTraceToCyclicSkeinTrace, vacSweepRankTwoTrace,
    CyclicSkeinTrace.comap, CyclicSkeinTrace.toRankTwoTrace, RankTwoTrace.pairedTrace,
    vacSweepPaired] using
    ((vacSweepCyclicSkeinTrace W).comap φ).exists_specialLinearRep_of_freeGroup_point ψ

/-- Canonical free-group lift specialization: every characteristic-zero field point of
`vacSweepAlgebra W` lifts along `FreeGroup.lift id : FreeGroup W.Lift →* W.Lift` to a
semisimple `SL₂(AlgebraicClosure K)` representation matching both `vacT` and paired
vacuum sweeps (F l.2581–2619, 3095–3112). -/
theorem exists_specialLinearRep_of_canonical_freeLift [Invertible (2 : k)]
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) {K : Type*} [Field K] [CharZero K]
    (ψ : letI := DGCat.cohEndRing F.C F.vacObj
      letI := cohEndAlgebra F.C F.vacObj
      letI := vacSweepCommRing W
      vacSweepAlgebra W →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let φ : FreeGroup W.Lift →* W.Lift := FreeGroup.lift id
    ∃ (α : FreeGroup W.Lift →* (AlgebraicClosure K)ˣ)
      (ρ : FreeGroup W.Lift →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ w, (ρ w).val.trace = (α w : AlgebraicClosure K) * ιK (ψ (vacSweepGen W (φ w)))) ∧
      (∀ w, (adRep ρ).character w = ιK (ψ (vacSweepPaired W (φ w)))) :=
  exists_specialLinearRep_of_freeGroup_lift W (FreeGroup.lift id) ψ

/-- **SL₂ vacuum-point transfer on the canonical square-root double cover** (without
requiring `W.Lift` to be free, F l.2581–2619, 3095–3112): every characteristic-zero
field point `ψ` of `vacSweepAlgebra W` yields a semisimple `SL₂(AlgebraicClosure K)`
representation on `detRootCover` matching twisted unlifted traces and paired vacuum
sweeps. -/
theorem exists_specialLinearRep_on_vacDetRootCover [Invertible (2 : k)]
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) {K : Type*} [Field K] [CharZero K]
    (ψ : letI := DGCat.cohEndRing F.C F.vacObj
      letI := cohEndAlgebra F.C F.vacObj
      letI := vacSweepCommRing W
      vacSweepAlgebra W →+* K) :
    let _ := DGCat.cohEndRing F.C F.vacObj
    let _ := cohEndAlgebra F.C F.vacObj
    let _ := vacSweepCommRing W
    let ιK := algebraMap K (AlgebraicClosure K)
    let tr := (vacSweepCyclicSkeinTrace W).toRankTwoTrace.map (ιK.comp ψ)
    ∃ ρ : tr.detRootCover →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ x, (ρ x).val.trace =
        (tr.detRootCoverChar x : AlgebraicClosure K) *
          ιK (ψ (vacSweepGen W (tr.detRootCoverProj x)))) ∧
      (∀ x, (adRep ρ).character x =
        ιK (ψ (vacSweepPaired W (tr.detRootCoverProj x)))) := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  let _ := cohEndAlgebra F.C F.vacObj
  let _ := vacSweepCommRing W
  simpa [vacSweepCyclicSkeinTrace, rankTwoTraceToCyclicSkeinTrace, vacSweepRankTwoTrace,
    CyclicSkeinTrace.toRankTwoTrace, RankTwoTrace.pairedTrace, vacSweepPaired] using
    (vacSweepCyclicSkeinTrace W).exists_specialLinearRep_on_detRootCover ψ

/-- **SL₂ vacuum-point transfer for determinant-one sweeps (F l.2581–2619, 3109–3112):**
when the vacuum determinant character is trivial, every algebraically closed
characteristic-zero point `ψ` of `vacSweepAlgebra W` yields a semisimple `SL₂(K)`
representation of `W.Lift` whose trace matches `ψ ∘ vacSweepGen W`. -/
theorem exists_specialLinearRep_of_vacDetOne_point [Invertible (2 : k)]
    {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (hdet : letI := DGCat.cohEndRing F.C F.vacObj
      letI := cohEndAlgebra F.C F.vacObj
      letI := vacSweepCommRing W
      ∀ g, (vacSweepCyclicSkeinTrace W).detChar g = 1)
    (ψ : letI := DGCat.cohEndRing F.C F.vacObj
      letI := cohEndAlgebra F.C F.vacObj
      letI := vacSweepCommRing W
      vacSweepAlgebra W →+* K) :
    ∃ ρ : W.Lift →* Matrix.SpecialLinearGroup (Fin 2) K,
      (Representation.ofGL (Matrix.SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K).trace = ψ (vacSweepGen W g) := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  let _ := cohEndAlgebra F.C F.vacObj
  let _ := vacSweepCommRing W
  exact (vacSweepCyclicSkeinTrace W).exists_specialLinearRep_of_point hdet ψ

/-- Package a `SignedSweepReading` on `G.endComplex p` with natural pole bound `m`
as a `SweepAlgebra.RegularizedSeries` over `DGCat.cohEndRing` (F l.2500–2543). -/
def readingRegularizedSeries {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    {p : G.geometry.AdaptedPresentation} (R : SignedSweepReading (G.endComplex p)) (m : ℕ) :
    letI := DGCat.cohEndRing F.C (F.obj (G.link p))
    RegularizedSeries (G.endComplex p).H m :=
  letI := DGCat.cohEndRing F.C (F.obj (G.link p))
  ⟨PowerSeries.mk fun n : ℕ => R.coeff ((n : ℤ) - m)⟩

/-- Every Laurent coefficient of a pole-bounded `SignedSweepReading` agrees with the
corresponding coefficient of its `RegularizedSeries` (F l.2524–2543). -/
theorem readingRegularizedSeries_coeff {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    {p : G.geometry.AdaptedPresentation} (R : SignedSweepReading (G.endComplex p)) (m : ℕ)
    (hbound : ∀ n < -(m : ℤ), R.coeff n = 0) (j : ℤ) :
    letI := DGCat.cohEndRing F.C (F.obj (G.link p))
    (readingRegularizedSeries R m).coeff j = R.coeff j := by
  let _ := DGCat.cohEndRing F.C (F.obj (G.link p))
  unfold readingRegularizedSeries RegularizedSeries.coeff
  by_cases hj : 0 ≤ j + (m : ℤ)
  · rw [ite_eq_left hj, PowerSeries.coeff_mk]
    exact congrArg R.coeff (by omega)
  · rw [ite_eq_right hj]
    exact (hbound j (by omega)).symm

/-- Finite-order polynomial truncation recovery (`clearedTrunc`) for any pole-bounded
`SignedSweepReading` on `G.endComplex p` (F l.2524–2559). -/
theorem readingRegularizedSeries_clearedTrunc {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} {p : G.geometry.AdaptedPresentation}
    (R : SignedSweepReading (G.endComplex p)) {m N r : ℕ} (hN : m ≤ N)
    (hbound : ∀ n < -(m : ℤ), R.coeff n = 0) {j : ℤ}
    (hlo : 0 ≤ j + N) (hhi : (j + N).toNat ≤ r) :
    letI := DGCat.cohEndRing F.C (F.obj (G.link p))
    ((readingRegularizedSeries R m).clearedTrunc N hN r).coeff (j + N).toNat = R.coeff j := by
  let _ := DGCat.cohEndRing F.C (F.obj (G.link p))
  exact ((readingRegularizedSeries R m).coeff_clearedTrunc hN hlo hhi).trans
    (readingRegularizedSeries_coeff R m hbound j)

/-- Package the regular vacuum sweep `W.vacuumCoeff g` as a pole-zero
`RegularizedSeries` over `DGCat.cohEndRing F.C F.vacObj` (F l.2464–2468, 2500–2543). -/
def vacuumRegularizedSeries {F : FaceTheory k o cut T} {G : SweepFaceGeometry F}
    (W : SweepTheory k F G) (g : W.Word) :
    letI := DGCat.cohEndRing F.C F.vacObj
    RegularizedSeries (F.C.Hom F.vacObj F.vacObj).H 0 :=
  letI := DGCat.cohEndRing F.C F.vacObj
  ⟨PowerSeries.mk fun n : ℕ => W.vacuumCoeff g (n : ℤ)⟩

/-- Finite-order polynomial truncation recovery (`clearedTrunc`) for every vacuum sweep
coefficient `W.vacuumCoeff g j`, using `W.vac_regular` (F l.2465–2468, 2524–2559). -/
theorem vacuumRegularizedSeries_clearedTrunc {F : FaceTheory k o cut T}
    {G : SweepFaceGeometry F} (W : SweepTheory k F G) (g : W.Word)
    {N r : ℕ} {j : ℤ} (hlo : 0 ≤ j + N) (hhi : (j + N).toNat ≤ r) :
    letI := DGCat.cohEndRing F.C F.vacObj
    ((vacuumRegularizedSeries W g).clearedTrunc N (Nat.zero_le N) r).coeff (j + N).toNat =
      W.vacuumCoeff g j := by
  let _ := DGCat.cohEndRing F.C F.vacObj
  rw [(vacuumRegularizedSeries W g).coeff_clearedTrunc (Nat.zero_le N) hlo hhi]
  unfold vacuumRegularizedSeries RegularizedSeries.coeff
  by_cases hj : 0 ≤ j + (0 : ℕ)
  · rw [ite_eq_left hj, PowerSeries.coeff_mk]
    exact congrArg (W.vacuumCoeff g) (by omega)
  · rw [ite_eq_right hj]
    have hzero : (W.reading g G.vacuum G.vacuumColor).coeff j = 0 :=
      W.vac_regular g G.vacuumColor j (by omega)
    have hcast : ∀ {A B : GComplex k} (h : A = B), cast (congrArg GComplex.H h) (0 : A.H) = 0 := by
      intro A B h; subst h; rfl
    exact (by unfold SweepTheory.vacuumCoeff; rw [hzero, hcast G.vacuumEnd_eq] :
      W.vacuumCoeff g j = 0).symm

end SL2VacuumTransfer

end ExoticS4.SweepTheoryAssembly
