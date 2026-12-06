import ExoticS4.Paper.PageVacuumCone
import ExoticS4.Paper.Manifold.BarSelfTransport

/-! # The two-word cone on the marked bar-45 page

Use the actual based path around the first cuff and traverse that path
twice for the second word (X 1464–1475, 1998–2024, F 3151–3158).
-/

noncomputable section

namespace ExoticS4.DetectionPageSewing

open KnotBar

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  {loops : BasedPageLoops pin} {lifts : ∀ j, CapLift S.eval j} (C : DetectionPageSewing S loops lifts)

private abbrev cuffIndex (p : MatchedPin k K.bars) :=
  (p.marking 2).pants ⟨0, (p.marking 2).pos.1⟩ 0

/-- The oriented cuff of the first marked pants, based on the actual
splitting surface using the sewing's tail (X 1998–2003). -/
def cuffPath : Path (loops.base 2) (loops.base 2) :=
  let e := cuffIndex pin
  let t := C.cuffTail 2 e
  (t.trans (Circle.expLoop.map ((pin.marking 2).embeddedPants.cuff e).continuous)).trans t.symm

/-- Both traversals belong to the external tests on the product bar
(X 1998–2003). -/
def cuffWord : loops.Words := ⟨2, C.cuffPath, Or.inl rfl⟩

/-- Use the repeated based path in the same sweep theory (X 1998–2003). -/
def cuffSquareWord : loops.Words := ⟨2, C.cuffPath.trans C.cuffPath, Or.inl rfl⟩

private abbrev readHom (i : Fin 3) :=
  (pin.marking i).bar.groupEquiv.toMonoidHom.comp <|
    (PathGroup.conjPath (loops.tail i)).toMonoidHom.comp <|
      PathGroup.map ⟨(pin.marking i).splitting.surface.incl,
        (pin.marking i).splitting.surface.incl.continuous⟩ (loops.base i)

private theorem read_path (i : Fin 3) (p : Path (loops.base i) (loops.base i)) :
    loops.read i p = readHom (loops := loops) i (pathClass p) := by
  simp only [readHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    PathGroup.map_pathClass, PathGroup.conjPath_pathClass, BasedPageLoops.read]

private theorem changeTail {M : Type} [TopologicalSpace M] {x y : M}
    (s t : Path x y) (g : PathGroup M y) :
    IsConj (PathGroup.conjPath s g) (PathGroup.conjPath t g) :=
  isConj_iff.mpr ⟨pathClass (t.trans s.symm), by
    rw [← PathGroup.conjPath_loop_apply, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
      MulEquiv.symm_apply_apply]⟩

/-- Reading the page cuff in the marked bar differs from the pin's original
cuff only by the two basing paths (X 1998–2003). -/
theorem read_cuff_isConj : IsConj (loops.read 2 C.cuffPath) pin.jointCuff.2.val := by
  let m := pin.marking 2
  let e := cuffIndex pin
  let t := C.cuffTail 2 e
  let s := m.splitting.surface.incl
  let p := Circle.expLoop.map (m.embeddedPants.cuff e).continuous
  have h := m.bar.groupEquiv.toMonoidHom.map_isConj (changeTail
    ((loops.tail 2).trans (t.map s.continuous)) (m.embeddedPants.tail e)
    (pathClass (p.map s.continuous)))
  have hr : m.bar.groupEquiv (PathGroup.conjPath (m.embeddedPants.tail e)
      (pathClass (p.map s.continuous))) = m.cuff e :=
    (congrArg m.bar.groupEquiv (PathGroup.conjPath_pathClass _ _)).trans (m.cuffClass_eq e)
  have hl : m.bar.groupEquiv (PathGroup.conjPath ((loops.tail 2).trans (t.map s.continuous))
      (pathClass (p.map s.continuous))) = loops.read 2 C.cuffPath := by
    rw [PathGroup.conjPath_trans, PathGroup.conjPath_pathClass, PathGroup.conjPath_pathClass]
    simp only [BasedPageLoops.read, cuffPath, Path.map_trans, Path.map_symm, e, t, s, p, m]
  change IsConj (loops.read 2 C.cuffPath) (m.cuff e)
  simpa only [MulEquiv.coe_toMonoidHom, hl, hr] using h

private theorem read_cuff_square :
    loops.read 2 (C.cuffPath.trans C.cuffPath) = (loops.read 2 C.cuffPath) ^ 2 := by
  simp only [read_path, pathClass_trans, map_mul, pow_two]

omit [CharZero k] in
private theorem trace_sq_of_conj {A : Type} [Group A] (ρ : A →* Matrix.SpecialLinearGroup (Fin 2) k) {a b : A}
    (h : IsConj a b) : (ρ a).val.trace ^ 2 = (ρ b).val.trace ^ 2 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (ρ.map_isConj h)
  change Characters.SL2.tr (ρ a) ^ 2 = Characters.SL2.tr (ρ b) ^ 2
  rw [← hc, Characters.SL2.tr_conj]

/-- The based cuff and its square have exactly the two pin values used
by the rational S3-22 denominator (X 1464–1475, 1998–2024). -/
theorem cuffWords_pin :
    loops.atPin C.cuffWord = (pin.ρ 2 pin.jointCuff.2.val).val.trace ^ 2 ∧
      loops.atPin C.cuffSquareWord = (pin.ρ 2 pin.jointCuffSquare.2.val).val.trace ^ 2 :=
  ⟨trace_sq_of_conj _ C.read_cuff_isConj, (congrArg (fun g =>
    (pin.ρ 2 g).val.trace ^ 2) C.read_cuff_square).trans
      (trace_sq_of_conj _ (C.read_cuff_isConj.pow 2))⟩

/-- The two signed chains at the page vacuum give an acyclic localized
Yoneda cone. This applies the page Hom fraction comparison to the marked
paths without an exterior pinning hypothesis (F 3151–3164, X 3161–3170). -/
theorem cuffCone_acyclic :
    let a := S.initialSewing.presentation S.initialSewing.empty
    let u := C.jointPageCycle a C.cuffWord C.cuffSquareWord
    let b := C.loc.obj (C.tuple a)
    ((DGCat.RightModule.cone (S.initialSewing.localized.yonedaArrow
      u.val.val u.val.property u.property)).obj b).Acyclic := by
  apply C.jointPageCone_acyclic
  refine ⟨(MvPolynomial.isWeightedHomogeneous_X ℚ Prod.snd (C.cuffWord, (0 : ℤ))).add
    (MvPolynomial.isWeightedHomogeneous_X ℚ Prod.snd (C.cuffSquareWord, 0)), ?_⟩
  simpa only [SweepAlgebra.mem_pinDenominators, MatchedPin.jointTest, SweepAlgebra.oneColorPin,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MvPolynomial.aeval_X, ite_true,
    C.cuffWords_pin.1, C.cuffWords_pin.2] using pin.jointTest_mem.2

end ExoticS4.DetectionPageSewing
