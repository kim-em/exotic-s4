module

public import ExoticS4.Lib.Annular.ArcTrace
public import ExoticS4.Lib.Annular.CurvedBeadMatrix
public import ExoticS4.Lib.Annular.MixedDefectTrace
public import ExoticS4.Lib.Annular.MarkedWireCut
public import ExoticS4.Lib.Annular.MarkedWireBaseChange
public import ExoticS4.Lib.Annular.MarkedTurnEnd
public import ExoticS4.Lib.Annular.BandMateHomotopy
public import ExoticS4.Lib.Annular.CocenterPower
public import ExoticS4.Lib.Annular.CyclicRecut
public import ExoticS4.Lib.Annular.GradedArc
public import ExoticS4.Lib.Annular.GradedArcSemidirect
public import ExoticS4.Lib.Annular.CuffTranslation
public import ExoticS4.Lib.Annular.FirstJetPoint

/-!
# Curved bead matrix, annular arc trace, marked cut, and graded-arc assembly

Pure-library assembly unifying 13 `ExoticS4.Lib.Annular.*` leaves corresponding to
Paper X (Lemma 7.4, l.1752–1760, 3863–3889, 3982–3993, 4294–4470, 4923–4959, 5074–5140,
7702–7745) and Paper F (l.254–266, 561–586, 817–855, 1272–1283, 1539–1637, 3554–3559;
`GEOMETRIC-INPUTS.md` Rows 1, 5, 7 — S3-06, S3-12, III.5a, III.11, IV.10) across five
bridged components:

1. **Curved bead matrix homotopy, defect supertrace & `HH₁` residue package**:
   Unifies `ArcTrace`, `CurvedBeadMatrix`, and `MixedDefectTrace`. Establishes
   `arcTrace_euler`, `supertrace_eulerMat`, linear independence of the `m` dot cycles
   `{dotCycleClass hT r a e}` in `HH₁(matchingDisk hT r)`, the graded Leibniz rule and
   supertrace commutator vanishing for `HomogMat.dInt`, quotient descent of `homotopyH`
   and `portCocycle` modulo `curvedRelations`, vanishing of
   `∑ p, portCocycle F e p z = 0` (port-weight shift invariance) for every curved bead family `F`,
   and a combined one-port / multi-port non-lifting obstruction summary over `ArtinTrunc k N`,
   `DualNumber k`, and `wireDual k`.
2. **Marked wire cut, derived residue base-change & band-mate representer package**:
   Combines `MarkedWireCut`, `MarkedWireBaseChange`, `MarkedTurnEnd`, and
   `BandMateHomotopy`. Establishes 2-out-of-3 quasi-isomorphism transfers on the derived
   residue square `mixedResidue_square`, closedness and cohomology identification of the
   sewn `ResidueBead` with `[F.C.id (F.obj t)]`, and the three-way equivalence tying
   completed normalized-end classes (`kernelCycle`), pointwise representer tests, and
   global Hom-level cohomology agreement / quasi-isomorphism.
3. **Two-piece cyclic recut & weight-two cocenter finiteness package**:
   Bridges `CyclicRecut`, `CocenterPower`, and `ArcTrace`. Proves additivity and
   period-multiple scaling of signed crossing sums, foam recut involution and conjugate
   naturality, and constructs the cyclic `HH₀` trace detector `cocenterTraceH` on
   `complex hT r` yielding linear independence of `[dot₀ a e]` in weight two and the
   two-sided finrank bounds
   `m ≤ Module.finrank k ((complex hT r).Hdeg 0 2) ≤ TauCeti.halfCount (2 * m) 2`
   (given `hT : Transcendental k P.teeVal`).
4. **Graded arc semidirect coordinates, first-jet points & signed cuff translation**:
   Unifies `GradedArc`, `GradedArcSemidirect`, `FirstJetPoint`, and `CuffTranslation`.
   Proves right-translation equivariance `(t, n) ↦ inr t * inl n`, injectivity of
   `rotationPullback` and surjectivity of `torusRestrict`, injectivity and dual-number
   residue independence of `firstJetPoint`, the matrix-representation homomorphism law
   for `signedCoreCoeff` and `signedPowerCoeff` (for both positive and dual factors),
   and the separation-vs-reduction dichotomy at infinitesimal shade.
5. **Master unifying assembly theorems**:
   Packages all four components into combined certificates for downstream geometric
   gluing and reconstruction arguments.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.CurvedBeadArcTraceAssembly

open CategoryTheory Equiv Gl2 Gl2.Annular Hochschild TauCeti WithConv
open scoped TensorProduct

/-! ## Section 1: Curved bead matrix homotopy, defect supertrace & `HH₁` residue package -/

section CurvedBeadTrace

section ArcTraceAndHH1

variable {R k O : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- In `Arc₀`, `arcTrace e` is invariant under the Euler derivation `Arc₀.euler`, because
`arcTrace e` is supported purely in quantum degree `2`, where `euler` acts by `2 / 2 = 1`. -/
theorem arcTrace_euler [Invertible (2 : k)] (e : O) (a : Arc P k O)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) :
    Arc₀.arcTrace hT e a (Arc₀.euler hT a a f) = Arc₀.arcTrace hT e a f := by
  classical
  let lhs : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) →ₗ[k] k :=
    (Arc₀.arcTrace hT e a).comp (Arc₀.euler hT a a)
  have heq : lhs = Arc₀.arcTrace hT e a := by
    refine (Arc₀.dotted₀Basis hT a a).ext fun S => ?_
    simp only [lhs, LinearMap.comp_apply, Arc₀.dotted₀Basis, Module.Basis.mk_apply]
    rw [Arc₀.euler_dotted₀, map_smul, Arc₀.arcTrace_dotted₀]
    split_ifs with hS
    · have hdeg : Arc₀.degree a a S = 2 := by
        rw [hS, Arc₀.degree, Arc₀.circles_self]
        simp
      rw [hdeg]
      simp
    · simp
  exact LinearMap.congr_fun heq f

/-- The cyclic disk trace annihilates every endomorphism commutator `f ≫ g - g ≫ f`. -/
theorem arcTrace_commutator (e : O) (a : Arc P k O)
    (f g : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) :
    Arc₀.arcTrace hT e a (f ≫ g - g ≫ f) = 0 := by
  rw [map_sub, Arc₀.arcTrace_cyclic hT e a a f g, sub_self]

/-- Multiplying any homogeneous endomorphism of nonzero quantum degree by a single point dot
annihilates `arcTrace e`. -/
theorem arcTrace_comp_dot₀_of_homDeg_ne_zero (e p : O) (a : Arc P k O) {q : ℤ} (hq : q ≠ 0)
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a}
    (hf : f ∈ Arc₀.homDeg hT a a q) :
    Arc₀.arcTrace hT e a (f ≫ Arc₀.dot₀ a p) = 0 := by
  have hmem : f ≫ Arc₀.dot₀ a p ∈ Arc₀.homDeg hT a a (q + 2) := by
    rw [Arc₀.dot₀_eq_dotted₀_singleton hT a p]
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨S, hS⟩, rfl⟩ := hx
      have hdeg2 : Arc₀.degree a a {Quotient.mk _ p} = 2 := by
        simp [Arc₀.degree, Arc₀.circles_self]
      have hc := Arc₀.dotted₀_comp_mem hT a a a S {Quotient.mk _ p}
      rwa [hS, hdeg2] at hc
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Preadditive.add_comp]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Linear.smul_comp]
      exact Submodule.smul_mem _ c hx
  exact Arc₀.arcTrace_eq_zero_of_mem_homDeg_ne hT e a (by omega) hmem

/-- Left-multiplication by a point dot also kills `arcTrace e` on any nonzero-degree
homogeneous endomorphism, by dot naturality. -/
theorem arcTrace_dot₀_comp_of_homDeg_ne_zero (e p : O) (a : Arc P k O) {q : ℤ} (hq : q ≠ 0)
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a}
    (hf : f ∈ Arc₀.homDeg hT a a q) :
    Arc₀.arcTrace hT e a (Arc₀.dot₀ a p ≫ f) = 0 := by
  rw [Arc₀.dot₀_natural]
  exact arcTrace_comp_dot₀_of_homDeg_ne_zero hT e p a hq hf

/-- The residue `HH₁` detector at foot `e` acts as the Kronecker delta on the family of
single-dot cohomology classes `[1_a [dot₀ a e']]` (Paper X, Lemma 7.4). -/
theorem residueDetectorH_dotCycleClass_apply [Invertible (2 : k)] {m : ℕ}
    (r a : Matching m) (e e' : Matching.Evens m) :
    residueDetectorH hT r e (dotCycleClass hT r a e') = if e' = e then 1 else 0 := by
  classical
  change eulerDetector (matchingDisk hT r) (matchingTrace hT r e)
    (tensor (matchingDisk hT r) (dotCycleWord hT r a e')) = _
  rw [eulerDetector_tensor]
  change (((2 : ℕ) : k) * ⅟(2 : k)) *
    Arc₀.arcTrace hT e (Matching.toArc P k r a)
      ((matchingDisk hT r).compL a a a ((matchingDisk hT r).id a) (Arc₀.dot₀ _ e')) = _
  rw [(matchingDisk hT r).id_compL, Nat.cast_ofNat, mul_invOf_self, one_mul,
    Arc₀.arcTrace_dot₀]

/-- The `m` single-dot cohomology classes `{[1_a [dot₀ a e]] | e : Matching.Evens m}` are
`k`-linearly independent in `HH₁(matchingDisk hT r)` for every arity `m` and matching `a`
(Paper X, Lemma 7.4). -/
theorem dotCycleClass_linearIndependent [Invertible (2 : k)] {m : ℕ}
    (r a : Matching m) :
    LinearIndependent k (fun e : Matching.Evens m => dotCycleClass hT r a e) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e
  have heval := congrArg (residueDetectorH hT r e) hg
  simp only [map_sum, map_smul, map_zero, smul_eq_mul,
    residueDetectorH_dotCycleClass_apply] at heval
  rw [Finset.sum_eq_single e] at heval
  · simpa using heval
  · intro e' _ hne
    simp [hne]
  · simp

/-- The single-dot cohomology classes regarded inside the bidegree-`(-1, 2)` submodule
`(complex hT r).Hdeg (-1) 2` are `k`-linearly independent. -/
theorem dotCycleClass_subtype_linearIndependent [Invertible (2 : k)] {m : ℕ}
    (r a : Matching m) :
    LinearIndependent k
      (fun e : Matching.Evens m =>
        (⟨dotCycleClass hT r a e, dotCycleClass_mem_Hdeg hT r a e⟩ :
          (complex hT r).Hdeg (-1) 2)) := by
  classical
  have hcomp :
      (Submodule.subtype ((complex hT r).Hdeg (-1) 2)) ∘
        (fun e : Matching.Evens m =>
          (⟨dotCycleClass hT r a e, dotCycleClass_mem_Hdeg hT r a e⟩ :
            (complex hT r).Hdeg (-1) 2)) =
      fun e : Matching.Evens m => dotCycleClass hT r a e := rfl
  exact LinearIndependent.of_comp (Submodule.subtype _) (by
    simpa only [hcomp] using dotCycleClass_linearIndependent hT r a)

/-- The sum of the two opposite degree-one saddle words between matchings differing by
`swap p q` pairs under `residueDetector e` identically with `dotCycleClass a p +
dotCycleClass a q` (Paper X, Lemma 7.4). -/
theorem residueDetector_opposite_saddles_sum [Invertible (2 : k)] {m : ℕ}
    (r a b : Matching m) (e p q : Matching.Evens m) (hpq : p ≠ q)
    (hab : (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm = Equiv.swap p q)
    (hba : (Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r b).perm = Equiv.swap p q) :
    residueDetector hT r e
        (tensor (matchingDisk hT r)
          (cyclic (matchingDisk hT r) (saddleArrow hT r b a hpq hba)
            (.cons (saddleArrow hT r a b hpq hab) (by decide : 0 < 1)
              (Path.nil (C := matchingDisk hT r) b)))) +
      residueDetector hT r e
        (tensor (matchingDisk hT r)
          (cyclic (matchingDisk hT r) (saddleArrow hT r a b hpq hab)
            (.cons (saddleArrow hT r b a hpq hba) (by decide : 0 < 1)
              (Path.nil (C := matchingDisk hT r) a)))) =
      residueDetectorH hT r e (dotCycleClass hT r a p + dotCycleClass hT r a q) := by
  rw [residueDetector_opposite_saddles hT r a b e p q hpq hab hba,
    residueDetector_opposite_saddles hT r b a e p q hpq hba hab,
    map_add, residueDetectorH_dotCycleClass_apply, residueDetectorH_dotCycleClass_apply]
  have h2 : ⅟(2 : k) + ⅟(2 : k) = 1 := by
    calc
      ⅟(2 : k) + ⅟(2 : k) = (2 : k) * ⅟(2 : k) := by rw [two_mul]
      _ = 1 := mul_invOf_self 2
  rw [← add_mul, h2, one_mul]

end ArcTraceAndHH1

section ScalarAndSupertrace

variable {R k A O ι : Type} [Fintype O] [Fintype ι] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] [CommRing A] [Algebra k A] {P : Pigments R}
  (hT : Transcendental k P.teeVal)

/-- The scalar-extended disk trace `arcTraceExt e` is fixed by `eulerExt` over any
commutative `k`-algebra `A` with `[Invertible (2 : A)]`. -/
theorem arcTraceExt_eulerExt [Invertible (2 : A)] (e : O) (a : Arc P k O)
    (f : HomExt A a a) :
    arcTraceExt hT e a (eulerExt hT a a f) = arcTraceExt hT e a f := by
  classical
  induction f using TensorProduct.inductionOn with
  | tmul r f₀ =>
    have hbasis : ∀ x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a,
        arcTraceExt hT e a (eulerExt hT a a (r ⊗ₜ[k] x)) = arcTraceExt hT e a (r ⊗ₜ[k] x) := by
      let L : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) →ₗ[k] A :=
        { toFun := fun x => arcTraceExt hT e a (eulerExt hT a a (r ⊗ₜ[k] x))
          map_add' := fun x y => by simp [TensorProduct.tmul_add]
          map_smul' := fun c x => by
            simp only [TensorProduct.tmul_smul, RingHom.id_apply]
            have hsm : r ⊗ₜ[k] (c • x) = algebraMap k A c • (r ⊗ₜ[k] x) := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul',
                smul_eq_mul]
            rw [← TensorProduct.tmul_smul, hsm, map_smul, map_smul]
            simp [Algebra.smul_def] }
      let Rmap : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) →ₗ[k] A :=
        { toFun := fun x => arcTraceExt hT e a (r ⊗ₜ[k] x)
          map_add' := fun x y => by simp [TensorProduct.tmul_add]
          map_smul' := fun c x => by
            simp only [arcTraceExt_tmul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
            rw [Algebra.smul_def]
            ring }
      have heq : L = Rmap := by
        refine (Arc₀.dotted₀Basis hT a a).ext fun S => ?_
        simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
        change arcTraceExt hT e a (eulerExt hT a a (r ⊗ₜ[k] Arc₀.dotted₀ hT a a S)) =
          arcTraceExt hT e a (r ⊗ₜ[k] Arc₀.dotted₀ hT a a S)
        rw [eulerExt_tmul_dotted₀, map_smul, arcTraceExt_tmul, Arc₀.arcTrace_dotted₀]
        split_ifs with hS
        · have hdeg : Arc₀.degree a a S = 2 := by
            rw [hS, Arc₀.degree, Arc₀.circles_self]
            simp
          rw [hdeg]
          simp
        · simp
      exact fun x => LinearMap.congr_fun heq x
    exact hbasis f₀
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂]

/-- The graded matrix supertrace is invariant under the entrywise Euler derivation `eulerMat`. -/
theorem supertrace_eulerMat [Invertible (2 : A)] (par : ι → Bool) (e : O) (a : Arc P k O)
    (f : BeadMat A ι a a) :
    supertrace hT par e a (eulerMat hT f) = supertrace hT par e a f := by
  simp only [supertrace, eulerMat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [arcTraceExt_eulerExt]

/-- Shifting all port weights by a constant `c : A` leaves `portPotential` unchanged. -/
theorem portPotential_add_const {m : ℕ} (r : Matching m) (w : Fin (2 * m) → A) (c : A)
    (a : Matching m) :
    portPotential (P := P) (k := k) r (fun p => w p + c) a =
      portPotential (P := P) (k := k) r w a := by
  rw [portPotential_eq_sum_arcs, portPotential_eq_sum_arcs]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring_nf

/-- Adding two port-weight vectors adds their port potentials. -/
theorem portPotential_add {m : ℕ} (r : Matching m) (w₁ w₂ : Fin (2 * m) → A) (a : Matching m) :
    portPotential (P := P) (k := k) r (fun p => w₁ p + w₂ p) a =
      portPotential (P := P) (k := k) r w₁ a + portPotential (P := P) (k := k) r w₂ a := by
  simp only [portPotential, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add, TensorProduct.add_tmul]

/-- Scaling a port-weight vector scales its port potential. -/
theorem portPotential_smul {m : ℕ} (r : Matching m) (c : A) (w : Fin (2 * m) → A)
    (a : Matching m) :
    portPotential (P := P) (k := k) r (fun p => c * w p) a =
      c • portPotential (P := P) (k := k) r w a := by
  simp only [portPotential, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  simp [zsmul_eq_mul]
  ring

end ScalarAndSupertrace

section CurvedAlgebraAndObstruction

variable {R k A : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R} {hT : Transcendental k P.teeVal}
  {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Even identity matrix as a `HomogMat F a a`. -/
def homogMatId (F : CurvedBeadFamily hT r w ι) (a : Matching m) : HomogMat F a a where
  parity := false
  val := matId (Matching.toArc P k r a)
  homog := isHomog_matDiag F.par (idExt (Matching.toArc P k r a))

/-- The internal curved differential kills the identity matrix `homogMatId F a`. -/
theorem homogMatId_dInt_val (F : CurvedBeadFamily hT r w ι) (a : Matching m) :
    (homogMatId F a).dInt.val = 0 := by
  have hid : matId (A := A) (ι := ι) (Matching.toArc P k r a) =
      matDiag (idExt (Matching.toArc P k r a)) := rfl
  ext i j
  simp only [HomogMat.dInt, homogMatId, paritySign_false, hid, matComp_matDiag_right,
    matComp_matDiag_left, idExt_compExt, compExt_idExt, sub_self,
    Matrix.zero_apply]

/-- **Graded Leibniz rule for `HomogMat.dInt`**: on a composable pair `g : b → c`, `f : a → b`,
`[B, g ∘ f] = [B, g] ∘ f + (-1)^{|g|} g ∘ [B, f]`. -/
theorem homogMat_dInt_comp_val (F : CurvedBeadFamily hT r w ι) {a b c : Matching m}
    (g : HomogMat F b c) (f : HomogMat F a b) :
    (g.comp f).dInt.val =
      matComp g.dInt.val f.val + paritySign g.parity (matComp g.val f.dInt.val) := by
  simp only [HomogMat.dInt, HomogMat.comp, matComp_sub_left]
  have hL : matComp (paritySign g.parity (matComp g.val (F.diff b))) f.val =
      paritySign g.parity (matComp g.val (matComp (F.diff b) f.val)) := by
    cases g.parity <;> simp [paritySign, matComp_neg_left, matComp_assoc]
  have hR : paritySign g.parity
      (matComp g.val (matComp (F.diff b) f.val - paritySign f.parity (matComp f.val (F.diff a)))) =
      paritySign g.parity (matComp g.val (matComp (F.diff b) f.val)) -
        paritySign (xor f.parity g.parity) (matComp (matComp g.val f.val) (F.diff a)) := by
    rw [matComp_sub_right, paritySign_sub]
    have hps : paritySign g.parity
        (matComp g.val (paritySign f.parity (matComp f.val (F.diff a)))) =
        paritySign (xor f.parity g.parity) (matComp (matComp g.val f.val) (F.diff a)) := by
      cases f.parity <;> cases g.parity <;> simp [paritySign, matComp_neg_right, matComp_assoc]
    rw [hps]
  rw [hL, hR, matComp_assoc, matComp_assoc (F.diff c) g.val f.val]
  abel

/-- If `g : HomogMat F a b` is `dInt`-closed, then `supertrace` annihilates `g ∘ dInt f` for
every opposite homogeneous matrix `f : HomogMat F b a`. -/
theorem supertrace_comp_dInt_of_closed (F : CurvedBeadFamily hT r w ι)
    (e : Matching.Evens m) {a b : Matching m} (g : HomogMat F b a) (f : HomogMat F a b)
    (hg : g.dInt.val = 0) :
    supertrace hT F.par e (Matching.toArc P k r a) (matComp g.val f.dInt.val) = 0 := by
  have h0 : supertrace hT F.par e (Matching.toArc P k r a) (g.comp f).dInt.val = 0 :=
    HomogMat.supertrace_dInt e (g.comp f)
  rw [homogMat_dInt_comp_val F g f, hg, matComp_zero_left, zero_add,
    supertrace_paritySign] at h0
  cases hp : g.parity with
  | false =>
    rw [hp, paritySign_false] at h0
    exact h0
  | true =>
    rw [hp, paritySign_true] at h0
    exact neg_eq_zero.mp h0

/-- The curved cyclic bar chains modulo tensor multilinearity relations `curvedRelations F`. -/
abbrev CurvedBarChains (F : CurvedBeadFamily hT r w ι) : Type :=
  CurvedChains F ⧸ curvedRelations F

/-- The homotopy functional `H_e` descended to `CurvedBarChains F`. -/
def homotopyHQ [Invertible (2 : A)] (F : CurvedBeadFamily hT r w ι)
    (e : Matching.Evens m) : CurvedBarChains F →ₗ[A] A :=
  Submodule.liftQ (curvedRelations F) (homotopyH F e) fun _ hz =>
    homotopyH_eq_zero_of_mem_curvedRelations F e hz

/-- The port cocycle `T_{e,p}` descended to `CurvedBarChains F`. -/
def portCocycleQ (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m)
    (p : Fin (2 * m)) : CurvedBarChains F →ₗ[A] A :=
  Submodule.liftQ (curvedRelations F) (portCocycle F e p) fun _ hz =>
    portCocycle_eq_zero_of_mem_curvedRelations F e p hz

/-- On any curved cyclic bar chain, the descended homotopy functional satisfies
`H_e([d_tot z]) = ∑ p, w_p · T_{e,p}([z])`. -/
theorem homotopyHQ_mkQ_dTot [Invertible (2 : A)] (F : CurvedBeadFamily hT r w ι)
    (e : Matching.Evens m) (z : CurvedChains F) :
    homotopyHQ F e ((curvedRelations F).mkQ (dTot F z)) =
      ∑ p : Fin (2 * m), w p * portCocycleQ F e p ((curvedRelations F).mkQ z) :=
  homotopyH_dTot F e z

/-- Every descended port cocycle vanishes on `d_tot z`. -/
theorem portCocycleQ_mkQ_dTot (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m)
    (p : Fin (2 * m)) (z : CurvedChains F) :
    portCocycleQ F e p ((curvedRelations F).mkQ (dTot F z)) = 0 :=
  portCocycle_dTot F e p z

/-- **Port-cocycle balance law**: given a curved bead family `F`, a foot `e`, and a chain
`z : CurvedChains F`, the unweighted sum of all `2m` port cocycles `∑ p, T_{e,p}(z)` vanishes. -/
theorem sum_portCocycle_eq_zero (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m)
    (z : CurvedChains F) :
    ∑ p : Fin (2 * m), portCocycle F e p z = 0 := by
  refine Finsupp.induction_linear z (by simp)
    (fun z₁ z₂ h₁ h₂ => by simp [Finset.sum_add_distrib, h₁, h₂]) ?_
  intro w₀ c
  simp only [portCocycle_single, ← Finset.mul_sum]
  suffices h : ∑ p : Fin (2 * m), portCocycleWordVal F e p w₀ = 0 by rw [h, mul_zero]
  rcases w₀ with ⟨a, b, f, path⟩
  cases path with
  | nil =>
    have hpot : portPotential (P := P) (k := k) r (fun _ => (1 : A)) a = 0 :=
      portPotential_eq_zero_of_const r (1 : A) a
    have hmat : matComp (matDiag (portPotential (P := P) (k := k) r (fun _ => (1 : A)) a)) f.val =
        ∑ p : Fin (2 * m),
          matComp (matDiag ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p))
            f.val := by
      ext i j
      simp only [Matrix.sum_apply, matComp_matDiag_left, portPotential, map_sum]
    have hsum_str : ∀ (s : Finset (Fin (2 * m)))
        (g : Fin (2 * m) → BeadMat A ι
          (Matching.toArc P k r a) (Matching.toArc P k r a)),
        supertrace hT F.par e (Matching.toArc P k r a) (∑ p ∈ s, g p) =
          ∑ p ∈ s, supertrace hT F.par e (Matching.toArc P k r a) (g p) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [supertrace, paritySign_zero]
      | insert p s hp ih =>
        rw [Finset.sum_insert hp, supertrace_add, ih, Finset.sum_insert hp]
    calc
      ∑ p : Fin (2 * m), portCocycleWordVal F e p ⟨a, a, f, .nil a⟩
        = supertrace hT F.par e (Matching.toArc P k r a)
            (matComp (matDiag (portPotential (P := P) (k := k) r (fun _ => (1 : A)) a)) f.val) := by
            rw [hmat, hsum_str]; rfl
      _ = 0 := by rw [hpot]; simp [matDiag, supertrace, paritySign_zero]
  | cons _ _ =>
    exact Finset.sum_eq_zero fun p _ => rfl

/-- Constant-shift invariance of the weighted port-cocycle pairing: adding a constant `c` to
every port weight leaves `∑ p, w p * T_{e,p}(z)` unchanged. -/
theorem sum_weighted_portCocycle_add_const (F : CurvedBeadFamily hT r w ι)
    (e : Matching.Evens m) (c : A) (z : CurvedChains F) :
    ∑ p : Fin (2 * m), (w p + c) * portCocycle F e p z =
      ∑ p : Fin (2 * m), w p * portCocycle F e p z := by
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_portCocycle_eq_zero,
    mul_zero, add_zero]

/-- **General weighted curved-cycle obstruction**: any curved cyclic bar chain `z` closed
modulo `curvedRelations F` satisfies `∑ p, w p * T_{e,p}(z) = 0` for every foot `e`. -/
theorem sum_weighted_portCocycle_eq_zero_of_cycle [Invertible (2 : A)]
    (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m) (z : CurvedChains F)
    (hz : dTot F z ∈ curvedRelations F) :
    ∑ p : Fin (2 * m), w p * portCocycle F e p z = 0 := by
  rw [← homotopyH_dTot F e z]
  exact homotopyH_eq_zero_of_mem_curvedRelations F e hz

/-- **Bundled curved-bead defect and `HH₁` residue obstruction package** at arity `m`,
matching `r`, and port `p₀` (Paper X, Lemma 7.4; `GEOMETRIC-INPUTS.md` Rows 1 & 7). -/
structure CurvedBeadObstructionPackage (hT : Transcendental k P.teeVal) {m : ℕ}
    (r : Matching m) (p₀ : Fin (2 * m)) where
  /-- A distinguished matching for the residue bead cycle and `HH₁` dot cycle. -/
  baseMatching : Matching m

namespace CurvedBeadObstructionPackage

variable {hT : Transcendental k P.teeVal} {m : ℕ} {r : Matching m} {p₀ : Fin (2 * m)}

/-- The `2 × 2` one-port curved bead family at displacement `η : A`. -/
def onePortFamily (pkg : CurvedBeadObstructionPackage hT r p₀) (η : A) :
    CurvedBeadFamily hT r (onePortWeight p₀ η) Bool :=
  let _ := pkg
  onePortBeadFamily hT r p₀ η

/-- The `2^m × 2^m` full multi-port curved bead family specialized to one-port weight `η`. -/
def fullOnePortFamily (pkg : CurvedBeadObstructionPackage hT r p₀) (η : A) :
    CurvedBeadFamily hT r (onePortWeight p₀ η) (Matching.Evens m → Bool) :=
  let _ := pkg
  fullBeadFamily hT r (onePortWeight p₀ η)

/-- At `η = 0`, the explicit residue bead cycle is closed modulo `curvedRelations` and pairs
under `T_{e,p₀}` to the unit `portSign p₀ = ±1`. -/
theorem residueBeadCycle_valid (pkg : CurvedBeadObstructionPackage hT r p₀) :
    dTot (pkg.onePortFamily (A := A) 0) (residueBeadCycle (hT := hT) r pkg.baseMatching p₀) ∈
        curvedRelations (pkg.onePortFamily (A := A) 0) ∧
      IsUnit (portCocycle (pkg.onePortFamily (A := A) 0)
        (pkg.baseMatching.evenFoot p₀) p₀
        (residueBeadCycle (hT := hT) r pkg.baseMatching p₀)) :=
  ⟨residueBeadCycle_dTot_mem_curvedRelations r pkg.baseMatching p₀,
    isUnit_portCocycle_residueBeadCycle r pkg.baseMatching p₀⟩

/-- **Joint all-order Artin + `HH₁` obstruction theorem**: for every `N ≥ 2` and every jet
order `s < N`, neither the `2 × 2` one-port bead family nor the `2^m × 2^m` full bead family
admits a curved cycle over `k[X]/(X^N)` at `η = u^s` lifting a residue cycle with unit
`T_{e,p₀}`-pairing, while the `HH₁` connecting class `-dotCycleClass` is nonzero. -/
theorem allOrder_artin_and_hh1_obstruction [Nontrivial k] [Invertible (2 : k)]
    (pkg : CurvedBeadObstructionPackage hT r p₀) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    (e : Matching.Evens m) :
    (∀ z : CurvedChains (pkg.onePortFamily ((artinGen k N) ^ s)),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit (artinAug k N (by omega) (portCocycle _ e p₀ z))) ∧
    (∀ z : CurvedChains (pkg.fullOnePortFamily ((artinGen k N) ^ s)),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit (artinAug k N (by omega) (portCocycle _ e p₀ z))) ∧
    (-dotCycleClass hT r pkg.baseMatching e ≠ 0) :=
  ⟨fun z hz hu => onePort_nonlifting_artin (hT := hT) hN hs p₀ _ e z hz hu,
   fun z hz hu => onePort_nonlifting_artin (hT := hT) hN hs p₀ _ e z hz hu,
   connectingClass_ne_zero hT r pkg.baseMatching e⟩

/-- **C9 `wireDual K` moving-wire obstruction** for both the `2 × 2` one-port and `2^m × 2^m`
full curved bead families simultaneously. -/
theorem wireDual_obstruction {K : Type} [Field K] [Invertible (2 : K)] [Algebra K R]
    {hTK : Transcendental K P.teeVal}
    (pkg : CurvedBeadObstructionPackage hTK r p₀) (e : Matching.Evens m) :
    (∀ z : CurvedChains (pkg.onePortFamily (A := (ExoticS4.Annular.wireDual K : Type))
        (TrivSqZeroExt.inr (1 : K))),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit ((ExoticS4.Annular.wireResidue K).hom (portCocycle _ e p₀ z))) ∧
    (∀ z : CurvedChains (pkg.fullOnePortFamily (A := (ExoticS4.Annular.wireDual K : Type))
        (TrivSqZeroExt.inr (1 : K))),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit ((ExoticS4.Annular.wireResidue K).hom (portCocycle _ e p₀ z))) :=
  ⟨fun z hz hu => onePort_nonlifting_wireDual (hTK := hTK) p₀ _ e z hz hu,
   fun z hz hu => onePort_nonlifting_wireDual (hTK := hTK) p₀ _ e z hz hu⟩

end CurvedBeadObstructionPackage

end CurvedAlgebraAndObstruction

end CurvedBeadTrace

/-! ## Section 2: Marked wire cut, derived residue base-change & band-mate representer package -/

section MarkedCutAndBandMate

section MarkedCutResidue

open DGCat Strict MarkedExcision

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}

private theorem gcomplex_comp_quasiIso {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso := by
  rw [GComplex.Hom.QuasiIso,
    show (g.comp f).mapH = g.mapH.comp f.mapH from LinearMap.ext (GComplex.Hom.mapH_comp g f)]
  exact hg.comp hf

private theorem gcomplex_quasiIso_of_comp_left {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hgf : (g.comp f).QuasiIso) (hg : g.QuasiIso) : f.QuasiIso := by
  rw [GComplex.Hom.QuasiIso] at hgf hg ⊢
  have hcomp : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext (GComplex.Hom.mapH_comp g f)
  rw [hcomp] at hgf
  refine ⟨fun x y hxy => hgf.1 (by change g.mapH (f.mapH x) = g.mapH (f.mapH y); rw [hxy]), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hgf.2 (g.mapH y)
  exact ⟨x, hg.1 hx⟩

private theorem gcomplex_quasiIso_of_comp_right {A B D : GComplex k} {f : GComplex.Hom A B}
    {g : GComplex.Hom B D} (hgf : (g.comp f).QuasiIso) (hf : f.QuasiIso) : g.QuasiIso := by
  rw [GComplex.Hom.QuasiIso] at hgf hf ⊢
  have hcomp : (g.comp f).mapH = g.mapH.comp f.mapH :=
    LinearMap.ext (GComplex.Hom.mapH_comp g f)
  rw [hcomp] at hgf
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨u, rfl⟩ := hf.2 x
    obtain ⟨v, rfl⟩ := hf.2 y
    exact congrArg f.mapH (hgf.1 hxy)
  · obtain ⟨u, hu⟩ := hgf.2 z
    exact ⟨f.mapH u, hu⟩

/-- Any disk quasi-isomorphism into the vacuum relative tensor Hom composes with
`E.vacuumHom` to a quasi-isomorphism into the face vacuum endomorphism complex
(Paper F l.607–609; Paper X l.4342–4343). -/
theorem diskVacuumHom_quasiIso (E : MarkedExcision F C) {K : GComplex k}
    (disk : GComplex.Hom K (E.bands.relTensorHom E.negative E.positive E.vacuum E.vacuum))
    (hdisk : disk.QuasiIso) :
    (E.vacuumHom.comp disk).QuasiIso :=
  gcomplex_comp_quasiIso E.vacuumHom_quasiIso hdisk

/-- In the geometric face endomorphism complex at a placed reading `ht`, the sewn residue
bead cycle `close.f (normalize Δ B.rawCycle)` is automatically closed and represents the
same cohomology class as the geometric identity `F.C.id (F.obj t)` (Paper X l.4430–4433). -/
theorem readHom_residueBead_closed_and_class (E : MarkedExcision F C) {t : F.Link}
    {p : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    (ht : C.Reading t (E.profile p) a b)
    {D : DGCat k} {straight bead : D.Obj} (B : Trace.ResidueBead straight bead)
    (disk : GComplex.Hom (Trace.complex (Bimodule.diagonal D))
      (E.bands.relTensorHom E.negative E.positive (E.readingObj p a b) (E.readingObj p a b)))
    (mark : disk.f (Trace.insertZero (Bimodule.diagonal D) straight (D.id straight)) =
      E.bands.relTensorUnit E.negative E.positive (E.readingObj p a b)) :
    let close := (E.readHom ht ht).comp disk
    let Δ := Bimodule.diagonal D
    ∃ hcyc : (F.C.Hom (F.obj t) (F.obj t)).d (close.f (Trace.normalize Δ B.rawCycle)) = 0,
      (F.C.Hom (F.obj t) (F.obj t)).cls (close.f (Trace.normalize Δ B.rawCycle)) hcyc =
        (F.C.Hom (F.obj t) (F.obj t)).cls (F.C.id (F.obj t)) (F.C.id_closed (F.obj t)) := by
  let close := (E.readHom ht ht).comp disk
  let Δ := Bimodule.diagonal D
  have hbd : (F.C.Hom (F.obj t) (F.obj t)).d (close.f (Trace.normalize Δ B.rawPrimitive)) =
      close.f (Trace.normalize Δ B.rawCycle) - F.C.id (F.obj t) :=
    E.readHom_residueBead ht B disk mark
  have hcyc : (F.C.Hom (F.obj t) (F.obj t)).d (close.f (Trace.normalize Δ B.rawCycle)) = 0 := by
    have hd2 := (F.C.Hom (F.obj t) (F.obj t)).d_d (close.f (Trace.normalize Δ B.rawPrimitive))
    rw [hbd, map_sub, F.C.id_closed (F.obj t), sub_zero] at hd2
    exact hd2
  exact ⟨hcyc, GComplex.cls_eq_of_sub_eq_d (F.C.Hom (F.obj t) (F.obj t)) _ _
    (close.f (Trace.normalize Δ B.rawPrimitive)) hbd⟩

/-- **Derived residue base-change package** on a `MarkedExcision F C` over the dual-number
coefficient category `Aη = dualNumbers (ofAlgebra k)` with residue reduction
`ρ = dualNumbersReduce (ofAlgebra k)` (Paper F l.3554–3559; Paper X l.4406–4435). -/
structure MarkedCutResiduePackage (E : MarkedExcision F C) where
  /-- Dual-number coefficient placement in the relative tensor category. -/
  coeff : DGFunctor (DGCat.dualNumbers (DGCat.ofAlgebra (k := k) k))
    (E.bands.relTensor E.negative E.positive)
  /-- Moving object in the relative tensor category. -/
  moving : (E.bands.relTensor E.negative E.positive).Obj
  /-- Specialized residue model on the disk side. -/
  disk : (DGCat.ofAlgebra (k := k) k).RightModule
  /-- Specialized residue model on the face side. -/
  face : (DGCat.ofAlgebra (k := k) k).RightModule
  /-- Comparison map between the two independently presented residue models. -/
  reduced : disk ⟶ face
  /-- Restriction map into the disk residue model. -/
  diskResidue : coeff.restrictRight ((E.bands.relTensor E.negative E.positive).coyoneda moving) ⟶
    (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)).restrictRight disk
  /-- Restriction map into the face residue model. -/
  faceResidue :
    coeff.restrictRight (E.compare.restrictRight (F.C.coyoneda (E.compare.obj moving))) ⟶
      (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)).restrictRight face
  /-- Intertwining of the original cut map with the two residue restriction maps. -/
  comm : CutBaseChange.homMap E.compare coeff moving ≫ faceResidue =
    diskResidue ≫ (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)).restrictRightFunctor.map
      reduced

namespace MarkedCutResiduePackage

variable {E : MarkedExcision F C} (P : MarkedCutResiduePackage E)

/-- The derived base-change comparison map along `ρ = dualNumbersReduce`. -/
def extendedCut :=
  CutBaseChange.extend E.compare P.coeff P.moving
    (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))

/-- The derived base-change comparison is a right-module quasi-isomorphism. -/
theorem extendedCut_quasiIso :
    (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso P.extendedCut :=
  E.mixedResidue_quasiIso P.coeff P.moving

/-- The derived residue square commutes strictly on right modules. -/
theorem residue_square :
    P.extendedCut ≫
        CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
          P.faceResidue =
      CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
          P.diskResidue ≫ P.reduced :=
  E.mixedResidue_square P.coeff P.moving P.reduced P.diskResidue P.faceResidue P.comm

/-- **2-out-of-3 transfer (left to right)**: if both residue augmentations are
quasi-isomorphisms, then the independent residue comparison `P.reduced` is a
right-module quasi-isomorphism (Paper X l.4430–4435). -/
theorem reduced_quasiIso_of_aug_quasiIso
    (hdisk : (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
      (CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.diskResidue))
    (hface : (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
      (CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.faceResidue)) :
    (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso P.reduced := by
  intro a
  have hsq : (P.reduced.app a).comp
      ((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.diskResidue).app a) =
      ((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.faceResidue).app a).comp (P.extendedCut.app a) := by
    have h := congrArg (fun φ => φ.app a) P.residue_square.symm
    exact h
  have hcomp : ((P.reduced.app a).comp
      ((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.diskResidue).app a)).QuasiIso := by
    rw [hsq]
    exact gcomplex_comp_quasiIso (hface a) (P.extendedCut_quasiIso a)
  exact gcomplex_quasiIso_of_comp_right hcomp (hdisk a)

/-- **2-out-of-3 transfer (reduced + disk augmentation ⇒ face augmentation)**: if `P.reduced`
and the disk residue augmentation are quasi-isomorphisms, then the face residue augmentation
is a quasi-isomorphism. -/
theorem faceAug_quasiIso_of_reduced_and_diskAug
    (hdisk : (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
      (CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.diskResidue))
    (hred : (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso P.reduced) :
    (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
      (CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.faceResidue) := by
  intro a
  have hsq :
      ((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.faceResidue).app a).comp (P.extendedCut.app a) =
      (P.reduced.app a).comp
        ((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
          P.diskResidue).app a) :=
    congrArg (fun φ => φ.app a) P.residue_square
  have hcomp :
      (((CutBaseChange.residueAug (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k))
        P.faceResidue).app a).comp (P.extendedCut.app a)).QuasiIso := by
    rw [hsq]
    exact gcomplex_comp_quasiIso (hred a) (hdisk a)
  exact gcomplex_quasiIso_of_comp_right hcomp (P.extendedCut_quasiIso a)

/-- On a length-zero bar pair with unit scalar tail `x ⊗ₜ 1`, evaluating the derived residue
square recovers the intertwining identity `(P.reduced.app ()) ((P.diskResidue.app a) x) =
(P.faceResidue.app a) ((E.compare.map (P.coeff.obj a) P.moving) x)`. -/
theorem residue_square_unit_pair
    (a : (DGCat.dualNumbers (DGCat.ofAlgebra (k := k) k)).Obj)
    (x : ((E.bands.relTensor E.negative E.positive).Hom (P.coeff.obj a) P.moving).V) :
    (P.reduced.app ((DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)).obj a)).f
        ((P.diskResidue.app a).f x) =
      (P.faceResidue.app a).f ((E.compare.map (P.coeff.obj a) P.moving).f x) := by
  let ρ := DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)
  let K := DGCat.ofAlgebra (k := k) k
  let L := ρ.restrictLeft (K.yoneda (ρ.obj a))
  have hsq := congrArg (fun φ => (φ.app (ρ.obj a)).f
      ((barPair _ L a).f (x ⊗ₜ[k] K.id (ρ.obj a)))) P.residue_square.symm
  have hlhs : ((CutBaseChange.residueAug ρ P.diskResidue ≫ P.reduced).app (ρ.obj a)).f
      ((barPair _ L a).f (x ⊗ₜ[k] K.id (ρ.obj a))) =
      (P.reduced.app (ρ.obj a)).f ((P.diskResidue.app a).f x) := by
    change (P.reduced.app (ρ.obj a)).f
      (((CutBaseChange.residueAug ρ P.diskResidue).app (ρ.obj a)).f
        ((barPair _ L a).f (x ⊗ₜ[k] K.id (ρ.obj a)))) = _
    rw [CutBaseChange.residueAug_unit_pair ρ P.diskResidue a x]
  have hrhs : ((P.extendedCut ≫ CutBaseChange.residueAug ρ P.faceResidue).app (ρ.obj a)).f
      ((barPair _ L a).f (x ⊗ₜ[k] K.id (ρ.obj a))) =
      (P.faceResidue.app a).f ((E.compare.map (P.coeff.obj a) P.moving).f x) := by
    have hstep := CutBaseChange.extend_pair E.compare P.coeff P.moving ρ (ρ.obj a) a x
      (K.id (ρ.obj a))
    have haug := CutBaseChange.residueAug_unit_pair ρ P.faceResidue a
      ((E.compare.map (P.coeff.obj a) P.moving).f x)
    exact (congrArg ((CutBaseChange.residueAug ρ P.faceResidue).app (ρ.obj a)).f hstep).trans haug
  rw [hlhs, hrhs] at hsq
  exact hsq

end MarkedCutResiduePackage

end MarkedCutResidue

section BandMateAndTurnEnd

open DGCat Strict Strict.NormalizedAdjunction EndpointBar

variable {k : Type} [CommRing k] {C D : DGCat k} {F : DGFunctor C D}
  {U V : DGFunctor D C}

/-- **Three-way band-mate equivalence** bridging `MarkedTurnEnd` and `BandMateHomotopy`
(Paper F l.819–855, 1272–1283, 1539–1545): for any strict bimodule cylinder `P` between
two right adjoints `U, V` of `F` on a linear chart `D` with transfer data `R`, the
following three conditions are equivalent:
1. Equality of the completed normalized-end classes of `kernelCycle P linear` and
   `kernelCycle (A.changeBand B) linear` across all string lengths;
2. The pointwise signed representer test at every object `a : D.Obj`;
3. Global cohomology agreement `(P.app x a).mapH = ((A.changeBand B).app x a).mapH` on
   every free input `x : C.Obj` and every object `a : D.Obj`. -/
theorem kernelCycle_class_eq_iff_all_hom_agree
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
      ((Bimodule.diagonal C).restrictTarget V))
    (linear : D.IsLinear) (R : QTransferData U V)
    (A : NormalizedAdjunction F U) (B : NormalizedAdjunction F V) :
    ((normalizedTower U V linear).classOf (kernelCycle P linear) =
        (normalizedTower U V linear).classOf (kernelCycle (A.changeBand B) linear) ↔
      ∀ a : D.Obj,
        let z := (C.Hom (U.obj a) (U.obj a)).cls _ (C.id_closed _)
        (P.app _ a).mapH z = ((A.changeBand B).app _ a).mapH z) ∧
    ((∀ a : D.Obj,
        let z := (C.Hom (U.obj a) (U.obj a)).cls _ (C.id_closed _)
        (P.app _ a).mapH z = ((A.changeBand B).app _ a).mapH z) ↔
      ∀ (x : C.Obj) (a : D.Obj), (P.app x a).mapH = ((A.changeBand B).app x a).mapH) := by
  constructor
  · exact kernel_end_iff P linear R A B (kernelCycle P linear)
      (kernelCycle (A.changeBand B) linear) (fun _ => rfl) (fun _ => rfl)
  · constructor
    · intro h x a
      exact (agrees_on_classes_iff A B P a).mpr (h a) x
    · intro h a
      exact (agrees_on_classes_iff A B P a).mp (fun x => h x a)

/-- Equality of the completed normalized-end classes of ANY two zero-cycles `φ, ψ` lifting
`representerValue P` and `representerValue (A.changeBand B)` implies that `P.app x a` is a
quasi-isomorphism for every free input `x : C.Obj` and every object `a : D.Obj`
(Paper F l.819–855, 1539–1545). -/
theorem quasiIso_of_completed_end_class_eq
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
      ((Bimodule.diagonal C).restrictTarget V))
    (linear : D.IsLinear) (R : QTransferData U V)
    (A : NormalizedAdjunction F U) (B : NormalizedAdjunction F V)
    (φ ψ : (normalizedTower U V linear).cycles 0)
    (hφ : ∀ a, φ.val 0 a = representerValue P a)
    (hψ : ∀ a, ψ.val 0 a = representerValue (A.changeBand B) a)
    (heq : (normalizedTower U V linear).classOf φ =
      (normalizedTower U V linear).classOf ψ)
    (x : C.Obj) (a : D.Obj) :
    (P.app x a).QuasiIso := by
  have hrep := (kernel_end_iff P linear R A B φ ψ hφ hψ).mp heq a
  exact quasiIso_of_representer_class A B P a hrep x

/-- Specialization of `quasiIso_of_completed_end_class_eq` to the canonical strict
`kernelCycle` lifts of `P` and `A.changeBand B`. -/
theorem quasiIso_of_kernelCycle_class_eq
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
      ((Bimodule.diagonal C).restrictTarget V))
    (linear : D.IsLinear) (R : QTransferData U V)
    (A : NormalizedAdjunction F U) (B : NormalizedAdjunction F V)
    (heq : (normalizedTower U V linear).classOf (kernelCycle P linear) =
      (normalizedTower U V linear).classOf (kernelCycle (A.changeBand B) linear))
    (x : C.Obj) (a : D.Obj) :
    (P.app x a).QuasiIso :=
  quasiIso_of_completed_end_class_eq P linear R A B (kernelCycle P linear)
    (kernelCycle (A.changeBand B) linear) (fun _ => rfl) (fun _ => rfl) heq x a

/-- A degree-`(-1, 0)` primitive `t` at the old representer `a` produces an explicit chain
homotopy between the length-zero bar operations of `kernelCycle P` and
`kernelCycle (A.changeBand B)` on every exterior chain `v : (C.Hom z (U.obj a)).V`,
including nonclosed chains (Paper F l.819–855). -/
theorem kernelBar_zero_homotopy_of_representer_primitive
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
      ((Bimodule.diagonal C).restrictTarget V))
    (linear : D.IsLinear)
    (A : NormalizedAdjunction F U) (B : NormalizedAdjunction F V)
    (a : D.Obj) (t : (C.Hom (U.obj a) (V.obj a)).V)
    (ht : t ∈ (C.Hom (U.obj a) (V.obj a)).deg (-1) 0)
    (dt : (C.Hom _ _).d t = representerValue P a - (B.mate (U.obj a) a).f (A.counit a))
    (z : C.Obj) (v : (C.Hom z (U.obj a)).V) :
    (C.Hom z (V.obj a)).d (C.compL _ _ _ t v) + C.compL _ _ _ t ((C.Hom z (U.obj a)).d v) =
      operations U V linear z (kernelCycle P linear).val 0 a v -
        operations U V linear z (kernelCycle (A.changeBand B) linear).val 0 a v := by
  rw [kernelBar_zero P linear z a v, kernelBar_zero (A.changeBand B) linear z a v]
  exact counit_primitive_on_chains A B P a t ht dt z v

/-- Length-zero bar evaluation of `kernelCycle P` commutes with postcomposition by any
morphism `f : a → b` in `D`, via `representer_natural` (Paper F l.819–852). -/
theorem kernelBar_zero_natural_target
    (P : Bimodule.Hom ((Bimodule.diagonal C).restrictTarget U)
      ((Bimodule.diagonal C).restrictTarget V))
    (linear : D.IsLinear) (z : C.Obj) (a b : D.Obj)
    (f : (D.Hom a b).V) (x : (C.Hom z (U.obj a)).V) :
    C.compL _ _ _ ((V.map a b).f f) (operations U V linear z (kernelCycle P linear).val 0 a x) =
      operations U V linear z (kernelCycle P linear).val 0 b
        (C.compL _ _ _ ((U.map a b).f f) x) := by
  rw [kernelBar_zero P linear z a x, kernelBar_zero P linear z b]
  have hleft := P.natural_left z a b f x
  exact hleft.symm

end BandMateAndTurnEnd

end MarkedCutAndBandMate

/-! ## Section 3: Two-piece cyclic recut & weight-two cocenter finiteness package -/

section CyclicRecutAndCocenter

section CyclicRecutPackage

open Gl2.Tangle CyclicRecut

variable {A B E F : Type}

/-- The crosswise boundary-matching permutation `CyclicRecut.banks` is an involution. -/
theorem banks_involutive : Function.Involutive (banks (A := A) (B := B)) := by
  rintro ((a | b) | (b | a)) <;> rfl

/-- `CyclicRecut.banks` equals its own inverse permutation. -/
theorem banks_symm : (banks (A := A) (B := B)).symm = banks := by
  ext x
  exact (Equiv.symm_apply_eq banks).mpr (banks_involutive x).symm

/-- Applying `web_rotate` twice returns the original two-piece closed web. -/
theorem web_rotate_involution (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) :
    ((web X Y).relabel (sumComm E F)).relabel (sumComm F E) = web X Y := by
  rw [web_rotate X Y, web_rotate Y X]

/-- Closing a planar stack and then exchanging the two summands recovers the rotated
two-piece closure `web Y X`. -/
theorem closeWeb_stack_rotate (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F) :
    (closeWeb (PlanarStack.web X Y)).relabel (sumComm E F) = web Y X := by
  rw [closeWeb_stack X Y, web_rotate X Y]

/-- Additivity of `crossingSum` along concatenated path segments of lengths `m` and `n`. -/
theorem crossingSum_add {V : Type} (next : V → V) (crossing : V → ℤ)
    (m n : ℕ) (p : V) :
    crossingSum next crossing (m + n) p =
      crossingSum next crossing m p + crossingSum next crossing n (next^[m] p) := by
  induction m generalizing p with
  | zero => simp [crossingSum]
  | succ m ih =>
    rw [Nat.succ_add, crossingSum, crossingSum, Function.iterate_succ_apply, ih (next p),
      add_assoc]

/-- On a closed orbit of period `n` (`next^[n] p = p`), iterating `next` by `r * n` fixes `p`
and scales `crossingSum` by `r`. -/
theorem crossingSum_closed_multiple {V : Type} (next : V → V) (crossing : V → ℤ)
    (n r : ℕ) (p : V) (hclosed : next^[n] p = p) :
    crossingSum next crossing (r * n) p = (r : ℤ) * crossingSum next crossing n p := by
  induction r with
  | zero => simp [crossingSum]
  | succ r ih =>
    have hmul : (r + 1) * n = r * n + n := by ring
    have hfix : next^[r * n] p = p := by
      clear ih hmul
      induction r with
      | zero => simp
      | succ k ihk =>
        rw [show (k + 1) * n = k * n + n by ring, Function.iterate_add_apply, hclosed, ihk]
    rw [hmul, crossingSum_add, hfix, ih]
    push_cast
    ring

/-- On any closed component of `web X Y`, the signed crossing sums at the two boundary
sides agree identically. -/
theorem crossingSum_eq_on_closed (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F)
    (n : ℕ) (p : E ⊕ F) (closed : (((web X Y).next : E ⊕ F → E ⊕ F)^[n]) p = p) :
    crossingSum (web X Y).next (crossingA X Y) n p =
      crossingSum (web X Y).next (crossingB X Y) n p :=
  sub_eq_zero.mp ((crossingSum_sub X Y n p).trans (by rw [closed, sub_self]))

/-- Recutting preserves the oriented winding of any multiple traversal `r * n` of a closed
component (Paper X l.1752–1759, 3982–3993). -/
theorem winding_rotate_multiple (X : Web (A ⊕ B) E) (Y : Web (B ⊕ A) F)
    (n r : ℕ) (p : E ⊕ F)
    (closed : (((web X Y).next : E ⊕ F → E ⊕ F)^[n]) p = p) (direction : Bool) :
    (if direction then 1 else -1 : ℤ) * crossingSum (web X Y).next (crossingA X Y) (r * n) p =
      (if direction then 1 else -1 : ℤ) *
        crossingSum (web Y X).next (crossingA Y X) (r * n) (sumComm E F p) := by
  have hclosed_mul : (((web X Y).next : E ⊕ F → E ⊕ F)^[r * n]) p = p := by
    induction r with
    | zero => simp
    | succ k ihk =>
      rw [show (k + 1) * n = k * n + n by ring, Function.iterate_add_apply, closed, ihk]
  exact winding_rotate X Y (r * n) p hclosed_mul direction

section FoamRecut

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

/-- Applying the cyclic recut isomorphism twice is the identity on `CyclicRecut.obj X Y`. -/
theorem rotate_involution (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) :
    (rotate X Y).hom ≫ (rotate Y X).hom = 𝟙 (obj X Y) := by
  rw [rotate_hom_reverse X Y, Iso.hom_inv_id]

/-- Conjugate-naturality of `CyclicRecut.rotate` on arbitrary pairs of foam morphisms. -/
theorem rotate_conjugate {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (rotate X Y).hom ≫ CyclicRecut.map g f ≫ (rotate X' Y').inv = CyclicRecut.map f g := by
  rw [← Category.assoc, rotate_natural f g, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Two-piece cyclic closure is functorial in both foam arguments (via `CyclicRecut.pairing`). -/
theorem cyclic_map_comp {X₁ X₂ X₃ : FoamCat P k (A ⊕ B)} {Y₁ Y₂ Y₃ : FoamCat P k (B ⊕ A)}
    (f : X₁ ⟶ X₂) (f' : X₂ ⟶ X₃) (g : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃) :
    CyclicRecut.map (f ≫ f') (g ≫ g') = CyclicRecut.map f g ≫ CyclicRecut.map f' g' :=
  pairing.map_comp f f' g g'

/-- Two-piece cyclic closure preserves identity foam morphisms. -/
theorem cyclic_map_id (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) :
    CyclicRecut.map (𝟙 X) (𝟙 Y) = 𝟙 (obj X Y) :=
  pairing.map_id X Y

/-- Transport of stacked-seam closure matrices under exchanging the two planar pieces
(Paper X l.1752–1759, 3982–3993). -/
theorem closeSeam_map_stack_rotate {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') (σ : X.E ⊕ Y.E → Bool) (τ : Y'.E ⊕ X'.E → Bool) :
    (closeSeam.map (PlanarStack.map g f)).val (σ ∘ (sumComm X.E Y.E).symm) τ =
      (closeSeam.map (PlanarStack.map f g)).val σ (τ ∘ sumComm X'.E Y'.E) := by
  rw [closeSeam_map_stack g f, closeSeam_map_stack f g]
  exact map_rotate_val f g σ τ

end FoamRecut

end CyclicRecutPackage

section CocenterTraceAndSandwich

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Length-zero cyclic trace value on a Hochschild word of `matchingDisk hT r`: evaluates
`matchingTrace hT r e` on unbarred words and `0` on all positive bar lengths. -/
def cocenterWordVal {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    Word (matchingDisk hT r) → k
  | ⟨a, ⟨_, g, .nil _⟩⟩ => matchingTrace hT r e a g.val
  | _ => 0

/-- Linear extension of `cocenterWordVal` to formal cyclic chains `Raw (matchingDisk hT r)`. -/
def cocenterTraceRaw {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    Raw (matchingDisk hT r) →ₗ[k] k :=
  Finsupp.linearCombination k (cocenterWordVal hT r e)

@[simp] theorem cocenterTraceRaw_single {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (w : Word (matchingDisk hT r)) (c : k) :
    cocenterTraceRaw hT r e (Finsupp.single w c) = c * cocenterWordVal hT r e w := by
  simp [cocenterTraceRaw]

private theorem cocenterWordVal_of_length_pos {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    {w : Word (matchingDisk hT r)} (hw : 0 < w.2.path.length) :
    cocenterWordVal hT r e w = 0 := by
  rcases w with ⟨a, b, g, p⟩
  cases p with
  | nil => simp [Hochschild.Path.length] at hw
  | cons _ _ _ => rfl

theorem cocenterTraceRaw_relation {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    {x : Raw (matchingDisk hT r)} (hx : Relation (matchingDisk hT r) x) :
    cocenterTraceRaw hT r e x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    cases p with
    | nil => simp [cyclic, cocenterWordVal, Arrow.add, map_add]
    | cons _ _ _ => simp [cyclic, cocenterWordVal]
  | coeff_smul c f p =>
    cases p with
    | nil => simp [cyclic, cocenterWordVal, Arrow.smul]
    | cons _ _ _ => simp [cyclic, cocenterWordVal]
  | bar_add g p f f' hq hf hf' s =>
    have h1 : 0 < (barSlot (matchingDisk hT r) g p (f.add f' hq) hf s).2.path.length := by
      simp [barSlot, cyclic, Hochschild.Path.length]
    have h2 : 0 < (barSlot (matchingDisk hT r) g p f hf s).2.path.length := by
      simp [barSlot, cyclic, Hochschild.Path.length]
    have h3 : 0 < (barSlot (matchingDisk hT r) g p f' hf' s).2.path.length := by
      simp [barSlot, cyclic, Hochschild.Path.length]
    simp [cocenterWordVal_of_length_pos hT r e h1, cocenterWordVal_of_length_pos hT r e h2,
      cocenterWordVal_of_length_pos hT r e h3]
  | bar_smul c g p f hf s =>
    have h1 : 0 < (barSlot (matchingDisk hT r) g p (f.smul c) hf s).2.path.length := by
      simp [barSlot, cyclic, Hochschild.Path.length]
    have h2 : 0 < (barSlot (matchingDisk hT r) g p f hf s).2.path.length := by
      simp [barSlot, cyclic, Hochschild.Path.length]
    simp [cocenterWordVal_of_length_pos hT r e h1, cocenterWordVal_of_length_pos hT r e h2]

/-- The cyclic `HH₀` trace functional on `Hochschild.Chains (matchingDisk hT r)` at foot `e`,
bridging `ArcTrace` and `CocenterPower`. -/
def cocenterTrace {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    chains hT r →ₗ[k] k :=
  Hochschild.lift (matchingDisk hT r) (cocenterTraceRaw hT r e) fun _ hx =>
    cocenterTraceRaw_relation hT r e hx

@[simp] theorem cocenterTrace_tensor {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (w : Word (matchingDisk hT r)) :
    cocenterTrace hT r e (tensor (matchingDisk hT r) w) = cocenterWordVal hT r e w := by
  change cocenterTraceRaw hT r e (Finsupp.single w 1) = _
  simp

private theorem linearCombination_tailBoundary_eq_zero_pos {C : DGCat k} {a b c : C.Obj}
    (g : Arrow C c a) (p : Path C b c) (φ : OpenWord C a b → k)
    (hφ : ∀ u : OpenWord C a b, u.path.length = p.length - 1 → φ u = 0) :
    Finsupp.linearCombination k φ (OpenWord.tailBoundary g p) = 0 := by
  induction p with
  | nil => simp [OpenWord.tailBoundary]
  | cons f hf p ih =>
    cases p with
    | nil =>
      simp only [OpenWord.tailBoundary, Finsupp.linearCombination_single, one_smul]
      exact hφ _ rfl
    | cons f' hf' p' =>
      simp only [OpenWord.tailBoundary, map_sub, Finsupp.linearCombination_single, one_smul]
      have h1 : φ ⟨_, g, .cons (f.comp f') (Nat.add_pos_left hf _) p'⟩ = 0 :=
        hφ _ (by simp [Hochschild.Path.length])
      have h2 : Finsupp.linearCombination k φ
          (Finsupp.lmapDomain k k (OpenWord.prepend f hf)
            (OpenWord.tailBoundary g (.cons f' hf' p'))) =
          Finsupp.linearCombination k (φ ∘ OpenWord.prepend f hf)
            (OpenWord.tailBoundary g (.cons f' hf' p')) := by
        rw [← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      rw [h1, zero_sub, neg_eq_zero, h2]
      exact ih g (φ ∘ OpenWord.prepend f hf) fun u hu => hφ (OpenWord.prepend f hf u) (by
        simp only [OpenWord.prepend, Hochschild.Path.length] at hu ⊢
        omega)

private theorem cocenterTraceRaw_boundary_word {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (w : Word (matchingDisk hT r)) :
    cocenterTraceRaw hT r e w.boundary = 0 := by
  rcases w with ⟨a, c, g, p⟩
  cases p with
  | nil => simp [Word.boundary]
  | cons f₁ hf₁ p₁ =>
    cases p₁ with
    | nil =>
      simp only [Word.boundary, OpenWord.tailBoundary, map_sub, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, cocenterTraceRaw_single, one_mul, cocenterWordVal,
        Arrow.comp_val]
      rw [matchingTrace_cyclic hT r e _ _ f₁.val g.val, sub_self]
    | cons f₂ hf₂ p₂ =>
      simp only [Word.boundary, map_sub, cocenterTraceRaw_single, one_mul]
      have hfirst : cocenterWordVal hT r e ⟨_, ⟨_, g.comp f₁, .cons f₂ hf₂ p₂⟩⟩ = 0 := rfl
      rw [hfirst, zero_sub, neg_eq_zero]
      change Finsupp.linearCombination k (cocenterWordVal hT r e)
        (Finsupp.lmapDomain k k (fun u : OpenWord (matchingDisk hT r) a a =>
          (⟨a, u⟩ : Word (matchingDisk hT r)))
          (OpenWord.tailBoundary g (.cons f₁ hf₁ (.cons f₂ hf₂ p₂)))) = 0
      rw [← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      exact linearCombination_tailBoundary_eq_zero_pos g (.cons f₁ hf₁ (.cons f₂ hf₂ p₂)) _
        fun u hu => cocenterWordVal_of_length_pos hT r e (by
          change 0 < u.path.length
          simp only [Hochschild.Path.length] at hu
          omega)

/-- The cyclic `HH₀` trace functional vanishes on all Hochschild boundaries of
`matchingDisk hT r`. -/
theorem cocenterTrace_boundary {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    cocenterTrace hT r e ∘ₗ Hochschild.boundary (matchingDisk hT r) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (relations (matchingDisk hT r)).mkQ_surjective x
  change cocenterTrace hT r e (Hochschild.boundary (matchingDisk hT r)
    ((relations (matchingDisk hT r)).mkQ y)) = 0
  rw [boundary_mkQ]
  change cocenterTraceRaw hT r e (rawBoundary (matchingDisk hT r) y) = 0
  refine Finsupp.induction_linear y (by simp) (fun y₁ y₂ h₁ h₂ => by simp [h₁, h₂]) ?_
  intro w c
  rw [rawBoundary_single, map_smul, cocenterTraceRaw_boundary_word hT r e w, smul_zero]

/-- **Descended `HH₀` cocenter trace detector** on cohomology `(complex hT r).H` at foot `e`,
constructed directly from `ArcTrace.matchingTrace` (Paper X l.4447–4467). -/
def cocenterTraceH {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    (complex hT r).H →ₗ[k] k :=
  Submodule.liftQ _ ((cocenterTrace hT r e).comp (complex hT r).cocycles.subtype) <| by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change cocenterTrace hT r e x = 0
    have hy' : Hochschild.boundary (matchingDisk hT r) y = x := hy
    rw [← hy']
    exact LinearMap.congr_fun (cocenterTrace_boundary hT r e) y

@[simp] theorem cocenterTraceH_cls {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (x : (complex hT r).V) (hx : (complex hT r).d x = 0) :
    cocenterTraceH hT r e ((complex hT r).cls x hx) = cocenterTrace hT r e x := rfl

/-- On any quantum-degree-2 endomorphism `x`, `cocenterTraceH e (unbarredClass a x)` equals
`matchingTrace e a x`. -/
theorem cocenterTraceH_unbarredClass {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (a : Matching m) (x : ((matchingDisk hT r).Hom a a).deg 0 2) :
    cocenterTraceH hT r e (unbarredClass hT r a x.val) =
      matchingTrace hT r e a x.val := by
  rw [unbarredClass_apply, cocenterTraceH_cls]
  change cocenterTrace hT r e (tensor (matchingDisk hT r)
    (cyclic (matchingDisk hT r) ⟨2, x.val, x.property⟩ (Path.nil (C := matchingDisk hT r) a))) = _
  rw [cocenterTrace_tensor]
  rfl

/-- Every unbarred weight-two class `unbarredClass hT r a x` lies in `(complex hT r).Hdeg 0 2`. -/
theorem unbarredClass_mem_Hdeg {m : ℕ} (r : Matching m) (a : Matching m)
    (x : ((matchingDisk hT r).Hom a a).deg 0 2) :
    unbarredClass hT r a x.val ∈ (complex hT r).Hdeg 0 2 := by
  rw [unbarredClass_apply]
  refine (complex hT r).cls_mem_Hdeg (unbarredTwo_closed hT r a x) ?_
  change tensor (matchingDisk hT r)
      (cyclic (matchingDisk hT r) ⟨2, x.val, x.property⟩ (Path.nil (C := matchingDisk hT r) a)) ∈
    Hochschild.degree (matchingDisk hT r) 0 2
  simpa [cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight, Hochschild.Path.length, Path.weight] using
    tensor_mem_degree (C := matchingDisk hT r)
      (cyclic (matchingDisk hT r) ⟨2, x.val, x.property⟩ (Path.nil (C := matchingDisk hT r) a))

/-- `cocenterTraceH e` acts as the Kronecker delta on the `m` unbarred dot classes
`unbarredClass hT r a (dot₀ a e')`. -/
theorem cocenterTraceH_unbarredClass_dot₀ {m : ℕ} (r a : Matching m)
    (e e' : Matching.Evens m) :
    cocenterTraceH hT r e (unbarredClass hT r a (Arc₀.dot₀ (Matching.toArc P k r a) e')) =
      if e' = e then 1 else 0 := by
  classical
  let x : ((matchingDisk hT r).Hom a a).deg 0 2 :=
    ⟨Arc₀.dot₀ (Matching.toArc P k r a) e', Arc₀.dot₀_mem_homDeg hT _ e'⟩
  change cocenterTraceH hT r e (unbarredClass hT r a x.val) = _
  rw [cocenterTraceH_unbarredClass hT r e a x]
  exact Arc₀.arcTrace_dot₀ hT e (Matching.toArc P k r a) e'

/-- Every unbarred single-dot class `[dot₀ a e]` is nonzero in the weight-two cocenter
`(complex hT r).Hdeg 0 2`. -/
theorem unbarredClass_dot₀_ne_zero {m : ℕ} (r a : Matching m) (e : Matching.Evens m) :
    unbarredClass hT r a (Arc₀.dot₀ (Matching.toArc P k r a) e) ≠ 0 := by
  intro h
  have h1 := congrArg (cocenterTraceH hT r e) h
  rw [cocenterTraceH_unbarredClass_dot₀, ite_eq_left rfl, map_zero] at h1
  exact one_ne_zero h1

/-- The `m` unbarred single-dot classes `{unbarredClass a (dot₀ a e) | e : Matching.Evens m}`
are `k`-linearly independent inside the weight-two cocenter `(complex hT r).Hdeg 0 2`. -/
theorem unbarredClass_dot₀_linearIndependent {m : ℕ} (r a : Matching m) :
    LinearIndependent k
      (fun e : Matching.Evens m =>
        (⟨unbarredClass hT r a (Arc₀.dot₀ (Matching.toArc P k r a) e),
          unbarredClass_mem_Hdeg hT r a
            ⟨Arc₀.dot₀ (Matching.toArc P k r a) e, Arc₀.dot₀_mem_homDeg hT _ e⟩⟩ :
          (complex hT r).Hdeg 0 2)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e
  have heval := congrArg (fun v : (complex hT r).Hdeg 0 2 => cocenterTraceH hT r e v.val) hg
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero,
    map_sum, map_smul, map_zero, smul_eq_mul, cocenterTraceH_unbarredClass_dot₀] at heval
  rw [Finset.sum_eq_single e] at heval
  · simpa using heval
  · intro e' _ hne
    simp [hne]
  · simp

/-- **Exact two-sided weight-two cocenter finrank sandwich** (bridging `ArcTrace` and
`CocenterPower`, Paper X l.4447–4467): given `hT : Transcendental k P.teeVal`, an arity `m`, and
a base matching `r`, the weight-two cocenter `(complex hT r).Hdeg 0 2` is finite-dimensional over
`k` and satisfies `m ≤ finrank ≤ TauCeti.halfCount (2 * m) 2`. -/
theorem weightTwo_cocenter_sandwich {m : ℕ} (r : Matching m) :
    Module.Finite k ((complex hT r).Hdeg 0 2) ∧
      m ≤ Module.finrank k ((complex hT r).Hdeg 0 2) ∧
      Module.finrank k ((complex hT r).Hdeg 0 2) ≤ TauCeti.halfCount (2 * m) 2 := by
  have hfin : Module.Finite k ((complex hT r).Hdeg 0 2) := finite_weightTwo hT r
  have hlow : m ≤ Module.finrank k ((complex hT r).Hdeg 0 2) := by
    have hli := unbarredClass_dot₀_linearIndependent hT r r
    have hcard := hli.fintype_card_le_finrank
    rwa [Matching.card_evens r] at hcard
  exact ⟨hfin, hlow, finrank_weightTwo_le hT r⟩

/-- **Compatibility of `cocenterTraceH` with `unbarred_balance`**: on any parent flip `p`
at matching `a`, both sides of `unbarred_balance` evaluate identically under `cocenterTraceH`
(Paper X l.4454–4457). -/
theorem cocenterTraceH_balance_flip {m : ℕ} (r a : Matching m) (p : Matching.ParentPair a)
    (e : Matching.Evens m) :
    cocenterTraceH hT r e
        (unbarredClass hT r a
          (Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅ ≫
            Arc₀.dotted₀ hT (Matching.toArc P k r p.flip) (Matching.toArc P k r a) ∅)) =
      cocenterTraceH hT r e
        (unbarredClass hT r p.flip
          (Arc₀.dotted₀ hT (Matching.toArc P k r p.flip) (Matching.toArc P k r a) ∅ ≫
            Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r p.flip) ∅)) :=
  congrArg (cocenterTraceH hT r e) (unbarred_balance hT r a p)

end CocenterTraceAndSandwich

end CyclicRecutAndCocenter

/-! ## Section 4: Graded arc semidirect coordinates, first-jet points & cuff translation -/

section GradedArcFirstJetAndCuff

section GradedArcSemidirectPackage

variable {k : Type} [Field k]

/-- On any semidirect product `N ⋊[φ] G`, right-translation coordinates `(t, n) ↦ inr t * inl n`
turn right multiplication by `inl a` into pure right translation `(t, n) ↦ (t, n * a)` on the
normal factor (Paper X l.4345–4353). -/
theorem semidirectRightMulEquiv_mul_inl {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (t : G) (n a : N) :
    semidirectRightMulEquiv φ (t, n) * SemidirectProduct.inl a =
      semidirectRightMulEquiv φ (t, n * a) := by
  simp only [semidirectRightMulEquiv, Equiv.coe_fn_mk, mul_assoc, ← map_mul]

/-- On `A`-points of `gradedArcPoints k`, right-translation coordinates intertwine right
multiplication by the normal arc group `positiveLoopGroup` with right multiplication in the
second factor. -/
theorem gradedRightMulEquiv_mul_inl (A : CommAlgCat.{0} k)
    (t : (gradingTorus k).obj A)
    (n a : (HopfAlgebra.positiveLoopGroup k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
    gradedRightMulEquiv A (t, n) * (gradedArcInclusion k).app A a =
      gradedRightMulEquiv A (t, n * a) := by
  have hinl : (gradedArcInclusion k).app A a = SemidirectProduct.inl a :=
    GrpCat.semidirectProductInl_app_apply _ (gradingTorus k) (gradingAction k)
      (fun {_ _} f u z => gradingAction_natural k f u z) A a
  rw [hinl]
  exact semidirectRightMulEquiv_mul_inl (gradingAction k A) t n a

/-- Base change of coefficient algebras respects `gradedArcInclusion` and `gradingAction`. -/
theorem gradedArcInclusion_natural {A B : CommAlgCat.{0} k} (f : A ⟶ B)
    (x : (HopfAlgebra.positiveLoopGroup k
      (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).obj A) :
    (gradedArcPoints k).map f ((gradedArcInclusion k).app A x) =
      (gradedArcInclusion k).app B
        ((HopfAlgebra.positiveLoopGroup k
          (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)).map f x) :=
  (ConcreteCategory.congr_hom ((gradedArcInclusion k).naturality f) x).symm

/-- Applying `B.rightCoordEquiv` to pulled-back rotation coordinates sends `t` directly to
`t ⊗ₜ 1` in `k[T] ⊗ k[N]` (Paper X l.4345–4353). -/
theorem rightCoordEquiv_apply_rotationPullback (B : GradedArcCoordinates k)
    (t : LaurentPolynomial k) :
    B.rightCoordEquiv (B.rotationPullback.hom t) = t ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k) := by
  have h := congrArg (fun φ => φ t) B.rightCoordEquiv_symm_includeLeft
  change B.rightCoordEquiv.symm (t ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) =
    B.rotationPullback.hom t at h
  rw [← h, AlgEquiv.apply_symm_apply]

/-- `B.rotationPullback.hom` is injective (section of `B.torusRestrict.hom`). -/
theorem rotationPullback_injective (B : GradedArcCoordinates k) :
    Function.Injective B.rotationPullback.hom := by
  intro t₁ t₂ h
  have hcomp := congrArg (fun φ : CommHopfAlgCat.of k (LaurentPolynomial k) ⟶
      CommHopfAlgCat.of k (LaurentPolynomial k) => φ.hom) B.torusRestrict_comp_rotationPullback
  have h1 : B.torusRestrict.hom (B.rotationPullback.hom t₁) = t₁ :=
    congrArg (fun φ => φ t₁) hcomp
  have h2 : B.torusRestrict.hom (B.rotationPullback.hom t₂) = t₂ :=
    congrArg (fun φ => φ t₂) hcomp
  rw [← h1, ← h2, h]

/-- `B.torusRestrict.hom` is surjective (retraction of `B.rotationPullback.hom`). -/
theorem torusRestrict_surjective (B : GradedArcCoordinates k) :
    Function.Surjective B.torusRestrict.hom := by
  intro t
  refine ⟨B.rotationPullback.hom t, ?_⟩
  exact congrArg (fun φ : CommHopfAlgCat.of k (LaurentPolynomial k) ⟶
    CommHopfAlgCat.of k (LaurentPolynomial k) => φ.hom t) B.torusRestrict_comp_rotationPullback

/-- **Bundled graded-arc semidirect splitting & injectivity package** for any coordinate
presentation `B : GradedArcCoordinates k` (Paper X l.3868–3888, 4345–4353, 4923–4926). -/
theorem gradedArcSemidirect_summary (B : GradedArcCoordinates k) :
    Function.Injective B.rotationPullback.hom ∧
      Function.Surjective B.torusRestrict.hom ∧
      (∀ t : LaurentPolynomial k,
        B.rightCoordEquiv (B.rotationPullback.hom t) = t ⊗ₜ[k] (1 : ArcGroup.PGL2Arc k)) ∧
      (∀ U : ModuleCat.{0} k,
        Injective (B.forgetGrading.obj (ComoduleCat.cofree k B.coordinate U))) ∧
      (∀ (V : B.Rep) (b : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶ B.forgetGrading.obj V),
        ∃ (Z : ComoduleCat.{0, 0, 0} k (rotationGroupRing k))
          (u : B.inflateRotation.obj Z ⟶ V)
          (v : vacuumScalar k (ArcGroup.PGL2Arc k) ⟶
            B.forgetGrading.obj (B.inflateRotation.obj Z)),
          b = v ≫ B.forgetGrading.map u) :=
  ⟨rotationPullback_injective B,
   torusRestrict_surjective B,
   rightCoordEquiv_apply_rotationPullback B,
   B.forgetGrading_injective_cofree,
   B.fixedFactors_aux⟩

end GradedArcSemidirectPackage

section FirstJetPoints

open DirectSum TrivSqZeroExt

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable (grade : ℕ → Submodule k A) [GradedAlgebra grade]
variable (e : A →ₐ[k] k)
variable (scalarWeightZero : ∀ a : grade 0, (a : A) = algebraMap k A (e a))

/-- The scalar (`fst`) component of `firstJetPoint` depends only on the weight-zero
projection `e (decompose grade a 0)`, completely independent of the weight-one functional. -/
theorem firstJetPoint_fst (functional : grade 1 →ₗ[k] k) (a : A) :
    (firstJetPoint grade e scalarWeightZero functional a).fst = e (decompose grade a 0) :=
  rfl

/-- The infinitesimal (`snd`) component of `firstJetPoint` extracts `functional` on the
weight-one homogeneous component of `a`. -/
theorem firstJetPoint_snd (functional : grade 1 →ₗ[k] k) (a : A) :
    (firstJetPoint grade e scalarWeightZero functional a).snd = functional (decompose grade a 1) :=
  rfl

/-- On weight-zero elements, `firstJetPoint` evaluates to the purely scalar dual number
`inl (e a)`. -/
theorem firstJetPoint_apply_weightZero (functional : grade 1 →ₗ[k] k) (a : grade 0) :
    firstJetPoint grade e scalarWeightZero functional a = inl (e a) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · change e (decompose grade (a : A) 0) = e a
    rw [decompose_coe, of_eq_same]
  · change functional (decompose grade (a : A) 1) = 0
    have h0 : decompose grade (a : A) 1 = 0 :=
      Subtype.ext (decompose_of_mem_ne grade a.property (by decide : (0 : ℕ) ≠ 1))
    rw [h0, map_zero]

/-- **Injectivity of `firstJetPoint`**: two weight-one functionals induce the same
`DualNumber k`-valued point of `A` if and only if the functionals are identical
(Paper X l.4308–4314, 4399–4405). -/
theorem firstJetPoint_injective :
    Function.Injective (firstJetPoint grade e scalarWeightZero) := by
  intro φ ψ h
  refine LinearMap.ext fun a => ?_
  have ha := congrArg (fun f => (f (a : A)).snd) h
  simpa only [firstJetPoint_apply_weightOne, snd_inr] using ha

/-- Over a field `k`, composing `firstJetPoint` with the moving-wire residue reduction
`wireResidue k` annihilates the weight-one functional and recovers the weight-zero scalar
evaluation (Paper X l.4308–4314, 4399–4405). -/
theorem wireResidue_comp_firstJetPoint {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B]
    (gr : ℕ → Submodule K B) [GradedAlgebra gr] (ev : B →ₐ[K] K)
    (h0 : ∀ a : gr 0, (a : B) = algebraMap K B (ev a))
    (functional : gr 1 →ₗ[K] K) (a : B) :
    (wireResidue K).hom (firstJetPoint gr ev h0 functional a) = ev (decompose gr a 0) :=
  rfl

/-- Mapping a `firstJetPoint` of a positively graded `GradedArcCoordinates` algebra into
`DualNumber k`-points of `gradedArcPoints k` via `B.pointsEquiv` is injective on weight-one
functionals. -/
theorem gradedArc_firstJetPoint_injective {K : Type} [Field K]
    (B : GradedArcCoordinates K)
    (gr : ℕ → Submodule K B.coordinate) [GradedAlgebra gr]
    (ev : B.coordinate →ₐ[K] K)
    (h0 : ∀ a : gr 0, (a : B.coordinate) = algebraMap K B.coordinate (ev a)) :
    Function.Injective (fun φ : gr 1 →ₗ[K] K =>
      B.pointsEquiv (CommAlgCat.of K (DualNumber K)) (firstJetPoint gr ev h0 φ)) :=
  (B.pointsEquiv (CommAlgCat.of K (DualNumber K))).injective.comp
    (firstJetPoint_injective gr ev h0)

end FirstJetPoints

section SignedCuffTranslation

open Matrix PowerSeries

variable {k : Type} [Field k]

/-- Evaluating a constant power series at the infinitesimal shade returns that constant. -/
@[simp] theorem atInfinitesimal_C (r : DualNumber k) :
    atInfinitesimal (C r) = r := by
  apply TrivSqZeroExt.ext
  · change (constantCoeff (C r)).fst = r.fst
    simp
  · change (constantCoeff (C r)).snd + (coeff 1 (C r)).fst = r.snd
    simp

/-- Evaluating `X` at the infinitesimal shade returns `DualNumber.eps`. -/
@[simp] theorem atInfinitesimal_X :
    atInfinitesimal (X : (DualNumber k)⟦X⟧) = DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · change (constantCoeff (X : (DualNumber k)⟦X⟧)).fst = 0
    simp
  · change (constantCoeff (X : (DualNumber k)⟦X⟧)).snd +
      (coeff 1 (X : (DualNumber k)⟦X⟧)).fst = 1
    simp

/-- Evaluating `X^n` for `n ≥ 2` at the infinitesimal shade gives zero. -/
theorem atInfinitesimal_X_pow_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    atInfinitesimal ((X : (DualNumber k)⟦X⟧) ^ n) = 0 := by
  rw [map_pow, atInfinitesimal_X]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, sq, DualNumber.eps_mul_eps, zero_mul]

/-- The signed core representation sends the identity arc `1` to the `2 × 2` identity matrix
for both positive (`true`) and dual (`false`) orientations. -/
theorem signedCoreCoeff_one {A R : Type} [CommRing A] [CommRing R] (read : A⟦X⟧ →+* R)
    (positive : Bool) (i j : Fin 2) :
    signedCoreCoeff read (1 : ArcGroup.constDetSubgroup A) positive i j =
      (1 : Matrix (Fin 2) (Fin 2) R) i j := by
  cases positive with
  | true =>
    change read ((1 : Matrix (Fin 2) (Fin 2) A⟦X⟧) i j) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | false =>
    rw [signedCoreCoeff, inv_one]
    change read ((1 : Matrix (Fin 2) (Fin 2) A⟦X⟧) j i) = _
    by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

/-- **Representation law for `signedCoreCoeff`**: for both positive (`true`) and dual
(`false`) core orientations, `signedCoreCoeff` is multiplicative with respect to `2 × 2`
matrix multiplication (Paper X l.3883–3889, 5089–5092). -/
theorem signedCoreCoeff_mul {A R : Type} [CommRing A] [CommRing R] (read : A⟦X⟧ →+* R)
    (g h : ArcGroup.constDetSubgroup A) (positive : Bool) (i j : Fin 2) :
    signedCoreCoeff read (g * h) positive i j =
      ∑ l : Fin 2, signedCoreCoeff read g positive i l * signedCoreCoeff read h positive l j := by
  cases positive with
  | true =>
    change read ((g.val.val * h.val.val) i j) = _
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => map_mul read _ _
  | false =>
    change read (((g * h)⁻¹).val.val j i) = _
    have hinv : ((g * h)⁻¹).val.val = (h⁻¹).val.val * (g⁻¹).val.val := by
      rw [_root_.mul_inv_rev]
      rfl
    rw [hinv, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mul_comm]
    rfl

/-- The signed tensor power matrix sends the identity arc `1` to the identity matrix on
`ι → Fin 2`. -/
theorem signedPowerCoeff_one {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι]
    (read : A⟦X⟧ →+* R) (sign : ι → Bool) (i j : ι → Fin 2) :
    signedPowerCoeff read (1 : ArcGroup.constDetSubgroup A) sign i j =
      (1 : Matrix (ι → Fin 2) (ι → Fin 2) R) i j := by
  classical
  simp only [signedPowerCoeff, signedCoreCoeff_one, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨a, ha⟩ := not_forall.mp fun same => h (funext same)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- **Tensor-power representation law for `signedPowerCoeff`**: for any finite index set `ι`
and any orientation word `sign : ι → Bool`, `signedPowerCoeff read · sign` is multiplicative
for matrix multiplication on `ι → Fin 2` (Paper X l.3863–3889, 7702–7705). -/
theorem signedPowerCoeff_mul {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι]
    [DecidableEq ι] (read : A⟦X⟧ →+* R) (g h : ArcGroup.constDetSubgroup A) (sign : ι → Bool)
    (i j : ι → Fin 2) :
    signedPowerCoeff read (g * h) sign i j =
      ∑ l : ι → Fin 2, signedPowerCoeff read g sign i l * signedPowerCoeff read h sign l j := by
  simp only [signedPowerCoeff, signedCoreCoeff_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The signed cuff tensor power viewed as a genuine `MonoidHom` from
`ArcGroup.constDetSubgroup A` into `Matrix (ι → Fin 2) (ι → Fin 2) R`. -/
def signedPowerMatrixHom {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι]
    [DecidableEq ι] (read : A⟦X⟧ →+* R) (sign : ι → Bool) :
    ArcGroup.constDetSubgroup A →* Matrix (ι → Fin 2) (ι → Fin 2) R where
  toFun g i j := signedPowerCoeff read g sign i j
  map_one' := by
    ext i j
    exact signedPowerCoeff_one read sign i j
  map_mul' g h := by
    ext i j
    exact signedPowerCoeff_mul read g h sign i j

/-- Appending signed powers commutes with dual-number residue reduction
(Paper X l.7702–7712, 7739–7745). -/
theorem signedPowerCoeff_append_reduce {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : ArcGroup.constDetSubgroup (DualNumber k))
    (sign₁ : ι → Bool) (sign₂ : κ → Bool) (i₁ j₁ : ι → Fin 2) (i₂ j₂ : κ → Fin 2) :
    (signedPowerCoeff atInfinitesimal g (Sum.elim sign₁ sign₂)
        (Sum.elim i₁ i₂) (Sum.elim j₁ j₂)).fst =
      (signedPowerCoeff constantCoeff g sign₁ i₁ j₁).fst *
        (signedPowerCoeff constantCoeff g sign₂ i₂ j₂).fst := by
  rw [signedPowerCoeff_append, TrivSqZeroExt.fst_mul, signedPowerCoeff_reduce,
    signedPowerCoeff_reduce]

/-- **Cuff translation reduction-vs-separation dichotomy**: on any nonempty signed power,
infinitesimal and ordinary shade evaluations agree after residue reduction for every arc `g`,
are strictly separated before reduction by an elementary arc acting trivially at `0`, and
every pure-shade oriented meridional core has vanishing glued port potential
(Paper X l.5089–5096, 7702–7745; Paper F l.1599–1637). -/
theorem cuffTranslation_dichotomy {ι : Type} [Fintype ι] (a : ι) (sign : ι → Bool)
    {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Invertible (2 : R)]
    (P : Gl2.Pigments R) (word : List Bool) (shade : Fin word.length → A) :
    (∀ (g : ArcGroup.constDetSubgroup (DualNumber k)) (i j : ι → Fin 2),
      (signedPowerCoeff (atInfinitesimal (k := k)) g sign i j).fst =
        (signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j).fst) ∧
    (∃ g : ArcGroup.constDetSubgroup (DualNumber k),
      (fun i j => signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j) =
          (1 : Matrix (ι → Fin 2) (ι → Fin 2) (DualNumber k)) ∧
        ∃ i j : ι → Fin 2,
          signedPowerCoeff (atInfinitesimal (k := k)) g sign i j ≠
            signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j) ∧
    PlanarStack.portPotential ((core word).toFinWeb.toFoam P A) shade shade = 0 :=
  ⟨fun g i j => signedPowerCoeff_reduce g sign i j,
   signedPowerCoeff_ne_before_reduction a sign,
   core_portPotential P word shade⟩

end SignedCuffTranslation

end GradedArcFirstJetAndCuff

/-! ## Section 5: Master unifying assembly theorems -/

section MasterAssembly

open Gl2.Tangle CyclicRecut

/-- **Master Annular Disk Homology & Curved-Bead Obstruction Certificate** unifying
Sections 1 and 3 (`ArcTrace`, `CurvedBeadMatrix`, `MixedDefectTrace`, and `CocenterPower`):
at arbitrary arity `m`, matching `r`, and port `p₀` over a field `k` with `[Invertible (2 : k)]`:
1. The `m` dot cycles in `HH₁(matchingDisk hT r)` are `k`-linearly independent and the
   connecting class `-dotCycleClass` is nonzero;
2. The weight-two cocenter `(complex hT r).Hdeg 0 2` is finite-dimensional with two-sided
   finrank sandwich `m ≤ finrank ≤ TauCeti.halfCount (2 * m) 2`;
3. At `η = 0`, `residueBeadCycle` is a curved tensor-bar cycle with unit `T_{e,p₀}`-pairing;
4. Over `ArtinTrunc k N` (`N ≥ 2`, `s < N`) and over `wireDual k`, neither the `2 × 2`
   one-port bead family nor the `2^m × 2^m` full bead family admits a curved cycle lifting
   any residue cycle with unit `T_{e,p₀}`-pairing. -/
theorem master_curvedBead_cocenter_hh1_certificate
    {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Invertible (2 : k)]
    [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    {m N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    (r : Matching m) (p₀ : Fin (2 * m)) (e : Matching.Evens m) :
    LinearIndependent k (fun u : Matching.Evens m => dotCycleClass hT r r u) ∧
    (-dotCycleClass hT r r e ≠ 0) ∧
    Module.Finite k ((complex hT r).Hdeg 0 2) ∧
    m ≤ Module.finrank k ((complex hT r).Hdeg 0 2) ∧
    Module.finrank k ((complex hT r).Hdeg 0 2) ≤ TauCeti.halfCount (2 * m) 2 ∧
    (dTot (onePortBeadFamily (A := k) hT r p₀ 0) (residueBeadCycle (hT := hT) r r p₀) ∈
        curvedRelations (onePortBeadFamily (A := k) hT r p₀ 0) ∧
      IsUnit (portCocycle (onePortBeadFamily (A := k) hT r p₀ 0) (r.evenFoot p₀) p₀
        (residueBeadCycle (hT := hT) r r p₀))) ∧
    (∀ z : CurvedChains (onePortBeadFamily (A := ArtinTrunc k N) hT r p₀ ((artinGen k N) ^ s)),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit (artinAug k N (by omega) (portCocycle _ e p₀ z))) ∧
    (∀ z : CurvedChains (fullBeadFamily (A := (ExoticS4.Annular.wireDual k : Type)) hT r
        (onePortWeight p₀ (TrivSqZeroExt.inr (1 : k)))),
      dTot _ z ∈ curvedRelations _ →
      ¬ IsUnit ((ExoticS4.Annular.wireResidue k).hom (portCocycle _ e p₀ z))) := by
  let pkg : CurvedBeadObstructionPackage hT r p₀ := ⟨r⟩
  obtain ⟨hfin, hlow, hhigh⟩ := weightTwo_cocenter_sandwich hT r
  obtain ⟨hArtin1, _, hConn⟩ := pkg.allOrder_artin_and_hh1_obstruction hN hs e
  obtain ⟨_, hWireFull⟩ := pkg.wireDual_obstruction e
  exact ⟨dotCycleClass_linearIndependent hT r r, hConn, hfin, hlow, hhigh,
    pkg.residueBeadCycle_valid, hArtin1, hWireFull⟩

open DGCat Strict Strict.NormalizedAdjunction EndpointBar in
/-- **Master Marked Wire Cut, Derived Residue Base-Change & Band-Mate Certificate**
unifying Section 2 (`MarkedWireCut`, `MarkedWireBaseChange`, `MarkedTurnEnd`, and
`BandMateHomotopy`): simultaneously certifies:
1. Quasi-isomorphism of `E.readHom`, `E.vacuumHom`, and vacuum unit preservation;
2. Derived base-change quasi-isomorphism and 2-out-of-3 transfer on `MarkedCutResiduePackage`;
3. Three-way equivalence of completed normalized-end classes (`kernelCycle`), pointwise
   representer tests, and global Hom-level cohomology agreement / quasi-isomorphism. -/
theorem master_markedCut_bandMate_certificate
    {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
    {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T} {C : S.ProductCollar}
    (E : MarkedExcision F C) (Pkg : MarkedCutResiduePackage E)
    {s t : F.Link} {p q : E.bands.Conf}
    {a : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
    {a' : S.PieceTangle .neg (E.profile q)} {b' : S.PieceTangle .pos (E.profile q)}
    (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile q) a' b')
    {C₀ D₀ : DGCat k} {F₀ : DGFunctor C₀ D₀} {U V : DGFunctor D₀ C₀}
    (P : Bimodule.Hom ((Bimodule.diagonal C₀).restrictTarget U)
      ((Bimodule.diagonal C₀).restrictTarget V))
    (linear : D₀.IsLinear) (R : QTransferData U V)
    (A₀ : NormalizedAdjunction F₀ U) (B₀ : NormalizedAdjunction F₀ V) :
    (E.readHom hs ht).QuasiIso ∧
    E.vacuumHom.QuasiIso ∧
    (E.vacuumHom.f (E.bands.relTensorUnit E.negative E.positive E.vacuum) = F.C.id F.vacObj) ∧
    (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso Pkg.extendedCut ∧
    (((DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
        (DGCat.CutBaseChange.residueAug
          (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)) Pkg.diskResidue)) →
      ((DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso
        (DGCat.CutBaseChange.residueAug
          (DGCat.dualNumbersReduce (DGCat.ofAlgebra (k := k) k)) Pkg.faceResidue)) →
      (DGCat.ofAlgebra (k := k) k).rightModuleQuasiIso Pkg.reduced) ∧
    ((normalizedTower U V linear).classOf (kernelCycle P linear) =
      (normalizedTower U V linear).classOf (kernelCycle (A₀.changeBand B₀) linear) →
      ∀ (x : C₀.Obj) (d : D₀.Obj), (P.app x d).QuasiIso) :=
  ⟨E.readHom_quasiIso hs ht,
   E.vacuumHom_quasiIso,
   E.vacuumHom_unit,
   Pkg.extendedCut_quasiIso,
   fun hd hf => Pkg.reduced_quasiIso_of_aug_quasiIso hd hf,
   fun heq x d => quasiIso_of_kernelCycle_class_eq P linear R A₀ B₀ heq x d⟩

set_option backward.isDefEq.respectTransparency true in
/-- **Master Graded-Arc, First-Jet, Cuff-Translation & Cyclic-Recut Certificate** unifying
Sections 3 and 4 (`CyclicRecut`, `GradedArc`, `GradedArcSemidirect`, `FirstJetPoint`, and
`CuffTranslation`): simultaneously certifies:
1. Semidirect right-translation splitting, injective preservation under `forgetGrading`, and
   fixed-vector factorization for any `B : GradedArcCoordinates k`;
2. Injectivity and higher-weight vanishing of `firstJetPoint` on any positively graded
   coordinate algebra;
3. Multiplicativity, residue agreement, and pre-reduction separation of `signedPowerCoeff`
   together with vanishing of `core_portPotential`;
4. Involution and conjugate-naturality of the two-piece cyclic foam recut `CyclicRecut.rotate`
   together with oriented winding invariance under recutting. -/
theorem master_gradedArc_cuff_recut_certificate
    {k R A B E F ι : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    [Fintype ι] [DecidableEq ι]
    (coord : GradedArcCoordinates k)
    (gr : ℕ → Submodule k coord.coordinate) [GradedAlgebra gr]
    (ev : coord.coordinate →ₐ[k] k)
    (h0 : ∀ a : gr 0, (a : coord.coordinate) = algebraMap k coord.coordinate (ev a))
    (a₀ : ι) (sign : ι → Bool)
    (P : Gl2.Pigments R) (word : List Bool) (shade : Fin word.length → k)
    (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A))
    (W₁ : Web (A ⊕ B) E) (W₂ : Web (B ⊕ A) F) :
    (Function.Injective coord.rotationPullback.hom ∧
      Function.Surjective coord.torusRestrict.hom ∧
      ∀ U : ModuleCat.{0} k,
        Injective (coord.forgetGrading.obj (ComoduleCat.cofree k coord.coordinate U))) ∧
    (Function.Injective (fun φ : gr 1 →ₗ[k] k =>
        coord.pointsEquiv (CommAlgCat.of k (DualNumber k)) (firstJetPoint gr ev h0 φ)) ∧
      ∀ (φ : gr 1 →ₗ[k] k) {n : ℕ}, 1 < n → ∀ x : gr n,
        firstJetPoint gr ev h0 φ x = 0) ∧
    ((∀ g h : ArcGroup.constDetSubgroup (DualNumber k),
        signedPowerMatrixHom (atInfinitesimal (k := k)) sign (g * h) =
          signedPowerMatrixHom (atInfinitesimal (k := k)) sign g *
            signedPowerMatrixHom (atInfinitesimal (k := k)) sign h) ∧
      (∀ (g : ArcGroup.constDetSubgroup (DualNumber k)) (i j : ι → Fin 2),
        (signedPowerCoeff (atInfinitesimal (k := k)) g sign i j).fst =
          (signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j).fst) ∧
      (∃ g : ArcGroup.constDetSubgroup (DualNumber k),
        (fun i j => signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j) =
            (1 : Matrix (ι → Fin 2) (ι → Fin 2) (DualNumber k)) ∧
          ∃ i j : ι → Fin 2,
            signedPowerCoeff (atInfinitesimal (k := k)) g sign i j ≠
              signedPowerCoeff (PowerSeries.constantCoeff (R := DualNumber k)) g sign i j) ∧
      PlanarStack.portPotential ((core word).toFinWeb.toFoam P k) shade shade = 0) ∧
    ((rotate X Y).hom ≫ (rotate Y X).hom = 𝟙 (CyclicRecut.obj X Y) ∧
      ∀ (n : ℕ) (p : E ⊕ F),
        (((CyclicRecut.web W₁ W₂).next : E ⊕ F → E ⊕ F)^[n]) p = p →
        ∀ direction : Bool,
          (if direction then 1 else -1 : ℤ) *
              crossingSum (CyclicRecut.web W₁ W₂).next (crossingA W₁ W₂) n p =
            (if direction then 1 else -1 : ℤ) *
              crossingSum (CyclicRecut.web W₂ W₁).next (crossingA W₂ W₁) n (sumComm E F p)) := by
  obtain ⟨hinj, hsurj, _, hcofr, _⟩ := gradedArcSemidirect_summary coord
  obtain ⟨hred, hsep, hpot⟩ := cuffTranslation_dichotomy (k := k) a₀ sign P word shade
  exact ⟨⟨hinj, hsurj, hcofr⟩,
    ⟨gradedArc_firstJetPoint_injective coord gr ev h0,
      fun φ _ hn x => firstJetPoint_apply_higherWeight gr ev h0 φ hn x⟩,
    ⟨fun g h => map_mul (signedPowerMatrixHom (atInfinitesimal (k := k)) sign) g h,
      hred, hsep, hpot⟩,
    ⟨rotate_involution X Y,
      fun n p hcl dir => winding_rotate W₁ W₂ n p hcl dir⟩⟩

end MasterAssembly

end ExoticS4.Annular.CurvedBeadArcTraceAssembly
