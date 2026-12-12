module

public import ExoticS4.Lib.Annular.MixedDefectTrace
public import ExoticS4.Lib.Annular.RadialWire

/-!
# Curved one-port non-lifting along moving-wire jets

This file wires the curved cyclic bar homotopy and one-port non-lifting obstruction of
`MixedDefectTrace.lean` (paper X, Lemma 7.4, lines 4355–4470 and 4755–4794) to
`HeartReconstruction`, `RadialWireComparison`, and `DetectsWireJet` / `ArcGroup.Jg`:

1. **Residue reduction on curved cyclic bar chains**: base change `reduceChains` along an
   augmentation `aug : A →ₐ[k] k` intertwines `portCocycle` with `aug` and preserves the explicit
   residue bead cycle `E_{00}[] - E_{10}[X_{p₀} E_{00}]` (matching the bare identity `[1_a[]]`).
2. **First-order dual-number jets (`wireDual k`)**: the displacements extracted from
   `HeartReconstruction.upperJet` (equal to the fiber matrix entry of `upperJet_eval`) and
   `RadialWireComparison.reflection` (`lowerWireJet`) obstruct curved lifting of `[1_a[]]` and
   `residueBeadCycle`.
3. **All-order Artin root jets (`ArtinTrunc k N = k[X]/(X^N)`)**: for every `N ≥ 2` and
   `1 ≤ s < N`, `artinUpperWireJet k N s` and its affine-Weyl reflection `artinLowerWireJet`
   reduce to `1` modulo `(X)`, realize `X^s` under `HeartReconstruction.nu_eval`, and trigger
   `onePort_nonlifting_artin` on `[1_a[]]` and `residueBeadCycle`.
4. **Obstruction criteria**: `DetectsWireJet` and `DetectsArtinWireJet` obstruct curved lifting
   of every residue cycle with unit `T_{e,p₀}`-pairing and of `residueBeadCycle`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ExoticS4.Gl2.Annular

open CategoryTheory Matrix ExoticS4.Annular

/-! ### Part 1: Residue reduction on curved cyclic bar chains and bare identity comparison -/

section ResidueReduction

variable {R k A : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R} {hT : Transcendental k P.teeVal}

/-- Base change of scalar-extended `Arc₀` morphisms along an augmentation `aug : A →ₐ[k] k`. -/
def reduceHomExt {O : Type} [Fintype O] (aug : A →ₐ[k] k) (a b : Arc P k O) :
    HomExt A a b →ₗ[k] HomExt k a b :=
  TensorProduct.map aug.toLinearMap LinearMap.id

@[simp] theorem reduceHomExt_tmul {O : Type} [Fintype O] (aug : A →ₐ[k] k)
    {a b : Arc P k O} (c : A)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :
    reduceHomExt aug a b (c ⊗ₜ[k] f) = aug c ⊗ₜ[k] f := rfl

private theorem reduceHomExt_compExt {O : Type} [Fintype O] (aug : A →ₐ[k] k)
    {a b c : Arc P k O} (f : HomExt A a b) (g : HomExt A b c) :
    reduceHomExt aug a c (compExt a b c f g) =
      compExt a b c (reduceHomExt aug a b f) (reduceHomExt aug b c g) := by
  induction f using TensorProduct.inductionOn with
  | tmul r₁ f₀ =>
    induction g using TensorProduct.inductionOn with
    | tmul r₂ g₀ => simp [compExt_tmul, map_mul]
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

private theorem aug_arcTraceExt {O : Type} [Fintype O] (aug : A →ₐ[k] k) (e : O) (a : Arc P k O)
    (x : HomExt A a a) :
    aug (arcTraceExt hT e a x) = arcTraceExt hT e a (reduceHomExt aug a a x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c f => simp [arcTraceExt_tmul, map_mul]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Entrywise reduction of a graded bead matrix along `aug : A →ₐ[k] k`. -/
def reduceMat {O ι : Type} [Fintype O] (aug : A →ₐ[k] k) {a b : Arc P k O}
    (M : BeadMat A ι a b) : BeadMat k ι a b :=
  fun i j => reduceHomExt aug a b (M i j)

private theorem reduceMat_matComp {O ι : Type} [Fintype O] [Fintype ι] (aug : A →ₐ[k] k)
    {a b c : Arc P k O} (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    reduceMat aug (matComp g f) = matComp (reduceMat aug g) (reduceMat aug f) := by
  ext i j; simp [reduceMat, matComp, map_sum, reduceHomExt_compExt]

private theorem reduceMat_matDiag {O ι : Type} [Fintype O] [DecidableEq ι] (aug : A →ₐ[k] k)
    {a : Arc P k O} (x : HomExt A a a) :
    reduceMat (ι := ι) aug (matDiag x) = matDiag (reduceHomExt aug a a x) := by
  ext i j; by_cases h : i = j <;> simp [reduceMat, matDiag, h]

private theorem aug_supertrace {O ι : Type} [Fintype O] [Fintype ι] (aug : A →ₐ[k] k)
    (par : ι → Bool) (e : O) (a : Arc P k O) (M : BeadMat A ι a a) :
    aug (supertrace hT par e a M) = supertrace hT par e a (reduceMat aug M) := by
  simp only [supertrace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases par i <;> simp [paritySign, reduceMat, aug_arcTraceExt]

variable {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem homogMat_ext {w₀ : Fin (2 * m) → k}
    {F₀ : CurvedBeadFamily (A := k) hT r w₀ ι} {a b : Matching m}
    {f g : HomogMat F₀ a b} (hp : f.parity = g.parity) (hv : f.val = g.val) : f = g := by
  cases f; cases g; simp only at hp hv; subst hp; subst hv; rfl

/-- Parity agreement between one-port bead families over `A` and over `k`. -/
theorem onePortBeadFamily_par_eq (p₀ : Fin (2 * m)) (η : A) (η₀ : k) :
    (onePortBeadFamily (A := A) hT r p₀ η).par = (onePortBeadFamily (A := k) hT r p₀ η₀).par :=
  rfl

section ChainReduction

variable {w : Fin (2 * m) → A} {w₀ : Fin (2 * m) → k}
  {F : CurvedBeadFamily hT r w ι} {F₀ : CurvedBeadFamily (A := k) hT r w₀ ι}

/-- Reduction of a homogeneous curved bead matrix along `aug : A →ₐ[k] k`. -/
def reduceHomogMat (aug : A →ₐ[k] k) (hpar : F.par = F₀.par) {a b : Matching m}
    (f : HomogMat F a b) : HomogMat F₀ a b where
  parity := f.parity
  val := reduceMat aug f.val
  homog i j hij := by simp only [reduceMat]; rw [← hpar] at hij; rw [f.homog i j hij, map_zero]

/-- Reduction of a composable curved bar path along `aug : A →ₐ[k] k`. -/
def reducePath (aug : A →ₐ[k] k) (hpar : F.par = F₀.par) :
    {a b : Matching m} → CurvedPath F a b → CurvedPath F₀ a b
  | _, _, .nil a => .nil a
  | _, _, .cons g p => .cons (reduceHomogMat aug hpar g) (reducePath aug hpar p)

/-- Reduction of a curved cyclic bar word along `aug : A →ₐ[k] k`. -/
def reduceWord (aug : A →ₐ[k] k) (hpar : F.par = F₀.par) (w₁ : CurvedWord F) : CurvedWord F₀ :=
  ⟨w₁.src, w₁.tgt, reduceHomogMat aug hpar w₁.coeff, reducePath aug hpar w₁.path⟩

/-- `k`-linear reduction map on curved cyclic bar chains along `aug : A →ₐ[k] k`. -/
def reduceChains (aug : A →ₐ[k] k) (hpar : F.par = F₀.par) : CurvedChains F →ₗ[k] CurvedChains F₀ :=
  (Finsupp.lmapDomain k k (reduceWord aug hpar)).comp
    (Finsupp.mapRange.linearMap aug.toLinearMap)

@[simp] theorem reduceChains_single (aug : A →ₐ[k] k) (hpar : F.par = F₀.par)
    (w₁ : CurvedWord F) (c : A) :
    reduceChains aug hpar (Finsupp.single w₁ c) =
      Finsupp.single (reduceWord aug hpar w₁) (aug c) := by simp [reduceChains]

/-- Coefficient reduction intertwines the port cocycle `T_{e,p}` with `aug`. -/
theorem aug_portCocycle_eq_portCocycle_reduceChains (aug : A →ₐ[k] k) (hpar : F.par = F₀.par)
    (e : Matching.Evens m) (p : Fin (2 * m)) (z : CurvedChains F) :
    aug (portCocycle F e p z) = portCocycle F₀ e p (reduceChains aug hpar z) := by
  refine Finsupp.induction_linear z (by simp)
    (fun z₁ z₂ h₁ h₂ => by simp only [map_add, h₁, h₂]) ?_
  intro w₁ c
  rw [portCocycle_single, reduceChains_single, portCocycle_single, map_mul]
  congr 1
  rcases w₁ with ⟨a, b, f, path⟩
  cases path with
  | nil =>
    simp only [reduceWord, reducePath, portCocycleWordVal]
    rw [aug_supertrace, hpar, reduceMat_matComp, reduceMat_matDiag]
    congr 1
    have hdot : reduceHomExt aug _ _
        ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p) =
        (portSign p • (1 : k)) ⊗ₜ[k] portDot (P := P) (k := k) r a p := by
      simp [reduceHomExt_tmul]
    rw [hdot]; rfl
  | cons _ _ => simp [reduceWord, reducePath, portCocycleWordVal]

end ChainReduction

/-- Reduction of one-port curved bead chains over `A` to residue one-port bead chains over `k`. -/
def onePortReduce (aug : A →ₐ[k] k) (p₀ : Fin (2 * m)) (η : A) :
    CurvedChains (onePortBeadFamily (A := A) hT r p₀ η) →ₗ[k]
      CurvedChains (onePortBeadFamily (A := k) hT r p₀ 0) :=
  reduceChains aug (onePortBeadFamily_par_eq (A := A) (hT := hT) (r := r) p₀ η 0)

/-- Two residue curved cyclic bar chains represent the same homology class modulo `dTot` and
`curvedRelations`. -/
def CurvedHomologous {w₀ : Fin (2 * m) → k}
    (F₀ : CurvedBeadFamily (A := k) hT r w₀ ι) (z₁ z₂ : CurvedChains F₀) : Prop :=
  ∃ u : CurvedChains F₀, z₁ - z₂ - dTot F₀ u ∈ curvedRelations F₀

theorem curvedHomologous_refl {w₀ : Fin (2 * m) → k}
    (F₀ : CurvedBeadFamily (A := k) hT r w₀ ι) (z : CurvedChains F₀) :
    CurvedHomologous F₀ z z := ⟨0, by simp⟩

/-- Homologous residue curved cyclic bar chains have identical `T_{e,p}`-pairings. -/
theorem portCocycle_eq_of_curvedHomologous {w₀ : Fin (2 * m) → k}
    {F₀ : CurvedBeadFamily (A := k) hT r w₀ ι} {z₁ z₂ : CurvedChains F₀}
    (h : CurvedHomologous F₀ z₁ z₂) (e : Matching.Evens m) (p : Fin (2 * m)) :
    portCocycle F₀ e p z₁ = portCocycle F₀ e p z₂ := by
  rcases h with ⟨u, hu⟩
  have h0 := portCocycle_eq_zero_of_mem_curvedRelations F₀ e p hu
  rw [map_sub, map_sub, portCocycle_dTot, sub_zero, sub_eq_zero] at h0
  exact h0

/-- A curved chain `z` in `onePortBeadFamily` lifts the residue bead cycle
`E_{00}[] - E_{10}[X_{p₀} E_{00}]` up to homology along `aug`. -/
def LiftsResidueBeadCycle (aug : A →ₐ[k] k) (a : Matching m) (p₀ : Fin (2 * m)) {η : A}
    (z : CurvedChains (onePortBeadFamily (A := A) hT r p₀ η)) : Prop :=
  CurvedHomologous (onePortBeadFamily (A := k) hT r p₀ 0)
    (onePortReduce (hT := hT) aug p₀ η z) (residueBeadCycle (A := k) (hT := hT) r a p₀)

/-- Reduction of the zero-displacement residue bead cycle over `A` recovers the residue bead
cycle over `k`. -/
theorem onePortReduce_residueBeadCycle (aug : A →ₐ[k] k) (a : Matching m) (p₀ : Fin (2 * m)) :
    onePortReduce (hT := hT) (r := r) aug p₀ 0 (residueBeadCycle (A := A) (hT := hT) r a p₀) =
      residueBeadCycle (A := k) (hT := hT) r a p₀ := by
  let hpar := onePortBeadFamily_par_eq (A := A) (hT := hT) (r := r) p₀ 0 0
  have he : reduceHomogMat aug hpar (beadEvenProj (A := A) (hT := hT) r a p₀) =
      beadEvenProj (A := k) (hT := hT) r a p₀ :=
    homogMat_ext rfl (by ext i j; cases i <;> cases j <;> simp [reduceHomogMat, reduceMat,
      beadEvenProj, idExt])
  have hl : reduceHomogMat aug hpar (beadLowerUnit (A := A) (hT := hT) r a p₀) =
      beadLowerUnit (A := k) (hT := hT) r a p₀ :=
    homogMat_ext rfl (by ext i j; cases i <;> cases j <;> simp [reduceHomogMat, reduceMat,
      beadLowerUnit, idExt])
  have hd : reduceHomogMat aug hpar (beadEvenDot (A := A) (hT := hT) r a p₀) =
      beadEvenDot (A := k) (hT := hT) r a p₀ :=
    homogMat_ext rfl (by ext i j; cases i <;> cases j <;> simp [reduceHomogMat, reduceMat,
      beadEvenDot, portDotExt])
  rw [onePortReduce, residueBeadCycle, residueBeadCycle, map_sub, reduceChains_single,
    reduceChains_single, map_one]
  simp only [reduceWord, reducePath, he, hl, hd]

/-- The uncurved rank-1 bare matching family over `k` at zero port weights (`ι = Unit`). -/
def bareMatchingFamily (hT : Transcendental k P.teeVal) (r : Matching m) :
    CurvedBeadFamily (A := k) hT r (fun _ => (0 : k)) Unit where
  par _ := false
  diff _ := 0
  diff_odd _ _ _ _ := rfl
  diff_sq a := by ext i j; rw [portPotential_eq_zero_of_const]; simp [matComp, matDiag]

/-- The even identity endomorphism `1_a` in `bareMatchingFamily`. -/
def bareIdentityMat (r a : Matching m) :
    HomogMat (bareMatchingFamily (P := P) (k := k) hT r) a a where
  parity := false
  val _ _ := idExt (Matching.toArc P k r a)
  homog _ _ hij := (hij rfl).elim

/-- The length-zero bare identity cycle `[1_a[]]` in `bareMatchingFamily`. -/
def bareIdentityCycle (r a : Matching m) :
    CurvedChains (bareMatchingFamily (P := P) (k := k) hT r) :=
  Finsupp.single ⟨a, a, bareIdentityMat (hT := hT) r a, .nil a⟩ 1

theorem bareIdentityCycle_dTot_mem_curvedRelations (a : Matching m) :
    dTot (bareMatchingFamily (P := P) (k := k) hT r) (bareIdentityCycle (hT := hT) r a) ∈
      curvedRelations (bareMatchingFamily (P := P) (k := k) hT r) := by
  simp only [bareIdentityCycle, dTot_single, one_smul, dIntWord, dIntPath, bWord,
    CurvedPath.length, Nat.not_odd_zero, decide_false, paritySign_false, map_zero,
    paritySign_zero, add_zero]
  refine single_coeff_zero_mem_curvedRelations _ _ ?_ _
  ext i j; simp [HomogMat.dInt, bareMatchingFamily, paritySign]

/-- The bare identity cycle `[1_a[]]` pairs under `T_{e,p₀}` (`e = a.evenFoot p₀`) to
`portSign p₀ = ±1`, matching `residueBeadCycle`. -/
theorem portCocycle_bareIdentityCycle (a : Matching m) (p₀ : Fin (2 * m)) :
    portCocycle (bareMatchingFamily (P := P) (k := k) hT r) (a.evenFoot p₀) p₀
        (bareIdentityCycle (hT := hT) r a) = (portSign p₀ : k) := by
  rw [bareIdentityCycle, portCocycle_single, one_mul]
  change supertrace hT (fun _ : Unit => false) (a.evenFoot p₀) (Matching.toArc P k r a)
      (matComp (matDiag ((portSign p₀ • (1 : k)) ⊗ₜ[k] portDot (P := P) (k := k) r a p₀))
        (bareIdentityMat (hT := hT) r a).val) = (portSign p₀ : k)
  rw [matComp_matDiag_left]; simp [supertrace, bareIdentityMat, portDot, zsmul_eq_mul]

theorem portCocycle_residueBeadCycle_eq_bareIdentity (a : Matching m) (p₀ : Fin (2 * m)) :
    portCocycle (onePortBeadFamily (A := k) hT r p₀ 0) (a.evenFoot p₀) p₀
        (residueBeadCycle (A := k) (hT := hT) r a p₀) =
      portCocycle (bareMatchingFamily (P := P) (k := k) hT r) (a.evenFoot p₀) p₀
        (bareIdentityCycle (hT := hT) r a) := by
  rw [portCocycle_residueBeadCycle, portCocycle_bareIdentityCycle]

theorem isUnit_portCocycle_bareIdentityCycle (a : Matching m) (p₀ : Fin (2 * m)) :
    IsUnit (portCocycle (bareMatchingFamily (P := P) (k := k) hT r) (a.evenFoot p₀) p₀
      (bareIdentityCycle (hT := hT) r a)) := by
  rw [portCocycle_bareIdentityCycle]; exact portSign_isUnit p₀

/-- The reduced `T_{e,p₀}`-pairing of `z` agrees with that of the bare identity `[1_a[]]`. -/
def MatchesBareIdentityPairing (aug : A →ₐ[k] k) (a : Matching m) (p₀ : Fin (2 * m))
    {w : Fin (2 * m) → A} {F : CurvedBeadFamily hT r w ι} (z : CurvedChains F) : Prop :=
  aug (portCocycle F (a.evenFoot p₀) p₀ z) =
    portCocycle (bareMatchingFamily (P := P) (k := k) hT r) (a.evenFoot p₀) p₀
      (bareIdentityCycle (hT := hT) r a)

/-- No curved cycle in `onePortBeadFamily` at nonzero displacement `η` lifts `residueBeadCycle`
(even up to homology). -/
theorem onePort_no_lift_of_residueBeadCycle_homologous [Invertible (2 : A)]
    (aug : A →ₐ[k] k) (hI : ∀ x : A, aug x = 0 → IsNilpotent x)
    (a : Matching m) (p₀ : Fin (2 * m)) {η : A} (hη : η ≠ 0)
    (z : CurvedChains (onePortBeadFamily hT r p₀ η)) (hz : dTot _ z ∈ curvedRelations _)
    (hlift : LiftsResidueBeadCycle (hT := hT) aug a p₀ z) : False := by
  refine onePort_no_cycle_of_aug_unit (hT := hT) aug hI p₀ hη
    (onePortBeadFamily hT r p₀ η) (a.evenFoot p₀) z hz ?_
  rw [aug_portCocycle_eq_portCocycle_reduceChains aug
      (onePortBeadFamily_par_eq (A := A) (hT := hT) (r := r) p₀ η 0)]
  change IsUnit (portCocycle _ (a.evenFoot p₀) p₀ (onePortReduce (hT := hT) aug p₀ η z))
  rw [portCocycle_eq_of_curvedHomologous hlift]
  exact isUnit_portCocycle_residueBeadCycle (hT := hT) r a p₀

/-- **Exact vanishing criterion**: over an augmented `k`-algebra with nilpotent augmentation
ideal and `[Invertible (2 : A)]`, a one-port displacement `η` admits a curved cyclic bar lift
of `residueBeadCycle` if and only if `η = 0`. -/
theorem onePort_lift_residueBeadCycle_iff_eq_zero [Invertible (2 : A)]
    (aug : A →ₐ[k] k) (hI : ∀ x : A, aug x = 0 → IsNilpotent x)
    (a : Matching m) (p₀ : Fin (2 * m)) (η : A) :
    η = 0 ↔ ∃ z : CurvedChains (onePortBeadFamily hT r p₀ η),
      dTot _ z ∈ curvedRelations _ ∧
      onePortReduce (hT := hT) aug p₀ η z = residueBeadCycle (A := k) (hT := hT) r a p₀ := by
  constructor
  · rintro rfl
    exact ⟨residueBeadCycle (A := A) (hT := hT) r a p₀,
      residueBeadCycle_dTot_mem_curvedRelations (hT := hT) r a p₀,
      onePortReduce_residueBeadCycle (hT := hT) aug a p₀⟩
  · rintro ⟨z, hz, hlift⟩
    by_contra hη
    exact onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) aug hI a p₀ hη z hz
      (by rw [LiftsResidueBeadCycle, hlift]; exact curvedHomologous_refl _ _)

/-- Packaged one-port non-lifting obstruction for displacement `η` over `(A, aug)`: no curved
cycle in any curved bead family has unit reduced `T_{e,p₀}`-pairing (in particular none matches
`[1_a[]]`), and no cycle in `onePortBeadFamily` lifts `residueBeadCycle` up to homology. -/
def ObstructsOnePortLift (hT : Transcendental k P.teeVal) (aug : A →ₐ[k] k) (η : A) : Prop :=
  (∀ {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι] (p₀ : Fin (2 * m))
    (F : CurvedBeadFamily (A := A) hT r (onePortWeight p₀ η) ι)
    (e : Matching.Evens m) (z : CurvedChains F),
    dTot F z ∈ curvedRelations F → ¬ IsUnit (aug (portCocycle F e p₀ z))) ∧
  (∀ {m : ℕ} {r : Matching m} (a : Matching m) (p₀ : Fin (2 * m))
    (z : CurvedChains (onePortBeadFamily (A := A) hT r p₀ η)),
    dTot _ z ∈ curvedRelations _ → ¬ LiftsResidueBeadCycle (hT := hT) aug a p₀ z)

theorem obstructsOnePortLift_of_ne_zero [Invertible (2 : A)]
    (aug : A →ₐ[k] k) (hI : ∀ x : A, aug x = 0 → IsNilpotent x) {η : A} (hη : η ≠ 0) :
    ObstructsOnePortLift hT aug η :=
  ⟨fun p₀ F e z hz hu => onePort_no_cycle_of_aug_unit (hT := hT) aug hI p₀ hη F e z hz hu,
   fun a p₀ z hz hlift =>
     onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) aug hI a p₀ hη z hz hlift⟩

theorem ObstructsOnePortLift.no_bareIdentity {aug : A →ₐ[k] k} {η : A}
    (h : ObstructsOnePortLift hT aug η) {m : ℕ} {r : Matching m}
    {ι : Type} [Fintype ι] [DecidableEq ι] (a : Matching m) (p₀ : Fin (2 * m))
    (F : CurvedBeadFamily (A := A) hT r (onePortWeight p₀ η) ι)
    (z : CurvedChains F) (hz : dTot F z ∈ curvedRelations F)
    (hpair : MatchesBareIdentityPairing (hT := hT) aug a p₀ z) : False :=
  h.1 p₀ F (a.evenFoot p₀) z hz (hpair ▸ isUnit_portCocycle_bareIdentityCycle (hT := hT) a p₀)

end ResidueReduction

/-! ### Part 2: First-order displacements from `HeartReconstruction` and `RadialWireComparison` -/

section DualNumberDisplacements

variable {k : Type} [Field k] {C : DGCat k} {one positive : C.Obj}
  {H : AugmentedHeart C one positive}

/-- The order-two lower-left wire coefficient of `lowerWireJet k c` is `c ε` (X l.4755–4794). -/
theorem lowerWireJet_coeff (k : Type) [Field k] (c : kˣ) :
    PowerSeries.coeff 2 ((lowerWireJet k c).val.val 1 0) = TrivSqZeroExt.inr (c : k) := by
  simp [lowerWireJet, wireRoot, Matrix.transvection]

/-- First-order upper displacement extracted from `HeartReconstruction.upperJet` (X l.4355–4405). -/
def upperJetDisplacement (W : HeartReconstruction H) : DualNumber k :=
  PowerSeries.coeff 1 ((W.nu.hom.app (wireDual k) W.upperJet).val.val 0 1)

theorem upperJetDisplacement_eq (W : HeartReconstruction H) :
    upperJetDisplacement W = TrivSqZeroExt.inr (1 : k) := by
  rw [upperJetDisplacement, W.upperJet_read]; exact upperWireJet_coeff k

/-- `upperJetDisplacement W` equals the off-diagonal fiber action matrix entry of
`HeartReconstruction.upperJet_eval` (paper X, lines 4355–4366). -/
theorem upperJetDisplacement_eq_fiberEntry (W : HeartReconstruction H) :
    upperJetDisplacement W =
      (W.wireBasis 1 |>.baseChange (wireDual k)).repr
        (H.actOn (wireDual k) (W.act (wireDual k) W.upperJet) (W.wire 1)
          ((W.wireBasis 1 |>.baseChange (wireDual k)) (1, 0))) (0, 1) := by
  rw [upperJetDisplacement_eq, W.upperJet_eval]

theorem upperJetDisplacement_ne_zero (W : HeartReconstruction H) :
    upperJetDisplacement W ≠ 0 := by
  rw [upperJetDisplacement_eq]; exact fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

/-- Reflected lower displacement extracted from `RadialWireComparison.reflection` on
`RadialWireComparison.upperFlagJet W` (paper X, lines 4755–4794). -/
def reflectedJetDisplacement {W : HeartReconstruction H} (R : RadialWireComparison W) :
    DualNumber k :=
  PowerSeries.coeff 2
    ((W.nu.hom.app (wireDual k)
      (R.reflection (wireDual k) (RadialWireComparison.upperFlagJet W)).val).val.val 1 0)

theorem reflectedJetDisplacement_eq {W : HeartReconstruction H} (R : RadialWireComparison W) :
    reflectedJetDisplacement R = TrivSqZeroExt.inr (R.weylConst : k) := by
  rw [reflectedJetDisplacement, R.reflectedUpperJet_read]; exact lowerWireJet_coeff k R.weylConst

theorem reflectedJetDisplacement_ne_zero {W : HeartReconstruction H} (R : RadialWireComparison W) :
    reflectedJetDisplacement R ≠ 0 := by
  rw [reflectedJetDisplacement_eq]
  exact fun h => R.weylConst.ne_zero (congrArg TrivSqZeroExt.snd h)

end DualNumberDisplacements

section DualNumberWireJets

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Invertible (2 : k)]
  [Algebra k R] {P : Pigments R} {hT : Transcendental k P.teeVal}
  {C : DGCat k} {one positive : C.Obj} {H : AugmentedHeart C one positive}

/-- One-port non-lifting over `wireDual k` for any unit-scaled dual displacement `c ε`. -/
theorem onePort_nonlifting_wireDual_unit {m : ℕ} {r : Matching m}
    {ι : Type} [Fintype ι] [DecidableEq ι] (p₀ : Fin (2 * m)) (c : kˣ)
    (F : CurvedBeadFamily (A := (wireDual k : Type)) hT r
      (onePortWeight p₀ (TrivSqZeroExt.inr (c : k))) ι)
    (e : Matching.Evens m) (z : CurvedChains F) (hz : dTot F z ∈ curvedRelations F)
    (hu : IsUnit ((wireResidue k).hom (portCocycle F e p₀ z))) : False := by
  let _ : Invertible (2 : DualNumber k) := dualNumberInvertibleTwo
  have hη : (TrivSqZeroExt.inr (c : k) : DualNumber k) ≠ 0 :=
    fun h => c.ne_zero (congrArg TrivSqZeroExt.snd h)
  exact onePort_no_cycle_of_aug_unit (hT := hT) (TrivSqZeroExt.fstHom k k k)
    (fun _ hx => dualNumber_ker_isNilpotent hx) p₀ hη F e z hz hu

/-- **First-order upper-jet non-lifting** (paper X, Lemma 7.4, lines 4355–4470): at
`upperJetDisplacement W`, no curved cycle has unit reduced `T_{e,p₀}`-pairing (in particular
none matches `[1_a[]]`), and no cycle in `onePortBeadFamily` lifts `residueBeadCycle`. -/
theorem onePort_nonlifting_upperJet (W : HeartReconstruction H) :
    ObstructsOnePortLift hT (wireResidue k).hom (upperJetDisplacement W) := by
  let _ : Invertible (2 : DualNumber k) := dualNumberInvertibleTwo
  refine ⟨fun p₀ F e z hz hu => ?_, fun a p₀ z hz hlift =>
    onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) (TrivSqZeroExt.fstHom k k k)
      (fun _ hx => dualNumber_ker_isNilpotent hx) a p₀ (upperJetDisplacement_ne_zero W) z hz hlift⟩
  have hη := upperJetDisplacement_eq W
  generalize upperJetDisplacement W = η at F z hz hu hη
  subst hη; exact onePort_nonlifting_wireDual (hTK := hT) p₀ F e z hz hu

/-- **First-order reflected-jet non-lifting** (paper X, lines 4755–4794): at
`reflectedJetDisplacement R` (`= c ε`), no curved cycle has unit reduced `T_{e,p₀}`-pairing
(in particular none matches `[1_a[]]`), and no cycle in `onePortBeadFamily` lifts
`residueBeadCycle`. -/
theorem onePort_nonlifting_reflectedJet {W : HeartReconstruction H} (R : RadialWireComparison W) :
    ObstructsOnePortLift hT (wireResidue k).hom (reflectedJetDisplacement R) := by
  let _ : Invertible (2 : DualNumber k) := dualNumberInvertibleTwo
  refine ⟨fun p₀ F e z hz hu => ?_, fun a p₀ z hz hlift =>
    onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) (TrivSqZeroExt.fstHom k k k)
      (fun _ hx => dualNumber_ker_isNilpotent hx) a p₀
      (reflectedJetDisplacement_ne_zero R) z hz hlift⟩
  have hη := reflectedJetDisplacement_eq R
  generalize reflectedJetDisplacement R = η at F z hz hu hη
  subst hη; exact onePort_nonlifting_wireDual_unit (hT := hT) p₀ R.weylConst F e z hz hu

end DualNumberWireJets

/-! ### Part 3: All-order Artin root arcs over `ArtinTrunc k N = k[X]/(X^N)` -/

section ArtinRootArcs

variable {k : Type} [Field k]

/-- The Artin truncation `k[X] / (X^N)` as an object of `CommAlgCat k`. -/
abbrev wireArtin (k : Type) [Field k] (N : ℕ) : CommAlgCat k :=
  CommAlgCat.of k (ArtinTrunc k N)

/-- Reduction `k[X] / (X^N) → k` modulo `(X)` as a morphism in `CommAlgCat k` (for `N ≥ 1`). -/
def wireArtinResidue (k : Type) [Field k] (N : ℕ) (hN : 1 ≤ N) :
    wireArtin k N ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (artinAug k N hN)

/-- The `s`-th order Artin upper root arc `1 + X^s u E_{12}` over `k[X]/(X^N)`. -/
def artinUpperWireJet (k : Type) [Field k] (N s : ℕ) : (ArcGroup.Jg k).obj (wireArtin k N) :=
  wireRoot (i := 0) (j := 1) (by decide) 1 ((artinGen k N) ^ s)

/-- The reflected `s`-th order Artin lower root arc `1 + c X^s u^2 E_{21}` over `k[X]/(X^N)`. -/
def artinLowerWireJet (k : Type) [Field k] (N s : ℕ) (c : kˣ) :
    (ArcGroup.Jg k).obj (wireArtin k N) :=
  wireRoot (i := 1) (j := 0) (by decide) 2
    (algebraMap k (ArtinTrunc k N) (c : k) * (artinGen k N) ^ s)

theorem artinUpperWireJet_coeff (k : Type) [Field k] (N s : ℕ) :
    PowerSeries.coeff 1 ((artinUpperWireJet k N s).val.val 0 1) = (artinGen k N) ^ s := by
  simp [artinUpperWireJet, wireRoot, Matrix.transvection]

theorem artinLowerWireJet_coeff (k : Type) [Field k] (N s : ℕ) (c : kˣ) :
    PowerSeries.coeff 2 ((artinLowerWireJet k N s c).val.val 1 0) =
      algebraMap k (ArtinTrunc k N) (c : k) * (artinGen k N) ^ s := by
  rw [artinLowerWireJet, wireRoot]
  simp only [Matrix.GeneralLinearGroup.val_mk'', Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, Matrix.single_apply_same,
    PowerSeries.coeff_C_mul_X_pow, ↓reduceIte]

private theorem wireRoot_map_eq_one {A B : CommAlgCat k} (φ : A ⟶ B) {i j : Fin 2}
    (hij : i ≠ j) (n : ℕ) (a : A) (ha : φ.hom a = 0) :
    (ArcGroup.Jg k).map φ (wireRoot hij n a) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change (wireRoot hij n a).val.val.map (PowerSeries.map φ.hom.toRingHom) = 1
  simp [wireRoot, Matrix.transvection, Matrix.map_add, Matrix.map_single, Matrix.map_one, ha]

/-- For `1 ≤ s`, the `s`-th order Artin upper root arc reduces to `1` modulo `(X)`. -/
theorem artinUpperWireJet_reduce (k : Type) [Field k] {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    (ArcGroup.Jg k).map (wireArtinResidue k N hN) (artinUpperWireJet k N s) = 1 :=
  wireRoot_map_eq_one (wireArtinResidue k N hN) (by decide) 1 _ (by
    have hs0 : s ≠ 0 := by omega
    simp [wireArtinResidue, artinAug, artinGen, zero_pow hs0])

/-- For `1 ≤ s`, the reflected `s`-th order Artin lower root arc reduces to `1` modulo `(X)`. -/
theorem artinLowerWireJet_reduce (k : Type) [Field k] {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s)
    (c : kˣ) :
    (ArcGroup.Jg k).map (wireArtinResidue k N hN) (artinLowerWireJet k N s c) = 1 :=
  wireRoot_map_eq_one (wireArtinResidue k N hN) (by decide) 2 _ (by
    have hs0 : s ≠ 0 := by omega
    simp [wireArtinResidue, artinAug, artinGen, zero_pow hs0])

/-- All-order Artin generalization of `DetectsWireJet` over `ArtinTrunc k N` at jet order `s`. -/
def DetectsArtinWireJet {Pfun : CommAlgCat k ⥤ GrpCat} (ν : Pfun ⟶ ArcGroup.Jg k)
    (N s : ℕ) (hN : 1 ≤ N) : Prop :=
  ∃ x : Pfun.obj (wireArtin k N),
    Pfun.map (wireArtinResidue k N hN) x = 1 ∧
    ν.app (wireArtin k N) x = artinUpperWireJet k N s

variable {C : DGCat k} {one positive : C.Obj} {H : AugmentedHeart C one positive}

/-- The `s`-th order Artin root jet on the reconstructed heart over `k[X]/(X^N)`. -/
def artinUpperJet (W : HeartReconstruction H) (N s : ℕ) : W.Pi.obj (wireArtin k N) :=
  W.nu.inv.app (wireArtin k N) (artinUpperWireJet k N s)

theorem artinUpperJet_map (W : HeartReconstruction H) (N s : ℕ) :
    W.nu.hom.app (wireArtin k N) (artinUpperJet W N s) = artinUpperWireJet k N s :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (W.nu.inv_hom_id_app (wireArtin k N)))
    (artinUpperWireJet k N s)

/-- For `1 ≤ s`, `artinUpperJet W N s` reduces to `1` modulo `(X)`. -/
theorem artinUpperJet_reduce (W : HeartReconstruction H) {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) :
    W.Pi.map (wireArtinResidue k N hN) (artinUpperJet W N s) = 1 :=
  calc
    _ = W.nu.inv.app (CommAlgCat.of k k)
          ((ArcGroup.Jg k).map (wireArtinResidue k N hN) (artinUpperWireJet k N s)) :=
      DFunLike.congr_fun
        (congrArg GrpCat.Hom.hom (W.nu.inv.naturality (wireArtinResidue k N hN)).symm)
        (artinUpperWireJet k N s)
    _ = 1 := by rw [artinUpperWireJet_reduce k hN hs, map_one]

/-- On the order-two moving core over `k[X]/(X^N)`, `artinUpperJet W N s` has exact
off-diagonal fiber matrix entry `X^s` (generalizing `HeartReconstruction.upperJet_eval`). -/
theorem artinUpperJet_eval (W : HeartReconstruction H) (N s : ℕ) :
    (W.wireBasis 1 |>.baseChange (wireArtin k N)).repr
      (H.actOn (wireArtin k N) (W.act (wireArtin k N) (artinUpperJet W N s)) (W.wire 1)
        ((W.wireBasis 1 |>.baseChange (wireArtin k N)) (1, 0))) (0, 1) =
      (artinGen k N) ^ s :=
  (W.nu_eval (wireArtin k N) (artinUpperJet W N s) 1 0 1 1 0).trans
    (by rw [artinUpperJet_map]; exact artinUpperWireJet_coeff k N s)

/-- Every `HeartReconstruction` witnesses `DetectsArtinWireJet` at all orders `1 ≤ s`. -/
theorem detectsArtinWireJet_heartReconstruction (W : HeartReconstruction H)
    {N s : ℕ} (hN : 1 ≤ N) (hs : 1 ≤ s) : DetectsArtinWireJet W.nu.hom N s hN :=
  ⟨artinUpperJet W N s, artinUpperJet_reduce W hN hs, artinUpperJet_map W N s⟩

/-- The `s`-th order Artin upper jet lies in the positive radial flag. -/
def artinUpperFlagJet (W : HeartReconstruction H) (N s : ℕ) : W.Flag (wireArtin k N) :=
  ⟨artinUpperJet W N s, by
    rw [artinUpperJet_map]; simp [artinUpperWireJet, wireRoot, Matrix.transvection]⟩

/-- Under `RadialWireComparison.reflection`, the `s`-th order Artin upper jet maps to
`artinLowerWireJet k N s R.weylConst` (X lines 4755–4794). -/
theorem reflectedArtinUpperJet_map {W : HeartReconstruction H} (R : RadialWireComparison W)
    (N s : ℕ) :
    W.nu.hom.app (wireArtin k N)
        (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val =
      artinLowerWireJet k N s R.weylConst := by
  let c := Units.map (algebraMap k (wireArtin k N) |>.toMonoidHom) R.weylConst
  refine Subtype.ext (Units.ext (mul_affineWeyl_injective c ?_))
  change (W.nu.hom.app (wireArtin k N)
      (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val).val.val * affineWeyl c =
    (artinLowerWireJet k N s R.weylConst).val.val * affineWeyl c
  rw [← R.intertwines (wireArtin k N) (artinUpperFlagJet W N s)]
  change affineWeyl c * (W.nu.hom.app (wireArtin k N) (artinUpperJet W N s)).val.val = _
  rw [artinUpperJet_map]
  exact affineWeyl_wireRoot c ((artinGen k N) ^ s) 1

/-- The `s`-th order Artin upper displacement extracted from `artinUpperJet W N s`. -/
def artinUpperJetDisplacement (W : HeartReconstruction H) (N s : ℕ) : ArtinTrunc k N :=
  PowerSeries.coeff 1 ((W.nu.hom.app (wireArtin k N) (artinUpperJet W N s)).val.val 0 1)

theorem artinUpperJetDisplacement_eq (W : HeartReconstruction H) (N s : ℕ) :
    artinUpperJetDisplacement W N s = (artinGen k N) ^ s := by
  rw [artinUpperJetDisplacement, artinUpperJet_map]; exact artinUpperWireJet_coeff k N s

theorem artinUpperJetDisplacement_ne_zero (W : HeartReconstruction H) {N s : ℕ} (hs : s < N) :
    artinUpperJetDisplacement W N s ≠ 0 := by
  rw [artinUpperJetDisplacement_eq]; exact artinGen_pow_ne_zero hs

/-- The reflected `s`-th order Artin lower displacement extracted from `R.reflection` on
`artinUpperFlagJet W N s`. -/
def reflectedArtinJetDisplacement {W : HeartReconstruction H} (R : RadialWireComparison W)
    (N s : ℕ) : ArtinTrunc k N :=
  PowerSeries.coeff 2
    ((W.nu.hom.app (wireArtin k N)
      (R.reflection (wireArtin k N) (artinUpperFlagJet W N s)).val).val.val 1 0)

theorem reflectedArtinJetDisplacement_eq {W : HeartReconstruction H} (R : RadialWireComparison W)
    (N s : ℕ) :
    reflectedArtinJetDisplacement R N s =
      algebraMap k (ArtinTrunc k N) (R.weylConst : k) * (artinGen k N) ^ s := by
  rw [reflectedArtinJetDisplacement, reflectedArtinUpperJet_map]
  exact artinLowerWireJet_coeff k N s R.weylConst

theorem reflectedArtinJetDisplacement_ne_zero {W : HeartReconstruction H}
    (R : RadialWireComparison W) {N s : ℕ} (hs : s < N) :
    reflectedArtinJetDisplacement R N s ≠ 0 := by
  rw [reflectedArtinJetDisplacement_eq]
  have hu : IsUnit (algebraMap k (ArtinTrunc k N) (R.weylConst : k)) :=
    R.weylConst.isUnit.map (algebraMap k (ArtinTrunc k N))
  exact fun h => artinGen_pow_ne_zero hs (hu.mul_right_eq_zero.1 h)

end ArtinRootArcs

section ArtinWireJets

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Invertible (2 : k)]
  [Algebra k R] {P : Pigments R} {hT : Transcendental k P.teeVal}
  {C : DGCat k} {one positive : C.Obj} {H : AugmentedHeart C one positive}

/-- **All-order Artin upper-jet non-lifting** (paper X, Lemma 7.4, lines 4355–4470): for every
`N ≥ 2` and `s < N`, `artinUpperJetDisplacement W N s` obstructs curved lifting of every
residue cycle with unit `T_{e,p₀}`-pairing (including `[1_a[]]`) and of `residueBeadCycle`. -/
theorem onePort_nonlifting_artinUpperJet (W : HeartReconstruction H)
    {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    ObstructsOnePortLift hT (wireArtinResidue k N (by omega)).hom
      (artinUpperJetDisplacement W N s) := by
  let _ : Invertible (2 : ArtinTrunc k N) := artinInvertibleTwo N
  refine ⟨fun p₀ F e z hz hu => ?_, fun a p₀ z hz hlift =>
    onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) (artinAug k N (by omega))
      (fun _ hx => artinAug_ker_isNilpotent (by omega) hx) a p₀
      (artinUpperJetDisplacement_ne_zero W hs) z hz hlift⟩
  have hη := artinUpperJetDisplacement_eq W N s
  generalize artinUpperJetDisplacement W N s = η at F z hz hu hη
  subst hη; exact onePort_nonlifting_artin (hT := hT) hN hs p₀ F e z hz hu

/-- **All-order Artin reflected-jet non-lifting** (paper X, lines 4755–4794): for every `N ≥ 2`
and `s < N`, `reflectedArtinJetDisplacement R N s` obstructs curved lifting of every residue
cycle with unit `T_{e,p₀}`-pairing (including `[1_a[]]`) and of `residueBeadCycle`. -/
theorem onePort_nonlifting_reflectedArtinJet {W : HeartReconstruction H}
    (R : RadialWireComparison W) {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) :
    ObstructsOnePortLift hT (wireArtinResidue k N (by omega)).hom
      (reflectedArtinJetDisplacement R N s) := by
  let _ : Invertible (2 : ArtinTrunc k N) := artinInvertibleTwo N
  exact obstructsOnePortLift_of_ne_zero (hT := hT) (artinAug k N (by omega))
    (fun _ hx => artinAug_ker_isNilpotent (by omega) hx)
    (reflectedArtinJetDisplacement_ne_zero R hs)

end ArtinWireJets

/-! ### Part 4: Obstruction to trivialization from `DetectsWireJet` and `DetectsArtinWireJet` -/

section DetectsWireJetObstruction

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Invertible (2 : k)]
  [Algebra k R] {P : Pigments R} {hT : Transcendental k P.teeVal}

/-- At any point `x : Pfun.obj (wireDual k)` mapping to `upperWireJet k` under `ν`, the
extracted dual-number displacement obstructs curved lifting of every residue cycle with unit
`T_{e,p₀}`-pairing and of `residueBeadCycle`. -/
theorem no_curved_lift_at_wireJet_witness
    {Pfun : CommAlgCat k ⥤ GrpCat} {ν : Pfun ⟶ ArcGroup.Jg k}
    {x : Pfun.obj (wireDual k)} (hx : ν.app (wireDual k) x = upperWireJet k) :
    ObstructsOnePortLift hT (wireResidue k).hom
      (PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1)) := by
  let _ : Invertible (2 : DualNumber k) := dualNumberInvertibleTwo
  have hη : PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1) =
      TrivSqZeroExt.inr (1 : k) := by rw [hx]; exact upperWireJet_coeff k
  refine ⟨fun p₀ F e z hz hu => ?_, fun a p₀ z hz hlift => ?_⟩
  · generalize PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1) = η at F z hz hu hη
    subst hη; exact onePort_nonlifting_wireDual (hTK := hT) p₀ F e z hz hu
  · refine onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) (TrivSqZeroExt.fstHom k k k)
      (fun _ hx0 => dualNumber_ker_isNilpotent hx0) a p₀ ?_ z hz hlift
    rw [hη]; exact fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)

/-- **Obstruction to trivialization from `DetectsWireJet`** (paper X, Lemma 7.4,
lines 4355–4470): whenever `ν : Pfun ⟶ ArcGroup.Jg k` satisfies `DetectsWireJet ν` (in
particular `HeartReconstruction.nu.hom`), there is a based dual-number point `x` whose extracted
displacement `η` is nonzero and satisfies `ObstructsOnePortLift`. -/
theorem no_trivial_curved_lift_of_detectsWireJet
    {Pfun : CommAlgCat k ⥤ GrpCat} {ν : Pfun ⟶ ArcGroup.Jg k} (hdet : DetectsWireJet ν) :
    ∃ x : Pfun.obj (wireDual k),
      Pfun.map (wireResidue k) x = 1 ∧
      PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1) ≠ 0 ∧
      ObstructsOnePortLift hT (wireResidue k).hom
        (PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1)) := by
  rcases hdet with ⟨x, hred, hval⟩
  have hη : PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1) ≠ 0 := by
    rw [hval, upperWireJet_coeff]; exact fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)
  exact ⟨x, hred, hη, no_curved_lift_at_wireJet_witness (hT := hT) hval⟩

/-- **All-order obstruction to trivialization from `DetectsArtinWireJet`**: for every `N ≥ 2`
and `1 ≤ s < N`, whenever `ν` satisfies `DetectsArtinWireJet ν N s`, there is a based
`ArtinTrunc k N`-point whose extracted displacement `X^s ≠ 0` satisfies
`ObstructsOnePortLift`. -/
theorem no_trivial_curved_lift_of_detectsArtinWireJet
    {Pfun : CommAlgCat k ⥤ GrpCat} {ν : Pfun ⟶ ArcGroup.Jg k}
    {N s : ℕ} (hN : 2 ≤ N) (hs : s < N) (hdet : DetectsArtinWireJet ν N s (by omega)) :
    ∃ x : Pfun.obj (wireArtin k N),
      Pfun.map (wireArtinResidue k N (by omega)) x = 1 ∧
      PowerSeries.coeff 1 ((ν.app (wireArtin k N) x).val.val 0 1) ≠ 0 ∧
      ObstructsOnePortLift hT (wireArtinResidue k N (by omega)).hom
        (PowerSeries.coeff 1 ((ν.app (wireArtin k N) x).val.val 0 1)) := by
  rcases hdet with ⟨x, hred, hval⟩
  have hη : PowerSeries.coeff 1 ((ν.app (wireArtin k N) x).val.val 0 1) = (artinGen k N) ^ s := by
    rw [hval]; exact artinUpperWireJet_coeff k N s
  let _ : Invertible (2 : ArtinTrunc k N) := artinInvertibleTwo N
  refine ⟨x, hred, hη ▸ artinGen_pow_ne_zero hs,
    fun p₀ F e z hz hu => ?_,
    fun a p₀ z hz hlift =>
      onePort_no_lift_of_residueBeadCycle_homologous (hT := hT) (artinAug k N (by omega))
        (fun _ hx => artinAug_ker_isNilpotent (by omega) hx) a p₀
        (hη ▸ artinGen_pow_ne_zero hs) z hz hlift⟩
  generalize PowerSeries.coeff 1 ((ν.app (wireArtin k N) x).val.val 0 1) = η at F z hz hu hη
  subst hη; exact onePort_nonlifting_artin (hT := hT) hN hs p₀ F e z hz hu

end DetectsWireJetObstruction

/-- Any natural transformation `ν : Pfun ⟶ ArcGroup.Jg k` whose based dual-number points all
have vanishing first upper wire coefficient cannot satisfy `DetectsWireJet ν`. -/
theorem not_detectsWireJet_of_based_upperCoeff_zero {k : Type} [Field k]
    {Pfun : CommAlgCat k ⥤ GrpCat} {ν : Pfun ⟶ ArcGroup.Jg k}
    (hconst : ∀ x : Pfun.obj (wireDual k), Pfun.map (wireResidue k) x = 1 →
      PowerSeries.coeff 1 ((ν.app (wireDual k) x).val.val 0 1) = 0) :
    ¬ DetectsWireJet ν := by
  rintro ⟨x, hred, hval⟩
  have h0 := hconst x hred
  rw [hval, upperWireJet_coeff] at h0
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h0)

end ExoticS4.Gl2.Annular
